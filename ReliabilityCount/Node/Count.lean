/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
Exact node-failure counts by checked tables. Core Lean only (no Mathlib).

Two counters run over the nodes in a fixed order; at each node they add the choices "the node
fails" and "the node survives":

  * `cnt`: the survivors stay joined. State: one label per node (two survivors carry the same
    label exactly when the survivors processed so far join them) and the mask `A` of surviving
    nodes. A surviving node takes over the labels of its surviving earlier neighbours.
  * `cntS`: every failed node keeps a surviving neighbour. State: the mask of surviving nodes and
    the mask of failed nodes with no surviving neighbour so far.

Entry `k` of a counter's result is the number of ways with `k` failed nodes. `gen` packs such a
list into one number in base 2 ^ 64.

The full runs visit 2 ^ n branches. The table method (as in `ReliabilityCount/Frontier.lean`
for links): after each node, every state that can still matter is one row of a table, written as
one number (`dec` reads it back), with the packed counts of the ways to finish from there. The
tables are computed outside Lean; Lean checks every row against the next table (`rowOK`,
`tab_step`): the successor states after "fails" and "survives" are computed, normalised
(`nrm`, `nrmS`) and compared with the rows named by the hints, and the value must be
`2 ^ 64 * (value after failing) + (value after surviving)`. The normalisation drops what the
future cannot see (nodes whose neighbours are all processed: `retire1`, `retireS1`) and renames
the labels canonically (`canon`); `nrm_ok`, `nrm_zero`, `nrmS_ok`, `nrmS_zero` show that the
counts do not change.
-/
import ReliabilityCount.Node.CutCheck

namespace RelCount
namespace NodeCount

open NodeCut (bit tb testBit_bit testBit_of_tb)

local notation "BB" => (18446744073709551616 : Nat)

/-! ## Lists of numbers -/

/-- Entry `i` of a list (0 beyond the end). -/
def look : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: L, i + 1 => look L i

theorem look_nil (i : Nat) : look [] i = 0 := rfl

/-- The list with a single 1 at position `u`. -/
def unitAt : Nat → List Nat
  | 0 => [1]
  | u + 1 => 0 :: unitAt u

/-- Entrywise sum. -/
def addL : List Nat → List Nat → List Nat
  | [], B => B
  | a :: A, [] => a :: A
  | a :: A, b :: B => (a + b) :: addL A B

theorem addL_nil_nil : addL [] [] = [] := rfl

/-- `c₀ + c₁ B + c₂ B² + …`, `B = 2 ^ 64`. -/
def gen : List Nat → Nat
  | [] => 0
  | c :: C => c + BB * gen C

theorem gen_addL : ∀ (A C : List Nat), gen (addL A C) = gen A + gen C
  | [], C => by simp [addL, gen]
  | a :: A, [] => by simp [addL, gen]
  | a :: A, c :: C => by
    show (a + c) + BB * gen (addL A C) = (a + BB * gen A) + (c + BB * gen C)
    rw [gen_addL A C, Nat.mul_add]
    omega

theorem gen_unitAt : ∀ u : Nat, gen (unitAt u) = BB ^ u
  | 0 => rfl
  | u + 1 => by
    show 0 + BB * gen (unitAt u) = BB ^ (u + 1)
    rw [gen_unitAt u, Nat.pow_succ, Nat.zero_add, Nat.mul_comm]

/-! ## Small Boolean helpers -/

/-- `f i` for every `i < k`. -/
def allBelow (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => f k && allBelow f k

theorem allBelow_iff (f : Nat → Bool) : ∀ k, allBelow f k = true ↔ ∀ i, i < k → f i = true
  | 0 => by simp [allBelow]
  | k + 1 => by
    simp only [allBelow, Bool.and_eq_true]
    rw [allBelow_iff f k]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      by_cases h : i = k
      · rw [h]; exact h1
      · exact h2 i (by omega)
    · intro h
      exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

/-- Some `i < k` with `f i`, the largest. -/
def findBelow (f : Nat → Bool) : Nat → Option Nat
  | 0 => none
  | k + 1 => bif f k then some k else findBelow f k

theorem findBelow_some (f : Nat → Bool) :
    ∀ k i, findBelow f k = some i → i < k ∧ f i = true
  | 0, i, h => by simp [findBelow] at h
  | k + 1, i, h => by
    simp only [findBelow] at h
    cases hk : f k with
    | true =>
      rw [hk] at h
      simp at h
      exact ⟨by omega, h ▸ hk⟩
    | false =>
      rw [hk] at h
      have := findBelow_some f k i h
      exact ⟨by omega, this.2⟩

theorem findBelow_none (f : Nat → Bool) :
    ∀ k, findBelow f k = none → ∀ i, i < k → f i = false
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k + 1, h, i, hi => by
    simp only [findBelow] at h
    cases hk : f k with
    | true => rw [hk] at h; simp at h
    | false =>
      rw [hk] at h
      by_cases hik : i = k
      · rw [hik]; exact hk
      · exact findBelow_none f k h i (by omega)

theorem beq_true {a b : Nat} : Nat.beq a b = true ↔ a = b := by
  constructor
  · exact Nat.eq_of_beq_eq_true
  · intro h; rw [h]; exact Nat.beq_refl b

theorem beq_false {a b : Nat} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he; rw [he, Nat.beq_refl] at h; exact absurd h (by decide)
  · intro h; cases hb : Nat.beq a b with
    | false => rfl
    | true => exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- Equality of two lists of numbers, with `Nat.beq`. -/
def leqB : List Nat → List Nat → Bool
  | [], [] => true
  | a :: A, b :: B => Nat.beq a b && leqB A B
  | _, _ => false

theorem eq_of_leqB : ∀ {A B : List Nat}, leqB A B = true → A = B
  | [], [], _ => rfl
  | a :: A, b :: B, h => by
    simp only [leqB, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eq_of_leqB h.2]
  | [], _ :: _, h => by simp [leqB] at h
  | _ :: _, [], h => by simp [leqB] at h


/-! ## Labels -/

theorem look_length_lt : ∀ (L : List Nat) (i : Nat), look L i ≠ 0 → i < L.length
  | [], _, h => absurd rfl h
  | _ :: _, 0, _ => Nat.succ_pos _
  | _ :: L, i + 1, h => Nat.succ_lt_succ (look_length_lt L i h)

/-- Replace every entry `cb` by `ca`. -/
def mergeC (ca cb : Nat) : List Nat → List Nat
  | [] => []
  | x :: L => (bif Nat.beq x cb then ca else x) :: mergeC ca cb L

theorem mergeC_length (ca cb : Nat) : ∀ L : List Nat, (mergeC ca cb L).length = L.length
  | [] => rfl
  | _ :: L => congrArg (· + 1) (mergeC_length ca cb L)

theorem look_mergeC (ca cb : Nat) : ∀ (L : List Nat) (i : Nat), i < L.length →
    look (mergeC ca cb L) i = if look L i = cb then ca else look L i
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: L, 0, _ => by
    show (bif Nat.beq x cb then ca else x) = if x = cb then ca else x
    by_cases h : x = cb
    · simp only [h, ↓reduceIte, (beq_true).mpr rfl]; rfl
    · simp only [h, ↓reduceIte, (beq_false).mpr h]; rfl
  | x :: L, i + 1, h => look_mergeC ca cb L i (Nat.lt_of_succ_lt_succ h)

/-- Give every node labelled like node `b` the label of node `a`. -/
def merge (L : List Nat) (a b : Nat) : List Nat := mergeC (look L a) (look L b) L

theorem merge_length (L : List Nat) (a b : Nat) : (merge L a b).length = L.length :=
  mergeC_length _ _ L

theorem look_merge (L : List Nat) (a b i : Nat) (hi : i < L.length) :
    look (merge L a b) i = if look L i = look L b then look L a else look L i :=
  look_mergeC _ _ L i hi

/-- The surviving node `v` takes over the labels of its surviving earlier neighbours `E`. -/
def mergeAll (A v : Nat) : List Nat → List Nat → List Nat
  | L, [] => L
  | L, w :: E => mergeAll A v (bif tb A w then merge L v w else L) E

theorem mergeAll_length (A v : Nat) : ∀ (E L : List Nat), (mergeAll A v L E).length = L.length
  | [], L => rfl
  | w :: E, L => by
    show (mergeAll A v (bif tb A w then merge L v w else L) E).length = L.length
    rw [mergeAll_length A v E]
    cases tb A w
    · rfl
    · exact merge_length L v w

/-- Set entry `i` to `c`. -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: L, 0, c => c :: L
  | x :: L, i + 1, c => x :: setAt L i c

theorem setAt_length : ∀ (L : List Nat) (i c : Nat), (setAt L i c).length = L.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: L, i + 1, c => congrArg (· + 1) (setAt_length L i c)

theorem look_setAt : ∀ (L : List Nat) (i c j : Nat), i < L.length →
    look (setAt L i c) j = if j = i then c else look L j
  | [], i, _, _, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _, 0, _ => rfl
  | _ :: _, 0, _, j + 1, _ => rfl
  | _ :: _, i + 1, _, 0, _ => rfl
  | _ :: L, i + 1, c, j + 1, h => by
    show look (setAt L i c) j = if j + 1 = i + 1 then c else look L j
    rw [look_setAt L i c j (Nat.lt_of_succ_lt_succ h)]
    by_cases hj : j = i
    · simp only [hj, ↓reduceIte]
    · have hj' : ¬ (j + 1 = i + 1) := by omega
      simp only [hj, hj', ↓reduceIte]

/-- All surviving nodes below `n` carry the same label. -/
def okLeaf (n A : Nat) (L : List Nat) : Bool :=
  match findBelow (tb A) n with
  | none => true
  | some i => allBelow (fun j => !tb A j || Nat.beq (look L j) (look L i)) n

theorem okLeaf_iff (n A : Nat) (L : List Nat) : okLeaf n A L = true ↔
    ∀ i j, i < n → j < n → tb A i = true → tb A j = true → look L i = look L j := by
  unfold okLeaf
  cases hf : findBelow (tb A) n with
  | none =>
    have h0 := findBelow_none (tb A) n hf
    constructor
    · intro _ i j hi _ hai _
      rw [h0 i hi] at hai; exact absurd hai (by decide)
    · intro _; rfl
  | some c =>
    obtain ⟨hc, hac⟩ := findBelow_some (tb A) n c hf
    show allBelow _ n = true ↔ _
    rw [allBelow_iff]
    constructor
    · intro h i j hi hj hai haj
      have h1 := h i hi
      have h2 := h j hj
      rw [hai, Bool.not_true, Bool.false_or, beq_true] at h1
      rw [haj, Bool.not_true, Bool.false_or, beq_true] at h2
      rw [h1, h2]
    · intro h j hj
      cases haj : tb A j with
      | false => rfl
      | true =>
        rw [Bool.not_true, Bool.false_or, beq_true]
        exact h j c hj hc haj hac

/-! ## The counter for "the survivors stay joined" -/

/-- Steps are pairs (node, its earlier neighbours). Entry `k` of the result: the number of ways
for the remaining nodes to fail or survive such that the survivors are joined and `u` plus the
number of failed remaining nodes is `k`. -/
def cnt (n : Nat) : List (Nat × List Nat) → List Nat → Nat → Nat → List Nat
  | [], L, A, u => bif okLeaf n A L then unitAt u else []
  | p :: s, L, A, u =>
    addL (cnt n s L A (u + 1)) (cnt n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) u)

theorem gen_cnt_succ (n : Nat) : ∀ (s : List (Nat × List Nat)) (L : List Nat) (A u : Nat),
    gen (cnt n s L A (u + 1)) = BB * gen (cnt n s L A u)
  | [], L, A, u => by
    show gen (bif okLeaf n A L then unitAt (u + 1) else []) = BB * gen (bif okLeaf n A L then unitAt u else [])
    cases okLeaf n A L
    · rfl
    · show gen (unitAt (u + 1)) = BB * gen (unitAt u)
      rw [gen_unitAt, gen_unitAt, Nat.pow_succ, Nat.mul_comm]
  | p :: s, L, A, u => by
    show gen (addL (cnt n s L A (u + 1 + 1)) (cnt n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) (u + 1)))
      = BB * gen (addL (cnt n s L A (u + 1)) (cnt n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) u))
    rw [gen_addL, gen_addL, gen_cnt_succ n s L A (u + 1),
      gen_cnt_succ n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) u, Nat.mul_add]

/-- The value of a state: packed counts with `u = 0`. -/
def gv (n : Nat) (s : List (Nat × List Nat)) (st : List Nat × Nat) : Nat := gen (cnt n s st.1 st.2 0)

theorem gv_cons (n : Nat) (v : Nat) (E : List Nat) (s : List (Nat × List Nat)) (st : List Nat × Nat) :
    gv n ((v, E) :: s) st = BB * gv n s st + gv n s (mergeAll st.2 v st.1 E, Nat.lor st.2 (bit v)) := by
  show gen (addL (cnt n s st.1 st.2 (0 + 1)) (cnt n s (mergeAll st.2 v st.1 E) (Nat.lor st.2 (bit v)) 0)) = _
  rw [gen_addL, gen_cnt_succ]
  rfl

theorem gv_nil (n : Nat) (st : List Nat × Nat) :
    gv n [] st = bif okLeaf n st.2 st.1 then 1 else 0 := by
  show gen (bif okLeaf n st.2 st.1 then unitAt 0 else []) = _
  cases okLeaf n st.2 st.1 <;> rfl

/-! ## Only the grouping matters -/

/-- `L` and `L'` group the nodes below `n` in the same way. -/
def Grp (n : Nat) (L L' : List Nat) : Prop :=
  ∀ i j, i < n → j < n → (look L i = look L j ↔ look L' i = look L' j)

theorem merge_arith (x y ca cb : Nat) :
    ((if x = cb then ca else x) = (if y = cb then ca else y)) ↔
      (x = y ∨ (x = ca ∧ cb = y) ∨ (x = cb ∧ ca = y)) := by
  split <;> split <;> constructor <;> intro h <;> omega

theorem grp_merge {n : Nat} {L L' : List Nat} (hl : L.length = n) (hl' : L'.length = n)
    (h : Grp n L L') {a b : Nat} (ha : a < n) (hb : b < n) : Grp n (merge L a b) (merge L' a b) := by
  intro i j hi hj
  rw [look_merge L a b i (by omega), look_merge L a b j (by omega),
    look_merge L' a b i (by omega), look_merge L' a b j (by omega), merge_arith, merge_arith,
    h i j hi hj, h i a hi ha, h b j hb hj, h i b hi hb, h a j ha hj]

theorem grp_mergeAll {n A v : Nat} (hv : v < n) : ∀ (E L L' : List Nat), (∀ w ∈ E, w < n) →
    L.length = n → L'.length = n → Grp n L L' →
    Grp n (mergeAll A v L E) (mergeAll A v L' E) ∧ (mergeAll A v L E).length = n ∧
      (mergeAll A v L' E).length = n
  | [], L, L', _, hl, hl', h => ⟨h, hl, hl'⟩
  | w :: E, L, L', hE, hl, hl', h => by
    have hw : w < n := hE w (List.mem_cons_self ..)
    have hE' : ∀ w ∈ E, w < n := fun w' h' => hE w' (List.mem_cons_of_mem _ h')
    show Grp n (mergeAll A v (bif tb A w then merge L v w else L) E)
      (mergeAll A v (bif tb A w then merge L' v w else L') E) ∧
      (mergeAll A v (bif tb A w then merge L v w else L) E).length = n ∧
      (mergeAll A v (bif tb A w then merge L' v w else L') E).length = n
    cases tb A w with
    | false => exact grp_mergeAll (A := A) hv E L L' hE' hl hl' h
    | true =>
      exact grp_mergeAll (A := A) hv E (merge L v w) (merge L' v w) hE'
        ((merge_length L v w).trans hl) ((merge_length L' v w).trans hl') (grp_merge hl hl' h hv hw)

theorem okLeaf_congr {n A : Nat} {L L' : List Nat} (h : Grp n L L') : okLeaf n A L = okLeaf n A L' := by
  have : okLeaf n A L = true ↔ okLeaf n A L' = true := by
    rw [okLeaf_iff, okLeaf_iff]
    constructor
    · intro h1 i j hi hj hai haj; exact (h i j hi hj).mp (h1 i j hi hj hai haj)
    · intro h1 i j hi hj hai haj; exact (h i j hi hj).mpr (h1 i j hi hj hai haj)
  cases h1 : okLeaf n A L <;> cases h2 : okLeaf n A L' <;> simp_all

/-- The steps only name nodes below `n`. -/
def StepsLt (n : Nat) (s : List (Nat × List Nat)) : Prop := ∀ p ∈ s, p.1 < n ∧ ∀ w ∈ p.2, w < n

theorem cnt_congr (n : Nat) : ∀ (s : List (Nat × List Nat)), StepsLt n s →
    ∀ (L L' : List Nat) (A u : Nat), L.length = n → L'.length = n → Grp n L L' →
      cnt n s L A u = cnt n s L' A u
  | [], _, L, L', A, u, _, _, h => by
    show (bif okLeaf n A L then unitAt u else []) = (bif okLeaf n A L' then unitAt u else [])
    rw [okLeaf_congr h]
  | p :: s, hs, L, L', A, u, hl, hl', h => by
    have hp := hs p (List.mem_cons_self ..)
    have hs' : StepsLt n s := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    obtain ⟨hg, hm, hm'⟩ := grp_mergeAll (A := A) hp.1 p.2 L L' hp.2 hl hl' h
    show addL (cnt n s L A (u + 1)) (cnt n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) u)
      = addL (cnt n s L' A (u + 1)) (cnt n s (mergeAll A p.1 L' p.2) (Nat.lor A (bit p.1)) u)
    rw [cnt_congr n s hs' L L' A (u + 1) hl hl' h,
      cnt_congr n s hs' _ _ (Nat.lor A (bit p.1)) u hm hm' hg]

/-! ## Bit masks -/

theorem tb_eq (A c : Nat) : tb A c = A.testBit c := by
  cases h : A.testBit c with
  | true =>
    have := NodeCut.and_one_of_testBit h
    show Nat.beq ((A >>> c) &&& 1) 1 = true
    rw [this]; rfl
  | false =>
    cases h2 : tb A c with
    | false => rfl
    | true => rw [testBit_of_tb h2] at h; exact h

theorem testBit_bit_eq (a w : Nat) : (bit a).testBit w = decide (a = w) := by
  cases h : (bit a).testBit w with
  | true => exact (decide_eq_true ((testBit_bit a w).mp h)).symm
  | false =>
    have : ¬ a = w := fun he => by rw [(testBit_bit a w).mpr he] at h; exact absurd h (by decide)
    exact (decide_eq_false this).symm

theorem tb_lor_bit (A v i : Nat) : tb (Nat.lor A (bit v)) i = (tb A i || decide (v = i)) := by
  rw [tb_eq, tb_eq]
  show (A ||| bit v).testBit i = _
  rw [Nat.testBit_or, testBit_bit_eq]

theorem tb_xor_bit (A v i : Nat) : tb (Nat.xor A (bit v)) i = (tb A i ^^ decide (v = i)) := by
  rw [tb_eq, tb_eq]
  show (A ^^^ bit v).testBit i = _
  rw [Nat.testBit_xor, testBit_bit_eq]

/-! ## Retiring a node: only the future matters -/

/-- Node `x` does not come up in the steps `s`, neither as a node nor as an earlier neighbour. -/
def NotIn (x : Nat) (s : List (Nat × List Nat)) : Prop := ∀ p ∈ s, p.1 ≠ x ∧ x ∉ p.2

theorem notIn_tail {x : Nat} {p : Nat × List Nat} {s : List (Nat × List Nat)} (h : NotIn x (p :: s)) :
    NotIn x s := fun q hq => h q (List.mem_cons_of_mem _ hq)

/-- The relation behind `cnt_retire`: node `x` (surviving in `A`, with a fellow survivor `z`) is
turned into a failed node with a fresh label in `(L', A')`. -/
structure RetRel (n x : Nat) (L : List Nat) (A : Nat) (L' : List Nat) (A' : Nat) : Prop where
  hx : x < n
  hl : L.length = n
  hl' : L'.length = n
  same : ∀ i, i < n → i ≠ x → look L i = look L' i
  tbs : ∀ i, i ≠ x → tb A i = tb A' i
  ax : tb A x = true
  ax' : tb A' x = false
  share : ∃ z, z < n ∧ z ≠ x ∧ tb A z = true ∧ look L z = look L x
  fresh : ∀ i, i < n → i ≠ x → look L' i ≠ look L' x

theorem retRel_merge {n x : Nat} {L L' : List Nat} {A A' : Nat} (r : RetRel n x L A L' A')
    {v w : Nat} (hv : v < n) (hw : w < n) (hvx : v ≠ x) (hwx : w ≠ x) :
    RetRel n x (merge L v w) A (merge L' v w) A' := by
  have ev : look L v = look L' v := r.same v hv hvx
  have ew : look L w = look L' w := r.same w hw hwx
  have lm : ∀ i, i < n → look (merge L v w) i = if look L i = look L w then look L v else look L i :=
    fun i hi => look_merge L v w i (by rw [r.hl]; exact hi)
  have lm' : ∀ i, i < n → look (merge L' v w) i = if look L' i = look L' w then look L' v else look L' i :=
    fun i hi => look_merge L' v w i (by rw [r.hl']; exact hi)
  refine ⟨r.hx, (merge_length L v w).trans r.hl, (merge_length L' v w).trans r.hl', ?_, r.tbs, r.ax, r.ax', ?_, ?_⟩
  · intro i hi hix
    rw [lm i hi, lm' i hi, r.same i hi hix, ev, ew]
  · obtain ⟨z, hz, hzx, hzA, hzl⟩ := r.share
    exact ⟨z, hz, hzx, hzA, by rw [lm z hz, lm x r.hx, hzl]⟩
  · intro i hi hix
    have hwf := r.fresh w hw hwx
    have hxe : look (merge L' v w) x = look L' x := by
      rw [lm' x r.hx]
      have : ¬ look L' x = look L' w := fun h => hwf h.symm
      simp only [this, ↓reduceIte]
    rw [hxe, lm' i hi]
    split
    · exact r.fresh v hv hvx
    · exact r.fresh i hi hix

theorem retRel_mergeAll {n x v : Nat} (hv : v < n) (hvx : v ≠ x) : ∀ (E : List Nat) (L L' : List Nat) (A A' : Nat),
    (∀ w ∈ E, w < n) → x ∉ E → RetRel n x L A L' A' →
    RetRel n x (mergeAll A v L E) A (mergeAll A' v L' E) A'
  | [], _, _, _, _, _, _, r => r
  | w :: E, L, L', A, A', hE, hxE, r => by
    have hw : w < n := hE w (List.mem_cons_self ..)
    have hwx : w ≠ x := fun h => hxE (h ▸ List.mem_cons_self ..)
    have hE' : ∀ w ∈ E, w < n := fun w' h' => hE w' (List.mem_cons_of_mem _ h')
    have hxE' : x ∉ E := fun h => hxE (List.mem_cons_of_mem _ h)
    show RetRel n x (mergeAll A v (bif tb A w then merge L v w else L) E) A
      (mergeAll A' v (bif tb A' w then merge L' v w else L') E) A'
    rw [← r.tbs w hwx]
    cases tb A w with
    | false => exact retRel_mergeAll hv hvx E L L' A A' hE' hxE' r
    | true => exact retRel_mergeAll hv hvx E _ _ A A' hE' hxE' (retRel_merge r hv hw hvx hwx)

theorem retRel_leaf {n x : Nat} {L L' : List Nat} {A A' : Nat} (r : RetRel n x L A L' A') :
    okLeaf n A L = okLeaf n A' L' := by
  have key : okLeaf n A L = true ↔ okLeaf n A' L' = true := by
    rw [okLeaf_iff, okLeaf_iff]
    obtain ⟨z, hz, hzx, hzA, hzl⟩ := r.share
    constructor
    · intro h i j hi hj hai haj
      have hix : i ≠ x := fun he => by rw [he, r.ax'] at hai; exact absurd hai (by decide)
      have hjx : j ≠ x := fun he => by rw [he, r.ax'] at haj; exact absurd haj (by decide)
      rw [← r.same i hi hix, ← r.same j hj hjx]
      exact h i j hi hj (by rw [r.tbs i hix]; exact hai) (by rw [r.tbs j hjx]; exact haj)
    · intro h i j hi hj hai haj
      -- replace `x` by `z`
      have rep : ∀ k, k < n → tb A k = true → ∃ k', k' < n ∧ k' ≠ x ∧ tb A' k' = true ∧ look L k = look L' k' := by
        intro k hk hak
        by_cases hkx : k = x
        · refine ⟨z, hz, hzx, by rw [← r.tbs z hzx]; exact hzA, ?_⟩
          rw [hkx, ← hzl, r.same z hz hzx]
        · exact ⟨k, hk, hkx, by rw [← r.tbs k hkx]; exact hak, r.same k hk hkx⟩
      obtain ⟨i', hi', _, hai', ei⟩ := rep i hi hai
      obtain ⟨j', hj', _, haj', ej⟩ := rep j hj haj
      rw [ei, ej]
      exact h i' j' hi' hj' hai' haj'
  cases h1 : okLeaf n A L <;> cases h2 : okLeaf n A' L' <;> simp_all

theorem cnt_retRel (n x : Nat) : ∀ (s : List (Nat × List Nat)), StepsLt n s → NotIn x s →
    ∀ (L L' : List Nat) (A A' u : Nat), RetRel n x L A L' A' → cnt n s L A u = cnt n s L' A' u
  | [], _, _, L, L', A, A', u, r => by
    show (bif okLeaf n A L then unitAt u else []) = (bif okLeaf n A' L' then unitAt u else [])
    rw [retRel_leaf r]
  | p :: s, hs, hn, L, L', A, A', u, r => by
    have hp := hs p (List.mem_cons_self ..)
    have hs' : StepsLt n s := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    have hnp := hn p (List.mem_cons_self ..)
    have hn' := notIn_tail hn
    have r2 := retRel_mergeAll hp.1 hnp.1 p.2 L L' A A' hp.2 hnp.2 r
    have r3 : RetRel n x (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) (mergeAll A' p.1 L' p.2)
        (Nat.lor A' (bit p.1)) := by
      refine ⟨r2.hx, r2.hl, r2.hl', r2.same, ?_, ?_, ?_, ?_, r2.fresh⟩
      · intro i hix; rw [tb_lor_bit, tb_lor_bit, r.tbs i hix]
      · rw [tb_lor_bit, r.ax]; rfl
      · rw [tb_lor_bit, r.ax', decide_eq_false hnp.1]; rfl
      · obtain ⟨z, hz, hzx, hzA, hzl⟩ := r2.share
        exact ⟨z, hz, hzx, by rw [tb_lor_bit, hzA]; rfl, hzl⟩
    show addL (cnt n s L A (u + 1)) (cnt n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) u)
      = addL (cnt n s L' A' (u + 1)) (cnt n s (mergeAll A' p.1 L' p.2) (Nat.lor A' (bit p.1)) u)
    rw [cnt_retRel n x s hs' hn' L L' A A' (u + 1) r, cnt_retRel n x s hs' hn' _ _ _ _ u r3]

/-- The steps are well formed: every node comes once, after its earlier neighbours. -/
def StepsOk : List (Nat × List Nat) → Prop
  | [] => True
  | p :: s => (∀ q ∈ s, q.1 ≠ p.1 ∧ q.1 ∉ p.2) ∧ p.1 ∉ p.2 ∧ StepsOk s

/-- The facts behind `cnt_zero`: `x` survives with a label no other survivor has, `x` does not come
up any more, another node `y` survives, and every node still to come has a label of its own. -/
structure ZRel (n x y : Nat) (L : List Nat) (A : Nat) (s : List (Nat × List Nat)) : Prop where
  hx : x < n
  hy : y < n
  hyx : y ≠ x
  ax : tb A x = true
  ay : tb A y = true
  hl : L.length = n
  uniq : ∀ i, i < n → i ≠ x → tb A i = true → look L i ≠ look L x
  fresh : ∀ q ∈ s, ∀ i, i < n → i ≠ q.1 → look L i ≠ look L q.1
  notin : NotIn x s

theorem zmerge {n x v w : Nat} {L : List Nat} {A : Nat} {s : List (Nat × List Nat)}
    (hx : x < n) (hl : L.length = n) (hv : v < n) (hw : w < n) (hwx : w ≠ x) (haw : tb A w = true)
    (hvx : look L v ≠ look L x)
    (uniq : ∀ i, i < n → i ≠ x → tb A i = true → look L i ≠ look L x)
    (fresh : ∀ q ∈ s, ∀ i, i < n → i ≠ q.1 → look L i ≠ look L q.1)
    (hq : ∀ q ∈ s, q.1 ≠ v ∧ q.1 ≠ w) (hsn : ∀ q ∈ s, q.1 < n) :
    (merge L v w).length = n ∧ look (merge L v w) v = look L v ∧ look (merge L v w) x = look L x ∧
      (∀ i, i < n → i ≠ x → tb A i = true → look (merge L v w) i ≠ look (merge L v w) x) ∧
      (∀ q ∈ s, ∀ i, i < n → i ≠ q.1 → look (merge L v w) i ≠ look (merge L v w) q.1) := by
  have lm : ∀ i, i < n → look (merge L v w) i = if look L i = look L w then look L v else look L i :=
    fun i hi => look_merge L v w i (by rw [hl]; exact hi)
  have hwxl : look L w ≠ look L x := uniq w hw hwx haw
  have ex : look (merge L v w) x = look L x := by
    rw [lm x hx]
    have : ¬ look L x = look L w := fun h => hwxl h.symm
    simp only [this, ↓reduceIte]
  have evv : look (merge L v w) v = look L v := by
    rw [lm v hv]; split <;> simp_all
  refine ⟨(merge_length L v w).trans hl, evv, ex, ?_, ?_⟩
  · intro i hi hix hai
    rw [ex, lm i hi]
    split
    · exact hvx
    · exact uniq i hi hix hai
  · intro q hqs i hi hiq
    have hqn : q.1 < n := hsn q hqs
    have eq : look (merge L v w) q.1 = look L q.1 := by
      rw [lm q.1 hqn]
      have : ¬ look L q.1 = look L w := fun h => fresh q hqs w hw (fun h' => (hq q hqs).2 h'.symm) h.symm
      simp only [this, ↓reduceIte]
    rw [eq, lm i hi]
    split
    · exact fresh q hqs v hv (fun h' => (hq q hqs).1 h'.symm)
    · exact fresh q hqs i hi hiq

theorem zmergeAll {n x v : Nat} {A : Nat} {s : List (Nat × List Nat)} (hx : x < n) (hv : v < n)
    (hqv : ∀ q ∈ s, q.1 ≠ v) (hsn : ∀ q ∈ s, q.1 < n) :
    ∀ (E L : List Nat), (∀ w ∈ E, w < n ∧ w ≠ x ∧ ∀ q ∈ s, q.1 ≠ w) → L.length = n →
    look L v ≠ look L x →
    (∀ i, i < n → i ≠ x → tb A i = true → look L i ≠ look L x) →
    (∀ q ∈ s, ∀ i, i < n → i ≠ q.1 → look L i ≠ look L q.1) →
    (mergeAll A v L E).length = n ∧ look (mergeAll A v L E) v = look L v ∧
      look (mergeAll A v L E) x = look L x ∧
      (∀ i, i < n → i ≠ x → tb A i = true → look (mergeAll A v L E) i ≠ look (mergeAll A v L E) x) ∧
      (∀ q ∈ s, ∀ i, i < n → i ≠ q.1 → look (mergeAll A v L E) i ≠ look (mergeAll A v L E) q.1)
  | [], L, _, hl, _, uniq, fresh => ⟨hl, rfl, rfl, uniq, fresh⟩
  | w :: E, L, hE, hl, hvx, uniq, fresh => by
    have hw := hE w (List.mem_cons_self ..)
    have hE' : ∀ w ∈ E, w < n ∧ w ≠ x ∧ ∀ q ∈ s, q.1 ≠ w := fun w' h' => hE w' (List.mem_cons_of_mem _ h')
    show (mergeAll A v (bif tb A w then merge L v w else L) E).length = n ∧
      look (mergeAll A v (bif tb A w then merge L v w else L) E) v = look L v ∧
      look (mergeAll A v (bif tb A w then merge L v w else L) E) x = look L x ∧
      (∀ i, i < n → i ≠ x → tb A i = true →
        look (mergeAll A v (bif tb A w then merge L v w else L) E) i ≠
          look (mergeAll A v (bif tb A w then merge L v w else L) E) x) ∧
      (∀ q ∈ s, ∀ i, i < n → i ≠ q.1 →
        look (mergeAll A v (bif tb A w then merge L v w else L) E) i ≠
          look (mergeAll A v (bif tb A w then merge L v w else L) E) q.1)
    cases haw : tb A w with
    | false => exact zmergeAll hx hv hqv hsn E L hE' hl hvx uniq fresh
    | true =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := zmerge (s := s) hx hl hv hw.1 hw.2.1 haw hvx uniq fresh
        (fun q hq => ⟨hqv q hq, hw.2.2 q hq⟩) hsn
      obtain ⟨k1, k2, k3, k4, k5⟩ := zmergeAll hx hv hqv hsn E (merge L v w) hE' h1
        (by rw [h2, h3]; exact hvx) h4 h5
      exact ⟨k1, k2.trans h2, k3.trans h3, k4, k5⟩

/-- **A survivor cut off for good.** If `x` survives with a label that no other survivor has, will
not come up again, and some other node `y` survives, no way to finish keeps the survivors
joined. -/
theorem cnt_zero (n x y : Nat) : ∀ (s : List (Nat × List Nat)), StepsLt n s → StepsOk s →
    ∀ (L : List Nat) (A u : Nat), ZRel n x y L A s → cnt n s L A u = []
  | [], _, _, L, A, u, z => by
    show (bif okLeaf n A L then unitAt u else []) = []
    have : okLeaf n A L = false := by
      cases h : okLeaf n A L with
      | false => rfl
      | true =>
        have := (okLeaf_iff n A L).mp h y x z.hy z.hx z.ay z.ax
        exact absurd this (z.uniq y z.hy z.hyx z.ay)
    rw [this]; rfl
  | p :: s, hs, hok, L, A, u, z => by
    have hp := hs p (List.mem_cons_self ..)
    have hs' : StepsLt n s := fun q hq => hs q (List.mem_cons_of_mem _ hq)
    obtain ⟨hpq, _, hok'⟩ := hok
    have hnp := z.notin p (List.mem_cons_self ..)
    have hsn : ∀ q ∈ s, q.1 < n := fun q hq => (hs' q hq).1
    have fresh' : ∀ q ∈ s, ∀ i, i < n → i ≠ q.1 → look L i ≠ look L q.1 :=
      fun q hq => z.fresh q (List.mem_cons_of_mem _ hq)
    have z1 : ZRel n x y L A s := ⟨z.hx, z.hy, z.hyx, z.ax, z.ay, z.hl, z.uniq, fresh', notIn_tail z.notin⟩
    have hvx : look L p.1 ≠ look L x := fun h =>
      z.fresh p (List.mem_cons_self ..) x z.hx (fun h' => hnp.1 h'.symm) h.symm
    obtain ⟨k1, k2, k3, k4, k5⟩ := zmergeAll (A := A) (s := s) z.hx hp.1
      (fun q hq => (hpq q hq).1) hsn p.2 L
      (fun w hw => ⟨hp.2 w hw, fun h => hnp.2 (h ▸ hw), fun q hq he => (hpq q hq).2 (he ▸ hw)⟩)
      z.hl hvx z.uniq fresh'
    have z2 : ZRel n x y (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) s := by
      refine ⟨z.hx, z.hy, z.hyx, by rw [tb_lor_bit, z.ax]; rfl, by rw [tb_lor_bit, z.ay]; rfl, k1, ?_, k5,
        notIn_tail z.notin⟩
      intro i hi hix hai
      rw [tb_lor_bit] at hai
      cases hA : tb A i with
      | true => exact k4 i hi hix hA
      | false =>
        rw [hA, Bool.false_or, decide_eq_true_iff] at hai
        rw [← hai, k2, k3]; exact hvx
    show addL (cnt n s L A (u + 1)) (cnt n s (mergeAll A p.1 L p.2) (Nat.lor A (bit p.1)) u) = []
    rw [cnt_zero n x y s hs' hok' L A (u + 1) z1, cnt_zero n x y s hs' hok' _ _ u z2]
    rfl

/-! ## Canonical labels -/

/-- Index of the first entry equal to `c` (the length if there is none). -/
def firstIdx : List Nat → Nat → Nat
  | [], _ => 0
  | x :: L, c => bif Nat.beq x c then 0 else firstIdx L c + 1

theorem look_firstIdx : ∀ (L : List Nat) (i : Nat), i < L.length → look L (firstIdx L (look L i)) = look L i
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: L, 0, _ => by
    show look (x :: L) (bif Nat.beq x x then 0 else firstIdx L x + 1) = x
    rw [Nat.beq_refl]; rfl
  | x :: L, i + 1, h => by
    show look (x :: L) (bif Nat.beq x (look L i) then 0 else firstIdx L (look L i) + 1) = look L i
    cases hb : Nat.beq x (look L i) with
    | true => exact (beq_true.mp hb)
    | false => exact look_firstIdx L i (Nat.lt_of_succ_lt_succ h)

/-- Every node gets the position of the first node with its label: a labelling that depends only
on the grouping. -/
def canon (L : List Nat) : List Nat := L.map (firstIdx L)

theorem canon_length (L : List Nat) : (canon L).length = L.length := List.length_map _

theorem grp_canon {n : Nat} {L : List Nat} (hl : L.length = n) : Grp n L (canon L) := by
  intro i j hi hj
  have li : look (canon L) i = firstIdx L (look L i) := look_map' L i (by omega)
  have lj : look (canon L) j = firstIdx L (look L j) := look_map' L j (by omega)
  rw [li, lj]
  constructor
  · intro h; rw [h]
  · intro h
    rw [← look_firstIdx L i (by omega), ← look_firstIdx L j (by omega), h]
where
  look_map' : ∀ (L : List Nat) (i : Nat), i < L.length → look (canon L) i = firstIdx L (look L i) :=
    fun L i hi => look_map_aux (firstIdx L) L i hi
  look_map_aux (f : Nat → Nat) : ∀ (M : List Nat) (i : Nat), i < M.length → look (M.map f) i = f (look M i)
    | [], i, h => absurd h (Nat.not_lt_zero i)
    | _ :: _, 0, _ => rfl
    | _ :: M, i + 1, h => look_map_aux f M i (Nat.lt_of_succ_lt_succ h)

/-! ## Normalising a state after a step -/

/-- Outcome of a normalisation: the check fails, no way to finish, or an equivalent state. -/
inductive Res (σ : Type) where
  | bad : Res σ
  | zero : Res σ
  | ok : σ → Res σ

/-- No entry equals `c`. -/
def freshB (c : Nat) : List Nat → Bool
  | [] => true
  | x :: L => !Nat.beq x c && freshB c L

theorem freshB_spec (c : Nat) : ∀ (L : List Nat), freshB c L = true → ∀ i, i < L.length → look L i ≠ c
  | [], _, i, h => absurd h (Nat.not_lt_zero i)
  | x :: L, h, 0, _ => by
    simp only [freshB, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact beq_false.mp h.1
  | x :: L, h, i + 1, hi => by
    simp only [freshB, Bool.and_eq_true] at h
    exact freshB_spec c L h.2 i (Nat.lt_of_succ_lt_succ hi)

/-- Every node in `fut` has a label of its own (among the nodes below `n`). -/
def futFreshB (n : Nat) (L : List Nat) (fut : List Nat) : Bool :=
  fut.all fun q => allBelow (fun i => Nat.beq i q || !Nat.beq (look L i) (look L q)) n

theorem futFreshB_spec {n : Nat} {L : List Nat} {fut : List Nat} (h : futFreshB n L fut = true) :
    ∀ q ∈ fut, ∀ i, i < n → i ≠ q → look L i ≠ look L q := by
  intro q hq i hi hiq
  have h1 := (List.all_eq_true.mp h) q hq
  have h2 := (allBelow_iff _ n).mp h1 i hi
  rw [Bool.or_eq_true, beq_true] at h2
  rcases h2 with h3 | h3
  · exact absurd h3 hiq
  · rw [Bool.not_eq_true', beq_false] at h3; exact h3

/-- Retire node `x`: its neighbours are all processed. Failed: nothing to do. Surviving with a
fellow survivor of the same label: make it failed, with the fresh label `n + x`. Surviving alone:
no way to finish if another node survives, otherwise nothing to do. -/
def retire1 (n : Nat) (s : List (Nat × List Nat)) (x : Nat) (st : List Nat × Nat) : Res (List Nat × Nat) :=
  bif !tb st.2 x then .ok st
  else match findBelow (fun z => !Nat.beq z x && tb st.2 z && Nat.beq (look st.1 z) (look st.1 x)) n with
  | some _ =>
    bif freshB (n + x) st.1 then .ok (setAt st.1 x (n + x), Nat.xor st.2 (bit x)) else .bad
  | none =>
    match findBelow (fun y => !Nat.beq y x && tb st.2 y) n with
    | some _ => bif futFreshB n st.1 (s.map (·.1)) then .zero else .bad
    | none => .ok st

def retireAll (n : Nat) (s : List (Nat × List Nat)) : List Nat → List Nat × Nat → Res (List Nat × Nat)
  | [], st => .ok st
  | x :: R, st =>
    match retire1 n s x st with
    | .ok st' => retireAll n s R st'
    | .zero => .zero
    | .bad => .bad

/-- Retire the nodes `R`, then rename the labels canonically. -/
def nrm (n : Nat) (s : List (Nat × List Nat)) (R : List Nat) (st : List Nat × Nat) : Res (List Nat × Nat) :=
  match retireAll n s R st with
  | .ok st' => .ok (canon st'.1, st'.2)
  | .zero => .zero
  | .bad => .bad

theorem retire1_sound (n : Nat) (s : List (Nat × List Nat)) (hs : StepsLt n s) (hok : StepsOk s)
    (x : Nat) (hx : x < n) (hn : NotIn x s) (st : List Nat × Nat) (hl : st.1.length = n) :
    (∀ st', retire1 n s x st = .ok st' → st'.1.length = n ∧ ∀ u, cnt n s st.1 st.2 u = cnt n s st'.1 st'.2 u) ∧
    (retire1 n s x st = .zero → ∀ u, cnt n s st.1 st.2 u = []) := by
  obtain ⟨L, A⟩ := st
  simp only at hl
  unfold retire1
  simp only
  cases hax : tb A x with
  | false =>
    refine ⟨fun st' h => ?_, fun h => ?_⟩
    · simp only [Bool.not_false, Bool.cond_true] at h
      cases h; exact ⟨hl, fun _ => rfl⟩
    · simp at h
  | true =>
    simp only [Bool.not_true, Bool.cond_false]
    cases hsh : findBelow (fun z => !Nat.beq z x && tb A z && Nat.beq (look L z) (look L x)) n with
    | some z =>
      obtain ⟨hz, hz2⟩ := findBelow_some _ n z hsh
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false, beq_true] at hz2
      obtain ⟨⟨hzx, hzA⟩, hzl⟩ := hz2
      simp only
      cases hf : freshB (n + x) L with
      | false => exact ⟨fun st' h => by simp at h, fun h => by simp at h⟩
      | true =>
        refine ⟨fun st' h => ?_, fun h => by simp at h⟩
        simp only [Bool.cond_true] at h
        cases h
        refine ⟨(setAt_length L x (n + x)).trans hl, fun u => cnt_retRel n x s hs hn _ _ _ _ u ?_⟩
        have lset : ∀ j, look (setAt L x (n + x)) j = if j = x then n + x else look L j :=
          fun j => look_setAt L x (n + x) j (by omega)
        refine ⟨hx, hl, (setAt_length L x (n + x)).trans hl, ?_, ?_, hax, ?_, ⟨z, hz, hzx, hzA, hzl⟩, ?_⟩
        · intro i _ hix; rw [lset i]; simp only [hix, ↓reduceIte]
        · intro i hix; rw [tb_xor_bit, decide_eq_false (fun h => hix h.symm)]; simp
        · rw [tb_xor_bit, hax]; simp
        · intro i hi hix
          rw [lset i, lset x]
          simp only [hix, ↓reduceIte]
          exact freshB_spec (n + x) L hf i (by omega)
    | none =>
      have huniq : ∀ i, i < n → i ≠ x → tb A i = true → look L i ≠ look L x := by
        intro i hi hix hai he
        have := findBelow_none _ n hsh i hi
        rw [(beq_false).mpr hix, hai, (beq_true).mpr he] at this
        exact absurd this (by decide)
      simp only
      cases hoth : findBelow (fun y => !Nat.beq y x && tb A y) n with
      | none =>
        exact ⟨fun st' h => by cases h; exact ⟨hl, fun _ => rfl⟩, fun h => by simp at h⟩
      | some y =>
        obtain ⟨hy, hy2⟩ := findBelow_some _ n y hoth
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false] at hy2
        simp only
        cases hff : futFreshB n L (s.map (·.1)) with
        | false => exact ⟨fun st' h => by simp at h, fun h => by simp at h⟩
        | true =>
          refine ⟨fun st' h => by simp at h, fun _ u => cnt_zero n x y s hs hok L A u ?_⟩
          refine ⟨hx, hy, hy2.1, hax, hy2.2, hl, huniq, ?_, hn⟩
          intro q hq i hi hiq
          exact futFreshB_spec hff q.1 (List.mem_map_of_mem hq) i hi hiq

theorem retireAll_sound (n : Nat) (s : List (Nat × List Nat)) (hs : StepsLt n s) (hok : StepsOk s) :
    ∀ (R : List Nat), (∀ x ∈ R, x < n ∧ NotIn x s) → ∀ (st : List Nat × Nat), st.1.length = n →
    (∀ st', retireAll n s R st = .ok st' → st'.1.length = n ∧ ∀ u, cnt n s st.1 st.2 u = cnt n s st'.1 st'.2 u) ∧
    (retireAll n s R st = .zero → ∀ u, cnt n s st.1 st.2 u = [])
  | [], _, st, hl => ⟨fun st' h => by cases h; exact ⟨hl, fun _ => rfl⟩, fun h => by simp [retireAll] at h⟩
  | x :: R, hR, st, hl => by
    have hx := hR x (List.mem_cons_self ..)
    have hR' : ∀ y ∈ R, y < n ∧ NotIn y s := fun y hy => hR y (List.mem_cons_of_mem _ hy)
    obtain ⟨h1, h2⟩ := retire1_sound n s hs hok x hx.1 hx.2 st hl
    unfold retireAll
    cases hr : retire1 n s x st with
    | bad => exact ⟨fun st' h => by simp at h, fun h => by simp at h⟩
    | zero => exact ⟨fun st' h => by simp at h, fun _ u => h2 hr u⟩
    | ok st1 =>
      obtain ⟨hl1, he1⟩ := h1 st1 hr
      obtain ⟨k1, k2⟩ := retireAll_sound n s hs hok R hR' st1 hl1
      simp only
      exact ⟨fun st' h => ⟨(k1 st' h).1, fun u => (he1 u).trans ((k1 st' h).2 u)⟩,
        fun h u => (he1 u).trans (k2 h u)⟩

/-- The retired nodes of a step, as checked once per step. -/
def RetOk (n : Nat) (s : List (Nat × List Nat)) (R : List Nat) : Prop := ∀ x ∈ R, x < n ∧ NotIn x s

theorem nrm_ok (n : Nat) (s : List (Nat × List Nat)) (hs : StepsLt n s) (hok : StepsOk s)
    (R : List Nat) (hR : RetOk n s R) (st st' : List Nat × Nat) (hl : st.1.length = n)
    (h : nrm n s R st = .ok st') : gv n s st = gv n s st' := by
  obtain ⟨k1, _⟩ := retireAll_sound n s hs hok R hR st hl
  unfold nrm at h
  cases hr : retireAll n s R st with
  | bad => rw [hr] at h; simp at h
  | zero => rw [hr] at h; simp at h
  | ok st1 =>
    rw [hr] at h
    simp only [Res.ok.injEq] at h
    obtain ⟨hl1, he⟩ := k1 st1 hr
    rw [← h]
    show gen (cnt n s st.1 st.2 0) = gen (cnt n s (canon st1.1) st1.2 0)
    rw [he 0, cnt_congr n s hs st1.1 (canon st1.1) st1.2 0 hl1 ((canon_length _).trans hl1) (grp_canon hl1)]

theorem nrm_zero (n : Nat) (s : List (Nat × List Nat)) (hs : StepsLt n s) (hok : StepsOk s)
    (R : List Nat) (hR : RetOk n s R) (st : List Nat × Nat) (hl : st.1.length = n)
    (h : nrm n s R st = .zero) : gv n s st = 0 := by
  obtain ⟨_, k2⟩ := retireAll_sound n s hs hok R hR st hl
  unfold nrm at h
  cases hr : retireAll n s R st with
  | bad => rw [hr] at h; simp at h
  | ok _ => rw [hr] at h; simp at h
  | zero =>
    show gen (cnt n s st.1 st.2 0) = 0
    rw [k2 hr 0]; rfl

/-! ## Checked tables (general part) -/

theorem lt_of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.le_of_ble_eq_true h


/-- Field `j` of width `w` of the number `T`. -/
def rd (T w j : Nat) : Nat := Nat.land (Nat.shiftRight T (Nat.mul w j)) (Nat.sub (Nat.shiftLeft 1 w) 1)

/-- Every row `j < m` of the table: the value of the state read from the key is the value field. -/
def Tab {σ : Type} (val : σ → Nat) (dec : Nat → σ) (KT VT wk wv m : Nat) : Prop :=
  ∀ j, j < m → val (dec (rd KT wk j)) = rd VT wv j

/-- The value a hint points to: `0` for "no way to finish", `h` for row `h - 1`. -/
def hval (VT wv h : Nat) : Nat := bif Nat.beq h 0 then 0 else rd VT wv (h - 1)

/-- The normalised successor `r` is the row named by the hint `h` (or "no way to finish"). -/
def succB {σ : Type} (eqB : σ → σ → Bool) (dec : Nat → σ) (KT wk m h : Nat) : Res σ → Bool
  | .bad => false
  | .zero => Nat.beq h 0
  | .ok x => !Nat.beq h 0 && Nat.blt (h - 1) m && eqB (dec (rd KT wk (h - 1))) x

theorem succB_sound {σ : Type} {eqB : σ → σ → Bool} (heq : ∀ a b, eqB a b = true → a = b)
    {dec : Nat → σ} {val : σ → Nat} {KT VT wk wv m : Nat} (hT : Tab val dec KT VT wk wv m)
    {x : σ} {r : Res σ} (hz : r = .zero → val x = 0) (hok : ∀ y, r = .ok y → val x = val y)
    {h : Nat} (hb : succB eqB dec KT wk m h r = true) : val x = hval VT wv h := by
  cases r with
  | bad => simp [succB] at hb
  | zero =>
    have h0 : h = 0 := beq_true.mp hb
    rw [hz rfl, h0]; rfl
  | ok y =>
    simp only [succB, Bool.and_eq_true, Bool.not_eq_true'] at hb
    obtain ⟨⟨h1, h2⟩, h3⟩ := hb
    have hm : h - 1 < m := lt_of_blt h2
    have hy := heq _ _ h3
    rw [hok y rfl, ← hy, hT (h - 1) hm]
    show rd VT wv (h - 1) = bif Nat.beq h 0 then 0 else rd VT wv (h - 1)
    rw [h1]; rfl

/-- The check of row `j` of the table before a step against the table after it. -/
def rowB {σ : Type} (eqB : σ → σ → Bool) (dec : Nat → σ) (fl sv : σ → σ) (nr : σ → Res σ)
    (KP VP wvP KT VT wk wv m HT wh j : Nat) : Bool :=
  succB eqB dec KT wk m (rd HT wh (2 * j)) (nr (fl (dec (rd KP wk j)))) &&
  succB eqB dec KT wk m (rd HT wh (2 * j + 1)) (nr (sv (dec (rd KP wk j)))) &&
  Nat.beq (rd VP wvP j) (BB * hval VT wv (rd HT wh (2 * j)) + hval VT wv (rd HT wh (2 * j + 1)))

/-- `f j` for `j = a, …, a + k - 1`. -/
def chk (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | a, k + 1 => f a && chk f (a + 1) k

theorem chk_spec (f : Nat → Bool) : ∀ (a k : Nat), chk f a k = true → ∀ j, a ≤ j → j < a + k → f j = true
  | _, 0, _, j, h1, h2 => absurd h2 (by omega)
  | a, k + 1, h, j, h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h
    by_cases hj : j = a
    · rw [hj]; exact h.1
    · exact chk_spec f (a + 1) k h.2 j (by omega) (by omega)

theorem chk_join (f : Nat → Bool) : ∀ (a k k' : Nat), chk f a k = true → chk f (a + k) k' = true →
    chk f a (k + k') = true
  | a, 0, k', _, h => by rw [Nat.add_zero] at h; rw [Nat.zero_add]; exact h
  | a, k + 1, k', h1, h2 => by
    simp only [chk, Bool.and_eq_true] at h1
    rw [Nat.add_right_comm]
    simp only [chk, Bool.and_eq_true]
    exact ⟨h1.1, chk_join f (a + 1) k k' h1.2 (by rw [Nat.add_assoc, Nat.add_comm 1 k]; exact h2)⟩

/-- **One step of the table method.** If the table after the step is right and every row before
the step passes `rowB`, the table before the step is right. -/
theorem tab_step {σ : Type} (eqB : σ → σ → Bool) (heq : ∀ a b, eqB a b = true → a = b)
    (dec : Nat → σ) (fl sv : σ → σ) (nr : σ → Res σ) (val val' : σ → Nat) (inv : σ → Prop)
    (hdec : ∀ K, inv (dec K)) (hfl : ∀ x, inv x → inv (fl x)) (hsv : ∀ x, inv x → inv (sv x))
    (hrec : ∀ x, val x = BB * val' (fl x) + val' (sv x))
    (hz : ∀ x, inv x → nr x = .zero → val' x = 0) (hok : ∀ x y, inv x → nr x = .ok y → val' x = val' y)
    (KP VP wvP KT VT wk wv m HT wh mP : Nat) (hT : Tab val' dec KT VT wk wv m)
    (hc : chk (rowB eqB dec fl sv nr KP VP wvP KT VT wk wv m HT wh) 0 mP = true) :
    Tab val dec KP VP wk wvP mP := by
  intro j hj
  have hr := chk_spec _ 0 mP hc j (Nat.zero_le j) (by omega)
  simp only [rowB, Bool.and_eq_true] at hr
  obtain ⟨⟨h1, h2⟩, h3⟩ := hr
  have x0 := dec (rd KP wk j)
  have e1 := succB_sound heq hT (x := fl (dec (rd KP wk j))) (r := nr (fl (dec (rd KP wk j))))
    (fun h => hz _ (hfl _ (hdec _)) h) (fun y h => hok _ y (hfl _ (hdec _)) h) h1
  have e2 := succB_sound heq hT (x := sv (dec (rd KP wk j))) (r := nr (sv (dec (rd KP wk j))))
    (fun h => hz _ (hsv _ (hdec _)) h) (fun y h => hok _ y (hsv _ (hdec _)) h) h2
  rw [hrec, e1, e2, beq_true.mp h3]

/-- The table after the last step: the value field is the value of the state with no steps left. -/
theorem tab_final {σ : Type} (dec : Nat → σ) (val : σ → Nat) (leaf : σ → Nat)
    (hleaf : ∀ x, val x = leaf x) (KT VT wk wv m : Nat)
    (hc : chk (fun j => Nat.beq (rd VT wv j) (leaf (dec (rd KT wk j)))) 0 m = true) :
    Tab val dec KT VT wk wv m := by
  intro j hj
  have := chk_spec _ 0 m hc j (Nat.zero_le j) (by omega)
  rw [hleaf, (beq_true.mp this)]

/-! ## Checked tables for `cnt` -/

/-- The fields `0 … k - 1` of width `b` (mask `mk = 2 ^ b - 1`). -/
def unpackF (b mk : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, K => Nat.land K mk :: unpackF b mk k (Nat.shiftRight K b)

theorem unpackF_length (b mk : Nat) : ∀ k K, (unpackF b mk k K).length = k
  | 0, _ => rfl
  | k + 1, K => congrArg (· + 1) (unpackF_length b mk k (Nat.shiftRight K b))

/-- A key: `n` labels of `b` bits, then the mask of survivors. -/
def decL (n b mk K : Nat) : List Nat × Nat := (unpackF b mk n K, Nat.shiftRight K (n * b))

def eqL (x y : List Nat × Nat) : Bool := leqB x.1 y.1 && Nat.beq x.2 y.2

theorem eqL_sound : ∀ x y, eqL x y = true → x = y := by
  intro x y h
  simp only [eqL, Bool.and_eq_true] at h
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at h
  rw [eq_of_leqB h.1, beq_true.mp h.2]

/-- Step with node `v`, earlier neighbours `E`: the state after "survives". -/
def svL (v : Nat) (E : List Nat) (x : List Nat × Nat) : List Nat × Nat :=
  (mergeAll x.2 v x.1 E, Nat.lor x.2 (bit v))

def rowL (n b mk v : Nat) (E R : List Nat) (s : List (Nat × List Nat)) (KP VP wvP KT VT wv m HT wh : Nat) :
    Nat → Bool :=
  rowB eqL (decL n b mk) id (svL v E) (nrm n s R) KP VP wvP KT VT (n * b + n) wv m HT wh

theorem tabL_step (n b mk v : Nat) (E R : List Nat) (s : List (Nat × List Nat))
    (hs : StepsLt n s) (hok : StepsOk s) (hR : RetOk n s R)
    (KP VP wvP KT VT wv m HT wh mP : Nat)
    (hT : Tab (gv n s) (decL n b mk) KT VT (n * b + n) wv m)
    (hc : chk (rowL n b mk v E R s KP VP wvP KT VT wv m HT wh) 0 mP = true) :
    Tab (gv n ((v, E) :: s)) (decL n b mk) KP VP (n * b + n) wvP mP :=
  tab_step eqL eqL_sound (decL n b mk) id (svL v E) (nrm n s R) (gv n ((v, E) :: s)) (gv n s)
    (fun x => x.1.length = n) (fun K => unpackF_length b mk n K) (fun _ h => h)
    (fun x h => (mergeAll_length x.2 v E x.1).trans h) (fun x => gv_cons n v E s x)
    (fun x hl h => nrm_zero n s hs hok R hR x hl h) (fun x y hl h => nrm_ok n s hs hok R hR x y hl h)
    KP VP wvP KT VT (n * b + n) wv m HT wh mP hT hc

theorem tabL_final (n b mk KT VT wv m : Nat)
    (hc : chk (fun j => Nat.beq (rd VT wv j)
      (bif okLeaf n (decL n b mk (rd KT (n * b + n) j)).2 (decL n b mk (rd KT (n * b + n) j)).1 then 1 else 0))
      0 m = true) :
    Tab (gv n []) (decL n b mk) KT VT (n * b + n) wv m :=
  tab_final (decL n b mk) (gv n []) (fun x => bif okLeaf n x.2 x.1 then 1 else 0) (fun x => gv_nil n x)
    KT VT (n * b + n) wv m hc

/-! ## Checks of the step lists -/

def memB (x : Nat) : List Nat → Bool
  | [] => false
  | y :: L => Nat.beq y x || memB x L

theorem memB_of_mem {x : Nat} : ∀ {L : List Nat}, x ∈ L → memB x L = true
  | [], h => absurd h (List.not_mem_nil)
  | y :: L, h => by
    rcases List.mem_cons.mp h with h1 | h1
    · simp only [memB, Bool.or_eq_true]; left; rw [h1]; exact Nat.beq_refl y
    · simp only [memB, Bool.or_eq_true]; right; exact memB_of_mem h1

def stepsLtB (n : Nat) (s : List (Nat × List Nat)) : Bool :=
  s.all fun p => Nat.blt p.1 n && p.2.all fun w => Nat.blt w n

theorem stepsLt_of (n : Nat) (s : List (Nat × List Nat)) (h : stepsLtB n s = true) : StepsLt n s := by
  intro p hp
  have := (List.all_eq_true.mp h) p hp
  simp only [Bool.and_eq_true] at this
  exact ⟨lt_of_blt this.1,
    fun w hw => lt_of_blt ((List.all_eq_true.mp this.2) w hw)⟩

def stepsOkB : List (Nat × List Nat) → Bool
  | [] => true
  | p :: s => (s.all fun q => !Nat.beq q.1 p.1 && !memB q.1 p.2) && !memB p.1 p.2 && stepsOkB s

theorem stepsOk_of : ∀ (s : List (Nat × List Nat)), stepsOkB s = true → StepsOk s
  | [], _ => trivial
  | p :: s, h => by
    simp only [stepsOkB, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    refine ⟨fun q hq => ?_, fun hm => ?_, stepsOk_of s h3⟩
    · have := (List.all_eq_true.mp h1) q hq
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact ⟨beq_false.mp this.1, fun hm => by rw [memB_of_mem hm] at this; exact absurd this.2 (by decide)⟩
    · rw [memB_of_mem hm] at h2; exact absurd h2 (by decide)

def retOkB (n : Nat) (s : List (Nat × List Nat)) (R : List Nat) : Bool :=
  R.all fun x => Nat.blt x n && s.all fun p => !Nat.beq p.1 x && !memB x p.2

theorem retOk_of (n : Nat) (s : List (Nat × List Nat)) (R : List Nat) (h : retOkB n s R = true) :
    RetOk n s R := by
  intro x hx
  have := (List.all_eq_true.mp h) x hx
  simp only [Bool.and_eq_true] at this
  refine ⟨lt_of_blt this.1, fun p hp => ?_⟩
  have h2 := (List.all_eq_true.mp this.2) p hp
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h2
  exact ⟨beq_false.mp h2.1, fun hm => by rw [memB_of_mem hm] at h2; exact absurd h2.2 (by decide)⟩

/-! ## The counter for "every failed node keeps a surviving neighbour" -/

/-- Some node of `E` survives. -/
def anyAlive (Al : Nat) : List Nat → Bool
  | [] => false
  | w :: E => tb Al w || anyAlive Al E

/-- Clear the bits of `E`. -/
def clearAll : Nat → List Nat → Nat
  | Un, [] => Un
  | Un, w :: E => clearAll (bif tb Un w then Nat.xor Un (bit w) else Un) E

/-- State: `Al` the surviving nodes, `Un` the failed nodes with no surviving neighbour so far.
Entry `k`: the number of ways with `u` plus the failed remaining nodes equal to `k` such that in
the end every failed node has a surviving neighbour. -/
def cntS : List (Nat × List Nat) → Nat → Nat → Nat → List Nat
  | [], _, Un, u => bif Nat.beq Un 0 then unitAt u else []
  | p :: s, Al, Un, u =>
    addL (cntS s Al (bif anyAlive Al p.2 then Un else Nat.lor Un (bit p.1)) (u + 1))
      (cntS s (Nat.lor Al (bit p.1)) (clearAll Un p.2) u)

theorem gen_cntS_succ : ∀ (s : List (Nat × List Nat)) (Al Un u : Nat),
    gen (cntS s Al Un (u + 1)) = BB * gen (cntS s Al Un u)
  | [], Al, Un, u => by
    show gen (bif Nat.beq Un 0 then unitAt (u + 1) else []) = BB * gen (bif Nat.beq Un 0 then unitAt u else [])
    cases Nat.beq Un 0
    · rfl
    · show gen (unitAt (u + 1)) = BB * gen (unitAt u)
      rw [gen_unitAt, gen_unitAt, Nat.pow_succ, Nat.mul_comm]
  | p :: s, Al, Un, u => by
    show gen (addL (cntS s Al (bif anyAlive Al p.2 then Un else Nat.lor Un (bit p.1)) (u + 1 + 1))
        (cntS s (Nat.lor Al (bit p.1)) (clearAll Un p.2) (u + 1)))
      = BB * gen (addL (cntS s Al (bif anyAlive Al p.2 then Un else Nat.lor Un (bit p.1)) (u + 1))
        (cntS s (Nat.lor Al (bit p.1)) (clearAll Un p.2) u))
    rw [gen_addL, gen_addL, gen_cntS_succ s Al _ (u + 1),
      gen_cntS_succ s (Nat.lor Al (bit p.1)) (clearAll Un p.2) u, Nat.mul_add]

def gvS (s : List (Nat × List Nat)) (st : Nat × Nat) : Nat := gen (cntS s st.1 st.2 0)

/-- Step with node `v`, earlier neighbours `E`: the states after "fails" and "survives". -/
def flS (v : Nat) (E : List Nat) (x : Nat × Nat) : Nat × Nat :=
  (x.1, bif anyAlive x.1 E then x.2 else Nat.lor x.2 (bit v))

def svS (v : Nat) (E : List Nat) (x : Nat × Nat) : Nat × Nat :=
  (Nat.lor x.1 (bit v), clearAll x.2 E)

theorem gvS_cons (v : Nat) (E : List Nat) (s : List (Nat × List Nat)) (st : Nat × Nat) :
    gvS ((v, E) :: s) st = BB * gvS s (flS v E st) + gvS s (svS v E st) := by
  show gen (addL (cntS s st.1 (bif anyAlive st.1 E then st.2 else Nat.lor st.2 (bit v)) (0 + 1))
    (cntS s (Nat.lor st.1 (bit v)) (clearAll st.2 E) 0)) = _
  rw [gen_addL, gen_cntS_succ]
  rfl

theorem gvS_nil (st : Nat × Nat) : gvS [] st = bif Nat.beq st.2 0 then 1 else 0 := by
  show gen (bif Nat.beq st.2 0 then unitAt 0 else []) = _
  cases Nat.beq st.2 0 <;> rfl

theorem tb_clearAll (x : Nat) : ∀ (E : List Nat) (Un : Nat), x ∉ E → tb (clearAll Un E) x = tb Un x
  | [], _, _ => rfl
  | w :: E, Un, h => by
    have hwx : w ≠ x := fun he => h (he ▸ List.mem_cons_self ..)
    have hE : x ∉ E := fun hm => h (List.mem_cons_of_mem _ hm)
    show tb (clearAll (bif tb Un w then Nat.xor Un (bit w) else Un) E) x = tb Un x
    rw [tb_clearAll x E _ hE]
    cases tb Un w
    · rfl
    · show tb (Nat.xor Un (bit w)) x = tb Un x
      rw [tb_xor_bit, decide_eq_false hwx, Bool.xor_false]

theorem anyAlive_congr (x : Nat) : ∀ (E : List Nat) (Al Al' : Nat), x ∉ E → (∀ i, i ≠ x → tb Al i = tb Al' i) →
    anyAlive Al E = anyAlive Al' E
  | [], _, _, _, _ => rfl
  | w :: E, Al, Al', h, ht => by
    have hwx : w ≠ x := fun he => h (he ▸ List.mem_cons_self ..)
    have hE : x ∉ E := fun hm => h (List.mem_cons_of_mem _ hm)
    show (tb Al w || anyAlive Al E) = (tb Al' w || anyAlive Al' E)
    rw [ht w hwx, anyAlive_congr x E Al Al' hE ht]

/-- A failed node that will get no further neighbours and has no surviving one: no way to finish. -/
theorem cntS_zero (x : Nat) : ∀ (s : List (Nat × List Nat)), NotIn x s → ∀ (Al Un u : Nat),
    tb Un x = true → cntS s Al Un u = []
  | [], _, Al, Un, u, h => by
    show (bif Nat.beq Un 0 then unitAt u else []) = []
    have : Nat.beq Un 0 = false := by
      cases hb : Nat.beq Un 0 with
      | false => rfl
      | true =>
        rw [beq_true.mp hb, tb_eq, Nat.zero_testBit] at h; exact absurd h (by decide)
    rw [this]; rfl
  | p :: s, hn, Al, Un, u, h => by
    have hnp := hn p (List.mem_cons_self ..)
    have hn' := notIn_tail hn
    show addL (cntS s Al (bif anyAlive Al p.2 then Un else Nat.lor Un (bit p.1)) (u + 1))
      (cntS s (Nat.lor Al (bit p.1)) (clearAll Un p.2) u) = []
    have h1 : tb (bif anyAlive Al p.2 then Un else Nat.lor Un (bit p.1)) x = true := by
      cases anyAlive Al p.2
      · show tb (Nat.lor Un (bit p.1)) x = true
        rw [tb_lor_bit, h]; rfl
      · exact h
    rw [cntS_zero x s hn' Al _ (u + 1) h1,
      cntS_zero x s hn' _ _ u (by rw [tb_clearAll x p.2 Un hnp.2]; exact h)]
    rfl

/-- Whether a node without further neighbours survives does not matter. -/
theorem cntS_congr (x : Nat) : ∀ (s : List (Nat × List Nat)), NotIn x s → ∀ (Al Al' Un u : Nat),
    (∀ i, i ≠ x → tb Al i = tb Al' i) → cntS s Al Un u = cntS s Al' Un u
  | [], _, _, _, _, _, _ => rfl
  | p :: s, hn, Al, Al', Un, u, ht => by
    have hnp := hn p (List.mem_cons_self ..)
    have hn' := notIn_tail hn
    show addL (cntS s Al (bif anyAlive Al p.2 then Un else Nat.lor Un (bit p.1)) (u + 1))
      (cntS s (Nat.lor Al (bit p.1)) (clearAll Un p.2) u)
      = addL (cntS s Al' (bif anyAlive Al' p.2 then Un else Nat.lor Un (bit p.1)) (u + 1))
      (cntS s (Nat.lor Al' (bit p.1)) (clearAll Un p.2) u)
    rw [anyAlive_congr x p.2 Al Al' hnp.2 ht, cntS_congr x s hn' Al Al' _ (u + 1) ht,
      cntS_congr x s hn' (Nat.lor Al (bit p.1)) (Nat.lor Al' (bit p.1)) _ u
        (fun i hi => by rw [tb_lor_bit, tb_lor_bit, ht i hi])]

/-- Retire node `x`: unseen failed node: no way to finish; otherwise forget whether it survives. -/
def retireS1 (x : Nat) (st : Nat × Nat) : Res (Nat × Nat) :=
  bif tb st.2 x then .zero else .ok (bif tb st.1 x then Nat.xor st.1 (bit x) else st.1, st.2)

def nrmS : List Nat → Nat × Nat → Res (Nat × Nat)
  | [], st => .ok st
  | x :: R, st =>
    match retireS1 x st with
    | .ok st' => nrmS R st'
    | .zero => .zero
    | .bad => .bad

theorem nrmS_sound (s : List (Nat × List Nat)) : ∀ (R : List Nat), (∀ x ∈ R, NotIn x s) → ∀ (st : Nat × Nat),
    (∀ st', nrmS R st = .ok st' → gvS s st = gvS s st') ∧ (nrmS R st = .zero → gvS s st = 0)
  | [], _, st => ⟨fun st' h => by cases h; rfl, fun h => by simp [nrmS] at h⟩
  | x :: R, hR, st => by
    have hx := hR x (List.mem_cons_self ..)
    have hR' : ∀ y ∈ R, NotIn y s := fun y hy => hR y (List.mem_cons_of_mem _ hy)
    unfold nrmS retireS1
    cases hu : tb st.2 x with
    | true =>
      refine ⟨fun st' h => by simp at h, fun _ => ?_⟩
      show gen (cntS s st.1 st.2 0) = 0
      rw [cntS_zero x s hx st.1 st.2 0 hu]; rfl
    | false =>
      simp only [Bool.cond_false]
      have e : gvS s st = gvS s (bif tb st.1 x then Nat.xor st.1 (bit x) else st.1, st.2) := by
        show gen (cntS s st.1 st.2 0) = gen (cntS s (bif tb st.1 x then Nat.xor st.1 (bit x) else st.1) st.2 0)
        rw [cntS_congr x s hx st.1 _ st.2 0]
        intro i hi
        cases tb st.1 x
        · rfl
        · show tb st.1 i = tb (Nat.xor st.1 (bit x)) i
          rw [tb_xor_bit, decide_eq_false (fun h => hi h.symm), Bool.xor_false]
      obtain ⟨k1, k2⟩ := nrmS_sound s R hR' (bif tb st.1 x then Nat.xor st.1 (bit x) else st.1, st.2)
      exact ⟨fun st' h => e.trans (k1 st' h), fun h => e.trans (k2 h)⟩

/-- A key: the mask of survivors (`n` bits), then the mask of unseen failed nodes. -/
def decS (n mk K : Nat) : Nat × Nat := (Nat.land K mk, Nat.shiftRight K n)

def eqS (x y : Nat × Nat) : Bool := Nat.beq x.1 y.1 && Nat.beq x.2 y.2

theorem eqS_sound : ∀ x y, eqS x y = true → x = y := by
  intro x y h
  simp only [eqS, Bool.and_eq_true] at h
  obtain ⟨x1, x2⟩ := x
  obtain ⟨y1, y2⟩ := y
  simp only at h
  rw [beq_true.mp h.1, beq_true.mp h.2]

def rowS (n mk v : Nat) (E R : List Nat) (KP VP wvP KT VT wv m HT wh : Nat) : Nat → Bool :=
  rowB eqS (decS n mk) (flS v E) (svS v E) (nrmS R) KP VP wvP KT VT (2 * n) wv m HT wh

theorem tabS_step (n mk v : Nat) (E R : List Nat) (s : List (Nat × List Nat)) (hR : RetOk n s R)
    (KP VP wvP KT VT wv m HT wh mP : Nat)
    (hT : Tab (gvS s) (decS n mk) KT VT (2 * n) wv m)
    (hc : chk (rowS n mk v E R KP VP wvP KT VT wv m HT wh) 0 mP = true) :
    Tab (gvS ((v, E) :: s)) (decS n mk) KP VP (2 * n) wvP mP :=
  have hR' : ∀ x ∈ R, NotIn x s := fun x hx => (hR x hx).2
  tab_step eqS eqS_sound (decS n mk) (flS v E) (svS v E) (nrmS R) (gvS ((v, E) :: s)) (gvS s)
    (fun _ => True) (fun _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial) (fun x => gvS_cons v E s x)
    (fun x _ h => (nrmS_sound s R hR' x).2 h) (fun x y _ h => (nrmS_sound s R hR' x).1 y h)
    KP VP wvP KT VT (2 * n) wv m HT wh mP hT hc

theorem tabS_final (n mk KT VT wv m : Nat)
    (hc : chk (fun j => Nat.beq (rd VT wv j) (bif Nat.beq (decS n mk (rd KT (2 * n) j)).2 0 then 1 else 0))
      0 m = true) :
    Tab (gvS []) (decS n mk) KT VT (2 * n) wv m :=
  tab_final (decS n mk) (gvS []) (fun x => bif Nat.beq x.2 0 then 1 else 0) (fun x => gvS_nil x)
    KT VT (2 * n) wv m hc

end NodeCount
end RelCount
