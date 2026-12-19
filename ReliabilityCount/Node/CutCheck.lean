/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
A kernel-checkable test that a graph stays connected after a set of nodes is removed, and a
verified walk over all node sets of a given size. Core Lean only (no Mathlib): node sets and
neighbourhoods are bit masks in natural numbers, and the definitions call the kernel's built-in
big-number operations (`Nat.lor`, `Nat.land`, …) directly, which keeps one test below a
millisecond. `ReliabilityCount/Node/Conn.lean` ties the masks to `SimpleGraph`.

  * `sweep A tbl R`: one pass over the table `tbl` of (node, neighbour mask) pairs; every listed
    node that is already reached (mask `R`) passes the mark on to its surviving neighbours
    (survivor mask `A`). The graph files give the same pass written out node by node (`sw`),
    equal to `sweep` by `rfl`.
  * `okMask sw full cands fuel D`: the survivors of removing `D` are all reached from one
    surviving node. `okMask_sound`: a `true` answer proves `Conn tbl n D`, that is: any property
    that holds at the start node and passes along the table's links between survivors holds at
    every survivor.
  * `allExact chk l j D`: `chk` is `true` on `D` joined with every choice of `j` entries of `l`
    (`allExact_sound`, for sublists). `allHead` is the same walk cut into pieces by the first
    chosen entry, so that a long walk can be checked in several theorems (`allHead_join`).
  * `tblOk mem n tbl`: the table lists, for the node ids below `n`, exactly the neighbour masks
    read from the link list `mem`, and no two nodes share a neighbourhood (open or closed).
-/

namespace RelCount
namespace NodeCut

/-- The mask with only bit `a` set. -/
def bit (a : Nat) : Nat := Nat.shiftLeft (nat_lit 1) a

theorem testBit_bit (a w : Nat) : (bit a).testBit w = true ↔ a = w := by
  show ((1 : Nat) <<< a).testBit w = true ↔ a = w
  rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  exact decide_eq_true_iff

/-- Bit test written with the kernel's operations. -/
def tb (A c : Nat) : Bool := Nat.beq (Nat.land (Nat.shiftRight A c) (nat_lit 1)) (nat_lit 1)

theorem testBit_of_and_one {A c : Nat} (h : (A >>> c) &&& 1 = 1) : A.testBit c = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← Nat.shiftRight_eq_div_pow,
    ← Nat.and_one_is_mod]
  exact h

theorem and_one_of_testBit {A c : Nat} (h : A.testBit c = true) : (A >>> c) &&& 1 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff, ← Nat.shiftRight_eq_div_pow,
    ← Nat.and_one_is_mod] at h
  exact h

theorem testBit_of_tb {A c : Nat} (h : tb A c = true) : A.testBit c = true :=
  testBit_of_and_one (Nat.eq_of_beq_eq_true h)

/-! ## Reaching all survivors -/

/-- Node `v` with neighbour mask `m`: if `v` is reached, so are its surviving neighbours. -/
def stp (v m A R : Nat) : Nat :=
  Nat.lor R (Nat.mul (Nat.land m A) (Nat.land (Nat.shiftRight R v) (nat_lit 1)))

theorem stp_sound {v m A R w : Nat} (h : (stp v m A R).testBit w = true) :
    R.testBit w = true ∨ (R.testBit v = true ∧ (m &&& A).testBit w = true) := by
  have h' : (R ||| ((m &&& A) * ((R >>> v) &&& 1))).testBit w = true := h
  rw [Nat.testBit_or, Bool.or_eq_true] at h'
  have h01 : (R >>> v) &&& 1 = 0 ∨ (R >>> v) &&& 1 = 1 := by
    rw [Nat.and_one_is_mod]; exact Nat.mod_two_eq_zero_or_one _
  cases h01 with
  | inl h0 =>
    rw [h0, Nat.mul_zero] at h'
    cases h' with
    | inl h1 => exact Or.inl h1
    | inr h1 => simp at h1
  | inr h1 =>
    rw [h1, Nat.mul_one] at h'
    cases h' with
    | inl h2 => exact Or.inl h2
    | inr h2 => exact Or.inr ⟨testBit_of_and_one h1, h2⟩

/-- One pass over the table. `A` is the mask of survivors, `R` the mask of reached nodes. -/
def sweep (A : Nat) : List (Nat × Nat) → Nat → Nat
  | [], R => R
  | p :: t, R => sweep A t (stp p.1 p.2 A R)

/-- Pass (given as the function `sw`) until every survivor is reached (`true`) or the fuel runs
out (`false`). -/
def grow (sw : Nat → Nat → Nat) (A : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | f + 1, R => cond (Nat.beq (sw A R) A) true (grow sw A f (sw A R))

theorem sweep_sound (reach : Nat → Prop) (A : Nat) :
    ∀ (tbl : List (Nat × Nat)),
      (∀ p ∈ tbl, ∀ w, reach p.1 → (p.2 &&& A).testBit w = true → reach w) →
      ∀ R, (∀ w, R.testBit w = true → reach w) →
        ∀ w, (sweep A tbl R).testBit w = true → reach w := by
  intro tbl
  induction tbl with
  | nil => intro _ R hR w hw; exact hR w hw
  | cons p t ih =>
    intro hstep R hR
    have hstep' : ∀ q ∈ t, ∀ w, reach q.1 → (q.2 &&& A).testBit w = true → reach w :=
      fun q hq => hstep q (List.mem_cons_of_mem _ hq)
    show ∀ w, (sweep A t (stp p.1 p.2 A R)).testBit w = true → reach w
    refine ih hstep' _ ?_
    intro w hw
    cases stp_sound hw with
    | inl h => exact hR w h
    | inr h => exact hstep p (List.mem_cons_self) w (hR p.1 h.1) h.2

theorem grow_sound (reach : Nat → Prop) (A : Nat) (tbl : List (Nat × Nat))
    (sw : Nat → Nat → Nat) (hsw : ∀ A R, sw A R = sweep A tbl R)
    (hstep : ∀ p ∈ tbl, ∀ w, reach p.1 → (p.2 &&& A).testBit w = true → reach w) :
    ∀ (f R : Nat), grow sw A f R = true → (∀ w, R.testBit w = true → reach w) →
      ∀ w, A.testBit w = true → reach w := by
  intro f
  induction f with
  | zero => intro R h; exact absurd h (by simp [grow])
  | succ f ih =>
    intro R h hR w hw
    have hS : ∀ w, (sw A R).testBit w = true → reach w := by
      rw [hsw]; exact sweep_sound reach A tbl hstep R hR
    cases hb : Nat.beq (sw A R) A with
    | true =>
      have heq : sw A R = A := Nat.eq_of_beq_eq_true hb
      exact hS w (by rw [heq]; exact hw)
    | false =>
      have h' : grow sw A f (sw A R) = true := by
        have h2 : cond (Nat.beq (sw A R) A) true (grow sw A f (sw A R)) = true := h
        rw [hb] at h2
        exact h2
      exact ih _ h' hS w hw

/-- The mask of survivors: the nodes in `full` that are not in `D`. -/
def aliveMask (full D : Nat) : Nat := Nat.land full (Nat.xor full D)

theorem testBit_aliveMask (n D w : Nat) :
    (aliveMask (2 ^ n - 1) D).testBit w = true ↔ w < n ∧ D.testBit w = false := by
  show ((2 ^ n - 1) &&& ((2 ^ n - 1) ^^^ D)).testBit w = true ↔ _
  rw [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
  by_cases h : w < n
  · cases hD : D.testBit w <;> simp [h]
  · simp [h]

/-- The first candidate that survives (0 if none does; `okMask` then tests it). -/
def pick (A : Nat) : List Nat → Nat
  | [] => nat_lit 0
  | c :: t => cond (tb A c) c (pick A t)

/-- The survivors of removing `D` from the nodes in `full` are all reached from one of them. -/
def okMask (sw : Nat → Nat → Nat) (full : Nat) (cands : List Nat) (fuel : Nat) (D : Nat) : Bool :=
  and (tb (aliveMask full D) (pick (aliveMask full D) cands))
    (grow sw (aliveMask full D) fuel (bit (pick (aliveMask full D) cands)))

/-- What a successful test proves about the removed set `D` in a graph on the nodes below `n`
with link table `tbl`: there is a surviving node from which every property that passes along
links between survivors spreads to all survivors. -/
def Conn (tbl : List (Nat × Nat)) (n D : Nat) : Prop :=
  ∃ s, (aliveMask (2 ^ n - 1) D).testBit s = true ∧ ∀ reach : Nat → Prop, reach s →
    (∀ p ∈ tbl, ∀ w, reach p.1 → (p.2 &&& aliveMask (2 ^ n - 1) D).testBit w = true → reach w) →
    ∀ w, (aliveMask (2 ^ n - 1) D).testBit w = true → reach w

theorem okMask_sound {tbl : List (Nat × Nat)} {sw : Nat → Nat → Nat}
    (hsw : ∀ A R, sw A R = sweep A tbl R) {n full : Nat} (hfull : full = 2 ^ n - 1)
    {cands : List Nat} {fuel D : Nat} (h : okMask sw full cands fuel D = true) :
    Conn tbl n D := by
  subst hfull
  have h' : (tb (aliveMask (2 ^ n - 1) D) (pick (aliveMask (2 ^ n - 1) D) cands) &&
      grow sw (aliveMask (2 ^ n - 1) D) fuel (bit (pick (aliveMask (2 ^ n - 1) D) cands)))
      = true := h
  rw [Bool.and_eq_true] at h'
  refine ⟨pick (aliveMask (2 ^ n - 1) D) cands, testBit_of_tb h'.1, fun reach hs hstep => ?_⟩
  refine grow_sound reach _ tbl sw hsw hstep fuel _ h'.2 ?_
  intro w hw
  rw [testBit_bit] at hw
  exact hw ▸ hs

/-! ## All node sets of a given size -/

/-- Add the listed nodes to the mask `D`. -/
def addMask (D : Nat) : List Nat → Nat
  | [] => D
  | a :: t => addMask (Nat.lor D (bit a)) t

theorem testBit_addMask (w : Nat) : ∀ (s : List Nat) (D : Nat),
    (addMask D s).testBit w = true ↔ D.testBit w = true ∨ w ∈ s := by
  intro s
  induction s with
  | nil => intro D; simp [addMask]
  | cons a t ih =>
    intro D
    show (addMask (D ||| bit a) t).testBit w = true ↔ _
    rw [ih, Nat.testBit_or, Bool.or_eq_true, testBit_bit, List.mem_cons]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h.symm)
      · exact Or.inr h

/-- `chk` holds for `D` joined with every choice of exactly `j` entries of the list. -/
def allExact (chk : Nat → Bool) : List Nat → Nat → Nat → Bool
  | _, 0, D => chk D
  | [], _ + 1, _ => true
  | a :: t, j + 1, D => and (allExact chk t j (Nat.lor D (bit a))) (allExact chk t (j + 1) D)

theorem allExact_zero (chk : Nat → Bool) (l : List Nat) (D : Nat) :
    allExact chk l 0 D = chk D := by
  cases l <;> rfl

theorem allExact_cons (chk : Nat → Bool) (a : Nat) (t : List Nat) (j D : Nat) :
    allExact chk (a :: t) (j + 1) D
      = (allExact chk t j (Nat.lor D (bit a)) && allExact chk t (j + 1) D) := rfl

theorem allExact_sound (chk : Nat → Bool) : ∀ (l : List Nat) (j D : Nat),
    allExact chk l j D = true → ∀ s : List Nat, s.Sublist l → s.length = j →
      chk (addMask D s) = true := by
  intro l
  induction l with
  | nil =>
    intro j D h s hs hlen
    have hs' : s = [] := List.eq_nil_of_sublist_nil hs
    subst hs'
    have hj : j = 0 := hlen.symm
    subst hj
    exact h
  | cons a t ih =>
    intro j D h s hs hlen
    cases j with
    | zero =>
      have hs' : s = [] := List.eq_nil_of_length_eq_zero hlen
      subst hs'
      rw [allExact_zero] at h
      exact h
    | succ j =>
      rw [allExact_cons, Bool.and_eq_true] at h
      cases hs with
      | cons _ hs' => exact ih (j + 1) D h.2 s hs' hlen
      | cons_cons _ hs' =>
        rename_i s'
        have hlen' : s'.length = j := by
          simpa using hlen
        exact ih j (Nat.lor D (bit a)) h.1 s' hs' hlen'

/-- The part of `allExact chk l (j + 1) D` in which the first chosen entry is one of the first
`k` entries of the list. -/
def allHead (chk : Nat → Bool) : List Nat → Nat → Nat → Nat → Bool
  | _, _, _, 0 => true
  | [], _, _, _ + 1 => true
  | a :: t, j, D, k + 1 => and (allExact chk t j (Nat.lor D (bit a))) (allHead chk t j D k)

/-- A piece of the walk (first chosen entry among the first `k`) and the rest give the whole. -/
theorem allHead_join (chk : Nat → Bool) : ∀ (k : Nat) (l t' : List Nat) (j D : Nat),
    l.drop k = t' → allHead chk l j D k = true → allExact chk t' (j + 1) D = true →
      allExact chk l (j + 1) D = true := by
  intro k
  induction k with
  | zero =>
    intro l t' j D hd _ h2
    rw [List.drop_zero] at hd
    rw [hd]; exact h2
  | succ k ih =>
    intro l t' j D hd h1 h2
    cases l with
    | nil => rfl
    | cons a t =>
      have h1' : (allExact chk t j (Nat.lor D (bit a)) && allHead chk t j D k) = true := h1
      rw [Bool.and_eq_true] at h1'
      rw [allExact_cons, Bool.and_eq_true]
      exact ⟨h1'.1, ih t t' j D (by simpa using hd) h1'.2 h2⟩

/-- The sets that contain the first entry `a` and the sets that do not give the whole. -/
theorem allExact_join (chk : Nat → Bool) (l : List Nat) (a : Nat) (t : List Nat) (j D : Nat)
    (hl : l = a :: t) (h1 : allExact chk t j (Nat.lor D (bit a)) = true)
    (h2 : allExact chk t (j + 1) D = true) : allExact chk l (j + 1) D = true := by
  rw [hl, allExact_cons, h1, h2]; rfl

/-! ## The table against the link list -/

/-- Neighbour mask of node `v` read from a link list. -/
def nbrMask (v : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | e :: t => (bif Nat.beq e.1 v then bit e.2 else 0) ||| (bif Nat.beq e.2 v then bit e.1 else 0)
      ||| nbrMask v t

theorem testBit_nbrMask (v w : Nat) : ∀ mem : List (Nat × Nat),
    (nbrMask v mem).testBit w = true ↔ (v, w) ∈ mem ∨ (w, v) ∈ mem := by
  intro mem
  induction mem with
  | nil => simp [nbrMask]
  | cons e t ih =>
    obtain ⟨a, b⟩ := e
    show (((bif Nat.beq a v then bit b else 0) ||| (bif Nat.beq b v then bit a else 0))
      ||| nbrMask v t).testBit w = true ↔ _
    rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, ih]
    have h1 : (bif Nat.beq a v then bit b else 0).testBit w = true ↔ (a = v ∧ b = w) := by
      cases hb : Nat.beq a v with
      | true =>
        have : a = v := Nat.eq_of_beq_eq_true hb
        simp [testBit_bit, this]
      | false =>
        have : a ≠ v := Nat.ne_of_beq_eq_false hb
        simp [this]
    have h2 : (bif Nat.beq b v then bit a else 0).testBit w = true ↔ (b = v ∧ a = w) := by
      cases hb : Nat.beq b v with
      | true =>
        have : b = v := Nat.eq_of_beq_eq_true hb
        simp [testBit_bit, this]
      | false =>
        have : b ≠ v := Nat.ne_of_beq_eq_false hb
        simp [this]
    rw [h1, h2]
    simp only [List.mem_cons, Prod.mk.injEq]
    constructor
    · rintro ((⟨h, h'⟩ | ⟨h, h'⟩) | (h | h))
      · exact Or.inl (Or.inl ⟨h.symm, h'.symm⟩)
      · exact Or.inr (Or.inl ⟨h'.symm, h.symm⟩)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inr h)
    · rintro ((⟨h, h'⟩ | h) | (⟨h, h'⟩ | h))
      · exact Or.inl (Or.inl ⟨h.symm, h'.symm⟩)
      · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr ⟨h'.symm, h.symm⟩)
      · exact Or.inr (Or.inr h)

/-- The table is right: node ids below `n`, masks below `2 ^ n` and equal to the neighbour masks
read from the link list; every node below `n` is listed; and two entries with the same open
or the same closed neighbourhood are entries of the same node. -/
def tblOk (mem : List (Nat × Nat)) (n : Nat) (tbl : List (Nat × Nat)) : Bool :=
  tbl.all (fun p => Nat.blt p.1 n && Nat.blt p.2 (2 ^ n) && Nat.beq p.2 (nbrMask p.1 mem)) &&
  (List.range n).all (fun v => tbl.any (fun p => Nat.beq p.1 v)) &&
  tbl.all (fun p => tbl.all (fun q =>
    (!(Nat.beq p.2 q.2) && !(Nat.beq (p.2 ||| bit p.1) (q.2 ||| bit q.1))) || Nat.beq p.1 q.1))

theorem tblOk_entry {mem : List (Nat × Nat)} {n : Nat} {tbl : List (Nat × Nat)}
    (h : tblOk mem n tbl = true) {p : Nat × Nat} (hp : p ∈ tbl) :
    p.1 < n ∧ p.2 < 2 ^ n ∧ ∀ w, p.2.testBit w = true ↔ ((p.1, w) ∈ mem ∨ (w, p.1) ∈ mem) := by
  unfold tblOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1 p hp
  refine ⟨Nat.blt_eq.mp h1.1.1, Nat.blt_eq.mp h1.1.2, fun w => ?_⟩
  rw [Nat.eq_of_beq_eq_true h1.2]
  exact testBit_nbrMask p.1 w mem

theorem tblOk_cover {mem : List (Nat × Nat)} {n : Nat} {tbl : List (Nat × Nat)}
    (h : tblOk mem n tbl = true) {v : Nat} (hv : v < n) : ∃ p ∈ tbl, p.1 = v := by
  unfold tblOk at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true] at h
  obtain ⟨p, hp, hpv⟩ := h.1.2 v (List.mem_range.mpr hv)
  exact ⟨p, hp, Nat.eq_of_beq_eq_true hpv⟩

theorem tblOk_inj {mem : List (Nat × Nat)} {n : Nat} {tbl : List (Nat × Nat)}
    (h : tblOk mem n tbl = true) {p q : Nat × Nat} (hp : p ∈ tbl) (hq : q ∈ tbl)
    (hpq : p.2 = q.2 ∨ (p.2 ||| bit p.1) = (q.2 ||| bit q.1)) : p.1 = q.1 := by
  unfold tblOk at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have h3 := h.2 p hp q hq
  rw [Bool.or_eq_true] at h3
  cases h3 with
  | inr h3 => exact Nat.eq_of_beq_eq_true h3
  | inl h3 =>
    rw [Bool.and_eq_true] at h3
    cases hpq with
    | inl e =>
      have : Nat.beq p.2 q.2 = true := by rw [e]; exact Nat.beq_refl _
      rw [this] at h3
      exact absurd h3.1 (by decide)
    | inr e =>
      have : Nat.beq (p.2 ||| bit p.1) (q.2 ||| bit q.1) = true := by rw [e]; exact Nat.beq_refl _
      rw [this] at h3
      exact absurd h3.2 (by decide)

/-- `D` is one of the neighbour masks in the table. -/
def isNbr : List (Nat × Nat) → Nat → Bool
  | [], _ => false
  | p :: t, D => cond (Nat.beq p.2 D) true (isNbr t D)

theorem isNbr_sound : ∀ (tbl : List (Nat × Nat)) (D : Nat),
    isNbr tbl D = true → ∃ p ∈ tbl, p.2 = D := by
  intro tbl
  induction tbl with
  | nil => intro D h; exact absurd h (by simp [isNbr])
  | cons p t ih =>
    intro D h
    cases hb : Nat.beq p.2 D with
    | true => exact ⟨p, List.mem_cons_self, Nat.eq_of_beq_eq_true hb⟩
    | false =>
      have h2 : cond (Nat.beq p.2 D) true (isNbr t D) = true := h
      rw [hb] at h2
      obtain ⟨q, hq, e⟩ := ih D h2
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

/-- The test used for sets of exactly as many nodes as a node has neighbours: the survivors are
connected, or the set is a neighbourhood from the table. -/
def okOrNbr (sw : Nat → Nat → Nat) (tbl : List (Nat × Nat)) (full : Nat) (cands : List Nat)
    (fuel : Nat) (D : Nat) : Bool :=
  or (okMask sw full cands fuel D) (isNbr tbl D)

theorem okOrNbr_sound {tbl : List (Nat × Nat)} {sw : Nat → Nat → Nat}
    (hsw : ∀ A R, sw A R = sweep A tbl R) {n full : Nat} (hfull : full = 2 ^ n - 1)
    {cands : List Nat} {fuel D : Nat} (h : okOrNbr sw tbl full cands fuel D = true) :
    Conn tbl n D ∨ ∃ p ∈ tbl, p.2 = D := by
  have h' : (okMask sw full cands fuel D || isNbr tbl D) = true := h
  rw [Bool.or_eq_true] at h'
  cases h' with
  | inl h1 => exact Or.inl (okMask_sound hsw hfull h1)
  | inr h1 => exact Or.inr (isNbr_sound tbl D h1)

end NodeCut
end RelCount
