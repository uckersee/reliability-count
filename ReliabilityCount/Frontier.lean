/-
Copyright (c) 2026 Tobias Hanika. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-
# Checked tables for graphs with too many link sets to visit

The counter of `ReliabilityCount/Basic.lean` visits every link set, so it stops being usable
somewhere above 20 links. This file is the general part of the table method.

Idea. The links are taken in a fixed order, and between links a node whose links are all done is
"retired". For the links still to come, the number of ways to finish does not depend on the whole
choice made so far, only on how the nodes are grouped by the working links chosen so far, and for
retired nodes not even on that. So for every step there is a table: one row per grouping (a list
of labels, packed into one number, 5 bits per node) with the value "ways to finish from here",
all counts for 0, 1, 2, … further working links packed into one number in base 2 ^ 64.
The tables are computed outside Lean (`scripts/gen_frontier.py`). Lean checks every row of every
table against the table of the next step (`tab_link`, `tab_ret`, `tab_final`): only digits of the
given numbers are read and compared, nothing is searched or accumulated. The first table has a
single row, and its value holds the counts of connecting link sets of the whole graph
(`counts_of_tab`).

Why a row may be compared with the next table: `cntL_congr` (only the grouping matters, not the
labels), `cntL_retire` (a node without further links may take the label of another node, if some
other node shares its present label) and `cntL_zero` (a node without further links whose label
is shared by no other node: no way to finish).

Limits of this file as written: at most 32 nodes (5 bits per label) and at most 63 links
(counts below 2 ^ 64).
-/
import ReliabilityCount.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.SplitIfs

open SimpleGraph

namespace RelCount

local notation "BB" => (18446744073709551616 : ℕ)

/-! ## The value of a list of counts in base 2 ^ 64 -/

/-- `c₀ + c₁ B + c₂ B² + …` for the list `[c₀, c₁, c₂, …]`, `B = 2 ^ 64`. -/
def gen : List ℕ → ℕ
  | [] => 0
  | c :: C => c + BB * gen C

theorem gen_nil : gen [] = 0 := rfl

theorem gen_addL : ∀ (A C : List ℕ), gen (addL A C) = gen A + gen C
  | [], C => by
    show gen C = gen [] + gen C
    rw [gen_nil, Nat.zero_add]
  | a :: A, [] => by
    show gen (a :: A) = gen (a :: A) + gen []
    rw [gen_nil, Nat.add_zero]
  | a :: A, c :: C => by
    show (a + c) + BB * gen (addL A C) = (a + BB * gen A) + (c + BB * gen C)
    rw [gen_addL A C]
    ring

theorem gen_unitAt_zero : gen (unitAt 0) = 1 := rfl

theorem gen_unitAt : ∀ u : ℕ, gen (unitAt u) = BB ^ u
  | 0 => by
    rw [gen_unitAt_zero]
    simp
  | u + 1 => by
    show 0 + BB * gen (unitAt u) = BB ^ (u + 1)
    rw [gen_unitAt u]
    ring

theorem gen_cntL_succ {n : ℕ} (l : List (Fin n × Fin n)) :
    ∀ (L : List ℕ) (u : ℕ), gen (cntL l L (u + 1)) = BB * gen (cntL l L u) := by
  induction l with
  | nil =>
    intro L u
    show gen (if allSame (look L 0) L then unitAt (u + 1) else [])
      = BB * gen (if allSame (look L 0) L then unitAt u else [])
    by_cases h : allSame (look L 0) L
    · have e1 : (if allSame (look L 0) L then unitAt (u + 1) else []) = unitAt (u + 1) := ite_eq_left h
      have e2 : (if allSame (look L 0) L then unitAt u else []) = unitAt u := ite_eq_left h
      rw [e1, e2, gen_unitAt, gen_unitAt]
      ring
    · have e1 : (if allSame (look L 0) L then unitAt (u + 1) else []) = ([] : List ℕ) := ite_eq_right h
      have e2 : (if allSame (look L 0) L then unitAt u else []) = ([] : List ℕ) := ite_eq_right h
      rw [e1, e2]
      exact (Nat.mul_zero BB).symm
  | cons e l ih =>
    intro L u
    show gen (addL (cntL l L (u + 1)) (cntL l (merge L e.1.val e.2.val) (u + 1 + 1)))
      = BB * gen (addL (cntL l L u) (cntL l (merge L e.1.val e.2.val) (u + 1)))
    rw [gen_addL, gen_addL, ih L u, ih (merge L e.1.val e.2.val) (u + 1)]
    ring

/-- The value of the counter for the remaining links `l` and the labels `L`. -/
def gv {n : ℕ} (l : List (Fin n × Fin n)) (L : List ℕ) : ℕ := gen (cntL l L 0)

theorem gv_cons {n : ℕ} (a b : Fin n) (l : List (Fin n × Fin n)) (L : List ℕ) :
    gv ((a, b) :: l) L = gv l L + BB * gv l (merge L a.val b.val) := by
  have h1 := gen_addL (cntL l L 0) (cntL l (merge L a.val b.val) (0 + 1))
  have h2 := gen_cntL_succ l (merge L a.val b.val) 0
  rw [h2] at h1
  exact h1

theorem gv_nil {n : ℕ} (L : List ℕ) :
    gv ([] : List (Fin n × Fin n)) L = if allSame (look L 0) L then 1 else 0 := by
  by_cases h : allSame (look L 0) L
  · have e1 : (if allSame (look L 0) L then unitAt 0 else []) = unitAt 0 := ite_eq_left h
    have e2 : (if allSame (look L 0) L then (1 : ℕ) else 0) = 1 := ite_eq_left h
    exact (congrArg gen e1).trans (gen_unitAt_zero.trans e2.symm)
  · have e1 : (if allSame (look L 0) L then unitAt 0 else []) = ([] : List ℕ) := ite_eq_right h
    have e2 : (if allSame (look L 0) L then (1 : ℕ) else 0) = 0 := ite_eq_right h
    exact (congrArg gen e1).trans (gen_nil.trans e2.symm)

/-- If every entry of a list is below the base, the entries are the digits of its value. -/
theorem gen_digit : ∀ (C : List ℕ), (∀ k, look C k < BB) → ∀ k, look C k = gen C / BB ^ k % BB
  | [], _, k => by
    show (0 : ℕ) = 0 / BB ^ k % BB
    simp
  | c :: C, h, 0 => by
    have hc : c < BB := h 0
    show c = (c + BB * gen C) / BB ^ 0 % BB
    rw [Nat.pow_zero, Nat.div_one]
    omega
  | c :: C, h, k + 1 => by
    have hc : c < BB := h 0
    have ih := gen_digit C (fun k => h (k + 1)) k
    show look C k = (c + BB * gen C) / BB ^ (k + 1) % BB
    have hp : BB ^ (k + 1) = BB * BB ^ k := by ring
    have hd : (c + BB * gen C) / BB = gen C := by omega
    rw [ih, hp, ← Nat.div_div_eq_div_mul, hd]

/-! ## Only the grouping matters -/

theorem look_merge (L : List ℕ) (a b i : ℕ) (hi : i < L.length) :
    look (merge L a b) i = if look L i = look L b then look L a else look L i :=
  look_map _ L i hi

theorem allSame_iff_pair {n : ℕ} (hn : 0 < n) (L : List ℕ) (hlen : L.length = n) :
    allSame (look L 0) L ↔ ∀ i j, i < n → j < n → look L i = look L j := by
  rw [allSame_iff]
  constructor
  · intro h i j hi hj
    have h1 : look L i = look L 0 := h i (by omega)
    have h2 : look L j = look L 0 := h j (by omega)
    exact h1.trans h2.symm
  · intro h i hi
    exact h i 0 (by omega) hn

theorem ite_list_congr {p q : Prop} [Decidable p] [Decidable q] (hiff : p ↔ q) (A : List ℕ) :
    (if p then A else []) = (if q then A else []) := by
  by_cases hc : p
  · have hc' : q := hiff.mp hc
    rw [ite_eq_left hc, ite_eq_left hc']
  · have hc' : ¬ q := fun h' => hc (hiff.mpr h')
    rw [ite_eq_right hc, ite_eq_right hc']

/-- Two label lists that group the nodes in the same way give the same counts. -/
theorem cntL_congr {n : ℕ} (hn : 0 < n) (l : List (Fin n × Fin n)) :
    ∀ (L L' : List ℕ) (u : ℕ), L.length = n → L'.length = n →
      (∀ i j, i < n → j < n → (look L i = look L j ↔ look L' i = look L' j)) →
      cntL l L u = cntL l L' u := by
  induction l with
  | nil =>
    intro L L' u hlen hlen' h
    have hiff : allSame (look L 0) L ↔ allSame (look L' 0) L' := by
      rw [allSame_iff_pair hn L hlen, allSame_iff_pair hn L' hlen']
      constructor
      · intro hp i j hi hj
        exact (h i j hi hj).mp (hp i j hi hj)
      · intro hp i j hi hj
        exact (h i j hi hj).mpr (hp i j hi hj)
    exact ite_list_congr hiff (unitAt u)
  | cons e l ih =>
    intro L L' u hlen hlen' h
    have ha : e.1.val < n := e.1.isLt
    have hb : e.2.val < n := e.2.isLt
    have hm : ∀ i j, i < n → j < n →
        (look (merge L e.1.val e.2.val) i = look (merge L e.1.val e.2.val) j ↔
          look (merge L' e.1.val e.2.val) i = look (merge L' e.1.val e.2.val) j) := by
      intro i j hi hj
      rw [look_merge L e.1.val e.2.val i (by omega), look_merge L e.1.val e.2.val j (by omega),
        look_merge L' e.1.val e.2.val i (by omega), look_merge L' e.1.val e.2.val j (by omega),
        merge_arith, merge_arith,
        h i j hi hj, h i e.1.val hi ha, h e.2.val j hb hj, h i e.2.val hi hb, h e.1.val j ha hj]
    have hml : (merge L e.1.val e.2.val).length = n := by
      rw [merge_length]
      exact hlen
    have hml' : (merge L' e.1.val e.2.val).length = n := by
      rw [merge_length]
      exact hlen'
    have e1 := ih L L' u hlen hlen' h
    have e2 := ih (merge L e.1.val e.2.val) (merge L' e.1.val e.2.val) (u + 1) hml hml' hm
    exact congrArg₂ addL e1 e2

/-- Merging `a` into `b` or `b` into `a` gives the same grouping. -/
theorem merge_swap_iff (L : List ℕ) (a b i j : ℕ) (hi : i < L.length) (hj : j < L.length) :
    (look (merge L b a) i = look (merge L b a) j ↔
      look (merge L a b) i = look (merge L a b) j) := by
  rw [look_merge L b a i hi, look_merge L b a j hj, look_merge L a b i hi, look_merge L a b j hj,
    merge_arith, merge_arith]
  constructor
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)

/-- A node `x` without further links may change its label: before it shares the label of some
other node `z`, afterwards that of some other node `y`. The counts stay the same. -/
theorem cntL_retire {n : ℕ} (hn : 0 < n) (x z y : ℕ) (hx : x < n) (hz : z < n) (hy : y < n)
    (hzx : z ≠ x) (hyx : y ≠ x) (l : List (Fin n × Fin n)) :
    (∀ e ∈ l, e.1.val ≠ x ∧ e.2.val ≠ x) →
    ∀ (L L' : List ℕ) (u : ℕ), L.length = n → L'.length = n →
      (∀ i, i < n → i ≠ x → look L i = look L' i) → look L x = look L z →
      look L' x = look L' y → cntL l L u = cntL l L' u := by
  induction l with
  | nil =>
    intro _ L L' u hlen hlen' hag hxz hxy
    have hiff : allSame (look L 0) L ↔ allSame (look L' 0) L' := by
      rw [allSame_iff_pair hn L hlen, allSame_iff_pair hn L' hlen']
      have r1 : ∀ i, i < n → ∃ k, k < n ∧ k ≠ x ∧ look L' i = look L k := by
        intro i hi
        by_cases hix : i = x
        · refine ⟨y, hy, hyx, ?_⟩
          rw [hix, hxy]
          exact (hag y hy hyx).symm
        · exact ⟨i, hi, hix, (hag i hi hix).symm⟩
      have r2 : ∀ i, i < n → ∃ k, k < n ∧ k ≠ x ∧ look L i = look L' k := by
        intro i hi
        by_cases hix : i = x
        · refine ⟨z, hz, hzx, ?_⟩
          rw [hix, hxz]
          exact hag z hz hzx
        · exact ⟨i, hi, hix, hag i hi hix⟩
      constructor
      · intro hp i j hi hj
        obtain ⟨k1, hk1, _, e1⟩ := r1 i hi
        obtain ⟨k2, hk2, _, e2⟩ := r1 j hj
        exact e1.trans ((hp k1 k2 hk1 hk2).trans e2.symm)
      · intro hp i j hi hj
        obtain ⟨k1, hk1, _, e1⟩ := r2 i hi
        obtain ⟨k2, hk2, _, e2⟩ := r2 j hj
        exact e1.trans ((hp k1 k2 hk1 hk2).trans e2.symm)
    exact ite_list_congr hiff (unitAt u)
  | cons e l ih =>
    intro hl L L' u hlen hlen' hag hxz hxy
    have he := hl e (List.mem_cons.mpr (Or.inl rfl))
    have hl' : ∀ e' ∈ l, e'.1.val ≠ x ∧ e'.2.val ≠ x := fun e' he' =>
      hl e' (List.mem_cons.mpr (Or.inr he'))
    have ha : e.1.val < n := e.1.isLt
    have hb : e.2.val < n := e.2.isLt
    have hag' : ∀ i, i < n → i ≠ x →
        look (merge L e.1.val e.2.val) i = look (merge L' e.1.val e.2.val) i := by
      intro i hi hix
      rw [look_merge L e.1.val e.2.val i (by omega), look_merge L' e.1.val e.2.val i (by omega),
        hag i hi hix, hag e.1.val ha he.1, hag e.2.val hb he.2]
    have hxz' : look (merge L e.1.val e.2.val) x = look (merge L e.1.val e.2.val) z := by
      rw [look_merge L e.1.val e.2.val x (by omega), look_merge L e.1.val e.2.val z (by omega),
        hxz]
    have hxy' : look (merge L' e.1.val e.2.val) x = look (merge L' e.1.val e.2.val) y := by
      rw [look_merge L' e.1.val e.2.val x (by omega), look_merge L' e.1.val e.2.val y (by omega),
        hxy]
    have hml : (merge L e.1.val e.2.val).length = n := by
      rw [merge_length]
      exact hlen
    have hml' : (merge L' e.1.val e.2.val).length = n := by
      rw [merge_length]
      exact hlen'
    have e1 := ih hl' L L' u hlen hlen' hag hxz hxy
    have e2 := ih hl' (merge L e.1.val e.2.val) (merge L' e.1.val e.2.val) (u + 1) hml hml'
      hag' hxz' hxy'
    exact congrArg₂ addL e1 e2

/-- A node `x` without further links whose label no other node shares: nothing is counted. -/
theorem cntL_zero {n : ℕ} (hn : 0 < n) (x w : ℕ) (hx : x < n) (hw : w < n) (hwx : w ≠ x)
    (l : List (Fin n × Fin n)) :
    (∀ e ∈ l, e.1.val ≠ x ∧ e.2.val ≠ x) → ∀ (L : List ℕ) (u : ℕ), L.length = n →
      (∀ i, i < n → i ≠ x → look L i ≠ look L x) → cntL l L u = [] := by
  induction l with
  | nil =>
    intro _ L u hlen h
    have hno : ¬ allSame (look L 0) L := by
      intro hall
      have hp := (allSame_iff_pair hn L hlen).mp hall
      exact h w hw hwx (hp w x hw hx)
    exact ite_eq_right hno
  | cons e l ih =>
    intro hl L u hlen h
    have he := hl e (List.mem_cons.mpr (Or.inl rfl))
    have hl' : ∀ e' ∈ l, e'.1.val ≠ x ∧ e'.2.val ≠ x := fun e' he' =>
      hl e' (List.mem_cons.mpr (Or.inr he'))
    have ha : e.1.val < n := e.1.isLt
    have hb : e.2.val < n := e.2.isLt
    have h' : ∀ i, i < n → i ≠ x →
        look (merge L e.1.val e.2.val) i ≠ look (merge L e.1.val e.2.val) x := by
      intro i hi hix
      rw [look_merge L e.1.val e.2.val i (by omega), look_merge L e.1.val e.2.val x (by omega)]
      have hxb : ¬ (look L x = look L e.2.val) := fun hh => h e.2.val hb he.2 hh.symm
      rw [ite_eq_right hxb]
      by_cases hib : look L i = look L e.2.val
      · rw [ite_eq_left hib]
        exact h e.1.val ha he.1
      · rw [ite_eq_right hib]
        exact h i hi hix
    have hml : (merge L e.1.val e.2.val).length = n := by
      rw [merge_length]
      exact hlen
    have e1 := ih hl' L u hlen h
    have e2 := ih hl' (merge L e.1.val e.2.val) (u + 1) hml h'
    exact (congrArg₂ addL e1 e2).trans (rfl : addL [] [] = ([] : List ℕ))

/-! ## Packed labels and packed tables -/

/-- The first `n` base-32 digits of `K` as a list of labels. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | i + 1, K => (K % 32) :: unpack i (K / 32)

/-- Base-32 digit `i` of `K`: the label of node `i`. -/
def dg (K i : ℕ) : ℕ := K / 32 ^ i % 32

/-- Entry `j` of a table packed with `w` bits per entry. -/
def rd (T w j : ℕ) : ℕ := (T >>> (w * j)) &&& (2 ^ w - 1)

theorem unpack_length : ∀ (n K : ℕ), (unpack n K).length = n
  | 0, _ => rfl
  | i + 1, K => by
    show (unpack i (K / 32)).length + 1 = i + 1
    rw [unpack_length i (K / 32)]

theorem look_unpack : ∀ (n K i : ℕ), i < n → look (unpack n K) i = dg K i
  | 0, _, i, h => absurd h (Nat.not_lt_zero i)
  | n + 1, K, 0, _ => by
    show K % 32 = K / 32 ^ 0 % 32
    simp
  | n + 1, K, i + 1, h => by
    have ih := look_unpack n (K / 32) i (Nat.lt_of_succ_lt_succ h)
    have hp : (32 : ℕ) ^ (i + 1) = 32 * 32 ^ i := by ring
    show look (unpack n (K / 32)) i = K / 32 ^ (i + 1) % 32
    rw [ih, hp, ← Nat.div_div_eq_div_mul]
    rfl

theorem allSame_unpack {n : ℕ} (hn : 0 < n) (K : ℕ) :
    allSame (look (unpack n K) 0) (unpack n K) ↔ ∀ i, i < n → dg K i = dg K 0 := by
  rw [allSame_iff, unpack_length]
  constructor
  · intro hh i hi
    have h1 := hh i hi
    rw [look_unpack n K i hi, look_unpack n K 0 hn] at h1
    exact h1
  · intro hh i hi
    rw [look_unpack n K i hi, look_unpack n K 0 hn]
    exact hh i hi

/-- A table for the remaining links `l`: row `j` holds packed labels (5 bits per node) in `KT`
and, in `VT`, the value of the counter for these labels. -/
def Tab (n : ℕ) (l : List (Fin n × Fin n)) (KT VT m w : ℕ) : Prop :=
  ∀ j, j < m → gv l (unpack n (rd KT (5 * n) j)) = rd VT w j

/-! ## Checking a table against the next one -/

/-- Row `j` of the table after the last link: value 1 if all labels agree, else 0. -/
abbrev FinOK (n KT VT w j : ℕ) : Prop :=
  ((∀ i, i < n → dg (rd KT (5 * n) j) i = dg (rd KT (5 * n) j) 0) ∧ rd VT w j = 1) ∨
  (¬ (∀ i, i < n → dg (rd KT (5 * n) j) i = dg (rd KT (5 * n) j) 0) ∧ rd VT w j = 0)

theorem tab_final {n : ℕ} (hn : 0 < n) (KT VT m w : ℕ)
    (h : ∀ j, j < m → FinOK n KT VT w j) :
    Tab n ([] : List (Fin n × Fin n)) KT VT m w := by
  intro j hj
  have hall := allSame_unpack hn (rd KT (5 * n) j)
  have hg := gv_nil (n := n) (unpack n (rd KT (5 * n) j))
  rcases h j hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hyes : allSame (look (unpack n (rd KT (5 * n) j)) 0) (unpack n (rd KT (5 * n) j)) :=
      hall.mpr h1
    rw [ite_eq_left hyes] at hg
    exact hg.trans h2.symm
  · have hno : ¬ allSame (look (unpack n (rd KT (5 * n) j)) 0) (unpack n (rd KT (5 * n) j)) :=
      fun hh => h1 (hall.mp hh)
    rw [ite_eq_right hno] at hg
    exact hg.trans h2.symm

/-- Row `j` before the link `a — b`, against the next table. The hint table `HT` names two rows
of the next table: one with the same labels (link failed) and one with the two groups merged
(link works). -/
abbrev LinkOK (n a b KT VT w KT' VT' m' w' HT hw j : ℕ) : Prop :=
  rd HT hw (2 * j) < m' ∧ rd HT hw (2 * j + 1) < m' ∧
  rd KT' (5 * n) (rd HT hw (2 * j)) = rd KT (5 * n) j ∧
  ((∀ i, i < n → dg (rd KT' (5 * n) (rd HT hw (2 * j + 1))) i
      = if dg (rd KT (5 * n) j) i = dg (rd KT (5 * n) j) b then dg (rd KT (5 * n) j) a
        else dg (rd KT (5 * n) j) i) ∨
   (∀ i, i < n → dg (rd KT' (5 * n) (rd HT hw (2 * j + 1))) i
      = if dg (rd KT (5 * n) j) i = dg (rd KT (5 * n) j) a then dg (rd KT (5 * n) j) b
        else dg (rd KT (5 * n) j) i)) ∧
  rd VT w j = rd VT' w' (rd HT hw (2 * j)) + BB * rd VT' w' (rd HT hw (2 * j + 1))

theorem link_key {n : ℕ} (hn : 0 < n) (a b : Fin n) (l : List (Fin n × Fin n)) (K K2 : ℕ)
    (h : (∀ i, i < n → dg K2 i = if dg K i = dg K b.val then dg K a.val else dg K i) ∨
         (∀ i, i < n → dg K2 i = if dg K i = dg K a.val then dg K b.val else dg K i)) :
    gv l (merge (unpack n K) a.val b.val) = gv l (unpack n K2) := by
  have hlen := unpack_length n K
  have hlen2 := unpack_length n K2
  have hml : (merge (unpack n K) a.val b.val).length = n := by
    rw [merge_length]
    exact hlen
  have hcong : cntL l (merge (unpack n K) a.val b.val) 0 = cntL l (unpack n K2) 0 := by
    refine cntL_congr hn l _ _ 0 hml hlen2 ?_
    intro i j hi hj
    rcases h with h | h
    · have p : ∀ i, i < n →
          look (unpack n K2) i = look (merge (unpack n K) a.val b.val) i := by
        intro i hi
        rw [look_merge (unpack n K) a.val b.val i (by omega), look_unpack n K2 i hi,
          look_unpack n K i hi, look_unpack n K b.val b.isLt, look_unpack n K a.val a.isLt]
        exact h i hi
      rw [p i hi, p j hj]
    · have p : ∀ i, i < n →
          look (unpack n K2) i = look (merge (unpack n K) b.val a.val) i := by
        intro i hi
        rw [look_merge (unpack n K) b.val a.val i (by omega), look_unpack n K2 i hi,
          look_unpack n K i hi, look_unpack n K a.val a.isLt, look_unpack n K b.val b.isLt]
        exact h i hi
      rw [p i hi, p j hj]
      exact (merge_swap_iff (unpack n K) a.val b.val i j (by omega) (by omega)).symm
  exact congrArg gen hcong

theorem tab_link {n : ℕ} (hn : 0 < n) (a b : Fin n) (l : List (Fin n × Fin n))
    (KT VT m w KT' VT' m' w' HT hw : ℕ) (hnext : Tab n l KT' VT' m' w')
    (h : ∀ j, j < m → LinkOK n a.val b.val KT VT w KT' VT' m' w' HT hw j) :
    Tab n ((a, b) :: l) KT VT m w := by
  intro j hj
  obtain ⟨h1, h2, h3, h4, h5⟩ := h j hj
  have e1 := hnext _ h1
  have e2 := hnext _ h2
  rw [h3] at e1
  have key := link_key hn a b l (rd KT (5 * n) j) (rd KT' (5 * n) (rd HT hw (2 * j + 1))) h4
  have hc := gv_cons a b l (unpack n (rd KT (5 * n) j))
  rw [e1, key, e2] at hc
  exact hc.trans h5.symm

/-- Row `j` before node `x` is retired (it has no further links), against the next table. Either
no other node shares the label of `x`: value 0. Or the row of the next table named by the hint
table has the same labels, except that `x` now carries the label of node `y`. -/
abbrev RetOK (n x y KT VT w KT' VT' m' w' HT hw j : ℕ) : Prop :=
  ((∀ i, i < n → i ≠ x → dg (rd KT (5 * n) j) i ≠ dg (rd KT (5 * n) j) x) ∧ rd VT w j = 0) ∨
  (¬ (∀ i, i < n → i ≠ x → dg (rd KT (5 * n) j) i ≠ dg (rd KT (5 * n) j) x) ∧
    rd HT hw j < m' ∧
    (∀ i, i < n → i ≠ x → dg (rd KT' (5 * n) (rd HT hw j)) i = dg (rd KT (5 * n) j) i) ∧
    dg (rd KT' (5 * n) (rd HT hw j)) x = dg (rd KT' (5 * n) (rd HT hw j)) y ∧
    rd VT w j = rd VT' w' (rd HT hw j))

theorem tab_ret {n : ℕ} (hn : 0 < n) (x y : ℕ) (hx : x < n) (hy : y < n) (hyx : y ≠ x)
    (l : List (Fin n × Fin n)) (hl : ∀ e ∈ l, e.1.val ≠ x ∧ e.2.val ≠ x)
    (KT VT m w KT' VT' m' w' HT hw : ℕ) (hnext : Tab n l KT' VT' m' w')
    (h : ∀ j, j < m → RetOK n x y KT VT w KT' VT' m' w' HT hw j) :
    Tab n l KT VT m w := by
  intro j hj
  rcases h j hj with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · have hne : ∀ i, i < n → i ≠ x →
        look (unpack n (rd KT (5 * n) j)) i ≠ look (unpack n (rd KT (5 * n) j)) x := by
      intro i hi hix
      rw [look_unpack n (rd KT (5 * n) j) i hi, look_unpack n (rd KT (5 * n) j) x hx]
      exact h1 i hi hix
    have hz := cntL_zero hn x y hx hy hyx l hl (unpack n (rd KT (5 * n) j)) 0
      (unpack_length n _) hne
    exact (congrArg gen hz).trans (gen_nil.trans h2.symm)
  · have hex : ∃ z, z < n ∧ z ≠ x ∧ dg (rd KT (5 * n) j) z = dg (rd KT (5 * n) j) x := by
      by_contra hne
      exact h1 (fun i hi hix heq => hne ⟨i, hi, hix, heq⟩)
    obtain ⟨z, hz, hzx, hzeq⟩ := hex
    have hag : ∀ i, i < n → i ≠ x →
        look (unpack n (rd KT (5 * n) j)) i
          = look (unpack n (rd KT' (5 * n) (rd HT hw j))) i := by
      intro i hi hix
      rw [look_unpack n (rd KT (5 * n) j) i hi,
        look_unpack n (rd KT' (5 * n) (rd HT hw j)) i hi]
      exact (h3 i hi hix).symm
    have hxz : look (unpack n (rd KT (5 * n) j)) x = look (unpack n (rd KT (5 * n) j)) z := by
      rw [look_unpack n (rd KT (5 * n) j) x hx, look_unpack n (rd KT (5 * n) j) z hz]
      exact hzeq.symm
    have hxy : look (unpack n (rd KT' (5 * n) (rd HT hw j))) x
        = look (unpack n (rd KT' (5 * n) (rd HT hw j))) y := by
      rw [look_unpack n (rd KT' (5 * n) (rd HT hw j)) x hx,
        look_unpack n (rd KT' (5 * n) (rd HT hw j)) y hy]
      exact h4
    have hc := cntL_retire hn x z y hx hz hy hzx hyx l hl
      (unpack n (rd KT (5 * n) j)) (unpack n (rd KT' (5 * n) (rd HT hw j))) 0
      (unpack_length n _) (unpack_length n _) hag hxz hxy
    have e1 := hnext _ h2
    exact (congrArg gen hc).trans (e1.trans h5.symm)

/-! ## From the first table to the counts -/

/-- **The counts from the first table.** If the first table (for all links) has a row 0 whose
labels are all different, then the count of connecting link sets with exactly `k` links is
digit `k`, in base 2 ^ 64, of the value in that row. -/
theorem counts_of_tab {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (l : List (Fin n × Fin n)) (hnd : (l.map toSym).Nodup)
    (hE : G.edgeFinset = (l.map toSym).toFinset) (hlen : l.length ≤ 63)
    (KT VT m w : ℕ) (hm : 0 < m) (htab : Tab n l KT VT m w)
    (hinj : ∀ i, i < n → ∀ j, j < n →
      dg (rd KT (5 * n) 0) i = dg (rd KT (5 * n) 0) j → i = j) (k : ℕ) :
    look (cntL l (upFrom 0 n) 0) k = rd VT w 0 / BB ^ k % BB := by
  have h0 := htab 0 hm
  have hc : cntL l (upFrom 0 n) 0 = cntL l (unpack n (rd KT (5 * n) 0)) 0 := by
    refine cntL_congr hn l _ _ 0 (upFrom_length n 0) (unpack_length n _) ?_
    intro i j hi hj
    rw [look_upFrom n 0 i hi, look_upFrom n 0 j hj, look_unpack n (rd KT (5 * n) 0) i hi,
      look_unpack n (rd KT (5 * n) 0) j hj]
    constructor
    · intro h
      have hij : i = j := by omega
      rw [hij]
    · intro h
      have hij := hinj i hi j hj h
      rw [hij]
  have hgen : gen (cntL l (upFrom 0 n) 0) = rd VT w 0 := (congrArg gen hc).trans h0
  have hbound : ∀ k, look (cntL l (upFrom 0 n) 0) k < BB := by
    intro k
    have : DecidablePred (Conn n) := fun _ => Classical.propDecidable _
    rw [← connected_count hn G l hnd hE k]
    have hle : (∑ S ∈ G.edgeFinset.powerset, if Conn n S ∧ S.card = k then (1 : ℕ) else 0)
        ≤ ∑ _S ∈ G.edgeFinset.powerset, (1 : ℕ) := by
      refine Finset.sum_le_sum fun S _ => ?_
      by_cases hS : Conn n S ∧ S.card = k
      · exact le_of_eq (ite_eq_left hS)
      · exact le_of_eq_of_le (ite_eq_right hS) (Nat.zero_le 1)
    have hcard : (∑ _S ∈ G.edgeFinset.powerset, (1 : ℕ)) = 2 ^ l.length := by
      have h1 : (∑ _S ∈ G.edgeFinset.powerset, (1 : ℕ)) = G.edgeFinset.powerset.card :=
        (Finset.card_eq_sum_ones _).symm
      have h2 : G.edgeFinset.card = l.length := by
        rw [hE, toFinset_card_nodup _ hnd, List.length_map]
      rw [h1, Finset.card_powerset, h2]
    have hpow : 2 ^ l.length < BB :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hlen) (by norm_num)
    exact lt_of_le_of_lt (hle.trans (le_of_eq hcard)) hpow
  rw [gen_digit _ hbound k, hgen]

end RelCount
