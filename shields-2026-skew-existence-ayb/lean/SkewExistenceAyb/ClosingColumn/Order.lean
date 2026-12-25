/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ClosingColumn.Consecutive
import SkewExistenceAyb.LastColumn.Data

/-!
# The nonzero rows of a free closing column descend through consecutive sources

`subsec:column-law`, "the order of the nonzero rows", inside `prop:closing-column`: from
`eq:nested-intervals` and the vanishing of `eq:column-sum` on `eq:column-direction`, every earlier
gcd is the successor step (`eq:consecutive`), and the nonzero rows are exactly `A_{t_i}` for
`i` in an interval ending at `q = t_k`.

* `activeRows`: the rows `0 < y ≤ c` with `c_y ≠ 0`.
* `NestedRows`: each such row is `A_z` with `z` the last step dividing it (from
  `eq:nested-intervals`; a hypothesis here).
* `column_consecutive`: `eq:consecutive`.
* `column_least`: the least nonzero row is `A_q`.
* `column_rows`: the description of all nonzero rows.
-/

namespace SkewExistenceAyb.ClosingColumn

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn

variable {K : Type*} [Field K] [CharZero K]

/-- The rows `0 < y ≤ c` on which the response of the column is nonzero. -/
noncomputable def activeRows (c : ℕ) (w : ℕ → K) : Finset ℕ :=
  open Classical in (Ioc 0 c).filter fun y => w y ≠ 0

omit [CharZero K] in
lemma mem_activeRows {c : ℕ} {w : ℕ → K} {y : ℕ} :
    y ∈ activeRows c w ↔ (0 < y ∧ y ≤ c) ∧ w y ≠ 0 := by
  classical
  rw [activeRows, mem_filter, mem_Ioc]

variable (C : ColumnData)

/-- `x = A_z` where `z = t_i` is the last step dividing `x`. -/
def RowAt (i x : ℕ) : Prop := i ≤ C.k ∧ x = C.site (C.t i) ∧ ¬C.t (i + 1) ∣ x

/-- Every nonzero row is `A_z` for the last step `z < b` dividing it. -/
def NestedRows (w : ℕ → K) : Prop := ∀ x ∈ activeRows C.c w, ∃ i, RowAt C i x

variable {C} {Q : ℕ → ZMod C.b → K} {w : ℕ → K}

omit [Field K] [CharZero K] in
/-- The sources are the steps of the growth rule. -/
lemma slabStep_t (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) :
    ∀ i ≤ C.k + 1, SlabStep C.b C.d C.c C.e Q (C.t i) := by
  intro i
  induction i with
  | zero => exact fun _ => C.t_zero.symm ▸ SlabStep.base
  | succ i ih => exact fun hi => (ih (by omega)).succ (hsucc i (by omega))

omit [Field K] [CharZero K] in
/-- An earlier row lies on a later step. -/
lemma index_lt_of_lt {i j x y : ℕ} (hx : RowAt C i x) (hy : RowAt C j y) (h : y < x) : i < j := by
  by_contra hle
  have hdvd : C.t j ∣ C.t i := C.t_dvd (not_lt.1 hle) (by have := hx.1; omega)
  have h1 : C.c % C.t j ≤ C.c % C.t i := by
    rw [← Nat.mod_mod_of_dvd C.c hdvd]
    exact Nat.mod_le _ _
  rw [hx.2.1, hy.2.1] at h
  simp only [ColumnData.site, ColumnData.rem] at h
  omega

/-- **`eq:consecutive`.**  At a nonzero row `x = A_{t_i}` the gcd of `b` with the earlier nonzero
rows is the successor step `t_{i+1}`. -/
theorem column_consecutive (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (hw : NestedRows C w)
    {i x : ℕ} (hx : x ∈ activeRows C.c w) (hi : RowAt C i x)
    (H : ColumnDirections C.b C.c C.e (C.t i) x Q w) :
    Nat.gcd C.b (((activeRows C.c w).filter (· < x)).gcd id) = C.t (i + 1) := by
  have hb : NeZero C.b := ⟨by have := C.c_lt; omega⟩
  have hik := hi.1
  obtain ⟨⟨hx0, hxc⟩, hwx⟩ := mem_activeRows.1 hx
  set P := Nat.gcd C.b (((activeRows C.c w).filter (· < x)).gcd id) with hP
  have hz : C.t i ∣ x := hi.2.1 ▸ C.site_dvd _
  have hzb : C.t i ∣ C.b := C.t_dvd_b (by omega)
  have hz'P : C.t (i + 1) ∣ P := by
    refine Nat.dvd_gcd (C.t_dvd_b (by omega)) (Finset.dvd_gcd fun y hy => ?_)
    obtain ⟨hy, hyx⟩ := mem_filter.1 hy
    obtain ⟨j, hj⟩ := hw y hy
    have := index_lt_of_lt hi hj hyx
    exact (C.t_dvd (by omega : i + 1 ≤ j) (by have := hj.1; omega)).trans
      (hj.2.1 ▸ C.site_dvd _)
  by_contra hne
  have hcx : C.c = x + C.c % C.t i := by
    have := Nat.mod_le C.c (C.t i)
    have h := hi.2.1
    simp only [ColumnData.site, ColumnData.rem] at h
    omega
  have earlier : ∀ y, 0 < y → y < x → w y ≠ 0 → P ∣ y := fun y hy0 hyx hwy => by
    refine (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) (mem_filter.2 ⟨?_, hyx⟩))
    exact mem_activeRows.2 ⟨⟨hy0, by omega⟩, hwy⟩
  exact hwx (column_row_vanishes hQ (slabStep_t hsucc i (by omega)) (hsucc i hik) hz hx0 hcx
    hi.2.2 (Nat.gcd_dvd_left _ _) hz'P hne earlier H).2

/-- The least nonzero row is `A_q`; only the sums `Z_{J+i}` at that row `J` are used. -/
theorem column_least (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (hw : NestedRows C w)
    {J : ℕ} (hJ : J ∈ activeRows C.c w) (least : ∀ y ∈ activeRows C.c w, J ≤ y)
    (H : ∀ N, J ≤ N → N < 2 * J → N < C.b → ColumnSumVanishes C.b C.c C.e N Q w) :
    RowAt C C.k J := by
  classical
  obtain ⟨i, hi⟩ := hw J hJ
  have hik := hi.1
  obtain ⟨⟨hJ0, hJc⟩, -⟩ := mem_activeRows.1 hJ
  have hz : C.t i ∣ J := hi.2.1 ▸ C.site_dvd _
  have hzJ := Nat.le_of_dvd hJ0 hz
  have hJb : J + C.t i ≤ C.b := by
    have := C.c_lt
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (C.t_dvd_b (by omega : i ≤ C.k + 1)) hz)
    omega
  have hg := column_consecutive hQ hsucc hw hJ hi
    (fun n hn => H (J + n) (by omega) (by omega) (by omega))
  have hempty : (activeRows C.c w).filter (· < J) = ∅ :=
    filter_eq_empty_iff.2 fun y hy h => by
      have := least y hy
      omega
  rw [hempty, gcd_empty, Nat.gcd_zero_right] at hg
  have : i = C.k := by
    by_contra hne
    have := C.t_strictMono (show i + 1 < C.k + 1 by omega) le_rfl
    rw [C.t_last] at this
    omega
  exact this ▸ hi

omit [Field K] [CharZero K] in
/-- The sums needed at a row lie below `min (2 A_q) b`. -/
lemma add_t_le {i x J : ℕ} (hx : RowAt C i x) (hJ : RowAt C C.k J) (hJ0 : 0 < J)
    (hJc : J ≤ C.c) : x + C.t i ≤ 2 * J ∧ x + C.t i ≤ C.b := by
  have hik := hx.1
  have hzq : C.t i ∣ C.t C.k := C.t_dvd hik (by omega)
  have hqJ : C.t C.k ∣ J := hJ.2.1 ▸ C.site_dvd _
  have h1 : x + C.t i ≤ J + C.t C.k := by
    have hrem : C.c % C.t C.k % C.t i = C.c % C.t i := Nat.mod_mod_of_dvd C.c hzq
    have hlt : C.c % C.t C.k < C.t C.k := Nat.mod_lt _ (C.t_pos (by omega))
    have hle := Nat.le_of_dvd (by omega : 0 < C.t C.k - C.c % C.t C.k + C.c % C.t C.k % C.t i)
      (show C.t i ∣ C.t C.k - C.c % C.t C.k + C.c % C.t C.k % C.t i by
        have h2 := Nat.div_add_mod (C.c % C.t C.k) (C.t i)
        rw [show C.t C.k - C.c % C.t C.k + C.c % C.t C.k % C.t i
            = C.t C.k - C.t i * (C.c % C.t C.k / C.t i) by omega]
        exact Nat.dvd_sub hzq (dvd_mul_right _ _))
    rw [hx.2.1, hJ.2.1]
    simp only [ColumnData.site, ColumnData.rem]
    have := Nat.mod_le C.c (C.t C.k)
    have := Nat.mod_le C.c (C.t i)
    omega
  have h2 := Nat.le_of_dvd hJ0 hqJ
  have h3 : J + C.t C.k ≤ C.b := by
    have := C.c_lt
    have := Nat.le_of_dvd (by omega) (Nat.dvd_sub (C.t_dvd_b (by omega : C.k ≤ C.k + 1)) hqJ)
    omega
  omega

/-- **The nonzero rows.**  Let `J` be the least nonzero row and let `Z_N` vanish on
`eq:column-direction` for `J ≤ N < 2J`, `N < b`.  Then the nonzero rows are exactly `A_{t_i}`,
`m ≤ i ≤ k`, and they decrease strictly in `i`.  So `J = A_q`, and successive rows use
consecutive descending sources. -/
theorem column_rows (hQ : SlabLists C.b C.d C.c C.e Q)
    (hsucc : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (hw : NestedRows C w)
    {J : ℕ} (hJ : J ∈ activeRows C.c w) (least : ∀ y ∈ activeRows C.c w, J ≤ y)
    (H : ∀ N, J ≤ N → N < 2 * J → N < C.b → ColumnSumVanishes C.b C.c C.e N Q w) :
    ∃ m ≤ C.k, activeRows C.c w = (Icc m C.k).image (fun i => C.site (C.t i)) ∧
      (∀ i ∈ Icc m C.k, RowAt C i (C.site (C.t i))) ∧
      StrictAntiOn (fun i => C.site (C.t i)) (Set.Icc m C.k) := by
  classical
  have hJq := column_least hQ hsucc hw hJ least H
  obtain ⟨⟨hJ0, hJc⟩, -⟩ := mem_activeRows.1 hJ
  have dirs : ∀ x ∈ activeRows C.c w, ∀ i, RowAt C i x →
      ColumnDirections C.b C.c C.e (C.t i) x Q w := by
    intro x hx i hi n hn
    have := least x hx
    have := add_t_le hi hJq hJ0 hJc
    exact H (x + n) (by omega) (by omega) (by omega)
  -- the next source is attained, at a smaller row
  have next : ∀ i x, x ∈ activeRows C.c w → RowAt C i x → i < C.k →
      ∃ y ∈ activeRows C.c w, RowAt C (i + 1) y ∧ y < x := by
    intro i x hx hi hik
    have hg := column_consecutive hQ hsucc hw hx hi (dirs x hx i hi)
    by_contra hno
    have h2 : C.t (i + 2) ∣ C.t (i + 1) := by
      rw [← hg]
      refine Nat.dvd_gcd (C.t_dvd_b (by omega)) (Finset.dvd_gcd fun y hy => ?_)
      obtain ⟨hy, hyx⟩ := mem_filter.1 hy
      obtain ⟨j, hj⟩ := hw y hy
      have h1 := index_lt_of_lt hi hj hyx
      have h3 : j ≠ i + 1 := fun h => hno ⟨y, hy, h ▸ hj, hyx⟩
      exact (C.t_dvd (by omega : i + 2 ≤ j) (by have := hj.1; omega)).trans
        (hj.2.1 ▸ C.site_dvd _)
    have h3 := Nat.le_of_dvd (C.t_pos (by omega)) h2
    have h4 := C.t_strictMono (show i + 1 < i + 2 by omega) (by omega)
    omega
  set I := (range (C.k + 1)).filter fun i =>
    C.site (C.t i) ∈ activeRows C.c w ∧ RowAt C i (C.site (C.t i)) with hI
  have mem_I : ∀ i x, x ∈ activeRows C.c w → RowAt C i x → i ∈ I := by
    intro i x hx hi
    exact mem_filter.2 ⟨mem_range.2 (by have := hi.1; omega), hi.2.1 ▸ hx, hi.2.1 ▸ hi⟩
  have hIne : I.Nonempty := by
    exact ⟨C.k, mem_I _ J hJ hJq⟩
  set m := I.min' hIne with hm
  obtain ⟨hmk, hmx, hmr⟩ := mem_filter.1 (I.min'_mem hIne)
  rw [← hm] at hmx hmr
  have hmk' : m ≤ C.k := hmr.1
  have all : ∀ i, m ≤ i → i ≤ C.k →
      C.site (C.t i) ∈ activeRows C.c w ∧ RowAt C i (C.site (C.t i)) := by
    intro i hmi
    induction i, hmi using Nat.le_induction with
    | base => exact fun _ => ⟨hmx, hmr⟩
    | succ i _ ih =>
      intro hik
      obtain ⟨h1, h2⟩ := ih (by omega)
      obtain ⟨y, hy, hyr, -⟩ := next i _ h1 h2 (by omega)
      exact ⟨hyr.2.1 ▸ hy, hyr.2.1 ▸ hyr⟩
  have step : ∀ i, m ≤ i → i < C.k → C.site (C.t (i + 1)) < C.site (C.t i) := by
    intro i hmi hik
    obtain ⟨h1, h2⟩ := all i hmi (by omega)
    obtain ⟨y, -, hyr, hlt⟩ := next i _ h1 h2 hik
    rwa [hyr.2.1] at hlt
  refine ⟨m, hmk', ?_, fun i hi => (all i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2).2,
    strictAntiOn_of_succ_lt Set.ordConnected_Icc fun i _ hi hi' => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hw x hx
      exact mem_image.2 ⟨i, mem_Icc.2 ⟨I.min'_le i (mem_I i x hx hi), hi.1⟩, hi.2.1.symm⟩
    · intro hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact (all i (mem_Icc.1 hi).1 (mem_Icc.1 hi).2).1
  · rw [Nat.succ_eq_succ] at hi' ⊢
    exact step i hi.1 (by have := (Set.mem_Icc.1 hi').2; omega)

/-! ### The list hypotheses are satisfiable -/

/-- Lists on `ZMod 12` with `d = 3`, `c = 3`, `e = 0`. -/
def witnessList (u : ℕ) (s : ZMod 12) : ℚ :=
  if u = 0 then ![0, 1, -1] ⟨s.val % 3, Nat.mod_lt _ (by norm_num)⟩
  else if u = 1 then ![0, 1, 0, 0, 0, -1] ⟨(s - 1).val % 6, Nat.mod_lt _ (by norm_num)⟩
  else 0

/-- The hypotheses of `column_row_vanishes` on the lists and the steps hold together, at
`z = 3`, `z' = 6`, `P = b = 12`, `x = 3`. -/
theorem column_row_vanishes_nonvacuous :
    SlabLists 12 3 3 0 witnessList ∧ IsSucc 3 0 witnessList 3 6 ∧ ¬6 ∣ 3 ∧ (12 : ℕ) ≠ 6 ∧
      ColumnDirections 12 3 0 3 3 witnessList (fun _ => 0) := by
  have h0 : ∀ s : ZMod 12, witnessList 0 (3 - s) = -witnessList 0 s := by
    unfold witnessList
    decide +kernel
  have h1 : ∀ s : ZMod 12, witnessList 1 (2 - s) = -witnessList 1 s := by
    unfold witnessList
    decide +kernel
  have hz : ∀ u, 2 ≤ u → ∀ s : ZMod 12, witnessList u s = 0 := by
    intro u hu s
    rw [witnessList, ite_eq_right (by omega), ite_eq_right (by omega)]
  have p6 : ∀ s : ZMod 12, witnessList 0 (s + 6) = witnessList 0 s ∧
      witnessList 1 (s + 6) = witnessList 1 s := by
    unfold witnessList
    decide +kernel
  refine ⟨⟨by norm_num, by norm_num, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨by norm_num, by norm_num, ?_, ?_⟩, by norm_num, by norm_num, ?_⟩
  · simpa using h0
  · intro u s hu0 _ _
    rcases (show u = 1 ∨ 2 ≤ u by omega) with rfl | hu
    · have e : ((((3 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) : ℤ) : ZMod 12) - ((1 : ℕ) : ZMod 12) - s
          = 2 - s := by
        push_cast
        ring
      rw [e]
      exact h1 s
    · rw [hz u hu, hz u hu, neg_zero]
  · unfold witnessList
    decide +kernel
  · intro l hl
    have h := hl 0
    rw [zero_add] at h
    have key : ∀ s : ZMod 12, witnessList 0 s = witnessList 0 0 → s.val % 3 = 0 := by
      unfold witnessList
      decide +kernel
    have := key _ h
    rw [ZMod.val_natCast] at this
    omega
  · intro i h1 h2
    omega
  · intro i h1 h2
    omega
  · intro u hu s _
    rcases (show u = 0 ∨ u = 1 ∨ 2 ≤ u by omega) with rfl | rfl | hu'
    · exact (p6 s).1
    · exact (p6 s).2
    · rw [hz u hu', hz u hu']
  · intro t ht hp
    have hp1 : ∀ s : ZMod 12, witnessList 1 (s + t) = witnessList 1 s := fun s =>
      hp 1 (by norm_num) s (fun h => by
        have := h.1
        norm_num at this)
    have key : ∀ t : ZMod 12, (∀ s, witnessList 1 (s + t) = witnessList 1 s) →
        t.val % 6 = 0 := by
      unfold witnessList
      decide +kernel
    have h6 := (mem_H_nat (b := 12) (m := 6) (by norm_num) t.val).2
      (Nat.dvd_of_mod_eq_zero (key t hp1))
    rwa [ZMod.natCast_zmod_val] at h6
  · intro i _ h _ _ _ _ _ _
    simp [closingSum]

end SkewExistenceAyb.ClosingColumn
