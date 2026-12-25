/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.ActiveSolve
import SkewExistenceAyb.Caps.Witness

/-!
# An instance of a free active corner (`subsec:active-column`)

The word of span `7` with inputs `{0, 4}` and tests `{5, 7}`, paired with its turn, has a free
active corner at `x = 4` with `c = 1`, `p = 2`, and satisfies every hypothesis of
`eq:active-column`.
-/

namespace SkewExistenceAyb.Induction.ActiveWitness

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Coequal Finset
open SkewExistenceAyb.Caps.Witness
open PowerSeries (coeff)

/-- The heights of a word of span `7` with one raised position. -/
theorem height {A : Diagram} {xs ys : Finset ℕ} {t : ℕ} (hA : Words A xs ys)
    (h : ∀ k < 7, (∑ i ∈ range (k + 1),
      (((if i ∈ ys then 1 else 0) : ℤ) - (if i ∈ xs then 1 else 0))) = if k = t then 2 else 1) :
    ∀ k < 7, heightB A k = if k = t then 2 else 1 := fun k hk => by
  rw [← h k hk]
  unfold heightB wordHeight
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  rw [(hA.bits i (by omega)).1, (hA.bits i (by omega)).2]

/-- An item of a word with one raised position has width one. -/
theorem item_width {A : Diagram} {t b e : ℕ} (hh : ∀ k < 7, heightB A k = if k = t then 2 else 1)
    (item : IsPositiveItem (wordX A) (wordY A) b e) (eN : e < 7) : e - b ≤ 1 := by
  by_contra wide
  have h1 := item.above b le_rfl (by omega)
  have h2 := item.above (b + 1) (by omega) (by omega)
  change 1 < heightB A b at h1
  change 1 < heightB A (b + 1) at h2
  rw [hh b (by omega)] at h1
  rw [hh (b + 1) (by omega)] at h2
  split_ifs at h1 h2 <;> omega

/-- Strict entries of reach two or more vanish: a cut separates them. -/
theorem far {A : Diagram} {t : ℕ} (hA : IsConnectedSkew A) (hN : span A = 7)
    (hh : ∀ k < 7, heightB A k = if k = t then 2 else 1) {u v : ℕ} (uv : u + 2 ≤ v)
    (vN : v ≤ 7) : ent (cM hA hN) u (7 - v) = 0 := by
  obtain ⟨k, uk, kv, kt⟩ : ∃ k, u ≤ k ∧ k < v ∧ k ≠ t := by
    by_cases h : u = t
    · exact ⟨u + 1, by omega, by omega, by omega⟩
    · exact ⟨u, le_rfl, by omega, h⟩
  refine cM_eq_zero_of_cut hA hN (c := k) ⟨by omega, ?_⟩ uk kv vN
  rw [hh k (by omega), ite_eq_right kt]

/-- A vanishing diagonal entry: the letters of `U_A` cancel. -/
theorem diag_zero {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = 7) {k : ℕ}
    (cut : IsCut A k) (k0 : 0 < k)
    (h : ∀ i ≤ k, dh (k.toPNat k0) (uA hA i) = 0 ∨ coeff (k - i) (uS hA)⁻¹ = 0) :
    ent (cM hA hN) k (7 - k) = 0 := by
  rw [initial_column hA hN cut k0 (by have := cut.1; omega) le_rfl le_rfl,
    qS, PowerSeries.coeff_mul,
    Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_eq_zero fun i hi => ?_
  rw [mem_range] at hi
  rcases h i (by omega) with z | z
  · rw [dS, PowerSeries.coeff_mk, uS, PowerSeries.coeff_mk, z, zero_mul]
  · rw [z, mul_zero]

/-- The odd coefficients below `4` of the inverse of a series supported on even degrees. -/
theorem inv_odd {A : Diagram} (hA : IsConnectedSkew A) (h1 : uA hA 1 = 0) :
    coeff 1 (uS hA)⁻¹ = 0 ∧ (uA hA 3 = 0 → coeff 3 (uS hA)⁻¹ = 0) := by
  have c0 : PowerSeries.constantCoeff (uS hA) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
    exact one_ne_zero
  have e := PowerSeries.mul_inv_cancel _ c0
  have e1 := congrArg (coeff 1) e
  have e3 := congrArg (coeff 3) e
  rw [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (by omega)] at e1 e3
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.sub_zero, Nat.sub_self,
    Nat.reduceSub] at e1 e3
  simp only [uS, PowerSeries.coeff_mk, uA_zero, h1, zero_mul, add_zero, one_mul] at e1 e3
  have z1 : coeff 1 (uS hA)⁻¹ = 0 := e1
  refine ⟨z1, fun h3 => ?_⟩
  change coeff 1 (PowerSeries.mk (uA hA))⁻¹ = 0 at z1
  rw [h3, z1, mul_zero, zero_mul, add_zero, add_zero] at e3
  exact e3

/-- **A free active corner exists**, with every hypothesis of `active_column`. -/
theorem instance_exists : ∃ (F G : Diagram) (h : Coequal F G 7), FreeCorner h 6 1 2 4 ∧
    (∀ u T, 0 < T → T < 1 → u + T ≤ 7 → (4 ≤ u + T ∧ u < 4) ∨ (4 + 1 < u + T ∧ u ≤ 4 + 1) →
      ent h.xM u (7 - (u + T)) = 0) ∧
    IsCut F 1 ∧ IsCut G 1 ∧
    ∀ j, 1 ≤ j → j ≤ 1 → ent h.xM (4 + j) (7 - (4 + 1)) = ent h.xM j (7 - 1) := by
  obtain ⟨F, hF⟩ := exists_word
  have hG : Words (SkewGluing.rotate F) {3, 7} {0, 2} :=
    hF.rotate (fun k hk => by interval_cases k <;> decide)
      (fun k hk => by interval_cases k <;> decide)
  obtain ⟨xF, yF⟩ := hF.boundary (by decide) (by decide)
  obtain ⟨xG, yG⟩ := hG.boundary (by decide) (by decide)
  have hhF := height (t := 4) hF (fun k hk => by interval_cases k <;> decide)
  have hhG := height (t := 2) hG (fun k hk => by interval_cases k <;> decide)
  have h : Coequal F (SkewGluing.rotate F) 7 :=
    ⟨hF.conn, hG.conn, (cellSchur_rotate F).symm, hF.span_eq⟩
  have cut : ∀ {A : Diagram} {t : ℕ}, span A = 7 →
      (∀ k < 7, heightB A k = if k = t then 2 else 1) → ∀ k < 7, k ≠ t → IsCut A k :=
    fun sp hh k k7 kt => ⟨by omega, by rw [hh k k7, ite_eq_right kt]⟩
  have zF : ∀ u v, u < v → v ≤ 7 → (u ≠ 4 ∨ u + 2 ≤ v) →
      ent (cM h.left h.span_left) u (7 - v) = 0 := fun u v uv v7 c => by
    rcases c with c | c
    · exact cM_eq_zero_of_cut h.left h.span_left (cut h.span_left hhF u (by omega) c) le_rfl uv v7
    · exact far h.left h.span_left hhF c v7
  have zG : ∀ u v, u < v → v ≤ 7 → (u ≠ 2 ∨ u + 2 ≤ v) →
      ent (cM h.right h.span_right) u (7 - v) = 0 := fun u v uv v7 c => by
    rcases c with c | c
    · exact cM_eq_zero_of_cut h.right h.span_right (cut h.span_right hhG u (by omega) c) le_rfl
        uv v7
    · exact far h.right h.span_right hhG c v7
  have itemF : IsPositiveItem (wordX F) (wordY F) 4 5 := by
    refine ⟨by omega, by omega, ?_, ?_, fun k k1 k2 => ?_⟩
    · change heightB F 3 = 1
      rw [hhF 3 (by omega), ite_eq_right (by omega)]
    · change heightB F 5 = 1
      rw [hhF 5 (by omega), ite_eq_right (by omega)]
    · change 1 < heightB F k
      rw [hhF k (by omega), ite_eq_left (by omega)]
      omega
  obtain ⟨E, hE⟩ := exists_itemOf h.left itemF (by rw [h.span_left]; omega)
  have act : ent h.xM 4 (7 - 5) ≠ 0 := by
    have ex := hE.extreme_ne_zero h.left h.span_left
    rw [h.ent_xM, zG 4 5 (by omega) (by omega) (Or.inl (by omega)), zero_sub, neg_ne_zero]
    exact ex
  have F1 : uA h.left 1 = 0 := (isInput_uA h.left).support 1 (by rw [yF]; decide)
  have G1 : uA h.right 1 = 0 := (isInput_uA h.right).support 1 (by rw [yG]; decide)
  have G3 : uA h.right 3 = 0 := (isInput_uA h.right).support 3 (by rw [yG]; decide)
  have C : FreeCorner h 6 1 2 4 := by
    refine ⟨rfl, fun i j i7 j7 ij => ?_, one_pos, by omega, fun i ne => ?_, ?_, fun b e c => ?_⟩
    · rw [h.ent_xM]
      have e : j = 7 - (7 - j) := by omega
      rw [e, zF i (7 - j) (by omega) (by omega) (Or.inr (by omega)),
        zG i (7 - j) (by omega) (by omega) (Or.inr (by omega)), sub_zero]
    · unfold diagList at ne
      split_ifs at ne with i6
      swap
      · exact absurd rfl ne
      by_contra odd
      refine ne ?_
      rw [h.ent_xM, show 6 - i = 7 - (i + 1) by omega,
        zF i (i + 1) (by omega) (by omega) (Or.inl (by omega)),
        zG i (i + 1) (by omega) (by omega) (Or.inl (by omega)), sub_zero]
    · rw [diagList, ite_eq_left (by omega)]
      exact act
    · obtain ⟨item | item, eN, -⟩ := c
      · have := item_width hhF item eN
        omega
      · have := item_width hhG item eN
        omega
  refine ⟨F, _, h, C, fun u T T0 T1 => by omega, cut h.span_left hhF 1 (by omega) (by omega),
    cut h.span_right hhG 1 (by omega) (by omega), fun j j1 j2 => ?_⟩
  obtain rfl : j = 1 := by omega
  have d1F : ent (cM h.left h.span_left) 1 (7 - 1) = 0 := by
    refine diag_zero _ _ (cut h.span_left hhF 1 (by omega) (by omega)) one_pos fun i hi => Or.inl ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [uA_zero, dh_one]
    · rw [F1, dh_zero]
  have d1G : ent (cM h.right h.span_right) 1 (7 - 1) = 0 := by
    refine diag_zero _ _ (cut h.span_right hhG 1 (by omega) (by omega)) one_pos
      fun i hi => Or.inl ?_
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hi with rfl | rfl
    · rw [uA_zero, dh_one]
    · rw [G1, dh_zero]
  have d5F : ent (cM h.left h.span_left) 5 (7 - 5) = 0 := by
    refine diag_zero _ _ (cut h.span_left hhF 5 (by omega) (by omega)) (by omega) fun i hi => ?_
    by_cases i0 : i = 0
    · exact Or.inl (by rw [i0, uA_zero, dh_one])
    by_cases i4 : i = 4
    · exact Or.inr (by rw [i4]; exact (inv_odd _ F1).1)
    refine Or.inl ?_
    rw [(isInput_uA h.left).support i (by rw [yF]; simp [i0, i4]), dh_zero]
  have d5G : ent (cM h.right h.span_right) 5 (7 - 5) = 0 := by
    refine diag_zero _ _ (cut h.span_right hhG 5 (by omega) (by omega)) (by omega) fun i hi => ?_
    by_cases i0 : i = 0
    · exact Or.inl (by rw [i0, uA_zero, dh_one])
    by_cases i2 : i = 2
    · exact Or.inr (by rw [i2]; exact (inv_odd _ G1).2 G3)
    refine Or.inl ?_
    rw [(isInput_uA h.right).support i (by rw [yG]; simp [i0, i2]), dh_zero]
  rw [h.ent_xM, h.ent_xM, show 4 + 1 = 5 from rfl, d1F, d1G, d5F, d5G]

/-- `eq:active-column` on the instance. -/
theorem column_instance : ∃ (F G : Diagram) (h : Coequal F G 7),
    ent (cM h.left h.span_left) 5 (7 - 5) = ent (cM h.left h.span_left) 1 (7 - 1) ∧
      ent (cM h.right h.span_right) 5 (7 - 5) = ent (cM h.right h.span_right) 1 (7 - 1) := by
  obtain ⟨F, G, h, C, blank, cutF, cutG, period⟩ := instance_exists
  exact ⟨F, G, h, active_column C blank cutF cutG period 1 le_rfl le_rfl⟩

end SkewExistenceAyb.Induction.ActiveWitness
