/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.SortedNormalized
import SkewExistenceAyb.SortForm.SortedWitness

/-!
# The hypotheses of `staticForm_of_sort_normalized` are satisfiable

Both selected slots in the first label, at the phases `0` and `2 = w`.  Two ages, pitch
`f = p = 6`, the receiver residue `5` and the donor residue `4`.  `A = B` has its bit at the
receiver at the first age and at the donor at the second, so the sort moves one bit and the list
`w_A` of the class `5` is `(1, 0)`.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- **The layout with both selected slots in the first label is realized**, with two ages and a
nonconstant list. -/
theorem sorted_normalized_witness : ∃ (A : Diagram) (S : PowerSeries HField) (Γ : Finset ℕ)
    (wAs wBs : ℕ → ℤ) (hs : ℕ), 5 ∈ Γ ∧
      classList A 14 6 6 5 4 0 5 0 = 1 ∧ classList A 14 6 6 5 4 0 5 1 = 0 ∧
      lastAge 14 6 6 4 0 5 = 1 ∧
      Nonempty (StaticForm Γ 5 S (classList A 14 6 6 5 4 0) (classList A 14 6 6 5 4 0)
        (lastAge 14 6 6 4 0) wAs wBs hs) := by
  have closed : ∀ (N : ℕ) (x y : List ℤ), 0 < N → y.getD 0 0 = 1 → x.getD 0 0 = 0 →
      y.getD N 0 = 0 → x.getD N 0 = 1 →
      (∀ k < N, 1 ≤ k → (x.getD k 0 = 0 ∨ x.getD k 0 = 1) ∧
        (y.getD k 0 = 0 ∨ y.getD k 0 = 1)) →
      (∀ k < N, 0 < wordHeight (x.getD · 0) (y.getD · 0) k) →
      wordHeight (x.getD · 0) (y.getD · 0) N = 0 → ClosedWord N (x.getD · 0) (y.getD · 0) :=
    fun N x y h0 h1 h2 h3 h4 h5 h6 h7 =>
      ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, fun k k1 kN => h5 k kN k1, h6, h7⟩
  obtain ⟨A, hA, sA, lA⟩ := exists_of_lists 14 [0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1]
    [1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  obtain ⟨D, hD, sD, lD⟩ := exists_of_lists 14 [0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1, 1]
    [1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  obtain ⟨F, hF, sF, lF⟩ := exists_of_lists 2 [0, 1, 1] [1, 1, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  obtain ⟨P, hP, sP, lP⟩ := exists_of_lists 6 [0, 1, 0, 0, 1, 1, 1]
    [1, 1, 0, 1, 0, 1, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  have AY : ∀ k ≤ 14, bit A .Y k = ([1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 0, 0, 1,
      0] : List ℤ).getD k 0 :=
    fun k hk => (lA k hk).2
  have AX : ∀ k ≤ 14, bit A .X k = 1 - ([0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1,
      1] : List ℤ).getD k 0 :=
    fun k hk => by
      change 1 - wordX A k = _
      rw [(lA k hk).1]
  have DYv : ∀ k ≤ 14, bit D .Y k = ([1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1,
      0] : List ℤ).getD k 0 :=
    fun k hk => (lD k hk).2
  have DXv : ∀ k ≤ 14, bit D .X k = 1 - ([0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1,
      1] : List ℤ).getD k 0 :=
    fun k hk => by
      change 1 - wordX D k = _
      rw [(lD k hk).1]
  -- the sort of `A` is `D`
  have sortY : ∀ k ≤ 14, bit D .Y k =
      if k < 14 ∧ k % 6 = 5 then min (bit A .Y k) (bit A .Y ((k / 6 + 0) * 6 + 4))
      else if k < 14 ∧ k % 6 = 4 ∧ 0 ≤ k / 6 then
        max (bit A .Y ((k / 6 - 0) * 6 + 5)) (bit A .Y k)
      else bit A .Y k := by
    intro k hk
    split_ifs with h1 h2
    · rw [DYv k hk, AY k hk, AY _ (by omega)]
      obtain rfl | rfl : k = 5 ∨ k = 11 := by omega
      all_goals decide
    · rw [DYv k hk, AY k hk, AY _ (by omega)]
      obtain rfl | rfl : k = 4 ∨ k = 10 := by omega
      all_goals decide
    · rw [DYv k hk, AY k hk]
      obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 12 ∨ k = 13 ∨
          k = 14 := by omega
      all_goals decide
  have sortX : ∀ k ≤ 14, bit D .X k = bit A .X k := fun k hk => by rw [DXv k hk, AX k hk]
  have one : ratio hA hA = 1 := by
    rw [ratio, PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)]
  have port : ∀ j ≤ 2, bit D Label.Y (j * 6 + 0) = bit F .Y j ∧
      bit D Label.Y (j * 6 + 2) = bit F .X j := by
    intro j hj
    have FY : bit F .Y j = ([1, 1, 0] : List ℤ).getD j 0 := (lF j hj).2
    have FX : bit F .X j = 1 - ([0, 1, 1] : List ℤ).getD j 0 := by
      change 1 - wordX F j = _
      rw [(lF j hj).1]
    rw [DYv _ (by omega), DYv _ (by omega), FY, FX]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide
  have off : ∀ l : Label, ∀ r < 6, (l, r) ≠ (Label.Y, 0) → (l, r) ≠ (Label.Y, 2) → ∃ c : ℤ,
      ∀ k ≤ 2 * 6 + 2, k % 6 = r → bit D l k = c ∧ bit D l k = c := by
    intro l r r6 nY nX
    refine ⟨bit D l r, fun k hk h => and_self_iff.2 ?_⟩
    obtain rfl | rfl | rfl : k = r ∨ k = r + 6 ∨ k = r + 12 := by omega
    · rfl
    all_goals
      cases l
      · rw [DXv _ (by omega), DXv r (by omega)]
        obtain rfl | rfl | rfl | rfl | rfl | rfl :
          r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        all_goals first | omega | decide
      · have r0 : r ≠ 0 := fun c => nY (by rw [c])
        have r2 : r ≠ 2 := fun c => nX (by rw [c])
        rw [DYv _ (by omega), DYv r (by omega)]
        obtain rfl | rfl | rfl | rfl : r = 1 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
        all_goals first | omega | decide
  have hR := isConnectedSkew_rotate hD
  have sR : span (rotate D) = 14 := span_rotate.trans sD
  have RY : ∀ k ≤ 14, wordY (rotate D) k = ([0, 1, 1, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 1,
      1] : List ℤ).getD (14 - k) 0 :=
    fun k hk => by
      have h : bit (rotate D) .Y k = 1 - bit D .X (14 - k) := by
        rw [bit_rotate hD (by omega), sD]
        rfl
      change wordY (rotate D) k = 1 - bit D .X (14 - k) at h
      rw [h, DXv _ (by omega), sub_sub_cancel]
  have RX : ∀ k ≤ 14, wordX (rotate D) k = ([1, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1,
      0] : List ℤ).getD (14 - k) 0 :=
    fun k hk => by
      have h : bit (rotate D) .X k = 1 - bit D .Y (14 - k) := by
        rw [bit_rotate hD (by omega), sD]
        rfl
      change 1 - wordX (rotate D) k = 1 - bit D .Y (14 - k) at h
      rw [← DYv _ (by omega : 14 - k ≤ 14)]
      omega
  have pre : ∀ k < 6, wordX P k = wordX (rotate D) k ∧ wordY P k = wordY (rotate D) k := by
    intro k hk
    rw [(lP k (by omega)).1, (lP k (by omega)).2, RX k (by omega), RY k (by omega)]
    obtain rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    all_goals decide
  have eX : ∀ j < 6, wordX (rotate D) j = 1 → ∀ a, a * 6 + j < span (rotate D) →
      wordX (rotate D) (a * 6 + j) = 1 := by
    intro j hj h a ha
    rw [sR] at ha
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    · rwa [Nat.zero_mul, Nat.zero_add]
    all_goals
      rw [RX _ (by omega)]
      rw [RX _ (by omega)] at h
      obtain rfl | rfl | rfl | rfl | rfl | rfl :
        j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
      all_goals first | omega | (revert h; decide)
  have eY : ∀ s < 6, wordY (rotate D) s = 0 → ∀ a, a * 6 + s ≤ span (rotate D) →
      wordY (rotate D) (a * 6 + s) = 0 := by
    intro s hs h a ha
    rw [sR] at ha
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    · rwa [Nat.zero_mul, Nat.zero_add]
    all_goals
      rw [RY _ (by omega)]
      rw [RY _ (by omega)] at h
      obtain rfl | rfl | rfl | rfl | rfl | rfl :
        s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
      all_goals first | omega | (revert h; decide)
  have nz : vA hP (turnedRes 14 6 5) ≠ 0 := by
    refine signal_ne_zero_of_bit hP (l := .X) (k := 3) (by omega) ?_
    change 1 - wordX P 3 = 1
    rw [(lP 3 (by omega)).1]
    decide
  have mem5 : 5 ∈ classes 6 6 5 := by decide
  have d5 : donorRes 6 6 4 0 5 = 4 := by decide
  have ages : ∀ c ∈ classes 6 6 5, lastAge 14 6 6 4 0 c < 2 := fun c hc =>
    lastAge_lt (M := 2) (f := 6) (w := 2) (by omega) (by omega) dvd_rfl (by omega) hc
  have unsel : ∀ c ∈ classes 6 6 5, (Label.Y, donorRes 6 6 4 0 c) ≠ (Label.Y, 2) := by
    intro c hc h
    have : c = 5 := by
      rw [classes, mem_filter, mem_range] at hc
      omega
    rw [this, d5] at h
    exact absurd (Prod.ext_iff.1 h).2 (by decide)
  obtain ⟨S, Γ, wAs, wBs, hs, mem, -, -, form⟩ := staticForm_of_sort_normalized hA hA hD hD hF hF
    rfl (N := 14) (p := 6) (r₁ := 5) (r₂ := 4) (e := 0) (f := 6) (w := 2) (M := 2) sA sD sD
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by omega)
    (fun j _ hj => by
      rw [one, coeff_one, ite_eq_right fun c => hj (by rw [c]; exact dvd_zero 6)])
    sortX sortX sortY sortY ⟨3, rfl⟩ ⟨2, rfl⟩ ⟨2, rfl⟩ dvd_rfl (by omega) (by omega) rfl
    (by omega) sF sF rfl (pY := (.Y, 0)) (pX := (.Y, 2)) (by omega) le_rfl rfl (by simp) ⟨0, rfl⟩
    ⟨1, rfl⟩ ⟨1, rfl⟩ unsel port port off hP sP pre eX eY ages (c₀ := 5) mem5
    (by rw [d5]; simp) (by
      rw [d5, DYv 4 (by omega)]
      rfl) nz
  have moved5 : moved A 6 5 4 0 5 := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [AY 5 (by omega)]; rfl
    · change bit A .Y 4 = 0
      rw [AY 4 (by omega)]; rfl
  have still11 : ¬moved A 6 5 4 0 11 := by
    rintro ⟨-, h, -⟩
    rw [AY 11 (by omega)] at h
    exact absurd h (by decide)
  have p5 : partner 6 4 0 5 / 6 = 0 := by decide
  refine ⟨A, S, Γ, wAs, wBs, hs, mem, ?_, ?_, by decide, form⟩
  · rw [classList, p5]
    exact ite_eq_left ⟨le_rfl, by omega, moved5⟩
  · rw [classList, p5]
    exact ite_eq_right fun h => still11 h.2.2

end SkewExistenceAyb.PhaseCoords.SortForm
