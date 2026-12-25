/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.SortForm.Sorted

/-!
# The hypotheses of `staticForm_of_sort` are satisfiable

Two ages, pitch `f = p = 4`, `w = 0`, the receiver residue `3` and the donor residue `2`.  `A = B`
has its bit at the receiver at the first age and at the donor at the second, so the sort moves one
bit and the list `w_A` of the class `3` is `(1, 0)`.
-/

namespace SkewExistenceAyb.PhaseCoords.SortForm

open PowerSeries Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Grids
open SkewExistenceAyb.Induction

/-- A connected diagram from two lists of letters. -/
theorem exists_of_lists (N : ℕ) (x y : List ℤ) (closed : ClosedWord N (x.getD · 0) (y.getD · 0)) :
    ∃ A : Diagram, IsConnectedSkew A ∧ span A = N ∧
      (∀ k ≤ N, wordX A k = x.getD k 0 ∧ wordY A k = y.getD k 0) := by
  obtain ⟨A, hA, sA, wA, -⟩ := exists_connectedSkew_of_closedWord closed
  exact ⟨A, hA, sA, wA⟩

/-- **The static form of a sorted pair is realized** with two ages and a nonconstant list. -/
theorem sorted_witness : ∃ (A : Diagram) (S : PowerSeries HField) (Γ : Finset ℕ)
    (wAs wBs : ℕ → ℤ) (hs : ℕ), 3 ∈ Γ ∧
      classList A 8 4 4 3 2 0 3 0 = 1 ∧ classList A 8 4 4 3 2 0 3 1 = 0 ∧
      lastAge 8 4 4 2 0 3 = 1 ∧
      Nonempty (StaticForm Γ 3 S (classList A 8 4 4 3 2 0) (classList A 8 4 4 3 2 0)
        (lastAge 8 4 4 2 0) wAs wBs hs) := by
  have closed : ∀ (N : ℕ) (x y : List ℤ), 0 < N → y.getD 0 0 = 1 → x.getD 0 0 = 0 →
      y.getD N 0 = 0 → x.getD N 0 = 1 →
      (∀ k < N, 1 ≤ k → (x.getD k 0 = 0 ∨ x.getD k 0 = 1) ∧
        (y.getD k 0 = 0 ∨ y.getD k 0 = 1)) →
      (∀ k < N, 0 < wordHeight (x.getD · 0) (y.getD · 0) k) →
      wordHeight (x.getD · 0) (y.getD · 0) N = 0 → ClosedWord N (x.getD · 0) (y.getD · 0) :=
    fun N x y h0 h1 h2 h3 h4 h5 h6 h7 =>
      ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩, fun k k1 kN => h5 k kN k1, h6, h7⟩
  obtain ⟨A, hA, sA, lA⟩ := exists_of_lists 8 [0, 1, 0, 1, 1, 1, 0, 1, 1]
    [1, 1, 0, 1, 1, 1, 1, 0, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  obtain ⟨D, hD, sD, lD⟩ := exists_of_lists 8 [0, 1, 0, 1, 1, 1, 0, 1, 1]
    [1, 1, 1, 0, 1, 1, 1, 0, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  obtain ⟨F, hF, sF, lF⟩ := exists_of_lists 2 [0, 1, 1] [1, 1, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  obtain ⟨P, hP, sP, lP⟩ := exists_of_lists 4 [0, 0, 1, 1, 1] [1, 1, 0, 1, 0]
    (closed _ _ _ (by decide) rfl rfl rfl rfl (by decide) (by decide) (by decide))
  have AY : ∀ k ≤ 8, bit A .Y k = ([1, 1, 0, 1, 1, 1, 1, 0, 0] : List ℤ).getD k 0 :=
    fun k hk => (lA k hk).2
  have AX : ∀ k ≤ 8, bit A .X k = 1 - ([0, 1, 0, 1, 1, 1, 0, 1, 1] : List ℤ).getD k 0 :=
    fun k hk => by
      change 1 - wordX A k = _
      rw [(lA k hk).1]
  have DYv : ∀ k ≤ 8, bit D .Y k = ([1, 1, 1, 0, 1, 1, 1, 0, 0] : List ℤ).getD k 0 :=
    fun k hk => (lD k hk).2
  have DXv : ∀ k ≤ 8, bit D .X k = 1 - ([0, 1, 0, 1, 1, 1, 0, 1, 1] : List ℤ).getD k 0 :=
    fun k hk => by
      change 1 - wordX D k = _
      rw [(lD k hk).1]
  -- the sort of `A` is `D`
  have sortY : ∀ k ≤ 8, bit D .Y k =
      if k < 8 ∧ k % 4 = 3 then min (bit A .Y k) (bit A .Y ((k / 4 + 0) * 4 + 2))
      else if k < 8 ∧ k % 4 = 2 ∧ 0 ≤ k / 4 then
        max (bit A .Y ((k / 4 - 0) * 4 + 3)) (bit A .Y k)
      else bit A .Y k := by
    intro k hk
    have j1 : (k / 4 + 0) * 4 + 2 ≤ 8 ∨ ¬(k < 8 ∧ k % 4 = 3) := by omega
    have j2 : (k / 4 - 0) * 4 + 3 ≤ 8 ∨ ¬(k < 8 ∧ k % 4 = 2 ∧ 0 ≤ k / 4) := by omega
    split_ifs with h1 h2
    · rw [DYv k hk, AY k hk, AY _ (by omega)]
      obtain rfl | rfl : k = 3 ∨ k = 7 := by omega
      all_goals decide
    · rw [DYv k hk, AY k hk, AY _ (by omega)]
      obtain rfl | rfl : k = 2 ∨ k = 6 := by omega
      all_goals decide
    · rw [DYv k hk, AY k hk]
      obtain rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 4 ∨ k = 5 ∨ k = 8 := by omega
      all_goals decide
  have sortX : ∀ k ≤ 8, bit D .X k = bit A .X k := fun k hk => by rw [DXv k hk, AX k hk]
  have one : ratio hA hA = 1 := by
    rw [ratio, PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]
      exact one_ne_zero)]
  have port : ∀ j ≤ 2, bit D Label.Y (j * 4 + 0) = bit F .Y j ∧
      bit D .X (j * 4 + 0) = bit F .X j := by
    intro j hj
    have FY : bit F .Y j = ([1, 1, 0] : List ℤ).getD j 0 := (lF j hj).2
    have FX : bit F .X j = 1 - ([0, 1, 1] : List ℤ).getD j 0 := by
      change 1 - wordX F j = _
      rw [(lF j hj).1]
    rw [DYv _ (by omega), DXv _ (by omega), FY, FX]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals decide
  have off : ∀ l : Label, ∀ r < 4, (l, r) ≠ (Label.Y, 0) → (l, r) ≠ (Label.X, 0) → ∃ c : ℤ,
      ∀ k ≤ 2 * 4 + 0, k % 4 = r → bit D l k = c ∧ bit D l k = c := by
    intro l r r4 nY nX
    have r0 : 0 < r := Nat.pos_of_ne_zero fun c => by
      subst c
      cases l
      exacts [nX rfl, nY rfl]
    refine ⟨bit D l r, fun k hk h => and_self_iff.2 ?_⟩
    obtain rfl | rfl : k = r ∨ k = r + 4 := by omega
    · rfl
    cases l
    · rw [DXv _ (by omega), DXv r (by omega)]
      obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      all_goals decide
    · rw [DYv _ (by omega), DYv r (by omega)]
      obtain rfl | rfl | rfl : r = 1 ∨ r = 2 ∨ r = 3 := by omega
      all_goals decide
  have hR := isConnectedSkew_rotate hD
  have sR : span (rotate D) = 8 := span_rotate.trans sD
  have RY : ∀ k ≤ 8, wordY (rotate D) k = ([0, 1, 0, 1, 1, 1, 0, 1, 1] : List ℤ).getD (8 - k) 0 :=
    fun k hk => by
      have h : bit (rotate D) .Y k = 1 - bit D .X (8 - k) := by
        rw [bit_rotate hD (by omega), sD]
        rfl
      change wordY (rotate D) k = 1 - bit D .X (8 - k) at h
      rw [h, DXv _ (by omega), sub_sub_cancel]
  have RX : ∀ k ≤ 8, wordX (rotate D) k = ([1, 1, 1, 0, 1, 1, 1, 0, 0] : List ℤ).getD (8 - k) 0 :=
    fun k hk => by
      have h : bit (rotate D) .X k = 1 - bit D .Y (8 - k) := by
        rw [bit_rotate hD (by omega), sD]
        rfl
      change 1 - wordX (rotate D) k = 1 - bit D .Y (8 - k) at h
      rw [← DYv _ (by omega : 8 - k ≤ 8)]
      omega
  have pre : ∀ k < 4, wordX P k = wordX (rotate D) k ∧ wordY P k = wordY (rotate D) k := by
    intro k hk
    rw [(lP k (by omega)).1, (lP k (by omega)).2, RX k (by omega), RY k (by omega)]
    obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    all_goals decide
  have eX : ∀ j < 4, wordX (rotate D) j = 1 → ∀ a, a * 4 + j < span (rotate D) →
      wordX (rotate D) (a * 4 + j) = 1 := by
    intro j hj h a ha
    rw [sR] at ha
    obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
    · rwa [Nat.zero_mul, Nat.zero_add]
    rw [RX _ (by omega)]
    rw [RX _ (by omega)] at h
    obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    all_goals revert h; decide
  have eY : ∀ s < 4, wordY (rotate D) s = 0 → ∀ a, a * 4 + s ≤ span (rotate D) →
      wordY (rotate D) (a * 4 + s) = 0 := by
    intro s hs h a ha
    rw [sR] at ha
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    · rwa [Nat.zero_mul, Nat.zero_add]
    all_goals
      rw [RY _ (by omega)]
      rw [RY _ (by omega)] at h
      obtain rfl | rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 := by omega
      all_goals first | omega | (revert h; decide)
  have nz : vA hP (turnedRes 8 4 3) ≠ 0 := by
    refine signal_ne_zero_of_bit hP (l := .X) (k := 1) (by omega) ?_
    change 1 - wordX P 1 = 1
    rw [(lP 1 (by omega)).1]
    decide
  have mem3 : 3 ∈ classes 4 4 3 := by decide
  have d3 : donorRes 4 4 2 0 3 = 2 := by decide
  have ages : ∀ c ∈ classes 4 4 3, lastAge 8 4 4 2 0 c < 2 := fun c hc =>
    lastAge_lt (M := 2) (f := 4) (w := 0) (by omega) (by omega) dvd_rfl (by omega) hc
  obtain ⟨S, Γ, wAs, wBs, hs, mem, -, -, form⟩ := staticForm_of_sort hA hA hD hD hF hF rfl (N := 8)
    (p := 4) (r₁ := 3) (r₂ := 2) (e := 0) (f := 4) (w := 0) (M := 2) sA sD sD (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (fun t => by omega)
    (fun j _ hj => by
      rw [one, coeff_one, ite_eq_right fun c => hj (by rw [c]; exact dvd_zero 4)])
    sortX sortX sortY sortY ⟨2, rfl⟩ ⟨1, rfl⟩ ⟨1, rfl⟩ dvd_rfl (by omega) (by omega) rfl
    (by omega) sF sF rfl (pY := (.Y, 0)) le_rfl (by simp) ⟨0, rfl⟩ ⟨0, rfl⟩ port port off hP sP
    pre eX eY ages (c₀ := 3) mem3 (by rw [d3]; simp) (by
      rw [d3, DYv 2 (by omega)]
      rfl) nz
  have moved3 : moved A 4 3 2 0 3 := by
    refine ⟨rfl, ?_, ?_⟩
    · rw [AY 3 (by omega)]; rfl
    · change bit A .Y 2 = 0
      rw [AY 2 (by omega)]; rfl
  have still7 : ¬moved A 4 3 2 0 7 := by
    rintro ⟨-, h, -⟩
    rw [AY 7 (by omega)] at h
    exact absurd h (by decide)
  have p3 : partner 4 2 0 3 / 4 = 0 := by decide
  refine ⟨A, S, Γ, wAs, wBs, hs, mem, ?_, ?_, by decide, form⟩
  · rw [classList, p3]
    exact ite_eq_left ⟨le_rfl, by omega, moved3⟩
  · rw [classList, p3]
    exact ite_eq_right fun h => still7 h.2.2

end SkewExistenceAyb.PhaseCoords.SortForm
