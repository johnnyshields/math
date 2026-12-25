/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Layers.WeakHeads

/-!
# The stopped power as one statement

`lem:stopped-power` from the weak head: the union through the true stop is constructed, its input
is `T U_F` through `s`, and at `a = D` with `T = 1` through `s` the rows `D + i`, `0 < i ≤ s`,
of the comparison vanish.
-/

namespace SkewExistenceAyb.Closeout

open Finset SkewGluing SkewExistenceAyb.Layers SkewRestorationClock.Words
open PowerSeries (coeff)

/-- **`lem:stopped-power`**, both assertions, for a weak head of width `w` at `a` with the letters
after it through the stop literal. -/
theorem stopped_power_lemma {F G : Diagram} (hF : IsConnectedSkew F) (hG : IsConnectedSkew G)
    (D a w s e : ℕ) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = a + w) (B : HField)
    (T : PowerSeries HField) (hB : B ≠ 0) (hT : coeff 0 T = 1) (hsD : s < D)
    (lag : ∀ k < D, uA hG k = uA hF k)
    (cut : ∀ k < a, coeff k (qS hF ℓ) = 0)
    (low : ∀ k < a, coeff k (qS hG ℓ - qS hF ℓ) = 0)
    (series : ∀ i ≤ s, coeff (a + i) (qS hG ℓ - qS hF ℓ) = B * coeff i T)
    (hse : s ≤ e) (hwe : w ≤ e) (heD : e < D + w) (hFe : a + e < span F) (hGe : a + e < span G)
    (before : heightB F (a - 1) = 1) (stop : heightB F (a + e) = 1)
    (one : ∑ i ∈ range (w + 1), gain F G (a + i) = 1)
    (literal : ∀ i, w < i → i ≤ e → (a + i ∈ boundaryY F ↔ a + i ∈ boundaryY G) ∧
      (a + i ∈ boundaryX F ↔ a + i ∈ boundaryX G)) :
    ∃ (W : Diagram) (hW : IsConnectedSkew W), span W = e + 1 ∧ Stopped F G W a ∧
      (∀ k ≤ s, uA hW k = coeff k (T * uS hF)) ∧
      (a = D → uA hG D ≠ uA hF D → (∀ i, 0 < i → i ≤ s → coeff i T = 0) →
        ∀ i, 0 < i → i ≤ s → coeff (D + i) (uS hG * (uS hF)⁻¹) = 0 ∧
          ∀ m : ℕ+, coeff (D + i) (qS hG m - qS hF m) = 0) := by
  obtain ⟨W, hW, hs, hst, -, -, input⟩ := stopped_power_weak hF hG D a w s e ℓ hℓ B T hB hT hsD
    lag cut low series hse hwe heD hFe hGe before stop one literal
  refine ⟨W, hW, hs, hst, input, fun haD first hT1 i hi0 hi => ?_⟩
  have unit : ∀ k ≤ s, uA hW k = uA hF k := by
    intro k hk
    rw [input k hk, PowerSeries.coeff_mul, sum_eq_single (0, k)]
    · rw [hT, one_mul, uS, PowerSeries.coeff_mk]
    · rintro ⟨x, y⟩ hxy hne
      rw [HasAntidiagonal.mem_antidiagonal] at hxy
      have hx : 0 < x := by
        rcases Nat.eq_zero_or_pos x with h | h
        · exact absurd (show (x, y) = (0, k) by rw [h, show y = k by omega]) hne
        · exact h
      rw [hT1 x hx (by omega), zero_mul]
    · exact fun h => absurd (HasAntidiagonal.mem_antidiagonal.2 (Nat.zero_add k)) h
  exact stopped_rows hF hG hW D s hsD lag first (haD ▸ hst) (by omega) unit i hi0 hi

end SkewExistenceAyb.Closeout
