/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# The pair of original cap solves in the lower field

Both physical true cap seats are vacant before any live selection. The
inclusive original comparison therefore gives a product of two constant
lower-field factors, not a product that exists only at the selected pole.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner Polynomial

/-- The two genuine lower cap products agree through the inclusive marked
width. All four slopes vanish on the actual original readings, so this
comparison holds over the lower field itself for every center. -/
theorem ordinary_no_tail_lower_cap_product {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    (α : markedCapLowerField ω.width) :
    let F := ω.compose D
    let w := ω.width
    ∀ k ≤ w,
      (directedMarkedCapCenter H w α * directedMarkedCapCenter (rotate H) w α).coeff k =
      (directedMarkedCapCenter F w α * directedMarkedCapCenter (rotate F) w α).coeff k := by
  intro F w k hk
  have hF := hω.1.isConnectedSkew_compose hD
  have hs := span_eq_of_cellSchur_eq hF hH hwhole
  have hw : 0 < w := by
    have he : (0 : ℤ) < (w : ℤ) := by
      change 0 < ω.widthZ
      have := hω.width_pos
      omega
    exact_mod_cast he
  obtain ⟨hspan, cF, cFr⟩ := ordinary_source_marked_square_cuts hω hp hD
  obtain ⟨hM, hMr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hH hwhole
  obtain ⟨hS, hSr⟩ := ordinary_no_tail_true_caps hω ha hp hph hD hF rfl
  have hF₀ := (physical_square_cut_after_iff_word_height hF hspan).mp cF
  have hFr₀ := (physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hF)
    (by rwa [span_rotate])).mp cFr
  have hH₀ := (physical_square_cut_after_iff_word_height hH (by omega : w < span H)).mp hM.2.2
  have hHr₀ := (physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hH)
    (by rw [span_rotate]; omega : w < span (rotate H))).mp hMr.2.2
  have hi := inclusive_actual_affine_cap_product hF hH hwhole hw hspan hF₀ hFr₀ hH₀ hHr₀ α k hk
  have f (E : Diagram) (hv : NoTailVacant E w) :
      ordinaryRawCoframe α (directedMarkedCapCenter E w α) (directedMarkedCapSlope E w) =
        (directedMarkedCapCenter E w α).map Polynomial.C := by
    rw [ordinary_no_tail_vacant_cap_slope hv]
    simp only [ordinaryRawCoframe, sub_zero, Polynomial.map_zero, mul_zero, add_zero]
  rw [f F hS.1, f (rotate F) hSr.1, f H hM.1, f (rotate H) hMr.1,
    ← Polynomial.map_mul, ← Polynomial.map_mul, Polynomial.coeff_map, Polynomial.coeff_map] at hi
  exact Polynomial.C_injective hi.symm

end SkewRestorationBash
