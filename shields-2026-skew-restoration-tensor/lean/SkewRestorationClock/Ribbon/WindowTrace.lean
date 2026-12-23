/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/WindowTrace.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Operators.LogDet
import SkewRestorationClock.Ribbon.PairedDet

/-!
# The logarithmic variation of a local determinant on a cut square

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`): "On a cut square the principal block uses the local
padded inverse with the original multipliers through the square length minus one.  For its
determinant `d`, cyclicity gives `tr (M_{z^i} P_loc) = ∂_{z^i} log d`."

* `trace_projOpOf`: for any `L` and any `U` with nonzero constant term,
  `tr (M_g · M_{1/U} L M_{HU}) = tr (L M_{Hg})`.
* `window_logDeriv`: let `L` be the padded inverse of `M_H` with cuts at `a` and `a + w + 1`, `d` the
  determinant of the local selected square (the padded inverse `L[J, J]` of `M^{(w)}_H`, selection the
  window flags) and `D` a variation with `D H = H f` in the degrees below `m`, every selected row of
  the window being below `m`.  Then `D d = d · tr (M^{(w)}_f · P_J)` with `P_J` the principal block of
  `P = M_{1/U} L M_V` on the window.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

section Trace

variable {K : Type*} [Field K]

theorem trace_projOpOf {w : ℕ} (L : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (H U g : K⟦X⟧)
    (hU : constantCoeff U ≠ 0) :
    Matrix.trace (mulMat w g * projOpOf L H U) = Matrix.trace (L * mulMat w (H * g)) := by
  have hBA : mulMat w (H * U) * mulMat w U⁻¹ = mulMat w H := mulMat_mul_inv_mul H U hU
  have hcomm : mulMat w g * mulMat w U⁻¹ = mulMat w U⁻¹ * mulMat w g := mulMat_comm _ _
  have hB : mulMat w (H * U) * (mulMat w g * mulMat w U⁻¹) = mulMat w (H * g) := by
    rw [hcomm, ← Matrix.mul_assoc, hBA, ← mulMat_mul]
  unfold projOpOf
  calc Matrix.trace (mulMat w g * (mulMat w U⁻¹ * L * mulMat w (H * U)))
      = Matrix.trace (mulMat w (H * U) * (mulMat w g * mulMat w U⁻¹ * L)) := by
        rw [show mulMat w g * (mulMat w U⁻¹ * L * mulMat w (H * U)) =
            (mulMat w g * mulMat w U⁻¹ * L) * mulMat w (H * U) by
          simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    _ = Matrix.trace (L * mulMat w (H * g)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (mulMat w g), hB,
          Matrix.trace_mul_comm]

variable {m : ℕ} {H f : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **`D d = d tr (M_f P_J)` for the determinant of the local square of a cut window.** -/
theorem window_logDeriv (D : Derivation ℤ K K) (hL : IsPaddedInverse (mulMat m H) L C I) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1))) (U : K⟦X⟧)
    (hU : constantCoeff U ≠ 0) (hD : IsVariation D m H f)
    (hrow : ∀ i ∈ I, a ≤ (i : ℕ) → (i : ℕ) < a + (w + 1) → (i : ℕ) < m)
    (e : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) ≃
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I)) :
    D (squareOf (mulMat w H) e).det = (squareOf (mulMat w H) e).det *
      Matrix.trace (mulMat w f * blk (projOpOf L H U) a a (w + 1)) := by
  have hloc := isPaddedInverse_blk hL hw hc1 hc2
  rw [det_derivation_square D hloc e, blk_projOpOf L H U hw hc1 hc2]
  congr 1
  have h1 : mulMat w U⁻¹ * blk L a a (w + 1) * mulMat w (H * U) =
      projOpOf (blk L a a (w + 1)) H U := rfl
  rw [h1, trace_projOpOf _ H U f hU, matD_mulMat]
  refine trace_mul_congr hloc fun i hi c _ => ?_
  rw [mulMat_apply, mulMat_apply]
  split_ifs with hh
  · rw [coeff_serD]
    have hi' := (Finset.mem_filter.mp hi).2
    have h2 := hrow (winEmb a w hw i) hi' (by simp [winEmb])
      (by simp only [winEmb]; have := i.2; omega)
    have hlt : (i : ℕ) < m := by simp only [winEmb] at h2; omega
    simpa using hD _ (by omega)
  · rfl

end Trace

end SkewRestorationClock.Operators
