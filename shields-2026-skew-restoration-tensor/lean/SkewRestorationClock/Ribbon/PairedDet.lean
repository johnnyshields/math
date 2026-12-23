/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/PairedDet.lean (border matching and window readout)
import SkewRestorationClock.Ribbon.EdgeCommon
import SkewRestorationClock.Operators.LogDet

/-!
# The paired determinant product and rank sum

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`), the final paragraph: "For its determinant `d`,
cyclicity gives `tr(M_{z^i} P_loc) = ∂_{z^i} log d` and `tr P_loc = rank L_loc`", hence the paired
product of the two weak determinants and the sum of ranks are determined by the paired sum
`P^+ + P^-`.

* `paired_logDeriv_common`: for two boards with the same terminal Schur complement, the logarithmic
  variation of the product `d^+ d^-` of the determinants of the two readings (the selected squares
  of the board and of its turn) is common to the boards, for every variation `∂_f`.
* `paired_rank_common`: the sum of the ranks of the two readings is common.

The step from equal logarithmic variations to equality up to a scalar is separate (it concerns
the constants of the function field), and is not proved here.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}

/-- The logarithmic variation of the paired product of the determinants of the selected squares
of a board and of its turn is `tr (M_f (P^+ + P^-))`. -/
theorem logDeriv_pair {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m H) L C I) (h0 : 0 ∉ C) (hlast : Fin.last m ∉ I)
    (e : C ≃ I) (e' : I.map Fin.revPerm.toEmbedding ≃ C.map Fin.revPerm.toEmbedding)
    {D : Derivation ℤ K K} {f : K⟦X⟧} (hD : IsVariation D m H f) :
    D ((squareOf (mulMat m H) e).det * (squareOf (mulMat m H) e').det) /
        ((squareOf (mulMat m H) e).det * (squareOf (mulMat m H) e').det) =
      Matrix.trace (mulMat m f * (projOp m L H + projOp m (antiT L) H)) := by
  obtain ⟨hL', h0', hl'⟩ := board_antiT hL h0 hlast
  have n1 := det_square_ne_zero hL e
  have n2 := det_square_ne_zero hL' e'
  have l1 := partial_log_det D hL hlast h0 hD e
  have l2 := partial_log_det D hL' hl' h0' hD e'
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, l1, l2, Matrix.mul_add, Matrix.trace_add]
  field_simp
  ring

/-- **Common logarithmic variation of the paired determinant product** (`lem:paired`).  Two
boards with the same terminal Schur complement have the same logarithmic variation of
`d^+ d^-` for every variation. -/
theorem paired_logDeriv_common
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    (eF : CF ≃ IF) (eF' : IF.map Fin.revPerm.toEmbedding ≃ CF.map Fin.revPerm.toEmbedding)
    (eH : CH ≃ IH) (eH' : IH.map Fin.revPerm.toEmbedding ≃ CH.map Fin.revPerm.toEmbedding)
    {D : Derivation ℤ K K} {f : K⟦X⟧} (hD : IsVariation D m H f) :
    D ((squareOf (mulMat m H) eF).det * (squareOf (mulMat m H) eF').det) /
        ((squareOf (mulMat m H) eF).det * (squareOf (mulMat m H) eF').det) =
      D ((squareOf (mulMat m H) eH).det * (squareOf (mulMat m H) eH').det) /
        ((squareOf (mulMat m H) eH).det * (squareOf (mulMat m H) eH').det) := by
  rw [logDeriv_pair hF h0F hlastF eF eF' hD, logDeriv_pair hH h0H hlastH eH eH' hD,
    common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar]

/-- **Common rank sum** (`lem:paired`): `tr P = rank`, so the sum of the ranks of the two readings
is common. -/
theorem paired_rank_common [CharZero K]
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k)) :
    CF.card + IF.card = CH.card + IH.card := by
  have hsum := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  obtain ⟨hF', h0F', hlF'⟩ := board_antiT hF h0F hlastF
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have := congrArg Matrix.trace hsum
  rw [Matrix.trace_add, Matrix.trace_add, trace_projOp hF h0F, trace_projOp hF' h0F',
    trace_projOp hH h0H, trace_projOp hH' h0H', Finset.card_map, Finset.card_map] at this
  exact_mod_cast this

end SkewRestorationClock.Ribbon
