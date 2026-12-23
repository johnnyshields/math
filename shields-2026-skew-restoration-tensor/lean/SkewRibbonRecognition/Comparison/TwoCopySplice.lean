-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/TwoCopySplice.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/TwoCopySplice.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/TwoCopySplice.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SpliceSubst
import SkewRibbonRecognition.Comparison.Defs

/-!
# The two-copy diagram of a horizontal row mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`).

`TwoCopyFlags ω` is the geometric assertion of `ph:rectangular-splice` about the actual two-copy
diagram `F = Row₂ ∘_ω A` of a legal horizontal row mark of width `w ≥ 0` on a connected `A`:
the profile of `F` has beta lists `X_F = (Q + X) ∪ (X \ {S})`, `Y_F = (Q + (Y \ {0})) ∪ Y`
(`flagRow`, `flagCol`, in block order), together with the rectangular-shape condition
`ξ_{k+1} - ζ_j < Q`.  Given it, `cellSchur_twoCopy` identifies the skew Schur function of `F`
with the global scalar `𝒢_Q = ∑ ℓ_x h_{Q+x-y} R_y`, and `coeff_cellSchur_twoCopy_shift` is the
coefficient formula of the substitution `h_i ↦ h_i + z h_{i-r}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Matrix

/-- The geometric assertion about the two-copy diagram of a legal horizontal row mark. -/
def TwoCopyFlags (ω : MarkedInner) : Prop :=
  ω.IsLegal → ω.case = AttachCase.a → IsConnectedSkew ω.E →
    ∀ (n : ℕ) (P : Profile n), cellProfile ω.E = ⟨n, P⟩ →
      let Q : ℤ := (span ω.E : ℤ) - ω.width
      (∀ k j : Fin n, P.xi k.succ - P.zeta j.castSucc < Q) ∧
        ∃ P' : Profile (n + n), cellProfile (twoCopy ω) = ⟨n + n, P'⟩ ∧
          (∀ a, P'.xi a = flagRow P Q (Fin.cast (by omega) a)) ∧
            ∀ a, P'.zeta a = flagCol P Q (Fin.cast (by omega) a)

/-- Under `TwoCopyFlags`, the skew Schur function of the two-copy diagram is the global
scalar. -/
theorem cellSchur_twoCopy {ω : MarkedInner} (hF : TwoCopyFlags ω) (hl : ω.IsLegal)
    (hc : ω.case = AttachCase.a) (hA : IsConnectedSkew ω.E) {n : ℕ} {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) :
    cellSchur (twoCopy ω) = globalScalar P ((span ω.E : ℤ) - ω.width) := by
  obtain ⟨hshape, P', hP', hxi, hzeta⟩ := hF hl hc hA n P hP
  have hrow : IsConnectedSkew row2 := by unfold row2; decide
  have hconn : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose hrow
  rw [cellSchur_of_isConnectedSkew hconn, hP']
  show P'.schur = _
  have hmat : (Matrix.of fun i j : Fin (n + n + 1) => hh (P'.xi i - P'.zeta j))
      = (flagMatrix P ((span ω.E : ℤ) - ω.width)).submatrix (Fin.cast (by omega))
          (Fin.cast (by omega)) := by
    refine Matrix.ext fun a b => ?_
    simp [flagMatrix, hxi, hzeta]
  unfold Profile.schur
  rw [hmat]
  exact (Matrix.det_submatrix_equiv_self (finCongr (by omega : n + n + 1 = n + 1 + n))
    (flagMatrix P _)).trans (det_flagMatrix P _ hshape)

/-- **`ph:rectangular-splice`.**  For the two-copy diagram `F = Row₂ ∘_ω A` of a legal horizontal
row mark of width `w` on `A`, with `Q = S - w` and the row labels of `A` closed under subtracting
`r`, the coefficient of `z^{L+1}` in `s_F(h_i + z h_{i-r})` is
`(-1)^L ∑_{b=1}^r ℓ_{b+Lr} ∑_y R_y h_{S+b-r-w-ζ_y}`. -/
theorem coeff_cellSchur_twoCopy_shift {ω : MarkedInner} (hF : TwoCopyFlags ω) (hl : ω.IsLegal)
    (hc : ω.case = AttachCase.a) (hA : IsConnectedSkew ω.E) {n : ℕ} {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) {r : ℕ} (hr : 0 < r) (hcl : ShiftClosed P r) (L : ℕ) :
    (shiftSub r (cellSchur (twoCopy ω))).coeff (L + 1)
      = (-1) ^ L * ∑ b ∈ Finset.Icc (1 : ℤ) r, ellAt P (b + L * r) *
          ∑ y, hh (((span ω.E : ℤ) - ω.width) + b - r - P.zeta y) *
            adjugate (jtMatrix P 0) y 0 := by
  rw [cellSchur_twoCopy hF hl hc hA hP, coeff_shiftSub_globalScalar_closed P hr hcl]

end SkewRibbonRecognition.Comparison
