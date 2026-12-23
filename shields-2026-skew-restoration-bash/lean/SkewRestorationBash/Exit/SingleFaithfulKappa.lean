/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulPaper
import SkewRestorationBash.Exit.SingleEndGradient

/-!
# The selected component's own determinant is prime to its whole

The proper determinant `κ_Y` of the selected component `Y` involves only raws below its span `d`,
while the whole `g` of `Y` has positive degree in `h_d`.  So `g` does not divide `κ_Y`
(`κ_Y ≠ 0`), and the faithful-residue hypothesis on `κ_Y κ_W` reduces to the suffix `κ_W`.
-/

namespace SkewRestorationBash

namespace Bridge

open SkewGluing SkewAreaInduction SkewRibbonPeriod.Response MvPolynomial Hprod
  SkewCofactorIndependence SkewCoframeRigidity

/-- The whole of a profile is prime to its own proper determinant. -/
theorem not_dvd_kappa_self {y : ℕ} (PY : Profile y) (d : ℕ+) (hd : ((d : ℕ) : ℤ) = PY.xi 0) :
    ¬ PY.schur ∣ (jtMatrix (wholeProperRowFlags PY) (wholeProperColFlags PY)).det := by
  intro hdvd
  have hne : pderiv d PY.schur ≠ 0 := by
    intro h0
    have := profile_top_derivative_ne_zero PY d hd
    rw [h0, map_zero] at this
    exact this rfl
  have hgd : 1 ≤ PY.schur.degreeOf d := Faithful.one_le_degreeOf_of_pderiv_ne_zero d hne
  have hdt : (PY.xi 0).toNat = (d : ℕ) := by omega
  have hv := kappa_vars_profile PY
  rw [hdt] at hv
  have hdeg : (jtMatrix (wholeProperRowFlags PY) (wholeProperColFlags PY)).det.degreeOf d = 0 :=
    Faithful.degreeOf_eq_zero_of_notMem_vars fun hm => notMem_rawsBelow d (d : ℕ) le_rfl (hv hm)
  exact SkewRibbonPeriod.kappa_ne_zero_profile PY
    (Faithful.eq_zero_of_dvd_of_degreeOf d hgd hdeg hdvd)

/-- The faithful-residue injectivity with `Q = Y ⋆ W`, the hypothesis on `κ_Y κ_W` reduced to the
suffix `κ_W`. -/
theorem faithful_residue_splice_suffix {F : Type*} [Field F] {w y : ℕ} (W : BetaDiagram (w + 1))
    (Y : BetaDiagram (y + 1)) (hW : IsNorm W) (hY : IsNorm Y) (hWc : W.Connected)
    (hYc : Y.Connected) (PW : Profile w) (PY : Profile y) (PQ : Profile (w + y))
    (hxW : PW.xi = W.row) (hzW : PW.zeta = W.col) (hxY : PY.xi = Y.row) (hzY : PY.zeta = Y.col)
    (hxQ : PQ.xi = (splice W Y hW hY).row) (hzQ : PQ.zeta = (splice W Y hW hY).col)
    (res : Faithful.Residue (F := F) PY.schur) (d : ℕ+) (hd : ((d : ℕ) : ℤ) = PY.xi 0)
    (hκW : ¬ PY.schur ∣ (jtMatrix (wholeProperRowFlags PW) (wholeProperColFlags PW)).det)
    (c : F) (hc : c ≠ 0)
    (h h' : Faithful.Head Diagram)
    (hA : ∀ B, h = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ PY.schur ∣ (cellProfile B).2.schur)
    (hA' : ∀ B, h' = Faithful.Head.pos B → IsConnectedSkew B ∧ span B ≤ d ∧
      ¬ PY.schur ∣ (cellProfile B).2.schur)
    (hres : Faithful.clearedResidue c (res.bar PQ.schur)
      (thetaOf (splice W Y hW hY) (splice_norm W Y hW hY)
        (splice_connected W Y hW hY hWc hYc) res) h =
      Faithful.clearedResidue c (res.bar PQ.schur)
        (thetaOf (splice W Y hW hY) (splice_norm W Y hW hY)
          (splice_connected W Y hW hY hWc hYc) res) h') :
    Faithful.HeadEquiv h h' := by
  have hirr : Irreducible PY.schur := by
    rw [← profileBetaDiagram_schur']
    exact BetaDiagram.schur_irreducible _ (profileBetaDiagram_connected PY)
  have hκ : ¬ PY.schur ∣ (jtMatrix (wholeProperRowFlags PY) (wholeProperColFlags PY)).det *
      (jtMatrix (wholeProperRowFlags PW) (wholeProperColFlags PW)).det := by
    intro h
    rcases hirr.prime.dvd_or_dvd h with h1 | h1
    · exact not_dvd_kappa_self PY d hd h1
    · exact hκW h1
  exact faithful_residue_splice W Y hW hY hWc hYc PW PY PQ hxW hzW hxY hzY hxQ hzQ res d hd hκ c hc
    h h' hA hA' hres

end Bridge

end SkewRestorationBash
