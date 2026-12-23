/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionStripReg.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.LocalInverse
import SkewRestorationClock.Windows.BordersWinStripReg
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Grid.FreeActionStripMinor

/-!
# Regularity of the paired heat of a strip from its proper minor

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`) and
«Compensated inputs and the last column» (`lem:free-action`): "only its proper denominators are
required to be regular".

`entries_floc_of_properMinor`: the entries of the padded inverse of the proper square of a profile
`P` are regular at `f` when the proper minor `det (h_{ξ_{i+1} - ζ_j})` is not in `(f)`.
`stripGammaReg_of_minors`: for a connected diagram `B` such that the proper minors of the profiles of
`B` and of its half-turn are not in `(f)`, every coefficient of `Γ_B` is regular at `f`; with
`B = ω ∘ R` this is `StripGammaReg` in every range.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip PowerSeries

/-- **The entries of the padded inverse of the proper square are regular at `f` when the proper
minor is prime to `f`.** -/
theorem entries_floc_of_properMinor {n : ℕ} (P : Profile n) {f : Lambda} (hf : Prime f)
    (hne : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ∉ Ideal.span {f}) :
    ∀ x y, FLoc f (Prof.properPaddedInverse P x y) := by
  classical
  intro x y
  set e := Prof.properPairing P with he
  set A : Matrix (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properCol P))
      Lambda := Matrix.of fun i j => toep (((e i : _) : Fin (Prof.span P + 1)) : ℕ)
        ((j : Fin (Prof.span P + 1)) : ℕ) with hA
  have hmap : squareOf (mulMat (Prof.span P) jtSeries) e = A.map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply, mulMat_jt_apply, hA, toep]
  have hdetA : A.det = (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
    apply IsFractionRing.injective Lambda LambdaField
    have h1 := Prof.det_properSquare P
    rw [← he, hmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det] at h1
    exact h1
  have hdet : A.det ∉ Ideal.span {f} := by rw [hdetA]; exact hne
  unfold Prof.properPaddedInverse paddedInv
  simp only [Matrix.of_apply]
  by_cases hx : x ∈ Finset.univ.image (Prof.properCol P)
  · by_cases hy : y ∈ Finset.univ.image (Prof.properRow P)
    · rw [dif_pos hx, dif_pos hy, ← he, hmap]
      exact fLoc_inv A hdet _ _
    · rw [dif_pos hx, dif_neg hy]
      exact FLoc.zero hf
  · rw [dif_neg hx]
    exact FLoc.zero hf

/-- Every coefficient of `U_B` is regular at `f` when the proper minor of `B` is prime to `f`. -/
theorem floc_coeff_diagU {B : Diagram} {f : Lambda} (hf : Prime f)
    (hne : (jtMatrix ((cellProfile B).2.xi ∘ Fin.succ) ((cellProfile B).2.zeta ∘ Fin.castSucc)).det ∉
      Ideal.span {f}) (j : ℕ) : FLoc f (coeff j (diagU B)) := by
  unfold diagU
  by_cases hj : j ≤ Prof.span (cellProfile B).2
  · exact locSeries_unitU_of_entries hf (entries_floc_of_properMinor _ hf hne) j hj
  · unfold unitU
    rw [map_sub, coeff_ofVec_of_not_lt _ (by omega), PowerSeries.coeff_one, if_neg (by omega)]
    simpa using FLoc.zero hf

/-- **Every coefficient of `Γ_B` is regular at `f`** when the proper minors of the profiles of `B` and
of its half-turn are prime to `f`. -/
theorem floc_coeff_gammaPair {B : Diagram} (hB : IsConnectedSkew B) {f : Lambda} (hf : Prime f)
    (hne : (jtMatrix ((cellProfile B).2.xi ∘ Fin.succ) ((cellProfile B).2.zeta ∘ Fin.castSucc)).det ∉
      Ideal.span {f})
    (hne' : (jtMatrix ((cellProfile (rotate B)).2.xi ∘ Fin.succ)
      ((cellProfile (rotate B)).2.zeta ∘ Fin.castSucc)).det ∉ Ideal.span {f}) (j : ℕ) :
    FLoc f (coeff j (gammaPair B)) := by
  have e : gammaPair B = diagU (rotate B) * diagU B := by
    unfold gammaPair
    rw [← diagU_rotate hB]
  rw [e, coeff_mul]
  refine Finset.sum_induction _ (FLoc f) (fun a b ha hb => FLoc.add hf ha hb) (FLoc.zero hf)
    (fun x _ => FLoc.mul hf (floc_coeff_diagU hf hne' _) (floc_coeff_diagU hf hne _))

/-- **`StripGammaReg` from the proper minors of the strip and of its half-turn.** -/
theorem stripGammaReg_of_minors {f : Lambda} (hf : Prime f) {ω : MarkedInner} {R : Diagram}
    (hω : ω.IsLegal) (hR : IsConnectedSkew R) {p l a m : ℕ}
    (hne : (jtMatrix ((cellProfile (ω.compose R)).2.xi ∘ Fin.succ)
      ((cellProfile (ω.compose R)).2.zeta ∘ Fin.castSucc)).det ∉ Ideal.span {f})
    (hne' : (jtMatrix ((cellProfile (rotate (ω.compose R))).2.xi ∘ Fin.succ)
      ((cellProfile (rotate (ω.compose R))).2.zeta ∘ Fin.castSucc)).det ∉ Ideal.span {f}) :
    StripGammaReg f ω R p l a m := fun j _ _ =>
  floc_coeff_gammaPair (hω.isConnectedSkew_compose hR) hf hne hne' j

/-- **`hreg` of the strip chain**: for a row strip `ω ∘ R` and a prime `f = c h_S + r` with `p ≤ S`,
every coefficient of `Γ_{ω ∘ R}` is regular at `f`, in particular through `m - a p`. -/
theorem stripGammaReg_strip {f c r : Lambda} {S : ℕ+} (hf : Prime f)
    (hfe : f = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {ω : MarkedInner} {R : Diagram} {p N l a m : ℕ} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hpS : p ≤ (S : ℕ)) :
    StripGammaReg f ω R p l a m := by
  refine stripGammaReg_of_minors hf hω hR
    (stripMinor_not_mem hω hp hf2 hR hspR hRrow hfe hc hcS hr hpS) ?_
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := (MarkedInner.period_rotate ω).trans hp
  have := stripMinor_not_mem hωr hpr hf2 (SkewGluing.isConnectedSkew_rotate hR)
    (by rw [SkewGluing.span_rotate]; exact hspR) (wordY_rotate_row hR hspR hRrow) hfe hc hcS hr hpS
  rwa [MarkedInner.rotate_compose hR.2.1 ω] at this

end SkewRestorationClock.Grid
