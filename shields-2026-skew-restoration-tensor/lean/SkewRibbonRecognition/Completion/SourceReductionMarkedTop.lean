-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionMarkedTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionMarkedTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionMarkedTop.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSpectator
import SkewRibbonRecognition.Completion.SourceReductionMaskAdj
import SkewRibbonRecognition.Completion.SourceReductionEndRecords
import SkewRibbonRecognition.Completion.SourceReductionEndInverse
import SkewRibbonRecognition.Completion.SourceReductionPivotPrime
import SkewRibbonRecognition.Completion.SourceReductionWeightPot
import SkewRibbonRecognition.Cofaces.LandingSupport

/-!
# The leading form of a marked-to-marked Cramer ratio

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): the native one-port coordinates `onePortL`, `onePortU` are quotients of weight-zero
polynomials by `B = jtDet hh Bp Cp`, since the labels of the marked blocks lie in `[0, v]` and
carry no pivot letter.  Hence if `e = f · L` in the fraction field, the leading forms satisfy the
same relation `Top₀ e = Top₀ f · L` (`ztop_onePortL`, `ztop_onePortU`): the private determinants
cancel and only `L_W`, `R_W` survive.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section markedTop

variable {r v s t : ℤ} {Bp Cp : Finset ℤ} (hc : Bp.card = Cp.card)

theorem pot_small {r v x : ℤ} (hr : 0 < r) (hv : v < r) (h0 : 0 ≤ x) (hx : x ≤ v) :
    pot r v x = 0 := by
  unfold pot
  have h1 : x / r = 0 := Int.ediv_eq_zero_of_lt h0 (by omega)
  have h2 : x % r = x := Int.emod_eq_of_lt h0 (by omega)
  rw [h1, h2, if_pos hx]; ring

/-- The Jacobi--Trudi matrix of a marked block over `Λ`. -/
noncomputable def jtMatL (Bp Cp : Finset ℤ) (hc : Bp.card = Cp.card) :
    Matrix (Fin Bp.card) (Fin Bp.card) Lambda :=
  SkewRibbonRecognition.jtMat hh Bp Cp rfl hc.symm

theorem jtMatL_zdeg (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (a b : Fin Bp.card) :
    ZDeg (pivW r v) ((fun _ => (0 : ℤ)) a - (fun _ => (0 : ℤ)) b) (jtMatL Bp Cp hc a b) := by
  have h1 := hp _ (Finset.orderEmbOfFin_mem Bp rfl a)
  have h2 := hp' _ (Finset.orderEmbOfFin_mem Cp hc.symm b)
  have := entry_zdeg hr hv0 hv (Bp.orderEmbOfFin rfl a) (Cp.orderEmbOfFin hc.symm b)
  rw [pot_small hr hv h1.1 h1.2, pot_small hr hv h2.1 h2.2] at this
  simpa [jtMatL, jtMat] using this

include hc in
theorem jtDet_zdeg (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) :
    ZDeg (pivW r v) 0 (jtDet hh Bp Cp) := by
  have := ZDeg.det (jtMatL Bp Cp hc) (fun _ => 0) (fun _ => 0) (jtMatL_zdeg hc hr hv0 hv hp hp')
  simp only [Finset.sum_const_zero, sub_zero] at this
  unfold jtMatL at this
  have e : jtDet hh Bp Cp = (SkewRibbonRecognition.jtMat hh Bp Cp rfl hc.symm).det := by
    rw [jtDet_eq hh rfl hc.symm]; rfl
  rwa [e]

theorem adj_zdeg (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (i j : Fin Bp.card) :
    ZDeg (pivW r v) 0 ((jtMatL Bp Cp hc).adjugate i j) := by
  have := ZDeg.adjugate_entry (jtMatL Bp Cp hc) (fun _ => 0) (fun _ => 0)
    (jtMatL_zdeg hc hr hv0 hv hp hp') i j
  simpa using this

variable (hB : jtDet hh Bp Cp ≠ 0)

include hB in
theorem jtMat_inv_eq (i j : Fin Bp.card) :
    (SkewRibbonRecognition.jtMat hΛ Bp Cp rfl hc.symm)⁻¹ i j =
      (algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp))⁻¹ *
        algebraMap Lambda (FractionRing Lambda) ((jtMatL Bp Cp hc).adjugate i j) := by
  have hm : SkewRibbonRecognition.jtMat hΛ Bp Cp rfl hc.symm =
      (jtMatL Bp Cp hc).map (algebraMap Lambda (FractionRing Lambda)) := by
    ext a b; rfl
  have hd : (jtMatL Bp Cp hc).det = jtDet hh Bp Cp := by
    unfold jtMatL; rw [jtDet_eq hh rfl hc.symm]; rfl
  have hne : algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hB
  have h1 : ((jtMatL Bp Cp hc).map (algebraMap Lambda (FractionRing Lambda))).adjugate =
      (jtMatL Bp Cp hc).adjugate.map (algebraMap Lambda (FractionRing Lambda)) :=
    (RingHom.map_adjugate (algebraMap Lambda (FractionRing Lambda)) (jtMatL Bp Cp hc)).symm
  have h2 : ((jtMatL Bp Cp hc).map (algebraMap Lambda (FractionRing Lambda))).det =
      algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) := by
    rw [← hd]
    exact (RingHom.map_det (algebraMap Lambda (FractionRing Lambda)) (jtMatL Bp Cp hc)).symm
  rw [hm, Matrix.inv_def, Matrix.smul_apply, h1, h2, Ring.inverse_eq_inv', smul_eq_mul]
  rfl

/-- The numerator of the native one-port row coordinate. -/
noncomputable def onePortLNum (s : ℤ) (a : Fin Bp.card) : Lambda :=
  -∑ i, hh (s - Cp.orderEmbOfFin hc.symm i) * (jtMatL Bp Cp hc).adjugate i a

include hB in
theorem onePortL_clear (s : ℤ) (a : Fin Bp.card) :
    algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) * onePortL hΛ hc s a =
      algebraMap Lambda (FractionRing Lambda) (onePortLNum hc s a) := by
  have hne : algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hB
  unfold onePortL onePortLNum
  simp only [jtMat_inv_eq hc hB, map_neg, map_sum, map_mul, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  show _ * (hΛ _ * (_ * _)) = _ * _
  unfold hΛ
  field_simp

include hc in
theorem onePortLNum_zdeg (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (hs0 : 0 ≤ s) (hs : s ≤ v)
    (a : Fin Bp.card) : ZDeg (pivW r v) 0 (onePortLNum hc s a) := by
  unfold onePortLNum
  refine ZDeg.neg (ZDeg.sum _ _ fun i _ => ?_)
  have h2 := hp' _ (Finset.orderEmbOfFin_mem Cp hc.symm i)
  have e := entry_zdeg hr hv0 hv s (Cp.orderEmbOfFin hc.symm i)
  rw [pot_small hr hv hs0 hs, pot_small hr hv h2.1 h2.2] at e
  simpa using ZDeg.mul e (adj_zdeg hc hr hv0 hv hp hp' i a)

include hB in
/-- **The leading form of a marked row ratio.**  If `e = f · L_W(a)` in the fraction field, the
leading forms satisfy the same relation. -/
theorem ztop_onePortL (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (hs0 : 0 ≤ s) (hs : s ≤ v)
    (a : Fin Bp.card) {e f : Lambda}
    (h : algebraMap Lambda (FractionRing Lambda) e =
      algebraMap Lambda (FractionRing Lambda) f * onePortL hΛ hc s a) :
    algebraMap Lambda (FractionRing Lambda) (ztop (pivW r v) 0 e) =
      algebraMap Lambda (FractionRing Lambda) (ztop (pivW r v) 0 f) * onePortL hΛ hc s a := by
  have hinj := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hne : algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hB
  have hcl : jtDet hh Bp Cp * e = onePortLNum hc s a * f := by
    apply hinj
    rw [map_mul, map_mul, h, ← onePortL_clear hc hB s a]; ring
  have := ztop_clear_spectator (w := pivW r v) 0 (onePortLNum_zdeg hc hr hv0 hv hp hp' hs0 hs a)
    (jtDet_zdeg hc hr hv0 hv hp hp') hcl
  have h2 := congrArg (algebraMap Lambda (FractionRing Lambda)) this
  rw [map_mul, map_mul, ← onePortL_clear hc hB s a] at h2
  refine mul_left_cancel₀ hne ?_
  rw [h2]; ring

/-- The numerator of the native one-port column coordinate. -/
noncomputable def onePortUNum (t : ℤ) (a : Fin Bp.card) : Lambda :=
  -∑ j, (jtMatL Bp Cp hc).adjugate a j * hh (Bp.orderEmbOfFin rfl j - t)

include hB in
theorem onePortU_clear (t : ℤ) (a : Fin Bp.card) :
    algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) * onePortU hΛ hc t a =
      algebraMap Lambda (FractionRing Lambda) (onePortUNum hc t a) := by
  have hne : algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective Lambda (FractionRing Lambda))).2 hB
  unfold onePortU onePortUNum
  simp only [jtMat_inv_eq hc hB, map_neg, map_sum, map_mul, mul_neg, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  show _ * (_ * _ * hΛ _) = _ * _
  unfold hΛ
  field_simp

include hc in
theorem onePortUNum_zdeg (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)
    (a : Fin Bp.card) : ZDeg (pivW r v) 0 (onePortUNum hc t a) := by
  unfold onePortUNum
  refine ZDeg.neg (ZDeg.sum _ _ fun j _ => ?_)
  have h2 := hp _ (Finset.orderEmbOfFin_mem Bp rfl j)
  have e := entry_zdeg hr hv0 hv (Bp.orderEmbOfFin rfl j) t
  rw [pot_small hr hv h2.1 h2.2, pot_small hr hv ht0 ht] at e
  simpa using ZDeg.mul (adj_zdeg hc hr hv0 hv hp hp' a j) e

include hB in
/-- **The leading form of a marked column ratio.**  If `e = f · R_W(a)` in the fraction field, the
leading forms satisfy the same relation. -/
theorem ztop_onePortU (hr : 0 < r) (hv0 : 0 ≤ v) (hv : v < r)
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (ht0 : 0 ≤ t) (ht : t ≤ v)
    (a : Fin Bp.card) {e f : Lambda}
    (h : algebraMap Lambda (FractionRing Lambda) e =
      algebraMap Lambda (FractionRing Lambda) f * onePortU hΛ hc t a) :
    algebraMap Lambda (FractionRing Lambda) (ztop (pivW r v) 0 e) =
      algebraMap Lambda (FractionRing Lambda) (ztop (pivW r v) 0 f) * onePortU hΛ hc t a := by
  have hinj := IsFractionRing.injective Lambda (FractionRing Lambda)
  have hne : algebraMap Lambda (FractionRing Lambda) (jtDet hh Bp Cp) ≠ 0 :=
    (map_ne_zero_iff _ hinj).2 hB
  have hcl : jtDet hh Bp Cp * e = onePortUNum hc t a * f := by
    apply hinj
    rw [map_mul, map_mul, h, ← onePortU_clear hc hB t a]; ring
  have := ztop_clear_spectator (w := pivW r v) 0 (onePortUNum_zdeg hc hr hv0 hv hp hp' ht0 ht a)
    (jtDet_zdeg hc hr hv0 hv hp hp') hcl
  have h2 := congrArg (algebraMap Lambda (FractionRing Lambda)) this
  rw [map_mul, map_mul, ← onePortU_clear hc hB t a] at h2
  refine mul_left_cancel₀ hne ?_
  rw [h2]; ring

end markedTop

end SkewRibbonRecognition
