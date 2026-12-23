/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedInteriorETO
import SkewRestorationBash.Exit.MixedSourceTurnedLive
import SkewRestorationBash.Exit.MixedSourceSurgeryAny

/-!
# The first-row-removed cap differences of the live mixed (c) mate

`mixed_c_pair_rows_live` is `mixed_c_pair_rows` with the all-east hypothesis replaced by the live bit
at the last interior step.  The forward source windows differ in row zero only at every pin
(`mixed_c_source_interior_surgery_any`), and the turned ones at a live pin
(`mixed_c_source_turned_surgery_live`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- **The first and second windows of the mixed (c) source differ in row zero only**, in both
readings. -/
theorem mixed_c_source_row_support_live {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - 1 : ℕ) : ℤ) = true)
    (hM3 : 2 ≤ span χ.D) :
    (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width 0) a b = 0) ∧
    (∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width 0) a b = 0) := by
  classical
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hF (H := χ.ω.compose χ.D) rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  constructor
  · intro a b hab
    obtain ⟨B, g, -, hdiff⟩ := mixed_c_source_interior_surgery_any hχ hW hc hI hph hF hFTop hN hwp
      (by omega) cF (j := 1) (by omega) (by omega)
    have := congrFun (congrFun hdiff a) b
    change (oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 1 -
      oneTailBand ⟨χ.ω.compose χ.D, hFTop⟩ χ.ω.period.toNat χ.ω.width 0) a b = 0
    rw [this]
    simp [Matrix.vecMulVec_apply, hab]
  · intro a b hab
    obtain ⟨B, g, -, hdiff⟩ := mixed_c_source_turned_surgery_live hχ hW hc hI hph hF hGr hN hwp
      (by omega) cFr (k := 1) (by omega) (by omega) hbit'
    have := congrFun (congrFun hdiff a) b
    change (oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 1 -
      oneTailBand ⟨rotate (χ.ω.compose χ.D), hGr⟩ χ.ω.period.toNat χ.ω.width 0) a b = 0
    rw [this]
    simp [Matrix.vecMulVec_apply, hab]

/-- **The first-row-removed cap differences of the two readings of the mate are opposite.** -/
theorem mixed_c_pair_rows_live {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hbit' : ordinarySourceLiveBit χ.D ((span χ.D - 1 : ℕ) : ℤ) = true)
    (hM3 : 2 ≤ span χ.D) :
    ∀ a b : Fin (χ.ω.width + 1), a ≠ 0 →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) a b +
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) a b = 0 := by
  classical
  obtain ⟨hf, ht⟩ := mixed_c_source_row_support_live hχ hW hc hI hph hF hNF hbit' hM3
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hEq : (oneTailOriginalRead H hH hNH false).Q + (oneTailOriginalRead H hH hNH true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hs _ _ _ _
  have hwsum : ∀ j, j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j +
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) χ.ω.period.toNat
          χ.ω.width j +
        oneTailBand (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat
          χ.ω.width j := by
    intro j hj
    ext x y
    have := congrFun (congrFun hEq (strideWindow hj x)) (strideWindow hj y)
    simp only [oneTailBand, Matrix.add_apply, noTailWindow_apply' _ hj]
    simpa only [Matrix.add_apply] using this
  have hp0 : 0 < χ.ω.period.toNat := by omega
  have h1 := hwsum 1 (by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 1 + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega)
  have h0 := hwsum 0 (by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show 0 + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega)
  intro a b hab
  have e1 := congrFun (congrFun h1 a) b
  have e0 := congrFun (congrFun h0 a) b
  have fa := hf a b hab
  have ta := ht a b hab
  simp only [Matrix.add_apply, Matrix.sub_apply] at e1 e0 fa ta ⊢
  linear_combination e1 - e0 + fa + ta

end SkewRestorationBash
