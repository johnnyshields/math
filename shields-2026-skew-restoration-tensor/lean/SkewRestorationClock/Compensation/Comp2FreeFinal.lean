/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2FreeFinal.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Compensation.Comp2EndDataAll
import SkewRestorationClock.Compensation.Comp2Caps

/-!
# `lem:free-action` with the caps in place of `eq:two-frames`

`free_action_final` is `free_action_of_end_data_all` with the hypothesis `htwo` replaced by its
sources: the turned choices `B = A^*`, `B' = A'^*`, the common initial sums `I + J = I' + J'`
(`head_sums_common`), and the four initial caps (`InitialCap`, from `lem:include`:
`initialCap_of_include`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Strip SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid PowerSeries Matrix

theorem free_action_final {S : ℕ+} {c r fpr : Lambda} (hf : Prime fpr)
    (hfe : fpr = c * MvPolynomial.X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    {p a m : ℕ} (EL ER : EndData p a) (EY : EndData p a ⊕ TermData fpr p a)
    (hK : (childOf hf EY).n = EL.ω.width) (hR : ER.ω.width = EL.ω.width)
    (hw : a * p + (EL.ω.width + 1) ≤ m + 1) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    {CH IH : Finset (Fin (m + 1))} {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hLH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (lH : Fin.last m ∉ IH) (cH : IsCut LH (a * p + (EL.ω.width + 1)))
    (h0Y : constantCoeff (childOf hf EY).U = 1) (h0L : constantCoeff EL.signal = 1)
    (h0R : constantCoeff ER.signal = 1)
    (hloc : LocSeries fpr (a * p + EL.ω.width) (unitU m LH jtSeries) ∧
      LocSeries fpr (a * p + EL.ω.width) (childOf hf EY).U ∧
      LocSeries fpr (a * p + EL.ω.width) EL.signal ∧
      LocSeries fpr (a * p + EL.ω.width) ER.signal)
    (hnb : SmallSeries fpr (a * p + EL.ω.width)
      (unitU m LH jtSeries * (childOf hf EY).U - EL.signal * ER.signal))
    (A I J I' J' : Matrix (Fin (EL.ω.width + 1)) (Fin (EL.ω.width + 1)) LambdaField)
    (hBA : castMat hK (childOf hf EY).Bm = adj (gram EL.ω.width W) A)
    (hBA' : castMat hR (neutralHead ER.ω ER.R p a) =
      adj (gram EL.ω.width W) (neutralHead EL.ω EL.R p a))
    (hsum : I + J = I' + J')
    (cA : InitialCap I A) (cB : InitialCap J (castMat hK (childOf hf EY).Bm))
    (cA' : InitialCap I' (neutralHead EL.ω EL.R p a))
    (cB' : InitialCap J' (castMat hR (neutralHead ER.ω ER.R p a)))
    (hdir : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∃ (D : DerOn LambdaField) (f : LambdaField⟦X⟧),
        Direction fpr m (a * p) (lamVec x) D f ∧ EL.Dir D f ∧
          (childOf hf EY).Dir D f ∧ ER.Dir D f)
    (hfree : ∀ x : Fin (EL.ω.width + 1) → Lambda, rhoRow EL.ω.width W ⬝ᵥ lamVec x = 0 →
      ∀ j : Fin (EL.ω.width + 1),
      LetterFree S ((neutralHead EL.ω EL.R p a *ᵥ lamVec x) j +
        (castMat hR (neutralHead ER.ω ER.R p a) *ᵥ lamVec x) j -
        (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1) *ᵥ lamVec x) j -
        (castMat hK (childOf hf EY).Bm *ᵥ lamVec x) j)) :
    AgreesOnR0 W A (Operators.blk (projOp m LH jtSeries) (a * p) (a * p) (EL.ω.width + 1)) := by
  obtain ⟨α, hα⟩ := two_frames_of_caps hW A _ _ _ I J I' J' hBA hBA' hsum cA cB cA' cB'
  exact free_action_of_end_data_all hf hfe hc hcS hr EL ER EY hK hR hw hLH h0H lH cH h0Y h0L h0R hloc
    hnb A α hα hdir hfree

end SkewRestorationClock.Compensation
