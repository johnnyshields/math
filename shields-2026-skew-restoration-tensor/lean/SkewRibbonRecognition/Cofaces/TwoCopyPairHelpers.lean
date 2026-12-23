-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/TwoCopyPairHelpers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/TwoCopyPairHelpers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/TwoCopyPairHelpers.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryMarkTopZ
import SkewRibbonRecognition.Cofaces.OrdinaryNormalizer
import SkewRibbonRecognition.Comparison.ActualCrossing
import SkewRibbonRecognition.Comparison.TwoKindCrossing

/-!
# Bookkeeping for the ordinary two-copy pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-two-copy`: the transport of a
proper column of the profile of a half-turn to a column of the rotated profile and back, and the
`u^n` coefficient of an ordinary numerator response at a row in `[0, r)` away from the contact.

* `rot_col_fwd`, `rot_col_bwd`: columns of `cellProfile (rotate D)` against those of
  `(cellProfile D).2.rotate`.
* `coeffZ_kindF_ordinary`: the coefficient is the one of the row record.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem rot_col_fwd {D : Diagram} (hD : IsConnectedSkew D)
    (jk' : Fin (cellProfile (SkewGluing.rotate D)).1) :
    ∃ j : Fin (cellProfile D).1,
      properCols (cellProfile (SkewGluing.rotate D)).2 jk' = properCols (cellProfile D).2.rotate j ∧
      cofaceG (cellProfile (SkewGluing.rotate D)).2 jk' = cofaceG (cellProfile D).2.rotate j := by
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile D).1, (cellProfile D).2.rotate⟩ →
      ∀ jk' : Fin Q.1, ∃ j : Fin (cellProfile D).1,
        properCols Q.2 jk' = properCols (cellProfile D).2.rotate j ∧
        cofaceG Q.2 jk' = cofaceG (cellProfile D).2.rotate j := by
    rintro _ rfl jk'
    exact ⟨jk', rfl, rfl⟩
  exact key _ (cellProfile_rotate hD) jk'

theorem rot_col_bwd {D : Diagram} (hD : IsConnectedSkew D) (j : Fin (cellProfile D).1) :
    ∃ jk' : Fin (cellProfile (SkewGluing.rotate D)).1,
      properCols (cellProfile (SkewGluing.rotate D)).2 jk' = properCols (cellProfile D).2.rotate j ∧
      cofaceG (cellProfile (SkewGluing.rotate D)).2 jk' = cofaceG (cellProfile D).2.rotate j := by
  have key : ∀ Q : AnyProfile, Q = ⟨(cellProfile D).1, (cellProfile D).2.rotate⟩ →
      ∃ jk' : Fin Q.1, properCols Q.2 jk' = properCols (cellProfile D).2.rotate j ∧
        cofaceG Q.2 jk' = cofaceG (cellProfile D).2.rotate j := by
    rintro _ rfl
    exact ⟨j, rfl, rfl⟩
  exact key _ (cellProfile_rotate hD)

theorem coeffZ_kindF_ordinary {K : Type*} [Field K] (h : ℤ → K) (r : ℕ) (s δ : ℤ) {k : ℕ}
    (B₀ C₀ : Fin k → ℤ) (i : ℤ) (hb0 : 0 ≤ i - δ) (hbr : i - δ < r) (hbs : i - δ ≠ s) (n : ℕ) :
    coeffZ n (kindF true h r s δ B₀ C₀ i) =
      PowerSeries.coeff n (rowRecordAt h r s B₀ C₀ (i - δ)) := by
  have hr : (0 : ℤ) < r := by omega
  have hdiv : (i - δ) / (r : ℤ) = 0 := Int.ediv_eq_zero_of_lt hb0 hbr
  have hmod : (i - δ) % (r : ℤ) = i - δ := Int.emod_eq_of_lt hb0 hbr
  simp only [coeffZ, kindF, ite_true, ordinaryFP, lambdaSeries, lambdaBase, not_lt.mpr hb0,
    if_false, hdiv, hmod, hbs, Int.toNat_zero, pow_zero, one_mul, Int.natCast_nonneg,
    Int.ofNat_zero_le]
  simp

end SkewRibbonRecognition
