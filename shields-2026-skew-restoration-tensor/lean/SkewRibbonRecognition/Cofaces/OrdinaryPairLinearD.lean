-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinearD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinearD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdinaryPairLinearD.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdinaryInterceptDischarge

/-!
# The numerator response of an active ordinary pair is linear, unconditionally in the intercept

`ordinary_PG_linear` with its hypothesis `OrdinaryInterceptZero` discharged by
`ordinaryInterceptZero_of_whole` and `ordinary_active_ne_protected`: for an active `PG` entry
`(p, g)`, at every good point `-cf_{p-δ} = (∑_g q_g c_g) cf_{r+s}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

variable {L : LandingData} {s t : ℕ} {M : ℕ}

theorem ordinary_PG_linear_of_active (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (p : OutsideP L.μ.E L.μ.width) (g : OutsideG L.μ.E L.μ.width)
    (hb1 : (L.μ.width : ℤ) < p.val - L.δ) (hb2 : p.val - L.δ < L.μ.period)
    (hxX : p.val - L.δ ∈ betaX L.μ.E)
    (hsh : OrdinaryShape L s t σ)
    (hrat : ∀ g' : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g')
        = (q : CoordField (LandingCoords L)))
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p) (.inr g) ≠ 0)
    (d : WholeData L s t L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) M)
    (hm : FineMates L s t) (hM : 2 ≤ M)
    (hA1 : ∀ o j j', partialField (inFine L j') (fineA t L.μ.period.toNat s L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) o j) = 0) :
    ∃ (qq0 : CoordPoly L) (q : OutsideG L.μ.E L.μ.width → ℚ), qq0 ≠ 0 ∧
      (∀ g', firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inl p)
        (.inr g') = (q g' : CoordField (LandingCoords L))) ∧
      ∀ {K : Type*} [Field K] (ev : CoordPoly L →+* K),
        ev qq0 ≠ 0 →
        (chartBaseG L (fun i => ev (MvPolynomial.X i)) s t).coeff 0 ≠ 0 →
        (jtK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s t)
          (properRows (cellProfile L.μ.E).2.rotate)
          (properCols (cellProfile L.μ.E).2.rotate)).det ≠ 0 →
        -cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s t)
            (cellProfile L.μ.E).2 (p.val - L.δ) =
          (∑ g', ev (algebraMap ℚ (CoordPoly L) (q g')) * ev (MvPolynomial.X (landingGC L g'))) *
            cfK (pointAlphabet (fun i => ev (MvPolynomial.X i)) s t)
              (cellProfile L.μ.E).2 (L.μ.period + s) := by
  have hw : 0 ≤ L.μ.width := by positivity
  have hZ := ordinaryInterceptZero_of_whole hw σ d hm hM hA1 p (hsh.1 p)
    (ordinary_active_ne_protected hc hW hph σ p g hne)
  have := ordinary_PG_linear (s := (s : ℤ)) (t := (t : ℤ)) hc hW hph σ p hb1 hb2 hxX
    (by simpa only [Int.toNat_natCast] using hsh)
    (by simpa only [Int.toNat_natCast] using hrat)
    (by simpa only [Int.toNat_natCast] using hZ)
  simpa only [Int.toNat_natCast] using this

end SkewRibbonRecognition
