-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplSkewValue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplSkewValue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplSkewValue.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplSkewFine
import SkewRibbonRecognition.Comparison.OrdPinSchur
import SkewRibbonRecognition.Comparison.OrdinaryInterceptFine
import SkewRibbonRecognition.Comparison.SplGpos

/-!
# The value of the first-response sum

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`: the intercept `b` of
the first response vanishes at the numerator rows when no outside numerator row sits at the
position `r + δ + s` (`fineB_inl_eq_zero`), and at the denominator rows it is `R_0` exactly at the
position `r + t + δ` (`fineB_inr_pin`) and zero elsewhere (`fineB_inr_eq_zero`).  Hence
`∑_o x_o F_{1,o} = ∑_{g, inPos g = r+t+δ} G'_g R_0` (`fine_skew_sum_value`), the
`R_0 G'_{K - s*}` of the paper's identity.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSSV {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The value of the skew first-response sum.** -/
theorem fine_skew_sum_value (hK : FineKilling L s t δ B₀ C₀) (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (hb : ∀ o j, partialField (inFine L j) (fineB t L.μ.period.toNat s δ B₀ C₀ o) = 0)
    (htv : t ≤ L.μ.width) (hBX : ∀ b, B₀ b ∈ betaX L.μ.E)
    (hCY : ∀ y : ℤ, y ∈ betaY L.μ.E → 0 ≤ y → y < L.μ.period.toNat → y ≠ t → ∃ c, C₀ c = y)
    (hpP : ∀ p : OutsideP L.μ.E L.μ.width,
      (s : ℤ) + L.μ.period.toNat + δ - (p.val.toNat : ℤ) ≠ 0) :
    ∑ o : OutIn L, coordElt (inFine L o) *
        fineF L t L.μ.period.toNat s δ B₀ C₀ 1 o
      = ∑ g : OutsideG L.μ.E L.μ.width,
          if (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ = 0 then
            coordElt (outGC g : FineCoords L) * coordElt (clockCoord L s) else 0 := by
  rw [fine_skew_sum B₀ C₀ hK, Fintype.sum_sum_type]
  have hP : ∀ p : OutsideP L.μ.E L.μ.width,
      coordElt (inFine L (.inl p)) * fineB t L.μ.period.toNat s δ B₀ C₀ (.inl p) = 0 :=
    fun p => by rw [fineB_inl_eq_zero hl hD hin hm hs hF2 hA1 hb p (hpP p), mul_zero]
  rw [Finset.sum_eq_zero fun p _ => hP p, zero_add]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hp : (L.μ.period.toNat : ℤ) + t - (g.val.toNat : ℤ) + δ = 0
  · rw [if_pos hp, fineB_inr_pin hs htv B₀ C₀ hl hD hBX hCY g hp]
    rfl
  · rw [if_neg hp, fineB_inr_eq_zero hl hD hin hm hs hF2 hA1 hb g hp, mul_zero]

end SkewRibbonRecognition.Comparison

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

/-- **No outside numerator row at the position `r + δ + s`** at an endpoint landing with `w < v`:
outside positions are below the span `r + v`, while `r + δ + v` is above it. -/
theorem landing_hpP {L : LandingData} (hc : L.μ.case = .a) (hW : L.μ.W.Nonempty)
    (hph : L.μ.IsPhases (L.μ.width : ℤ) 0) (hwv : L.w < L.μ.width)
    (p : OutsideP L.μ.E L.μ.width) :
    (L.μ.width : ℤ) + L.μ.period.toNat + L.δ - (p.val.toNat : ℤ) ≠ 0 := by
  obtain ⟨hs1, hsv, ht0, htv, hv1, hvr, hsp, -⟩ := ordWords L.legal hW hc hph
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hp := p.2
  simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
  have hspan : (SkewGluing.span L.μ.E : ℤ) = L.μ.period + L.μ.width := hsp
  have hpos : 0 < p.val := by
    have := hp.1.1
    have : (0 : ℤ) ≤ L.μ.width := by positivity
    omega
  have e : ((p.val.toNat : ℕ) : ℤ) = p.val := Int.toNat_of_nonneg hpos.le
  have hδ : 0 < L.δ := by unfold LandingData.δ; omega
  omega

end SkewRibbonRecognition
