/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulRecognition
import SkewRestorationBash.Exit.SingleFaithfulPrimality

/-!
# Injectivity of the response on positive heads

For two positive heads of one span `v` the chain of the faithful-residue theorem is: equal cleared
residues give equal top derivatives `∂_{h_v} s_B / s_B`; cross-multiplying gives `a₀ s₁ = a₁ s₀`;
irreducibility gives associated wholes, and primitivity equal wholes; the remaining high
derivatives give equal coframes below `v`; recognition from half the coframe gives equal heads.
Each step is a lemma; the open inputs are named hypotheses with the paper's sentence.
-/

namespace SkewRestorationBash

namespace Faithful

/-- Equal top derivatives `a₀/s₀ = a₁/s₁` in the fraction field cross-multiply. -/
theorem cross_of_div_eq {s₀ s₁ a₀ a₁ : SkewGluing.Lambda} (hs₀ : s₀ ≠ 0) (hs₁ : s₁ ≠ 0)
    (h : (algebraMap SkewGluing.Lambda (FractionRing SkewGluing.Lambda) a₀) / algebraMap _ _ s₀ =
      (algebraMap SkewGluing.Lambda (FractionRing SkewGluing.Lambda) a₁) / algebraMap _ _ s₁) :
    a₀ * s₁ = a₁ * s₀ := by
  have hinj : Function.Injective (algebraMap SkewGluing.Lambda (FractionRing SkewGluing.Lambda)) :=
    IsFractionRing.injective _ _
  have h0 : algebraMap SkewGluing.Lambda (FractionRing SkewGluing.Lambda) s₀ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact hs₀
  have h1 : algebraMap SkewGluing.Lambda (FractionRing SkewGluing.Lambda) s₁ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ hinj]; exact hs₁
  rw [div_eq_div_iff h0 h1] at h
  apply hinj
  simpa [map_mul] using h

open SkewGluing SkewAreaInduction SkewRibbonPeriod in
/-- The whole of a connected diagram is irreducible, in `SkewGluing.cellSchur` form. -/
theorem irreducible_cellSchur' {B : Diagram} (hB : IsConnectedSkew B) :
    Irreducible (cellSchur B) := by
  rw [cellSchur_eq_corner hB]
  exact CornerGluing.irreducible_cellSchur hB

open scoped Polynomial in
open SkewGluing SkewAreaInduction SkewRibbonPeriod in
/-- Two positive heads with equal cleared residues are equal up to translation.  The open inputs:
`hder` (equal cleared residues give equal top derivatives `∂_{h_v}s_B/s_B = a/s`: "At common head
span `v\le d`, top derivatives compare `\partial_{h_v}s_B/s_B`"), `ha₀`, `ha₁` (the top
coefficients are not multiples of the whole: "`a_0b_1-a_1b_0`, which lies strictly below `h_d` and
therefore lifts exactly from the residue"), `hprim` ("Primitivity gives equal entire head wholes"),
`hprod` ("The remaining high derivatives of the now equally normalized caps give
`R_Q L_{B_0}=R_Q L_{B_1}` in every degree below `v`"). -/
theorem theta_injective {B₀ B₁ : Diagram} (h₀ : IsConnectedSkew B₀) (h₁ : IsConnectedSkew B₁)
    {a₀ a₁ : Lambda} (ha₀ : ¬ cellSchur B₀ ∣ a₀) (ha₁ : ¬ cellSchur B₁ ∣ a₁)
    (hder : (algebraMap Lambda (FractionRing Lambda) a₀) /
        algebraMap _ _ (cellSchur B₀) =
      (algebraMap Lambda (FractionRing Lambda) a₁) / algebraMap _ _ (cellSchur B₁))
    (hprim : Associated (cellSchur B₀) (cellSchur B₁) → cellSchur B₀ = cellSchur B₁)
    {v : ℕ} (hspan : span B₀ ≤ v) {R : PhysicalCoframeField[X]} (hR : R.coeff 0 = 1)
    (hprod : ∀ k < v, (R * cellPhysicalCoframe B₀).coeff k =
      (R * cellPhysicalCoframe B₁).coeff k) :
    ∃ u, B₀ = translate u B₁ := by
  have hi₀ := irreducible_cellSchur' h₀
  have hi₁ := irreducible_cellSchur' h₁
  have hcross := cross_of_div_eq hi₀.ne_zero hi₁.ne_zero hder
  have hassoc := wholes_associated hi₀ hi₁ ha₀ ha₁ hcross
  have hwhole := hprim hassoc
  have hco := cancel_coframe hR v hprod
  exact head_recognition h₀ h₁ hwhole hspan hco

end Faithful

end SkewRestorationBash
