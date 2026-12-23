-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedPRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedPRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedPRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedBlockHyps

/-!
# The numerator row of the mixed first matrix vanishes

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`, `ph:finite-block`: the
fine first response at a numerator input vanishes, `F_{1,P} = 0`, because it has coherent degree
`-1` for the numerator scaling and is stationary along every numerator coordinate.  With the
skew-symmetry of the first matrix, the `GP` entries `∂_{P} F_{1,G}` vanish too, so the active row
of a mixed pair meets the waves only through its denominator inputs.

* `fineMixed_P_zero`: `F_{1,P} = 0`.
* `fineMixed_GP_zero`: `∂_{P} F_{1,G} = 0`.
* `unique_of_line`: a row whose nonzero entries lie on the weight line has the single entry
  `a_{g_k}`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTPR {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem fineMixed_P_zero (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmate : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hsec : ∀ i j k', partialField (inFine L k') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 i)) = 0)
    (p : OutsideP L.μ.E L.μ.width) :
    fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 (.inl p) = 0 := by
  set F := fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 (.inl p) with hF
  have h1 : fineEuler L F = 0 := by
    rw [fineEuler_apply]
    refine Finset.sum_eq_zero fun c hc => ?_
    have : partialField c F = 0 := by
      unfold eulerSet at hc
      rcases Finset.mem_union.mp hc with hc | hc
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hc
        obtain ⟨pm, hpm⟩ := partialField_lowP_fineMixedF hl hD hin hmate hk₀ σ 1 (.inl p)
        rw [hF, hpm, show (1 : ℤ) + 1 = 2 by norm_num, hF2]
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hc
        exact fineMixed_PP_vanish hl hD hin hmate σ hF2 hsec p q
    rw [this, mul_zero]
  have h2 := fineEuler_fineMixedF_P (L := L) (t := t) (δ := δ) (B₀ := B₀) (C₀ := C₀) hD σ 1 p
  rw [← hF, h1] at h2
  exact neg_eq_zero.mp h2.symm

/-- **The `GP` entries of the first matrix vanish**, from `F_{1,P} = 0` and the skew-symmetry
of the first matrix. -/
theorem fineMixed_GP_zero {σ : Fin k}
    (hskew : ∀ i j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 i) =
      -partialField (inFine L i) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 j))
    (hP0 : ∀ p : OutsideP L.μ.E L.μ.width,
      fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 (.inl p) = 0)
    (g : OutsideG L.μ.E L.μ.width) (p : OutsideP L.μ.E L.μ.width) :
    partialField (inFine L (.inl p))
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 (.inr g)) = 0 := by
  rw [hskew, hP0 p, map_zero, neg_zero]

/-- **A row whose nonzero entries lie on the weight line has a single entry.**  If every nonzero
`GG` entry `a_{g'}` of the row of `g_j` has `j + g'.val = r + s + t + δ` then `a_{g'} = 0` for
every `g' ≠ g_k` with `g_k.val = r + s + t + δ - j`. -/
theorem unique_of_line {a : OutIn L → ℚ} (gk : OutsideG L.μ.E L.μ.width) (j : ℤ) (line : ℤ)
    (hk : (gk.val : ℤ) = line - j)
    (hline : ∀ g' : OutsideG L.μ.E L.μ.width, a (Sum.inr g') ≠ 0 → j + g'.val = line)
    (hP : ∀ p : OutsideP L.μ.E L.μ.width, a (Sum.inl p) = 0) :
    ∀ x, x ≠ (Sum.inr gk : OutIn L) → a x = 0 := by
  intro x hx
  rcases x with p | g'
  · exact hP p
  · by_contra h
    apply hx
    have := hline g' h
    congr 1
    apply Subtype.ext
    omega

end SkewRibbonRecognition.Comparison
