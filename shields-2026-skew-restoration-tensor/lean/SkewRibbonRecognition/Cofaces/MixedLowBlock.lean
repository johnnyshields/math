-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedLowBlock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedLowBlock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedLowBlock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedLowCounts
import SkewRibbonRecognition.Cofaces.MixedPointSystem
import SkewRibbonRecognition.Cofaces.CohChartPoint
import SkewRibbonRecognition.Cofaces.LandingSupport

/-!
# The low block of the wave-free mixed chart lies in `letterField r`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a point of the wave-free mixed chart
whose alphabet is the coherent letters on `[0, N_J]`, the rows of `J` below `r` involve neither the
returned coordinate nor any letter of index `r` or higher, so the denominator coefficients `g_y`,
`y < r`, solve a square invertible Jacobi-Trudi system with entries in `letterField r`.

* `mem_subfield_of_mulVec`: a solution of an invertible system over a subfield lies in it.
* `low_block_mem`: `g_y ∈ letterField r` for every low column `y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Polynomial SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap
open scoped Matrix

section Subfield

variable {K : Type*} [Field K]

/-- **A solution of an invertible system with data in a subfield lies in the subfield.** -/
theorem mem_subfield_of_mulVec (F : Subfield K) {k : ℕ} (A : Matrix (Fin k) (Fin k) K)
    (hA : ∀ i j, A i j ∈ F) (hdet : A.det ≠ 0) (v w : Fin k → K) (hv : ∀ i, v i ∈ F)
    (h : A *ᵥ w = v) : ∀ i, w i ∈ F := by
  classical
  set A' : Matrix (Fin k) (Fin k) F := Matrix.of fun i j => ⟨A i j, hA i j⟩
  set v' : Fin k → F := fun i => ⟨v i, hv i⟩
  have hmap : A'.map F.subtype = A := by ext i j; simp [A']
  have hdet' : A'.det ≠ 0 := by
    intro h0
    apply hdet
    rw [← hmap]
    have := RingHom.map_det F.subtype A'
    simpa [h0] using this.symm
  set w' := A'⁻¹ *ᵥ v'
  have h1 : A' *ᵥ w' = v' := by
    simp only [w', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet'),
      Matrix.one_mulVec]
  have h2 : A *ᵥ (fun i => (w' i : K)) = v := by
    ext i
    have := congrFun h1 i
    have := congrArg F.subtype this
    simpa [Matrix.mulVec, dotProduct, A', v'] using this
  have hw : w = fun i => (w' i : K) := by
    have := (Matrix.eq_zero_of_mulVec_eq_zero hdet
      (v := w - fun i => (w' i : K)) (by rw [Matrix.mulVec_sub, h, h2, sub_self]))
    funext i
    have := congrFun this i
    simpa [sub_eq_zero] using this
  intro i
  rw [hw]; exact (w' i).2

end Subfield

section Low

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  (c : LandingCoords L → CohField)
  (hG0 : (chartBaseG L c s.toNat t.toNat).coeff 0 ≠ 0)
  (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
    PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries CohField) *
      (chartBaseG L c s.toNat t.toNat : PowerSeries CohField)⁻¹) = cohH n)
include hc hph hG0 hal

/-- **The low denominator coefficients lie in `letterField r`.** -/
theorem low_block_mem (y : ℤ) (hy : y ∈ mixLowCols L.μ t) :
    (chartBaseG L c s.toNat t.toNat).coeff y.toNat ∈ letterField L.μ.period.toNat := by
  classical
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  obtain ⟨hcard, hcount⟩ := low_counts hl hc hph
  set R := mixLowRows L.μ
  set C := mixLowCols L.μ t
  set g : ℤ → CohField := fun y => (chartBaseG L c s.toNat t.toNat).coeff y.toNat with hg
  obtain ⟨ξ, hξdef⟩ : ∃ ξ, ξ = decEnum R rfl := ⟨_, rfl⟩
  obtain ⟨ζ, hζdef⟩ : ∃ ζ, ζ = decEnum C hcard := ⟨_, rfl⟩
  have hξ : StrictAnti ξ := hξdef ▸ decEnum_strictAnti R rfl
  have hζ : StrictAnti ζ := hζdef ▸ decEnum_strictAnti C hcard
  have hle : ∀ i, ζ i ≤ ξ i := hξdef ▸ hζdef ▸ decEnum_le_of_count rfl hcard hcount
  have hdet := coh_jtK_det_ne_zero hξ hζ hle
  have hξm : ∀ i, ξ i ∈ R := fun i => hξdef ▸ decEnum_mem R rfl i
  have hζm : ∀ j, ζ j ∈ C := fun j => hζdef ▸ decEnum_mem C hcard j
  have hsumζ : ∀ F : ℤ → CohField, ∑ j, F (ζ j) = ∑ y ∈ C, F y := fun F =>
    hζdef ▸ sum_decEnum C hcard F
  have hCY : ∀ y ∈ C, y ∈ betaY L.μ.E ∧ y ≠ t ∧ y < L.μ.period := fun y hy => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hy
    exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, h2⟩
  have hRX : ∀ x ∈ R, x ∈ betaX L.μ.E ∧ x < L.μ.period := fun x hx => Finset.mem_filter.1 hx
  obtain ⟨j0, hj0⟩ : ∃ j, ζ j = y := hζdef ▸ exists_decEnum C hcard hy
  set w : Fin R.card → CohField := fun j => g (ζ j)
  set b : Fin R.card → CohField := fun i => - cohH (ξ i - t)
  have hsolve : jtK cohH ξ ζ *ᵥ w = b := by
    ext i
    have hsys : ∑ y ∈ (betaY L.μ.E).erase t, g y * cohH (ξ i - y) + cohH (ξ i - t) -
        c (.inr (.inr (.inr 1))) * cohH (ξ i - (L.μ.period + s)) = 0 :=
      point_system_mixed hc hph c cohH cohH_neg hG0 hal (ξ i) (hRX _ (hξm i)).1
    have hsub : ∑ y ∈ (betaY L.μ.E).erase t, g y * cohH (ξ i - y) =
        ∑ y ∈ C, g y * cohH (ξ i - y) := by
      symm
      refine Finset.sum_subset (fun y hy => Finset.mem_filter.1 hy |>.1) fun y hy hyC => ?_
      have : L.μ.period ≤ y := by
        by_contra hlt; push Not at hlt; exact hyC (Finset.mem_filter.2 ⟨hy, hlt⟩)
      rw [cohH_neg _ (by have := (hRX _ (hξm i)).2; omega), mul_zero]
    have hz : cohH (ξ i - (L.μ.period + s)) = 0 :=
      cohH_neg _ (by have := (hRX _ (hξm i)).2; omega)
    rw [hz, mul_zero, sub_zero, hsub, ← hsumζ] at hsys
    simp only [Matrix.mulVec, dotProduct, jtK, Matrix.of_apply, b, w, Pi.neg_apply]
    have : ∑ j, cohH (ξ i - ζ j) * g (ζ j) = - cohH (ξ i - t) := by
      rw [show ∑ j, cohH (ξ i - ζ j) * g (ζ j) = ∑ j, g (ζ j) * cohH (ξ i - ζ j) from
        Finset.sum_congr rfl fun j _ => mul_comm _ _]
      linear_combination hsys
    exact this
  have hmem := mem_subfield_of_mulVec (letterField L.μ.period.toNat) (jtK cohH ξ ζ)
    (fun i j => cohH_mem_letterField (by
      have := (hRX _ (hξm i)).2
      have h0 := ((mem_betaY_iff_Yw hJ _).1 (hCY _ (hζm j)).1).1
      omega)) hdet b w (fun i => by
    exact (letterField L.μ.period.toNat).neg_mem (cohH_mem_letterField (by
      have := (hRX _ (hξm i)).2
      have := ((mem_betaY_iff_Yw hJ t).1 (by
        obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
        exact (mem_betaY_iff_Yw hJ t).2 ⟨ht0, by omega, hYt⟩)).1
      omega))) hsolve
  have := hmem j0
  simpa [w, g, hj0] using this

end Low

end SkewRibbonRecognition
