-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/OrdinaryInterceptWhole.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/OrdinaryInterceptWhole.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/OrdinaryInterceptWhole.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.OrdinaryInterceptFine
import SkewRibbonRecognition.Completion.LineDeckWholeK
import SkewRibbonRecognition.Cofaces.ResponseCoface2Reduced

/-!
# The whole-response intercept at a numerator input

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:coface-data`: "`F_1 = A x + R_0 d_1` ...
the only potential `P` intercept at order one is beyond `N_J`".

The intercept of the whole first response, `wholeConst 1 o = [u¹] ψ(F_0) + ψ(b_1)` constant part, is
the sum of the first-order part of the substituted neutral response and the substituted fine
intercept.  At a numerator input `p` with `PP = 0`:

* `wholeTwistMap_of_partial_clock`: an element of the fine field that does not depend on the clock
  has constant substitution `ψ f = C (fineMap f)`.
* `partialField_clock_fineF_zero`: `F_0` at a numerator input does not depend on the clock when the
  `PP` row of the fine first matrix vanishes (coherent degree `0`, every other low numerator
  coordinate moves `F_0` as its high mate moves `F_1`, an entry of `PP`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOIW {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

/-- Ring maps out of `ℚ[x_i]` agreeing on the variables of `p` agree on `p`. -/
theorem mvPoly_hom_eq_of_agree {ι R : Type*} [CommRing R] (f g : MvPolynomial ι ℚ →+* R)
    (p : MvPolynomial ι ℚ) (h : ∀ j ∈ p.vars, f (MvPolynomial.X j) = g (MvPolynomial.X j)) :
    f p = g p := by
  have e : ∀ f : MvPolynomial ι ℚ →+* R,
      f = MvPolynomial.eval₂Hom (f.comp MvPolynomial.C) (fun i => f (MvPolynomial.X i)) :=
    fun f => MvPolynomial.ringHom_ext (fun r => by rw [MvPolynomial.eval₂Hom_C]; rfl) (fun i => by simp)
  have hC : f.comp MvPolynomial.C = g.comp MvPolynomial.C := RingHom.ext_rat _ _
  rw [e f, e g]
  exact MvPolynomial.eval₂Hom_congr' hC (fun i hi _ => h i hi) rfl

variable {L : LandingData}

/-- **A fine element independent of the clock has constant substitution.** -/
theorem wholeTwistMap_of_partial_clock (s : ℕ) (f : CoordField (FineCoords L))
    (h : partialField (clockCoord L s) f = 0) :
    wholeTwistMap L s f = PowerSeries.C (fineMap L f) := by
  obtain ⟨pp, qq, hq, hf, hv⟩ := exists_reduced_of_partialField_eq_zero
    ({clockCoord L s} : Set (FineCoords L)) (a := f) (by
      intro k hk; rw [Set.mem_singleton_iff.mp hk]; exact h)
  have hφ : ∀ x : MvPolynomial (FineCoords L) ℚ, (clockCoord L s) ∉ x.vars →
      wholeTwistMap L s (algebraMap _ _ x) =
        PowerSeries.C (fineMap L (algebraMap (MvPolynomial (FineCoords L) ℚ) _ x)) := by
    intro x hx
    have := mvPoly_hom_eq_of_agree
      ((wholeTwistMap L s).comp (algebraMap (MvPolynomial (FineCoords L) ℚ) _))
      ((PowerSeries.C).comp ((fineMap L).comp (algebraMap (MvPolynomial (FineCoords L) ℚ) _))) x
      (fun j hj => by
        have hjc : j ≠ clockCoord L s := fun hjc => hx (hjc ▸ hj)
        have e1 : (algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L)))
            (MvPolynomial.X j) = coordElt j := rfl
        simp only [RingHom.comp_apply, e1, wholeTwistMap_coordElt, fineMap_coordElt, wholeCoord,
          if_neg hjc, add_zero])
    simpa using this
  have hqne : fineMap L (algebraMap (MvPolynomial (FineCoords L) ℚ) _ qq) ≠ 0 := by
    intro h0
    have := (fineMap_injective (L := L)) (h0.trans (map_zero _).symm)
    exact hq ((map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (FineCoords L) ℚ) _)).mp
      this)
  have hqn : (algebraMap (MvPolynomial (FineCoords L) ℚ) (CoordField (FineCoords L))) qq ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hq
  have hfq : f * algebraMap (MvPolynomial (FineCoords L) ℚ) _ qq =
      algebraMap (MvPolynomial (FineCoords L) ℚ) _ pp := by
    rw [hf, div_mul_cancel₀ _ hqn]
  have h1 := congrArg (wholeTwistMap L s) hfq
  rw [map_mul, hφ qq (hv _ (Set.mem_singleton _)).2, hφ pp (hv _ (Set.mem_singleton _)).1] at h1
  have h2 := congrArg (fun x => PowerSeries.C (fineMap L x)) hfq
  simp only [map_mul] at h1 h2
  have hCne : PowerSeries.C (fineMap L (algebraMap (MvPolynomial (FineCoords L) ℚ) _ qq)) ≠ 0 :=
    fun h0 => hqne (by simpa using h0)
  exact mul_right_cancel₀ hCne (h1.trans h2.symm)

variable {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **`F_0` at a numerator input does not depend on the clock when the `PP` row vanishes.**  The
coherent scaling of the numerator coordinates kills `F_0` (degree `0` at a numerator input); an
outside numerator does not move `F_0` (outside independence), and a low numerator coordinate other
than the clock moves `F_0` as its high mate moves `F_1`, an entry of the `PP` row. -/
theorem partialField_clock_fineF_zero (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0)
    (p : OutsideP L.μ.E L.μ.width)
    (hPP : ∀ p', fineA t L.μ.period.toNat s δ B₀ C₀ (.inl p) (.inl p') = 0) :
    partialField (clockCoord L s) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inl p)) = 0 := by
  have hEul := fineEuler_fineF (L := L) t L.μ.period.toNat s δ B₀ C₀ hD 0 (.inl p)
  have hk : inKind L (.inl p : OutIn L) = true := rfl
  rw [if_pos hk, fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
  · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
  · intro c hc hcs
    unfold eulerSet at hc
    rw [Finset.mem_union] at hc
    rcases hc with hc | hc
    · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hc
      have hks : k₀ ≠ s := fun h => hcs (by rw [h]; rfl)
      obtain ⟨p', hp'⟩ := hm.lowP k₀ hk₀ hks
      have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
        (partial_P_lowP hk₀) (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk₀)) n)
      have hP1 := serDer_partialField_fineH_P (t := t) (outPC p' : FineCoords L) p'.val.toNat
        (partial_P_outP p') (fun n => partial_G_of_not_mem t _
          (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p')) n)
      rw [hp'] at hP1
      have hal := partialField_fineF_alias (s := s) (δ := δ) hl hD hin (lowPC k₀ : FineCoords L)
        (outPC p') k₀ _ hP0 hP1 0 (.inl p)
      have h1 : partialField (lowPC k₀ : FineCoords L)
          (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inl p)) = 0 := by
        rw [← hal, show (0 : ℤ) + 1 = 1 by norm_num]
        exact hPP p'
      rw [h1, mul_zero]
    · obtain ⟨p', -, rfl⟩ := Finset.mem_image.mp hc
      have := h0 (.inl p) (.inl p')
      rw [show inFine L (.inl p' : OutIn L) = (.inl (.inl p') : FineCoords L) from rfl] at this
      rw [this, mul_zero]
  · intro hn
    exact absurd (lowPC_mem_eulerSet hs) hn

end SkewRibbonRecognition.Comparison
