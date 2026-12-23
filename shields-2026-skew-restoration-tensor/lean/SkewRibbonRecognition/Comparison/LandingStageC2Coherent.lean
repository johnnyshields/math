-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingStageC2Coherent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingStageC2Coherent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingStageC2Coherent.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingStageC2Fine
import SkewRibbonRecognition.Comparison.LandingStageC2Const

/-!
# The coherent form of the first matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` ("The finite theorem and
coherent degrees give `A_PP = C_PP / R_0`, `A_PG = C_PG`, `A_GG = R_0 C_GG`") and the closing
argument of `ph:finite-block` ("each stationary coefficient a function of `R_0`.  Its coherent degree
makes its `P` part constant and its `G` part proportional to `R_0`").

If a coefficient of the first matrix of the fine finite block depends on no coordinate other than the
clock `R_0`, then the coherent scaling `∑ x_c ∂_c` makes `R_0 ∂_{R_0}` of it a multiple of itself, so
`R_0 A_PP`, `R_0⁻¹ A_GG`, `A_PG` and `A_GP` are annihilated by every partial derivation and are
rational constants (`coherentForm_of_clock_only`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlg2 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData}

/-- The first matrix rescaled by the clock to its coherent constant: `R_0 A_PP`, `R_0⁻¹ A_GG`,
and `A` on the mixed blocks. -/
noncomputable def clockScaled (x : CoordField (FineCoords L))
    (A : OutIn L → OutIn L → CoordField (FineCoords L)) : OutIn L → OutIn L → CoordField (FineCoords L)
  | .inl p, .inl p' => A (.inl p) (.inl p') * x
  | .inr g, .inr g' => A (.inr g) (.inr g') * x⁻¹
  | .inl p, .inr g => A (.inl p) (.inr g)
  | .inr g, .inl p => A (.inr g) (.inl p)

theorem clockCoord_mem_eulerSet {s : ℕ} (hs : s ∈ lowPPositions L) :
    clockCoord L s ∈ eulerSet L := lowPC_mem_eulerSet hs

theorem coordElt_ne_zero' (c : FineCoords L) : (coordElt c : CoordField (FineCoords L)) ≠ 0 := by
  intro h
  have := partialField_coordElt (ι := FineCoords L) c c
  rw [h, map_zero, if_pos rfl] at this
  exact zero_ne_one this

theorem charZero_coordField (ι : Type*) : CharZero (CoordField ι) :=
  charZero_of_injective_algebraMap (algebraMap ℚ (CoordField ι)).injective

theorem ratCast_eq_of_homs
    (φ ψ : CoordField (FineCoords L) →+* PowerSeries (CoordField (LandingCoords L))) (q : ℚ) :
    φ (q : CoordField (FineCoords L)) = ψ (q : CoordField (FineCoords L)) := by
  haveI := charZero_coordField (FineCoords L)
  haveI := charZero_coordField (LandingCoords L)
  have hd : ((q.den : ℕ) : PowerSeries (CoordField (LandingCoords L))) ≠ 0 := by
    rw [← map_natCast (PowerSeries.C (R := CoordField (LandingCoords L)))]
    intro h
    have := (PowerSeries.C_injective (R := CoordField (LandingCoords L)))
      (h.trans (map_zero _).symm)
    exact q.den_nz (by exact_mod_cast this)
  have hq : (q : CoordField (FineCoords L)) * (q.den : CoordField (FineCoords L))
      = (q.num : CoordField (FineCoords L)) := by
    exact_mod_cast Rat.mul_den_eq_num q
  have key : ∀ χ : CoordField (FineCoords L) →+* PowerSeries (CoordField (LandingCoords L)),
      χ (q : CoordField (FineCoords L)) * (q.den : PowerSeries (CoordField (LandingCoords L)))
        = (q.num : PowerSeries (CoordField (LandingCoords L))) := by
    intro χ
    rw [← map_natCast χ, ← map_mul, hq, map_intCast]
  exact mul_right_cancel₀ hd ((key φ).trans (key ψ).symm)

section Main

variable {k : ℕ} {t : ℕ} {s : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

theorem fineEuler_clockScaled (hs : s ∈ lowPPositions L)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (i j : OutIn L) :
    fineEuler L (clockScaled (coordElt (clockCoord L s))
      (fineA t L.μ.period.toNat s δ B₀ C₀) i j) = 0 := by
  have hx : fineEuler L (coordElt (clockCoord L s)) = coordElt (clockCoord L s) := by
    rw [fineEuler_coordElt, if_pos (clockCoord_mem_eulerSet hs)]
  have hx0 := coordElt_ne_zero' (clockCoord L s)
  have hcov := fineEuler_fineA t L.μ.period.toNat (s : ℤ) δ B₀ C₀ hD i j
  rcases i with p | g <;> rcases j with p' | g' <;>
    simp only [clockScaled, Derivation.leibniz, Derivation.leibniz_inv, hx, hcov, inKind, Sum.elim_inl,
      Sum.elim_inr] <;> simp <;> field_simp <;> ring

theorem partialField_clockScaled_ne (c : FineCoords L) (hc : c ≠ clockCoord L s)
    (hAvan : ∀ o j, partialField c (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0) (i j : OutIn L) :
    partialField c (clockScaled (coordElt (clockCoord L s))
      (fineA t L.μ.period.toNat s δ B₀ C₀) i j) = 0 := by
  have hx : partialField c (coordElt (clockCoord L s) : CoordField (FineCoords L)) = 0 := by
    rw [partialField_coordElt, if_neg hc]
  have hxi : partialField c (coordElt (clockCoord L s) : CoordField (FineCoords L))⁻¹ = 0 := by
    rw [Derivation.leibniz_inv, hx, smul_zero]
  rcases i with p | g <;> rcases j with p' | g' <;>
    simp only [clockScaled, Derivation.leibniz, hx, hxi, hAvan, smul_zero, smul_eq_mul, mul_zero,
      zero_mul, add_zero]

theorem partialField_clockScaled_clock (hs : s ∈ lowPPositions L)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hAvan : ∀ c, c ≠ clockCoord L s → ∀ o j,
      partialField c (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0) (i j : OutIn L) :
    partialField (clockCoord L s) (clockScaled (coordElt (clockCoord L s))
      (fineA t L.μ.period.toNat s δ B₀ C₀) i j) = 0 := by
  have h := fineEuler_clockScaled (L := L) (t := t) (δ := δ) (B₀ := B₀) (C₀ := C₀) hs hD i j
  rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at h
  · exact (mul_eq_zero.mp h).resolve_left (coordElt_ne_zero' _)
  · intro c _ hc
    rw [partialField_clockScaled_ne c hc (hAvan c hc), mul_zero]
  · intro hn; exact absurd (clockCoord_mem_eulerSet hs) hn

/-- **The coherent form of the first matrix of the fine finite block.**  If every coefficient of
the first matrix depends on no coordinate other than the clock `R_0 = P'_s`, then `A_PP = C_PP / R_0`,
`A_GG = R_0 C_GG` and `A_PG`, `A_GP` are constant, with constants independent of the clock. -/
noncomputable def coherentForm_of_clock_only (hs : s ∈ lowPPositions L)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hAvan : ∀ c, c ≠ clockCoord L s → ∀ o j,
      partialField c (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0) :
    CoherentForm L s (fineA t L.μ.period.toNat s δ B₀ C₀) := by
  have hx0 := coordElt_ne_zero' (clockCoord L s)
  have hconst : ∀ i j, ∃ q : ℚ, clockScaled (coordElt (clockCoord L s))
      (fineA t L.μ.period.toNat s δ B₀ C₀) i j = (q : CoordField (FineCoords L)) := fun i j =>
    exists_rat_of_partialField_eq_zero _ fun c => by
      by_cases hc : c = clockCoord L s
      · subst hc; exact partialField_clockScaled_clock hs hD hAvan i j
      · exact partialField_clockScaled_ne c hc (hAvan c hc) i j
  choose q hq using hconst
  refine ⟨clockScaled (coordElt (clockCoord L s)) (fineA t L.μ.period.toNat s δ B₀ C₀), ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [hq i j]
    exact ratCast_eq_of_homs (wholeTwistMap L s) ((PowerSeries.C).comp (fineMap L)) (q i j)
  · intro p p'
    simp only [clockScaled]
    field_simp
  · intro g g'
    simp only [clockScaled]
    field_simp
  · intro p g; rfl
  · intro g p; rfl

end Main

end SkewRibbonRecognition.Comparison
