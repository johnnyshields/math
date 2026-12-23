-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceSpecialize.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceSpecialize.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceSpecialize.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ChartTransferOrd
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# A rational identity between cofaces specializes to any point of a field

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: the cofaces of a profile
over the fraction field of `Λ` are quotients of polynomials in the letters.  An identity
`cofaceG Q j' = σ cofaceG P j` between two of them (`σ ∈ ℚ`) therefore clears to an identity in `Λ`
and holds at the coframes `cofaceGK` of every ring map `ψ : Λ → K` at which the two proper
determinants do not vanish.

* `cofaceGK_pair_of_frac`: the specialization.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

section Spec

private theorem aux_clear {F : Type*} [Field F] (a b c d σ : F) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : -(c⁻¹ * a) = σ * -(d⁻¹ * b)) : a * d = σ * b * c := by
  field_simp at h
  linear_combination -h

private theorem aux_unclear {F : Type*} [Field F] (a b c d σ : F) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : a * d = σ * b * c) : -(c⁻¹ * a) = σ * -(d⁻¹ * b) := by
  field_simp
  linear_combination -h

variable {K : Type*} [Field K] (ψ : Lambda →+* K)

private theorem cofaceG_clear {n : ℕ} (P : Profile n) (j : Fin n)
    (hd : algebraMap Lambda (FractionRing Lambda)
      (SkewGluing.jtMatrix (properRows P) (properCols P)).det ≠ 0) :
    cofaceG P j = -((algebraMap Lambda (FractionRing Lambda)
      (SkewGluing.jtMatrix (properRows P) (properCols P)).det)⁻¹ *
      algebraMap Lambda (FractionRing Lambda)
        ((adjugate (SkewGluing.jtMatrix (properRows P) (properCols P)) *ᵥ
          fun i => hh (properRows P i)) j)) := by
  have := inv_mulVec_map (algebraMap Lambda (FractionRing Lambda))
    (SkewGluing.jtMatrix (properRows P) (properCols P)) (fun i => hh (properRows P i)) j
  unfold cofaceG
  have e1 : jtF (properRows P) (properCols P) =
      (SkewGluing.jtMatrix (properRows P) (properCols P)).map
        (algebraMap Lambda (FractionRing Lambda)) := rfl
  have e2 : zeroCol (properRows P) =
      fun i => algebraMap Lambda (FractionRing Lambda) (hh (properRows P i)) := rfl
  rw [e1, e2, this, det_map_eq]

private theorem cofaceGK_clear {n : ℕ} (P : Profile n) (j : Fin n) :
    cofaceGK (fun m => ψ (hh m)) P j = -((ψ (SkewGluing.jtMatrix (properRows P)
      (properCols P)).det)⁻¹ * ψ ((adjugate (SkewGluing.jtMatrix (properRows P) (properCols P)) *ᵥ
        fun i => hh (properRows P i)) j)) := by
  have := inv_mulVec_map ψ (SkewGluing.jtMatrix (properRows P) (properCols P))
    (fun i => hh (properRows P i)) j
  unfold cofaceGK
  have e1 : jtK (fun m => ψ (hh m)) (properRows P) (properCols P) =
      (SkewGluing.jtMatrix (properRows P) (properCols P)).map ψ := by
    ext a b; simp [jtK, SkewGluing.jtMatrix]
  rw [e1, this, det_map_eq]

/-- **A rational identity between two cofaces specializes to every point.** -/
theorem cofaceGK_pair_of_frac {n m : ℕ} (P : Profile n) (Q : Profile m) (i : Fin n) (j : Fin m)
    (σ : ℚ)
    (hP : ψ (SkewGluing.jtMatrix (properRows P) (properCols P)).det ≠ 0)
    (hQ : ψ (SkewGluing.jtMatrix (properRows Q) (properCols Q)).det ≠ 0)
    (h : cofaceG Q j = (σ : FractionRing Lambda) * cofaceG P i) :
    cofaceGK (fun m => ψ (hh m)) Q j = (σ : K) * cofaceGK (fun m => ψ (hh m)) P i := by
  set AP := SkewGluing.jtMatrix (properRows P) (properCols P)
  set AQ := SkewGluing.jtMatrix (properRows Q) (properCols Q)
  have dP : AP.det ≠ 0 := fun h0 => hP (by rw [h0, map_zero])
  have dQ : AQ.det ≠ 0 := fun h0 => hQ (by rw [h0, map_zero])
  have inj := IsFractionRing.injective Lambda (FractionRing Lambda)
  have fP : algebraMap Lambda (FractionRing Lambda) AP.det ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr dP
  have fQ : algebraMap Lambda (FractionRing Lambda) AQ.det ≠ 0 :=
    (map_ne_zero_iff _ inj).mpr dQ
  rw [cofaceG_clear Q j fQ, cofaceG_clear P i fP] at h
  set nP := (adjugate AP *ᵥ fun i => hh (properRows P i)) i
  set nQ := (adjugate AQ *ᵥ fun i => hh (properRows Q i)) j
  have hc1 : algebraMap Lambda (FractionRing Lambda) (algebraMap ℚ Lambda σ) =
      (σ : FractionRing Lambda) :=
    eq_ratCast ((algebraMap Lambda (FractionRing Lambda)).comp (algebraMap ℚ Lambda)) σ
  have hc2 : ψ (algebraMap ℚ Lambda σ) = (σ : K) :=
    eq_ratCast (ψ.comp (algebraMap ℚ Lambda)) σ
  have key : algebraMap Lambda (FractionRing Lambda) (nQ * AP.det) =
      algebraMap Lambda (FractionRing Lambda) (algebraMap ℚ Lambda σ * nP * AQ.det) := by
    simp only [map_mul, hc1]
    exact aux_clear _ _ _ _ _ fQ fP h
  have key' := inj key
  have key'' := congrArg ψ key'
  simp only [map_mul, hc2] at key''
  rw [cofaceGK_clear ψ Q j, cofaceGK_clear ψ P i]
  exact aux_unclear _ _ _ _ _ hQ hP key''

end Spec

end SkewRibbonRecognition
