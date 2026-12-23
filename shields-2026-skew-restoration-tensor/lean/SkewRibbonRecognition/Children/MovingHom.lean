-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MovingHom.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MovingHom.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MovingHom.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Stationary.FieldDescent
import SkewRibbonRecognition.Comparison.LandingMixedWaveResponse

/-!
# The whole moving homomorphism of the stationary packet

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet`: "the homomorphism
`𝓡` fixes constants, sends `ϑ` to `H`, and is the identity at constant term".  Given an injective
field map `ι : A → E` and a ring map `φ : A → E⟦z⟧` whose constant term is `ι`, the neutral field
`F = ι(A)` carries the ring map `𝓡 : F → E⟦z⟧/(z^N)` that lifts `φ` through `ι⁻¹`.  For the mixed
landing, `ι = fineMap` and `φ = mixedWaveTwistMap` (`constantCoeff_mixedWaveTwistMap`).

* `movingHom`, `movingHom_const`, `movingHom_apply`.
* `mixedMovingHom`: the instance for `mixedWaveTwistMap`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewCoframeRigidity.Coframe

section Generic

variable {A E : Type*} [Field A] [Field E]

/-- The neutral field `ι(A)` as a subfield. -/
def neutralField (ι : A →+* E) : Subfield E := ι.fieldRange

/-- The corestriction of `ι` onto its range, an isomorphism of fields. -/
noncomputable def neutralEquiv (ι : A →+* E) : A ≃+* neutralField ι :=
  RingEquiv.ofBijective (ι.codRestrict (neutralField ι) fun a => ⟨a, rfl⟩)
    ⟨fun a b h => ι.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨a, ha⟩ := x.2
      exact ⟨a, Subtype.ext ha⟩⟩

theorem neutralEquiv_apply (ι : A →+* E) (a : A) :
    (neutralEquiv ι a : E) = ι a := rfl

/-- The moving homomorphism on the neutral field. -/
noncomputable def movingHom (ι : A →+* E) (φ : A →+* PowerSeries E) (N : ℕ) :
    neutralField ι →+* TruncSeries E N :=
  (truncMk E N).comp (φ.comp (neutralEquiv ι).symm.toRingHom)

theorem movingHom_apply (ι : A →+* E) (φ : A →+* PowerSeries E) (N : ℕ) (a : A) :
    movingHom ι φ N ⟨ι a, ⟨a, rfl⟩⟩ = truncMk E N (φ a) := by
  unfold movingHom
  have : (neutralEquiv ι).symm ⟨ι a, ⟨a, rfl⟩⟩ = a := by
    apply (neutralEquiv ι).injective
    rw [RingEquiv.apply_symm_apply]
    exact Subtype.ext rfl
  simp only [RingHom.comp_apply]
  rw [show ((neutralEquiv ι).symm.toRingHom ⟨ι a, ⟨a, rfl⟩⟩) = a from this]

/-- The constant-term property `hRc`: the moving homomorphism is the identity at constant term. -/
theorem movingHom_const (ι : A →+* E) (φ : A →+* PowerSeries E)
    (hφ : ∀ a, PowerSeries.constantCoeff (φ a) = ι a) (N : ℕ) (hN : 1 ≤ N) :
    ∀ (a : neutralField ι) (f : PowerSeries E), movingHom ι φ N a = truncMk E N f →
      PowerSeries.constantCoeff f = (a : E) := by
  intro a f hf
  obtain ⟨a0, ha0⟩ := a.2
  have ha : a = ⟨ι a0, ⟨a0, rfl⟩⟩ := Subtype.ext ha0.symm
  subst ha
  rw [movingHom_apply] at hf
  have h0 : truncMk E N (φ a0 - f) = 0 := by rw [map_sub, hf, sub_self]
  have h1 := (truncMk_eq_zero_iff.mp h0) 0 (by omega)
  rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, hφ] at h1
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
  exact (sub_eq_zero.mp h1).symm

/-- The image of `ϑ`: if `φ` sends `a` to the series `H`, the moving homomorphism sends `ι a` to
the reduction of `H`. -/
theorem movingHom_of_eq (ι : A →+* E) (φ : A →+* PowerSeries E) (N : ℕ) (a : A) (x : E)
    (hx : x = ι a) (hxF : x ∈ neutralField ι) (H : PowerSeries E) (hH : φ a = H) :
    movingHom ι φ N ⟨x, hxF⟩ = truncMk E N H := by
  subst hx
  rw [← hH]
  exact movingHom_apply ι φ N a

end Generic

section Mixed

open SkewRibbonRecognition.Comparison SkewGluing

variable {L : LandingData}

/-- The neutral field of the mixed landing: the image of the fine field in the chart field. -/
noncomputable def mixedNeutral (L : LandingData) : Subfield (CoordField (LandingCoords L)) :=
  neutralField (fineMap L)

/-- **The whole moving homomorphism of the mixed landing**, modulo `z^N`: the fine field into the
truncated series over the chart field, by the wave substitution. -/
noncomputable def mixedMovingHom (L : LandingData) (s N : ℕ) :
    mixedNeutral L →+* TruncSeries (CoordField (LandingCoords L)) N :=
  movingHom (fineMap L) (mixedWaveTwistMap L s) N

/-- `𝓡` is the identity at constant term. -/
theorem mixedMovingHom_const (s N : ℕ) (hN : 1 ≤ N) :
    ∀ (a : mixedNeutral L) (f : PowerSeries (CoordField (LandingCoords L))),
      mixedMovingHom L s N a = truncMk _ N f → PowerSeries.constantCoeff f = (a : _) :=
  movingHom_const (fineMap L) (mixedWaveTwistMap L s) (constantCoeff_mixedWaveTwistMap s) N hN

/-- The clock `G'_s = -R₀` moves to `G'_s - ∑_{ℓ ≥ 1} R_ℓ u^ℓ` under the wave substitution:
`ϑ = R₀ ↦ R₀ + ∑ R_ℓ u^ℓ = H`. -/
theorem mixedWaveTwistMap_clock (s : ℕ) :
    mixedWaveTwistMap L s (coordElt (clockG L s)) =
      PowerSeries.C (coordElt (fineEmb L (clockG L s))) - returnedTail L := by
  classical
  rw [mixedWaveTwistMap_coordElt, mixedWaveCoord, mixedCoord, if_pos rfl]
  simp [clockG]

end Mixed

end SkewRibbonRecognition
