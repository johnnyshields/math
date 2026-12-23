-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineF0Pin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineF0Pin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineF0Pin.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplWholeZero

/-!
# The leading value of `F_0` at the returned numerator row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`: `Λ_s = -1`.  At the numerator
input whose position is `δ + s`, `F_0 = -1` is a constant, so the linearization `Aℓ` vanishes and
the constant of `fineF_zero_inl_decomp` is `q = -1`, i.e. `e_0 = 1` (`fineF_zero_inl_pin`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSF0P {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- A constant `F_0` row has a vanishing linearization. -/
theorem lowLin_eq_zero_of_const (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (o : OutIn L) (c : ℚ)
    (hF0 : fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o = (c : CoordField (FineCoords L))) :
    lowLin L s t δ B₀ C₀ mP mG o = 0 := by
  have hconst : ∀ c' : FineCoords L,
      partialField c' (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0 := fun c' => by
    rw [hF0]
    have : (c : CoordField (FineCoords L)) = algebraMap ℚ _ c := by simp
    rw [this]; exact (partialField c').map_algebraMap c
  unfold lowLin
  rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
  · intro k₀ hk
    have h := partialField_lowG_fineF_zero hl hD hin hk (mG k₀) (hmG k₀ hk) o
    rw [hconst] at h
    rw [← h]; simp
  · intro k₀ hk
    have hk' := (Finset.mem_erase.mp hk).2
    have h := partialField_lowP_fineF_zero hl hD hin hk' (mP k₀) (hmP k₀ hk) o
    rw [hconst] at h
    rw [← h]; simp

/-- **`Λ_s = -1`: `F_0 = -1` at the numerator input of position `δ + s`.** -/
theorem fineF_zero_inl_returned (hl : WholeLists L s B₀ C₀) (p : OutsideP L.μ.E L.μ.width)
    (hp : (inPos L (.inl p) : ℤ) = δ + s) :
    fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inl p) = ((-1 : ℚ) : CoordField (FineCoords L)) := by
  have hr : (0 : ℤ) < L.μ.period.toNat ∨ True := Or.inr trivial
  have hs := hl.hs
  have hs0 : (0 : ℤ) ≤ s := by positivity
  unfold fineF
  have hk : inKind L (.inl p : OutIn L) = true := rfl
  rw [hk]
  simp only [kindF, if_true, ordinaryFP, hp, add_sub_cancel_left, lambdaSeries]
  rw [if_neg (by omega), Int.ediv_eq_zero_of_lt hs0 hs, Int.emod_eq_of_lt hs0 hs]
  simp [lambdaBase, coeffZ]

/-- **The constant `e_0 = 1`** at the numerator input of position `δ + s`. -/
theorem fineF_zero_inl_pin (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (p : OutsideP L.μ.E L.μ.width) (hp : (inPos L (.inl p) : ℤ) = δ + s) :
    lowLin L s t δ B₀ C₀ mP mG (.inl p) = 0 ∧
      fineF L t L.μ.period.toNat s δ B₀ C₀ 0 (.inl p) = ((-1 : ℚ) : CoordField (FineCoords L)) :=
  ⟨lowLin_eq_zero_of_const hl hD hin mP mG hmP hmG _ (-1) (fineF_zero_inl_returned hl p hp),
    fineF_zero_inl_returned hl p hp⟩

end SkewRibbonRecognition.Comparison
