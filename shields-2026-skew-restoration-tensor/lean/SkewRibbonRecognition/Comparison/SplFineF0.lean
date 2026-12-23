-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplFineF0.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplFineF0.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplFineF0.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplFineLowWD
import SkewRibbonRecognition.Comparison.OrdinarySecondFineG

/-!
# The zeroth response minus its low-coordinate linearization

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`, the integration
`F_0 = Aℓ - e_0 + R_0 d_0`.  For a row `o` put
`lin_o = ∑_{k ∈ low P, k ≠ s} A_{o,mate k} P'_k + ∑_{k ∈ low G} A_{o,mate k} G'_k`
(`lowLin`, the term `(Aℓ)_o`).  Every partial of `F_{0,o} - lin_o` other than the clock partial
vanishes (`partialField_fineF_zero_sub_lowLin`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgSF0 {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

variable {L : LandingData} {k : ℕ} {s t : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ}

/-- **The low-coordinate linearization `(Aℓ)_o`**, with the outside mates `mP`, `mG`. -/
noncomputable def lowLin (L : LandingData) (s t : ℕ) (δ : ℤ) (B₀ C₀ : Fin k → ℤ)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width) (o : OutIn L) :
    CoordField (FineCoords L) :=
  (∑ k₀ ∈ (lowPPositions L).erase s,
      fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP k₀)) * coordElt (lowPC k₀ : FineCoords L)) +
    ∑ k₀ ∈ lowGPositions L t,
      fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr (mG k₀)) * coordElt (lowGC k₀ : FineCoords L)

/-- Every partial of `F_0 - lin` other than the clock partial vanishes. -/
theorem partialField_fineF_zero_sub_lowLin (hl : WholeLists L s B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ) (hm : FineMates L s t)
    (hs : s ∈ lowPPositions L)
    (hF2 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 2 o) = 0)
    (hA1 : ∀ o j j', partialField (inFine L j')
      (fineA t L.μ.period.toNat s δ B₀ C₀ o j) = 0)
    (h0 : ∀ o j, partialField (inFine L j) (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0)
    (mP : ℕ → OutsideP L.μ.E L.μ.width) (mG : ℕ → OutsideG L.μ.E L.μ.width)
    (hmP : ∀ k₀ ∈ (lowPPositions L).erase s, (mP k₀).val.toNat = L.μ.period.toNat + k₀)
    (hmG : ∀ k₀ ∈ lowGPositions L t, (mG k₀).val.toNat = L.μ.period.toNat + k₀)
    (c : FineCoords L) (hc : c ≠ clockCoord L s) (o : OutIn L) :
    partialField c (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o - lowLin L s t δ B₀ C₀ mP mG o) = 0 := by
  have hA : ∀ o' j, partialField c (fineA t L.μ.period.toNat s δ B₀ C₀ o' j) = 0 :=
    fun o' j => partialField_fineA_of_ne_clock hl hD hin hm hF2 hA1 c hc o' j
  have hlin : ∀ (S : Finset ℕ) (m : ℕ → OutIn L) (cs : ℕ → FineCoords L),
      partialField c (∑ k₀ ∈ S, fineA t L.μ.period.toNat s δ B₀ C₀ o (m k₀) * coordElt (cs k₀))
        = ∑ k₀ ∈ S, fineA t L.μ.period.toNat s δ B₀ C₀ o (m k₀) *
            (if c = cs k₀ then 1 else 0) := by
    intro S m cs
    rw [map_sum]
    refine Finset.sum_congr rfl fun k₀ _ => ?_
    rw [Derivation.leibniz, hA, partialField_coordElt]
    simp
  unfold lowLin
  rw [map_sub, map_add, hlin ((lowPPositions L).erase s) (fun k₀ => .inl (mP k₀))
    (fun k₀ => (lowPC k₀ : FineCoords L)), hlin (lowGPositions L t) (fun k₀ => .inr (mG k₀))
    (fun k₀ => (lowGC k₀ : FineCoords L))]
  rcases c with (p | g) | w | k₀ | k₀
  · have h0' : partialField (Sum.inl (Sum.inl p) : FineCoords L)
        (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0 := h0 o (.inl p)
    rw [h0']
    simp [lowPC, lowGC]
  · have h0' : partialField (Sum.inl (Sum.inr g) : FineCoords L)
        (fineF L t L.μ.period.toNat s δ B₀ C₀ 0 o) = 0 := h0 o (.inr g)
    rw [h0']
    simp [lowPC, lowGC]
  · rw [partialField_fineF_of_zero hD _ (by simp [eulerSet]) (by simp [gSet]) 0 o]
    simp [lowPC, lowGC]
  · by_cases hk : k₀ ∈ lowPPositions L
    · have hks : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
      have hke : k₀ ∈ (lowPPositions L).erase s := Finset.mem_erase.mpr ⟨hks, hk⟩
      rw [partialField_lowP_fineF_zero hl hD hin hk (mP k₀) (hmP k₀ hke) o]
      rw [Finset.sum_eq_single k₀]
      · simp [lowPC, lowGC]
      · intro b _ hb
        simp [lowPC, hb.symm]
      · intro h; exact absurd hke h
    · rw [partialField_fineF_of_zero hD _ (by simp [eulerSet]; exact fun h => hk h)
        (by simp [gSet]) 0 o]
      have : ∀ b ∈ (lowPPositions L).erase s,
          fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP b)) *
            (if (lowPC k₀ : FineCoords L) = lowPC b then 1 else 0) = 0 := by
        intro b hb
        have : k₀ ≠ b := fun h => hk (h ▸ (Finset.mem_erase.mp hb).2)
        simp [lowPC, this]
      rw [Finset.sum_eq_zero this]
      simp [lowPC, lowGC]
  · by_cases hk : k₀ ∈ lowGPositions L t
    · obtain ⟨g, hg⟩ : ∃ g, g = mG k₀ := ⟨_, rfl⟩
      rw [partialField_lowG_fineF_zero hl hD hin hk (mG k₀) (hmG k₀ hk) o]
      have hz : ∀ b ∈ (lowPPositions L).erase s,
          fineA t L.μ.period.toNat s δ B₀ C₀ o (.inl (mP b)) *
            (if (lowGC k₀ : FineCoords L) = lowPC b then 1 else 0) = 0 := fun b _ => by
        simp [lowPC, lowGC]
      rw [Finset.sum_eq_zero hz, zero_add, Finset.sum_eq_single k₀]
      · simp [lowGC]
      · intro b _ hb
        simp [lowGC, hb.symm]
      · intro h; exact absurd hk h
    · rw [partialField_fineF_of_zero hD _ (lowGC_not_mem_eulerSet k₀)
        (by simp [gSet]; exact fun h => hk h) 0 o]
      have : ∀ b ∈ lowGPositions L t,
          fineA t L.μ.period.toNat s δ B₀ C₀ o (.inr (mG b)) *
            (if (lowGC k₀ : FineCoords L) = lowGC b then 1 else 0) = 0 := by
        intro b hb
        have : k₀ ≠ b := fun h => hk (h ▸ hb)
        simp [lowGC, this]
      rw [Finset.sum_eq_zero this]
      simp [lowPC, lowGC]

end SkewRibbonRecognition.Comparison
