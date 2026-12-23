-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedB1Clock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedB1Clock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedB1Clock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedClockRat
import SkewRibbonRecognition.Cofaces.ToepMixedWeight
import SkewRibbonRecognition.Cofaces.ToepMixedHhomInt

/-!
# The clock data of a first mixed matrix entry

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the entry
`E = ∂_j F₁` at an outside coordinate `j` is stationary along every coordinate but the clock, hence a
quotient of polynomials in `ϑ`, and satisfies the clock Euler relation with its fine weight
`s + r + δ + t - i_o - i_j`.

* `partialField_partial_fineMixedF_clock_free`, `mixed_b1_clock_data`.

Hypotheses: the outside derivatives of `F₂` vanish, and `F₁` is affine in the outside coordinates
(`hHess`: every second outside derivative of `F₁` vanishes).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgTB1 {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {s : ℕ}

theorem partialField_partial_fineMixedF_clock_free (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (o j : OutIn L)
    (hHess : ∀ j', partialField (inFine L j') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0)
    (c : FineCoords L) (hc : c ≠ clockG L s) :
    partialField c (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0 := by
  by_cases hE : c ∈ eulerSet L
  · unfold eulerSet at hE
    rcases Finset.mem_union.mp hE with hE | hE
    · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hE
      obtain ⟨pm, hpm⟩ := partialField_lowP_fineMixedF hl hD hin hmateP hk₀ σ 1 o
      rw [partialField_comm, hpm, show (1 : ℤ) + 1 = 2 by norm_num, partialField_comm, hF2,
        map_zero]
    · obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hE
      exact hHess (.inl p)
  · by_cases hG : c ∈ gSet L t
    · unfold gSet at hG
      rcases Finset.mem_union.mp hG with hG | hG
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hG
        have hk₀s : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
        obtain ⟨gm, hgm⟩ := partialField_lowG_fineMixedF hl hD hin hk₀ (hmateG k₀ hk₀ hk₀s) σ 1 o
        rw [partialField_comm, hgm, show (1 : ℤ) + 1 = 2 by norm_num, partialField_comm, hF2,
          map_zero]
      · obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp hG
        exact hHess (.inr g)
    · rw [partialField_comm, partialField_fineMixedF_of_nonmoving hl hD hin c hE hG σ 1 o,
        map_zero]

theorem mixed_b1_clock_data (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (o j : OutIn L)
    (hHess : ∀ j', partialField (inFine L j') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) *
          (coordElt (clockG L s) * partialField (clockG L s)
            (partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o))) =
        (((s : ℤ) + L.μ.period.toNat + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ) : ℤ) :
          CoordField (FineCoords L)) *
          partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) := by
  have hg : ∀ c, c ≠ clockG L s → partialField c (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0 := fun c hc =>
    partialField_partial_fineMixedF_clock_free hl hD hin hmateP hmateG σ hF2 o j hHess c hc
  obtain ⟨P, Q, hQ, hQe, hPQ⟩ := exists_ratfun_of_partialField_eq_zero _ (clockG L s) hg
  exact ⟨P, Q, hQ, hQe, hPQ, fineMixed_euler_clock hs _ _ hg
    (fineWeight_partial_fineMixedF t L.μ.period.toNat δ B₀ C₀ hD σ s hσ o j)⟩

/-- **The first mixed matrix entry is a clock monomial.**  If the fine weight of the entry is
`ρ · m` with `ρ = s - t > 0` and `m ∈ ℤ`, then `∂_j F₁(o) = c · ϑ^m` with `∂_ϑ c = 0`. -/
theorem mixed_b1_monomial (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (o j : OutIn L)
    (hHess : ∀ j', partialField (inFine L j') (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0)
    (hts : t < s) (m : ℤ)
    (hm : ((s : ℤ) - t) * m =
      (s : ℤ) + L.μ.period.toNat + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ)) :
    ∃ c : CoordField (FineCoords L), partialField (clockG L s) c = 0 ∧
      partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) =
        c * coordElt (clockG L s) ^ m := by
  obtain ⟨P, Q, -, -, -, hE⟩ :=
    mixed_b1_clock_data hl hD hin hmateP hmateG σ hσ hs hF2 o j hHess
  refine monomial_of_clock_euler_int (clockG L s) _ (ρ := s - t) (by omega) m ?_
  have hz : (((s - t : ℕ) : ℤ) : CoordField (FineCoords L)) =
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) := by rw [Nat.cast_sub hts.le]
  have hw : (((s - t : ℕ) : ℤ) * m) = (s : ℤ) + L.μ.period.toNat + δ + t - (inPos L o : ℤ) -
      (inPos L j : ℤ) := by rw [Nat.cast_sub hts.le]; exact hm
  rw [hw]
  have hc : ((s - t : ℕ) : CoordField (FineCoords L)) = (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) := by
    rw [Nat.cast_sub hts.le]; push_cast; ring
  rw [hc]; exact hE

end SkewRibbonRecognition.Comparison
