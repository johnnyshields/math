-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedB1Mono.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedB1Mono.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedB1Mono.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedB1Clock
import SkewRibbonRecognition.Cofaces.ToepMixedMonoRat

/-!
# The first mixed matrix entry is a rational clock monomial

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`: the entry
`∂_j F₁(o)` is `0` or `c ϑ^m` with `c ∈ ℚ`, `m ∈ ℤ` and `(s - t) m` its fine weight.

* `mixed_b1_monomial_rat`.

Hypotheses as `mixed_b1_clock_data`, including `hHess` (`F₁` affine in the outside coordinates).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

attribute [local instance] Classical.propDecidable

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {s : ℕ}

theorem mixed_b1_monomial_rat (hl : MixedWholeLists L B₀ C₀)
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
    (hts : t < s) :
    partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) = 0 ∨
      ∃ (c : ℚ) (m : ℤ), ((s : ℤ) - t) * m =
          (s : ℤ) + L.μ.period.toNat + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ) ∧
        partialField (inFine L j) (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o) =
          (c : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m := by
  obtain ⟨P, Q, hQ, hQe, hPQ, hE⟩ :=
    mixed_b1_clock_data hl hD hin hmateP hmateG σ hσ hs hF2 o j hHess
  have hz : (((s - t : ℕ) : ℤ) : CoordField (FineCoords L)) =
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) := by rw [Nat.cast_sub hts.le]
  have hc : ((s - t : ℕ) : CoordField (FineCoords L)) =
      (((s : ℤ) - t : ℤ) : CoordField (FineCoords L)) := by
    rw [Nat.cast_sub hts.le]; push_cast; ring
  rcases monomial_of_clock_euler_rat (clockG L s) _ P Q hQ hQe hPQ (ρ := s - t) (by omega)
      (w := (s : ℤ) + L.μ.period.toNat + δ + t - (inPos L o : ℤ) - (inPos L j : ℤ))
      (by rw [hc]; exact hE) with h | ⟨c, m, hm, hx⟩
  · exact Or.inl h
  · refine Or.inr ⟨c, m, ?_, hx⟩
    rw [← hm, Nat.cast_sub hts.le]

end SkewRibbonRecognition.Comparison
