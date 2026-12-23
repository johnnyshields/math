-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/SplStationaryData.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/SplStationaryData.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/SplStationaryData.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ToepMixedHhom

/-!
# The `(P, Q, ρ, w)` block of `stationary_vanishing` for the mixed second response

`mixed_b2_hhom` already delivers the second response `F₂` as `P(ϑ)/Q(ϑ)` with the scaling relation
`P(2^ρ X) Q = 2^w P Q(2^ρ X)` for `ρ = s - t` and `w = w₂`; the block consumed by
`stationary_vanishing` is exactly that data together with `2ρ < w`.  The monomial case
`P = c X^m`, `Q = 1` satisfies the relation exactly when `c = 0` or `ρ m = w`.
-/

namespace SkewRibbonRecognition.Comparison

open SkewRibbonRecognition Polynomial

/-- The scaling relation for a monomial numerator over the denominator `1`. -/
theorem hhom_monomial (c : ℚ) (m ρ w : ℕ) (h : c = 0 ∨ ρ * m = w) :
    (C c * X ^ m).comp (C ((2 : ℚ) ^ ρ) * X) * 1 =
      C ((2 : ℚ) ^ w) * (C c * X ^ m) * (1 : ℚ[X]).comp (C ((2 : ℚ) ^ ρ) * X) := by
  rcases h with rfl | h
  · simp
  · subst h
    simp only [mul_one, one_comp, Polynomial.mul_comp, C_comp, X_pow_comp, mul_pow, ← C_pow,
      ← pow_mul]
    ring

/-- **The weight inequality `2ρ < w₂` on the active line.**  With `i + k = r + s + t + δ`,
`w₂ = r + k - t`, and `s ≤ v < r`, `v < k`, `0 ≤ t`. -/
theorem stationary_hw_of_active_line {s t v r k : ℕ} {i δ : ℤ} {ρ w₂ : ℕ}
    (hs : s ≤ v) (hv : v < r) (hk : v < k)
    (hline : i + k = r + s + t + δ) (hw₂ : (w₂ : ℤ) = s - (i - δ) + r * 2)
    (hρ : (ρ : ℤ) = (s : ℤ) - t) (hst : t < s) : 2 * ρ < w₂ := by
  omega

variable {L : LandingData} {t : ℕ} {k : ℕ} {δ : ℤ} {B₀ C₀ : Fin k → ℤ} {s : ℕ}

/-- **Stationary data of `F₂`**: the `P Q ρ w hQ hw hhom` block of `stationary_vanishing`, with
`F₂ · Q(ϑ) = P(ϑ)` over the fine coordinate field. -/
theorem mixed_stationary_data (hl : MixedWholeLists L B₀ C₀)
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat B₀ C₀).det)
    (hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - δ)
    (hmateP : ∀ k ∈ lowPPositions L, ∃ p : OutsideP L.μ.E L.μ.width,
      p.val.toNat = L.μ.period.toNat + k)
    (hmateG : ∀ k ∈ lowGPositions L t, k ≠ s → ∃ g : OutsideG L.μ.E L.μ.width,
      g.val.toNat = L.μ.period.toNat + k)
    (σ : Fin k) (hσ : C₀ σ = s) (hs : s ∈ lowGPositions L t) (hst : t < s)
    (hF2 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o) = 0)
    (hF3 : ∀ o j, partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 3 o) = 0)
    (o : OutIn L)
    (hAconst : ∀ j, partialField (clockG L s) (partialField (inFine L j)
      (fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 1 o)) = 0)
    (ρ w₂ w₁ : ℕ) (hρ : (ρ : ℤ) = (s : ℤ) - t)
    (hw₂ : (w₂ : ℤ) = s - ((inPos L o : ℤ) - δ) + L.μ.period.toNat * 2)
    (hw₁ : (w₁ : ℤ) = (L.μ.period.toNat : ℤ) + t - (inPos L o : ℤ) + δ)
    (hw : 2 * ρ < w₂) :
    ∃ P Q : Polynomial ℚ, Q ≠ 0 ∧
      Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ≠ 0 ∧
      fineMixedF L t L.μ.period.toNat δ B₀ C₀ σ 2 o *
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) =
        P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) ∧
      2 * ρ < w₂ ∧
      P.comp (C ((2 : ℚ) ^ ρ) * X) * Q =
        C ((2 : ℚ) ^ w₂) * P * Q.comp (C ((2 : ℚ) ^ ρ) * X) := by
  obtain ⟨⟨P, Q, hQ, hQe, hPQ, hh⟩, -⟩ :=
    mixed_b2_hhom hl hD hin hmateP hmateG σ hσ hs hst hF2 hF3 o hAconst ρ w₂ w₁ hρ hw₂ hw₁
  exact ⟨P, Q, hQ, hQe, hPQ, hw, hh⟩

end SkewRibbonRecognition.Comparison
