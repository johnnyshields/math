-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/HeightPropagation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/HeightPropagation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/HeightPropagation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.Defs
import SkewRibbonPeriod.Geometry.CompositeCoding

/-!
# Height propagation through a zero-offset factor

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "a zero-offset ordinary lower chart has
`H_S(d j + r) = Ω_r + H_A(j - 1)` for `0 ≤ r < σ`, `Ω_r + H_A(j)` for `σ ≤ r < v`, and
`H_W(r) + H_A(j) - 1` for `v ≤ r < d` ... These identities carry `𝒫(D₁, v₁)` to
`𝒫(d D₁, d v₁ + v)`.  The dangerous preceding index at the lower marked band is outside the
claimed middle, and the private endpoints give exactly the new singleton families."

`hasP_compose` is the range bookkeeping: if every residue `r < d` of `S` reads the height of `A`
at `j - ε_r` up to a constant, with `ε_r ≤ 1` and `ε_r = 0` on the private residues `r ≥ v₀`, and
the private diagonals `d j + v₀`, `d j + d - 1` of `S` are singletons exactly when the diagonal `j`
of `A` is, then `𝒫(D₁, v₁)` for `A` gives `𝒫(d D₁, d v₁ + v₀)` for `S`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The height formula of `S` over `A` at the residue `r` of blocks of length `d`, for a factor of
width `v₀`: `H_S(d j + r) = c + H_A(j - ε)`, `ε ≤ 1`, with `ε = 0` on a private residue; on a
marked residue `r < v₀` the formula is only claimed for the internal blocks `j ≥ 1`. -/
def HeightFormula (S A : Diagram) (d v₀ r : ℕ) : Prop :=
  ∃ (c : ℤ) (ε : ℕ), ε ≤ 1 ∧ (v₀ ≤ r → ε = 0) ∧ ∀ j : ℕ, ε ≤ j → (r < v₀ → 1 ≤ j) →
    j < span A → height S (minContent S + ((d * j + r : ℕ) : ℤ)) =
      c + height A (minContent A + ((j - ε : ℕ) : ℤ))

theorem hasP_compose {S A : Diagram} {d v₀ D₁ v₁ : ℕ}
    (hA : HasPHeights A D₁ v₁) (hS : IsConnectedSkew S) (hd : 0 < d) (hv₀ : v₀ < d)
    (hspan : span S = d * span A + v₀)
    (hH : ∀ r : ℕ, r < d → HeightFormula S A d v₀ r)
    (h1 : ∀ j : ℕ, j < span A → (IsSingletonAt S ((d * j + v₀ : ℕ) : ℤ) ↔
      IsSingletonAt A (j : ℤ)))
    (h2 : ∀ j : ℕ, j < span A → (IsSingletonAt S ((d * j + (d - 1) : ℕ) : ℤ) ↔
      IsSingletonAt A (j : ℤ))) :
    HasPHeights S (d * D₁) (d * v₁ + v₀) := by
  obtain ⟨-, hvD, hN, hper, hsing⟩ := hA
  have hD₁ : 0 < D₁ := by omega
  set L := span A / D₁ with hL
  have hLD : L * D₁ ≤ span A := by omega
  have hdD : 0 < d * D₁ := Nat.mul_pos hd hD₁
  have hlt : d * v₁ + v₀ < d * D₁ := by nlinarith
  have hdiv : span S / (d * D₁) = L := by
    have e : span S = L * (d * D₁) + (d * v₁ + v₀) := by
      rw [hspan]; nlinarith [hN]
    rw [e, Nat.add_comm, Nat.add_mul_div_right _ _ hdD, Nat.div_eq_of_lt hlt, zero_add]
  have hSN : span S = (span S / (d * D₁)) * (d * D₁) + (d * v₁ + v₀) := by
    rw [hdiv, hspan]; nlinarith [hN]
  -- the height of `A` repeats across one period from any index `j ≥ v₁` in range
  have hAper : ∀ j : ℕ, v₁ ≤ j → j + D₁ < L * D₁ →
      height A (minContent A + ((j + D₁ : ℕ) : ℤ)) = height A (minContent A + (j : ℤ)) := by
    intro j hj hjL
    rcases Nat.eq_or_lt_of_le hj with rfl | hj'
    · have hL2 : 1 < L := by
        by_contra hc
        have : L ≤ 1 := by omega
        have : L * D₁ ≤ D₁ := by nlinarith
        omega
      have s0 := (hsing 0 (by omega)).1
      have s1 := (hsing 1 hL2).1
      simp only [zero_mul, add_zero, one_mul] at s0 s1
      rw [isSingletonAt_iff_height.mp s0, isSingletonAt_iff_height.mp s1]
    · exact hper j hj' hjL
  refine ⟨hS, hlt, hSN, ?_, ?_⟩
  · intro k hk1 hk2
    rw [hdiv] at hk2
    set j := k / d with hjdef
    set r := k % d with hr
    have hk : k = d * j + r := (Nat.div_add_mod k d).symm
    have hrd : r < d := Nat.mod_lt _ hd
    have hj2 : j + D₁ < L * D₁ := by
      have : d * (j + D₁) + r < d * (L * D₁) := by nlinarith
      nlinarith
    have hjlt : j + D₁ < span A := by omega
    have hkD : k + d * D₁ = d * (j + D₁) + r := by rw [hk]; ring
    obtain ⟨c, ε, hε1, hεp, hF⟩ := hH r hrd
    -- the index `j - ε` read in `A` is at least `v₁`
    have hjε : ε ≤ j ∧ v₁ ≤ j - ε ∧ (r < v₀ → 1 ≤ j) := by
      by_cases hrv : r < v₀
      · have hjv : v₁ < j := by
          by_contra hc
          have : j ≤ v₁ := by omega
          nlinarith
        omega
      · have hε0 := hεp (by omega)
        have hjv : v₁ ≤ j := by
          by_contra hc
          have : j + 1 ≤ v₁ := by omega
          nlinarith
        omega
    obtain ⟨hεj, hvj, hr1⟩ := hjε
    have e1 := hF j hεj hr1 (by omega)
    have e2 := hF (j + D₁) (by omega) (fun h => by have := hr1 h; omega) hjlt
    rw [← hk] at e1
    rw [hkD, e2, e1, show j + D₁ - ε = (j - ε) + D₁ by omega,
      hAper (j - ε) hvj (by omega)]
  · intro t ht
    rw [hdiv] at ht
    have hjA : v₁ + t * D₁ < span A := by nlinarith
    have hjB : (t + 1) * D₁ - 1 < span A := by
      have : (t + 1) * D₁ ≤ L * D₁ := Nat.mul_le_mul_right _ ht
      have : 0 < (t + 1) * D₁ := Nat.mul_pos (by omega) hD₁
      omega
    obtain ⟨s1, s2⟩ := hsing t ht
    have a1 := (h1 _ hjA).mpr (by exact_mod_cast s1)
    have a2 := (h2 _ hjB).mpr (by exact_mod_cast s2)
    constructor
    · have e : d * v₁ + v₀ + t * (d * D₁) = d * (v₁ + t * D₁) + v₀ := by ring
      rw [e]; exact_mod_cast a1
    · have hp : 0 < (t + 1) * D₁ := Nat.mul_pos (by omega) hD₁
      have e : (t + 1) * (d * D₁) - 1 = d * ((t + 1) * D₁ - 1) + (d - 1) := by
        have : (t + 1) * (d * D₁) = d * ((t + 1) * D₁) := by ring
        rw [this]
        have : d * ((t + 1) * D₁) = d * ((t + 1) * D₁ - 1) + d := by
          rw [← Nat.mul_succ]; congr 1; omega
        omega
      rw [e]; exact_mod_cast a2

end SkewRibbonPeriod
