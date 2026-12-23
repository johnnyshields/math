-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/ShavedTop.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/ShavedTop.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Transport/ShavedTop.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Transport.CutTopSigned
import SkewRibbonPeriod.CellCut.Saturation.Contraction.ShavedCut

/-!
# The signed top statement on the shaved board

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the subsection "The original unit records and
simultaneous cut signs": the top cut is read on the shaved board `B_t`.

`ShavedTopSigned L X Y t r'` is the statement on a board of `d` rows with the cut `t` attaining
the full degree `d`: the degree-`d` part of `physCut L X Y t` is nonzero, and it has a monomial of
coefficient `(-1)^{r'}`, every other degree-`d` monomial costing strictly more.

`cutTopSigned_of_shaved` reduces `CutTopSigned` on an upper Hessenberg board to `ShavedTopSigned`
on the shaved board `(X ∘ ρ, Y ∘ γ)` of `physCut_shaved`: shaving multiplies the cut by
`(-1)^{c_t}` and leaves exactly `s - c_t` rows, so the window sign `(-1)^{c_t}` of
`eq:all-cut-sign` is accounted for, and what remains is the slot-loss sign `(-1)^{r'}` of the
shaved board alone.  `shavedTopSigned` proves `ShavedTopSigned` on every live cut.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative

/-- The signed full-degree statement for the cut `t` on a board of `d` rows. -/
def ShavedTopSigned {d : ℕ} (L : ℕ) (X Y : Fin d → ℤ) (t : ℤ) (r' : ℕ) : Prop :=
  (∃ e : ℕ+ →₀ ℕ, e.degree = d ∧ (physCut L X Y t).coeff e ≠ 0) ∧
    ∃ μ : ℕ+ →₀ ℕ, μ.degree = d ∧ (physCut L X Y t).coeff μ = (-1 : ℚ) ^ r' ∧
      ∀ e : ℕ+ →₀ ℕ, e.degree = d → (physCut L X Y t).coeff e ≠ 0 → e ≠ μ →
        costExpo μ < costExpo e

/-- **`CutTopSigned` from the shaved board.**  On an upper Hessenberg board, the signed top
statement of the cut `t` holds as soon as the shaved board `B_t` satisfies the signed full-degree
statement with the slot-loss sign `(-1)^{r'}`. -/
theorem cutTopSigned_of_shaved {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (t : ℤ)
    (hXa : Antitone X) (hYa : Antitone Y)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
    (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L) (r' : ℕ)
    (hshaved : ∀ (d : ℕ) (ρ γ : Fin d → Fin s), StrictMono ρ → StrictMono γ →
      d + (windowRows L X Y t).card = s →
      (∀ x, x ∈ Set.range ρ ↔ x ∉ windowRows L X Y t) →
      (∀ x, x ∈ Set.range γ ↔ x ∉ (windowRows L X Y t).image ucol) →
      ShavedTopSigned L (X ∘ ρ) (Y ∘ γ) t r') :
    CutTopSigned L X Y t r' := by
  obtain ⟨d, ρ, γ, hρ, hγ, hd, hρr, hγr, heq⟩ :=
    physCut_shaved hL X Y t hXa hYa hH hgap
  obtain ⟨⟨e0, he0, hc0⟩, μ, hμd, hμc, hμm⟩ := hshaved d ρ γ hρ hγ hd hρr hγr
  set c := (windowRows L X Y t).card
  have hdeg : s - c = d := by omega
  have hcoeff : ∀ e, (physCut L X Y t).coeff e =
      (-1 : ℚ) ^ c * (physCut L (X ∘ ρ) (Y ∘ γ) t).coeff e := by
    intro e
    rw [heq]
    have : ((-1 : CompleteRing) ^ c) = MvPolynomial.C ((-1 : ℚ) ^ c) := by simp
    rw [this, MvPolynomial.coeff_C_mul]
  have hpow : (-1 : ℚ) ^ c ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨⟨e0, by rw [hdeg]; exact he0, by rw [hcoeff]; exact mul_ne_zero hpow hc0⟩,
    μ, by rw [hdeg]; exact hμd, by rw [hcoeff, hμc, pow_add], ?_⟩
  intro e he hne hneq
  rw [hcoeff] at hne
  exact hμm e (by rw [← hdeg]; exact he) (right_ne_zero_of_mul hne) hneq

end SkewRibbonPeriod
