/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoarseTriangular.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.ChiTop
import SkewRestorationClock.Strip.ChiFormula
import SkewRestorationClock.Strip.RowOuter
import SkewRestorationClock.Ribbon.Letters

/-!
# The coarse letters of a row strip are triangular in the top letters

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): "In
particular a row of length `j` has monic `α_L c_j`, so `c_j` is triangular with nonzero leading
coefficient at `h_{jp+w}`."

For the row strip `ω ∘ R` of span `N` with `σ_s ≠ 0` and `c_i = σ_{ip+s}/σ_s`:
`coarse_letter_eq` writes `c_j = χ_j / α` for `1 ≤ j < N`, `χ_j = [z^{jp+w}] (H U_{ω ∘ row j})`, with
`α = χ_{S_1} / c_1` nonzero (`chi_formula` with `A` the row of length `j` and `l = 1`);
`coarse_deriv`: the letter derivation `∂_{h_{J p + w}}` kills `c_i`, `i < J`, and sends `c_J` to
`1 / α`.  So the family `c_1, …, c_{N-1}` satisfies the hypotheses of `algebraicIndepOn_of_triangular`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  PowerSeries

variable {ω : MarkedInner} {s t p : ℕ} {R : Diagram} {N : ℕ} {c : LambdaField⟦X⟧}

/-- **`c_j = χ_j / α`** for the row of length `j`: the data of `chi_formula` at `A = row j`, `l = 1`. -/
theorem coarse_letter_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {j : ℕ} (hj : 0 < j) (hjN : j < N) :
    coeff (j * p + ω.width) (jtSeries * diagU (ω.compose (rowOuter j hj))) =
      (coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c) * coeff j c := by
  have key := chi_formula hω hp hf hph (rowOuter_connected j hj) hR (span_rowOuter j hj) hspR hjN
    hRrow hσ hHc (l := 1) (c := c) (by simp)
    (fun i hi1 hi => by simp [coeff_one, show i ≠ 0 by omega])
    (fun i hi hx => by rw [wordX_rowOuter j hj i hi] at hx; exact absurd hx (by norm_num))
    (by simp [coeff_one, show j ≠ 0 by omega])
  rw [key.2.2, mul_one]

/-- **The derivative of `c_j`** by a derivation killing `h_i`, `i < j p + w`:
`α · D c_j = D h_{jp+w}`, with `α = χ_{S_1} / c_1 ≠ 0`. -/
theorem coarse_deriv (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {j : ℕ} (hj : 0 < j) (hjN : j < N) (D : DerOn LambdaField)
    (hD : ∀ i, i < j * p + ω.width → D (coeff i jtSeries) = 0) :
    (coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c) * D (coeff j c) =
      D (coeff (j * p + ω.width) jtSeries) ∧
    coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c ≠ 0 := by
  have hN1 : 1 < N := by omega
  have hp0 : 0 < p := by omega
  have key := chi_formula hω hp hf hph (rowOuter_connected j hj) hR (span_rowOuter j hj) hspR hjN
    hRrow hσ hHc (l := 1) (c := c) (by simp)
    (fun i hi1 hi => by simp [coeff_one, show i ≠ 0 by omega])
    (fun i hi hx => by rw [wordX_rowOuter j hj i hi] at hx; exact absurd hx (by norm_num))
    (by simp [coeff_one, show j ≠ 0 by omega])
  have hα : coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c ≠ 0 :=
    div_ne_zero key.2.1 key.1
  have hDα : D (coeff (p + ω.width) (jtSeries * diagU (ω.compose cell1)) / coeff 1 c) = 0 :=
    alpha_low hω hp hf hph hR hspR hN1 hRrow hσ hHc D
      (fun i hi => hD i (by nlinarith))
  refine ⟨?_, hα⟩
  have hspan : span (ω.compose (rowOuter j hj)) = j * p + ω.width := by
    rw [span_compose_nat hω hp (rowOuter_connected j hj), span_rowOuter]
  have h1 := deriv_chi_top (B := ω.compose (rowOuter j hj)) (hω.isConnectedSkew_compose
    (rowOuter_connected j hj)) D (by rw [hspan]; exact hD)
  rw [hspan] at h1
  rw [coarse_letter_eq hω hp hf hph hR hspR hRrow hσ hHc hj hjN, derOn_mul, hDα] at h1
  simpa using h1

end SkewRestorationClock.Strip
