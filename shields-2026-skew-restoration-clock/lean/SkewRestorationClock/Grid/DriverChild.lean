/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Grid.DriverFixes
import SkewRestorationClock.Strip.WordsStripBelow
import SkewRestorationClock.Cell.LowFree
import SkewRestorationClock.Strip.Formula

/-!
# The incident children are fixed by the lift `f°_{a,v}`

Formalizes `shields-2026-skew-restoration-clock.tex`, the proof of `lem:free-action` ("an incident child has strip
derivative by `eq:strip`") and `eq:lifts` (`f°_{a,v} = z^{ap} b_v / (𝓗 Γ_E)`).

`dchi_zero_of_lem_strip`: for a legal mark of period `p ≥ 2`, a row outer `R` of span `N`, any connected outer `A`
of span `M < N`, `a ≥ 1` and `b` of degree at most `w` with `b_w = 0`, every derivation `D` with `D 𝓗 = 𝓗 f°`
through degree `M p + w` kills `χ_{A ∘ L}`.  The strip formulas `hstrip`, `hstrip'` are not hypotheses: they are
the conclusion of `Strip.lem_strip` (the coframe input is derived there).
`driver_exists`: such a derivation exists (`exists_variation_free`), through every degree.
`dlog_terminal_of_lift`: `Grid.dlog_terminal_of_driver` with the hypothesis `D χ_{A∘L} = 0` discharged;
`dlog_terminal_of_chart_strip` also takes the strip data `l`, `c` from `Strip.lem_strip`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Cell PowerSeries

variable {ω : MarkedInner} {p : ℕ} {A R : Diagram} {M N : ℕ}

/-- **`D χ_{A ∘ L} = 0` for a derivation along `f°_{a,v}`.** -/
theorem dchi_zero_of_lem_strip (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (D : Ribbon.DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries *
      (X ^ (a * p) * b * (jtSeries * gammaPair (ω.compose R))⁻¹))) :
    D (coeff (M * p + ω.width) (jtSeries * diagU (ω.compose A))) = 0 := by
  obtain ⟨l, l', -, -, -, hstrip, hstrip', -⟩ := lem_strip hω hper hf hA hR hspA hspR hMN hRrow
  exact deriv_chi_lift hω hper hf hA hspA D ha hb hbw hstrip hstrip' hDH

/-- **A derivation along `f°_{a,v}` exists** (through any degree). -/
theorem driver_exists (R : Diagram) (a K : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ a) (b : LambdaField⟦X⟧) :
    ∃ D : Ribbon.DerOn LambdaField,
      (∀ n, n < K → coeff n (serD D jtSeries) = coeff n (jtSeries *
        (X ^ (a * p) * b * (jtSeries * gammaPair (ω.compose R))⁻¹))) := by
  obtain ⟨D, hD, -⟩ := exists_variation_free K p
    (X ^ (a * p) * b * (jtSeries * gammaPair (ω.compose R))⁻¹) (fun k hk => by
      rw [mul_assoc, coeff_X_pow_mul', if_neg]
      have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
      omega) hp
  exact ⟨D, hD⟩

/-- **The terminal logarithmic derivative along `f°_{a,v}`**: `dlog_terminal_of_driver` with the derivative of the
incident child's monic discharged by `dchi_zero_of_lem_strip` (no `D χ = 0` hypothesis). -/
theorem dlog_terminal_of_lift {s t : ℕ} {l c : LambdaField⟦X⟧} (hω : ω.IsLegal)
    (hper : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t) (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 → coeff j l = 0)
    (hlX : ∀ j, j < M → wordX A j = 1 → coeff j (c * l) = 0) (hlM : coeff M l = 0)
    (D : Ribbon.DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries *
      (X ^ (a * p) * b * (jtSeries * gammaPair (ω.compose R))⁻¹))) :
    ∀ n, n ≤ M * p + ω.width →
      coeff n ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
        coeff n ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
            serD D (diagU (ω.compose R) * gridExpand p l)) -
          (coeff M (c * l) / coeff 1 c) * coeff n
            (((X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))) *
              (diagU (ω.compose R) * gridExpand p l +
                PowerSeries.C (coeff M (c * l) / coeff 1 c) *
                  (X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))))⁻¹) *
              ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
                serD D (diagU (ω.compose R) * gridExpand p l))) := by
  have hp0 : 0 < p := by omega
  refine dlog_terminal_of_driver hω hper hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM D hDH
    (fun n hn => ?_) (dchi_zero_of_lem_strip hω hper hf hA hR hspA hspR hMN hRrow D ha hb hbw hDH)
  rw [mul_assoc, coeff_X_pow_mul', if_neg]
  have : p ≤ a * p := Nat.le_mul_of_pos_left p ha
  omega

/-- **The terminal logarithmic derivative of an incident child, from the hypotheses of `lem:strip` alone.**  For
a legal mark of period `p ≥ 2`, a row outer `R` of span `N`, a connected outer `A` of span `M < N`, `a ≥ 1`, `b` of
degree at most `w` with `b_w = 0` and a derivation `D` with `D 𝓗 = 𝓗 f°_{a,b}` through degree `M p + w`: with the strip
data `l`, `c` of `Strip.lem_strip`, the logarithmic derivative of the diagonal unit of `ω ∘ A` is that of the parent
strip, less the terminal correction (`dlog_terminal_of_driver`), through degree `M p + w`. -/
theorem dlog_terminal_of_chart_strip (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p)
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hspA : span A = M) (hspR : span R = N)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (D : Ribbon.DerOn LambdaField) {a : ℕ} (ha : 1 ≤ a) {b : LambdaField⟦X⟧}
    (hb : ∀ n, ω.width < n → coeff n b = 0) (hbw : coeff ω.width b = 0)
    (hDH : ∀ n, n ≤ M * p + ω.width → coeff n (serD D jtSeries) = coeff n (jtSeries *
      (X ^ (a * p) * b * (jtSeries * gammaPair (ω.compose R))⁻¹))) :
    ∃ l c : LambdaField⟦X⟧, ∀ n, n ≤ M * p + ω.width →
      coeff n ((diagU (ω.compose A))⁻¹ * serD D (diagU (ω.compose A))) =
        coeff n ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
            serD D (diagU (ω.compose R) * gridExpand p l)) -
          (coeff M (c * l) / coeff 1 c) * coeff n
            (((X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))) *
              (diagU (ω.compose R) * gridExpand p l +
                PowerSeries.C (coeff M (c * l) / coeff 1 c) *
                  (X ^ ((M - 1) * p) * (diagU (ω.compose cell1) - diagU (ω.compose R))))⁻¹) *
              ((diagU (ω.compose R) * gridExpand p l)⁻¹ *
                serD D (diagU (ω.compose R) * gridExpand p l))) := by
  obtain ⟨l, l', c, hl0, -, -, -, -, -, -, ⟨Lc, hLc, hl⟩, ⟨s, t, hph, hσ, hHc⟩⟩ :=
    lem_strip hω hper hf hA hR hspA hspR hMN hRrow
  have hsp : Prof.span (cellProfile A).2 = M := by
    rw [Domino.span_cellProfile hA, hspA]
  have hfl := unitU_flags (cellProfile A).2 hLc
  subst hl
  have hlY : ∀ j, 1 ≤ j → j < M → wordY A j = 0 →
      coeff j (unitU (Prof.span (cellProfile A).2) Lc c) = 0 := fun j h1 h2 hy =>
    hfl.2.1 j h1 (by rw [hsp]; omega) (by rw [← Domino.wordY_cellProfile hA]; exact hy)
  have hlX : ∀ j, j < M → wordX A j = 1 →
      coeff j (c * unitU (Prof.span (cellProfile A).2) Lc c) = 0 :=
    fun j hj hx => by
      have := hfl.2.2 j (by rw [hsp]; exact hj) (by rw [← Domino.wordX_cellProfile hA]; exact hx)
      simpa using this
  have hlM : coeff M (unitU (Prof.span (cellProfile A).2) Lc c) = 0 := by
    have hpos := Words.span_pos hA
    exact hfl.2.1 M (by rw [← hspA]; exact hpos) (by rw [hsp])
      (by rw [← Domino.wordY_cellProfile hA, ← hspA]; exact wordY_span hA)
  exact ⟨_, c, dlog_terminal_of_lift hω hper hf hph hA hR hspA hspR hMN hRrow hσ hHc hl0 hlY hlX hlM
    D ha hb hbw hDH⟩

end SkewRestorationClock.Grid
