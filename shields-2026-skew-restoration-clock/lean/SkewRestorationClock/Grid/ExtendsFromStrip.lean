/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsExtensionLong
import SkewRestorationClock.Grid.Calibration
import SkewRestorationClock.Strip.WordsStripBelow

/-!
# `ExtendsThrough` for the ratio of two composites over a legal mark

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`): "If the ratio in one read is gridded strictly before a large interval
`[ap, (a+l)p+w]`, it is gridded through that interval."

`Strip.lem_extension` is stated for the ratio of `ω ∘ A` against the strip form
`ω ∘ R₀ · l(z^p)`.  For the ratio `R = U_{ω ∘ A} / U_{ω ∘ B}` of two composites over the same mark,
where `ω ∘ B` has the strip shape `U_{ω ∘ R₀} · l_B(z^p)` below `n₀`, the two ratios agree below
`n₀`, and `extendsThrough_of_strip` shows that `R` satisfies `ExtendsThrough p w large` for every
predicate `large` whose intervals carry the data of `lem_extension` (the child profile and its
flags, the height one at the closing position) and end below `n₀`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Strip
  PowerSeries

/-- **`ExtendsThrough` from the strip shape of the trial.**  `A` is the outer of the mate, `B` that of
the trial, `R₀` a long row; `large a l` carries the child data of `lem_extension`. -/
theorem extendsThrough_of_strip {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hper : ω.period = p)
    (hf : 2 ≤ p) {A B R₀ : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hR : IsConnectedSkew R₀) {M N : ℕ} (hspA : span A = M) (hspR : span R₀ = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R₀ i = 0) {lT : LambdaField⟦X⟧}
    (hlT : constantCoeff lT = 1) {n₀ : ℕ}
    (sT : AgreeBelow n₀ (diagU (ω.compose B)) (diagU (ω.compose R₀) * gridExpand p lT))
    (large : ℕ → ℕ → Prop)
    (hlarge : ∀ a l, large a l → (a + l) * p + ω.width + 1 ≤ n₀ ∧ a + l < M ∧
      heightB A (a + l) = 1 ∧ ∃ (n : ℕ) (P : Profile n), Prof.span P = l ∧
        (∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1) ∧
        (∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1)) :
    ExtendsThrough p ω.width large (diagU (ω.compose A) * (diagU (ω.compose B))⁻¹) := by
  have hp0 : 0 < p := by omega
  have hB1 : constantCoeff (diagU (ω.compose B)) = 1 := constantCoeff_diagU _
  have hR1 : constantCoeff (diagU (ω.compose R₀)) = 1 := constantCoeff_diagU _
  have hg : constantCoeff (gridExpand p lT) = 1 := by
    have := coeff_gridExpand_mul_left hp0 lT 0
    simpa [coeff_zero_eq_constantCoeff_apply, hlT] using this
  have hden : constantCoeff (diagU (ω.compose R₀) * gridExpand p lT) = 1 := by
    rw [map_mul, hR1, hg, mul_one]
  intro a l hl ha hbelow
  obtain ⟨hn0, hal, hh, n, P, hspan, hY, hX⟩ := hlarge a l hl
  have hagree : AgreeBelow n₀ (diagU (ω.compose A) * (diagU (ω.compose B))⁻¹)
      (diagU (ω.compose A) * (diagU (ω.compose R₀) * gridExpand p lT)⁻¹) :=
    AgreeBelow.mul (AgreeBelow.refl _ _)
      (AgreeBelow.inv (by rw [hB1]; exact one_ne_zero) (by rw [hden]; exact one_ne_zero) sT)
  have hlow : a * p ≤ n₀ := by nlinarith
  have hbelow' := GriddedBelow.of_agree (hbelow) (AgreeBelow.mono hagree.symm hlow)
  have := lem_extension hω hper hf hA hR hspA hspR hMN ha hal hRrow hlT hh P hspan hY hX hbelow'
  exact GriddedBelow.of_agree this (AgreeBelow.mono hagree hn0)


/-- **`ExtendsThrough` for a mate and a trial that are composites over one legal mark, from
`lem:strip` on the trial.**  The strip shape of the trial is `Strip.lem_strip` for its outer `B` of
span `MT < N`; the large intervals of `large` end below `MT p`. -/
theorem extendsThrough_of_composites {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal)
    (hper : ω.period = p) (hf : 2 ≤ p) {A B R₀ : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hR : IsConnectedSkew R₀) {M MT N : ℕ} (hspA : span A = M)
    (hspB : span B = MT) (hspR : span R₀ = N) (hMN : M < N) (hTN : MT < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R₀ i = 0) (large : ℕ → ℕ → Prop)
    (hlarge : ∀ a l, large a l → (a + l) * p + ω.width + 1 ≤ MT * p ∧ a + l < M ∧
      heightB A (a + l) = 1 ∧ ∃ (n : ℕ) (P : Profile n), Prof.span P = l ∧
        (∀ j ≤ l, wordY P.cells j = 1 ↔ wordY A (a + j) = 1) ∧
        (∀ j ≤ l, wordX P.cells j = 1 ↔ wordX A (a + j) = 1)) :
    ExtendsThrough p ω.width large (diagU (ω.compose A) * (diagU (ω.compose B))⁻¹) := by
  obtain ⟨lT, -, -, hlT, -, sT, -, -⟩ := lem_strip hω hper hf hB hR hspB hspR hTN hRrow
  exact extendsThrough_of_strip hω hper hf hA hB hR hspA hspR hMN hRrow
    (by simpa using hlT) (n₀ := MT * p) (fun k hk => sT k hk) large hlarge

end SkewRestorationClock.Grid
