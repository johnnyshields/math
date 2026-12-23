/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinStripEndsComposite.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Windows.BordersWinOccGrid
import SkewRestorationClock.Windows.BordersWinStripEnds
import SkewRestorationClock.Strip.Turned
import SkewRestorationClock.Windows.BordersWinIdent

/-!
# The ends of a composite source below `p` are those of the row strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Every such source product is `U_E U_{E^*}` to this order by the extreme windows
of the composition."

* `diagU_coeff_eq_of_words`: two connected diagrams with the same words on `1, …, q` and height one
  at `q` (for the first) have the same coefficients of `U` through degree `q`
  (`Strip.diagU_eq_of_cut`).
* `diagU_compose_below_p`: `U_{ω ∘ A}` and `U_{ω ∘ R}` agree through degree `p - 1` for every pair
  of connected outers, since the words of a composite on `1, …, p - 1` are those of `ω.E`
  (`compose_first_words`) and the height at `p - 1` is that of the first outer position.
* `turnedU_compose_below_p`: the same for the turned inputs, by the half-turn.
* `Setting.stripEnds_of_composite`: if the source profile is a translate of `ω ∘ A` and every
  component of every occurrence of the source is a composite of `ω` (for instance, by
  `exists_composite_occ`), then every forward and every turned end of the source has the strip
  shape over any connected row `R` with `l = 1`: `Setting.StripEnds (ω ∘ R)`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Grid PowerSeries

/-- **The coefficients of `U_B` through degree `q` depend only on the words through `q`** (for
`q` a cut of the first diagram). -/
theorem diagU_coeff_eq_of_words {B₁ B₂ : Diagram} (h₁ : IsConnectedSkew B₁)
    (h₂ : IsConnectedSkew B₂) {q : ℕ} (hq₁ : q < span B₁) (hq₂ : q < span B₂)
    (hh : heightB B₁ q = 1)
    (hw : ∀ k, 1 ≤ k → k ≤ q → wordX B₁ k = wordX B₂ k ∧ wordY B₁ k = wordY B₂ k) :
    ∀ k, k ≤ q → coeff k (diagU B₁) = coeff k (diagU B₂) := by
  refine diagU_eq_of_cut h₁ hq₁ hh (v := diagU B₂) (coeff_zero_diagU B₂) ?_ ?_
  · intro k hk1 hkq hy
    have := diagSignal_eq_zero h₂ .Y hk1 (by omega) (by
      simp only [support]; rw [← (hw k hk1 hkq).2]; exact hy)
    simpa [diagSignal] using this
  · intro i hi hx
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [wordX_zero] at hx; exact absurd hx (by norm_num)
    · have := diagSignal_eq_zero h₂ .X hi1 (by omega) (by
        simp only [support]; rw [← (hw i hi1 hi).1, hx]; norm_num)
      simpa [diagSignal] using this

variable {ω : MarkedInner} {p : ℕ}

/-- **`U_{ω ∘ A}` through degree `p - 1` does not depend on the outer.** -/
theorem diagU_compose_below_p (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) :
    ∀ k, k < p → coeff k (diagU (ω.compose A)) = coeff k (diagU (ω.compose R)) := by
  intro k hk
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  have hspA := span_compose_nat hω hp hA
  have hspR := span_compose_nat hω hp hR
  have hpA := Words.span_pos hA
  have hpR := Words.span_pos hR
  have h1 : p ≤ span A * p := Nat.le_mul_of_pos_left p hpA
  have h2 : p ≤ span R * p := Nat.le_mul_of_pos_left p hpR
  have hheight : heightB (ω.compose A) (p - 1) = 1 := by
    have := heightB_compose_private hω hp hf hA (j := 0) hpA
    rw [zero_add, one_mul] at this
    rw [this]
    unfold heightB
    rw [wordHeight_zero, wordY_zero, wordX_zero]; norm_num
  have hw : ∀ r, 1 ≤ r → r ≤ p - 1 →
      wordX (ω.compose A) r = wordX (ω.compose R) r ∧
        wordY (ω.compose A) r = wordY (ω.compose R) r := by
    intro r hr1 hr2
    obtain ⟨a1, a2⟩ := compose_first_words hω hp hA hr1 (by omega)
    obtain ⟨b1, b2⟩ := compose_first_words hω hp hR hr1 (by omega)
    exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  exact diagU_coeff_eq_of_words hCA hCR (q := p - 1) (by omega) (by omega) hheight hw k (by omega)

/-- **The turned input of `ω ∘ A` through degree `p - 1` does not depend on the outer.** -/
theorem turnedU_compose_below_p (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) :
    ∀ k, k < p →
      coeff k (unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
        jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
        jtSeries) := by
  intro k hk
  have hωr : ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have key := diagU_compose_below_p hωr hpr hf (isConnectedSkew_rotate hA)
    (isConnectedSkew_rotate hR) k hk
  have hCA := hω.isConnectedSkew_compose hA
  have hCR := hω.isConnectedSkew_compose hR
  rw [MarkedInner.rotate_compose hA.2.1 ω, MarkedInner.rotate_compose hR.2.1 ω,
    diagU_rotate hCA, diagU_rotate hCR] at key
  exact key

section Profiles

variable {n : ℕ}

/-- The forward end of a profile that is a composite agrees through degree `p - 1` with `U_{ω ∘ R}`. -/
theorem forwardEnd_composite_below_p (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {Q : Profile n} {A R : Diagram} {v : ℤ × ℤ} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hcells : Q.cells = translate v (ω.compose A)) :
    ∀ k, k < p → coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      coeff k (diagU (ω.compose R)) := by
  intro k hk
  have hcp : cellProfile (ω.compose A) = ⟨n, Q⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcells)
  have := diagU_compose_below_p hω hp hf hA hR k hk
  unfold diagU at this
  rw [hcp] at this
  exact this

/-- The turned end of a profile that is a composite agrees through degree `p - 1` with that of
`ω ∘ R`. -/
theorem turnedEnd_composite_below_p (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {Q : Profile n} {A R : Diagram} {v : ℤ × ℤ} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hcells : Q.cells = translate v (ω.compose A)) :
    ∀ k, k < p → coeff k (unitU (Prof.span Q) (antiT (Prof.properPaddedInverse Q)) jtSeries) =
      coeff k (unitU (Prof.span (cellProfile (ω.compose R)).2) (antiT (bdL (ω.compose R)))
        jtSeries) := by
  intro k hk
  have hcp : cellProfile (ω.compose A) = ⟨n, Q⟩ :=
    cellProfile_of_eq_translate (eq_translate_symm hcells)
  rw [← turnedU_of_cellProfile hcp]
  exact turnedU_compose_below_p hω hp hf hA hR k hk

end Profiles

namespace Setting

variable {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The strip shape of the ends of a composite source** (`l = 1`): the source profile and every
component of every occurrence of the source are composites of `ω`. -/
theorem stripEnds_of_composite (S : Setting p w s f P₁ P₂) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A R : Diagram} {v : ℤ × ℤ} (hA : IsConnectedSkew A)
    (hR : IsConnectedSkew R) (hcells : P₁.cells = translate v (ω.compose A))
    (hocc : ∀ k (hk : k < S.O₁.r), ∃ (D : Diagram) (u : ℤ × ℤ), IsConnectedSkew D ∧
      (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ω.compose D)) :
    S.StripEnds (ω.compose R) := by
  have hp0 := S.hp
  refine ⟨hω.isConnectedSkew_compose hR, ?_⟩
  intro UL UR hUL hUR
  have h1 : coeff 0 (1 : LambdaField⟦X⟧) = 1 := by simp
  refine ⟨1, 1, h1, h1, ?_, ?_⟩
  · intro k hk
    rw [coeff_mul_gridExpand_below hp0 _ _ h1 hk]
    rcases hUL with rfl | ⟨j, hj, LY, CY, IY, hY, rfl⟩
    · exact forwardEnd_composite_below_p hω hp hf hA hR hcells k hk
    · obtain ⟨D, u, hD, hu⟩ := hocc j hj
      rw [(childBoard_unitU S.O₁ hj hY).1]
      exact forwardEnd_composite_below_p hω hp hf hD hR hu k hk
  · intro k hk
    rw [coeff_mul_gridExpand_below hp0 _ _ h1 hk]
    rcases hUR with rfl | ⟨j, hj, LY, CY, IY, hY, rfl⟩
    · exact turnedEnd_composite_below_p hω hp hf hA hR hcells k hk
    · obtain ⟨D, u, hD, hu⟩ := hocc j hj
      rw [(childBoard_unitU S.O₁ hj hY).2, Domino.unitU_rotate (compProfile (S.O₁.flags.comp j hj))]
      exact turnedEnd_composite_below_p hω hp hf hD hR hu k hk

/-- **`StripEnds` for a composite source with `LargeHeights`**: no hypothesis on the components. -/
theorem stripEnds_of_largeHeights (S : Setting p w s f P₁ P₂) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A R : Diagram} {v : ℤ × ℤ} {t : ℕ}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hcells : P₁.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p ω.width (Prof.span P₁)) (ht : 1 ≤ t)
    (hs : s = t * p + ω.width) : S.StripEnds (ω.compose R) :=
  S.stripEnds_of_composite hω hp hf hA hR hcells fun k hk => by
    obtain ⟨D, hD, -, u, hu⟩ := exists_composite_occ P₁ S.O₁ hω hp hf hA hcells hLH ht hs hk
    exact ⟨D, u, hD, hu⟩

end Setting

end SkewRestorationClock.Windows
