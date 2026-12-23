/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsLayoutBridge.lean (private return on a chart source (privateReturnFinal_chart_source), N3 adapter)
import SkewRestorationClock.Strip.WordsExtendsThrough
import SkewRestorationClock.Grid.MixedTrialChildren
import SkewRestorationClock.Windows.BordersWinSeamFlags
import SkewRestorationClock.Windows.BordersWinBeta
import SkewRestorationClock.Grid.TrialMixedK
import SkewRestorationClock.Grid.HeadHeights

/-!
# The coarse children of a mate composite: the flags of the outer from the words of the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:extension`) and «Whole components and the two end windows» (`lem:windows`).

`outer_flags_of_window`: if the composites `ω ∘ A` and `ω ∘ D` (same mark) have the same words on
`[a p, (a + l) p + w]` against `[0, l p + w]`, then the outer words agree, `x_{a+j} = x_j`,
`y_{a+j} = y_j` for `j ≤ l`: the variable slots `j p + s`, `j p + t` of the block `j` read the outer
bits (`eq:ports`, `Words.compose_ports_words`), and the table determines `(x, y)` from the words.

`hlarge_of_childSettings`: the coarse children of a mate `P₂`, a translate of `ω ∘ A`, given by the
`ChildSetting`s `(D i, a i)` (the occurrence of the prime of the composite of `D i` at the grid
position `a i`, whose cell is a translate of `ω ∘ D i`), satisfy the layout hypothesis of
`extendsThrough_of_trial`: `0 < a i`, `a i + span (D i) < span A`,
`heightB A (a i + span (D i)) = 1`, and the profile of `D i` has the flags of `A` on
`[a i, a i + span (D i)]`.  `extendsThrough_of_childSettings` assembles `Grid.ExtendsThrough` for
`trialLarge r a D`; `extendsThrough_free_heads` is the free-head clause.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators SkewRestorationClock.Grid
  SkewRestorationClock.Probes SkewRestorationClock.Windows PowerSeries

theorem outer_flags_of_window {ω : MarkedInner} {p s t : ℕ} (hω : ω.IsLegal) (hper : ω.period = p)
    (hph : ω.HasPhases s t) {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    {a l : ℕ} (hspD : span D = l) (hal : a + l ≤ span A)
    (hw : ∀ j ≤ l * p + ω.width, wordX (ω.compose A) (a * p + j) = wordX (ω.compose D) j ∧
      wordY (ω.compose A) (a * p + j) = wordY (ω.compose D) j) :
    ∀ j ≤ l, wordX A (a + j) = wordX D j ∧ wordY A (a + j) = wordY D j := by
  intro j hj
  obtain ⟨hs, ht, -⟩ := phases_le hω hph
  have eA := compose_ports_words hω hper hph hA (j := a + j) (by omega)
  have eD := compose_ports_words hω hper hph hD (j := j) (by omega)
  have hs' : j * p + s ≤ l * p + ω.width := by
    have : j * p ≤ l * p := Nat.mul_le_mul_right p hj
    omega
  have ht' : j * p + t ≤ l * p + ω.width := by
    have : j * p ≤ l * p := Nat.mul_le_mul_right p hj
    omega
  have e1 : (a + j) * p + s = a * p + (j * p + s) := by ring
  have e2 : (a + j) * p + t = a * p + (j * p + t) := by ring
  have hws := hw _ hs'
  have hwt := hw _ ht'
  unfold PortEquations at eA eD
  rw [e1, e2] at eA
  rcases hc : ω.case <;> rw [hc] at eA eD <;> simp only at eA eD
  · exact ⟨by have := hws.1; omega, by have := hwt.2; omega⟩
  · exact ⟨by have := hws.2; omega, by have := hwt.1; omega⟩
  · exact ⟨by have := hws.1; omega, by have := hwt.1; omega⟩
  · exact ⟨by have := hws.2; omega, by have := hwt.2; omega⟩

/-- **One coarse child.**  The mate `P₂` is a translate of `ω ∘ A`; `ChildSetting P₂ ω p D a` says
an occurrence of a prime of span `s = span D * p + w` opens at `a p` with cell a translate of
`ω ∘ D`. -/
theorem hlarge_of_childSetting {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A D : Diagram}
    (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) (hv : ∃ v, ω.compose A = translate v P₂.cells)
    {a : ℕ} (h : ChildSetting P₂ ω p D a) :
    0 < a ∧ a + span D < span A ∧ heightB A (a + span D) = 1 ∧
      ∃ (n : ℕ) (P : Profile n), Prof.span P = span D ∧
        (∀ j ≤ span D, wordY P.cells j = 1 ↔ wordY A (a + j) = 1) ∧
        (∀ j ≤ span D, wordX P.cells j = 1 ↔ wordX A (a + j) = 1) := by
  have h' := h
  obtain ⟨n₁, s, f, P₁, S, k, u, hk, ha, hcell, hs⟩ := h
  obtain ⟨v, hv'⟩ := hv
  have hcells : P₂.cells = translate (-v) (ω.compose A) := eq_translate_symm hv'
  have hc := S.O₂.flags.comp k hk
  have he := S.O₂.e_eq k hk
  have hcomp : SkewRestorationClock.Ribbon.IsPosComp (profRows P₂, profCols P₂) (a * p)
      ((a + span D) * p + ω.width) := by
    have e : (a + span D) * p = a * p + span D * p := by ring
    have := hc
    rw [he, ha] at this
    rwa [e, add_assoc, hs]
  have hspan := span_profile_composite P₂ hω hper hA hcells
  have hdpos : 0 < a * p := cols_pos P₂ (posComp_a hcomp).1
  have hbs : (a + span D) * p + ω.width < Prof.span P₂ := rows_lt_span P₂ (posComp_b hcomp).1
  have ha1 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at hdpos
    · exact ha
  have haA : a + span D < span A := by
    rw [hspan] at hbs
    have : (a + span D) * p < span A * p := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hexp : (a + span D) * p = a * p + span D * p := by ring
  have hwin : ∀ j ≤ span D * p + ω.width, wordX (ω.compose A) (a * p + j) =
      wordX (ω.compose D) j ∧ wordY (ω.compose A) (a * p + j) = wordY (ω.compose D) j := by
    intro j hj
    have hm := hmate_of_childSetting hω hper hD h' hj
    have hle : a * p + j ≤ Prof.span P₂ := by omega
    have hc2 := word_cells_of_translate ⟨v, hv'⟩ hle
    exact ⟨hc2.1.symm.trans hm.1, hc2.2.symm.trans hm.2⟩
  have hflags := outer_flags_of_window hω hper hph hA hD rfl haA.le hwin
  have hP : Prof.span (cellProfile D).2 = span D := by rw [Domino.span_cellProfile hD]
  refine ⟨ha1, haA, ?_, _, (cellProfile D).2, hP, ?_, ?_⟩
  · have hh := (heights_of_isPosComp P₂ ⟨v, hv'⟩ (by omega) hbs hcomp).2.2
    rw [← heightB_compose_head hω hper hf hA haA]
    exact hh
  · intro j hj
    rw [← Domino.wordY_cellProfile hD, ← (hflags j hj).2]
  · intro j hj
    rw [← Domino.wordX_cellProfile hD, ← (hflags j hj).1]

/-- **`ExtendsThrough` of the forward ratio for the coarse children of a mate composite.**  The mate
`P₂` is a translate of `ω ∘ A`, the trial `ω ∘ T` has the same outer span `M < N` as `A`, and the
large intervals are the coarse children `(a i, span (D i))`, each with a `ChildSetting`. -/
theorem extendsThrough_of_childSettings {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A R T : Diagram} {M N : ℕ}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hT : IsConnectedSkew T)
    (hspA : span A = M) (hspR : span R = N) (hspT : span T = M) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hD : ∀ i, i < r → IsConnectedSkew (D i))
    (hch : ∀ i, i < r → ChildSetting P₂ ω p (D i) (a i)) :
    ExtendsThrough p ω.width (trialLarge r a D)
      (diagU (ω.compose A) * (diagU (ω.compose T))⁻¹) := by
  refine extendsThrough_of_trial hω hper hf hA hR hT hspA hspR hspT hMN hRrow _ ?_
  rintro a' l ⟨i, hi, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hlarge_of_childSetting hω hper hf hA (hD i hi) hv (hch i hi)
  exact ⟨h1, by rw [hspA] at h2; exact h2, h3, Or.inl h4⟩

/-- **`ExtendsThrough` across the free neutral heads of the outer** (the second sentence of
`lem:extension`): the heads `a` with `0 < a < M`, a cut (`heightB A a = 1`) and equal outer bits
(`wordY A a = 1 ↔ wordX A a = 1`, the paper's "one of the neutral choices through `K`"). -/
theorem extendsThrough_free_heads {ω : MarkedInner} {p : ℕ} (hω : ω.IsLegal) (hper : ω.period = p)
    (hf : 2 ≤ p) {A R T : Diagram} {M N : ℕ} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hT : IsConnectedSkew T) (hspA : span A = M) (hspR : span R = N) (hspT : span T = M)
    (hMN : M < N) (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ExtendsThrough p ω.width (fun a l => l = 0 ∧ 0 < a ∧ a < M ∧ heightB A a = 1 ∧
      (wordY A a = 1 ↔ wordX A a = 1)) (diagU (ω.compose A) * (diagU (ω.compose T))⁻¹) := by
  refine extendsThrough_of_trial hω hper hf hA hR hT hspA hspR hspT hMN hRrow _ ?_
  rintro a l ⟨rfl, h0, hM, hh, hn⟩
  exact ⟨h0, by omega, by simpa using hh, Or.inr ⟨rfl, hn⟩⟩

/-- **Instance**: the forward `ExtendsThrough` at the `p = 3` pair obtained from the `ChildSetting`
`p3_childSetting` and not from a kernel check of the flags. -/
theorem p3_extendsThrough_of_childSetting :
    ExtendsThrough 3 1 (trialLarge 1 p3A (fun _ => cellD))
      (trialRatio p3Mate (markP3W1.compose p3TrialOuter)) := by
  have eF : unitU (Prof.span p3Mate) (Prof.properPaddedInverse p3Mate) jtSeries =
      diagU (markP3W1.compose matP3A) :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2) (Prof.properPaddedInverse c.2)
      jtSeries) p3Mate_cellProfile).symm
  unfold trialRatio
  rw [eF]
  have := extendsThrough_of_childSettings (ω := markP3W1) (p := 3) (r := 1) (A := matP3A)
    (R := skewOf [8] []) (T := p3TrialOuter) (M := 7) (N := 8) markP3W1_legal markP3W1_period
    (by norm_num) outers_connected.2.2.2.1 p3w1_row_words.1 (trialOuter_connected p3Layout)
    outers_span.2.2.2.1 (by decide +kernel) (trialOuter_span p3Layout) (by norm_num)
    (by decide +kernel) p3Mate_hv (fun _ _ => cellD_connected) (fun _ _ => p3_childSetting)
  rw [markP3W1_width] at this
  exact this

/-- **The layout of one coarse child `D` at the grid position `a` of the outer `A`**: both ends are
cuts of `A` (`heightB A (a - 1) = 1`, `heightB A (a + span D) = 1`) and the outer words of `A` on
`[a, a + span D]` are those of `D`. -/
def ChildLayout (A D : Diagram) (a : ℕ) : Prop :=
  0 < a ∧ a + span D < span A ∧ heightB A (a - 1) = 1 ∧ heightB A (a + span D) = 1 ∧
    ∀ j ≤ span D, wordX A (a + j) = wordX D j ∧ wordY A (a + j) = wordY D j

/-- **`ChildData` of the mate gives the layout of the child in the outer.**  `ChildData` is the
words of the mate on the interval and the positive component; it holds under `ChildSetting` and under
`ChildSettingK` (a child whose chart has another mark of the same inner, reading as `ω` on `D`). -/
theorem childLayout_of_childData {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A D : Diagram} (hA : IsConnectedSkew A)
    (hD : IsConnectedSkew D) (hv : ∃ v, ω.compose A = translate v P₂.cells) {a : ℕ}
    (h : ChildData P₂ ω p D a) : ChildLayout A D a := by
  obtain ⟨hmate, hcomp⟩ := h
  obtain ⟨v, hv'⟩ := hv
  have hcells : P₂.cells = translate (-v) (ω.compose A) := eq_translate_symm hv'
  have hspan := span_profile_composite P₂ hω hper hA hcells
  have hdpos : 0 < a * p := cols_pos P₂ (posComp_a hcomp).1
  have hbs : (a + span D) * p + ω.width < Prof.span P₂ := rows_lt_span P₂ (posComp_b hcomp).1
  have ha1 : 0 < a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp at hdpos
    · exact ha
  have haA : a + span D < span A := by
    rw [hspan] at hbs
    have : (a + span D) * p < span A * p := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  obtain ⟨s0, t0, hph⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨s', rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t', rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hexp : (a + span D) * p = a * p + span D * p := by ring
  have hwin : ∀ j ≤ span D * p + ω.width, wordX (ω.compose A) (a * p + j) =
      wordX (ω.compose D) j ∧ wordY (ω.compose A) (a * p + j) = wordY (ω.compose D) j := by
    intro j hj
    have hm := hmate j hj
    have hle : a * p + j ≤ Prof.span P₂ := by omega
    have hc2 := word_cells_of_translate ⟨v, hv'⟩ hle
    exact ⟨hc2.1.symm.trans hm.1, hc2.2.symm.trans hm.2⟩
  have hhs := heights_of_isPosComp P₂ ⟨v, hv'⟩ (by omega) hbs hcomp
  refine ⟨ha1, haA, ?_, ?_, outer_flags_of_window hω hper hph hA hD rfl haA.le hwin⟩
  · obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    have e := heightB_compose_private hω hper hf hA (j := a') (by omega)
    have h1 := hhs.1
    rw [show a' + 1 - 1 = a' by omega, ← e]
    simpa using h1
  · rw [← heightB_compose_head hω hper hf hA haA]
    exact hhs.2.2

/-- **The whole-child clause of `hlarge` from a layout** (forward read). -/
theorem hlarge_fwd_of_layout {A D : Diagram} {a : ℕ} (hD : IsConnectedSkew D)
    (h : ChildLayout A D a) :
    0 < a ∧ a + span D < span A ∧ heightB A (a + span D) = 1 ∧
      ∃ (n : ℕ) (P : Profile n), Prof.span P = span D ∧
        (∀ j ≤ span D, wordY P.cells j = 1 ↔ wordY A (a + j) = 1) ∧
        (∀ j ≤ span D, wordX P.cells j = 1 ↔ wordX A (a + j) = 1) := by
  obtain ⟨ha, haM, -, h1, hw⟩ := h
  refine ⟨ha, haM, h1, _, (cellProfile D).2, by rw [Domino.span_cellProfile hD], ?_, ?_⟩
  · intro j hj
    rw [← Domino.wordY_cellProfile hD, (hw j hj).2]
  · intro j hj
    rw [← Domino.wordX_cellProfile hD, (hw j hj).1]

/-- **The whole-child clause of `hlarge` for the turned read**: the child of the half-turned outer
`rotate A` at the reflected position `span A - a - span D` is `rotate D`; the start cut of the child
becomes its end cut. -/
theorem hlarge_rot_of_layout {A D : Diagram} {a : ℕ} (hA : IsConnectedSkew A)
    (hD : IsConnectedSkew D) (h : ChildLayout A D a) :
    0 < span A - a - span D ∧ (span A - a - span D) + span D < span (rotate A) ∧
      heightB (rotate A) ((span A - a - span D) + span D) = 1 ∧
      ∃ (n : ℕ) (P : Profile n), Prof.span P = span D ∧
        (∀ j ≤ span D, wordY P.cells j = 1 ↔
          wordY (rotate A) ((span A - a - span D) + j) = 1) ∧
        (∀ j ≤ span D, wordX P.cells j = 1 ↔
          wordX (rotate A) ((span A - a - span D) + j) = 1) := by
  obtain ⟨ha, haM, h0, h1, hw⟩ := h
  have hsA : span (rotate A) = span A := span_rotate
  have hsD : span (rotate D) = span D := span_rotate
  refine ⟨by omega, by rw [hsA]; omega, ?_, _, (cellProfile (rotate D)).2, ?_, ?_, ?_⟩
  · have := heightB_rotate_eq hA (k := span A - a) (by omega)
    rw [show span A - a - span D + span D = span A - a by omega, this,
      show span A - 1 - (span A - a) = a - 1 by omega]
    exact h0
  · rw [Domino.span_cellProfile (isConnectedSkew_rotate hD), hsD]
  · intro j hj
    rw [← Domino.wordY_cellProfile (isConnectedSkew_rotate hD), wordY_rotate hD (by omega),
      wordY_rotate hA (by omega),
      show span A - (span A - a - span D + j) = a + (span D - j) by omega,
      (hw (span D - j) (by omega)).1]
  · intro j hj
    rw [← Domino.wordX_cellProfile (isConnectedSkew_rotate hD), wordX_rotate hD (by omega),
      wordX_rotate hA (by omega),
      show span A - (span A - a - span D + j) = a + (span D - j) by omega,
      (hw (span D - j) (by omega)).2]

/-- **`ExtendsThrough` of the forward ratio from the `ChildData` of the children.** -/
theorem extendsThrough_of_childData {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A R T : Diagram} {M N : ℕ}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hT : IsConnectedSkew T)
    (hspA : span A = M) (hspR : span R = N) (hspT : span T = M) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hD : ∀ i, i < r → IsConnectedSkew (D i))
    (hch : ∀ i, i < r → ChildData P₂ ω p (D i) (a i)) :
    ExtendsThrough p ω.width (trialLarge r a D)
      (diagU (ω.compose A) * (diagU (ω.compose T))⁻¹) := by
  refine extendsThrough_of_trial hω hper hf hA hR hT hspA hspR hspT hMN hRrow _ ?_
  rintro a' l ⟨i, hi, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := hlarge_fwd_of_layout (hD i hi)
    (childLayout_of_childData hω hper hf hA (hD i hi) hv (hch i hi))
  exact ⟨h1, by rw [hspA] at h2; exact h2, h3, Or.inl h4⟩

/-- **`ExtendsThrough` of the turned ratio from the `ChildData` of the children**, at the reflected
large intervals `trialLargeRefl r M a D`. -/
theorem extendsThrough_rot_of_childData {n₂ : ℕ} {P₂ : Profile n₂} {ω : MarkedInner} {p r : ℕ}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf : 2 ≤ p) {A R T : Diagram} {M N : ℕ}
    (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) (hT : IsConnectedSkew T)
    (hspA : span A = M) (hspR : span R = N) (hspT : span T = M) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) {a : ℕ → ℕ} {D : ℕ → Diagram}
    (hD : ∀ i, i < r → IsConnectedSkew (D i))
    (hch : ∀ i, i < r → ChildData P₂ ω p (D i) (a i)) :
    ExtendsThrough p ω.width (trialLargeRefl r M a D)
      (diagU (ω.rotate.compose (rotate A)) * (diagU (ω.rotate.compose (rotate T)))⁻¹) := by
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hper
  have := extendsThrough_of_trial hωr hpr hf (isConnectedSkew_rotate hA) (isConnectedSkew_rotate hR)
    (isConnectedSkew_rotate hT) (M := M) (N := N) (by rw [span_rotate]; exact hspA)
    (by rw [span_rotate]; exact hspR) (by rw [span_rotate]; exact hspT) hMN
    (wordY_rotate_row hR hspR hRrow) (trialLargeRefl r M a D) (by
      rintro a' l ⟨hle, i, hi, e1, rfl⟩
      have hL := childLayout_of_childData hω hper hf hA (hD i hi) hv (hch i hi)
      obtain ⟨h1, h2, h3, h4⟩ := hlarge_rot_of_layout hA (hD i hi) hL
      have e : a' = span A - a i - span (D i) := by
        have := hL.2.1
        omega
      subst e
      exact ⟨h1, by rw [hspA] at h2 ⊢; simpa [span_rotate, hspA] using h2, h3, Or.inl h4⟩)
  rw [MarkedInner.width_rotate] at this
  exact this

/-- **The turned `ExtendsThrough` at the `p = 3` pair** from `p3_childSetting`: the reflected large
intervals `p3Large'`, the turned ratio `trialRatio'`. -/
theorem p3_extendsThrough_rot_of_childSetting :
    ExtendsThrough 3 1 p3Large' (trialRatio' p3Mate (markP3W1.compose p3TrialOuter)) := by
  have eG : unitU (Prof.span p3Mate) (antiT (Prof.properPaddedInverse p3Mate)) jtSeries =
      unitU (Prof.span (cellProfile (markP3W1.compose matP3A)).2)
        (antiT (bdL (markP3W1.compose matP3A))) jtSeries :=
    (congrArg (fun c : (Σ n, Profile n) => unitU (Prof.span c.2)
      (antiT (Prof.properPaddedInverse c.2)) jtSeries) p3Mate_cellProfile).symm
  unfold trialRatio'
  rw [eG, ← diagU_rotate_compose_gen markP3W1_legal outers_connected.2.2.2.1,
    ← diagU_rotate_compose_gen markP3W1_legal (trialOuter_connected p3Layout)]
  have := extendsThrough_rot_of_childData (ω := markP3W1) (p := 3) (r := 1) (A := matP3A)
    (R := skewOf [8] []) (T := p3TrialOuter) (M := 7) (N := 8) markP3W1_legal markP3W1_period
    (by norm_num) outers_connected.2.2.2.1 p3w1_row_words.1 (trialOuter_connected p3Layout)
    outers_span.2.2.2.1 (by decide +kernel) (trialOuter_span p3Layout) (by norm_num)
    (by decide +kernel) p3Mate_hv (fun _ _ => cellD_connected)
    (fun _ _ => childData_of_childSetting markP3W1_legal markP3W1_period cellD_connected
      p3_childSetting)
  rw [markP3W1_width] at this
  exact this

end SkewRestorationClock.Strip
