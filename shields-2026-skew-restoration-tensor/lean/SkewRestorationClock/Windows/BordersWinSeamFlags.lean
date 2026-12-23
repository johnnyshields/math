/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSeamFlags.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinCornerFlags
import SkewRestorationClock.Windows.BordersWinOccComposite
import SkewRestorationClock.Strip.WordsGrid

/-!
# The flags at a window of a composite depend only on the mark and the outer bits at the port

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:ports`): the variable slots of the block `j` of `ω ∘ D` read the outer bits `(x_j, y_j)`.

`WindowFlags P a w`: `a` is a proper column of `P`, `a + w` is a proper row, no position of
`(a, a + w]` is a column and no position of `[a, a + w)` is a row (the hypothesis of
`corner_ne_zero_of_flags`).

`windowFlags_iff_words`: `WindowFlags P a w` is a statement about the words `X`, `Y` of `P.cells`
at the positions `a, …, a + w`.

`windowFlags_transfer`: for two composites `ω ∘ A₁`, `ω ∘ A₂` of one legal mark whose outers have
the same bits at the ports `j₁`, `j₂`, the profiles of the composites (up to translation) satisfy
`WindowFlags` at `j₁ p` and `j₂ p` together or not at all.

`corner_ne_zero_of_port_model`: if the model composite satisfies `WindowFlags` at its port and the
cuts at `j₁ p` and `j₁ p + w + 1` of the proper board of the first hold, the corner of the first at
the window `j₁ p` is nonzero.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words Matrix PowerSeries

/-- The flags of a profile at the window `[a, a + w]` that make the corner nonzero. -/
def WindowFlags {n : ℕ} (P : Profile n) (a w : ℕ) : Prop :=
  a ∈ profCols P ∧ (∀ k, 1 ≤ k → k ≤ w → a + k ∉ profCols P) ∧ a + w ∈ profRows P ∧
    ∀ k, k < w → a + k ∉ profRows P

/-- **`WindowFlags` is a statement about the words of the profile.** -/
theorem windowFlags_iff_words {n : ℕ} (P : Profile n) {a w : ℕ} (ha : 1 ≤ a)
    (haw : a + w < Prof.span P) :
    WindowFlags P a w ↔
      wordY P.cells a = 1 ∧ (∀ k, 1 ≤ k → k ≤ w → wordY P.cells (a + k) ≠ 1) ∧
        wordX P.cells (a + w) = 1 ∧ ∀ k, k < w → wordX P.cells (a + k) ≠ 1 := by
  unfold WindowFlags
  have hc : ∀ y, 1 ≤ y → (y ∈ profCols P ↔ wordY P.cells y = 1) :=
    fun y hy => Strip.mem_profCols_iff_word P hy
  have hr : ∀ y, 1 ≤ y → y < Prof.span P → (y ∈ profRows P ↔ wordX P.cells y = 1) :=
    fun y hy hy2 => Strip.mem_profRows_iff_word P hy hy2
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(hc a ha).1 h1, fun k hk1 hk2 h => h2 k hk1 hk2 ((hc _ (by omega)).2 h),
      (hr _ (by omega) haw).1 h3, fun k hk h => h4 k hk ((hr _ (by omega) (by omega)).2 h)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨(hc a ha).2 h1, fun k hk1 hk2 h => h2 k hk1 hk2 ((hc _ (by omega)).1 h),
      (hr _ (by omega) haw).2 h3, fun k hk h => h4 k hk ((hr _ (by omega) (by omega)).1 h)⟩

variable {ω : MarkedInner} {p : ℕ}

/-- **The words of a composite profile at the window of the port `j` read the outer bits.** -/
theorem profile_words_port {A₁ A₂ : Diagram} {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂)
    {v₁ v₂ : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) (h₁ : P₁.cells = translate v₁ (ω.compose A₁))
    (h₂ : P₂.cells = translate v₂ (ω.compose A₂)) {j₁ j₂ r : ℕ} (hj₁ : j₁ ≤ span A₁)
    (hj₂ : j₂ ≤ span A₂)
    (hport : wordX A₁ j₁ = wordX A₂ j₂ ∧ wordY A₁ j₁ = wordY A₂ j₂) (hr : r ≤ ω.width) :
    wordX P₁.cells (j₁ * p + r) = wordX P₂.cells (j₂ * p + r) ∧
      wordY P₁.cells (j₁ * p + r) = wordY P₂.cells (j₂ * p + r) := by
  have hC₁ := hω.isConnectedSkew_compose hA₁
  have hC₂ := hω.isConnectedSkew_compose hA₂
  have hs₁ := Strip.span_compose_nat hω hp hA₁
  have hs₂ := Strip.span_compose_nat hω hp hA₂
  have hw := Strip.width_lt_of_legal hω hp
  have m₁ := Nat.mul_le_mul_right p hj₁
  have m₂ := Nat.mul_le_mul_right p hj₂
  have hk₁ : j₁ * p + r ≤ span (ω.compose A₁) := by omega
  have hk₂ : j₂ * p + r ≤ span (ω.compose A₂) := by omega
  rw [h₁, h₂, Words.wordX_translate hC₁ v₁ hk₁, Words.wordY_translate hC₁ v₁ hk₁,
    Words.wordX_translate hC₂ v₂ hk₂, Words.wordY_translate hC₂ v₂ hk₂]
  exact composite_word_head_eq₂ hω hp hf hA₁ hA₂ hj₁ hj₂ hport hr

/-- The span of a composite profile. -/
theorem span_profile_composite {A : Diagram} {n : ℕ} (P : Profile n) {v : ℤ × ℤ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hA : IsConnectedSkew A) (h : P.cells = translate v (ω.compose A)) :
    Prof.span P = span A * p + ω.width := by
  have hs := Strip.span_compose_nat hω hp hA
  have : Prof.span P = span P.cells := (Prof.span_cells (P := P)).symm
  rw [this, h, SkewGluing.span_translate]
  exact hs

/-- **`WindowFlags` transfers between two composites of one mark with the same bits at the
ports.** -/
theorem windowFlags_transfer {A₁ A₂ : Diagram} {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂)
    {v₁ v₂ : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) (h₁ : P₁.cells = translate v₁ (ω.compose A₁))
    (h₂ : P₂.cells = translate v₂ (ω.compose A₂)) {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁)
    (hj₁M : j₁ < span A₁) (hj₂1 : 1 ≤ j₂) (hj₂M : j₂ < span A₂)
    (hport : wordX A₁ j₁ = wordX A₂ j₂ ∧ wordY A₁ j₁ = wordY A₂ j₂) :
    WindowFlags P₂ (j₂ * p) ω.width → WindowFlags P₁ (j₁ * p) ω.width := by
  have hw := Strip.width_lt_of_legal hω hp
  have s₁ := span_profile_composite P₁ hω hp hA₁ h₁
  have s₂ := span_profile_composite P₂ hω hp hA₂ h₂
  have m₁ : j₁ * p + p ≤ span A₁ * p := by
    have := Nat.mul_le_mul_right p (show j₁ + 1 ≤ span A₁ by omega)
    rwa [Nat.add_mul, one_mul] at this
  have m₂ : j₂ * p + p ≤ span A₂ * p := by
    have := Nat.mul_le_mul_right p (show j₂ + 1 ≤ span A₂ by omega)
    rwa [Nat.add_mul, one_mul] at this
  have p₁ : 1 ≤ j₁ * p := Nat.mul_pos hj₁1 (by omega)
  have p₂ : 1 ≤ j₂ * p := Nat.mul_pos hj₂1 (by omega)
  rw [windowFlags_iff_words P₁ p₁ (by omega), windowFlags_iff_words P₂ p₂ (by omega)]
  have W := fun r (hr : r ≤ ω.width) =>
    profile_words_port P₁ P₂ hω hp hf hA₁ hA₂ h₁ h₂ hj₁M.le hj₂M.le hport hr
  rintro ⟨a1, a2, a3, a4⟩
  refine ⟨?_, fun k hk1 hk2 => ?_, ?_, fun k hk => ?_⟩
  · have := (W 0 (by omega)).2; simp only [add_zero] at this; rw [this]; exact a1
  · rw [(W k (by omega)).2]; exact a2 k hk1 hk2
  · rw [(W ω.width le_rfl).1]; exact a3
  · rw [(W k (by omega)).1]; exact a4 k hk

/-- **The corner of a thin window from a model composite.**  If the composite `P₂` of the same mark
over an outer with the same bits at its port satisfies `WindowFlags`, and the proper board of `P₁`
has the cuts at `j₁ p` and `j₁ p + w + 1`, the corner of `P₁` at the window `j₁ p` is nonzero. -/
theorem corner_ne_zero_of_port_model {A₁ A₂ : Diagram} {n₁ n₂ : ℕ} (P₁ : Profile n₁)
    (P₂ : Profile n₂) {v₁ v₂ : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hA₁ : IsConnectedSkew A₁) (hA₂ : IsConnectedSkew A₂)
    (h₁ : P₁.cells = translate v₁ (ω.compose A₁)) (h₂ : P₂.cells = translate v₂ (ω.compose A₂))
    {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁) (hj₁M : j₁ < span A₁) (hj₂1 : 1 ≤ j₂) (hj₂M : j₂ < span A₂)
    (hport : wordX A₁ j₁ = wordX A₂ j₂ ∧ wordY A₁ j₁ = wordY A₂ j₂)
    (hmodel : WindowFlags P₂ (j₂ * p) ω.width)
    (c1 : IsCut (Prof.properPaddedInverse P₁) (j₁ * p))
    (c2 : IsCut (Prof.properPaddedInverse P₁) (j₁ * p + (ω.width + 1))) :
    blk (Prof.properPaddedInverse P₁) (j₁ * p) (j₁ * p) (ω.width + 1) 0 (Fin.last ω.width) ≠ 0 := by
  have hw := Strip.width_lt_of_legal hω hp
  have s₁ := span_profile_composite P₁ hω hp hA₁ h₁
  have m₁ : j₁ * p + p ≤ span A₁ * p := by
    have := Nat.mul_le_mul_right p (show j₁ + 1 ≤ span A₁ by omega)
    rwa [Nat.add_mul, one_mul] at this
  obtain ⟨f1, f2, f3, f4⟩ :=
    windowFlags_transfer P₁ P₂ hω hp hf hA₁ hA₂ h₁ h₂ hj₁1 hj₁M hj₂1 hj₂M hport hmodel
  exact corner_ne_zero_of_flags P₁ (by omega) c1 c2 f1 f2 f3 f4

/-- `InnerCut P a w`: the height of `P` is `1` at a position of `[a, a + w)`, so that the proper
board has a cut strictly inside the window. -/
def InnerCut {n : ℕ} (P : Profile n) (a w : ℕ) : Prop :=
  ∃ r, r < w ∧ heightB P.cells (a + r) = 1

/-- The height at `a + r` from the height at `a - 1` and the words on `[a, a + r]`. -/
theorem heightB_add_words (B : Diagram) {a : ℕ} (ha : 1 ≤ a) (r : ℕ) :
    heightB B (a + r) = heightB B (a - 1) +
      ∑ i ∈ Finset.range (r + 1), (wordY B (a + i) - wordX B (a + i)) := by
  induction r with
  | zero =>
    have : a = (a - 1) + 1 := by omega
    conv_lhs => rw [show a + 0 = (a - 1) + 1 by omega]
    rw [Strip.heightB_succ]; simp [show a - 1 + 1 = a by omega]
  | succ r ih =>
    rw [show a + (r + 1) = (a + r) + 1 by ring, Strip.heightB_succ, ih,
      Finset.sum_range_succ _ (r + 1)]
    rw [show a + r + 1 = a + (r + 1) by ring]
    ring

/-- **`InnerCut` transfers between two composites of one mark with the same port bits, both thin
at the port.** -/
theorem innerCut_transfer {A₁ A₂ : Diagram} {n₁ n₂ : ℕ} (P₁ : Profile n₁) (P₂ : Profile n₂)
    {v₁ v₂ : ℤ × ℤ} (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hA₁ : IsConnectedSkew A₁)
    (hA₂ : IsConnectedSkew A₂) (h₁ : P₁.cells = translate v₁ (ω.compose A₁))
    (h₂ : P₂.cells = translate v₂ (ω.compose A₂)) {j₁ j₂ : ℕ} (hj₁1 : 1 ≤ j₁)
    (hj₁M : j₁ < span A₁) (hj₂1 : 1 ≤ j₂) (hj₂M : j₂ < span A₂)
    (hport : wordX A₁ j₁ = wordX A₂ j₂ ∧ wordY A₁ j₁ = wordY A₂ j₂)
    (hH₁ : heightB P₁.cells (j₁ * p - 1) = 1) (hH₂ : heightB P₂.cells (j₂ * p - 1) = 1) :
    InnerCut P₂ (j₂ * p) ω.width → InnerCut P₁ (j₁ * p) ω.width := by
  have p₁ : 1 ≤ j₁ * p := Nat.mul_pos hj₁1 (by omega)
  have p₂ : 1 ≤ j₂ * p := Nat.mul_pos hj₂1 (by omega)
  rintro ⟨r, hr, hh⟩
  refine ⟨r, hr, ?_⟩
  rw [heightB_add_words _ p₂, hH₂] at hh
  rw [heightB_add_words _ p₁, hH₁]
  rw [← hh]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ ω.width := by have := Finset.mem_range.1 hi; omega
  have W := profile_words_port P₁ P₂ hω hp hf hA₁ hA₂ h₁ h₂ hj₁M.le hj₂M.le hport hi'
  rw [W.1, W.2]

/-- **An inner cut makes the corner vanish.** -/
theorem corner_eq_zero_of_innerCut {n : ℕ} (P : Profile (n + 1)) {a w : ℕ} (ha : 1 ≤ a)
    (haw : a + w ≤ Prof.span P) (h : InnerCut P a w) :
    blk (Prof.properPaddedInverse P) a a (w + 1) 0 (Fin.last w) = 0 := by
  obtain ⟨r, hr, hh⟩ := h
  have hc : IsCut (Prof.properPaddedInverse P) (a + r + 1) :=
    isCut_properPadded P (by omega) (by omega) (by simpa using hh)
  have := hc a (a + w) (by omega) (by omega)
  simp only [Operators.blk, Matrix.of_apply]
  simpa using this

end SkewRestorationClock.Windows
