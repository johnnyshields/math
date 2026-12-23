/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinOccComposite.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinWindowsWords
import SkewRestorationClock.Windows.BordersWinCompositePeriod
import SkewRestorationClock.Windows.BordersWinPhase
import SkewRestorationClock.Windows.BordersWinWordsCell

/-!
# An occurrence of a composite mate is a composite of a restricted outer

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the cell components of a composite mate `ω ∘ A` are again composites of the same
marked inner.

* `composite_word_head_eq₂`: the words of `ω ∘ A₁` at `j₁ p + r` and of `ω ∘ A₂` at `j₂ p + r`,
  `r ≤ width`, agree when the outer bits at `j₁` and `j₂` do (two outers).
* `composite_words_window`: if `D` has the outer words of `A` on `[a, a + l]` shifted to `[0, l]`,
  the words of `ω ∘ D` at `k < l p + width` are those of `ω ∘ A` at `a p + k`.
* `closedWord_shift`: the shifted outer words of `A` form a closed word of span `l` exactly when
  the bits at `a` and `a + l` are the caps and the height of `A` stays above its level before `a`
  on `[a, a + l - 1]` and returns to it at `a + l`.  `exists_restriction` then gives a connected
  skew `D` with these words.
* `Setting.cellOf_eq_translate_composite`: for a `Setting` whose mate is a translate of `ω ∘ A`,
  an occurrence starting at `a p` of span `l p + width` is a translate of `ω ∘ D`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {ω : MarkedInner} {p : ℕ}

/-- **The head phases of two composites agree when the outer bits do.** -/
theorem composite_word_head_eq₂ {A₁ A₂ : Diagram} {j₁ j₂ r : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) (hA₁ : IsConnectedSkew A₁) (hA₂ : IsConnectedSkew A₂)
    (hj₁ : j₁ ≤ span A₁) (hj₂ : j₂ ≤ span A₂)
    (hport : wordX A₁ j₁ = wordX A₂ j₂ ∧ wordY A₁ j₁ = wordY A₂ j₂) (hr : r ≤ ω.width) :
    wordX (ω.compose A₁) (j₁ * p + r) = wordX (ω.compose A₂) (j₂ * p + r) ∧
      wordY (ω.compose A₁) (j₁ * p + r) = wordY (ω.compose A₂) (j₂ * p + r) := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have hw := width_lt_of_legal hω hp
  have hrep1 := compose_head_rep hω hp hf hph hA₁ hj₁ r hr
  have hrep2 := compose_head_rep hω hp hf hph hA₂ hj₂ r hr
  have P1 := compose_ports_words hω hp hph hA₁ (j := j₁) hj₁
  have P2 := compose_ports_words hω hp hph hA₂ (j := j₂) hj₂
  rw [hport.1, hport.2] at P1
  have hlow : wordX (ω.compose A₁) r = wordX (ω.compose A₂) r ∧
      wordY (ω.compose A₁) r = wordY (ω.compose A₂) r := by
    rcases Nat.eq_zero_or_pos r with rfl | hr1
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · obtain ⟨a1, a2⟩ := compose_first_words hω hp hA₁ hr1 (by omega)
      obtain ⟨b1, b2⟩ := compose_first_words hω hp hA₂ hr1 (by omega)
      exact ⟨a1.trans b1.symm, a2.trans b2.symm⟩
  constructor
  · by_cases hs : r ∈ rowSlots ω.case s t
    · cases hc : ω.case <;> rw [hc] at hs P1 P2 <;> simp only [PortEquations] at P1 P2 <;>
        simp only [rowSlots, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty] at hs
      · subst hs; rw [P1.1, P2.1]
      · subst hs; rw [P1.1, P2.1]
      · rcases hs with rfl | rfl
        · rw [P1.1, P2.1]
        · rw [P1.2, P2.2]
    · rw [hrep1.1 hs, hrep2.1 hs]; exact hlow.1
  · by_cases hs : r ∈ colSlots ω.case s t
    · cases hc : ω.case <;> rw [hc] at hs P1 P2 <;> simp only [PortEquations] at P1 P2 <;>
        simp only [colSlots, Finset.mem_singleton, Finset.mem_insert, Finset.notMem_empty] at hs
      · subst hs; rw [P1.2, P2.2]
      · subst hs; rw [P1.2, P2.2]
      · rcases hs with rfl | rfl
        · rw [P1.1, P2.1]
        · rw [P1.2, P2.2]
    · rw [hrep1.2 hs, hrep2.2 hs]; exact hlow.2

/-- **The words of `ω ∘ D` are those of the window of `ω ∘ A`.**  `D` carries the outer bits of
`A` on `[a, a + l]` at `[0, l]`; then for `k < l p + width` the words of `ω ∘ D` at `k` are those
of `ω ∘ A` at `a p + k`. -/
theorem composite_words_window (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A D : Diagram} (hA : IsConnectedSkew A) (hD : IsConnectedSkew D) {a l : ℕ}
    (hal : a + l ≤ span A) (hl : span D = l)
    (hport : ∀ j, j ≤ l → wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    {k : ℕ} (hk : k < l * p + ω.width) :
    wordX (ω.compose D) k = wordX (ω.compose A) (a * p + k) ∧
      wordY (ω.compose D) k = wordY (ω.compose A) (a * p + k) := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  subst hl
  have hw := width_lt_of_legal hω hp
  have hspD := span_compose_nat hω hp hD
  have hspA := span_compose_nat hω hp hA
  obtain ⟨j, r, hr, rfl⟩ : ∃ j r, r < p ∧ k = j * p + r :=
    ⟨k / p, k % p, Nat.mod_lt _ (by omega), (Nat.div_add_mod' k p).symm⟩
  have e : a * p + (j * p + r) = (a + j) * p + r := by ring
  rw [e]
  rcases Nat.lt_or_ge ω.width r with hrw | hrw
  · -- private phase
    have hjl : j < span D := by
      by_contra hc
      have := Nat.mul_le_mul_right p (not_lt.1 hc)
      omega
    have h1 : (a + j + 1) * p ≤ span A * p := Nat.mul_le_mul_right p (by omega)
    have h1' : (a + j + 1) * p = (a + j) * p + p := by ring
    have c1 := compose_private_const hω hp hf hph hD hrw hr (j := j) (by omega)
    have c2 := compose_private_const hω hp hf hph hA hrw hr (j := a + j) (by omega)
    obtain ⟨d1, d2⟩ := compose_first_words hω hp hD (r := r) (by omega) hr
    obtain ⟨f1, f2⟩ := compose_first_words hω hp hA (r := r) (by omega) hr
    exact ⟨c1.1.trans ((d1.trans f1.symm).trans c2.1.symm),
      c1.2.trans ((d2.trans f2.symm).trans c2.2.symm)⟩
  · have hjl : j ≤ span D := by
      by_contra hc
      have := Nat.mul_le_mul_right p (show span D + 1 ≤ j by omega)
      have h3 : (span D + 1) * p = span D * p + p := by ring
      omega
    exact composite_word_head_eq₂ hω hp hf hD hA (by omega) (by omega) (by simpa using hport j hjl) hrw

section Closed

/-- The shifted outer words: the height at `k` is the height of `A` at `a + k` less the height
before `a`. -/
theorem wordHeight_shift (X Y : ℕ → ℤ) (a k : ℕ) :
    wordHeight (fun j => X (a + j)) (fun j => Y (a + j)) k =
      wordHeight X Y (a + k) - ∑ i ∈ Finset.range a, (Y i - X i) := by
  unfold wordHeight
  rw [show a + k + 1 = a + (k + 1) by ring, Finset.sum_range_add (fun i => Y i - X i) a (k + 1)]
  ring

/-- **The shifted outer words form a closed word** when the bits at `a` and `a + l` are the caps
and the height of `A` stays above its level before `a` on `[a, a + l - 1]` and returns to it at
`a + l`. -/
theorem closedWord_shift {A : Diagram} (hA : IsConnectedSkew A) {a l : ℕ} (hl : 0 < l)
    (hal : a + l ≤ span A) (h0 : wordX A a = 0 ∧ wordY A a = 1)
    (hN : wordX A (a + l) = 1 ∧ wordY A (a + l) = 0)
    (hpos : ∀ k, k < l → ∑ i ∈ Finset.range a, (wordY A i - wordX A i) < heightB A (a + k))
    (hend : heightB A (a + l) = ∑ i ∈ Finset.range a, (wordY A i - wordX A i)) :
    ClosedWord l (fun j => wordX A (a + j)) (fun j => wordY A (a + j)) where
  pos := hl
  cap_zero := by simpa using And.symm h0
  cap_span := by simpa using And.symm hN
  binary := by
    intro k hk1 hk
    have := (closedWord_wordX_wordY hA).binary_le (k := a + k) (by omega)
    exact this
  height_pos := by
    intro k hk
    rw [wordHeight_shift]
    have := hpos k hk
    unfold heightB at this
    linarith
  height_span := by
    rw [wordHeight_shift]
    have := hend
    unfold heightB at this
    linarith

/-- **The restriction of the outer to `[a, a + l]`** is a connected skew diagram of span `l`
whenever its shifted words are closed. -/
theorem exists_restriction {A : Diagram} {a l : ℕ}
    (h : ClosedWord l (fun j => wordX A (a + j)) (fun j => wordY A (a + j))) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧
      ∀ j, j ≤ l → wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j) := by
  obtain ⟨D, hD, hs, hw, -⟩ := exists_connectedSkew_of_closedWord h
  exact ⟨D, hD, hs, hw⟩

end Closed

namespace Setting

variable {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **An occurrence of a composite mate is a translate of a composite of the restricted outer.**
The mate is a translate of `ω ∘ A`; the occurrence `i + 1` starts at `a p` and has span
`l p + width`; `D` has the outer bits of `A` on `[a, a + l]`.  Then the diagram of the occurrence
is a translate of `ω ∘ D`. -/
theorem cellOf_eq_translate_composite (S : Setting p w s f P₁ P₂) {i : ℕ} (hi : i < S.O₂.r)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A D : Diagram} {v : ℤ × ℤ} {a l : ℕ}
    (hA : IsConnectedSkew A) (hD : IsConnectedSkew D)
    (hcells : P₂.cells = translate v (ω.compose A)) (hal : a + l ≤ span A) (hl : span D = l)
    (hport : ∀ j, j ≤ l → wordX D j = wordX A (a + j) ∧ wordY D j = wordY A (a + j))
    (hs : s = l * p + ω.width) (ha : S.O₂.a (i + 1) = a * p) :
    ∃ u, S.cellOf (i + 1) = translate u (ω.compose D) := by
  subst hl
  have hC : IsConnectedSkew (S.cellOf (i + 1)) := by
    simp only [cellOf, dif_pos hi]
    exact isConnectedSkew_compProfile _
  have hCD := hω.isConnectedSkew_compose hD
  have hCA := hω.isConnectedSkew_compose hA
  have hspD := span_compose_nat hω hp hD
  have hspA := span_compose_nat hω hp hA
  have hspC : span (S.cellOf (i + 1)) = s := by
    rw [S.span_cellOf (i + 1) (by omega), if_neg (by omega)]
  have hspP : span P₂.cells = span A * p + ω.width := by
    rw [hcells, SkewGluing.span_translate]; exact hspA
  have key : ∀ k, 1 ≤ k → k < span (ω.compose D) →
      wordX (ω.compose D) k = wordX (S.cellOf (i + 1)) k ∧
        wordY (ω.compose D) k = wordY (S.cellOf (i + 1)) k := by
    intro k hk1 hk
    have hks : k ≤ s := by omega
    obtain ⟨c1, c2⟩ := S.words_cellOf_eq hi hk1 hks
    obtain ⟨d1, d2⟩ := composite_words_window hω hp hf hA hD hal rfl hport (k := k) (by omega)
    rw [c1, c2, ha, hcells]
    have hle : a * p + k ≤ span (ω.compose A) := by
      have : a * p + span D * p ≤ span A * p := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right p hal
      omega
    rw [wordX_translate hCA v hle, wordY_translate hCA v hle]
    exact ⟨d1, d2⟩
  refine (eq_translate_of_bits hCD hC (by omega) ?_ ?_).imp fun u hu => hu
  · intro k hk1 hk
    rw [← wordY_internal hk1 hk, ← wordY_internal hk1 (by omega : k < span (S.cellOf (i + 1)))]
    exact (key k hk1 hk).2
  · intro k hk1 hk
    rw [← wordX_internal hk1 hk, ← wordX_internal hk1 (by omega : k < span (S.cellOf (i + 1)))]
    exact (key k hk1 hk).1

end Setting

end SkewRestorationClock.Windows
