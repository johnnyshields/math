/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCompComposite.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Windows.BordersWinOccExcursion

/-!
# A positive component of any profile that is a composite is a composite of a restriction

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the components of the source and of the mate are composites of the same marked
inner.

`exists_composite_comp` is the form of `Setting.exists_composite_occurrence` for an arbitrary
profile `P` and an arbitrary positive component `[d, b]` of its flags: if `P.cells` is a
translate of `ω ∘ A`, `d = a p`, `b = (a + l) p + width`, `1 ≤ a`, `0 < l` and `a + l < span A`,
then `A` has a restriction `D`, a connected skew diagram of span `l`, and the diagram of the
component is a translate of `ω ∘ D`.  `Setting.exists_composite_source` is its instance for the
occurrences `O₁` of the source.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ} {ω : MarkedInner} {p : ℕ}

/-- **A positive component of a composite profile is a composite of a restriction of the outer.** -/
theorem exists_composite_comp (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A : Diagram} {v : ℤ × ℤ} {a l d b : ℕ} (hA : IsConnectedSkew A)
    (hcells : P.cells = translate v (ω.compose A)) (ha1 : 1 ≤ a) (hl : 0 < l)
    (hal : a + l < span A) (h : IsPosComp (profRows P, profCols P) d b) (hd : d = a * p)
    (hb : b = (a + l) * p + ω.width) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧
      ∃ u, (compProfile h).cells = translate u (ω.compose D) := by
  have hv : ∃ v, ω.compose A = translate v P.cells := ⟨-v, eq_translate_symm hcells⟩
  have hc : IsPosComp (profRows P, profCols P) (a * p) ((a + l) * p + ω.width) := by
    rw [← hd, ← hb]; exact h
  obtain ⟨D, hD, hsD, hw⟩ :=
    exists_restriction (closedWord_of_isPosComp P hω hp hf hA hv ha1 hl hal hc)
  refine ⟨D, hD, hsD, ?_⟩
  have hC : IsConnectedSkew (compProfile h).cells := isConnectedSkew_compProfile _
  have hCD := hω.isConnectedSkew_compose hD
  have hCA := hω.isConnectedSkew_compose hA
  have hspD := span_compose_nat hω hp hD
  have hspA := span_compose_nat hω hp hA
  have hspC : span (compProfile h).cells = b - d := by
    rw [Prof.span_cells]; exact span_compProfile h
  rw [hsD] at hspD
  have hbd : b - d = l * p + ω.width := by
    have : (a + l) * p = a * p + l * p := by ring
    omega
  have key : ∀ k, 1 ≤ k → k < span (ω.compose D) →
      wordX (ω.compose D) k = wordX (compProfile h).cells k ∧
        wordY (ω.compose D) k = wordY (compProfile h).cells k := by
    intro k hk1 hk
    obtain ⟨c1, c2⟩ := wordsComp_eq P h hk1 (by omega : k ≤ b - d)
    obtain ⟨d1, d2⟩ := composite_words_window hω hp hf hA hD (a := a) (l := l) (by omega) hsD hw
      (k := k) (by omega)
    rw [c1, c2, hcells]
    have hle : d + k ≤ span (ω.compose A) := by
      have : a * p + l * p ≤ span A * p := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right p (by omega)
      omega
    rw [wordX_translate hCA v hle, wordY_translate hCA v hle, hd]
    exact ⟨d1, d2⟩
  refine (eq_translate_of_bits hCD hC (by omega) ?_ ?_).imp fun u hu => hu
  · intro k hk1 hk
    rw [← wordY_internal hk1 hk, ← wordY_internal hk1 (by omega : k < span (compProfile h).cells)]
    exact (key k hk1 hk).2
  · intro k hk1 hk
    rw [← wordX_internal hk1 hk, ← wordX_internal hk1 (by omega : k < span (compProfile h).cells)]
    exact (key k hk1 hk).1

namespace Setting

variable {n₁ n₂ : ℕ} {w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **An occurrence of a composite source is a translate of a composite of a restriction.** -/
theorem exists_composite_source (S : Setting p w s f P₁ P₂) {k : ℕ} (hk : k < S.O₁.r)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {a l : ℕ}
    (hA : IsConnectedSkew A) (hcells : P₁.cells = translate v (ω.compose A)) (ha1 : 1 ≤ a)
    (hl : 0 < l) (hal : a + l < span A) (hs : s = l * p + ω.width)
    (ha : S.O₁.a (k + 1) = a * p) :
    ∃ D : Diagram, IsConnectedSkew D ∧ span D = l ∧
      ∃ u, (compProfile (S.O₁.flags.comp k hk)).cells = translate u (ω.compose D) := by
  have he := S.O₁.e_eq k hk
  have he' : S.O₁.e k = (a + l) * p + ω.width := by
    have h2 : (a + l) * p = a * p + l * p := by ring
    omega
  exact exists_composite_comp P₁ hω hp hf hA hcells ha1 hl hal (S.O₁.flags.comp k hk) ha he'

end Setting

end SkewRestorationClock.Windows
