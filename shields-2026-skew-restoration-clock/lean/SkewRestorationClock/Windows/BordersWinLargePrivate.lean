/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Windows.BordersWinOccGrid

/-!
# The private windows inside a large interval carry the words of the inner

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:private-return`): "every private interval has its prescribed bits from `K`", for the
private windows inside a cell component.

`privateWindowWords_of_component`: if the positive component `[a p, b]` of the flags of `P` has a
diagram that is a translate of a composite `ω' ∘ D'`, then for every `a ≤ i < a + span D'` the
private window `I_i` of `P.cells` carries the words of `ω'.E`.  `privateWindowWords_of_occ`: for a
composite `P` with `LargeHeights`, every private window inside every occurrence component of a
prime of span `t p + width` carries the words of `ω.E`.

The first statement is the only place a component's own chart enters; for a mate that is not a
composite the inner `ω'.E` of the chart of a component is what must be identified with `K`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip

variable {n : ℕ} {ω : MarkedInner} {p : ℕ}

/-- **The private windows inside a component that is a composite carry the words of its inner.** -/
theorem privateWindowWords_of_component (P : Profile n) (hω : ω.IsLegal) (hp : ω.period = p)
    (hf : 2 ≤ p) {D : Diagram} {u : ℤ × ℤ} {a d b : ℕ} (hD : IsConnectedSkew D)
    (h : IsPosComp (profRows P, profCols P) d b)
    (hC : (compProfile h).cells = translate u (ω.compose D)) (hd : d = a * p) {i : ℕ}
    (hai : a ≤ i) (hi : i < a + span D) :
    Grid.PrivateWindowWords P.cells ω.E p ω.width i := by
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
  lift s to ℕ using hs0
  lift t to ℕ using ht0
  have hw := width_lt_of_legal hω hp
  have hspD := span_compose_nat hω hp hD
  have hspC : span (compProfile h).cells = b - d := by
    rw [Prof.span_cells]; exact span_compProfile h
  have hpriv := privateWindowWords_translate hω hp hf hph hD u (j := i - a) (by omega)
  intro r hr1 hr2
  obtain ⟨c1, c2⟩ := hpriv r hr1 hr2
  have hj : (i - a) * p + r ≤ b - d := by
    have : (i - a + 1) * p ≤ span D * p := Nat.mul_le_mul_right p (by omega)
    have h2 : (i - a + 1) * p = (i - a) * p + p := by ring
    have hsp' : span (compProfile h).cells = span (translate u (ω.compose D)) := by rw [hC]
    rw [SkewGluing.span_translate, hspD, hspC] at hsp'
    omega
  have hj1 : 1 ≤ (i - a) * p + r := by omega
  obtain ⟨w1, w2⟩ := wordsComp_eq P h hj1 hj
  have e : d + ((i - a) * p + r) = i * p + r := by
    obtain ⟨m, rfl⟩ : ∃ m, i = a + m := ⟨i - a, by omega⟩
    rw [hd, show a + m - a = m by omega]; ring
  rw [e] at w1 w2
  exact ⟨w1.symm.trans (by rw [hC] at *; exact c1), w2.symm.trans (by rw [hC] at *; exact c2)⟩

/-- **Every private window inside an occurrence component of a composite carries the words of
`ω.E`.** -/
theorem privateWindowWords_of_occ (P : Profile n) {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} {v : ℤ × ℤ} {t : ℕ}
    (hA : IsConnectedSkew A) (hcells : P.cells = translate v (ω.compose A))
    (hLH : LargeHeights (ω.compose A) p ω.width (Prof.span P)) (ht : 1 ≤ t)
    (hs : s = t * p + ω.width) {k : ℕ} (hk : k < O.r) :
    ∃ c, O.a (k + 1) = c * p ∧ ∀ i, c ≤ i → i < c + t →
      Grid.PrivateWindowWords P.cells ω.E p ω.width i := by
  have hv : ∃ v, ω.compose A = translate v P.cells := ⟨-v, eq_translate_symm hcells⟩
  have hsp := prof_span_of_composite hω hp hA hcells
  obtain ⟨c, hc, hc1, hc2⟩ := occOnGrid_of_largeHeights_len hv hsp hLH ht hs O (k + 1)
    (by omega) (by omega)
  obtain ⟨D, hD, hsD, u, hu⟩ := exists_composite_occ P O hω hp hf hA hcells hLH ht hs hk
  refine ⟨c, hc, fun i hci hit => ?_⟩
  exact privateWindowWords_of_component P hω hp hf hD (O.flags.comp k hk) hu hc hci
    (by omega)

end SkewRestorationClock.Windows
