/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LargePrimeOccurrences.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Grid.LargeAreOccurrencesGeneral
import SkewRestorationClock.Grid.RotateSetting

/-!
# The large components one prime at a time, and the turned layout by reflection

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first clause) and «Calibration on the pitch grid» (`lem:private-return`, proof).

`LargeAreOccurrences S` asks that every large component of the mate be an occurrence of the prime
of `S`; it fails when the mate has two large primes (`not_largeAreOccurrences_of_two_spans`).

* `LargePrimeAreOccurrences S` asks this only of the large components with the Schur function `f`
  of `S`;
* `largePrimeAreOccurrences_of_max`: it follows from the maximality clause of
  `Grid.setting_of_component`, with no further hypothesis (the function fixes the span);
* `largePrimeOnGrid_of_occurrences`: the large components with the function `f` open on the grid
  and close at phase `w`;
* `largeOnGrid_rotate`: `LargeOnGrid P p w` gives `LargeOnGrid P.rotate p w` when
  `Prof.span P = M p + w`: the reflection of a grid interval is a grid interval.  So the turned
  layout needs no `Setting` of the half-turn;
* `largeExtremes_projOp_antiT_of_onGrid`: `LargeExtremes` of the turned reading from
  `LargeOnGrid P p w`, for any number of large primes.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows

/-- **Every large component with the Schur function `f` of the `Setting` is an occurrence.** -/
def LargePrimeAreOccurrences {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (S : Windows.Setting p w s f P₁ P₂) : Prop :=
  ∀ A B (hc : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
    (compProfile hc).schur = f → ∃ i, i < S.O₂.r ∧ A = S.O₂.a (i + 1) ∧ B = S.O₂.e i

/-- `LargeAreOccurrences` is the special case of one large prime. -/
theorem LargeAreOccurrences.prime {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {S : Windows.Setting p w s f P₁ P₂} (h : LargeAreOccurrences S) :
    LargePrimeAreOccurrences S :=
  fun A B hc hspan _ => h A B hc hspan

/-- **The per-prime predicate needs no hypothesis beyond the maximality clause** of
`Grid.setting_of_component`: the function fixes the span. -/
theorem largePrimeAreOccurrences_of_max {n₁ n₂ p w A₀ B₀ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (h0 : IsPosComp (profRows P₂, profCols P₂) A₀ B₀)
    (S : Windows.Setting p w (B₀ - A₀) (compProfile h0).schur P₁ P₂)
    (hmax : ∀ A', IsPosComp (profRows P₂, profCols P₂) A' (A' + (B₀ - A₀)) →
      bd toep (window (profRows P₂) A' (A' + (B₀ - A₀) + 1))
        (window (profCols P₂) A' (A' + (B₀ - A₀) + 1)) = (compProfile h0).schur →
      ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = A') :
    LargePrimeAreOccurrences S := by
  intro A B hc _ hf
  have hs : B - A = B₀ - A₀ := by
    rw [← compSchur_span hc, ← compSchur_span h0, hf]
  have hlt : A < B := hc.1
  obtain ⟨i, hi, hA⟩ := hmax A (by rw [← hs, Nat.add_sub_cancel' hlt.le]; exact hc) (by
    rw [← hs, Nat.add_sub_cancel' hlt.le, ← compProfile_schur hc]; exact hf)
  exact ⟨i, hi, hA.symm, by rw [S.O₂.e_eq i hi, hA]; omega⟩

/-- **The large components with the function `f` open on the grid and close at phase `w`.** -/
theorem largePrimeOnGrid_of_occurrences {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Windows.Setting p w s f P₁ P₂) (hws : w ≤ s)
    (hocc : LargePrimeAreOccurrences S) :
    ∀ A B (hc : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      (compProfile hc).schur = f → ∃ a l, A = a * p ∧ B = (a + l) * p + w := by
  have hmatch := S.matchingC
  intro A B hc hspan hf
  obtain ⟨i, hi, rfl, rfl⟩ := hocc A B hc hspan hf
  obtain ⟨j, hj⟩ := S.opens_on_grid hmatch (k := i + 1) (by omega)
  obtain ⟨t, ht⟩ := S.span_phase hws
  refine ⟨j, t, hj, ?_⟩
  rw [S.O₂.e_eq i hi, hj, ht]
  ring

/-- **The reflection of a grid layout is a grid layout.**  A profile of span `M p + w` with every
large component on the grid has the same for its half-turn. -/
theorem largeOnGrid_rotate {n p w M : ℕ} {P : Profile n} (hp : 0 < p)
    (hm : Prof.span P = M * p + w) (h : LargeOnGrid P p w) : LargeOnGrid P.rotate p w := by
  intro A B hc hspan
  have hB : B < Prof.span P := by
    have := rows_lt_span P.rotate (posComp_b hc).1
    rwa [Domino.span_rotate_eq] at this
  have hlt : A < B := hc.1
  have hr := isPosComp_of_reflect_rotate P hc
  obtain ⟨a', l', h1, h2⟩ := h _ _ hr (by omega)
  have hal : (a' + l') * p ≤ M * p := by omega
  have hal' : a' + l' ≤ M := Nat.le_of_mul_le_mul_right hal hp
  obtain ⟨c, hc'⟩ : ∃ c, M = a' + l' + c := ⟨M - (a' + l'), by omega⟩
  have e1 : M * p = (a' + l') * p + c * p := by rw [hc', Nat.add_mul]
  have e2 : (a' + l') * p = a' * p + l' * p := Nat.add_mul _ _ _
  refine ⟨c, l', by omega, ?_⟩
  have e3 : (c + l') * p = c * p + l' * p := Nat.add_mul _ _ _
  omega

/-- **`LargeExtremes` of the turned reading from the grid layout**, for any number of large
primes. -/
theorem largeExtremes_projOp_antiT_of_onGrid {n p w M : ℕ} (P : Profile n) (hp : 0 < p)
    (hm : Prof.span P = M * p + w) (h : LargeOnGrid P p w) :
    LargeExtremes (projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      (compLarge P.rotate p w) p w :=
  largeExtremes_projOp_antiT_rotate P hp (largeOnGrid_rotate hp hm h)

/-- **The large components are the intervals of a trial layout.**  What the trial theorems consume
of `LargeAreOccurrences`: every large component of the mate is `[a_i p, (a_i + l_i) p + w]` for a
child `i < r`.  For one large prime it follows from the occurrences, their grid positions
`S.O₂.a (i + 1) = a_i p` and the spans `l_i p + w = s`; for several primes the statement itself is
the hypothesis (the layout of the trial is built from the layout of the mate). -/
def LargeAreChildren {n₂ : ℕ} (P₂ : Profile n₂) (p w r : ℕ) (a l : ℕ → ℕ) : Prop :=
  ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A →
    ∃ i, i < r ∧ A = a i * p ∧ B = (a i + l i) * p + w

/-- The one-prime case of `LargeAreChildren`. -/
theorem largeAreChildren_of_occurrences {n₁ n₂ p w s r : ℕ} {f : Lambda} {P₁ : Profile n₁}
    {P₂ : Profile n₂} (S : Windows.Setting p w s f P₁ P₂) (hocc : LargeAreOccurrences S)
    (hr : S.O₂.r = r) {a l : ℕ → ℕ} (ha : ∀ i, i < r → S.O₂.a (i + 1) = a i * p)
    (hs : ∀ i, i < r → l i * p + w = s) : LargeAreChildren P₂ p w r a l := by
  intro A B hc hspan
  obtain ⟨i, hi, hA, hB⟩ := hocc A B hc hspan
  have hi' : i < r := hr ▸ hi
  refine ⟨i, hi', by rw [hA, ha i hi'], ?_⟩
  rw [hB, S.O₂.e_eq i hi, ha i hi', ← hs i hi']
  ring

end SkewRestorationClock.Grid
