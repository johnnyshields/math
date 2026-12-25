/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.NoDropReducedTwoBlockChild
import SkewExistenceAyb.Offsets.RetainedHeads

/-! Actual two-block overlap samples and the retained-head fit. -/

namespace SkewExistenceAyb.Offsets

open SkewExistenceAyb SkewExistenceAyb.Induction SkewExistenceAyb.Layers
  SkewExistenceAyb.Top SkewExistenceAyb.Placements SkewExistenceAyb.FullDiagonal
  SkewExistenceAyb.OneShort SkewGluing SkewRestorationClock.Words Finset Matrix
open PowerSeries (coeff)

/-- The measured short rows at an overlap phase: both entries really lie in
the child and have the same raw profile.  The zero phase is excluded only
because the first physical row must be positive. -/
theorem reduced_two_block_overlap_raw_pair {A C : Diagram} {b c H : ℕ}
    [NeZero b] (k : Coequal A C (2 * b + c))
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists k H b c b Fu)
    {r : ℕ} (r0 : 0 < r) (rc : r ≤ c) :
    ent k.turn.xM r (2 * b + c - r) =
      ent k.turn.xM (b + r) (b + c - r) := by
  have step := S.step
  have c0 := S.width
  have x := S.lists (H + c) (by omega) r r0 (by omega) (by omega)
    (by intro e; omega) (by omega)
  have y := S.lists (H + c) (by omega) (b + r) (by omega) (by omega) (by omega)
    (by intro e; omega) (by omega)
  have same : ((b + r : ℕ) : ZMod b) = r := by simp
  rw [same] at y
  have xc : 2 * b + c + (H + c) - (H + c) - r = 2 * b + c - r := by omega
  have yc : 2 * b + c + (H + c) - (H + c) - (b + r) = b + c - r := by omega
  rw [xc] at x
  rw [yc] at y
  exact x.trans y.symm

/-- At phase zero only the middle raw row is covered by the positive-row
measurement; it reads the very same grade and profile value. -/
theorem reduced_two_block_overlap_zero_raw {A C : Diagram} {b c H : ℕ}
    [NeZero b] (k : Coequal A C (2 * b + c))
    {Fu : ℕ → ZMod b → HField} (S : ShorterLists k H b c b Fu) :
    ent k.turn.xM b (b + c) = Fu (H + c) 0 := by
  have step := S.step
  have c0 := S.width
  have b0 := Nat.pos_of_ne_zero (NeZero.ne b)
  have sample := S.lists (H + c) (by omega) b b0 (by omega) (by omega)
    (by intro e; omega) (by omega)
  have col : 2 * b + c + (H + c) - (H + c) - b = b + c := by omega
  rw [col] at sample
  simpa using sample

/-- In the two-block span, the middle member of the head-rank retained
comparison fits the real private window, but the initial and terminal
members do not.  The actual first row is i=j=1. -/
theorem reduced_two_block_retained_fit {b c i j : ℕ}
    (cb : c < b) (i0 : 0 < i) (ij : i ≤ j) (jc : j ≤ c) :
    ¬ InWindow (2 * b + c) b (j - i) i ∧
    InWindow (2 * b + c) b (j - i) (b + i) ∧
    ¬ InWindow (2 * b + c) b (j - i) (2 * b + i) := by
  unfold InWindow
  omega

/-- The unproved initial-to-middle comparison is exactly the retained kernel
rectangle used by the head-rank consumer; this exposes both physical
entries and, at the first row, the genuine failed window condition. -/
theorem reduced_two_block_first_retained_row {A : Diagram} {b c : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = 2 * b + c)
    (c0 : 0 < c) (cb : c < b) :
    ¬ InWindow (2 * b + c) b 0 1 ∧
    InWindow (2 * b + c) b 0 (b + 1) ∧
    (entryAt hA spanA 0 1 = ent (cM hA spanA) 1 (2 * b + c - 1)) ∧
    (entryAt hA spanA 0 (b + 1) =
      ent (cM hA spanA) (b + 1) (b + c - 1)) := by
  have fit := reduced_two_block_retained_fit (i := 1) (j := 1) cb (by omega) le_rfl c0
  refine ⟨fit.1, fit.2.1, ?_, ?_⟩
  · rw [entryAt_eq hA spanA (by omega)]
  · rw [entryAt_eq hA spanA (by omega)]
    congr 1
    omega

/-- At overlap phase zero the initial mask has both labels.  The real cut
before the middle head and positivity show its phase-zero mask has at least
one label, but do not identify it with the terminal mask. -/
theorem reduced_two_block_overlap_zero {A : Diagram} {b c : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = 2 * b + c)
    (b0 : 0 < b) (middleCut : IsCut A (b - 1)) :
    support (wordX A) (wordY A) .X 0 = 1 ∧
    support (wordX A) (wordY A) .Y 0 = 1 ∧
    (support (wordX A) (wordY A) .X b = 1 ∨
      support (wordX A) (wordY A) .Y b = 1) := by
  have bin := (closedWord_wordX_wordY hA).binary_le (k := b) (by rw [spanA]; omega)
  have pos := (closedWord_wordX_wordY hA).height_pos b (by rw [spanA]; omega)
  have hs := wordHeight_succ (wordX A) (wordY A) (b - 1)
  rw [show b - 1 + 1 = b by omega] at hs
  change heightB A b = heightB A (b - 1) + (wordY A b - wordX A b) at hs
  rw [middleCut.2] at hs
  change 0 < heightB A b at pos
  refine ⟨by simp [support, wordX_zero], by simp [support, wordY_zero], ?_⟩
  simp only [support]
  rcases bin.1 with hx | hx <;> rcases bin.2 with hy | hy <;>
    rw [hx, hy] at hs <;> simp [hx, hy] <;> omega

/-- The final phase of the terminal mask is the actual closing cap, hence
contains neither labeled slot. -/
theorem reduced_two_block_terminal_cap {A : Diagram} {b c : ℕ}
    (hA : IsConnectedSkew A) (spanA : span A = 2 * b + c) :
    support (wordX A) (wordY A) .X (2 * b + c) = 0 ∧
    support (wordX A) (wordY A) .Y (2 * b + c) = 0 := by
  rw [← spanA]
  simp [support, wordX_span hA, wordY_span hA]

/-- On the actual matched child, private agreement supplies the real middle
cuts, while the short measured overlap samples and the first retained-row
obstruction remain tied to that very child and its original profile. -/
theorem reduced_two_block_matched_overlap {F B E E' : Diagram}
    {N H b c a : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField}
    (M : Matched (D := E) (D' := E') h.turn a (2 * b + c))
    (S : ShorterLists M.coequal.turn H b c b Fu)
    (front : IsCut E c) (back : IsCut E (2 * b - 1))
    (privateWords : ∀ k, c < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k) :
    IsCut E (b - 1) ∧ IsCut E (b + c) ∧
    (∀ r, 0 < r → r ≤ c →
      ent M.coequal.turn.turn.xM r (2 * b + c - r) =
        ent M.coequal.turn.turn.xM (b + r) (b + c - r)) ∧
    ¬ InWindow (2 * b + c) b 0 1 ∧
    InWindow (2 * b + c) b 0 (b + 1) ∧
    (entryAt M.coequal.left M.coequal.span_left 0 1 =
      ent (cM M.coequal.left M.coequal.span_left) 1 (2 * b + c - 1)) ∧
    (entryAt M.coequal.left M.coequal.span_left 0 (b + 1) =
      ent (cM M.coequal.left M.coequal.span_left) (b + 1) (b + c - 1)) := by
  have step := S.step
  have c0 := S.width
  have cuts := reduced_two_block_middle_cuts_of_private M.left.connected M.left.span_eq
    (by omega) front back privateWords
  have retained := reduced_two_block_first_retained_row M.coequal.left M.coequal.span_left
    c0 (by omega)
  exact ⟨cuts.1, cuts.2, fun _ hr hc =>
    reduced_two_block_overlap_raw_pair M.coequal.turn S hr hc, retained⟩

/-- There are only three possible occurrences of a residue in the real
two-block span. -/
theorem reduced_two_block_occurrence {b c r i : ℕ} (b0 : 0 < b) (cb : c < b)
    (_rb : r < b) (fit : i ≤ 2 * b + c) (residue : i % b = r) :
    i = r ∨ i = b + r ∨ i = 2 * b + r := by
  have qbound : i / b < 3 := (Nat.div_lt_iff_lt_mul b0).2 (by omega)
  have decomp := Nat.mod_add_div i b
  rw [residue] at decomp
  interval_cases h : i / b <;> omega

/-- Explicit two-slot data on the three physical overlap masks,
together with the already separate private agreement, produce the actual
child chart. The two slot values may change, but no third labeled phase may. -/
theorem reduced_two_block_chart_of_overlap_slots {E : Diagram} {b c : ℕ}
    (hE : IsConnectedSkew E) (spanE : span E = 2 * b + c)
    (hb : 2 ≤ b) (cb : c < b)
    (privateWords : ∀ k, c < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k)
    (s t : Label × ℕ)
    (overlap : ∀ ℓ r, r ≤ c → (ℓ, r) ≠ s → (ℓ, r) ≠ t →
      word (wordX E) (wordY E) ℓ (b + r) = word (wordX E) (wordY E) ℓ r ∧
      word (wordX E) (wordY E) ℓ (2 * b + r) = word (wordX E) (wordY E) ℓ r) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf E ∧ χ.period = b ∧ χ.ω.width = c := by
  classical
  have sub : diagramVariesSet E b ⊆ {s, t} := by
    intro v hv
    by_contra hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hv' := mem_variesSet.mp hv
    have rb : v.2 < b := hv'.1
    have notvar : ¬ Varies (span E) b (wordX E) (wordY E) v.1 v.2 := by
      apply not_varies_iff.mpr
      intro i j ifit jfit ir jr
      have atpos : ∀ x, x ≤ span E → x % b = v.2 →
          word (wordX E) (wordY E) v.1 x =
            word (wordX E) (wordY E) v.1 v.2 := by
        intro x xf xr
        have occurrences := reduced_two_block_occurrence (b := b) (c := c)
          (by omega) cb rb (by rw [← spanE]; exact xf) xr
        rcases occurrences with rfl | h | h
        · rfl
        · rw [h]
          by_cases rc : v.2 ≤ c
          · exact (overlap v.1 v.2 rc (by simpa using hn.1) (by simpa using hn.2)).1
          · have w := privateWords v.2 (by omega) rb
            cases v.1 with
            | X => exact w.1
            | Y => exact w.2
        · rw [h]
          have rc : v.2 ≤ c := by rw [spanE] at xf; omega
          exact (overlap v.1 v.2 rc (by simpa using hn.1) (by simpa using hn.2)).2
      exact (atpos i ifit ir).trans (atpos j jfit jr).symm
    exact notvar hv'.2
  have card : (diagramVariesSet E b).card ≤ 2 := by
    have bound := Finset.card_le_card sub
    have pair : ({s, t} : Finset (Label × ℕ)).card ≤ 2 := by
      calc
        _ ≤ ({t} : Finset (Label × ℕ)).card + 1 := Finset.card_insert_le _ _
        _ = 2 := by simp
    omega
  obtain ⟨_, χ, hc, hch, hp, hw, _⟩ := two_positions hE hb (M := 2)
    (by omega) cb spanE card
  exact ⟨χ, hc, hch, hp, hw⟩

/-- At the first overlap phase, the not-yet-paid terminal-to-middle
ordering is precisely these two word-bit comparisons. -/
theorem reduced_two_block_phase_zero_order {E : Diagram} {b : ℕ} :
    (support (wordX E) (wordY E) .X (2 * b) ≤
       support (wordX E) (wordY E) .X b ∧
     support (wordX E) (wordY E) .Y (2 * b) ≤
       support (wordX E) (wordY E) .Y b) ↔
    (wordX E b ≤ wordX E (2 * b) ∧ wordY E (2 * b) ≤ wordY E b) := by
  simp only [support]
  omega

/-- The slot consumer applies to the same matched child, without an
ambient chart or a new carrier. -/
theorem reduced_two_block_matched_chart_of_slots {F B E E' : Diagram}
    {N H b c a : ℕ} [NeZero b] {h : Coequal F B N}
    {Fu : ℕ → ZMod b → HField}
    (M : Matched (D := E) (D' := E') h.turn a (2 * b + c))
    (S : ShorterLists M.coequal.turn H b c b Fu)
    (privateWords : ∀ k, c < k → k < b →
      wordX E (b + k) = wordX E k ∧ wordY E (b + k) = wordY E k)
    (s t : Label × ℕ)
    (overlap : ∀ ℓ r, r ≤ c → (ℓ, r) ≠ s → (ℓ, r) ≠ t →
      word (wordX E) (wordY E) ℓ (b + r) = word (wordX E) (wordY E) ℓ r ∧
      word (wordX E) (wordY E) ℓ (2 * b + r) = word (wordX E) (wordY E) ℓ r) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf E ∧ χ.period = b ∧ χ.ω.width = c := by
  have step := S.step
  exact reduced_two_block_chart_of_overlap_slots M.left.connected M.left.span_eq
    (by omega) (by omega) privateWords s t overlap

end SkewExistenceAyb.Offsets
