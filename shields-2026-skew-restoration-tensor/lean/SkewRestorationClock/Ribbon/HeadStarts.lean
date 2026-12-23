/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/HeadStarts.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.TurnSpan
import SkewRestorationClock.Ribbon.WindowShift

/-!
# Start indicators of the heads of a board

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "Let `n_i(l)` indicate this color at local start `l` in head `i`".

For a board `e` on `Fin (m + 1)`, `m = M p + w`, the indicator of the color `s` at the local position
`l` of the head `i` is `i p + l ∈ startsColor e s`.

* `end_lt_of_cut`: a block that starts before a cut ends before it.
* `turn_indicator`: **reflection of the heads.**  For a color of span `d`, `c = w - d`, `m = (i + j) p + w`
  and a cut of `e` at `j p`: the turned board has the color at `i p + l` iff `l ≤ c` and the board has
  it at `j p + (c - l)`.  (The reading `-` of the head `i` is the reflection of the head `M - i` of the
  reading `+`.)
* `card_starts_window`: the number of starts of a color in a cut window is the number of starts of the
  local board.
* `TerminalCopy`, `TotalDrop`: the two chart-level start-list statements used by `unique_end_loss`
  (stated as propositions on the indicators, not proved here).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- A start before a cut has its block's end before the cut. -/
theorem end_lt_of_cut
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a b D : ℕ}
    (hP : IsPosComp (boardFlags e) a b) (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < D →
      ((e c : Fin (m + 1)) : ℕ) < D) (haD : a < D) : b < D := by
  by_contra hn
  rw [isPosComp_iff_cross e hweak] at hP
  obtain ⟨-, -, h3, -⟩ := hP
  have := h3 (D - 1) (by omega) (by omega)
  rw [show D - 1 + 1 = D by omega] at this
  have h0 := cross_zero_of (e := e) hcut
  omega

/-- **Reflection of the heads.** -/
theorem turn_indicator
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {i j p w : ℕ} (hm : m = i * p + j * p + w)
    (hσ : σ ≤ w)
    (hcut : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < j * p → ((e c : Fin (m + 1)) : ℕ) < j * p)
    {l : ℕ} (hl : l ≤ w) :
    i * p + l ∈ startsColor (turnPair e) s₀ ↔
      (l ≤ w - σ ∧ j * p + (w - σ - l) ∈ startsColor e s₀) := by
  rw [startsColor_turn_iff he hweak hs₀ hCS]
  constructor
  · rintro ⟨a, ha, hle, hq⟩
    have hsp := startsColor_eq_startsOf_span he hweak hs₀ hCS
    have hge : j * p ≤ a := by
      by_contra hn
      have ha' := ha
      rw [hsp] at ha'
      unfold startsOf at ha'
      simp only [Finset.mem_filter, Finset.mem_range] at ha'
      obtain ⟨-, b, hPb, hb⟩ := ha'
      simp only [spanColor, Prod.mk.injEq] at hb
      have h1 := end_lt_of_cut hweak hPb hcut (by omega)
      have h2 := spanOf_localFlags hPb
      omega
    exact ⟨by omega, by rwa [show j * p + (w - σ - l) = a by omega]⟩
  · rintro ⟨hlc, ha⟩
    exact ⟨_, ha, by omega, by omega⟩

open Classical in
/-- The number of starts of a color in a cut window. -/
theorem card_starts_window {a w : ℕ} (hw : a + (w + 1) ≤ m + 1)
    (hwin : ∀ c : C, (a ≤ ((c : Fin (m + 1)) : ℕ) ∧ ((c : Fin (m + 1)) : ℕ) < a + (w + 1)) ↔
      (a ≤ ((e c : Fin (m + 1)) : ℕ) ∧ ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)))
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a → ((e c : Fin (m + 1)) : ℕ) < a)
    (hb2 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < a + (w + 1) →
      ((e c : Fin (m + 1)) : ℕ) < a + (w + 1)) (s : Lambda) :
    ((startsColor e s).filter fun x => a ≤ x ∧ x < a + (w + 1)).card =
      (startsColor (winPair hw e hwin) s).card := by
  refine Finset.card_bij (fun x _ => x - a) (fun x hx => ?_) (fun x hx y hy hxy => ?_)
    (fun y hy => ?_)
  · simp only [Finset.mem_filter] at hx
    obtain ⟨y, hy, rfl⟩ := ((startsColor_window hw hwin hb1 hb2 s x).mp ⟨hx.1, hx.2⟩)
    rwa [show a + y - a = y by omega]
  · simp only [Finset.mem_filter] at hx hy
    omega
  · refine ⟨a + y, ?_, by omega⟩
    have hyw : y < w + 1 := by
      rw [mem_startsColor] at hy
      obtain ⟨c, -, rfl⟩ := hy
      exact c.1.2
    simp only [Finset.mem_filter]
    have := (startsColor_window hw hwin hb1 hb2 s (a + y)).mpr ⟨y, hy, rfl⟩
    exact ⟨this.1, this.2⟩

/-- **The terminal copy.**  With the head offsets `i p`, the indicator of the color at the local
position `c` is `1` on the internal heads `1 ≤ i < M`, `1` at the head `0` and `0` at the head `M`.
(`e i` is the board of the reading `+` that carries the head `i`; for one board, `e i = e`.) -/
def TerminalCopy (e : C ≃ I) (s : Lambda) (p M c : ℕ) : Prop :=
  (0 * p + c ∈ startsColor e s) ∧ (M * p + c ∉ startsColor e s) ∧
    ∀ i, 1 ≤ i → i < M → i * p + c ∈ startsColor e s

/-- **The total drop.**  The numbers of starts of the color in the heads `0` and `M` of the reading
`+` of the mate differ by one: `m + 1` and `m`. -/
def TotalDrop (e : C ≃ I) (s : Lambda) (p M w : ℕ) : Prop :=
  ((startsColor e s).filter fun x => M * p ≤ x ∧ x < M * p + (w + 1)).card + 1 =
    ((startsColor e s).filter fun x => 0 ≤ x ∧ x < 0 + (w + 1)).card

end SkewRestorationClock.Ribbon
