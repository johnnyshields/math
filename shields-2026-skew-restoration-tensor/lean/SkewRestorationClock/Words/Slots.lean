/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/Slots.lean (coherent two-slot recognition dependency)
import SkewGluing.Composition
import SkewRestorationClock.Words.TwoSlotsCount

/-!
# The slot data of two varying residues

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `eq:ports`, `prop:two-slots`, second paragraph of the proof and
`eq:samples` at the level of the words).

For a closed word of span `N = M p + w` with at most two varying labeled residues, the two
varying residues determine an attachment case `c` and phases `(s, t)`:

* `slot_phases`: the set of varying labeled residues is the set of variable slots of the table
  `eq:ports` for `(c, s, t)` (`portSlots`), `1 ≤ s ≤ w`, `0 ≤ t < w` for positive width,
  `t < s` in the mixed cases, and the empty reading `(c, s, t) = (a, 0, 0)` at width zero;
* `sample_heights`: the heights at the samples satisfy `H(j p + w) = H((j + 1) p - 1) > 0` for
  `0 ≤ j < M`, the word-level content of `eq:samples`.

The construction of the marked inner and the outer from these data is not part of this module.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

/-- The variable slots of the table `eq:ports` for the attachment case `c` (`a` = HH, `b` = VV,
`c` = HV, `d` = VH) and the phases `(s, t)`: HH has `X_s, Y_t`, VV has `X_t, Y_s`, HV has
`X_s, X_t`, VH has `Y_t, Y_s`; the empty overlap is the case `a` at `(0, 0)`. -/
def portSlots : AttachCase → ℕ → ℕ → Finset (Label × ℕ)
  | .a, s, t => {(.X, s), (.Y, t)}
  | .b, s, t => {(.X, t), (.Y, s)}
  | .c, s, t => {(.X, s), (.X, t)}
  | .d, s, t => {(.Y, t), (.Y, s)}

variable {N p : ℕ} {X Y : ℕ → ℤ}

/-- **The two varying residues are the variable slots of a port table row** (second paragraph of
the proof of `prop:two-slots`).  With `t` the smaller and `s` the larger phase of a `Y` slot and
an `X` slot (HH if the `Y` slot is the smaller, VV otherwise), and `t < s` the two phases of a
pair of `X` slots (HV) or of `Y` slots (VH).  At positive width the ranges are `1 ≤ s ≤ w`,
`0 ≤ t < w`, `t ≤ s` for HH and `t < s` for VV; at width zero both slots sit at phase zero,
the empty reading. -/
theorem slot_phases {M w : ℕ} (h : ClosedWord N X Y) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : N = M * p + w) (hV : (variesSet N p X Y).card ≤ 2) :
    ∃ (cs : AttachCase) (s t : ℕ), variesSet N p X Y = portSlots cs s t ∧
      (0 < w → 1 ≤ s ∧ s ≤ w ∧ t < w) ∧ (cs.IsMixed → t < s) ∧
      (w = 0 → cs = .a ∧ s = 0 ∧ t = 0) ∧ (cs = .a → t ≤ s) ∧ (cs = .b → t < s) := by
  obtain ⟨hcard, hmem, -, -, -, -, hexcl⟩ := two_slots_count h hp hM hw hN hV
  obtain ⟨a, b, hab, hset⟩ := Finset.card_eq_two.mp hcard
  have ha : a ∈ variesSet N p X Y := by rw [hset]; simp
  have hb : b ∈ variesSet N p X Y := by rw [hset]; simp
  have hra := (hmem a ha).1
  have hrb := (hmem b hb).1
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only at hra hrb hab
  have hex := hexcl
  have hdist : a1 ≠ b1 ∨ a2 ≠ b2 := by
    by_contra hc
    push Not at hc
    exact hab (by rw [hc.1, hc.2])
  have w0 : w = 0 → a2 = 0 ∧ b2 = 0 := fun h0 => ⟨by omega, by omega⟩
  -- the generic positive-width exclusions in terms of the phases
  have ex0 : 0 < w → ¬ (a2 = 0 ∧ b2 = 0) := fun hw0 =>
    (hex hw0 _ ha _ hb (fun e => hab (by simpa using e))).1
  have exw : 0 < w → ¬ (a2 = w ∧ b2 = w) := fun hw0 =>
    (hex hw0 _ ha _ hb (fun e => hab (by simpa using e))).2
  clear hex hexcl
  cases a1 <;> cases b1
  · -- two `X` slots: HV
    have hne : a2 ≠ b2 := fun e => hab (by subst e; rfl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨.c, b2, a2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; exact Finset.pair_comm _ _
      · intro _; omega
      · intro _; exact hlt
      · intro h0; omega
      · intro h; omega
      · intro h; omega
    · refine ⟨.c, a2, b2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; rfl
      · intro _; omega
      · intro _; exact hlt
      · intro h0; omega
      · intro h; omega
      · intro h; omega
  · -- an `X` slot at `a2` and a `Y` slot at `b2`
    by_cases hle : b2 ≤ a2
    · refine ⟨.a, a2, b2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; rfl
      · intro hw0; have := ex0 hw0; have := exw hw0; omega
      · intro hm; simp [AttachCase.IsMixed] at hm
      · intro h0; have := w0 h0; exact ⟨rfl, by omega, by omega⟩
      · intro h; omega
      · intro h; cases h
    · refine ⟨.b, b2, a2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; rfl
      · intro hw0; omega
      · intro hm; simp [AttachCase.IsMixed] at hm
      · intro h0; have := w0 h0; omega
      · intro h; omega
      · intro h; omega
  · -- a `Y` slot at `a2` and an `X` slot at `b2`
    by_cases hle : a2 ≤ b2
    · refine ⟨.a, b2, a2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; exact Finset.pair_comm _ _
      · intro hw0; have := ex0 hw0; have := exw hw0; omega
      · intro hm; simp [AttachCase.IsMixed] at hm
      · intro h0; have := w0 h0; exact ⟨rfl, by omega, by omega⟩
      · intro h; omega
      · intro h; cases h
    · refine ⟨.b, a2, b2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; exact Finset.pair_comm _ _
      · intro hw0; omega
      · intro hm; simp [AttachCase.IsMixed] at hm
      · intro h0; have := w0 h0; omega
      · intro h; omega
      · intro h; omega
  · -- two `Y` slots: VH
    have hne : a2 ≠ b2 := fun e => hab (by subst e; rfl)
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨.d, b2, a2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; rfl
      · intro _; omega
      · intro _; exact hlt
      · intro h0; omega
      · intro h; omega
      · intro h; omega
    · refine ⟨.d, a2, b2, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hset]; exact Finset.pair_comm _ _
      · intro _; omega
      · intro _; exact hlt
      · intro h0; omega
      · intro h; omega
      · intro h; omega

/-- **The heights at the samples** (`eq:samples` at the level of the words).  For a closed word
of span `N = M p + w` with at most two varying labeled residues, `H(j p + w) = H((j + 1) p - 1)`
and both are positive, for `0 ≤ j < M`: the phases `w + 1, …, p - 1` carry no variable slot, so
each window `(j p + w, (j + 1) p - 1]` repeats the first one, whose charge is
`H(p - 1) - H(w) = 0`. -/
theorem sample_heights {M w : ℕ} (h : ClosedWord N X Y) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : N = M * p + w) (hV : (variesSet N p X Y).card ≤ 2) {j : ℕ} (hj : j < M) :
    wordHeight X Y (j * p + w) = wordHeight X Y ((j + 1) * p - 1) ∧
      0 < wordHeight X Y (j * p + w) := by
  obtain ⟨-, hmem, hHw, -, hHp, -, -⟩ := two_slots_count h hp hM hw hN hV
  have hjp : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p hj
  have hpos : 0 < wordHeight X Y (j * p + w) := h.height_pos _ (by
    have : j * p + p ≤ M * p := by nlinarith
    omega)
  refine ⟨?_, hpos⟩
  -- the entries on the phases `w + 1, …, p - 1` do not depend on the block
  have hconst : ∀ i < p - 1 - w, Y (j * p + w + 1 + i) - X (j * p + w + 1 + i) =
      Y (w + 1 + i) - X (w + 1 + i) := by
    intro i hi
    have hr : w + 1 + i < p := by omega
    have hnv : ∀ ℓ, ¬ (ℓ, w + 1 + i) ∈ variesSet N p X Y := fun ℓ hv => by
      have := (hmem _ hv).1
      simp only at this
      omega
    have hjN : j * p + (w + 1 + i) ≤ N := by
      have : j * p + p ≤ M * p := by nlinarith
      omega
    have hrN : w + 1 + i ≤ N := by nlinarith
    have hX := not_varies_iff.mp (fun hv => hnv .X (mem_variesSet.mpr ⟨hr, hv⟩))
      (j * p + (w + 1 + i)) (w + 1 + i) hjN hrN (mod_shift j p _ hr) (Nat.mod_eq_of_lt hr)
    have hY := not_varies_iff.mp (fun hv => hnv .Y (mem_variesSet.mpr ⟨hr, hv⟩))
      (j * p + (w + 1 + i)) (w + 1 + i) hjN hrN (mod_shift j p _ hr) (Nat.mod_eq_of_lt hr)
    simp only [word] at hX hY
    rw [show j * p + w + 1 + i = j * p + (w + 1 + i) by ring, hX, hY]
  have hsumj := sum_window X Y (j * p + w) (p - 1 - w)
  have hsum0 := sum_window X Y w (p - 1 - w)
  rw [show j * p + w + (p - 1 - w) = (j + 1) * p - 1 by
    have : (j + 1) * p = j * p + p := by ring
    omega] at hsumj
  rw [show w + (p - 1 - w) = p - 1 by omega, hHp, hHw] at hsum0
  have hS : ∑ i ∈ Finset.range (p - 1 - w), (Y (j * p + w + 1 + i) - X (j * p + w + 1 + i)) =
      ∑ i ∈ Finset.range (p - 1 - w), (Y (w + 1 + i) - X (w + 1 + i)) :=
    Finset.sum_congr rfl fun i hi => hconst i (Finset.mem_range.mp hi)
  rw [hS, hsum0] at hsumj
  omega

/-! ## Non-vacuity

The chart figure of the gluing development, `F = domino ∘_ω E` with `ω` of pitch `3` and width
`2`, has span `N = 2 · 3 + 2 = 8` and exactly two varying labeled residues modulo `3`; the
hypotheses of `two_slots_count`, `slot_phases` and `sample_heights` hold for it. -/

open MarkedInner in
example : IsConnectedSkew (compose domino chartFigureInner) ∧
    span (compose domino chartFigureInner) = 2 * 3 + 2 ∧
    (diagramVariesSet (compose domino chartFigureInner) 3).card = 2 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

open MarkedInner in
example : ∃ (cs : AttachCase) (s t : ℕ),
    diagramVariesSet (compose domino chartFigureInner) 3 = portSlots cs s t ∧
      (1 ≤ s ∧ s ≤ 2 ∧ t < 2) := by
  have hc : IsConnectedSkew (compose domino chartFigureInner) := by decide +kernel
  have hs : span (compose domino chartFigureInner) = 2 * 3 + 2 := by decide +kernel
  obtain ⟨cs, s, t, h1, h2, -, -⟩ := slot_phases (p := 3) (M := 2) (w := 2)
    (closedWord_wordX_wordY hc) (by norm_num) le_rfl (by norm_num) hs
    (by have : (diagramVariesSet (compose domino chartFigureInner) 3).card = 2 := by
          decide +kernel
        exact this.le)
  exact ⟨cs, s, t, h1, h2 (by norm_num)⟩

end SkewRestorationClock.Words
