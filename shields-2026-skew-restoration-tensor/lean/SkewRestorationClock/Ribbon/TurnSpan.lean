/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/TurnSpan.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardTurn
import SkewRestorationClock.Ribbon.ColorSpan

/-!
# The starts of the turned board are the reflected starts

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:private-count`): "the two private start lists `v_1, …, v_m` and
`C_* - v_m, …, C_* - v_1`", `C_* = p + w - b`.  For a color of span `σ` (`ColorSpan s₀ σ`) the
starts of the color of the turned board of `e` on `Fin (m + 1)` are exactly `m - σ - a` for the
starts `a` of the color of `e` with `a + σ ≤ m` (`startsColor_turn_iff`); `C_* = m - σ`.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- The end of a positive component is unique. -/
theorem isPosComp_end_unique
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {a b b' : ℕ}
    (h : IsPosComp (boardFlags e) a b) (h' : IsPosComp (boardFlags e) a b') : b = b' := by
  rw [isPosComp_iff_cross e hweak] at h h'
  obtain ⟨h1, -, h3, h4⟩ := h
  obtain ⟨h1', -, h3', h4'⟩ := h'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h3' b (by omega) hlt
    omega
  · have := h3 b' (by omega) hlt
    omega

/-- **Starts of the turned board.**  The starts of the color `s₀` of span `σ` of the turned board are
the reflections `m - σ - a` of the starts `a` of the color of the board (`a + σ ≤ m`). -/
theorem startsColor_turn_iff
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) (a' : ℕ) :
    a' ∈ startsColor (turnPair e) s₀ ↔
      ∃ a ∈ startsColor e s₀, a + σ ≤ m ∧ a' = m - σ - a := by
  classical
  rw [mem_startsColor_turn e he hweak hs₀]
  have hsp := startsColor_eq_startsOf_span he hweak hs₀ hCS
  have hspan : ∀ {a b : ℕ}, IsPosComp (boardFlags e) a b → b - a = spanOf (localFlags (boardFlags e) a b) :=
    fun h => (spanOf_localFlags h).symm
  constructor
  · rintro ⟨hlt, a, ha', hP, hcol⟩
    have hmem : a ∈ startsColor e s₀ := by
      rw [startsColor_eq_startsOf he hweak hs₀]
      unfold startsOf
      simp only [Finset.mem_filter, Finset.mem_range, eq_iff_iff, iff_true]
      exact ⟨by have := hP.1; omega, _, hP, hcol⟩
    have hmem' := hmem
    rw [hsp] at hmem'
    unfold startsOf at hmem'
    simp only [Finset.mem_filter, Finset.mem_range] at hmem'
    obtain ⟨-, b, hPb, hb⟩ := hmem'
    have hbb : b = m - a' := isPosComp_end_unique hweak hPb hP
    simp only [spanColor, Prod.mk.injEq] at hb
    have := hspan hPb
    have hab := hP.1
    refine ⟨a, hmem, by omega, by omega⟩
  · rintro ⟨a, ha, hle, rfl⟩
    have ha' := ha
    rw [hsp] at ha'
    unfold startsOf at ha'
    simp only [Finset.mem_filter, Finset.mem_range] at ha'
    obtain ⟨hlt, b, hPb, hb⟩ := ha'
    simp only [spanColor, Prod.mk.injEq] at hb
    have := hspan hPb
    have hab := hPb.1
    refine ⟨by omega, a, by omega, ?_, ?_⟩
    · rw [show m - (m - σ - a) = b by omega]; exact hPb
    · rw [show m - (m - σ - a) = b by omega]
      simpa using hb.2

/-- **Repetition and reflection of a private start.**  Let `m = M p + w`, `M ≥ 1`, and let a position
`v` of the first private interval repeat on the last one: `v` is a start of the color iff
`(M - 1) p + v` is.  Then, with `C_* = p + w - σ`, the start `v` of the board (with `v + σ ≤ p + w`)
is the reflected start `C_* - v` of the turned board. -/
theorem private_reflect
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s₀ : Lambda} {σ : ℕ}
    (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {M p w v : ℕ} (hm : m = M * p + w) (hM : 1 ≤ M)
    (hrep : v ∈ startsColor e s₀ ↔ (M - 1) * p + v ∈ startsColor e s₀) :
    (v ∈ startsColor e s₀ ∧ v + σ ≤ p + w) ↔
      (p + w - σ - v ∈ startsColor (turnPair e) s₀ ∧ v + σ ≤ p + w) := by
  have hmul : M * p = (M - 1) * p + p := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    simp [Nat.add_mul]
  rw [startsColor_turn_iff he hweak hs₀ hCS]
  constructor
  · rintro ⟨hv, hle⟩
    refine ⟨⟨(M - 1) * p + v, hrep.mp hv, by omega, by omega⟩, hle⟩
  · rintro ⟨⟨a, ha, hle, hv⟩, hle'⟩
    have : a = (M - 1) * p + v := by omega
    subst this
    exact ⟨hrep.mpr ha, hle'⟩

end SkewRestorationClock.Ribbon
