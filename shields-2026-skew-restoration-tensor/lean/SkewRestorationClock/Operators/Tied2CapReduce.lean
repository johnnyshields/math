/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapReduce.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2UniqueCaps

/-!
# The caps of the source from the comparison of the initial head with the neutral head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:unique-end`): "The paired source heads have one terminal occurrence on \([c,w]\),
unchanged in the initial caps: clipping alters only the first component and cannot create this largest
span."

`CapStarts` is the part of that sentence about the initial caps: the starts of the color in the initial
head, in either reading, are those of a neutral internal head except the start at the local position `0`
(the first neutral component is the only one clipping alters, and the components of the initial head in it
are shorter).  `caps_starts_of_capStarts` derives (R1) and (R2) of `UniqueCaps` from `CapStarts`, the
equality of the neutral starts across the internal heads, the one-start count at an internal head
(`hsrc0`) and the orientation (the plain neutral head has no start at its local position `0`, i.e. the
turned one has it): by `turn_indicator` the terminal plain starts are the reflected turned initial starts,
the turned neutral starts are the reflected plain neutral starts, so the terminal starts are the neutral
starts except the one at `c`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The initial head against a neutral internal head.**  The starts of a color in `[0, w]` of the
initial head, in the plain and in the turned reading, are the starts of the neutral head at `j p` except
the start at the local position `0`. -/
def CapStarts {m : ℕ} {C I : Finset (Fin (m + 1))} (e : C ≃ I) (s : Lambda) (p w j : ℕ) : Prop :=
  (∀ y, y ≤ w → (y ∈ startsColor e s ↔ (y ≠ 0 ∧ j * p + y ∈ startsColor e s))) ∧
    (∀ y, y ≤ w → (y ∈ startsColor (turnPair e) s ↔
      (y ≠ 0 ∧ j * p + y ∈ startsColor (turnPair e) s)))

/-- **(R1) and (R2) of `UniqueCaps` from `CapStarts`.** -/
theorem caps_starts_of_capStarts {m w p M σ c j₀ : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {s : Lambda}
    (hs : Prime s) (hCS : ColorSpan s σ) (hσ : σ + c = w) (hc : 0 < c) (hmM : m = M * p + w)
    (hcut : ∀ j, j ≤ M → ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < j * p →
      ((e c' : Fin (m + 1)) : ℕ) < j * p)
    (hcut1 : ∀ c' : C, ((c' : Fin (m + 1)) : ℕ) < w + 1 → ((e c' : Fin (m + 1)) : ℕ) < w + 1)
    (hj₀ : 1 ≤ j₀) (hj₀M : j₀ < M)
    (hN : ∀ j, 1 ≤ j → j < M → ∀ y, y ≤ w → (j * p + y ∈ startsColor e s ↔
      j₀ * p + y ∈ startsColor e s))
    (hsrc : startInd (startsColor e s) p j₀ 0 + startInd (startsColor (turnPair e) s) p j₀ 0 = 1)
    (hor : j₀ * p ∉ startsColor e s)
    (hcap : CapStarts e s p w j₀) :
    c ∈ startsColor e s ∧
      ∀ y, y ≤ w → (M * p + y ∈ startsColor e s ↔ (y ∈ startsColor e s ∧ y ≠ c)) := by
  obtain ⟨hc1, hc2⟩ := hcap
  -- the turned neutral starts are the reflected plain neutral starts
  have hTN : ∀ l, l ≤ w → (j₀ * p + l ∈ startsColor (turnPair e) s ↔
      (l ≤ c ∧ j₀ * p + (c - l) ∈ startsColor e s)) := by
    intro l hl
    have h := turn_indicator he hweak hs hCS (i := j₀) (j := M - j₀) (p := p) (w := w)
      (by rw [hmM]; have : j₀ * p + (M - j₀) * p = M * p := by
            rw [← add_mul]; congr 1; omega
          omega) (by omega) (hcut _ (by omega)) hl
    rw [h, show w - σ = c by omega]
    refine and_congr_right fun hlc => ?_
    exact hN (M - j₀) (by omega) (by omega) _ (by omega)
  -- the terminal starts are the reflected turned initial starts
  have hTI : ∀ l, l ≤ w → (l ∈ startsColor (turnPair e) s ↔
      (l ≤ c ∧ M * p + (c - l) ∈ startsColor e s)) := by
    intro l hl
    have h := turn_indicator he hweak hs hCS (i := 0) (j := M) (p := p) (w := w)
      (by rw [hmM]; simp) (by omega) (hcut _ le_rfl) hl
    simpa [show w - σ = c by omega] using h
  have hc0 : j₀ * p + c ∈ startsColor e s := by
    have h1 : j₀ * p + 0 ∈ startsColor (turnPair e) s := by
      by_contra h
      unfold startInd at hsrc
      simp only [add_zero] at hsrc
      rw [if_neg hor, if_neg (by simpa using h)] at hsrc
      norm_num at hsrc
    have := (hTN 0 (by omega)).mp h1
    simpa using this.2
  refine ⟨(hc1 c (by omega)).mpr ⟨by omega, hc0⟩, fun y hy => ?_⟩
  by_cases hyc : y ≤ c
  · have e1 : M * p + y ∈ startsColor e s ↔ (c - y) ∈ startsColor (turnPair e) s := by
      rw [hTI (c - y) (by omega)]
      simp only [Nat.sub_le, true_and, show c - (c - y) = y by omega]
    rw [e1, hc2 _ (by omega), hc1 y hy]
    have e2 := hTN (c - y) (by omega)
    rw [e2]
    simp only [Nat.sub_le, true_and, show c - (c - y) = y by omega]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun h0 => hor (by simpa [h0] using h2), h2⟩, fun hyc' => h1 (by omega)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨fun h => h3 (by omega), h2⟩
  · have hnot : ¬ (M * p + y ∈ startsColor e s) := by
      intro h
      have := start_add_lt_of_cut he hweak hs hCS h (D := m + 1)
        (fun c' _ => ((e c' : Fin (m + 1))).isLt) (by omega)
      omega
    have hnot2 : ¬ (y ∈ startsColor e s) := by
      intro h
      have := start_add_lt_of_cut he hweak hs hCS h hcut1 (by omega)
      omega
    exact ⟨fun h => absurd h hnot, fun h => absurd h.1 hnot2⟩

end SkewRestorationClock.Operators
