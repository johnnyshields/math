/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2CapBoard.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2CapReduce
import SkewRestorationClock.Ribbon.NeutralGen
import SkewRestorationClock.Ribbon.NeutralSuffix

/-!
# The initial head against the neutral head: starts of a color of span at least the first component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:suffix`): "All altered flags are then in the first neutral component
\([0,B]\), \(B\ge a\), and all components of \(I\) there have span strictly less than \(B\), since their
columns are positive."

`capStarts_window_boards`: for the head boards `eI` (initial) and `eN` (neutral) with
`Alt (boardFlags eI) (boardFlags eN) a`, the column `0` not selected in `eI`, and a prime color
`s₀` of span `σ` such that the first component `[0, B]` of `eN` has `B ≤ σ`, the starts of `s₀` in `eI` are
the starts of `s₀` in `eN` except the one at `0`.  The restriction `B ≤ σ` excludes the extra earlier
copies of `eq:suffix` (the components of `eI` in `[1, B]` have span at most `B - 1 < σ`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon

open Classical in
/-- **The starts of the initial head are those of the neutral head except `0`.** -/
theorem capStarts_window_boards {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} {eI : CI ≃ II}
    {eN : CN ≃ IN}
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a : ℕ}
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI)
    (hBσ : ∀ B, IsPosComp (boardFlags eN) 0 B → B ≤ σ) :
    ∀ y, y ≤ w → (y ∈ startsColor eI s₀ ↔ (y ≠ 0 ∧ y ∈ startsColor eN s₀)) := by
  have h0st : 0 ∉ startsColor eI s₀ := by
    intro h
    obtain ⟨c, -, hc⟩ := (mem_startsColor eI s₀ 0).mp h
    have h3 : (c : Fin (w + 1)) = 0 := Fin.ext hc
    exact h0I (h3 ▸ c.2)
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [startsColor_eq_of_alt_zero heI hwI heN hwN hs₀ hCS halt h0I]
    intro y _
    constructor
    · intro h; exact ⟨fun h0 => h0st (h0 ▸ h), h⟩
    · intro h; exact h.2
  · obtain ⟨h0N, h0NI⟩ := alt_pos_zero hwI hwN ha halt h0I
    obtain ⟨B, hB⟩ := exists_posComp_zero eN hwN h0N h0NI
    have hBs := hBσ B hB
    have hcol0 : 0 ∉ (boardFlags eI).2 := by
      simp only [boardFlags, Finset.mem_image, not_exists, not_and]
      intro x hx hx0
      exact h0I (by rwa [show x = 0 from Fin.ext hx0] at hx)
    have hI0 : ∀ k, 0 ≤ hAt (boardFlags eI) k := fun k => by
      rw [hAt_boardFlags eI hwI]; exact Int.natCast_nonneg _
    obtain ⟨h1, h2, h3, h4⟩ := suffix_sets (spanDetermined_spanColor s₀) hI0 halt.1 halt.2 hcol0 hB
      (σ, true) (w + 1)
    rw [startsColor_eq_startsOf_span heI hwI hs₀ hCS, startsColor_eq_startsOf_span heN hwN hs₀ hCS]
    obtain ⟨hB0, hN0, hNpos, hNend⟩ := hB
    have haB : a ≤ B := by
      by_contra hlt
      have := halt.1 (B + 1)
      have h1' := hI0 (B + 1)
      simp only [show 1 ≤ B + 1 ∧ B + 1 ≤ a from ⟨by omega, by omega⟩, and_self, ↓reduceIte] at this
      omega
    -- the components of the initial head starting in `[1, B]` end by `B`
    have hI3 : ∀ y b, IsPosComp (boardFlags eI) y b → y ≤ B → b ≤ B := by
      rintro y b ⟨hyb, hy0, hpos, hend⟩ hyB
      by_contra hb
      have h1' := hpos B (by omega) (by omega)
      have h2' := halt.1 (B + 1)
      simp only [show ¬ (1 ≤ B + 1 ∧ B + 1 ≤ a) by omega, ↓reduceIte, add_zero] at h2'
      omega
    intro y hy
    by_cases hyB : y ≤ B
    · constructor
      · intro hyI
        exfalso
        have hy1 := h3 y hyI hyB
        simp only [startsOf, Finset.mem_filter, Finset.mem_range] at hyI
        obtain ⟨-, b, hb, hc⟩ := hyI
        have hb' := hI3 y b hb hyB
        have hspan : spanOf (localFlags (boardFlags eI) y b) = σ := by
          have := congrArg Prod.fst hc
          simpa [spanColor] using this
        rw [spanOf_localFlags hb] at hspan
        have := hb.1
        omega
      · rintro ⟨hy0, hyN⟩
        exact absurd (h2 y hyN hyB) hy0
    · push_neg at hyB
      have := h1 y hyB (by omega)
      rw [this]
      constructor
      · intro h; exact ⟨by omega, h⟩
      · intro h; exact h.2

end SkewRestorationClock.Operators
