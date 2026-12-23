/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/NeutralSuffix.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.CapSuffix
import SkewRestorationClock.Ribbon.ColorSpan

/-!
# The suffix statement for the boards of the heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:suffix`): "if the starts of one color in the neutral head are
`z_1 < ⋯ < z_q`, and in `I` are `y_1 < ⋯ < y_{r_0}`, then `y_l = z_{q - r_0 + l}`".

For the local boards of an initial head `eI` and a neutral head `eN` on `Fin (w + 1)` (increasing
weak pairings of the selected squares of the two heads) such that the flags of `eN` are those of
`eI` with column `0` restored and one row added or one column removed (`Alt`, with the table
`alt_HH_Z0`, …, `alt_VH_Z1` of `eq:cap-table`), column `0` is not selected in `eI`, and column `0` is
selected and row `0` is not in `eN`, the sorted start lists of a color of span `σ` satisfy the
suffix relation (`neutral_suffix_lists`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

variable {m : ℕ} {C I : Finset (Fin (m + 1))}

/-- A board with the column `0` selected and the row `0` not selected has a positive component
from `0`. -/
theorem exists_posComp_zero (e : C ≃ I)
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0C : (0 : Fin (m + 1)) ∈ C)
    (h0I : (0 : Fin (m + 1)) ∉ I) : ∃ B, IsPosComp (boardFlags e) 0 B := by
  classical
  set s : C := ⟨0, h0C⟩ with hs
  have hstart : IsStart e s := fun c hc => by simp [hs] at hc
  obtain ⟨cs, hcs, hmax⟩ := (Finset.univ.filter fun d : C => compIdx e d = compIdx e s).exists_max_image
    (fun d => ((e d : Fin (m + 1)) : ℕ)) ⟨s, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hcs hmax
  have hpos : 0 < ((e s : Fin (m + 1)) : ℕ) := by
    by_contra hn
    have : ((e s : Fin (m + 1)) : ℕ) = 0 := by omega
    exact h0I (by
      have h1 : (e s : Fin (m + 1)) = 0 := Fin.ext this
      rw [← h1]; exact (e s).2)
  have hle := hmax s rfl
  refine ⟨((e cs : Fin (m + 1)) : ℕ), (isPosComp_iff e hweak 0 _).mpr
    ⟨s, rfl, hstart, by omega, ⟨cs, hcs, rfl⟩, fun d hd => hmax d hd⟩⟩

open Classical in
/-- **`eq:suffix` for the head boards.** -/
theorem neutral_suffix_lists {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} (eI : CI ≃ II)
    (eN : CN ≃ IN)
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a : ℕ}
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI)
    (h0N : (0 : Fin (w + 1)) ∈ CN) (h0NI : (0 : Fin (w + 1)) ∉ IN) :
    ∀ l : ℕ, 1 ≤ l → l ≤ ((startsColor eI s₀).sort (· ≤ ·)).length →
      ((startsColor eI s₀).sort (· ≤ ·)).length <
        ((startsColor eN s₀).sort (· ≤ ·)).length + l →
      ((startsColor eI s₀).sort (· ≤ ·))[l - 1]? =
        ((startsColor eN s₀).sort (· ≤ ·))[((startsColor eN s₀).sort (· ≤ ·)).length + l -
          ((startsColor eI s₀).sort (· ≤ ·)).length - 1]? := by
  obtain ⟨B, hB⟩ := exists_posComp_zero eN hwN h0N h0NI
  have hcol0 : 0 ∉ (boardFlags eI).2 := by
    simp only [boardFlags, Finset.mem_image, not_exists, not_and]
    intro x hx hx0
    exact h0I (by rwa [show x = 0 from Fin.ext hx0] at hx)
  have hI0 : ∀ k, 0 ≤ hAt (boardFlags eI) k := fun k => by
    rw [hAt_boardFlags eI hwI]; exact Int.natCast_nonneg _
  have := suffix_lists (spanDetermined_spanColor s₀) hI0 halt.1 halt.2 hcol0 hB (σ, true) (w + 1)
  rw [← startsColor_eq_startsOf_span heI hwI hs₀ hCS,
    ← startsColor_eq_startsOf_span heN hwN hs₀ hCS] at this
  exact this

end SkewRestorationClock.Ribbon
