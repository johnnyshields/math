/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitTurned
import SkewRestorationBash.Exit.TwoTailSplitOwnerData

/-!
# The split geometry of the two reader starts of a split-zero source

The forward cap has a reader start at the start `a` of the last end component of the native zero
board (`tts_split_readerStart`), the turned cap at the reflected end `w - b` of the first end
component (`tts_split_readerStart_turned`), and the flag counts of the two pin boards split there
(`tts_split_counts`).  Each of the three theorems chooses its own pair of end components; a placed
weak component is determined by its first coordinate and by its last, so the pairs agree, and the
reader starts `c_f = a`, `c_t = w - b` satisfy `TtsSplitCuts`, `t < c_f` and `w - s < c_t`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- A placed weak component is determined by its first coordinate. -/
theorem placedWeak_last_unique {X Y : Finset ℤ} {a b b' : ℤ} (h : PlacedWeakComponent X Y a b)
    (h' : PlacedWeakComponent X Y a b') : b = b' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h'.interior_pos b h.ordered hlt
    rw [h.after_zero] at this
    exact lt_irrefl _ this
  · have := h.interior_pos b' h'.ordered hgt
    rw [h'.after_zero] at this
    exact lt_irrefl _ this

/-- A placed weak component is determined by its last coordinate. -/
theorem placedWeak_first_unique {X Y : Finset ℤ} {a a' b : ℤ} (h : PlacedWeakComponent X Y a b)
    (h' : PlacedWeakComponent X Y a' b) : a = a' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := h.interior_pos (a' - 1) (by omega) (by have := h'.ordered; omega)
    rw [h'.before_zero] at this
    exact lt_irrefl _ this
  · have := h'.interior_pos (a - 1) (by omega) (by have := h.ordered; omega)
    rw [h.before_zero] at this
    exact lt_irrefl _ this

/-- **The reader starts of a split-zero source and their split geometry.**  The forward cap has the
reader start `c_f = a`, the turned cap the reader start `c_t = w - b`, where `[0, b]` and `[a, w]`
are the end components of the native zero board, `t ≤ b < s`, `b < a < w`; the flag counts of the
forward pin board split before `w + 1 - c_t` and those of the turned pin board before `w + 1 - c_f`.
  -/
theorem tts_split_cuts {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width)
    (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width) :
    ∃ cf ct : Fin (χ.ω.width + 1), ∃ b a : ℤ,
      BlockCorner.ReaderStart A cf ∧ BlockCorner.ReaderStart B ct ∧
      (cf.val : ℤ) = a ∧ (ct.val : ℤ) = (χ.ω.width : ℤ) - b ∧
      t ≤ b ∧ b < s ∧ b < a ∧ a < (χ.ω.width : ℤ) ∧
      t < (cf.val : ℤ) ∧ (χ.ω.width : ℤ) - s < ct.val ∧ TtsSplitCuts χ cf ct := by
  classical
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
    have h := MarkedInner.span_compose hχ.1.1 hω.1
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  obtain ⟨b₀, a₀, hf₀, hl₀, htb₀, hbs₀, hba₀, haw₀, hc1, hc2⟩ :=
    tts_split_counts hχ hW hHH hI hph ht hs0 hnon hz0 hM hspF
  obtain ⟨b₁, a₁, hf₁, hl₁, -, -, -, cF, hcF, hrF⟩ :=
    tts_split_readerStart hχ hW hHH hph ht hs0 hnon hNF A B
  obtain ⟨b₂, a₂, hf₂, hl₂, -, -, -, -, cT, hcT, hrT⟩ :=
    tts_split_readerStart_turned hχ hW hHH hph ht hs0 hnon hNF A B
  have e1 : b₁ = b₀ := placedWeak_last_unique hf₁ hf₀
  have e2 : a₁ = a₀ := placedWeak_first_unique hl₁ hl₀
  have e3 : b₂ = b₀ := placedWeak_last_unique hf₂ hf₀
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hb0 : 0 ≤ b₀ := hf₀.ordered
  have hcF' : (cF.val : ℤ) = a₀ := hcF.trans e2
  have hcT' : (cT.val : ℤ) = (χ.ω.width : ℤ) - b₀ := by rw [hcT, e3]
  refine ⟨cF, cT, b₀, a₀, hrF, hrT, hcF', hcT', htb₀, hbs₀, hba₀, by omega, by omega, by omega, ?_⟩
  have hct : χ.ω.width + 1 - cT.val = b₀.toNat + 1 := by omega
  have hcf : χ.ω.width + 1 - cF.val = χ.ω.width + 1 - a₀.toNat := by omega
  unfold TtsSplitCuts
  rw [hct, hcf]
  exact ⟨hc1, hc2⟩

end SkewRestorationBash
