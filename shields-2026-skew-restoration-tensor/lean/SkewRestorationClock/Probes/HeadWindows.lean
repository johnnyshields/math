/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Probes/HeadWindows.lean (full module, needed by a sibling lane in addition to `freeHeadIsNative_twoMark`)
import SkewRestorationClock.Probes.ThinRun
import SkewRestorationClock.Grid.WindowWords
import SkewRestorationClock.Windows.Statement
import SkewRestorationClock.Words.Transform

/-!
# The end head supports of a matched component from the end windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`: "their first and last `p`-diagonal windows agree in order with those of `H`").

The first window of `Y` is a translate of the first window of `H`: the words of the two agree at
`1, …, p - 1` (`Grid.words_eq_of_firstWindow`), so the supports of the first head agree
(`headSupp_zero_eq`).  The last windows agree: the half-turn exchanges them with the first windows
(`firstWindow_rotate`), and the words of the half-turn are the reflected words, so the supports of the
last heads agree (`headSupp_last_eq`).
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock

theorem content_neg_pair (x : ℤ × ℤ) : content (-x) = -content x := by
  simp [content]; ring

/-- The first window of the half-turn is the half-turn of the last window. -/
theorem firstWindow_rotate {D : Diagram} (hD : D.Nonempty) (p : ℕ) :
    firstWindow p (rotate D) = rotate (Windows.lastWindowP p D) := by
  ext x
  have hm := minContent_rotate hD
  simp only [firstWindow, Windows.lastWindowP, Finset.mem_filter, mem_rotate, hm]
  have hc := content_neg_pair x
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [hc]; omega⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, by rw [hc] at h2; omega⟩

/-- **The first heads of `Y` and `H` have the same supports**, from the first windows. -/
theorem headSupp_zero_eq {Y H : Diagram} (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    {p w : ℕ} (hp : 0 < p) (hw : w < p) (hpY : p ≤ span Y) (hpH : p ≤ span H) {u : ℤ × ℤ}
    (h : firstWindow p Y = translate u (firstWindow p H)) :
    headSupp Y p w 0 = headSupp H p w 0 := by
  have key : ∀ r, r ≤ w → wordX Y r = wordX H r ∧ wordY Y r = wordY H r := by
    intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hr0
    · exact ⟨by rw [wordX_zero, wordX_zero], by rw [wordY_zero, wordY_zero]⟩
    · exact Grid.words_eq_of_firstWindow hY hH hp hpY hpH h r hr0 (by omega)
  ext ⟨ℓ, r⟩
  rw [mem_headSupp_iff, mem_headSupp_iff]
  refine and_congr_right fun hr => ?_
  obtain ⟨k1, k2⟩ := key r (by omega)
  simp only [zero_mul, zero_add]
  cases ℓ <;> simp only [support, k1, k2]

/-- **The last heads of `Y` and `H` have the same supports**, from the last windows. -/
theorem headSupp_last_eq {Y H : Diagram} (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    {p w l M : ℕ} (hp : 0 < p) (hw : w < p) (hlY : span Y = l * p + w) (hMH : span H = M * p + w)
    (hl : 1 ≤ l) (hM : 1 ≤ M) {v : ℤ × ℤ}
    (h : Windows.lastWindowP p Y = translate v (Windows.lastWindowP p H)) :
    headSupp Y p w l = headSupp H p w M := by
  have hpY : p ≤ span Y := by
    have := Nat.mul_le_mul_right p hl; omega
  have hpH : p ≤ span H := by
    have := Nat.mul_le_mul_right p hM; omega
  have hRY := isConnectedSkew_rotate hY
  have hRH := isConnectedSkew_rotate hH
  have hsY : span (rotate Y) = span Y := span_rotate
  have hsH : span (rotate H) = span H := span_rotate
  have hfw : firstWindow p (rotate Y) = translate (-v) (firstWindow p (rotate H)) := by
    rw [firstWindow_rotate hY.2.1, firstWindow_rotate hH.2.1, h, rotate_translate_eq]
  have key := Grid.words_eq_of_firstWindow hRY hRH hp (by omega) (by omega) hfw
  have key' : ∀ r, r ≤ w → wordX Y (l * p + r) = wordX H (M * p + r) ∧
      wordY Y (l * p + r) = wordY H (M * p + r) := by
    intro r hr
    have e1 : span Y - (w - r) = l * p + r := by omega
    have e2 : span H - (w - r) = M * p + r := by omega
    rcases Nat.eq_zero_or_pos (w - r) with h0 | h0
    · have hr' : r = w := by omega
      subst hr'
      have a1 : l * p + r = span Y := by omega
      have a2 : M * p + r = span H := by omega
      rw [a1, a2, wordX_span hY, wordX_span hH, wordY_span hY, wordY_span hH]
      exact ⟨rfl, rfl⟩
    · obtain ⟨kx, ky⟩ := key (w - r) h0 (by omega)
      rw [wordX_rotate hY (by omega), wordX_rotate hH (by omega), e1, e2] at kx
      rw [wordY_rotate hY (by omega), wordY_rotate hH (by omega), e1, e2] at ky
      exact ⟨ky, kx⟩
  ext ⟨ℓ, r⟩
  rw [mem_headSupp_iff, mem_headSupp_iff]
  refine and_congr_right fun hr => ?_
  obtain ⟨k1, k2⟩ := key' r (by omega)
  cases ℓ <;> simp only [support, k1, k2]

end SkewRestorationClock.Ribbon
