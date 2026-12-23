/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Trail.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ConjIncl
import SkewRestorationClock.Operators.WindowProfile

/-!
# The trailing window of the head `t` from the leading window of the head `M - t`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The terminal interval at sites `0` through `M - 1` is fixed by
reflection."

Under `x ↦ N - x` the columns at the trailing positions `t p + x`, `w - d ≤ x ≤ w`, of the plus
board are the rows at the leading positions `(M - t) p + (w - x)` of the turned board, and the rows of
the plus board at the trailing positions of the turned board are the rows at the leading positions of
the plus board.  `trail_of_rows`: if the rows of the leading window of the head `s = M - t` agree with
those of the head `M`, in both readings, then the columns of the trailing window of the head `t` of
the plus reading, and of the minus reading, are columns of the initial window.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix SkewGluing

/-- **The trailing window of the head `t` from the leading window of the head `M - t`.** -/
theorem trail_of_rows {m M p w d s t : ℕ} (hsum : s + t = M) (hm : m = M * p + w)
    (hdw : d + 1 ≤ w) (hwfull : t * p + (w + 1) ≤ m + 1) (hws : s * p + (d + 1) ≤ m + 1)
    (hwM : M * p + (d + 1) ≤ m + 1) (CH IH : Finset (Fin (m + 1)))
    (R1 : winSel (s * p) d hws IH = winSel (M * p) d hwM IH)
    (R2 : winSel (s * p) d hws (CH.map Fin.revPerm.toEmbedding) =
      winSel (M * p) d hwM (CH.map Fin.revPerm.toEmbedding)) :
    (∀ x : Fin (w + 1), w - d ≤ (x : ℕ) → x ∈ winSel (t * p) w hwfull CH →
        winEmb 0 w (by omega) x ∈ CH) ∧
      (∀ x : Fin (w + 1), w - d ≤ (x : ℕ) →
        x ∈ winSel (t * p) w hwfull (IH.map Fin.revPerm.toEmbedding) →
        winEmb 0 w (by omega) x ∈ IH.map Fin.revPerm.toEmbedding) := by
  have hMp : M * p = s * p + t * p := by rw [← hsum, Nat.add_mul]
  have hb : 0 + (w + 1) ≤ m + 1 := by omega
  refine ⟨fun x hxd hx => ?_, fun x hxd hx => ?_⟩
  · have hxv := x.2
    have h1 : (⟨w - (x : ℕ), by omega⟩ : Fin (d + 1)) ∈
        winSel (s * p) d hws (CH.map Fin.revPerm.toEmbedding) := by
      rw [mem_winSel_iff, mem_natSet_map_rev]
      rw [mem_winSel_iff] at hx
      refine ⟨by omega, ?_⟩
      have e : m - (s * p + (w - (x : ℕ))) = t * p + (x : ℕ) := by omega
      rw [e]; exact hx
    rw [R2, mem_winSel_iff, mem_natSet_map_rev] at h1
    obtain ⟨-, h2⟩ := h1
    have e : m - (M * p + (w - (x : ℕ))) = 0 + (x : ℕ) := by omega
    rw [e] at h2
    exact (Finset.mem_filter.mp ((mem_winSel_iff hb CH x).mpr h2)).2
  · have hxv := x.2
    have h1 : (⟨w - (x : ℕ), by omega⟩ : Fin (d + 1)) ∈ winSel (s * p) d hws IH := by
      rw [mem_winSel_iff]
      rw [mem_winSel_iff, mem_natSet_map_rev] at hx
      obtain ⟨-, hx2⟩ := hx
      have e : s * p + (w - (x : ℕ)) = m - (t * p + (x : ℕ)) := by omega
      rw [e]; exact hx2
    rw [R1, mem_winSel_iff] at h1
    have h3 : 0 + (x : ℕ) ∈ natSet (IH.map Fin.revPerm.toEmbedding) := by
      rw [mem_natSet_map_rev]
      refine ⟨by omega, ?_⟩
      have e : m - (0 + (x : ℕ)) = M * p + (w - (x : ℕ)) := by omega
      rw [e]; simpa using h1
    exact (Finset.mem_filter.mp ((mem_winSel_iff hb _ x).mpr h3)).2

end SkewRestorationClock.Operators
