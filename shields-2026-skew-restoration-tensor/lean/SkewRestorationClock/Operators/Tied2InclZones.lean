/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2InclZones.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.ConjIncl
import SkewRestorationClock.Operators.WindowProfile

/-!
# The three zones of a tied window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "Combining the three intervals proves the inclusion."

Value-level lemmas turning the zone statements of `lem:tied` (leading `[0, d]`, middle
`[d + 1, w - d - 1]`, trailing `[w - d, w]`) into one statement on the window.  `zone_trail_plain` and
`zone_trail_turned` read the trailing zone of the heads `t` and `0` as the leading windows of the heads
`s = M - t` and `M` in the turned coordinates.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- The three zones of a window give the inclusion on the whole window. -/
theorem tied_zone_combine {w d t p : ℕ} (hdw : d ≤ w) (S : Finset ℕ)
    (hl : ∀ x, x ≤ d → x ∈ S → t * p + x ∈ S)
    (hmid : ∀ x, d + 1 ≤ x → x + d + 1 ≤ w → x ∈ S → t * p + x ∈ S)
    (htr : ∀ x, w - d ≤ x → x ≤ w → x ∈ S → t * p + x ∈ S) :
    ∀ x, x ≤ w → x ∈ S → t * p + x ∈ S := by
  intro x hx hxS
  by_cases h1 : x ≤ d
  · exact hl x h1 hxS
  · by_cases h2 : x + d + 1 ≤ w
    · exact hmid x (by omega) h2 hxS
    · exact htr x (by omega) hx hxS

/-- The leading zone from an inclusion of window selections. -/
theorem zone_lead {m d t p : ℕ} (T : Finset (Fin (m + 1))) (h0 : 0 + (d + 1) ≤ m + 1)
    (hw : t * p + (d + 1) ≤ m + 1) (h : winSel 0 d h0 T ⊆ winSel (t * p) d hw T) :
    ∀ x, x ≤ d → x ∈ natSet T → t * p + x ∈ natSet T := by
  intro x hx hxT
  have := h (show (⟨x, by omega⟩ : Fin (d + 1)) ∈ winSel 0 d h0 T by
    rw [mem_winSel_iff]; simpa using hxT)
  rw [mem_winSel_iff] at this
  exact this

/-- The middle zone from an equality of window selections. -/
theorem zone_mid {m d w' t p w : ℕ} (T : Finset (Fin (m + 1))) (hww : w = 2 * d + 2 + w')
    (hwi : d + 1 + t * p + (w' + 1) ≤ m + 1) (hw0 : d + 1 + (w' + 1) ≤ m + 1)
    (h : winSel (d + 1 + t * p) w' hwi T = winSel (d + 1) w' hw0 T) :
    ∀ x, d + 1 ≤ x → x + d + 1 ≤ w → x ∈ natSet T → t * p + x ∈ natSet T := by
  intro x hx1 hx2 hxT
  have hx' : x - (d + 1) < w' + 1 := by omega
  have hmem : (⟨x - (d + 1), hx'⟩ : Fin (w' + 1)) ∈ winSel (d + 1) w' hw0 T := by
    rw [mem_winSel_iff]
    have : d + 1 + (x - (d + 1)) = x := by omega
    simpa [this] using hxT
  rw [← h, mem_winSel_iff] at hmem
  have : d + 1 + t * p + (x - (d + 1)) = t * p + x := by omega
  simpa [this] using hmem

/-- The trailing zone of the plain selection from the turned leading windows (rows in the plus reading,
columns in the minus reading, depending on `T`). -/
theorem zone_trail_plain {m M s t p w d : ℕ} (T : Finset (Fin (m + 1))) (hN : m = M * p + w)
    (hst : s + t = M) (hws : s * p + (d + 1) ≤ m + 1) (hwM : M * p + (d + 1) ≤ m + 1)
    (h : winSel (s * p) d hws (T.map Fin.revPerm.toEmbedding) =
      winSel (M * p) d hwM (T.map Fin.revPerm.toEmbedding)) :
    ∀ x, w - d ≤ x → x ≤ w → x ∈ natSet T → t * p + x ∈ natSet T := by
  intro x hx1 hx2 hxT
  have hMp : M * p = s * p + t * p := by rw [← Nat.add_mul]; congr 1; omega
  have hy : w - x < d + 1 := by omega
  have hmem : (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (M * p) d hwM (T.map Fin.revPerm.toEmbedding) := by
    rw [mem_winSel_iff, mem_natSet_map_rev]
    refine ⟨by omega, ?_⟩
    have : m - (M * p + (w - x)) = x := by omega
    simpa [this] using hxT
  rw [← h, mem_winSel_iff, mem_natSet_map_rev] at hmem
  obtain ⟨-, h3⟩ := hmem
  have : m - (s * p + (w - x)) = t * p + x := by omega
  simpa [this] using h3

/-- The trailing zone of the turned selection from the plain leading windows. -/
theorem zone_trail_turned {m M s t p w d : ℕ} (T : Finset (Fin (m + 1))) (hN : m = M * p + w)
    (hst : s + t = M) (hws : s * p + (d + 1) ≤ m + 1) (hwM : M * p + (d + 1) ≤ m + 1)
    (h : winSel (s * p) d hws T = winSel (M * p) d hwM T) :
    ∀ x, w - d ≤ x → x ≤ w → x ∈ natSet (T.map Fin.revPerm.toEmbedding) →
      t * p + x ∈ natSet (T.map Fin.revPerm.toEmbedding) := by
  intro x hx1 hx2 hxT
  have hMp : M * p = s * p + t * p := by rw [← Nat.add_mul]; congr 1; omega
  have hy : w - x < d + 1 := by omega
  rw [mem_natSet_map_rev] at hxT ⊢
  obtain ⟨-, hxT⟩ := hxT
  have hmem : (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (M * p) d hwM T := by
    rw [mem_winSel_iff]
    have : m - x = M * p + (w - x) := by omega
    simpa [this] using hxT
  rw [← h, mem_winSel_iff] at hmem
  refine ⟨by omega, ?_⟩
  have : m - (t * p + x) = s * p + (w - x) := by omega
  simpa [this] using hmem

