/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2TrailEq.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2InclZones

/-!
# The trailing flags of a tied head equal the initial ones

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "For `0 ≤ i < M`, the opposite leading words at `M - i` and `M` coincide.
Turning them back identifies the trailing interval at `i` with that at `0`."

`trail_iff_plain`, `trail_iff_turned`: the equality of the selections of the leading windows of the heads
`s = M - t` and `M` in the turned coordinates is the equality of the selected values of the trailing zone
`[w - d, w]` of the heads `t` and `0`, in both directions.  `tied_trail_eq`: for a padded inverse `(CH, IH)`
of the mate board, the four equalities of leading windows at `s` and `M` (plain columns, turned rows
from `tied_cols_eq_corner`; plain rows, turned columns from `tied_rows_eq_corner`) give the trailing
equalities of columns and rows of the heads `t` and `0`, in both readings, for every `1 ≤ t < M`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

theorem trail_iff_plain {m M s t p w d : ℕ} (T : Finset (Fin (m + 1))) (hN : m = M * p + w)
    (hst : s + t = M) (hws : s * p + (d + 1) ≤ m + 1) (hwM : M * p + (d + 1) ≤ m + 1)
    (h : winSel (s * p) d hws (T.map Fin.revPerm.toEmbedding) =
      winSel (M * p) d hwM (T.map Fin.revPerm.toEmbedding)) :
    ∀ x, w - d ≤ x → x ≤ w → (x ∈ natSet T ↔ t * p + x ∈ natSet T) := by
  intro x hx1 hx2
  have hMp : M * p = s * p + t * p := by rw [← Nat.add_mul]; congr 1; omega
  have hy : w - x < d + 1 := by omega
  have key : (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (s * p) d hws (T.map Fin.revPerm.toEmbedding) ↔
      (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (M * p) d hwM (T.map Fin.revPerm.toEmbedding) := by
    rw [h]
  rw [mem_winSel_iff, mem_winSel_iff, mem_natSet_map_rev, mem_natSet_map_rev] at key
  have e1 : m - (s * p + (w - x)) = t * p + x := by omega
  have e2 : m - (M * p + (w - x)) = x := by omega
  simp only [e1, e2] at key
  constructor
  · intro hx
    exact (key.mpr ⟨by omega, hx⟩).2
  · intro hx
    exact (key.mp ⟨by omega, hx⟩).2

theorem trail_iff_turned {m M s t p w d : ℕ} (T : Finset (Fin (m + 1))) (hN : m = M * p + w)
    (hst : s + t = M) (hws : s * p + (d + 1) ≤ m + 1) (hwM : M * p + (d + 1) ≤ m + 1)
    (h : winSel (s * p) d hws T = winSel (M * p) d hwM T) :
    ∀ x, w - d ≤ x → x ≤ w →
      (x ∈ natSet (T.map Fin.revPerm.toEmbedding) ↔
        t * p + x ∈ natSet (T.map Fin.revPerm.toEmbedding)) := by
  intro x hx1 hx2
  have hMp : M * p = s * p + t * p := by rw [← Nat.add_mul]; congr 1; omega
  have hy : w - x < d + 1 := by omega
  have key : (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (s * p) d hws T ↔
      (⟨w - x, hy⟩ : Fin (d + 1)) ∈ winSel (M * p) d hwM T := by
    rw [h]
  rw [mem_winSel_iff, mem_winSel_iff] at key
  rw [mem_natSet_map_rev, mem_natSet_map_rev]
  have e1 : m - (t * p + x) = s * p + (w - x) := by omega
  have e2 : m - x = M * p + (w - x) := by omega
  simp only [e1, e2]
  simp only [Fin.val_mk] at key
  constructor
  · intro hx
    exact ⟨by omega, key.mpr hx.2⟩
  · intro hx
    exact ⟨by omega, key.mp hx.2⟩

/-- **The trailing flags of the head `t` equal those of the head `0`**, columns and rows, in both
readings, from the equal leading windows at the heads `s = M - t` and `M`. -/
theorem tied_trail_eq {m M s t p w d : ℕ} (CH IH : Finset (Fin (m + 1))) (hN : m = M * p + w)
    (hst : s + t = M) (hws : s * p + (d + 1) ≤ m + 1) (hwM : M * p + (d + 1) ≤ m + 1)
    (hcE : winSel (s * p) d hws CH = winSel (M * p) d hwM CH ∧
      winSel (s * p) d hws (IH.map Fin.revPerm.toEmbedding) =
        winSel (M * p) d hwM (IH.map Fin.revPerm.toEmbedding))
    (hrE : winSel (s * p) d hws IH = winSel (M * p) d hwM IH ∧
      winSel (s * p) d hws (CH.map Fin.revPerm.toEmbedding) =
        winSel (M * p) d hwM (CH.map Fin.revPerm.toEmbedding)) :
    ∀ x, w - d ≤ x → x ≤ w →
      ((x ∈ natSet CH ↔ t * p + x ∈ natSet CH) ∧ (x ∈ natSet IH ↔ t * p + x ∈ natSet IH)) ∧
      ((x ∈ natSet (CH.map Fin.revPerm.toEmbedding) ↔
          t * p + x ∈ natSet (CH.map Fin.revPerm.toEmbedding)) ∧
        (x ∈ natSet (IH.map Fin.revPerm.toEmbedding) ↔
          t * p + x ∈ natSet (IH.map Fin.revPerm.toEmbedding))) :=
  fun x h1 h2 => ⟨⟨trail_iff_plain CH hN hst hws hwM hrE.2 x h1 h2,
      trail_iff_plain IH hN hst hws hwM hcE.2 x h1 h2⟩,
    ⟨trail_iff_turned CH hN hst hws hwM hcE.1 x h1 h2,
      trail_iff_turned IH hN hst hws hwM hrE.1 x h1 h2⟩⟩

end SkewRestorationClock.Operators
