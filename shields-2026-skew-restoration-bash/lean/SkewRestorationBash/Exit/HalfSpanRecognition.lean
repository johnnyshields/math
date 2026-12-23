/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellSynchronization

/-!
# Half-span recognition from one coframe (`a22half:recognition`)

Coequal connected diagrams \(Y, E\) of one span \(S\) with \(S \le 2m\) and equal right coframes
modulo \(z^m\) are equal up to translation.  The same holds for the reflected upper coframes,
and a prefix of \(R_Y\) equal to the corresponding prefix of the rotation of \(E\) identifies
\(Y\) with that rotation.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod

/-- Equal profiles give diagrams equal up to translation. -/
theorem eq_translate_of_cellProfile_eq {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (h : cellProfile Y = cellProfile E) : ∃ v, Y = translate v E := by
  obtain ⟨vY, hvY⟩ := hY.exists_translate_cells
  obtain ⟨vE, hvE⟩ := hE.exists_translate_cells
  have hc : (cellProfile Y).2.cells = (cellProfile E).2.cells := by rw [h]
  refine ⟨vY - vE, ?_⟩
  rw [hvE, translate_translate, sub_add_cancel, ← hc]
  exact hvY

/-- **`a22half:recognition`.**  Coequal connected diagrams of one span `S ≤ 2m` whose right
coframes agree modulo `z^m` are equal up to translation. -/
theorem half_span_recognition {Y E : Diagram} (hY : IsConnectedSkew Y) (hE : IsConnectedSkew E)
    (hwhole : cellSchur Y = cellSchur E) {m : ℕ} (hspan : span Y ≤ 2 * m)
    (h : TruncEq m (cellPhysicalCoframe Y) (cellPhysicalCoframe E)) : ∃ v, Y = translate v E := by
  apply eq_translate_of_cellProfile_eq hY hE
  by_contra hn
  obtain ⟨i, _, hi, _, hne, _⟩ := cell_strict_half_of_cellSchur_eq hY hE hwhole hn
  exact hne (h i (by omega))

/-- The reflected upper coframes give the same conclusion. -/
theorem half_span_recognition_upper {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {m : ℕ}
    (hspan : span Y ≤ 2 * m)
    (h : TruncEq m (cellPhysicalCoframe (rotate Y)) (cellPhysicalCoframe (rotate E))) :
    ∃ v, Y = translate v E := by
  have hr := half_span_recognition (isConnectedSkew_rotate hY) (isConnectedSkew_rotate hE)
    (by rw [cellSchur_rotate, cellSchur_rotate]; exact hwhole) (by rw [span_rotate]; exact hspan) h
  obtain ⟨v, hv⟩ := hr
  refine ⟨-v, ?_⟩
  have := congrArg rotate hv
  rw [rotate_rotate, rotate_translate_eq, rotate_rotate] at this
  exact this

/-- The rotation version: a prefix of `R_Y` equal to the same prefix of the rotation of `E`
identifies `Y` with the rotation of `E`. -/
theorem half_span_recognition_rotate {Y E : Diagram} (hY : IsConnectedSkew Y)
    (hE : IsConnectedSkew E) (hwhole : cellSchur Y = cellSchur E) {m : ℕ}
    (hspan : span Y ≤ 2 * m)
    (h : TruncEq m (cellPhysicalCoframe Y) (cellPhysicalCoframe (rotate E))) :
    ∃ v, Y = translate v (rotate E) :=
  half_span_recognition hY (isConnectedSkew_rotate hE) (by rw [cellSchur_rotate]; exact hwhole)
    hspan h

end SkewRestorationBash
