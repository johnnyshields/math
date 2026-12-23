/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsMarkWindows

/-!
# Phases are common to a mark and its carried child

When two marks have the same displacement and lower copy and their cells agree on the first and
last `w + 1` southwest-normalized diagonals, the tail offsets `dLo`, `dHi` agree on the marked
diagonals, so the middle phases `s`, `t` are the same.
-/

namespace SkewRestorationClock

open SkewGluing MarkedInner

theorem diagonals_eq_of_window' {E Y : Diagram} {k : ℤ}
    (h : ∀ x : ℤ × ℤ, content x = k → (x ∈ E ↔ x ∈ Y)) :
    diagLo E k = diagLo Y k ∧ diagHi E k = diagHi Y k := by
  have he : diagRows E k = diagRows Y k := by
    ext i
    simp only [diagRows, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨x, ⟨hx, hk⟩, hi⟩
      exact ⟨x, ⟨(h x hk).mp hx, hk⟩, hi⟩
    · rintro ⟨x, ⟨hx, hk⟩, hi⟩
      exact ⟨x, ⟨(h x hk).mpr hx, hk⟩, hi⟩
  exact ⟨congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.min' hn else 0) he,
    congrArg (fun S : Finset ℤ => if hn : S.Nonempty then S.max' hn else 0) he⟩

theorem minContent_of_sw {D : Diagram} (h : IsConnectedSkew D) (hs : sw D = (0, 0)) :
    minContent D = 0 := by
  have := content_sw h.2.1
  rw [hs] at this
  simpa [content] using this.symm

/-- The end windows give equal tail offsets on every marked diagonal. -/
theorem tail_offsets_eq {α β : MarkedInner} (hα : α.IsLegal)
    (hv : α.v = β.v) (hW : α.W = β.W)
    (M : MarkWindows α.E β.E 0 (span α.E) α.width) {a : ℤ} (h0 : 0 ≤ a)
    (h1 : a ≤ α.widthZ - 1) : β.dLo a = α.dLo a ∧ β.dHi a = α.dHi a := by
  have hm := minContent_of_sw M.conn M.sw_eq
  have hm' := minContent_of_sw M.conn' M.sw_eq'
  have hp : α.period = β.period := by unfold MarkedInner.period; rw [hv]
  have hr : α.rowShift = β.rowShift := by unfold MarkedInner.rowShift; rw [hv]
  have hN : (span α.E : ℤ) = α.period + α.width := hα.1.span_eq
  have hwβ : β.width = α.width := by unfold MarkedInner.width; rw [hW]
  have hwz : α.widthZ = (α.width : ℤ) := rfl
  have hq : 0 ≤ α.period := by
    have := hα.2.2.1.2
    have := hα.2.2.1
    omega
  have hlow (k : ℤ) (hk : 0 ≤ k) (hkw : k ≤ α.width) :
      diagLo α.E k = diagLo β.E k ∧ diagHi α.E k = diagHi β.E k :=
    diagonals_eq_of_window' (fun x hx => M.lower x (by omega) (by omega))
  have hup (k : ℤ) (hk : (span α.E : ℤ) - α.width - 1 ≤ k) (hk' : k ≤ span α.E - 1) :
      diagLo α.E k = diagLo β.E k ∧ diagHi α.E k = diagHi β.E k := by
    apply diagonals_eq_of_window'
    intro x hx
    have := M.upper x (by omega) (by omega)
    rw [SkewGluing.translate_zero] at this
    exact this.symm
  have l0 := hlow a h0 (by omega)
  have h2 := hup (α.period + a) (by omega) (by omega)
  have hl : β.lo a = α.lo a := by
    unfold MarkedInner.lo; rw [hm, hm', zero_add]; exact l0.1.symm
  have hh : β.hi a = α.hi a := by
    unfold MarkedInner.hi; rw [hm, hm', zero_add]; exact l0.2.symm
  have hl2 : β.lo (a + α.period) = α.lo (a + α.period) := by
    unfold MarkedInner.lo; rw [hm, hm', zero_add, add_comm a]; exact h2.1.symm
  have hh2 : β.hi (a + α.period) = α.hi (a + α.period) := by
    unfold MarkedInner.hi; rw [hm, hm', zero_add, add_comm a]; exact h2.2.symm
  constructor
  · unfold MarkedInner.dLo
    rw [← hp, ← hr, hl, hl2]
  · unfold MarkedInner.dHi
    rw [← hp, ← hr, hh, hh2]

/-- The middle phases of the mark are those of its carried child. -/
theorem isPhases_transfer {α β : MarkedInner} (hα : α.IsLegal)
    (hv : α.v = β.v) (hW : α.W = β.W)
    (M : MarkWindows α.E β.E 0 (span α.E) α.width) {s t : ℤ} :
    β.IsPhases s t ↔ α.IsPhases s t := by
  have hwz : β.widthZ = α.widthZ := by
    unfold MarkedInner.widthZ MarkedInner.width; rw [hW]
  unfold MarkedInner.IsPhases
  rw [hwz]
  have e := fun a (h0 : 0 ≤ a) (h1 : a ≤ α.widthZ - 1) => tail_offsets_eq hα hv hW M h0 h1
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr ?_ ?_))))
  · refine forall_congr' fun a => forall_congr' fun h0 => forall_congr' fun h1 => ?_
    unfold MarkedInner.TailLower
    rw [(e a h0 (by omega)).1, (e a h0 (by omega)).2]
  · refine forall_congr' fun a => forall_congr' fun h0 => forall_congr' fun h1 => ?_
    unfold MarkedInner.TailUpper
    rw [(e a h0 (by omega)).1, (e a h0 (by omega)).2]

end SkewRestorationClock
