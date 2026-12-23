/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsPhaseTransfer

/-!
# The end windows are invariant under the half-turn

If the southwest normalizations of two connected diagrams agree on the first and last `w + 1`
diagonals, so do the southwest normalizations of their half-turns: the half-turn of a normalized
diagram is the reflection through its northeast cell, which exchanges the two windows, and the
northeast cell is read off the top diagonal common to both.
-/

namespace SkewRestorationClock

open SkewGluing MarkedInner

private theorem normalize_rotate_normalize {D : Diagram} (hD : D.Nonempty) :
    SkewGluing.normalize (SkewGluing.rotate (SkewGluing.normalize D)) =
      SkewGluing.normalize (SkewGluing.rotate D) := by
  unfold SkewGluing.normalize
  conv_lhs => rw [SkewGluing.rotate_translate_eq]
  exact SkewGluing.normalize_translate (hD.image _) _

private theorem mem_normalize_rotate {D : Diagram} (hD : IsConnectedSkew D) (_hs : sw D = (0, 0))
    {x : ℤ × ℤ} :
    x ∈ SkewGluing.normalize (SkewGluing.rotate D) ↔ ne D - x ∈ D := by
  have hr : sw (SkewGluing.rotate D) = -(ne D) := sw_rotate hD
  unfold SkewGluing.normalize
  rw [hr, neg_neg, mem_translate, mem_rotate]
  have : -(x - ne D) = ne D - x := by abel
  rw [this]

theorem windows_rotate {E Y : Diagram} {N w : ℕ}
    (M : MarkWindows (SkewGluing.normalize E) (SkewGluing.normalize Y) 0 N w) :
    MarkWindows (SkewGluing.normalize (SkewGluing.rotate E))
      (SkewGluing.normalize (SkewGluing.rotate Y)) 0 N w := by
  have hE1 : IsConnectedSkew (SkewGluing.normalize E) := M.conn
  have hY1 : IsConnectedSkew (SkewGluing.normalize Y) := M.conn'
  have hEr : IsConnectedSkew (SkewGluing.rotate (SkewGluing.normalize E)) :=
    isConnectedSkew_rotate hE1
  have hYr : IsConnectedSkew (SkewGluing.rotate (SkewGluing.normalize Y)) :=
    isConnectedSkew_rotate hY1
  have hEc : IsConnectedSkew E := by
    have hz := isConnectedSkew_translate (sw E) M.conn
    change IsConnectedSkew (SkewGluing.translate (sw E) (SkewGluing.translate (-(sw E)) E)) at hz
    simpa only [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero] using hz
  have hYc : IsConnectedSkew Y := by
    have hz := isConnectedSkew_translate (sw Y) M.conn'
    change IsConnectedSkew (SkewGluing.translate (sw Y) (SkewGluing.translate (-(sw Y)) Y)) at hz
    simpa only [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero] using hz
  rw [← normalize_rotate_normalize hEc.2.1, ← normalize_rotate_normalize hYc.2.1]
  set E1 := SkewGluing.normalize E with hE1def
  set Y1 := SkewGluing.normalize Y with hY1def
  have hm := minContent_of_sw M.conn M.sw_eq
  have hm' := minContent_of_sw M.conn' M.sw_eq'
  have hspE : (span E1 : ℤ) = maxContent E1 - minContent E1 + 1 := span_eq_of_isConnectedSkew M.conn
  have hspY : (span Y1 : ℤ) = maxContent Y1 - minContent Y1 + 1 := span_eq_of_isConnectedSkew M.conn'
  have hNE : (span E1 : ℤ) = N := by rw [M.span_eq]
  have hNY : (span Y1 : ℤ) = N := by rw [M.span_eq']
  have hmaxE : maxContent E1 = (N : ℤ) - 1 := by omega
  have hmaxY : maxContent Y1 = (N : ℤ) - 1 := by omega
  have hl := M.two_mul_lt
  -- the northeast cells agree
  have hne : ne E1 = ne Y1 := by
    have hlo : diagLo E1 (N - 1 : ℤ) = diagLo Y1 (N - 1 : ℤ) := by
      have : ∀ x : ℤ × ℤ, content x = (N : ℤ) - 1 → (x ∈ E1 ↔ x ∈ Y1) := by
        intro x hx
        have := M.upper x (by omega) (by omega)
        rw [SkewGluing.translate_zero] at this
        exact this.symm
      exact (diagonals_eq_of_window' this).1
    unfold SkewGluing.ne
    rw [hmaxE, hmaxY, hlo]
  have hsE : SkewGluing.sw (SkewGluing.rotate E1) = -(ne E1) := sw_rotate M.conn
  have hsY : SkewGluing.sw (SkewGluing.rotate Y1) = -(ne Y1) := sw_rotate M.conn'
  have hcn : content (ne E1) = (N : ℤ) - 1 := by
    rw [content_ne M.conn.2.1, hmaxE]
  refine ⟨isConnectedSkew_normalize hEr, isConnectedSkew_normalize hYr,
    sw_normalize_eq hEr, sw_normalize_eq hYr, (span_normalize _).trans (by rw [span_rotate]; exact M.span_eq),
    (span_normalize _).trans (by rw [span_rotate]; exact M.span_eq'), M.one_le, M.two_mul_lt, ?_, ?_,
    by simp [content]⟩
  · intro x h0 h1
    rw [mem_normalize_rotate M.conn M.sw_eq, mem_normalize_rotate M.conn' M.sw_eq', ← hne]
    have hc : content (ne E1 - x) = (N : ℤ) - 1 - content x := by
      simp only [content, Prod.fst_sub, Prod.snd_sub]
      have := hcn
      simp only [content] at this
      omega
    have := M.upper (ne E1 - x) (by omega) (by omega)
    rw [SkewGluing.translate_zero] at this
    exact this.symm
  · intro x h0 h1
    rw [SkewGluing.translate_zero, mem_normalize_rotate M.conn M.sw_eq,
      mem_normalize_rotate M.conn' M.sw_eq', ← hne]
    have hc : content (ne E1 - x) = (N : ℤ) - 1 - content x := by
      simp only [content, Prod.fst_sub, Prod.snd_sub]
      have := hcn
      simp only [content] at this
      omega
    exact (M.lower (ne E1 - x) (by omega) (by omega)).symm

theorem interior_rotate_shift (S : Diagram) :
    SkewRibbonPeriod.interior (SkewGluing.rotate S) =
      SkewGluing.translate (-SkewGluing.eCell) (SkewGluing.rotate (SkewRibbonPeriod.interior S)) := by
  ext x
  simp only [SkewRibbonPeriod.interior, Finset.mem_filter, mem_translate, mem_rotate]
  have e1 : -(x - -SkewGluing.eCell) = -(x + SkewGluing.eCell) := by abel
  have e2 : -(x + SkewGluing.eCell) + SkewGluing.eCell = -x := by abel
  rw [e1, e2]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h2, h1⟩

/-- The end windows of the high interior components of `H` give those of `rotate H`, against the
half-turn of the original cells. -/
theorem windows_comps_rotate {η : MarkedInner} {H : Diagram} (hH : IsConnectedSkew H)
    (hwin : ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y →
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width) :
    ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior (SkewGluing.rotate H)), IsConnectedSkew Y →
      η.period.toNat ≤ span Y →
      MarkWindows (SkewGluing.normalize η.rotate.E) (SkewGluing.normalize Y) 0
        (span η.rotate.E) η.rotate.width := by
  intro Y hY hYc hsp
  rw [interior_rotate_shift, SkewGluing.edgeComponents_translate,
    SkewGluing.edgeComponents_rotate] at hY
  obtain ⟨Z1, hZ1, rfl⟩ := Finset.mem_image.mp hY
  obtain ⟨Y'', hY'', rfl⟩ := Finset.mem_image.mp hZ1
  have hY''c : IsConnectedSkew Y'' :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY''
  have hspan : span (SkewGluing.translate (-SkewGluing.eCell) (SkewGluing.rotate Y'')) =
      span Y'' := by rw [span_translate, span_rotate]
  rw [hspan] at hsp
  have M := windows_rotate (hwin Y'' hY'' hY''c hsp)
  have hn : SkewGluing.normalize (SkewGluing.translate (-SkewGluing.eCell)
      (SkewGluing.rotate Y'')) = SkewGluing.normalize (SkewGluing.rotate Y'') :=
    SkewGluing.normalize_translate (hY''c.2.1.image _) _
  rw [hn]
  have hE : η.rotate.E = SkewGluing.rotate η.E := rfl
  rw [hE, span_rotate, MarkedInner.width_rotate]
  exact M

theorem normalize_eq_of_cellProfile_eq {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (h : cellProfile A = cellProfile B) :
    SkewGluing.normalize A = SkewGluing.normalize B := by
  obtain ⟨v, hv⟩ := hA.exists_translate_cells
  obtain ⟨u, hu⟩ := hB.exists_translate_cells
  have hc : (cellProfile A).2.cells = (cellProfile B).2.cells := congrArg (fun q => q.2.cells) h
  have hne : ((cellProfile B).2.cells).Nonempty := by
    rw [← hc]
    by_contra hcon
    rw [Finset.not_nonempty_iff_eq_empty] at hcon
    have := hA.2.1
    rw [hv, hcon] at this
    simp [SkewGluing.translate] at this
  rw [hv, hu, hc, SkewGluing.normalize_translate hne, SkewGluing.normalize_translate hne]

/-- The end windows of one high interior component give those of every high interior component
that has the same profile. -/
theorem windows_all_of_one {η : MarkedInner} {H Y0 : Diagram} (hH : IsConnectedSkew H)
    (hY0 : Y0 ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (hall : ∀ W ∈ edgeComponents (SkewRibbonPeriod.interior H), η.period.toNat ≤ span W →
      cellProfile W = cellProfile Y0)
    (hM : MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y0) 0 (span η.E) η.width) :
    ∀ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y →
      η.period.toNat ≤ span Y →
      MarkWindows (SkewGluing.normalize η.E) (SkewGluing.normalize Y) 0 (span η.E) η.width := by
  intro Y hY hYc hsp
  have hY0c : IsConnectedSkew Y0 :=
    isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY0
  rw [normalize_eq_of_cellProfile_eq hYc hY0c (hall Y hY hsp)]
  exact hM

end SkewRestorationClock
