/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultiplePacked
import SkewRestorationBash.Exit.MultipleInventory

/-!
# Placed blocks of a given length

The placed blocks `[q, q + S']` of the proper beta diagram of a connected diagram are in bijection
with its interior components of span `S'`, so Schur-equal connected diagrams, and their half-turns,
have the same number of placed blocks of each length.  This is the length-`S'` counterpart of the
count of placed starts in the pure-cell setting.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

open scoped Classical in
/-- The number of placed blocks of length `S'` is the number of interior components of span `S'`. -/
theorem placed_count_eq_component_count {X : Diagram} (hX : IsConnectedSkew X) (S' : ℕ) :
    ((Finset.range (span X)).filter
        (fun q => PlacedPositiveComponent (chartBeta X) q (q + S'))).card =
      ((edgeComponents (interior X)).filter (fun Y => span Y = S')).card := by
  have hI := CornerGluing.IsSkew.interior hX.1
  have hspan : span X = (span X - 1) + 1 := by have := SkewGluing.span_pos hX; omega
  have hoff : ∀ Y ∈ edgeComponents (interior X), minContent X ≤ minContent Y := by
    intro Y hY
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (component_nonempty hY))
    have hxX : x ∈ X := (Finset.mem_filter.mp (component_subset hY hx)).1
    rw [← hxc]
    exact minContent_le (Finset.mem_image.mpr ⟨x, hxX, rfl⟩)
  symm
  apply Finset.card_bij (fun Y _ => (minContent Y - minContent X).toNat)
  · intro Y hY
    obtain ⟨hYm, hs⟩ := Finset.mem_filter.mp hY
    have hpl := cells_component_placed hX hYm
    rw [hs] at hpl
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpl⟩
    have := placed_end_lt hX (n := span X - 1) hspan hpl
    omega
  · intro Y hY Y' hY' h
    obtain ⟨hYm, -⟩ := Finset.mem_filter.mp hY
    obtain ⟨hYm', -⟩ := Finset.mem_filter.mp hY'
    have h1 := hoff Y hYm
    have h2 := hoff Y' hYm'
    refine component_eq_of_minContent_eq hI hYm hYm' ?_
    have : ((minContent Y - minContent X).toNat : ℤ) = ((minContent Y' - minContent X).toNat : ℤ) :=
      by rw [h]
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)] at this
    omega
  · intro q hq
    obtain ⟨-, hpl⟩ := Finset.mem_filter.mp hq
    obtain ⟨m, E, he, en, hS, h1, h2, e, hr, hc⟩ := hpl
    have hSE : SkewCoframeRigidity.Coframe.span E = S' := by omega
    subst hSE
    obtain ⟨Y, hY, -, hspanY, -, hmin⟩ :=
      central_actual_component_of_full_placement hX E he en rfl h1 h2 e hr hc
    refine ⟨Y, Finset.mem_filter.mpr ⟨hY, hspanY⟩, ?_⟩
    rw [hmin]
    simp

open scoped Classical in
theorem component_count_eq_of_schur_eq {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (h : cellSchur X = cellSchur Y) (S' : ℕ) :
    ((edgeComponents (interior X)).filter (fun Z => span Z = S')).card =
      ((edgeComponents (interior Y)).filter (fun Z => span Z = S')).card := by
  have hm := interior_component_spans_eq hX hY h
  have key : ∀ W : Diagram, ((edgeComponents (interior W)).filter (fun Z => span Z = S')).card =
      Multiset.count S' ((edgeComponents (interior W)).val.map span) := by
    intro W
    rw [Multiset.count_map, ← Finset.card_val, Finset.filter_val]
    congr 1
    exact Multiset.filter_congr (fun a _ => eq_comm)
  rw [key, key, hm]

open scoped Classical in
/-- **The mirror count of block lengths.**  Schur-equal connected diagrams and their half-turns
have the same number of placed blocks of every length. -/
theorem placed_block_count_mirror {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (h : cellSchur F = cellSchur H) (S' : ℕ) :
    let N := fun X : Diagram => ((Finset.range (span X)).filter
      (fun q => PlacedPositiveComponent (chartBeta X) q (q + S'))).card
    N H = N F ∧ N (rotate H) = N F ∧ N (rotate F) = N F := by
  intro N
  have hHr := isConnectedSkew_rotate hH
  have hFr := isConnectedSkew_rotate hF
  have e : ∀ X : Diagram, IsConnectedSkew X → N X =
      ((edgeComponents (interior X)).filter (fun Z => span Z = S')).card :=
    fun X hX => placed_count_eq_component_count hX S'
  refine ⟨?_, ?_, ?_⟩
  · rw [e H hH, e F hF]; exact (component_count_eq_of_schur_eq hF hH h S').symm
  · rw [e _ hHr, e F hF]
    exact (component_count_eq_of_schur_eq hF hHr (h.trans (cellSchur_rotate H).symm) S').symm
  · rw [e _ hFr, e F hF]
    exact (component_count_eq_of_schur_eq hF hFr (cellSchur_rotate F).symm S').symm

end SkewRestorationBash
