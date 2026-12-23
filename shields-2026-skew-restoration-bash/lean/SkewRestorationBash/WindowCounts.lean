/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.StartSeats
import SkewRestorationBash.SelectedPlacedCount
import SkewRestorationBash.BalancedPlacedCounts

/-!
# Native birth starts in a window between square cuts are the placed copies in it

The native birth starts of a connected read in `[a, L)`, with a true square cut before `L`, are
the positions `k ∈ [a, L - 1 - B]` carrying a placed copy of the selected prime of span `B`.  So
the lengths of the window segments of the start list are the private placed counts.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

open Classical in
/-- **The starts in a window are counted by the private placed count.** -/
theorem starts_window_card_eq_privatePlaced {N : ℕ} (R : NoTailRead N)
    (hR : IsConnectedSkew R.diagram) {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} {a L : ℕ} (ha : 0 < a)
    (hL : HasPhysicalSquareCutBefore R.diagram L) :
    ((selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide ((a : ℤ) ≤ x ∧ x < (L : ℤ))).length =
      privatePlacedCount R (CornerGluing.cellSchur D hD.1) a (L - 1 - CornerGluing.span D) := by
  have hnd : ((selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide ((a : ℤ) ≤ x ∧ x < (L : ℤ))).Nodup :=
    (selectedNativeBirthStarts_nodup _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  unfold privatePlacedCount
  refine Finset.card_bij (fun x _ => x.toNat) ?_ ?_ ?_
  · intro x hx
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx
    obtain ⟨hxs, hax, hxL⟩ := hx
    have hseat := selected_start_seat R hR hxs hL hxL
    obtain ⟨i, j, hia, hi0, hja, hpl⟩ := selected_start_placed_span R hR hxs
    have hxn : x.toNat = i.val := by omega
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [hxn]
    exact ⟨⟨by omega, by omega⟩, i.isLt, j, hi0, hpl⟩
  · intro x hx y hy hxy
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hx hy
    change x.toNat = y.toNat at hxy
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Icc] at hk
    obtain ⟨⟨hak, hkL⟩, hkN, j, hk0, hpl⟩ := hk
    have hmem := placed_prime_mem_starts (hD := hD) R hR ⟨k, hkN⟩ j hk0 hpl
    refine ⟨(k : ℤ), ?_, by simp⟩
    simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    refine ⟨hmem, by exact_mod_cast hak, ?_⟩
    have : k + CornerGluing.span D < L ∨ L ≤ 1 + CornerGluing.span D := by omega
    rcases this with h | h
    · exact_mod_cast (by omega : k < L)
    · exfalso
      have : L - 1 - CornerGluing.span D = 0 := by omega
      omega

/-- **The starts below the first cut are counted by the placed count in the cap window.** -/
theorem starts_cap_card_eq_placed {N w : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (hc : HasPhysicalSquareCutBefore R.diagram (w + 1))
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (hBw : CornerGluing.span D ≤ w) :
    ((selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x < (w : ℤ) + 1)).length =
      placedCount R (CornerGluing.cellSchur D hD.1) (w - CornerGluing.span D) := by
  have hfilter : (selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
        (fun x => decide (x < (w : ℤ) + 1)) =
      (selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
        (fun x => decide (x ≤ ((w - CornerGluing.span D : ℕ) : ℤ))) := by
    apply List.filter_congr
    intro a ha
    have hseat := selected_start_cut_iff R hR ha hc
    simp only [decide_eq_decide]
    push_cast [Nat.cast_sub hBw] at hseat ⊢
    omega
  rw [hfilter]
  exact starts_card_eq_placed R hR (w - CornerGluing.span D)

end SkewRestorationBash
