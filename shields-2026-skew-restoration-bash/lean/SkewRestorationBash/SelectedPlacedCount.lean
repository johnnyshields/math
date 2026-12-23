/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SelectedPlaced
import SkewRestorationBash.BirthCount

/-!
# Native birth starts and placed copies count the same positions

A placed copy of the selected prime is a native birth start (`placed_starts_card_le`), and every
native birth start is a placed copy (`selected_start_placed`).  So for every reading the number of
native birth starts at most `m` equals the number of positive positions at most `m` carrying a
placed private copy of the prime.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- The native birth starts are pairwise distinct. -/
theorem selectedNativeBirthStarts_nodup {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} {n : ℕ} (P : CornerGluing.Profile n) :
    (selectedNativeBirthStarts (hD := hD) P).Nodup := by
  rw [List.Nodup, List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h := selected_native_birth_starts_strict (hD := hD) P (i := i + 1) (j := j + 1)
    (by omega) (by omega)
  have e1 : mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (i + 1) =
      (selectedNativeBirthStarts (hD := hD) P)[i] := by
    change (selectedNativeBirthStarts (hD := hD) P).getD i 0 = _
    rw [List.getD_eq_getElem _ _ hi]
  have e2 : mixedBirthAt (selectedNativeBirthStarts (hD := hD) P) (j + 1) =
      (selectedNativeBirthStarts (hD := hD) P)[j] := by
    change (selectedNativeBirthStarts (hD := hD) P).getD j 0 = _
    rw [List.getD_eq_getElem _ _ hj]
  rw [e1, e2] at h
  exact h.ne

open Classical in
/-- **Upper bound on the placed copies.**  The number of native birth starts at most `m` is at
most the number of positive positions at most `m` carrying a placed private copy of the prime. -/
theorem starts_card_le_placed {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} (m : ℕ) :
    ((selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x ≤ (m : ℤ))).length ≤
      ((Finset.range (m + 1)).filter fun i => ∃ (hi : i < N + 1) (j : Fin (N + 1)), 0 < i ∧
        OrdinaryPlacedPrivatePrime R ⟨i, hi⟩ j (CornerGluing.cellSchur D hD.1)).card := by
  set L := (selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x ≤ (m : ℤ)) with hL
  have hnd : L.Nodup := (selectedNativeBirthStarts_nodup _).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  refine Finset.card_le_card_of_injOn (fun x : ℤ => x.toNat) ?_ ?_
  · intro x hx
    have hx' : x ∈ L := List.mem_toFinset.mp hx
    simp only [hL, List.mem_filter, decide_eq_true_eq] at hx'
    obtain ⟨hxs, hxm⟩ := hx'
    obtain ⟨i, j, hix, hi0, hpl⟩ := selected_start_placed R hR hxs
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    have hxn : x.toNat = i.val := by omega
    rw [hxn]
    exact ⟨by omega, i.isLt, j, hi0, hpl⟩
  · intro x hx y hy hxy
    have hx' : x ∈ L := List.mem_toFinset.mp hx
    have hy' : y ∈ L := List.mem_toFinset.mp hy
    have hxp : 0 < x := by
      simp only [hL, List.mem_filter, decide_eq_true_eq] at hx'
      obtain ⟨i, j, hix, hi0, -⟩ := selected_start_placed R hR hx'.1
      omega
    have hyp : 0 < y := by
      simp only [hL, List.mem_filter, decide_eq_true_eq] at hy'
      obtain ⟨i, j, hix, hi0, -⟩ := selected_start_placed R hR hy'.1
      omega
    change x.toNat = y.toNat at hxy
    omega

open Classical in
/-- **Native birth starts and placed copies agree.** -/
theorem starts_card_eq_placed {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} (m : ℕ) :
    ((selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x ≤ (m : ℤ))).length =
      placedCount R (CornerGluing.cellSchur D hD.1) m :=
  le_antisymm (starts_card_le_placed R hR m) (placed_starts_card_le R hR m)

end SkewRestorationBash
