/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.CentralActualDiagonals

/-!
# Both literal ends of the original central path

The paired prefix return reads the two true ends in their own directions.
Reflecting the beta coordinates turns the second observation back into
the original directed terminal board. Neither end uses a guessed cap.
-/

namespace SkewRestorationClock

open SkewGluing
open SkewAreaInduction (HasDiscreteInterior profileBetaDiagram_rotate)
open SkewCoframeRigidity.Coframe (rowPos colPos row_zero_eq rowPos_rotation_add colPos_rotation_add)

private theorem reflected_flag_range {n S k : ℕ} (r c : Fin n → ℕ)
    (h : ∀ i, r i + c i.rev = S) (hk : k ≤ S) :
    S - k ∈ Set.range r ↔ k ∈ Set.range c := by
  constructor
  · rintro ⟨i, hi⟩
    have hh := h i
    exact ⟨i.rev, by omega⟩
  · rintro ⟨i, hi⟩
    have hh := h i.rev
    rw [Fin.rev_rev, hi] at hh
    exact ⟨i.rev, by omega⟩

private theorem original_reflected_flags {D : Diagram} (hD : IsConnectedSkew D)
    {k : ℕ} (hk : k ≤ span D) :
    (span D - k ∈ Set.range (rowPos (chartBeta (rotate D))) ↔
      k ∈ Set.range (colPos (chartBeta D))) ∧
    (span D - k ∈ Set.range (colPos (chartBeta (rotate D))) ↔
      k ∈ Set.range (rowPos (chartBeta D))) := by
  have hspan : SkewCoframeRigidity.Coframe.span (chartBeta D) = span D := by
    apply Int.ofNat_injective
    exact (row_zero_eq (chartBeta D) (cellProfile D).2.zeta_last).symm.trans
      (SkewRibbonPeriod.span_eq_xi_zero hD).symm
  unfold chartBeta
  rw [cellProfile_rotate hD, profileBetaDiagram_rotate]
  exact ⟨reflected_flag_range _ _ (fun i => (rowPos_rotation_add (chartBeta D) i).trans hspan) hk,
    reflected_flag_range _ _ (fun i => (colPos_rotation_add (chartBeta D) i).trans hspan) hk⟩

/-- The first and last actual complete central boards of a directed mate
agree literally. The reflected end reads the same synchronized child with
both flags exchanged and in reversed order. -/
theorem original_pure_cell_literal_central_ends {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n d : ℕ} (hTop : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : η.width + 1 + (d + 1) = η.period.toNat)
    (h₀ : (η.width + 1) + (d + 1) ≤ n + 1)
    (h₁ : ((span C - 1) * η.period.toNat + (η.width + 1)) + (d + 1) ≤ n + 1)
    (A : CentralReadingBoard hTop h₀) (B : CentralReadingBoard hTop h₁) :
    A.board = B.board := by
  let p := η.period.toNat
  let w := η.width
  let M := span C
  let L := M - 1
  have hp' : (w + 1) + (d + 1) = p := hp
  have hpcast : (p : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hM₁ : 1 ≤ M := by exact_mod_cast (SkewGluing.span_pos hC)
  have hML : L + 1 = M := Nat.sub_add_cancel hM₁
  have hHSpan : span H = M * p + w := by
    rw [span_eq_of_cellSchur_eq hH (hη.isConnectedSkew_compose hC) hwhole]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [hpcast]
    exact MarkedInner.span_compose hC hη
  obtain ⟨Y, hY, hco, hLeft, hRef⟩ :=
    pure_cell_native_both_endpoint_flags hη hq hC hC₂ hd hne hH hwhole
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hYS : span Y = p + w := by
    rw [span_eq_of_cellSchur_eq hy hη.1.1 hco]
    apply Nat.cast_injective (R := ℤ)
    push_cast
    rw [hpcast]
    exact hη.1.span_eq
  have matchFlags (i : Fin (d + 1)) :
      let q := (w + 1) + i.val
      let k := L * p + (w + 1) + i.val
      (q ∈ Set.range (rowPos (chartBeta H)) ↔ k ∈ Set.range (rowPos (chartBeta H))) ∧
      (q ∈ Set.range (colPos (chartBeta H)) ↔ k ∈ Set.range (colPos (chartBeta H))) := by
    let q := (w + 1) + i.val
    let r := (w + 1) + i.rev.val
    let k := L * p + (w + 1) + i.val
    have hq : q < p := by
      have hi := i.isLt
      dsimp only [q]
      omega
    have hr : r < p := by
      have hi := i.rev.isLt
      dsimp only [r]
      omega
    have hi : d + 1 = i.val + i.rev.val + 1 := by rw [Fin.val_rev]; have := i.isLt; omega
    have haddH : k + r = span H := by
      rw [hHSpan]
      simpa only [k, r, zero_mul, zero_add] using
        reflected_central_coordinates M p w (d + 1) L 0 i.val i.rev.val (by omega)
          (by omega) hi
    have hAddY : q + r = span Y := by
      rw [hYS]
      dsimp only [q, r]
      omega
    have hk : k ≤ span H := by omega
    have hqY : q ≤ span Y := by omega
    have hR₁ := original_reflected_flags hH hk
    have hR₂ := original_reflected_flags hy hqY
    rw [show span H - k = r by omega] at hR₁
    rw [show span Y - q = r by omega] at hR₂
    exact ⟨(hLeft q hq).1.trans (hR₂.2.symm.trans ((hRef r hr).2.symm.trans hR₁.2)),
      (hLeft q hq).2.trans (hR₂.1.symm.trans ((hRef r hr).1.symm.trans hR₁.1))⟩
  apply gap_board_eq_of_complete_flags A.board B.board
  · ext i
    exact (A.rows i).trans ((matchFlags i).1.trans (B.rows i).symm)
  · ext i
    exact (A.cols i).trans ((matchFlags i).2.trans (B.cols i).symm)

end SkewRestorationClock
