/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsSourceReference

/-!
# Actual paired no-tail windows at a live source pole

A singly live pair pays the opposite true cap from the original cap product.
The double-live pair uses two literal connected products. The original paired
sum is never reduced to a comparison of chosen component orders.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Kphys" => PhysicalCoframeField
local notation "PS" => PowerSeries Low
local notation "Mat" K => Matrix (Fin (w + 1)) (Fin (w + 1)) K

private theorem no_tail_pair_grid_bound {N M p j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have hm := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at hm
  omega

private theorem no_tail_pair_grid_band {N p j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

private theorem no_tail_pair_gauge_one (D : Diagram) (α : Low)
    (h₀ : noTailLowerGauge D w α 0 = 1) :
    PowerSeries.constantCoeff (noTailCapSeries (noTailLowerGauge D w α) h₀ : PS) = 1 := by
  change PowerSeries.constantCoeff (PowerSeries.mk (noTailLowerGauge D w α)) = 1
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, h₀]

/-- The actual singly live pair returns the full native tensor in the live
reading and both complete cap coframes. Its zero reading may initially have
arbitrary genuine proper flags. The expected residue is that of the single
actual live source window, with either source ordering. -/
theorem ordinary_no_tail_single_actual_pair {N M p j : ℕ} (D E : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hE : E.diagram = rotate D.diagram)
    (hn : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p) (hj : 0 < j) (hjM : j < M)
    (cD : OrdinaryRibbonGridCuts D.diagram M p w) (cE : OrdinaryRibbonGridCuts E.diagram M p w)
    (vD : NoTailVacant D.diagram w) (vE : NoTailVacant E.diagram w)
    {W V : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w)
    {α : Low} {g : PSˣ} {A : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile V).2) g α A)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile W).2)
    (hCap : ∀ k ≤ w, (directedMarkedCap D.diagram w * directedMarkedCap E.diagram w).coeff k =
      (cellPhysicalCoframe W * cellPhysicalCoframe (rotate W)).coeff k)
    (hLive : oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
    (hZero : oneTailBand E p w j 0 (Fin.last w) = 0)
    (hRef : HasClearedLiveMatrix (noTailTopEval w) α
      (oneTailBand D p w j + oneTailBand E p w j) (-coframeTensor w 1 (P.right * P.left))) :
    HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand D p w j)
        (-coframeTensor w 1 (P.right * P.left)) ∧
      HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand E p w j) 0 ∧
      ∃ (U : Diagram) (d₀ : noTailLowerGauge D.diagram w α 0 = 1)
        (e₀ : noTailLowerGauge E.diagram w α 0 = 1) (B : Mat Kphys)
        (Q : ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2)
          (noTailCapSeries (noTailLowerGauge D.diagram w α) d₀) α B),
        IsConnectedSkew U ∧ span U = w ∧
        (∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
          Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw U k) ∧
        PowerSeries.trunc (w + 1) (noTailCapSeries (noTailLowerGauge D.diagram w α) d₀ : PS) =
          PowerSeries.trunc (w + 1) Q.right ∧
        PowerSeries.trunc (w + 1) (noTailCapSeries (noTailLowerGauge E.diagram w α) e₀ : PS) =
          PowerSeries.trunc (w + 1) Q.left := by
  have h := no_tail_pair_grid_bound hn hp hjM
  have ha : 0 < j * p := Nat.mul_pos hj (by omega)
  have c₀ : HasPhysicalSquareCutBefore D.diagram (j * p) := cD.1 j hj hjM.le
  have c₁ : HasPhysicalSquareCutBefore D.diagram (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using cD.2 j hjM
  have hDcap : HasPhysicalSquareCutBefore D.diagram (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cD.2 0 (by omega)
  have hEcap : HasPhysicalSquareCutBefore E.diagram (w + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cE.2 0 (by omega)
  have hTop := hLive
  rw [no_tail_pair_grid_band D h] at hTop
  obtain ⟨U, d₀, B, hU, hUw, hWord, ⟨Q⟩, hB, hβ⟩ :=
    ordinary_no_tail_live_window_at_selected_root D hD ha hw h c₀ c₁ hDcap vD α hTop
  obtain ⟨e₀, _⟩ := ordinary_no_tail_gauge_lower E (by omega) hEcap vE α
  have hZ := ordinary_no_tail_zero_window_cleared E hn hw hp cE hj hjM α hZero
  have hWarm : noTailPanelMonic (cellProfile W).2 = noTailPanelMonic (cellProfile U).2 :=
    hα.symm.trans hβ
  have hE₀ : noTailLowerGauge (rotate D.diagram) w α 0 = 1 := hE ▸ e₀
  have hC := ordinary_no_tail_live_cap_product Q hU hW hw hUw hWw hWarm vD
    (hE ▸ vE) d₀ hE₀ (by simpa only [← hE] using hCap)
  have hC' : PowerSeries.trunc (w + 1) ((noTailCapSeries (noTailLowerGauge D.diagram w α) d₀ : PS) *
      (noTailCapSeries (noTailLowerGauge E.diagram w α) e₀ : PS)) =
      PowerSeries.trunc (w + 1) (Q.right * Q.left) := by
    simpa only [← hE] using hC
  have hBR : B.map positiveRawEmbedding = oneTailBand D p w j :=
    hB.trans (no_tail_pair_grid_band D h).symm
  have hrefOne : PowerSeries.constantCoeff (P.right * P.left) = 1 := by
    have hr : PowerSeries.constantCoeff P.right = 1 := by
      apply (algebraMap Low Kphys).injective
      simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        physicalCoframe_coeff_zero, map_one] using P.right_coeff 0
    have hl : PowerSeries.constantCoeff P.left = 1 := by
      apply (algebraMap Low Kphys).injective
      simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        physicalCoframe_coeff_zero, map_one] using P.left_coeff 0
    rw [map_mul, hr, hl, mul_one]
  obtain ⟨hR, hGC, hGE⟩ := ordinary_no_tail_single_live_polarization Q hw
    (no_tail_pair_gauge_one D.diagram α d₀) (no_tail_pair_gauge_one E.diagram α e₀)
    (by rw [hBR]) hZ _ hrefOne hRef hC'
  rw [hBR] at hR
  exact ⟨hR, hZ, U, d₀, e₀, B, Q, hU, hUw, hWord, hGC, hGE⟩

/-- At an original double-live pair the two actual complete live tensors
and both own cap coframes return. The two actual panels are not presumed
equal or correctly ordered in advance. -/
theorem ordinary_no_tail_double_actual_pair {N M p j : ℕ} (D E : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hE : IsConnectedSkew E.diagram)
    (hn : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p) (hj : 0 < j) (hjM : j < M)
    (cD : OrdinaryRibbonGridCuts D.diagram M p w) (cE : OrdinaryRibbonGridCuts E.diagram M p w)
    (vD : NoTailVacant D.diagram w) (vE : NoTailVacant E.diagram w)
    {V : Diagram} (hV : IsConnectedSkew V) (hVw : span V = w)
    {α : Low} {g : PSˣ} {A : Mat Kphys}
    (P : ConnectedMarkedPole (profileBetaDiagram (cellProfile V).2) g α A)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile V).2)
    (hLive : oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
    (hLive' : oneTailBand E p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
    (hRef : HasClearedLiveMatrix (noTailTopEval w) α
      (oneTailBand D p w j + oneTailBand E p w j)
      (-(coframeTensor w 1 (P.right * P.left) + coframeTensor w 1 (P.right * P.left)))) :
    HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand D p w j)
      (-coframeTensor w 1 (P.right * P.left)) ∧
    HasClearedLiveMatrix (noTailTopEval w) α (oneTailBand E p w j)
      (-coframeTensor w 1 (P.right * P.left)) ∧
    ∀ R ∈ ({D, E} : Set (NoTailRead N)),
      ∃ (U : Diagram) (r₀ : noTailLowerGauge R.diagram w α 0 = 1) (B : Mat Kphys)
        (Q : ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2)
          (noTailCapSeries (noTailLowerGauge R.diagram w α) r₀) α B),
        IsConnectedSkew U ∧ span U = w ∧
        (∀ k : ℕ, k ≤ w → Xw R.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
          Yw R.diagram ((j * p + k : ℕ) : ℤ) = Yw U k) ∧
        PowerSeries.trunc (w + 1) (noTailCapSeries (noTailLowerGauge R.diagram w α) r₀ : PS) =
          PowerSeries.trunc (w + 1) Q.right := by
  have h := no_tail_pair_grid_bound hn hp hjM
  have ha : 0 < j * p := Nat.mul_pos hj (by omega)
  have local_read (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
      (cs : OrdinaryRibbonGridCuts R.diagram M p w) (hv : NoTailVacant R.diagram w)
      (hT : oneTailBand R p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹) :
      ∃ (U : Diagram) (u₀ : noTailLowerGauge R.diagram w α 0 = 1) (B : Mat Kphys),
        IsConnectedSkew U ∧ span U = w ∧
        (∀ k : ℕ, k ≤ w → Xw R.diagram ((j * p + k : ℕ) : ℤ) = Xw U k ∧
          Yw R.diagram ((j * p + k : ℕ) : ℤ) = Yw U k) ∧
        Nonempty (ConnectedMarkedPole (profileBetaDiagram (cellProfile U).2)
          (noTailCapSeries (noTailLowerGauge R.diagram w α) u₀) α B) ∧
        B.map positiveRawEmbedding = oneTailBand R p w j ∧
        noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2 := by
    have c₀ : HasPhysicalSquareCutBefore R.diagram (j * p) := cs.1 j hj hjM.le
    have c₁ : HasPhysicalSquareCutBefore R.diagram (j * p + (w + 1)) := by
      simpa only [Nat.add_assoc] using cs.2 j hjM
    have cc : HasPhysicalSquareCutBefore R.diagram (w + 1) := by
      simpa only [Nat.zero_mul, Nat.zero_add] using cs.2 0 (by omega)
    rw [no_tail_pair_grid_band R h] at hT ⊢
    exact ordinary_no_tail_live_window_at_selected_root R hR ha hw h c₀ c₁ cc hv α hT
  obtain ⟨U, u₀, B, hU, hUw, hUwrd, ⟨Q⟩, hB, hβ⟩ := local_read D hD cD vD hLive
  obtain ⟨V', v₀, B', hV', hV'w, hV'wrd, ⟨Q'⟩, hB', hβ'⟩ := local_read E hE cE vE hLive'
  have hS : PowerSeries.constantCoeff (P.right * P.left) = 1 := by
    have hr : PowerSeries.constantCoeff P.right = 1 := by
      apply (algebraMap Low Kphys).injective
      simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        physicalCoframe_coeff_zero, map_one] using P.right_coeff 0
    have hl : PowerSeries.constantCoeff P.left = 1 := by
      apply (algebraMap Low Kphys).injective
      simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        physicalCoframe_coeff_zero, map_one] using P.left_coeff 0
    rw [map_mul, hr, hl, mul_one]
  obtain ⟨hD₀, hE₀, hGD, hGE⟩ := ordinary_no_tail_double_live_polarization Q Q' hw
    (no_tail_pair_gauge_one D.diagram α u₀) (no_tail_pair_gauge_one E.diagram α v₀)
    (by rw [hB, hB']) _ hS hRef
    (ordinary_no_tail_live_intrinsic_products hU hV hw hUw hVw Q P (hβ.symm.trans hα))
    (ordinary_no_tail_live_intrinsic_products hV' hV hw hV'w hVw Q' P (hβ'.symm.trans hα))
  rw [hB] at hD₀
  rw [hB'] at hE₀
  refine ⟨hD₀, hE₀, fun R hR => ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rcases hR with rfl | rfl
  · exact ⟨U, u₀, B, Q, hU, hUw, hUwrd, hGD⟩
  · exact ⟨V', v₀, B', Q', hV', hV'w, hV'wrd, hGE⟩

end SkewRestorationBash
