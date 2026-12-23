/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellH8Assembly

/-!
# The h8 synchronization and gauge prefix at a general grid

The grid-one statements `H8PairedCapSynchronization` and
`h8_original_gauge_prefix_of_shared_admission` compare short coframes below a cut of the whole at
`p`.  At the grid `j` the cut is at `q = j p`, and only coefficients of index `k ≤ w < p ≤ q` enter,
so the same argument holds with the start position `q` separated from the period `p`.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing
open SkewAreaInduction (cellPhysicalCoframe profileBetaDiagram_connected)
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

local notation "PS" => PowerSeries CohField
local notation "Seat" w => Fin (w + 1)
local notation "HeadMat" w => Matrix (Seat w) (Seat w) CohField

/-- Synchronization at the four genuine initial cuts of a start at `q`, with period `p`. -/
structure H8PairedCapSynchronizationAt (F H E Z : Diagram) (q p : ℕ) : Prop where
  source : ∀ k < p, (cellPhysicalCoframe E).coeff k = (cellCoframeBeforeCut F q).coeff k
  source_turn : ∀ k < p,
    (cellPhysicalCoframe (rotate E)).coeff k = (cellCoframeBeforeCut (rotate F) q).coeff k
  mate : ∀ k < p, (cellPhysicalCoframe Z).coeff k = (cellCoframeBeforeCut H q).coeff k
  mate_turn : ∀ k < p,
    (cellPhysicalCoframe (rotate Z)).coeff k = (cellCoframeBeforeCut (rotate H) q).coeff k

/-- Grid one is the case `q = p`. -/
theorem H8PairedCapSynchronizationAt.of_first {F H E Z : Diagram} {p : ℕ}
    (h : H8PairedCapSynchronization F H E Z p) : H8PairedCapSynchronizationAt F H E Z p p :=
  ⟨h.source, h.source_turn, h.mate, h.mate_turn⟩

/-- **The gauge prefix at a general grid.**  The oriented admitted child and a genuine parent cut at
`q ≥ p` compare the actual short coframes. -/
theorem h8_original_gauge_prefix_at
    {D E Z : Diagram} {n p q w : ℕ} (hD : IsConnectedSkew D)
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hwp : w < p) (hpq : p ≤ q) (hw : w ≤ n) (hCut : HasPhysicalSquareCutBefore D q)
    (hShared : ∀ k ≤ w, (cellPhysicalCoframe E).coeff k = (cellPhysicalCoframe Z).coeff k)
    (hSync : ∀ k < p, (cellPhysicalCoframe Z).coeff k = (cellCoframeBeforeCut D q).coeff k)
    (g : PSˣ) (hg : capSeriesGauge w g = markedHeadGauge E w) :
    ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (g : PS) := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P ht
  have hDZ (k : ℕ) (hk : k ≤ w) :
      (cellPhysicalCoframe Z).coeff k = (cellPhysicalCoframe D).coeff k := by
    have h := physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected P) hCut
      (by omega : k < q)
    exact (hSync k (hk.trans_lt hwp)).trans h.symm
  have hN : capSeriesGauge w g = markedHeadGauge D w :=
    hg.trans ((marked_head_gauge_eq hShared).trans (marked_head_gauge_eq hDZ))
  have hM : (capSeriesGauge w g : HeadMat w) =
      Shields.toeplitzLower (wholeCreationCoefficients P ht) (w + 1) := by
    rw [hN]
    exact marked_head_gauge_eq_creation hD ht hw
  intro k hk
  let j : Fin (n + 1) := ⟨k, Nat.lt_succ_of_le (hk.trans hw)⟩
  let i : Seat w := ⟨k, Nat.lt_succ_of_le hk⟩
  have hco := congrFun (retained_coefficients_eq_creation P ht) j.val
  rw [truncated_coefficient_fin] at hco
  change (Shields.toeplitzLower C.coefficients (n + 1) *ᵥ Pi.single 0 1) j = _ at hco
  rw [toeplitz_lower_mulVec_first] at hco
  have he := congrArg (fun A : HeadMat w => A i 0) hM
  change Shields.toeplitzLower (fun l => PowerSeries.coeff l (g : PS)) (w + 1) i 0 =
    Shields.toeplitzLower (wholeCreationCoefficients P ht) (w + 1) i 0 at he
  simp only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero] at he
  exact hco.trans he.symm

end

end SkewRestorationBash
