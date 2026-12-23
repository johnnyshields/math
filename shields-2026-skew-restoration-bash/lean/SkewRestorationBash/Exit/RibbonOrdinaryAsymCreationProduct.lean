/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonOrdinaryAsymE5Chart
import SkewRestorationBash.PureCellSynchronization

/-!
# The paired creation product is the same for the source and the mate

The creation coefficients of the whole inverse are the coefficients of the coframe before the cut,
and the paired product of those coframes is the same for any whole with the source's Schur function.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- The creation coefficients of a whole inverse are the coefficients of the coframe before the
cut, below the cut. -/
theorem creation_coeff_eq_cellCoframe {n : ℕ} (D : NoTailRead n) {L : ℕ} (hL1 : 1 ≤ L)
    (hLn : L ≤ n + 1) (hcut : HasPhysicalSquareCutBefore D.diagram L) {k : ℕ} (hk : k < L) :
    wholeCreationCoefficients (cellProfile D.diagram).2 D.top k =
      positiveRawEmbedding ((cellCoframeBeforeCut D.diagram L).coeff k) := by
  have hc : HasPhysicalSquareCutBefore D.diagram ((L - 1) + 1) := by
    rwa [Nat.sub_add_cancel hL1]
  have h := ordinary_no_tail_gauge_coeff_cut D (w := L - 1) (by omega) hc k (by omega)
  rw [h]
  unfold directedMarkedCap
  rw [Nat.sub_add_cancel hL1]

theorem convCoeff_map_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (A B : R[X]) (m : ℕ) :
    Shields.convCoeff (fun k => f (A.coeff k)) (fun k => f (B.coeff k)) m =
      f ((A * B).coeff m) := by
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => B.coeff i * A.coeff j) m, map_sum]
  unfold Shields.convCoeff
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_comm]

set_option maxHeartbeats 800000 in
/-- The paired creation product through degree `w` is the same for any two wholes with the
Schur function of `η.compose C`. -/
theorem creation_product_eq {F H : Diagram} {n : ℕ} {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C : Diagram} (hC : IsConnectedSkew C) (hC2 : 2 ≤ span C)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hFw : cellSchur F = cellSchur (η.compose C)) (hHw : cellSchur H = cellSchur (η.compose C))
    (hNF : span F = n + 1) (hNH : span H = n + 1) {w : ℕ} (hwp : w < η.period.toNat)
    (hpn : η.period.toNat ≤ n + 1)
    (cF : HasPhysicalSquareCutBefore F η.period.toNat)
    (cFr : HasPhysicalSquareCutBefore (rotate F) η.period.toNat)
    (cH : HasPhysicalSquareCutBefore H η.period.toNat)
    (cHr : HasPhysicalSquareCutBefore (rotate H) η.period.toNat) :
    ∀ m ≤ w,
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile F).2 (oneTailOriginalRead F hF hNF false).top)
        (wholeCreationCoefficients (cellProfile (rotate F)).2
          (oneTailOriginalRead F hF hNF true).top) m =
      Shields.convCoeff
        (wholeCreationCoefficients (cellProfile H).2 (oneTailOriginalRead H hH hNH false).top)
        (wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top) m := by
  intro m hm
  have hp1 : 1 ≤ η.period.toNat := by omega
  have PF := pure_cell_original_retained_product hη hq hC hC2 hF hFw
  have PH := pure_cell_original_retained_product hη hq hC hC2 hH hHw
  have hmp : m < η.period.toNat := by omega
  have e1 := PF m hmp
  have e2 := PH m hmp
  have gF : ∀ k, k < η.period.toNat →
      wholeCreationCoefficients (cellProfile F).2 (oneTailOriginalRead F hF hNF false).top k =
        positiveRawEmbedding ((cellCoframeBeforeCut F η.period.toNat).coeff k) := fun k hk =>
    creation_coeff_eq_cellCoframe (oneTailOriginalRead F hF hNF false) hp1 hpn
      cF hk
  have gFr : ∀ k, k < η.period.toNat →
      wholeCreationCoefficients (cellProfile (rotate F)).2
          (oneTailOriginalRead F hF hNF true).top k =
        positiveRawEmbedding ((cellCoframeBeforeCut (rotate F) η.period.toNat).coeff k) :=
    fun k hk => creation_coeff_eq_cellCoframe (oneTailOriginalRead F hF hNF true) hp1 hpn
      cFr hk
  have gH : ∀ k, k < η.period.toNat →
      wholeCreationCoefficients (cellProfile H).2 (oneTailOriginalRead H hH hNH false).top k =
        positiveRawEmbedding ((cellCoframeBeforeCut H η.period.toNat).coeff k) := fun k hk =>
    creation_coeff_eq_cellCoframe (oneTailOriginalRead H hH hNH false) hp1 hpn
      cH hk
  have gHr : ∀ k, k < η.period.toNat →
      wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top k =
        positiveRawEmbedding ((cellCoframeBeforeCut (rotate H) η.period.toNat).coeff k) :=
    fun k hk => creation_coeff_eq_cellCoframe (oneTailOriginalRead H hH hNH true) hp1 hpn
      cHr hk
  have conv : ∀ (a b : ℕ → CohField) (A B : (PhysicalCoframeField)[X]),
      (∀ k, k ≤ m → a k = positiveRawEmbedding (A.coeff k)) →
      (∀ k, k ≤ m → b k = positiveRawEmbedding (B.coeff k)) →
      Shields.convCoeff a b m = positiveRawEmbedding ((A * B).coeff m) := by
    intro a b A B ha hb
    rw [← convCoeff_map_coeff positiveRawEmbedding A B m]
    unfold Shields.convCoeff
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [ha (m - i) (by omega), hb i (by omega)]
  rw [conv _ _ _ _ (fun k hk => gF k (by omega)) (fun k hk => gFr k (by omega)),
    conv _ _ _ _ (fun k hk => gH k (by omega)) (fun k hk => gHr k (by omega)), e1, e2]

end SkewRestorationBash
