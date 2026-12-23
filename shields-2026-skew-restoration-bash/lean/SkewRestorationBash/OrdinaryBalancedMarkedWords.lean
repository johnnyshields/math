/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.OrdinaryBalancedSpanning
import SkewRestorationBash.OrdinaryConnectedHeadResidues
import SkewRestorationBash.OrdinaryConnectedWindowWords

/-!
# Literal marked words in the ordinary spanning-zero entrance

The two occupied residues at the second pole determine the actual cap rows in
both readings. The column word of an actual head is the turned row word at the
complementary grid index, not at the same numerical index. This is the marked
return in `rs:balanced-calibration`, not private stationarity.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing
open SkewCofactorIndependence (BetaDiagram)
open SkewRibbonPeriod (betaX betaY mem_betaX_rotate)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe physicalCoframe_coeff_zero
  native_beta_words profileBetaDiagram profileBetaDiagram_rotate profileBetaDiagram_span
  cellPhysicalCoframe physicalCoframeLetters letterOf_physical)
open SkewCoframeRigidity.Coframe (rowSet colSet CohField topQuotientOf coframeOf_eq_uniPoly
  coeff_span seriesOf coframeVecOf properMatrixOf topVecOf)
open SkewRibbonPeriod.Response (iota srcF srcMat srcB srcW srcMat_unit)
open SkewRibbonRecognition.Comparison (cornerIdx dh)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Low
local notation "Kphys" => PhysicalCoframeField
local notation "incl" => (algebraMap Low Kphys)
local notation "Mat" K => Matrix Seat Seat K
local notation "nTrunc" => PowerSeries.trunc (w + 1)

private theorem original_cap_residue_one {D : Diagram} (A : OneTailActualCap D w) (α : Low) :
    PowerSeries.constantCoeff (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) = 1 := by
  have h := live_cap_residue_coeff α A.lowerInverse A.no_zero (0 : Seat)
  rw [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h
  apply (algebraMap Low Kphys).injective
  rw [map_one, h]
  let P := embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols) (A.lowerInverse.map incl)
  have hP (j : Seat) : P 0 j = 0 :=
    embedded_entry_zero _ _ _ _ _ (Or.inl (fun ⟨i, hi⟩ => A.no_zero (hi ▸ i.property)))
  unfold liveCapCreationAtPole
  change creationColumn P _ (Pi.single 0 1) 0 = _
  simp only [creationColumn, Pi.add_apply, Pi.single_eq_same, Matrix.mulVec, dotProduct,
    hP, zero_mul, Finset.sum_const_zero, add_zero]

private theorem connected_pole_factor_units {r : ℕ} {D : BetaDiagram (r + 1)} {g : PSˣ}
    {α : Low} {P : Mat Kphys} (A : ConnectedMarkedPole (w := w) D g α P)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    PowerSeries.constantCoeff ((↑g⁻¹ : PS) * A.right) = 1 ∧
      PowerSeries.constantCoeff (A.left * (g : PS)) = 1 := by
  have hR : PowerSeries.constantCoeff A.right = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using A.right_coeff (0 : Seat)
  have hL : PowerSeries.constantCoeff A.left = 1 := by
    apply (algebraMap Low Kphys).injective
    simpa only [Fin.val_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      physicalCoframe_coeff_zero, map_one] using A.left_coeff (0 : Seat)
  have hi : PowerSeries.constantCoeff (↑g⁻¹ : PS) = 1 := by
    simpa only [map_mul, hg, mul_one, map_one] using
      congrArg (fun W : PS => PowerSeries.constantCoeff W) (Units.inv_mul g)
  exact ⟨by rw [map_mul, hi, hR, one_mul], by rw [map_mul, hL, hg, one_mul]⟩

private theorem connected_pole_intrinsic_unchanged (g : PSˣ) (r l : PS) :
    ((↑g⁻¹ : PS) * r) * (l * (g : PS)) = r * l := by
  calc
    _ = ((↑g⁻¹ : PS) * (g : PS)) * (r * l) := by ring
    _ = _ := by rw [Units.inv_mul, one_mul]

/-- Calibrate the two actual second-pole cap gauges by doubled polarization.
The equal intrinsic products are those of the two connected occurrences;
the occurrences at a common grid index need not be reflections of each other. -/
theorem ordinary_spanning_doubled_right_factors {r₀ r₁ : ℕ}
    {D₀ : BetaDiagram (r₀ + 1)} {D₁ : BetaDiagram (r₁ + 1)} {g₀ g₁ : PSˣ}
    {α : Low} {P₀ P₁ F₀ F₁ : Mat Kphys} (hw : 0 < w)
    (A₀ : ConnectedMarkedPole (w := w) D₀ g₀ α P₀)
    (A₁ : ConnectedMarkedPole (w := w) D₁ g₁ α P₁)
    (hg₀ : PowerSeries.constantCoeff (g₀ : PS) = 1)
    (hg₁ : PowerSeries.constantCoeff (g₁ : PS) = 1)
    (S : PS) (hS : PowerSeries.constantCoeff S = 1)
    (hProd₀ : nTrunc (A₀.right * A₀.left) = nTrunc S)
    (hProd₁ : nTrunc (A₁.right * A₁.left) = nTrunc S)
    (hF₀ : HasClearedLiveMatrix (markedCapRawEval w) α F₀ (-coframeTensor w 1 S))
    (hF₁ : HasClearedLiveMatrix (markedCapRawEval w) α F₁ (-coframeTensor w 1 S))
    (hPair : P₀ + P₁ = F₀ + F₁) :
    nTrunc (g₀ : PS) = nTrunc A₀.right ∧ nTrunc (g₁ : PS) = nTrunc A₁.right := by
  let u₀ := (↑g₀⁻¹ : PS) * A₀.right
  let u₁ := (↑g₁⁻¹ : PS) * A₁.right
  let v₀ := A₀.left * (g₀ : PS)
  let v₁ := A₁.left * (g₁ : PS)
  have hBoth : coframeTensor w u₀ v₀ + coframeTensor w u₁ v₁ = 2 • coframeTensor w 1 S := by
    have h := paired_live_matrix_specialize (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
      α A₀.residue A₁.residue hF₀ hF₁ hPair
    rw [two_smul]
    exact neg_injective (by simpa only [neg_add] using h)
  obtain ⟨hu₀, hv₀⟩ := connected_pole_factor_units A₀ hg₀
  obtain ⟨hu₁, hv₁⟩ := connected_pole_factor_units A₁ hg₁
  have hp₀ : nTrunc (u₀ * v₀) = nTrunc (1 * S) := by
    change nTrunc (((↑g₀⁻¹ : PS) * A₀.right) * (A₀.left * (g₀ : PS))) = _
    rwa [connected_pole_intrinsic_unchanged, one_mul]
  have hp₁ : nTrunc (u₁ * v₁) = nTrunc (1 * S) := by
    change nTrunc (((↑g₁⁻¹ : PS) * A₁.right) * (A₁.left * (g₁ : PS))) = _
    rwa [connected_pole_intrinsic_unchanged, one_mul]
  have ht := trunc_factors_of_normalized_coframe_pair_eq_two w hu₀ hu₁ hv₀ hv₁
    (map_one _) hS two_ne_zero hBoth hp₀ hp₁
  have solve (g : PSˣ) (r : PS) (h : nTrunc ((↑g⁻¹ : PS) * r) = nTrunc 1) :
      nTrunc (g : PS) = nTrunc r := by
    have h' := congrArg (fun p : Polynomial Low => nTrunc ((g : PS) * (p : PS))) h
    simpa only [PowerSeries.trunc_mul_trunc, ← mul_assoc, Units.mul_inv, one_mul, mul_one]
      using h'.symm
  exact ⟨solve g₀ A₀.right ht.1.1, solve g₁ A₁.right ht.2.1⟩

private theorem cap_creation_eq_right_iff {r : ℕ} {D : BetaDiagram (r + 1)}
    {F : Diagram} (A : OneTailActualCap F w) (α : Low) {P : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) D (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P) :
    (liveCapCreationAtPole (incl α) (A.lowerInverse.map incl) =
      fun i : Seat => (physicalCoframe D).coeff i.val) ↔
    nTrunc (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) = nTrunc R.right := by
  have h (i : Seat) : incl (PowerSeries.coeff i.val
        (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS)) =
        liveCapCreationAtPole (incl α) (A.lowerInverse.map incl) i :=
    live_cap_residue_coeff α A.lowerInverse A.no_zero i
  constructor
  · intro hc
    apply Polynomial.ext
    intro k
    by_cases hk : k < w + 1
    · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
      apply (algebraMap Low Kphys).injective
      let i : Seat := ⟨k, hk⟩
      exact ((h i).trans (congrFun hc i)).trans (R.right_coeff i).symm
    · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]
  · intro hc
    funext i
    have e := congrArg (fun p : Polynomial Low => p.coeff i.val) hc
    simp only [PowerSeries.coeff_trunc, ite_eq_left i.isLt] at e
    exact (h i).symm.trans ((congrArg incl e).trans (R.right_coeff i))

/-- Each actual source zero tensor has normalized output one at its own
second pole when the source creation column solves the full zero coframe. -/
theorem ordinary_spanning_source_cleared_tensor {r : ℕ} {D : BetaDiagram (r + 1)}
    {F : Diagram} (A : OneTailActualCap F w) (α : Low) {P : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) D (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P)
    (hCreation : liveCapCreationAtPole (incl α) (A.lowerInverse.map incl) =
      fun i : Seat => (physicalCoframe D).coeff i.val)
    (S : PS) (hProd : nTrunc (R.right * R.left) = nTrunc S) :
    HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w 1 S) :=
  native_live_reference_of_cap_eq (markedCapRawEval w) α P
    (liveCapGaugeResidue α A.lowerInverse A.no_zero) R.right R.left S
    ((cap_creation_eq_right_iff A α R).mp hCreation) hProd R.residue

private theorem connected_pole_intrinsic_coeff {U : Diagram} (hU : IsConnectedSkew U)
    {α : Low} {g : PSˣ} {P : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile U).2) g α P)
    (k : ℕ) (hk : k ≤ w) :
    incl (PowerSeries.coeff k (R.right * R.left)) =
      (cellPhysicalCoframe U * cellPhysicalCoframe (rotate U)).coeff k := by
  have hTurn : physicalCoframe (profileBetaDiagram (cellProfile U).2).rotation =
      cellPhysicalCoframe (rotate U) := by
    have h := congrArg (fun V : Σ n, Profile n => physicalCoframe (profileBetaDiagram V.2))
      (cellProfile_rotate hU)
    change cellPhysicalCoframe (rotate U) =
      physicalCoframe (profileBetaDiagram (cellProfile U).2.rotate) at h
    rw [profileBetaDiagram_rotate] at h
    exact h.symm
  calc
    _ = PowerSeries.coeff k
        (PowerSeries.map incl R.right * PowerSeries.map incl R.left) := by
      rw [← map_mul, PowerSeries.coeff_map]
    _ = PowerSeries.coeff k
        ((cellPhysicalCoframe U : PowerSeries Kphys) *
          (cellPhysicalCoframe (rotate U) : PowerSeries Kphys)) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      have hi : ij.1 < w + 1 := by omega
      have hj : ij.2 < w + 1 := by omega
      simp only [PowerSeries.coeff_map, Polynomial.coeff_coe]
      rw [R.right_coeff (⟨ij.1, hi⟩ : Seat), R.left_coeff (⟨ij.2, hj⟩ : Seat), hTurn]
      rfl
    _ = _ := by rw [← Polynomial.coe_mul, Polynomial.coeff_coe]

/-- Occupied connected boards at the same original monic have the same
whole intrinsic product through the inclusive width in the lower field.
This does not identify their individual gauges. -/
theorem ordinary_spanning_intrinsic_of_original_monic {U V : Diagram}
    (hU : IsConnectedSkew U) (hV : IsConnectedSkew V) (hw : 0 < w)
    (hUw : span U = w) (hVw : span V = w)
    (hMonic : noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2)
    {α : Low} {g h : PSˣ} {P Q : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile U).2) g α P)
    (T : ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile V).2) h α Q) :
    nTrunc (R.right * R.left) = nTrunc (T.right * T.left) := by
  apply Polynomial.ext
  intro k
  by_cases hk : k < w + 1
  · rw [PowerSeries.coeff_trunc, PowerSeries.coeff_trunc, ite_eq_left hk, ite_eq_left hk]
    apply (algebraMap Low Kphys).injective
    have hn := Nat.lt_succ_iff.mp hk
    rw [connected_pole_intrinsic_coeff hU R k hn, connected_pole_intrinsic_coeff hV T k hn]
    exact ordinary_no_tail_same_monic_inclusive hU hV hw hUw hVw hMonic k hn
  · simp only [PowerSeries.coeff_trunc, ite_eq_right hk]

/-- The equality of the observed original corners is an equality of the
intrinsic monics of the two actual connected window reads. Neither local
gauge is compared. -/
theorem ordinary_spanning_matched_original_monic {n₀ n₁ a b : ℕ}
    (L : NoTailRead n₀) (R : NoTailRead n₁)
    (hL : IsConnectedSkew L.diagram) (hR : IsConnectedSkew R.diagram)
    (ha : 0 < a) (hb : 0 < b)
    (aW : a + (w + 1) ≤ n₀ + 1) (bW : b + (w + 1) ≤ n₁ + 1)
    (a₀ : HasPhysicalSquareCutBefore L.diagram a)
    (a₁ : HasPhysicalSquareCutBefore L.diagram (a + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore R.diagram b)
    (b₁ : HasPhysicalSquareCutBefore R.diagram (b + (w + 1)))
    {U V : Diagram} (hU : IsConnectedSkew U) (hV : IsConnectedSkew V)
    (hUw : span U = w) (hVw : span V = w)
    (hUWord : ∀ k : ℕ, k ≤ w →
      Xw L.diagram ((a + k : ℕ) : ℤ) = Xw U k ∧
        Yw L.diagram ((a + k : ℕ) : ℤ) = Yw U k)
    (hVWord : ∀ k : ℕ, k ≤ w →
      Xw R.diagram ((b + k : ℕ) : ℤ) = Xw V k ∧
        Yw R.diagram ((b + k : ℕ) : ℤ) = Yw V k)
    (h : L.Q (strideWindow aW 0) (strideWindow aW (Fin.last w)) =
      R.Q (strideWindow bW 0) (strideWindow bW (Fin.last w))) :
    noTailPanelMonic (cellProfile U).2 = noTailPanelMonic (cellProfile V).2 := by
  have hU₀ := ordinary_no_tail_actual_panel_monic L hL ha aW a₀ a₁ hU hUw hUWord
  have hV₀ := ordinary_no_tail_actual_panel_monic R hR hb bW b₀ b₁ hV hVw hVWord
  exact inv_injective (neg_injective (hU₀.symm.trans (h.trans hV₀)))

private theorem physical_proper_profile_eq {r : ℕ} (P : Profile r) :
    properMatrixOf physicalCoframeLetters (profileBetaDiagram P) =
      srcMat (wholeProperRowFlags P) (wholeProperColFlags P) := by
  apply Matrix.ext
  intro i j
  change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
    (P.xi i.succ - P.zeta j.castSucc) = iota (hh (P.xi i.succ - P.zeta j.castSucc))
  exact letterOf_physical _

/-- The physical connected top quotient equals the actual monic after fixed-unit
inclusion. This keeps the selected root tied to the same raw in the full window. -/
theorem ordinary_spanning_physical_top_monic {r : ℕ} (P : Profile r) :
    positiveRawEmbedding (topQuotientOf physicalCoframeLetters (profileBetaDiagram P)) =
      noTailPanelMonic P := by
  let D := profileBetaDiagram P
  let I := wholeProperRowFlags P
  let J := wholeProperColFlags P
  have hB : topVecOf physicalCoframeLetters D = srcB I := by
    funext i
    change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
      (P.xi i.succ - P.zeta (Fin.last r)) = iota (hh (P.xi i.succ))
    rw [P.zeta_last, sub_zero]
    exact letterOf_physical _
  have h : topQuotientOf physicalCoframeLetters D = profileMonicWhole P := by
    rw [topQuotientOf, coframeOf_eq_uniPoly, seriesOf, coeff_span]
    change SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
        (P.xi 0 - P.zeta (Fin.last r)) +
      (∑ j : Fin r, coframeVecOf physicalCoframeLetters D j *
        SkewCoframeRigidity.Coframe.letterOf physicalCoframeLetters
          (P.xi 0 - P.zeta j.castSucc)) = srcF I J (P.xi 0)
    rw [P.zeta_last, sub_zero]
    have hProper : properMatrixOf physicalCoframeLetters D = srcMat I J :=
      physical_proper_profile_eq P
    simp only [letterOf_physical, coframeVecOf, hProper, hB, Pi.neg_apply,
      srcF, dotProduct, srcW, sub_eq_add_neg]
    rw [← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show J i = P.zeta i.castSucc from rfl]
    change -((srcMat I J)⁻¹ *ᵥ srcB I) i * iota (hh (P.xi 0 + -P.zeta i.castSucc)) =
      -(iota (hh (P.xi 0 + -P.zeta i.castSucc)) * ((srcMat I J)⁻¹ *ᵥ srcB I) i)
    ring
  rw [h, profile_monic_whole_eq_div P (cornerIdx P)
    (Int.toNat_of_nonneg (P.xi_pos 0).le), map_div₀]
  have he (p : Lambda) : positiveRawEmbedding (iota p) = completeIntoCohField p := by
    unfold positiveRawEmbedding
    rw [IsFractionRing.lift_algebraMap]
    rfl
  rw [he, he]
  rfl

/-- Decode the actual selected affine root into the source coframe equation,
and supply its lower proper inverse determinant, from the literal profile. -/
theorem ordinary_spanning_source_root_data {r : ℕ} (P : Profile r) (α : Low)
    (hm : noTailPanelMonic P = noTailTopEval w (Polynomial.X - Polynomial.C α)) :
    (properMatrixOf physicalCoframeLetters (profileBetaDiagram P)).det ≠ 0 ∧
      topQuotientOf physicalCoframeLetters (profileBetaDiagram P) =
        physicalCoframeLetters w - incl α := by
  constructor
  · rw [physical_proper_profile_eq P]
    exact isUnit_iff_ne_zero.mp (srcMat_unit _ _ (SkewRibbonPeriod.kappa_ne_zero_profile P))
  · apply positiveRawEmbedding.injective
    rw [ordinary_spanning_physical_top_monic, hm]
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.X - Polynomial.C α)) = _
    rw [map_sub,
      show markedCapRawEval w (Polynomial.X : Polynomial Low) = physicalCoframeLetters w from
        Polynomial.aeval_X _,
      show markedCapRawEval w (Polynomial.C α) = incl α from
        Polynomial.aeval_C (physicalCoframeLetters w) α]

/-- The literal source cap at the second pole gives the complete calibrated
zero tensor without identifying the mate's shape with the source. -/
theorem ordinary_spanning_source_tensor_of_literal_flags {r : ℕ} {D : BetaDiagram (r + 1)}
    {F : Diagram} (A : OneTailActualCap F w) (α : Low) {P : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) D (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P)
    (hdet : (SkewCoframeRigidity.Coframe.properMatrixOf
      SkewAreaInduction.physicalCoframeLetters D).det ≠ 0)
    (hRoot : SkewCoframeRigidity.Coframe.topQuotientOf
      SkewAreaInduction.physicalCoframeLetters D =
        SkewAreaInduction.physicalCoframeLetters w - incl α)
    (hRows : A.rows.map Fin.valEmbedding ⊆ insert w (rowSet D))
    (hCols : SkewCoframeRigidity.Coframe.colSet D ⊆ A.cols.map Fin.valEmbedding)
    (S : PS) (hProduct : nTrunc (R.right * R.left) = nTrunc S) :
    HasClearedLiveMatrix (markedCapRawEval w) α P (-coframeTensor w 1 S) :=
  ordinary_spanning_source_cleared_tensor A α R
    (ordinary_source_creation_at_pole_of_flag_subsets D R.width α hdet hRoot
      A.physicalBoard.inverse A.no_zero A.physicalBoard.raw_mul_inverse
      A.physicalBoard.inverse_mul_raw hRows hCols) S hProduct

/-- Saturate one actual cap's full row list using its entire right coframe at
its second pole and the rank paid by the first live pole. -/
theorem ordinary_spanning_cap_rows_of_right_factor {r : ℕ} {D : BetaDiagram (r + 1)}
    {F : Diagram} (A : OneTailActualCap F w) (α : Low) {P : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) D (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P)
    (hFirstRank : A.cols.card = r + 1)
    (hRight : nTrunc (liveCapGaugeResidue α A.lowerInverse A.no_zero : PS) = nTrunc R.right) :
    A.rows.map Fin.valEmbedding = insert w (rowSet D) := by
  exact ordinary_spanning_cap_rows_at_pole R.connected R.width (incl α)
    A.physicalBoard.inverse A.no_zero A.physicalBoard.raw_mul_inverse
    A.physicalBoard.inverse_mul_raw hFirstRank ((cap_creation_eq_right_iff A α R).mpr hRight)

/-- The original physical window comparison and the doubled second-pole
observations saturate both actual caps. No cap-product identity between
coframes at opposite numerical grid indices is needed. -/
theorem ordinary_spanning_original_cap_saturation {r₀ r₁ N M p : ℕ}
    {F H : Diagram} {D₀ : BetaDiagram (r₀ + 1)} {D₁ : BetaDiagram (r₁ + 1)}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p) {j : ℕ} (hj : j < M)
    (A₀ : OneTailActualCap H w) (A₁ : OneTailActualCap (rotate H) w)
    (α : Low) {P₀ P₁ F₀ F₁ : Mat Kphys}
    (R₀ : ConnectedMarkedPole (w := w) D₀ (liveCapGaugeResidue α A₀.lowerInverse A₀.no_zero) α P₀)
    (R₁ : ConnectedMarkedPole (w := w) D₁ (liveCapGaugeResidue α A₁.lowerInverse A₁.no_zero) α P₁)
    (rank₀ : A₀.cols.card = r₀ + 1) (rank₁ : A₁.cols.card = r₁ + 1)
    (S : PS) (hS : PowerSeries.constantCoeff S = 1)
    (hProd₀ : nTrunc (R₀.right * R₀.left) = nTrunc S)
    (hProd₁ : nTrunc (R₁.right * R₁.left) = nTrunc S)
    (hF₀ : HasClearedLiveMatrix (markedCapRawEval w) α F₀ (-coframeTensor w 1 S))
    (hF₁ : HasClearedLiveMatrix (markedCapRawEval w) α F₁ (-coframeTensor w 1 S)) :
    let f := oneTailOriginalRead F hF hNF
    let h := oneTailOriginalRead H hH hNH
    P₀.map positiveRawEmbedding = oneTailBand (h false) p w j →
    P₁.map positiveRawEmbedding = oneTailBand (h true) p w j →
    F₀.map positiveRawEmbedding = oneTailBand (f false) p w j →
    F₁.map positiveRawEmbedding = oneTailBand (f true) p w j →
    A₀.rows.map Fin.valEmbedding = insert w (rowSet D₀) ∧
      A₁.rows.map Fin.valEmbedding = insert w (rowSet D₁) := by
  intro f h hp₀ hp₁ hf₀ hf₁
  have hPair : P₀ + P₁ = F₀ + F₁ := by
    apply Matrix.ext
    intro i k
    apply positiveRawEmbedding.injective
    change ((P₀ + P₁).map positiveRawEmbedding) i k = ((F₀ + F₁).map positiveRawEmbedding) i k
    simp only [Matrix.map_add positiveRawEmbedding (map_add positiveRawEmbedding),
      hp₀, hp₁, hf₀, hf₁]
    exact congrArg (fun Q : Mat CohField => Q i k)
      (ordinary_one_tail_original_band_pair hF hH hwhole hNF hNH hN hp hj)
  obtain ⟨ht₀, ht₁⟩ := ordinary_spanning_doubled_right_factors hw R₀ R₁
      (original_cap_residue_one A₀ α) (original_cap_residue_one A₁ α)
      S hS hProd₀ hProd₁ hF₀ hF₁ hPair
  exact ⟨ordinary_spanning_cap_rows_of_right_factor A₀ α R₀ rank₀ ht₀,
    ordinary_spanning_cap_rows_of_right_factor A₁ α R₁ rank₁ ht₁⟩

/-- The actual closed row bit of an interior window is its original retained
row flag. Both endpoints of the marked band are included. -/
theorem ordinary_marked_row_word_of_actual_ranges {N a : ℕ} (H : NoTailRead N)
    (hH : IsConnectedSkew H.diagram) (ha : 0 < a) (h : a + (w + 1) ≤ N + 1)
    (rows : Finset Seat)
    (hr : ∀ x : Seat, strideWindow h x ∈ Set.range (wholeProperRows (cellProfile H.diagram).2 H.top)
      ↔ x ∈ rows) :
    ∀ x : Seat, Xw H.diagram ((a + x.val : ℕ) : ℤ) = 1 ↔ x ∈ rows := by
  intro x
  have hN : (span H.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hH).trans H.top
  have hb : ((a + x.val : ℕ) : ℤ) ≤ span H.diagram := by
    rw [hN]
    exact_mod_cast (strideWindow h x).isLt.le
  have hw := (native_beta_words hH (by positivity : (0 : ℤ) ≤ (a + x.val : ℕ)) hb).1
  have hf := (driver_proper_flags H (strideWindow h x) (by change 0 < a + x.val; omega)).1
  exact hw.symm.trans (hf.symm.trans (hr x))

/-- Actual half-turn exchanges rows and columns at complementary marked
indices, keeping the true physical endpoint convention. -/
theorem ordinary_marked_column_word_turn {H : Diagram} (hH : IsConnectedSkew H)
    {M p j : ℕ} (hspan : span H = M * p + w) (hj : j ≤ M) (x : Seat) :
    Yw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔
      Xw (rotate H) (((M - j) * p + x.rev.val : ℕ) : ℤ) = 1 := by
  have hm : j * p + (M - j) * p = M * p := by
    rw [← Nat.add_mul, Nat.add_comm j (M - j), Nat.sub_add_cancel hj]
  have hxi := x.isLt
  have hxr := x.rev.isLt
  have e : (span H : ℤ) - (((M - j) * p + x.rev.val : ℕ) : ℤ) =
      ((j * p + x.val : ℕ) : ℤ) := by
    rw [hspan, Fin.val_rev]
    omega
  have h₀ : ((j * p + x.val : ℕ) : ℤ) ≤ span H := by rw [hspan]; omega
  have h₁ : (((M - j) * p + x.rev.val : ℕ) : ℤ) ≤ span (rotate H) := by
    rw [span_rotate, hspan]
    omega
  rw [← (native_beta_words hH (by positivity) h₀).2,
    ← (native_beta_words (isConnectedSkew_rotate hH) (by positivity) h₁).1,
    SkewRibbonPeriod.mem_betaX_rotate hH, e]

private theorem reflected_flag_erase (C : Finset Seat) (x t : Seat) :
    x.rev ∈ (C.map Fin.revPerm.toEmbedding).erase t.rev ↔ x ∈ C.erase t := by
  simp only [Finset.mem_erase, Finset.mem_map]
  constructor
  · rintro ⟨hn, i, hi, e⟩
    change i.rev = x.rev at e
    have ex : i = x := Fin.rev_injective e
    exact ⟨fun h => hn (congrArg Fin.rev h), ex ▸ hi⟩
  · intro h
    exact ⟨fun e => h.1 (Fin.rev_injective e), x, h.2, rfl⟩

/-- The saturated actual row at grid `j` and the saturated turned row at
`M-j` give the native zero words on the original mate. There is no hypothesis
of equality between the actual heads at those two grid positions. -/
theorem ordinary_spanning_literal_marked_words {H : Diagram} (hH : IsConnectedSkew H)
    {M p j : ℕ} (hspan : span H = M * p + w) (hj : j ≤ M)
    (liveRows liveCols capRows capOppRows : Finset Seat) (s t : Seat)
    (hRows : capRows = liveRows.erase s)
    (hOpp : capOppRows = (liveCols.map Fin.revPerm.toEmbedding).erase t.rev)
    (hActual : ∀ x : Seat, Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ capRows)
    (hTurned : ∀ x : Seat, Xw (rotate H) (((M - j) * p + x.val : ℕ) : ℤ) = 1 ↔
      x ∈ capOppRows) :
    ∀ x : Seat,
      (Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ liveRows.erase s) ∧
      (Yw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ liveCols.erase t) := by
  intro x
  constructor
  · simpa only [hRows] using hActual x
  · rw [ordinary_marked_column_word_turn hH hspan hj x, hTurned, hOpp]
    exact reflected_flag_erase liveCols x t

/-- A saturated directed cap and the exact row atlas of an occupied original
window return its actual row word, including both marked endpoints. -/
theorem ordinary_spanning_original_row_word {r N a : ℕ} {E : BetaDiagram (r + 1)}
    (H : NoTailRead N) (hH : IsConnectedSkew H.diagram) (ha : 0 < a)
    (haW : a + (w + 1) ≤ N + 1) (capRows actualRows : Finset Seat)
    (hCap : capRows.map Fin.valEmbedding = insert w (rowSet E))
    (hAtlas : actualRows.map Fin.valEmbedding = insert w (rowSet E))
    (hInc : ∀ x : Seat,
      strideWindow haW x ∈ Set.range (wholeProperRows (cellProfile H.diagram).2 H.top)
        ↔ x ∈ actualRows) :
    ∀ x : Seat, Xw H.diagram ((a + x.val : ℕ) : ℤ) = 1 ↔ x ∈ capRows := by
  have hEq : actualRows = capRows := Finset.map_injective Fin.valEmbedding (hAtlas.trans hCap.symm)
  simpa only [hEq] using ordinary_marked_row_word_of_actual_ranges H hH ha haW actualRows hInc

private theorem occupied_row_atlas_image {α : Low} {g : PSˣ} {P : Mat Kphys}
    (S : SecondPoleBorderReceipt (w := w) α g P)
    {D : BetaDiagram (S.size + 1)}
    (hD : D.col (Fin.last S.size) = 0)
    (h : ∀ i, D.row i = ((S.board.rows i.rev).val : ℤ)) :
    (Finset.univ.image S.board.rows).map Fin.valEmbedding = insert w (rowSet D) := by
  have hr (i : Fin S.size) :
      SkewCoframeRigidity.Coframe.rowPos D i = (S.board.rows i.rev.castSucc).val := by
    apply Int.ofNat_inj.mp
    rw [SkewCoframeRigidity.Coframe.rowPos_cast, hD, sub_zero, h, Fin.rev_succ]
  ext k
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    SkewCoframeRigidity.Coframe.rowSet]
  constructor
  · rintro ⟨x, ⟨i, rfl⟩, hx⟩
    change (S.board.rows i).val = k at hx
    revert hx
    refine Fin.lastCases ?_ (fun j hj => ?_) i
    · rw [S.row_last, Fin.val_last]
      exact Or.inl ∘ Eq.symm
    · exact Or.inr ⟨j.rev, by rw [hr, Fin.rev_rev]; exact hj⟩
  · intro h
    rcases h with hk | ⟨i, rfl⟩
    · subst k
      exact ⟨Fin.last w, ⟨Fin.last S.size, S.row_last⟩, rfl⟩
    · refine ⟨S.board.rows i.rev.castSucc, ⟨i.rev.castSucc, rfl⟩, ?_⟩
      exact (hr i).symm

/-- The exact occupied border and its original window incidence identify the
complete directed row word from the saturated cap; no own gauge comparison
is required after the pole has been observed. -/
theorem ordinary_spanning_occupied_row_word {N a : ℕ}
    (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (aW : a + (w + 1) ≤ N + 1) (ha : 0 < a)
    {α : Low} {g : PSˣ} {P : Mat Kphys} (S : SecondPoleBorderReceipt (w := w) α g P)
    (hInc : OccupiedWindowIncidence H aW S) {D : BetaDiagram (S.size + 1)}
    (R : ConnectedMarkedPole (w := w) D g α P)
    (hr : ∀ i, D.row i = ((S.board.rows i.rev).val : ℤ))
    (capRows : Finset Seat) (hCap : capRows.map Fin.valEmbedding = insert w (rowSet D)) :
    ∀ x : Seat, Xw H.diagram ((a + x.val : ℕ) : ℤ) = 1 ↔ x ∈ capRows := by
  apply ordinary_spanning_original_row_word H hH ha aW capRows
    (Finset.univ.image S.board.rows) hCap (occupied_row_atlas_image S R.normalized hr)
  intro x
  exact (hInc x).1.trans (by simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range])

private theorem connected_word_bits {H U : Diagram} (hH : IsConnectedSkew H)
    (hU : IsConnectedSkew U) {a₀ u₀ : ℤ}
    (ha : 0 ≤ a₀) (haN : a₀ ≤ span H) (hu : 0 ≤ u₀) (huN : u₀ ≤ span U)
    (hr : Xw H a₀ = 1 ↔ Xw U u₀ = 1) (hc : Yw H a₀ = 1 ↔ Yw U u₀ = 1) :
    Xw H a₀ = Xw U u₀ ∧ Yw H a₀ = Yw U u₀ := by
  have haR := Xw_bit hH ha haN
  have haC := Yw_bit hH ha haN
  have huR := Xw_bit hU hu huN
  have huC := Yw_bit hU hu huN
  exact ⟨by omega, by omega⟩

/-- A literal connected atlas at a genuine occupied window supplies the two
closed words of its canonical normalized cell diagram. This is the input to
the same-monic intrinsic product comparison, not a native matching premise. -/
theorem ordinary_spanning_occupied_canonical_words {N a : ℕ}
    (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (aW : a + (w + 1) ≤ N + 1) (ha : 0 < a)
    {α : Low} {g : PSˣ} {Z : Mat Kphys} (S : SecondPoleBorderReceipt (w := w) α g Z)
    (hInc : OccupiedWindowIncidence H aW S) {D : BetaDiagram (S.size + 1)}
    (R : ConnectedMarkedPole (w := w) D g α Z)
    (hr : ∀ i, D.row i = ((S.board.rows i.rev).val : ℤ))
    (hc : ∀ i, D.col i = ((S.board.cols i.rev).val : ℤ))
    (P : Profile S.size) (hP : profileBetaDiagram P = D) :
    span P.cells = w ∧
      ∀ k : ℕ, k ≤ w → Xw H.diagram ((a + k : ℕ) : ℤ) = Xw P.cells k ∧
        Yw H.diagram ((a + k : ℕ) : ℤ) = Yw P.cells k := by
  have hspan : span P.cells = w := (profileBetaDiagram_span P).symm.trans (hP.symm ▸ R.width)
  have hFlags := ordinary_occupied_window_flags_of_atlas H aW ha S hInc (profileBetaDiagram P)
    hr hc ⟨rfl, heq_of_eq hP.symm⟩
  refine ⟨hspan, ?_⟩
  intro k hk
  let x : Seat := ⟨k, Nat.lt_succ_iff.mpr hk⟩
  have haN : ((a + k : ℕ) : ℤ) ≤ span H.diagram := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hH, H.top]
    have h := (strideWindow aW x).isLt
    change a + k < N + 1 at h
    exact_mod_cast h.le
  have hkN : (k : ℤ) ≤ span P.cells := by rw [hspan]; exact_mod_cast hk
  have hrow : ((k : ℤ) ∈ Set.range (profileBetaDiagram P).row) ↔ (k : ℤ) ∈ betaX P.cells := by
    rw [SkewRibbonPeriod.betaX, cellProfile_cells]
    simp only [profileBetaDiagram, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  have hcol : ((k : ℤ) ∈ Set.range (profileBetaDiagram P).col) ↔ (k : ℤ) ∈ betaY P.cells := by
    rw [SkewRibbonPeriod.betaY, cellProfile_cells]
    simp only [profileBetaDiagram, Set.mem_range, Finset.mem_image, Finset.mem_univ, true_and]
  have hOriginal := native_beta_words hH (by positivity) haN
  have hNative := native_beta_words P.isConnectedSkew_cells (by positivity) hkN
  exact connected_word_bits hH P.isConnectedSkew_cells (by positivity) haN (by positivity) hkN
    (hOriginal.1.symm.trans ((hFlags x).1.trans (hrow.trans hNative.1)))
    (hOriginal.2.symm.trans ((hFlags x).2.trans (hcol.trans hNative.2)))

private theorem physical_occupied_corner {α : Low} {g : PSˣ} {Z : Mat Kphys}
    (S : SecondPoleBorderReceipt (w := w) α g Z) (hw : 0 < w) :
    Z 0 (Fin.last w) = -(markedCapRawEval w (Polynomial.X - Polynomial.C α))⁻¹ := by
  have hZ := congrArg (fun Q : Mat Kphys => Q 0 (Fin.last w)) S.physical_eq
  have hc := spanning_live_corner (w := w) (I := Fin S.size)
    (markedCapRawEval w) (marked_cap_raw_eval_injective hw)
    S.polynomialGauge S.gauge_one (livePhysicalLowerLetters w) S.rows S.cols
    S.row_anchor S.col_anchor S.lowerInverse S.inverse_law
  rw [S.root] at hc
  exact hZ.trans hc

set_option maxHeartbeats 800000 in
-- The occupied incidence is specialized to the original whole matrix and canonical profile.
/-- The canonical profile behind an actual occupied residue has the observed
original monic. The extremal entry can be read before knowing any native flag. -/
theorem ordinary_spanning_canonical_monic_of_receipt {N a : ℕ}
    (H : NoTailRead N) (hH : IsConnectedSkew H.diagram)
    (aW : a + (w + 1) ≤ N + 1) (ha : 0 < a) (hw : 0 < w)
    (cL : HasPhysicalSquareCutBefore H.diagram a)
    (cR : HasPhysicalSquareCutBefore H.diagram (a + (w + 1)))
    {α : Low} {g : PSˣ} {Z : Mat Kphys} (S : SecondPoleBorderReceipt (w := w) α g Z)
    (hInc : OccupiedWindowIncidence H aW S) {D : BetaDiagram (S.size + 1)}
    (R : ConnectedMarkedPole (w := w) D g α Z)
    (hr : ∀ i, D.row i = ((S.board.rows i.rev).val : ℤ))
    (hc : ∀ i, D.col i = ((S.board.cols i.rev).val : ℤ))
    (P : Profile S.size) (hP : profileBetaDiagram P = D)
    (hMap : Z.map positiveRawEmbedding = H.Q.submatrix (strideWindow aW) (strideWindow aW)) :
    noTailPanelMonic P = noTailTopEval w (Polynomial.X - Polynomial.C α) := by
  obtain ⟨hSpan, hWords⟩ :=
    ordinary_spanning_occupied_canonical_words (N := N) (a := a) H hH aW ha S hInc
      R hr hc P hP
  have hTop : H.Q (strideWindow aW 0) (strideWindow aW (Fin.last w)) =
      -(noTailPanelMonic (cellProfile P.cells).2)⁻¹ :=
    ordinary_no_tail_actual_panel_monic H hH ha aW cL cR P.isConnectedSkew_cells hSpan hWords
  have hMap' := congrArg (fun A : Mat CohField => A 0 (Fin.last w)) hMap
  change positiveRawEmbedding (Z 0 (Fin.last w)) =
    H.Q (strideWindow aW 0) (strideWindow aW (Fin.last w)) at hMap'
  rw [physical_occupied_corner S hw, map_neg, map_inv₀] at hMap'
  change -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹ = _ at hMap'
  have hm := congrArg (fun x : CohField => (-x)⁻¹) (hTop.symm.trans hMap'.symm)
  have hP' := congrArg (fun T : Σ k, Profile k => noTailPanelMonic T.2) (cellProfile_cells P)
  have hM : noTailPanelMonic (cellProfile P.cells).2 =
      noTailTopEval w (Polynomial.X - Polynomial.C α) := by
    simpa only [neg_neg, inv_inv] using hm
  exact hP'.symm.trans hM

private theorem ordinary_spanning_intrinsic_of_canonical_profiles {r s : ℕ}
    (U : Profile r) (V : Profile s) (hw : 0 < w)
    (hUw : span U.cells = w) (hVw : span V.cells = w)
    (hMonic : noTailPanelMonic U = noTailPanelMonic V)
    {α : Low} {g h : PSˣ} {P Q : Mat Kphys}
    (R : ConnectedMarkedPole (w := w) (profileBetaDiagram U) g α P)
    (T : ConnectedMarkedPole (w := w) (profileBetaDiagram V) h α Q) :
    nTrunc (R.right * R.left) = nTrunc (T.right * T.left) := by
  let Contract (A B : Σ k, Profile k) : Prop :=
    noTailPanelMonic A.2 = noTailPanelMonic B.2 →
    ∀ (L : ConnectedMarkedPole (w := w) (profileBetaDiagram A.2) g α P)
      (S : ConnectedMarkedPole (w := w) (profileBetaDiagram B.2) h α Q),
      nTrunc (L.right * L.left) = nTrunc (S.right * S.left)
  have hc : Contract (cellProfile U.cells) (cellProfile V.cells) := by
    intro hM L S
    exact ordinary_spanning_intrinsic_of_original_monic U.isConnectedSkew_cells
      V.isConnectedSkew_cells hw hUw hVw hM L S
  have he : Contract (cellProfile U.cells) (cellProfile V.cells) = Contract ⟨r, U⟩ ⟨s, V⟩ :=
    congrArg₂ Contract (cellProfile_cells U) (cellProfile_cells V)
  exact (he.mp hc) hMonic R T

/-- A window whose actual corner is the full negative reciprocal at this
physical root cannot be a regular member of the same observation. -/
theorem ordinary_spanning_full_corner_excludes_regular (hw : 0 < w) (α : Low)
    {Q : Mat CohField}
    (hQ : Q 0 (Fin.last w) = -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹)
    (h : HasClearedLiveMatrix (noTailTopEval w) α Q 0) : False := by
  let e := noTailTopEval w
  let δ : Polynomial Low := Polynomial.X - Polynomial.C α
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hδ : e δ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  obtain ⟨N, d, hd, heval, hpole⟩ := h
  have hn := congrArg (fun M : Mat CohField => M 0 (Fin.last w)) heval
  change e (N 0 (Fin.last w)) = e d * (e δ * Q 0 (Fin.last w)) at hn
  have hN : N 0 (Fin.last w) = -d := by
    apply he
    rw [hn, hQ]
    change e d * (e δ * -(e δ)⁻¹) = e (-d)
    rw [mul_neg, mul_inv_cancel₀ hδ, mul_neg, mul_one, map_neg]
  have hz := congrArg (fun M : Mat Low => M 0 (Fin.last w)) hpole
  change (N 0 (Fin.last w)).eval α = (d.eval α • (0 : Mat Low)) 0 (Fin.last w) at hz
  simp only [hN, Polynomial.eval_neg, smul_zero, Matrix.zero_apply, neg_eq_zero] at hz
  exact hd hz

/-- A genuine doubled second-pole site supplies the complete original row word
in each reader. The actual connected profiles, their common monic, and their
intrinsic products are recovered from the occupied borders, not assumed native. -/
theorem ordinary_spanning_selected_interior_rows {r N M p j : ℕ}
    {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (hj : 0 < j) (hjM : j < M) (aW : j * p + (w + 1) ≤ N + 1)
    (c₀ : OrdinaryRibbonGridCuts H M p w) (c₁ : OrdinaryRibbonGridCuts (rotate H) M p w)
    (A₀ : OneTailActualCap H w) (A₁ : OneTailActualCap (rotate H) w)
    (rank₀ : A₀.cols.card = r + 1) (rank₁ : A₁.cols.card = r + 1)
    (α : Low) {P₀ P₁ F₀ F₁ : Mat Kphys} {g : PSˣ}
    (T₀ : SecondPoleBorderReceipt (w := w) α (liveCapGaugeResidue α A₀.lowerInverse A₀.no_zero) P₀)
    (T₁ : SecondPoleBorderReceipt (w := w) α (liveCapGaugeResidue α A₁.lowerInverse A₁.no_zero) P₁)
    (U : Profile r) (R : ConnectedMarkedPole (w := w) (profileBetaDiagram U) g α F₀)
    (hSourceMonic : noTailPanelMonic U = noTailTopEval w (Polynomial.X - Polynomial.C α))
    (S : PS) (hS : PowerSeries.constantCoeff S = 1) (hProd : nTrunc (R.right * R.left) = nTrunc S)
    (hF₀ : HasClearedLiveMatrix (markedCapRawEval w) α F₀ (-coframeTensor w 1 S))
    (hF₁ : HasClearedLiveMatrix (markedCapRawEval w) α F₁ (-coframeTensor w 1 S)) :
    let h := oneTailOriginalRead H hH hNH
    let f := oneTailOriginalRead F hF hNF
    OccupiedWindowIncidence (h false) aW T₀ →
    OccupiedWindowIncidence (h true) aW T₁ →
    P₀.map positiveRawEmbedding = oneTailBand (h false) p w j →
    P₁.map positiveRawEmbedding = oneTailBand (h true) p w j →
    F₀.map positiveRawEmbedding = oneTailBand (f false) p w j →
    F₁.map positiveRawEmbedding = oneTailBand (f true) p w j →
    (∀ x : Seat, Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ A₀.rows) ∧
    (∀ x : Seat, Xw (rotate H) ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ A₁.rows) := by
  intro h f hInc₀ hInc₁ hp₀ hp₁ hf₀ hf₁
  obtain ⟨D₀, dr₀, dc₀, ⟨R₀⟩⟩ := ordinary_connected_atlas_of_occupied_window hw T₀
  obtain ⟨D₁, dr₁, dc₁, ⟨R₁⟩⟩ := ordinary_connected_atlas_of_occupied_window hw T₁
  obtain ⟨V₀, hD₀, _⟩ := ordinary_normalized_connected_atlas_profile D₀ R₀.connected R₀.normalized
  obtain ⟨V₁, hD₁, _⟩ := ordinary_normalized_connected_atlas_profile D₁ R₁.connected R₁.normalized
  subst D₀ D₁
  have ha : 0 < j * p := Nat.mul_pos hj (by omega)
  have hMp : HasPhysicalSquareCutBefore H (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using c₀.2 j hjM
  have hrMp : HasPhysicalSquareCutBefore (rotate H) (j * p + (w + 1)) := by
    simpa only [Nat.add_assoc] using c₁.2 j hjM
  have hMap₀ : P₀.map positiveRawEmbedding =
      (h false).Q.submatrix (strideWindow aW) (strideWindow aW) := by
    simpa only [oneTailBand, noTailWindow, dite_eq_left aW] using hp₀
  have hMap₁ : P₁.map positiveRawEmbedding =
      (h true).Q.submatrix (strideWindow aW) (strideWindow aW) := by
    simpa only [oneTailBand, noTailWindow, dite_eq_left aW] using hp₁
  have hMon₀ := ordinary_spanning_canonical_monic_of_receipt (h false) hH aW ha hw
    (c₀.1 j hj hjM.le) hMp T₀ hInc₀ R₀ dr₀ dc₀ V₀ rfl hMap₀
  have hMon₁ := ordinary_spanning_canonical_monic_of_receipt (h true) (isConnectedSkew_rotate hH)
    aW ha hw (c₁.1 j hj hjM.le) hrMp T₁ hInc₁ R₁ dr₁ dc₁ V₁ rfl hMap₁
  have e₀ := hMon₀.trans hSourceMonic.symm
  have e₁ := hMon₁.trans hSourceMonic.symm
  have r₀ : T₀.size = r := ordinary_rank_eq_of_same_connected_monic V₀ U
    completeIntoCohField ordinary_native_complete_eval_injective e₀
  have r₁ : T₁.size = r := ordinary_rank_eq_of_same_connected_monic V₁ U
    completeIntoCohField ordinary_native_complete_eval_injective e₁
  have hProd₀ := (ordinary_spanning_intrinsic_of_canonical_profiles V₀ U hw
    ((profileBetaDiagram_span V₀).symm.trans R₀.width)
    ((profileBetaDiagram_span U).symm.trans R.width) e₀ R₀ R).trans hProd
  have hProd₁ := (ordinary_spanning_intrinsic_of_canonical_profiles V₁ U hw
    ((profileBetaDiagram_span V₁).symm.trans R₁.width)
    ((profileBetaDiagram_span U).symm.trans R.width) e₁ R₁ R).trans hProd
  obtain ⟨hc₀, hc₁⟩ := ordinary_spanning_original_cap_saturation hF hH hwhole hNF hNH hN hw hp
    hjM A₀ A₁ α R₀ R₁ (by rwa [r₀]) (by rwa [r₁]) S hS hProd₀ hProd₁ hF₀ hF₁ hp₀ hp₁ hf₀ hf₁
  exact ⟨ordinary_spanning_occupied_row_word (h false) hH aW ha T₀ hInc₀ R₀ dr₀ A₀.rows hc₀,
    ordinary_spanning_occupied_row_word (h true) (isConnectedSkew_rotate hH)
      aW ha T₁ hInc₁ R₁ dr₁ A₁.rows hc₁⟩

private theorem occupied_border_of_same_incidence {N a : ℕ} (H : NoTailRead N)
    (aW : a + (w + 1) ≤ N + 1) (hw : 0 < w) {α : Low} {g : PSˣ}
    {Q : Mat CohField} {P : Mat Kphys} (obs : SecondPoleHeadObservation α g Q P)
    (hInc : obs.HasFlagRanges
      {x : Seat | strideWindow aW x ∈ Set.range (wholeProperRows (cellProfile H.diagram).2 H.top)}
      {x : Seat | strideWindow aW x ∈ Set.range (wholeProperCols (cellProfile H.diagram).2 H.top)})
    (hTop : Q 0 (Fin.last w) = -(noTailTopEval w (Polynomial.X - Polynomial.C α))⁻¹) :
    ∃ T : SecondPoleBorderReceipt (w := w) α g P, OccupiedWindowIncidence H aW T := by
  cases obs with
  | regular h _ => exact (ordinary_spanning_full_corner_excludes_regular hw α hTop h).elim
  | occupied _ _ _ _ _ _ _ T =>
      exact ⟨T, OccupiedWindowIncidence.of_ranges H aW T hInc.1 hInc.2⟩

/-- The original doubled zero observation at a site returns both actual directed
row words. The mate border and its original incidence come from the same
classification call. The source inputs are its own calibrated zero tensors
and the two measured original full corners at the second root. -/
theorem ordinary_spanning_doubled_original_row_words {r N M p j : ℕ}
    {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (hj : 0 < j) (hjM : j < M) (aW : j * p + (w + 1) ≤ N + 1)
    (c₀ : OrdinaryRibbonGridCuts H M p w) (c₁ : OrdinaryRibbonGridCuts (rotate H) M p w)
    (A₀ : OneTailActualCap H w) (A₁ : OneTailActualCap (rotate H) w)
    (rank₀ : A₀.cols.card = r + 1) (rank₁ : A₁.cols.card = r + 1)
    (α : Low) {F₀ F₁ : Mat Kphys} {g : PSˣ} (U : Profile r)
    (R : ConnectedMarkedPole (w := w) (profileBetaDiagram U) g α F₀)
    (hSourceMonic : noTailPanelMonic U = noTailTopEval w (Polynomial.X - Polynomial.C α))
    (S : PS) (hS : PowerSeries.constantCoeff S = 1) (hProd : nTrunc (R.right * R.left) = nTrunc S)
    (hF₀ : HasClearedLiveMatrix (markedCapRawEval w) α F₀ (-coframeTensor w 1 S))
    (hF₁ : HasClearedLiveMatrix (markedCapRawEval w) α F₁ (-coframeTensor w 1 S)) :
    let f := oneTailOriginalRead F hF hNF
    F₀.map positiveRawEmbedding = oneTailBand (f false) p w j →
    F₁.map positiveRawEmbedding = oneTailBand (f true) p w j →
    (oneTailBand (f false) p w j 0 (Fin.last w) = -(noTailTopEval w (Polynomial.X -
      Polynomial.C α))⁻¹) →
    (oneTailBand (f true) p w j 0 (Fin.last w) = -(noTailTopEval w (Polynomial.X -
      Polynomial.C α))⁻¹) →
    (∀ x : Seat, Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ A₀.rows) ∧
    (∀ x : Seat, Xw (rotate H) ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ A₁.rows) := by
  intro f hf₀ hf₁ hs₀ hs₁
  let h := oneTailOriginalRead H hH hNH
  obtain ⟨P₀, hp₀, obs₀, hObs₀⟩ :=
    ordinary_second_pole_actual_window_with_incidence (h false) hN hw hp c₀ hj hjM A₀ α aW
  obtain ⟨P₁, hp₁, obs₁, hObs₁⟩ :=
    ordinary_second_pole_actual_window_with_incidence (h true) hN hw hp c₁ hj hjM A₁ α aW
  have hPair := ordinary_one_tail_original_band_pair hF hH hwhole hNF hNH hN hp hjM
  change oneTailBand (h false) p w j + oneTailBand (h true) p w j =
    oneTailBand (f false) p w j + oneTailBand (f true) p w j at hPair
  have hc := congrArg (fun P : Mat CohField => P 0 (Fin.last w)) hPair
  simp only [Matrix.add_apply, hs₀, hs₁] at hc
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ht₀, ht₁, _, _⟩ :=
    second_pole_both_occupied hw α obs₀ obs₁ hc
  obtain ⟨T₀, i₀⟩ := occupied_border_of_same_incidence (h false) aW hw obs₀ hObs₀ ht₀
  obtain ⟨T₁, i₁⟩ := occupied_border_of_same_incidence (h true) aW hw obs₁ hObs₁ ht₁
  exact ordinary_spanning_selected_interior_rows hF hH hwhole hNF hNH hN hw hp hj hjM aW
    c₀ c₁ A₀ A₁ rank₀ rank₁ α T₀ T₁ U R hSourceMonic S hS hProd hF₀ hF₁
    i₀ i₁ hp₀ hp₁ hf₀ hf₁

/-- Read the spanning-zero head's complete literal words on the unchanged mate
from the exact second-pole atlases at `j` forward and `M-j` turned. -/
theorem ordinary_spanning_original_zero_words {r₀ r₁ N M p j : ℕ}
    {H : Diagram} (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : 0 < j) (hjM : j < M)
    (a₀ : j * p + (w + 1) ≤ N + 1) (a₁ : (M - j) * p + (w + 1) ≤ N + 1)
    (D₀ : BetaDiagram (r₀ + 1)) (D₁ : BetaDiagram (r₁ + 1))
    (A₀ : OneTailActualCap H w) (A₁ : OneTailActualCap (rotate H) w)
    (actual₀ actual₁ liveRows liveCols : Finset Seat) (s t : Seat)
    (hRows : A₀.rows = liveRows.erase s)
    (hOpp : A₁.rows = (liveCols.map Fin.revPerm.toEmbedding).erase t.rev)
    (hCap₀ : A₀.rows.map Fin.valEmbedding = insert w (rowSet D₀))
    (hCap₁ : A₁.rows.map Fin.valEmbedding = insert w (rowSet D₁))
    (hAtlas₀ : actual₀.map Fin.valEmbedding = insert w (rowSet D₀))
    (hAtlas₁ : actual₁.map Fin.valEmbedding = insert w (rowSet D₁)) :
    let H₀ := oneTailOriginalRead H hH hNH false
    let H₁ := oneTailOriginalRead H hH hNH true
    (∀ x : Seat,
      strideWindow a₀ x ∈ Set.range (wholeProperRows (cellProfile H₀.diagram).2 H₀.top)
        ↔ x ∈ actual₀) →
    (∀ x : Seat,
      strideWindow a₁ x ∈ Set.range (wholeProperRows (cellProfile H₁.diagram).2 H₁.top)
        ↔ x ∈ actual₁) →
    ∀ x : Seat,
      (Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ liveRows.erase s) ∧
      (Yw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ liveCols.erase t) := by
  intro H₀ H₁ hInc₀ hInc₁
  have hp₀ : 0 < p := by omega
  have ha₀ : 0 < j * p := Nat.mul_pos hj hp₀
  have ha₁ : 0 < (M - j) * p := Nat.mul_pos (Nat.sub_pos_of_lt hjM) hp₀
  have hWord₀ := ordinary_spanning_original_row_word H₀ hH ha₀ a₀
    A₀.rows actual₀ hCap₀ hAtlas₀ hInc₀
  have hWord₁ := ordinary_spanning_original_row_word H₁ (isConnectedSkew_rotate hH) ha₁ a₁
    A₁.rows actual₁ hCap₁ hAtlas₁ hInc₁
  exact ordinary_spanning_literal_marked_words hH (hNH.trans hN) hjM.le
    liveRows liveCols A₀.rows A₁.rows s t hRows hOpp hWord₀ hWord₁

private theorem reflected_full_membership (C : Finset Seat) (x : Seat) :
    x.rev ∈ C.map Fin.revPerm.toEmbedding ↔ x ∈ C := by
  simp only [Finset.mem_map]
  constructor
  · rintro ⟨i, hi, e⟩
    change i.rev = x.rev at e
    exact Fin.rev_injective e ▸ hi
  · intro h
    exact ⟨x, h, rfl⟩

/-- The literal interior marked words for their inherited balanced bits.
Live and zero row reads may be established by different poles. Complementary
site balance is used for the column word, and no private flags are read. -/
theorem ordinary_spanning_balanced_marked_choices {H : Diagram} (hH : IsConnectedSkew H)
    {M p : ℕ} (hspan : span H = M * p + w) (live : ℕ → Bool)
    (hBalanced : ∀ j, 0 < j → j < M → live (M - j) = live j)
    (liveRows liveCols : Finset Seat) (s t : Seat)
    (hF : ∀ j, 0 < j → j < M → ∀ x : Seat,
      Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ (if live j then liveRows else liveRows.erase s))
    (hR : ∀ j, 0 < j → j < M → ∀ x : Seat,
      Xw (rotate H) ((j * p + x.val : ℕ) : ℤ) = 1 ↔
        x ∈ (if live j then liveCols.map Fin.revPerm.toEmbedding
          else (liveCols.map Fin.revPerm.toEmbedding).erase t.rev)) :
    ∀ j, 0 < j → j < M → ∀ x : Seat,
      (Xw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔ x ∈ (if live j then liveRows else liveRows.erase s)) ∧
      (Yw H ((j * p + x.val : ℕ) : ℤ) = 1 ↔
        x ∈ (if live j then liveCols else liveCols.erase t)) := by
  intro j hj hjM x
  refine ⟨hF j hj hjM x, ?_⟩
  rw [ordinary_marked_column_word_turn hH hspan hjM.le x,
    hR (M - j) (by omega) (by omega) x.rev, hBalanced j hj hjM]
  cases hLive : live j
  · simpa only [hLive, Bool.false_eq_true, ite_false] using reflected_flag_erase liveCols x t
  · simpa only [hLive, ite_true] using reflected_full_membership liveCols x

end SkewRestorationBash
