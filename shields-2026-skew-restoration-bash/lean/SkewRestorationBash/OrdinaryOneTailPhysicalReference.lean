/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailBootstrap
import SkewRestorationBash.ActualWeakBoard
import SkewRestorationBash.OrdinaryRegularMarkedWindow

/-!
# Physical one-tail references

The cap, live, and deleted weak inverses are kept in their own original gauges.
The paired formulas use the actual affine product, not individual cap equality.
-/

open scoped Matrix

namespace SkewRestorationBash

section Reference

variable {w : ℕ} {K : Type*} [Field K]
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single (0 : Seat) (1 : K))
local notation "eₜ" => (Pi.single (Fin.last w) (1 : K))

private theorem reference_cancel {χ : K} (hχ : χ ≠ 0) {A B : Mat}
    (h : χ • A = χ • B) : A = B := by
  have he := congrArg (fun P : Mat => χ⁻¹ • P) h
  simpa only [smul_smul, inv_mul_cancel₀ hχ, one_smul] using he

private theorem reference_unclear_sub {χ : K} (hχ : χ ≠ 0) {V I T : Mat}
    (h : χ • V = χ • I - T) : V = I - χ⁻¹ • T := by
  apply reference_cancel hχ
  rw [smul_sub, smul_smul, mul_inv_cancel₀ hχ, one_smul]
  exact h

private theorem reference_unclear_add {χ : K} (hχ : χ ≠ 0) {Z V T : Mat}
    (h : χ • Z = χ • V + T) : Z = V + χ⁻¹ • T := by
  apply reference_cancel hχ
  rw [smul_add, smul_smul, mul_inv_cancel₀ hχ, one_smul]
  exact h

private theorem reference_cap_row {H : Mat} {χ : K} (A : OrdinaryBalancedReading H χ) :
    e₀ ᵥ* A.cap.physicalInverse = 0 := by
  rw [Matrix.single_one_vecMul]
  funext j
  exact A.cap.output_absent (j := j) (by rw [A.omissions.cap_cols]; simp)

private theorem reference_relative {χ : K} (g R : PSˣ) (d : PS)
    (h : (g : PS) = (R : PS) + PowerSeries.C χ * d) :
    let a := (↑R⁻¹ : PS) * d
    let u := g * R⁻¹
    (u : PS) = 1 + PowerSeries.C χ * a ∧ (↑u⁻¹ : PS) * a = (↑g⁻¹ : PS) * d := by
  intro a u
  constructor
  · change (g : PS) * (↑R⁻¹ : PS) = _
    rw [h, add_mul, Units.mul_inv, mul_assoc, mul_comm d (↑R⁻¹ : PS)]
  · change (↑((g * R⁻¹)⁻¹) : PS) * ((↑R⁻¹ : PS) * d) = _
    rw [mul_inv_rev, inv_inv, Units.val_mul]
    calc
      _ = (↑g⁻¹ : PS) * (((R : PS) * (↑R⁻¹ : PS)) * d) := by ring
      _ = _ := by rw [Units.mul_inv, one_mul]

/-- The unscaled physical live and deleted-gap formulas in the original gauges. -/
theorem ordinary_one_tail_reference_inverses {H Ho : Mat} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Ho χ) (hχ : χ ≠ 0)
    (htL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (htZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse) :
    let V := A.normalized A.live.physicalInverse
    let Vo := B.normalized B.live.physicalInverse
    let Z := A.normalized A.zero.physicalInverse
    let Zo := B.normalized B.zero.physicalInverse
    let E := coframeTensor w 1 ((A.gauge : PS) * (B.gauge : PS))
    V = A.normalized A.cap.physicalInverse - χ⁻¹ • coframeTensor w 1 (A.left * (A.gauge : PS)) ∧
    Vo = B.normalized B.cap.physicalInverse - χ⁻¹ • coframeTensor w 1 (B.left * (B.gauge : PS)) ∧
    Z = V + χ⁻¹ • E ∧ Zo = Vo + χ⁻¹ • E := by
  obtain ⟨hZ, hZo⟩ := ordinary_balanced_reference_gap A B hχ htL htZ
  rw [mul_comm (B.gauge : PS) (A.gauge : PS)] at hZo
  exact ⟨reference_unclear_sub hχ A.cleared_live, reference_unclear_sub hχ B.cleared_live,
    reference_unclear_add hχ hZ, reference_unclear_add hχ hZo⟩

/-- The common row and the true moving column of the native deleted inverse.
The displayed denominator is supplied as a unit, so no inversion at zero is used. -/
theorem ordinary_one_tail_reference_endpoints {H Ho : Mat} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Ho χ) (hχ : χ ≠ 0)
    (hL : A.left = B.center)
    (htL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (htZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0) :
    let R := normalizedSeriesUnit A.center A.unit_center
    let Ro := normalizedSeriesUnit B.center B.unit_center
    let a := (↑R⁻¹ : PS) * A.slope
    let ao := (↑Ro⁻¹ : PS) * B.slope
    let u := A.gauge * R⁻¹
    let Z := A.normalized A.zero.physicalInverse
    (u : PS) = 1 + PowerSeries.C χ * a ∧
    e₀ ᵥ* Z = coframeRow w (A.center * B.center * ao) ∧
    Z *ᵥ eₜ = coframeColumn w ((↑u⁻¹ : PS) * a) ∧
    coframeRow w ((A.gauge : PS) * (B.gauge : PS)) ᵥ*
      powerSeriesToeplitz w ((↑u⁻¹ : PS) * a) = coframeRow w (A.center * B.center * a) := by
  intro R Ro a ao u Z
  obtain ⟨hZ, _⟩ := ordinary_balanced_reference_gap A B hχ htL htZ
  have hV := A.cleared_live
  rw [hL] at hV
  obtain ⟨_, hrow, hcol⟩ := ordinary_pinched_zero_endpoints χ hχ A.gauge B.gauge
    A.center B.center A.slope B.slope A.unit_gauge B.unit_gauge B.unit_center
    A.affine B.affine hquad A.cap.physicalInverse (A.normalized A.live.physicalInverse) Z
    (reference_cap_row A) (by rw [Matrix.mulVec_single_one]; exact A.terminal_col) hV hZ
  obtain ⟨hu, ha⟩ := reference_relative A.gauge R A.slope A.affine
  change (u : PS) = 1 + PowerSeries.C χ * a at hu
  change (↑u⁻¹ : PS) * a = (↑A.gauge⁻¹ : PS) * A.slope at ha
  refine ⟨hu, hrow.trans ?_, ?_, ?_⟩
  · exact (ordinary_centered_opposite_row (w := w) R Ro B.slope).symm
  · rwa [ha]
  · rw [ha]
    exact ordinary_moving_row_eq_centered_relative χ A.gauge B.gauge R Ro A.slope B.slope
      B.affine hquad

private theorem reference_tensor_one_congr {a b : PS}
    (h : ∀ n ≤ w, PowerSeries.coeff n a = PowerSeries.coeff n b) :
    coframeTensor w 1 a = coframeTensor w 1 b := by
  apply Matrix.ext
  intro i j
  have hj : j.rev.val ≤ w := Nat.lt_succ_iff.mp j.rev.isLt
  simp only [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, h _ hj]

/-- Source and mate reference sums give one common physical gap, at the same top raw.
Consequently the correction at an observed grid has zero paired sum as soon as the
original marked packet has the same live count. -/
theorem ordinary_one_tail_reference_defect_pair {H Ho F Fo : Mat} {χ : K}
    (A : OrdinaryBalancedReading H χ) (B : OrdinaryBalancedReading Ho χ)
    (C : OrdinaryBalancedReading F χ) (D : OrdinaryBalancedReading Fo χ) (hχ : χ ≠ 0)
    (ha : A.left = B.center) (hb : B.left = A.center)
    (hc : C.left = D.center) (hd : D.left = C.center)
    (htL : ordinaryCapTurn B.live.physicalInverse = A.live.physicalInverse)
    (htZ : ordinaryCapTurn B.zero.physicalInverse = A.zero.physicalInverse)
    (hfL : ordinaryCapTurn D.live.physicalInverse = C.live.physicalInverse)
    (hfZ : ordinaryCapTurn D.zero.physicalInverse = C.zero.physicalInverse)
    (hq : ∀ n ≤ w, PowerSeries.coeff n (A.slope * B.slope) = 0)
    (hq' : ∀ n ≤ w, PowerSeries.coeff n (C.slope * D.slope) = 0)
    (hB : BalancedCapBandEq w ((A.gauge : PS) * (B.gauge : PS))
      ((C.gauge : PS) * (D.gauge : PS)))
    (hB₀ : BalancedCapBandEq w (A.center * B.center) (C.center * D.center))
    (hI : A.normalized A.cap.physicalInverse + B.normalized B.cap.physicalInverse =
      C.normalized C.cap.physicalInverse + D.normalized D.cap.physicalInverse)
    (P Po : Mat) (b bo c co : Bool) (hcount : bitCount b + bitCount bo = bitCount c + bitCount co)
    (hpair : P + Po =
      (if c then C.normalized C.live.physicalInverse else C.normalized C.zero.physicalInverse) +
      (if co then D.normalized D.live.physicalInverse else D.normalized D.zero.physicalInverse)) :
    let E := χ⁻¹ • coframeTensor w 1 ((A.gauge : PS) * (B.gauge : PS))
    let X := P - (A.normalized A.zero.physicalInverse - (if b then E else 0))
    let Xo := Po - (B.normalized B.zero.physicalInverse - (if bo then E else 0))
    X + Xo = 0 := by
  intro E X Xo
  obtain ⟨_, hZero⟩ := ordinary_balanced_paired_references A B C D hχ ha hb hc hd htL htZ
    hfL hfZ hq hq' hB hB₀ hI
  obtain ⟨_, _, hg, hgo⟩ := ordinary_one_tail_reference_inverses C D hχ hfL hfZ
  rw [← reference_tensor_one_congr hB] at hg hgo
  change C.normalized C.zero.physicalInverse = C.normalized C.live.physicalInverse + E at hg
  change D.normalized D.zero.physicalInverse = D.normalized D.live.physicalInverse + E at hgo
  have hbranch (k : Bool) (V Z : Mat) (h : Z = V + E) :
      (if k then V else Z) = Z - (if k then E else 0) := by
    cases k
    · simp
    · simpa only [ite_true, h, add_sub_cancel_right]
  rw [hbranch _ _ _ hg, hbranch _ _ _ hgo] at hpair
  have hdef (k : Bool) : (if k then E else 0) = bitCount k • E := by
    cases k <;> simp [bitCount]
  change P - (A.normalized A.zero.physicalInverse - (if b then E else 0)) +
    (Po - (B.normalized B.zero.physicalInverse - (if bo then E else 0))) = 0
  simp only [hdef] at hpair ⊢
  have hs : (bitCount b) • E + (bitCount bo) • E = (bitCount c) • E + (bitCount co) • E := by
    rw [← add_nsmul, ← add_nsmul, hcount]
  rw [show P - (A.normalized A.zero.physicalInverse - (bitCount b) • E) +
      (Po - (B.normalized B.zero.physicalInverse - (bitCount bo) • E)) =
    (P + Po) - (A.normalized A.zero.physicalInverse + B.normalized B.zero.physicalInverse) +
      ((bitCount b) • E + (bitCount bo) • E) by abel, hpair, hZero, hs]
  abel

end Reference

section Physical

open Polynomial SkewGluing SkewGluing.MarkedInner
open SkewAreaInduction (isConnectedSkew_of_isSourceMinimal)
open SkewAreaInduction (PhysicalCoframeField physicalCoframeLetters profileBetaDiagram)
open SkewRibbonPeriod (betaX betaY mem_betaX_rotate mem_betaY_rotate)
open SkewCoframeRigidity.Coframe (rowPos colPos)

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Kphys" => PhysicalCoframeField
local notation "Low" => markedCapLowerField w
local notation "PS" => PowerSeries Kphys
local notation "Mat" => Matrix Seat Seat Kphys
local notation "e₀" => (Pi.single (0 : Seat) (1 : Kphys))

private theorem reference_raw_nonzero (hw : 0 < w) (α : Low) :
    ordinaryBalancedRaw w α ≠ 0 := by
  intro h
  apply X_sub_C_ne_zero α
  apply marked_cap_raw_eval_injective hw
  rw [map_sub, map_zero,
    show markedCapRawEval w X = physicalCoframeLetters w from Polynomial.aeval_X _,
    show markedCapRawEval w (C α) = algebraMap Low Kphys α from
      Polynomial.aeval_C (physicalCoframeLetters w) α]
  exact h

private theorem reference_raw_lower : (rawBeforePole w).IsLowerTriangular := by
  intro i j hij
  rw [rawBeforePole, Shields.toeplitzLower_apply,
    ite_eq_right (not_le.mpr (show i.val < j.val from hij))]

private theorem reference_raw_turn : ordinaryCapTurn (rawBeforePole w) = rawBeforePole w := by
  apply Matrix.ext
  intro i j
  change rawBeforePole w j.rev i.rev = rawBeforePole w i j
  rw [rawBeforePole, Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have h₂ : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left (h₁.mpr h), ite_eq_left h, h₂]
  · rw [ite_eq_right (fun hh => h (h₁.mp hh)), ite_eq_right h]

private theorem reference_actual_creation {D : Diagram} (A : OneTailActualCap D w)
    (c : HasPhysicalSquareCutBefore D (w + 1)) :
    (capSeriesGauge w (ordinaryMarkedCapUnit D w c) : Mat) *ᵥ e₀ =
      creationColumn A.physicalBoard.physicalInverse (rawBeforePole w) e₀ := by
  rw [Matrix.mulVec_single_one]
  funext i
  change Shields.toeplitzLower
    (fun n => PowerSeries.coeff n (directedMarkedCap D w : PS)) (w + 1) i 0 = _
  rw [Shields.toeplitzLower_apply]
  simpa only [Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero, Polynomial.coeff_coe] using
    ordinary_one_tail_actual_cap_creation A i

private theorem reference_original_cap_normalized {D : Diagram} (A : OneTailActualCap D w)
    (c : HasPhysicalSquareCutBefore D (w + 1)) :
    normalizedInverse (capSeriesGauge w (ordinaryMarkedCapUnit D w c))
      A.physicalBoard.physicalInverse = liveCapNormalized A.physicalBoard.inverse A.no_zero := by
  have hn : (0 : Seat) ∉ Set.range (capFlag A.cols) := by
    rintro ⟨j, hj⟩
    exact A.no_zero (hj ▸ j.property)
  let g := ordinaryMarkedCapUnit D w c
  let v := creationColumn A.physicalBoard.physicalInverse (rawBeforePole w) e₀
  have hG : capSeriesGauge w g =
      physicalCapGauge (rawBeforePole w) (capFlag A.rows) (capFlag A.cols)
        A.physicalBoard.inverse hn := by
    apply Units.ext
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PS)) (w + 1) =
      Shields.toeplitzLower (columnCoefficients v) (w + 1)
    apply Matrix.ext
    intro i j
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    split_ifs with h
    · have hk : i.val - j.val < w + 1 := (Nat.sub_le _ _).trans_lt i.isLt
      rw [columnCoefficients, dite_eq_left hk]
      change PowerSeries.coeff (i.val - j.val) (directedMarkedCap D w : PS) = _
      rw [Polynomial.coeff_coe]
      exact ordinary_one_tail_actual_cap_creation A ⟨i.val - j.val, hk⟩
    · rfl
  exact congrArg (fun G : Matˣ => normalizedInverse G A.physicalBoard.physicalInverse) hG

/-- The series gauge of the cap-built references is the original unspecialized
marked-window gauge, as a complete matrix unit. -/
theorem ordinary_one_tail_original_gauge {D : Diagram} (A : OneTailActualCap D w)
    (c : HasPhysicalSquareCutBefore D (w + 1)) :
    capSeriesGauge w (ordinaryMarkedCapUnit D w c) = originalPhysicalMarkedGauge A := by
  let e := markedCapRawEval w
  let g := liveCapPolynomialGauge (livePhysicalLowerLetters w) A.lowerInverse A.no_zero
  have hm : (A.lowerInverse.map (Polynomial.C : Low →+* Low[X])).map e =
      A.lowerInverse.map (algebraMap Low Kphys) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.map_apply, e]
    exact Polynomial.aeval_C (physicalCoframeLetters w) _
  have hg (i : Seat) :
      PowerSeries.coeff i.val (PowerSeries.map e (g : PowerSeries Low[X])) =
        PowerSeries.coeff i.val (directedMarkedCap D w : PS) := by
    have h := live_cap_gauge_coeff_map e (livePhysicalLowerLetters w) A.lowerInverse A.no_zero i
    rw [hm, affine_head_raw_maps_to_physical] at h
    exact h.trans (by rw [Polynomial.coeff_coe]; exact (ordinary_one_tail_actual_cap_creation A i).symm)
  apply Units.ext
  change powerSeriesToeplitz w (directedMarkedCap D w : PS) =
    (powerSeriesToeplitz w (g : PowerSeries Low[X])).map e
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n (directedMarkedCap D w : PS))
    (w + 1) i j = e (Shields.toeplitzLower
      (fun n => PowerSeries.coeff n (g : PowerSeries Low[X])) (w + 1) i j)
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · let k : Seat := ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    rw [ite_eq_left h, ite_eq_left h]
    simpa only [PowerSeries.coeff_map, k] using (hg k).symm
  · rw [ite_eq_right h, ite_eq_right h, map_zero]

private theorem reference_label_injective : Function.Injective (fun i : Seat => (i.val : ℤ)) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)

private theorem reference_flag_labels {S : Finset Seat} {U : Finset ℤ}
    (h : S.image (fun i => (i.val : ℤ)) = U) (i : Seat) :
    i ∈ S ↔ (i.val : ℤ) ∈ U := by
  rw [← h]
  constructor
  · exact Finset.mem_image_of_mem _
  · intro hi
    obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hi
    exact reference_label_injective he ▸ hj

private theorem reference_label_erase (S : Finset Seat) (i : Seat) :
    (S.erase i).image (fun j => (j.val : ℤ)) =
      (S.image (fun j => (j.val : ℤ))).erase (i.val : ℤ) := by
  ext k
  constructor
  · intro hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_erase.mpr
      ⟨fun he => (Finset.mem_erase.mp hj).1 (reference_label_injective he),
        Finset.mem_image_of_mem _ (Finset.mem_of_mem_erase hj)⟩
  · intro hk
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_image_of_mem _
      (Finset.mem_erase.mpr ⟨fun he => hne (congrArg (fun j : Seat => (j.val : ℤ)) he), hj⟩)

private theorem reference_full_rows {U : Diagram} (hU : IsConnectedSkew U) :
    betaX U = ordinaryFullRows U := by
  ext i
  simp only [betaX, SkewRibbonPeriod.mem_xi_iff_word hU, ordinaryFullRows,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagI]

private theorem reference_full_cols {U : Diagram} (hU : IsConnectedSkew U) :
    betaY U = ordinaryFullCols U := by
  ext i
  simp only [betaY, SkewRibbonPeriod.mem_zeta_iff_word hU, ordinaryFullCols,
    Finset.mem_insert, SkewRibbonPeriod.Response.mem_flagC]

private theorem reference_rev_label (i : Seat) : (i.rev.val : ℤ) = (w : ℤ) - i.val := by
  have hi := i.isLt
  simp only [Fin.val_rev]
  omega

/-- Both literal contact deletions of the returned mark have their full physical
flag lists. The no-spanning test yields a real cut or the missing extreme. -/
theorem ordinary_one_tail_literal_zero {H U : Diagram} (hU : IsConnectedSkew U)
    (hUw : span U = w) (A : OneTailActualCap H w) (B : OneTailActualCap (rotate H) w)
    (a b : Seat)
    (ha : (OneTailClosedFlags.ofSpan U hU hUw).OmitsRow A.physicalBoard a)
    (hb : (OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU)
      (span_rotate.trans hUw)).OmitsRow B.physicalBoard b)
    (hn : ¬ OrdinaryZeroSpans U (a.val : ℤ) ((w : ℤ) - b.val))
    (V : OrdinaryGapBoard (rawBeforePole w))
    (hV : ∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
      (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) :
    ∃ Z : OrdinaryGapBoard (rawBeforePole w),
      A.physicalBoard.IsLiteralOrdinaryCap V Z a b.rev ∧
      (0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) := by
  subst w
  let X := OneTailClosedFlags.ofSpan U hU rfl
  let Y := OneTailClosedFlags.ofSpan (rotate U) (isConnectedSkew_rotate hU) span_rotate
  have ha' := (reference_flag_labels X.row_labels a).mp ha.1
  have hb' := (reference_flag_labels Y.row_labels b).mp hb.1
  have ht : (b.rev.val : ℤ) ∈ betaY U := by
    rw [reference_rev_label, ← mem_betaX_rotate hU]
    exact hb'
  obtain ⟨Z, hr, hc⟩ := exists_ordinary_zero_candidate hU rfl ha' ht V hV
  have hRX : V.rows = X.rows := Finset.ext fun i =>
    (hV i).1.trans (reference_flag_labels X.row_labels i).symm
  have hCY : V.cols = X.cols := Finset.ext fun i =>
    (hV i).2.trans (reference_flag_labels X.col_labels i).symm
  refine ⟨Z, ⟨?_, ?_, hr, hc⟩, ?_⟩
  · exact ha.2.1.trans (congrArg (fun S => Finset.erase S a) hRX.symm)
  · exact ha.2.2.trans (congrArg (fun S => Finset.erase S (0 : Fin (span U + 1))) hCY.symm)
  have hsq : Z.rows.card = Z.cols.card := by
    have hR := Finset.card_erase_of_mem ((hV a).1.mpr ha')
    have hC := Finset.card_erase_of_mem ((hV b.rev).2.mpr ht)
    have hX := Finset.card_image_of_injective X.rows reference_label_injective
    have hY := Finset.card_image_of_injective X.cols reference_label_injective
    rw [X.row_labels] at hX
    rw [X.col_labels] at hY
    rw [betaX, Finset.card_image_of_injective _ (cellProfile U).2.xi_strictAnti.injective] at hX
    rw [betaY, Finset.card_image_of_injective _ (cellProfile U).2.zeta_strictAnti.injective] at hY
    rw [hr, hc, hR, hC, hRX, hCY, ← hX, ← hY]
  apply balanced_zero_cut_of_actual_nonspanning hU Z
    (by rwa [← reference_full_rows hU])
    (by rwa [← reference_full_cols hU]) (by rwa [reference_rev_label])
  · change Z.rows.image (fun i : Fin (span U + 1) => (i.val : ℤ)) = _
    rw [hr, hRX, reference_label_erase, X.row_labels, reference_full_rows hU]
  · change Z.cols.image (fun i : Fin (span U + 1) => (i.val : ℤ)) = _
    rw [hc, hCY, reference_label_erase, X.col_labels, reference_full_cols hU]
  · exact hsq

/-- The physical turn of a weak board transposes its actual solve and swaps the
two reflected flag sets, retaining coincident flags on both sides. -/
theorem ordinary_one_tail_turn_board (A : OrdinaryGapBoard (rawBeforePole w)) :
    ∃ B : OrdinaryGapBoard (rawBeforePole w),
      B.physicalInverse = ordinaryCapTurn A.physicalInverse ∧
      ∀ i : Seat, (i ∈ B.rows ↔ i.rev ∈ A.cols) ∧ (i ∈ B.cols ↔ i.rev ∈ A.rows) := by
  let r := capFlag A.rows
  let c := capFlag A.cols
  let rt := c.trans Fin.revPerm.toEmbedding
  let ct := r.trans Fin.revPerm.toEmbedding
  have hraw : (rawBeforePole w).submatrix rt ct = ((rawBeforePole w).submatrix r c).transpose := by
    apply Matrix.ext
    intro i j
    change rawBeforePole w (c i).rev (r j).rev = rawBeforePole w (r j) (c i)
    exact congrArg (fun M : Mat => M (r j) (c i)) reference_raw_turn
  have h₁ : (rawBeforePole w).submatrix rt ct * A.inverse.transpose = 1 := by
    rw [hraw, ← Matrix.transpose_mul,
      show A.inverse * (rawBeforePole w).submatrix r c = 1 from A.inverse_mul_raw,
      Matrix.transpose_one]
  have h₂ : A.inverse.transpose * (rawBeforePole w).submatrix rt ct = 1 := by
    rw [hraw, ← Matrix.transpose_mul,
      show (rawBeforePole w).submatrix r c * A.inverse = 1 from A.raw_mul_inverse,
      Matrix.transpose_one]
  let B := gapBoardOfFlags (rawBeforePole w) rt ct A.inverse.transpose h₁ h₂
  have hrev {S : Finset Seat} (i : Seat) :
      i ∈ Set.range ((capFlag S).trans Fin.revPerm.toEmbedding) ↔ i.rev ∈ S := by
    constructor
    · rintro ⟨j, hj⟩
      change (j.val : Seat).rev = i at hj
      have he := congrArg Fin.rev hj
      rw [Fin.rev_rev] at he
      exact he ▸ j.property
    · intro hi
      exact ⟨⟨i.rev, hi⟩, Fin.rev_rev i⟩
  refine ⟨B, ?_, fun i => ?_⟩
  · rw [gap_board_of_flags_inverse]
    apply Matrix.ext
    intro i j
    change embeddedNegativeInverse rt ct A.inverse.transpose i j =
      embeddedNegativeInverse r c A.inverse j.rev i.rev
    by_cases hi : i.rev ∈ A.rows
    · by_cases hj : j.rev ∈ A.cols
      · let ii : A.rows := ⟨i.rev, hi⟩
        let jj : A.cols := ⟨j.rev, hj⟩
        have hei : ct ii = i := Fin.rev_rev i
        have hej : rt jj = j := Fin.rev_rev j
        rw [← hei, ← hej]
        have hxi : (ct ii).rev = r ii := Fin.rev_rev _
        have hxj : (rt jj).rev = c jj := Fin.rev_rev _
        rw [hxi, hxj, embedded_entry_at_flags, embedded_entry_at_flags, Matrix.transpose_apply]
      · rw [embedded_entry_zero _ _ _ _ _ (Or.inr (fun h => hj ((hrev j).mp h)))]
        exact (A.output_absent (j := i.rev) hj).symm
    · rw [embedded_entry_zero _ _ _ _ _ (Or.inl (fun h => hi ((hrev i).mp h)))]
      exact (A.input_absent (i := j.rev) hi).symm
  · change (i ∈ Finset.univ.map rt ↔ _) ∧ (i ∈ Finset.univ.map ct ↔ _)
    simpa only [Finset.mem_map, Finset.mem_univ, true_and] using ⟨hrev i, hrev i⟩

private theorem reference_cap_embedding {D : Diagram} (A : OneTailActualCap D w) :
    A.physicalBoard.physicalInverse =
      embeddedNegativeInverse (A.rowEquiv.toEmbedding.trans (capFlag A.rows))
        (A.colEquiv.toEmbedding.trans (capFlag A.cols))
        (((markedCapLowerMatrix D w)⁻¹).map (algebraMap Low Kphys)) := by
  let r := A.rowEquiv.toEmbedding.trans (capFlag A.rows)
  let c := A.colEquiv.toEmbedding.trans (capFlag A.cols)
  let J := ((markedCapLowerMatrix D w)⁻¹).map (algebraMap Low Kphys)
  change A.physicalBoard.physicalInverse = embeddedNegativeInverse r c J
  apply Matrix.ext
  intro i j
  have hiR : i ∈ Set.range c ↔ i ∈ A.cols := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (A.colEquiv k).property
    · intro hi
      exact ⟨A.colEquiv.symm ⟨i, hi⟩, congrArg Subtype.val (A.colEquiv.apply_symm_apply _)⟩
  have hjR : j ∈ Set.range r ↔ j ∈ A.rows := by
    constructor
    · rintro ⟨k, rfl⟩
      exact (A.rowEquiv k).property
    · intro hj
      exact ⟨A.rowEquiv.symm ⟨j, hj⟩, congrArg Subtype.val (A.rowEquiv.apply_symm_apply _)⟩
  by_cases hi : i ∈ Set.range c
  · by_cases hj : j ∈ Set.range r
    · obtain ⟨ci, rfl⟩ := hi
      obtain ⟨rj, rfl⟩ := hj
      change embeddedNegativeInverse (capFlag A.rows) (capFlag A.cols)
        (A.lowerInverse.map (algebraMap Low Kphys)) (c ci) (r rj) = _
      rw [embedded_entry_at_flags r c J, show c ci = capFlag A.cols (A.colEquiv ci) from rfl,
        show r rj = capFlag A.rows (A.rowEquiv rj) from rfl, embedded_entry_at_flags]
      simp only [OneTailActualCap.lowerInverse, J, Matrix.map_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply]
    · rw [A.physicalBoard.input_absent (fun h => hj (hjR.mpr h)),
        embedded_entry_zero _ _ _ _ _ (Or.inr hj)]
  · rw [A.physicalBoard.output_absent (fun h => hi (hiR.mpr h)),
      embedded_entry_zero _ _ _ _ _ (Or.inl hi)]

/-- Turn the genuine original cap into the reference interface. Its gauge,
slope, and padding are supplied by the original cap, not by the two native
border identities that remain separate inputs. -/
noncomputable def ordinaryOneTailReadingOfNativeBorder {D : Diagram}
    (A : OneTailActualCap D w) (c : HasPhysicalSquareCutBefore D (w + 1)) (α : Low)
    (pr V Z : OrdinaryGapBoard (rawBeforePole w)) (s t : Seat)
    (hflags : A.physicalBoard.IsLiteralOrdinaryCap V Z s t)
    (hcols : pr.cols = A.physicalBoard.cols)
    (hrows : ∀ i ∈ A.physicalBoard.rows, i ≠ Fin.last w → i ∈ pr.rows)
    (L : PS) (hL : PowerSeries.constantCoeff L = 1)
    (hres : (fun j => (1 : Mat) (Fin.last w) j + (rawBeforePole w * pr.physicalInverse)
      (Fin.last w) j) = coframeRow w L)
    (hborder : ordinaryBalancedRaw w α • V.physicalInverse =
      ordinaryBalancedRaw w α • pr.physicalInverse -
        coframeTensor w (ordinaryMappedCapCenter D w α) L)
    (hzero : 0 ∉ Z.cols ∨ Fin.last w ∉ Z.rows ∨ Z.HasZeroCut) :
    OrdinaryBalancedReading (rawBeforePole w) (ordinaryBalancedRaw w α) :=
  ordinaryBalancedReadingOfActualCap D c α pr A.physicalBoard V Z s t hflags hcols hrows
    (A.rowEquiv.toEmbedding.trans (capFlag A.rows)) (A.colEquiv.toEmbedding.trans (capFlag A.cols))
    A.row_position A.col_position (reference_cap_embedding A) (ordinary_one_tail_actual_cap_creation A)
    L hL hres hborder reference_raw_lower hzero

/-- Original equality supplies the complete cap sum in the same gauges that
normalize the physical reference inverses. -/
theorem ordinary_one_tail_original_normalized_cap_sum {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H)
    (F₀ : OneTailActualCap F χ.ω.width) (F₁ : OneTailActualCap (rotate F) χ.ω.width)
    (H₀ : OneTailActualCap H χ.ω.width) (H₁ : OneTailActualCap (rotate H) χ.ω.width)
    (cF : HasPhysicalSquareCutBefore F (χ.ω.width + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (χ.ω.width + 1))
    (cH : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    let I {D : Diagram} (A : OneTailActualCap D χ.ω.width)
        (c : HasPhysicalSquareCutBefore D (χ.ω.width + 1)) :=
      normalizedInverse (capSeriesGauge χ.ω.width (ordinaryMarkedCapUnit D χ.ω.width c))
        A.physicalBoard.physicalInverse
    I H₀ cH + I H₁ cHr = I F₀ cF + I F₁ cFr := by
  intro I
  obtain ⟨hM, hw, hp, hNF, hNH, gf, gfr, gh, ghr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hwhole
  let N := span H - 1
  have hN : N + 1 = span H := Nat.sub_add_cancel (by have := span_pos hH; omega)
  dsimp only [I]
  rw [reference_original_cap_normalized H₀ cH, reference_original_cap_normalized H₁ cHr,
    reference_original_cap_normalized F₀ cF, reference_original_cap_normalized F₁ cFr]
  exact ordinary_one_tail_original_true_cap_pair (isConnectedSkew_of_isSourceMinimal hχ)
    hH hwhole (hNF.trans (hN.trans hNH).symm) hN.symm (hN.trans hNH) hp hM
    gf gfr gh ghr F₀ F₁ H₀ H₁

/-- The same original paired affine identity gives both cap products and
both inclusive vanishing quadratic coefficients at the actual selected raw. -/
theorem ordinary_one_tail_original_reference_products {F H : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) {s : ℤ}
    (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (α : markedCapLowerField χ.ω.width) :
    let w := χ.ω.width
    let g (D : Diagram) := (directedMarkedCap D w : PS)
    let R (D : Diagram) := ordinaryMappedCapCenter D w α
    let d (D : Diagram) := ordinaryMappedCapSlope D w
    ordinaryBalancedRaw w α ≠ 0 ∧
    BalancedCapBandEq w (g H * g (rotate H)) (g F * g (rotate F)) ∧
    BalancedCapBandEq w (R H * R (rotate H)) (R F * R (rotate F)) ∧
    (∀ k ≤ w, PowerSeries.coeff k (d H * d (rotate H)) = 0) ∧
    (∀ k ≤ w, PowerSeries.coeff k (d F * d (rotate F)) = 0) := by
  intro w g R d
  obtain ⟨hM, hw, hp, hFspan, hHspan, gf, gfr, gh, ghr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hwhole
  have hF := isConnectedSkew_of_isSourceMinimal hχ
  have hspanF : w < span F := by
    have h := Nat.mul_pos (show 0 < span χ.D by omega)
      (show 0 < χ.ω.period.toNat by omega)
    change χ.ω.width < span F
    omega
  have hspanH : w < span H := by rw [← span_eq_of_cellSchur_eq hF hH hwhole]; exact hspanF
  have hpin (D : Diagram) (hD : IsConnectedSkew D) (hDw : w < span D)
      (c : OrdinaryRibbonGridCuts D (span χ.D) χ.ω.period.toNat w) : hwd D w = 1 := by
    apply (physical_square_cut_after_iff_word_height hD hDw).mp
    simpa only [Nat.zero_mul, Nat.zero_add] using c.2 0 (show 0 < span χ.D by omega)
  have f := hpin F hF hspanF gf
  have fr := hpin (rotate F) (isConnectedSkew_rotate hF) (by rwa [span_rotate]) gfr
  have h := hpin H hH hspanH gh
  have hr := hpin (rotate H) (isConnectedSkew_rotate hH) (by rwa [span_rotate]) ghr
  have ha := ordinary_asymmetric_actual_centered_product hF hH hwhole hw hspanF f fr h hr α
  obtain ⟨h₀, _⟩ := ordinary_affine_product_linear_parts ha
  obtain ⟨hd, _, hq⟩ := ordinary_one_tail_original_cap_product hχ hW hHH hI hH hwhole hph hshort α
  refine ⟨reference_raw_nonzero hw α, ?_, ?_, mapped_ordinary_pinch_quad_zero hq, ?_⟩
  · intro k hk
    exact (ordinary_balanced_cap_product_of_original hF hH hwhole hspanF f fr h hr k hk).symm
  · intro k hk
    change PowerSeries.coeff k (ordinaryMappedCapCenter H w α *
      ordinaryMappedCapCenter (rotate H) w α) =
      PowerSeries.coeff k (ordinaryMappedCapCenter F w α *
        ordinaryMappedCapCenter (rotate F) w α)
    simp only [ordinaryMappedCapCenter, ← Polynomial.coe_mul, ← Polynomial.map_mul,
      Polynomial.coeff_coe, Polynomial.coeff_map]
    exact congrArg (algebraMap (markedCapLowerField w) Kphys) (by
      simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using (h₀ k hk).symm)
  · apply mapped_ordinary_pinch_quad_zero
    intro k hk
    change (directedMarkedCapSlope F w * directedMarkedCapSlope (rotate F) w).coeff k = 0
    change directedMarkedCapSlope (SkewGluing.rotate F) w = 0 at hd
    rw [hd, mul_zero, Polynomial.coeff_zero]

private theorem reference_placed_terminal {I : Type*} [Fintype I] (raw : Mat)
    (r c : (I ⊕ Unit) ↪ Seat) (B : Matrix I I Kphys)
    (hr : r (Sum.inr ()) = Fin.last w) :
    let rp := Function.Embedding.inl.trans r
    let cp := Function.Embedding.inl.trans c
    let P := embeddedNegativeInverse rp cp B
    let v := fun j => raw (r (Sum.inr ())) (c (Sum.inl j))
    (fun j => (1 : Mat) (Fin.last w) j + (raw * P) (Fin.last w) j) =
      placedAnchorInput r B v := by
  classical
  intro rp cp P v
  let R := (1 : Mat).submatrix rp id
  let C := (1 : Mat).submatrix cp id
  have hC : raw.row (Fin.last w) ᵥ* C.transpose = v := by
    funext i
    rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single (cp i)]
    · change raw (Fin.last w) (cp i) * (1 : Mat) (cp i) (cp i) = v i
      rw [Matrix.one_apply_eq, mul_one, ← hr] <;> rfl
    · intro k _ hk
      change raw (Fin.last w) k * (1 : Mat) (cp i) k = 0
      rw [Matrix.one_apply_ne hk.symm, mul_zero]
    · simp
  have hrow : (raw * P).row (Fin.last w) = -((v ᵥ* B) ᵥ* R) := by
    rw [Matrix.row_mul_eq_vecMul_row]
    change raw.row (Fin.last w) ᵥ* (-(C.transpose * B * R)) = _
    rw [Matrix.vecMul_neg, ← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul, hC]
  funext j
  have hj := congrFun hrow j
  change (raw * P) (Fin.last w) j = -((v ᵥ* B) ᵥ* R) j at hj
  rw [hj]
  change _ = ∑ k : I ⊕ Unit, anchorInput B v k * (1 : Mat) (r k) j
  rw [Fintype.sum_sum_type]
  simp only [anchorInput, Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, Fintype.sum_unique,
    one_mul, Matrix.vecMul, dotProduct, R, Matrix.submatrix_apply, neg_mul, Finset.sum_neg_distrib]
  change (1 : Mat) (Fin.last w) j - (∑ i, (∑ k, v k * B k i) *
    (1 : Mat) (r (Sum.inl i)) j) =
      -(∑ i, (∑ k, v k * B k i) * (1 : Mat) (r (Sum.inl i)) j) +
        (1 : Mat) (r (Sum.inr ())) j
  rw [hr]
  ring

open SkewCoframeRigidity.Coframe (properMatrixOf span topVecOf topQuotientOf rowPos_cast
  colPos_cast letterOf letterOf_of_nonneg letterOf_of_neg coframeOf seriesOf
  coframeOf_eq_uniPoly coeff_series_mul_uniPoly coframeVecOf)

private theorem reference_raw_letter (i j : Seat) :
    rawBeforePole w i j = letterOf physicalCoframeLetters ((i.val : ℤ) - j.val) := by
  rw [rawBeforePole, Shields.toeplitzLower_apply]
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h,
      show (i.val : ℤ) - j.val = ((i.val - j.val : ℕ) : ℤ) by omega,
      letterOf_of_nonneg _ (by positivity), Int.toNat_natCast]
  · rw [ite_eq_right h, letterOf_of_neg _ (by omega)]

/-- The physical connected border statement uses the complete raw square.
The scalar is the intrinsic monic Schur scalar of its own live diagram. -/
theorem ordinary_one_tail_native_border_of_anchors {r : ℕ}
    (D : SkewCofactorIndependence.BetaDiagram (r + 1)) (hDw : span D = w)
    (rows cols : (Fin r ⊕ Unit) ↪ Seat)
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    (hrows : ∀ i, (rows (Sum.inl i)).val = rowPos D i)
    (hcols : ∀ i, (cols (Sum.inl i)).val = colPos D i)
    (hdet : (properMatrixOf physicalCoframeLetters D).det ≠ 0)
    (α : Low) (hα : topQuotientOf physicalCoframeLetters D = ordinaryBalancedRaw w α)
    (hχ : ordinaryBalancedRaw w α ≠ 0) :
    ∃ (pr V : OrdinaryGapBoard (rawBeforePole w)),
      (∀ i : Seat,
        (i ∈ V.rows ↔ i ∈ Set.range rows) ∧ (i ∈ V.cols ↔ i ∈ Set.range cols)) ∧
      pr.rows = V.rows.erase (Fin.last w) ∧ pr.cols = V.cols.erase 0 ∧
      (let R : PS := SkewAreaInduction.physicalCoframe D
       let L : PS := SkewAreaInduction.physicalCoframe D.rotation
       (fun j => (1 : Mat) (Fin.last w) j + (rawBeforePole w * pr.physicalInverse)
          (Fin.last w) j) = coframeRow w L ∧
       ordinaryBalancedRaw w α • V.physicalInverse =
         ordinaryBalancedRaw w α • pr.physicalInverse - coframeTensor w R L) := by
  classical
  let H := rawBeforePole w
  let rp := Function.Embedding.inl.trans rows
  let cp := Function.Embedding.inl.trans cols
  let A := properMatrixOf physicalCoframeLetters D
  let B := A⁻¹
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun i => H (rows (Sum.inr ())) (cols (Sum.inl i))
  let x := H (rows (Sum.inr ())) (cols (Sum.inr ()))
  have hA : H.submatrix rp cp = A := by
    apply Matrix.ext
    intro i j
    change rawBeforePole w (rows (Sum.inl i)) (cols (Sum.inl j)) =
      letterOf physicalCoframeLetters (D.row i.succ - D.col j.castSucc)
    rw [reference_raw_letter, hrows i, hcols j, rowPos_cast, colPos_cast]
    congr 1
    ring
  have hb : b = topVecOf physicalCoframeLetters D := by
    funext i
    change rawBeforePole w (rows (Sum.inl i)) (cols (Sum.inr ())) =
      letterOf physicalCoframeLetters (D.row i.succ - D.col (Fin.last r))
    rw [hc, reference_raw_letter, hrows i, Fin.val_zero, Nat.cast_zero, sub_zero, rowPos_cast]
  have hv (i : Fin r) : v i = letterOf physicalCoframeLetters ((w : ℤ) - colPos D i) := by
    change rawBeforePole w (rows (Sum.inr ())) (cols (Sum.inl i)) = _
    rw [hr, reference_raw_letter, hcols i, Fin.val_last]
  have hx : x = physicalCoframeLetters w := by
    change rawBeforePole w (rows (Sum.inr ())) (cols (Sum.inr ())) = _
    rw [hr, hc, reference_raw_letter, Fin.val_last, Fin.val_zero, Nat.cast_zero,
      sub_zero, letterOf_of_nonneg _ (by positivity), Int.toNat_natCast]
  have hS : anchorSchur B b v x = ordinaryBalancedRaw w α := by
    rw [← hα, topQuotientOf, hDw, coframeOf_eq_uniPoly, seriesOf,
      coeff_series_mul_uniPoly, hx, anchorSchur, sub_eq_add_neg]
    congr 1
    rw [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hv, coframeVecOf, ← hb, Pi.neg_apply]
    change -(v i * (B *ᵥ b) i) = -((B *ᵥ b) i) * v i
    ring
  have hAB : H.submatrix rp cp * B = 1 := by
    rw [hA]
    exact Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hdet)
  have hBA : B * H.submatrix rp cp = 1 := by
    rw [hA]
    exact Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hdet)
  have hfull : H.submatrix rows cols = anchorBorder A b v x := by
    apply Matrix.ext
    intro i j
    rcases i with i | ⟨⟩ <;> rcases j with j | ⟨⟩
    · exact congrArg (fun M : Matrix (Fin r) (Fin r) Kphys => M i j) hA
    · rfl
    · rfl
    · rfl
  have hdetV : IsUnit (H.submatrix rows cols).det := by
    have hAB₀ : A * B = 1 := by simpa only [hA] using hAB
    rw [hfull, anchor_border_det A B b v x hAB₀, hS, isUnit_iff_ne_zero]
    exact mul_ne_zero hdet hχ
  let pr := gapBoardOfFlags H rp cp B hAB hBA
  let V := gapBoardOfFlags H rows cols (H.submatrix rows cols)⁻¹
    (Matrix.mul_nonsing_inv _ hdetV) (Matrix.nonsing_inv_mul _ hdetV)
  refine ⟨pr, V, fun i => ?_, ?_, ?_, ?_⟩
  · change (i ∈ Finset.univ.map rows ↔ _) ∧ (i ∈ Finset.univ.map cols ↔ _)
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range]
  · change Finset.univ.map rp = (Finset.univ.map rows).erase (Fin.last w)
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨?_, ⟨Sum.inl j, rfl⟩⟩
      intro he
      exact Sum.inl_ne_inr (rows.injective (he.trans hr.symm))
    · rintro ⟨hn, j, rfl⟩
      rcases j with j | ⟨⟩
      · exact ⟨j, rfl⟩
      · exact (hn hr).elim
  · change Finset.univ.map cp = (Finset.univ.map cols).erase 0
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨?_, ⟨Sum.inl j, rfl⟩⟩
      intro he
      exact Sum.inl_ne_inr (cols.injective (he.trans hc.symm))
    · rintro ⟨hn, j, rfl⟩
      rcases j with j | ⟨⟩
      · exact ⟨j, rfl⟩
      · exact (hn hc).elim
  · have hcof := ordinary_anchor_coframes D hDw physicalCoframeLetters rows cols
      hr hc hrows hcols B hAB
    have hR : placedAnchorOutput cols B b = coframeColumn w
        (SkewAreaInduction.physicalCoframe D : PS) := by
      funext j
      simp only [coframeColumn, Polynomial.coeff_coe, SkewAreaInduction.physicalCoframe]
      exact (hcof j).1
    have hL : placedAnchorInput rows B v = coframeRow w
        (SkewAreaInduction.physicalCoframe D.rotation : PS) := by
      funext j
      simp only [coframeRow, coframeColumn, Polynomial.coeff_coe,
        SkewAreaInduction.physicalCoframe]
      have h := (hcof j.rev).2
      change placedAnchorInput rows B v j.rev.rev =
        (coframeOf physicalCoframeLetters D.rotation).coeff j.rev.val at h
      simpa only [Fin.rev_rev] using h
    have hpr := gap_board_of_flags_inverse H rp cp B hAB hBA
    have hV := gap_board_of_flags_inverse H rows cols (H.submatrix rows cols)⁻¹
      (Matrix.mul_nonsing_inv _ hdetV) (Matrix.nonsing_inv_mul _ hdetV)
    constructor
    · rw [hpr, reference_placed_terminal H rows cols B hr, hL]
    · rw [hV, hpr]
      have h := ordinary_cleared_connected_border H rows cols B hAB _ _ hR hL
      change anchorSchur B b v x ≠ 0 → _ at h
      rw [hS] at h
      exact h hχ

private def reference_anchor_embedding {I : Type*} (f : I ↪ Seat) (e : Seat)
    (he : ∀ i, f i ≠ e) : (I ⊕ Unit) ↪ Seat :=
  ⟨Sum.elim f (fun _ => e), by
    rintro (i | ⟨⟩) (j | ⟨⟩) hij
    · exact congrArg Sum.inl (f.injective hij)
    · exact (he i hij).elim
    · exact (he j hij.symm).elim
    · rfl⟩

/-- The canonical full and proper native live boards of the literal mark.
This constructs both inverses in the original physical field from the complete beta lists. -/
theorem ordinary_one_tail_native_mark_border {U : Diagram} (hU : IsConnectedSkew U)
    (hUw : SkewGluing.span U = w) (hw : 0 < w) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2) :
    ∃ (pr V : OrdinaryGapBoard (rawBeforePole w)),
      (∀ i : Seat, (i ∈ V.rows ↔ (i.val : ℤ) ∈ betaX U) ∧
        (i ∈ V.cols ↔ (i.val : ℤ) ∈ betaY U)) ∧
      pr.rows = V.rows.erase (Fin.last w) ∧ pr.cols = V.cols.erase 0 ∧
      (let R : PS := SkewAreaInduction.cellPhysicalCoframe U
       let L : PS := SkewAreaInduction.cellPhysicalCoframe (rotate U)
       (fun j => (1 : Mat) (Fin.last w) j + (rawBeforePole w * pr.physicalInverse)
          (Fin.last w) j) = coframeRow w L ∧
       ordinaryBalancedRaw w α • V.physicalInverse =
         ordinaryBalancedRaw w α • pr.physicalInverse - coframeTensor w R L) := by
  let P := (cellProfile U).2
  let D := profileBetaDiagram P
  have hDw : span D = w := by
    obtain ⟨v, hv⟩ := hU.exists_translate_cells
    change SkewCoframeRigidity.Coframe.span (profileBetaDiagram P) = w
    rw [SkewAreaInduction.profileBetaDiagram_span]
    rw [hv, span_translate] at hUw
    exact hUw
  have hdet : (properMatrixOf physicalCoframeLetters D).det ≠ 0 := by
    let f := SkewAreaInduction.physicalEmbed
    have h : f.mapMatrix (properMatrixOf physicalCoframeLetters D) =
        properMatrixOf SkewCoframeRigidity.UnitCase.normLetters D := by
      rw [← SkewCoframeRigidity.Coframe.properMatrixOf_map]
      exact congrArg (fun h => properMatrixOf h D)
        (funext SkewAreaInduction.physicalEmbed_letter)
    intro hh
    have he := congrArg Matrix.det h
    rw [← RingHom.map_det, hh, map_zero] at he
    exact SkewCoframeRigidity.UnitCase.properDet_normLetters_ne_zero
      (SkewAreaInduction.profileBetaDiagram_connected P) he.symm
  let rp : Fin (cellProfile U).1 ↪ Seat :=
    ⟨fun i => ⟨rowPos D i, (SkewCoframeRigidity.Coframe.rowPos_lt_span D i).trans
      (by omega : span D < w + 1)⟩,
      fun _ _ h => SkewCoframeRigidity.Coframe.rowPos_injective D (congrArg Fin.val h)⟩
  let cp : Fin (cellProfile U).1 ↪ Seat :=
    ⟨fun i => ⟨colPos D i, (SkewCoframeRigidity.Coframe.colPos_lt_span D i).trans
      (by omega : span D < w + 1)⟩,
      fun _ _ h => SkewCoframeRigidity.Coframe.colPos_injective D (congrArg Fin.val h)⟩
  let rows := reference_anchor_embedding rp (Fin.last w) (fun i he => by
    have h := SkewCoframeRigidity.Coframe.rowPos_lt_span D i
    have he' : rowPos D i = w := congrArg Fin.val he
    omega)
  let cols := reference_anchor_embedding cp 0 (fun i he => by
    have h := SkewCoframeRigidity.Coframe.colPos_pos D i
    have he' : colPos D i = 0 := congrArg Fin.val he
    omega)
  have hrowTop : P.xi 0 = (w : ℤ) := by
    change (cellProfile U).2.xi 0 = (w : ℤ)
    rw [← hUw, SkewRibbonPeriod.span_eq_xi_zero hU]
  have hrows (i : Fin (cellProfile U).1) : ((rp i).val : ℤ) = P.xi i.succ := by
    change (rowPos D i : ℤ) = P.xi i.succ
    rw [rowPos_cast]
    change P.xi i.succ - P.zeta (Fin.last _) = P.xi i.succ
    rw [P.zeta_last, sub_zero]
  have hcols (i : Fin (cellProfile U).1) : ((cp i).val : ℤ) = P.zeta i.castSucc := by
    change (colPos D i : ℤ) = P.zeta i.castSucc
    rw [colPos_cast]
    change P.zeta i.castSucc - P.zeta (Fin.last _) = P.zeta i.castSucc
    rw [P.zeta_last, sub_zero]
  obtain ⟨pr, V, hV, hpr, hpc, hborder⟩ :=
    ordinary_one_tail_native_border_of_anchors D hDw rows cols rfl rfl
      (fun _ => rfl) (fun _ => rfl) hdet α (ordinary_one_tail_physical_root P α hα)
      (reference_raw_nonzero hw α)
  refine ⟨pr, V, fun x => ?_, hpr, hpc, ?_⟩
  · rw [(hV x).1, (hV x).2]
    constructor
    · change x ∈ Set.range rows ↔ (x.val : ℤ) ∈ Finset.univ.image P.xi
      constructor
      · rintro ⟨i | ⟨⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, (hrows i).symm⟩
        · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hrowTop⟩
      · intro hx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        revert hi
        refine Fin.cases ?_ (fun i hi => ?_) i
        · intro hi
          exact ⟨Sum.inr (), Fin.ext (by exact_mod_cast hrowTop.symm.trans hi)⟩
        · exact ⟨Sum.inl i, Fin.ext (by exact_mod_cast (hrows i).trans hi)⟩
    · change x ∈ Set.range cols ↔ (x.val : ℤ) ∈ Finset.univ.image P.zeta
      constructor
      · rintro ⟨i | ⟨⟩, rfl⟩
        · exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, (hcols i).symm⟩
        · exact Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, P.zeta_last⟩
      · intro hx
        obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
        revert hi
        refine Fin.lastCases ?_ (fun i hi => ?_) i
        · intro hi
          exact ⟨Sum.inr (), Fin.ext (by exact_mod_cast P.zeta_last.symm.trans hi)⟩
        · exact ⟨Sum.inl i, Fin.ext (by exact_mod_cast (hcols i).trans hi)⟩
  · have hturn : SkewAreaInduction.cellPhysicalCoframe (rotate U) =
        SkewAreaInduction.physicalCoframe D.rotation := by
      unfold SkewAreaInduction.cellPhysicalCoframe
      rw [cellProfile_rotate hU, SkewAreaInduction.profileBetaDiagram_rotate]
    dsimp only
    rw [hturn]
    exact hborder

/-- Each actual cap's center is the intrinsic coframe of its own
literal live occurrence through the inclusive width. This is not a
comparison of the two parents' individual coframes. -/
theorem ordinary_one_tail_reference_center {D U : Diagram} (A : OneTailActualCap D w)
    (hU : IsConnectedSkew U) (hUw : SkewGluing.span U = w) (α : Low)
    (hα : noTailTopEval w (X - C α) = noTailPanelMonic (cellProfile U).2)
    (I : OneTailClosedFlags U w) (s : Seat) (hI : I.OmitsRow A.physicalBoard s) :
    ∀ i : Seat, PowerSeries.coeff i.val (ordinaryMappedCapCenter D w α) =
      PowerSeries.coeff i.val (SkewAreaInduction.cellPhysicalCoframe U : PS) := by
  have hr : A.rows.map Fin.valEmbedding ⊆
      insert w (SkewCoframeRigidity.Coframe.rowSet (profileBetaDiagram (cellProfile U).2)) := by
    rw [← I.full_row_labels hU hUw, show A.rows = I.rows.erase s from hI.2.1]
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_map.mp hi
    exact Finset.mem_map.mpr ⟨x, Finset.mem_of_mem_erase hx, he⟩
  have hc : SkewCoframeRigidity.Coframe.colSet (profileBetaDiagram (cellProfile U).2) ⊆
      A.cols.map Fin.valEmbedding := by
    rw [← I.proper_column_labels, show A.cols = I.cols.erase 0 from hI.2.2]
  intro i
  have h := ordinary_one_tail_source_center_at_live_root A hU hUw α
    (ordinary_one_tail_physical_root (cellProfile U).2 α hα) hr hc i
  rw [ordinary_one_tail_cap_gauge_residue_eq_center A α i] at h
  rw [ordinaryMappedCapCenter, Polynomial.coeff_coe, Polynomial.coeff_map, Polynomial.coeff_coe]
  exact h

end Physical

end SkewRestorationBash
