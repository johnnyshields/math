/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.AffineCapSolve
import SkewRestorationBash.PhysicalPoleTensor

/-!
# Compensated first rows and last columns at an ordinary pinch

The two physical cap gauges are affine in the same raw. The cleared live-reference and
live-to-zero equations give the actual zero head's first-row correction. The last input
column is the actual negative inverse column multiplied by the reciprocal gauge. At a
pinch the two formulas reduce to the centered product times the opposite and own relative
slopes, respectively (`rs:remote-residues`). Whole turn then gives the terminal formula in
`eq:two-cap-energy-EBC`, on all inclusive coordinates.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial

section Series

variable {K : Type*} [Field K] {w : ℕ}

local notation "PS" => PowerSeries K
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1)) K
local notation "e₀" => (Pi.single 0 1 : Fin (w + 1) → K)
local notation "eₜ" => (Pi.single (Fin.last w) 1 : Fin (w + 1) → K)
local notation "T[" p "]" => powerSeriesToeplitz w p

/-- The inclusive Toeplitz unit of an invertible cap coframe. -/
noncomputable def capSeriesGauge (w : ℕ) (g : (PowerSeries K)ˣ) :
    (Matrix (Fin (w + 1)) (Fin (w + 1)) K)ˣ :=
  Units.map (powerSeriesToeplitz w).toMonoidHom g

private theorem cap_series_matrix_apply (g : PS) (i j : Fin (w + 1)) :
    T[g] i j = if j.val ≤ i.val then PowerSeries.coeff (i.val - j.val) g else 0 := by
  change Shields.toeplitzLower (fun n => PowerSeries.coeff n g) (w + 1) i j = _
  exact Shields.toeplitzLower_apply _ _ _ _

private theorem cap_series_read_column (g : PS) : T[g] *ᵥ e₀ = coframeColumn w g := by
  rw [Matrix.mulVec_single_one]
  funext i
  change T[g] i 0 = PowerSeries.coeff i.val g
  rw [cap_series_matrix_apply]
  simp

private theorem cap_series_read_row (g : PS) : eₜ ᵥ* T[g] = coframeRow w g := by
  rw [Matrix.single_one_vecMul]
  funext j
  change T[g] (Fin.last w) j = PowerSeries.coeff j.rev.val g
  have hj : j.val ≤ w := Nat.lt_succ_iff.mp j.isLt
  rw [cap_series_matrix_apply]
  simp [hj, Fin.val_rev]

private theorem cap_row_mul_series (p q : PS) :
    coframeRow w p ᵥ* T[q] = coframeRow w (p * q) := by
  rw [← cap_series_read_row, Matrix.vecMul_vecMul, ← map_mul, cap_series_read_row]

private theorem cap_series_mul_column (p q : PS) :
    T[p] *ᵥ coframeColumn w q = coframeColumn w (p * q) := by
  rw [← cap_series_read_column, Matrix.mulVec_mulVec, ← map_mul, cap_series_read_column]

private theorem cap_last_row_coeff (g : PS) :
    coframeRow w g (Fin.last w) = PowerSeries.constantCoeff g := by
  simp only [coframeRow, coframeColumn, Fin.rev_last, Fin.val_zero,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

private theorem cap_series_last_basis (g : PS) (hg : PowerSeries.constantCoeff g = 1) :
    T[g] *ᵥ eₜ = eₜ := by
  rw [Matrix.mulVec_single_one]
  funext i
  change T[g] i (Fin.last w) = eₜ i
  by_cases hi : i = Fin.last w
  · subst i
    simp [cap_series_matrix_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  · have hilt : i.val < w := by
      have hle : i.val ≤ w := Nat.lt_succ_iff.mp i.isLt
      exact lt_of_le_of_ne hle (fun h => hi (Fin.ext h))
    rw [cap_series_matrix_apply, ite_eq_right (by simpa using (not_le_of_gt hilt)),
      Pi.single_eq_of_ne hi]

private theorem cap_series_first_basis (g : PS) (hg : PowerSeries.constantCoeff g = 1) :
    e₀ ᵥ* T[g] = e₀ := by
  rw [Matrix.single_one_vecMul]
  funext j
  change T[g] 0 j = e₀ j
  by_cases hj : j = 0
  · subst j
    simp [cap_series_matrix_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply, hg]
  · have hj₀ : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
    rw [cap_series_matrix_apply, ite_eq_right (by simpa using (not_le_of_gt hj₀)),
      Pi.single_eq_of_ne hj]

private theorem cap_series_inv_const (g : PSˣ) (hg : PowerSeries.constantCoeff (g : PS) = 1) :
    PowerSeries.constantCoeff (↑g⁻¹ : PS) = 1 := by
  simpa only [map_mul, map_one, hg, mul_one] using
    congrArg (fun p : PS => PowerSeries.constantCoeff p) (Units.inv_mul g)

private theorem coframe_one_column : coframeColumn w (1 : PS) = e₀ := by
  rw [← cap_series_read_column, map_one, Matrix.one_mulVec]

private theorem cap_slope_const_zero {χ : K} (hχ : χ ≠ 0) {g R d : PS}
    (hg : PowerSeries.constantCoeff g = 1) (hR : PowerSeries.constantCoeff R = 1)
    (ha : g = R + PowerSeries.C χ * d) : PowerSeries.constantCoeff d = 0 := by
  have h := congrArg (fun p : PS => PowerSeries.constantCoeff p) ha
  rw [map_add, map_mul, PowerSeries.constantCoeff_C, hg, hR] at h
  have hprod : χ * PowerSeries.constantCoeff d = 0 := by linear_combination -h
  exact (mul_eq_zero.mp hprod).resolve_left hχ

private theorem cap_row_affine_diff (χ : K) (g R d : PS) :
    coframeRow w (g * (R + PowerSeries.C χ * d)) - coframeRow w (R * g) =
      χ • coframeRow w (g * d) := by
  funext j
  simp only [coframeRow, coframeColumn, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    show g * R = R * g from mul_comm _ _, show g * (PowerSeries.C χ * d) =
      PowerSeries.C χ * (g * d) from mul_left_comm _ _ _, map_add, PowerSeries.coeff_C_mul]
  ring

private theorem cap_row_of_pinch {χ : K} {g R d e : PS}
    (ha : g = R + PowerSeries.C χ * d) (hz : ∀ n ≤ w, PowerSeries.coeff n (d * e) = 0) :
    coframeRow w (g * e) = coframeRow w (R * e) := by
  funext j
  have hj := Nat.lt_succ_iff.mp j.rev.isLt
  rw [coframeRow, coframeRow, coframeColumn, coframeColumn, ha, add_mul, mul_assoc, map_add,
    PowerSeries.coeff_C_mul, hz _ hj, mul_zero, add_zero]

/-- The affine relative slope is `R⁻¹ d`; division by the true moving gauge is division
by `1 + χ R⁻¹ d` in this relative frame. -/
theorem ordinary_relative_last_column_formula (g R : PSˣ) (d : PS) :
    (↑g⁻¹ : PS) * d = (↑((g * R⁻¹)⁻¹) : PS) * ((↑R⁻¹ : PS) * d) := by
  simp only [mul_inv_rev, inv_inv, Units.val_mul]
  calc
    (↑g⁻¹ : PS) * d = ((↑R⁻¹ : PS) * (R : PS)) * (↑g⁻¹ : PS) * d := by
      rw [Units.inv_mul, one_mul]
    _ = _ := by ring

/-- The actual normalized initial cap last column is its negative inverse last column in
the reciprocal moving gauge. The retained terminal coordinate is used even if the result is zero. -/
theorem ordinary_normalized_cap_last_column (g : PSˣ) (d : PS) (P : Mat)
    (hg : PowerSeries.constantCoeff (g : PS) = 1)
    (hP : P *ᵥ eₜ = coframeColumn w d) :
    normalizedInverse (capSeriesGauge w g) P *ᵥ eₜ = coframeColumn w ((↑g⁻¹ : PS) * d) := by
  change (T[(↑g⁻¹ : PS)] * P * T[(g : PS)]) *ᵥ eₜ = _
  rw [← Matrix.mulVec_mulVec, cap_series_last_basis _ hg, ← Matrix.mulVec_mulVec, hP,
    cap_series_mul_column]

/-- Physical padding at the initial output is preserved in the normalized first row. -/
theorem ordinary_normalized_initial_row_zero (g : PSˣ) (P : Mat)
    (hg : PowerSeries.constantCoeff (g : PS) = 1) (hP : e₀ ᵥ* P = 0) :
    e₀ ᵥ* normalizedInverse (capSeriesGauge w g) P = 0 := by
  change e₀ ᵥ* (T[(↑g⁻¹ : PS)] * P * T[(g : PS)]) = 0
  rw [← Matrix.vecMul_vecMul, ← Matrix.vecMul_vecMul,
    cap_series_first_basis _ (cap_series_inv_const g hg), hP, Matrix.zero_vecMul]

/-- The two cleared physical comparison equations give a literal `e₀` row correction to the
normalized initial cap. The original full live/zero matrices are not redefined by this formula. -/
theorem ordinary_zero_cap_row_correction (χ : K) (hχ : χ ≠ 0)
    (g h Ropp dopp : PS) (ha : h = Ropp + PowerSeries.C χ * dopp)
    (I V Z : Mat)
    (hVI : χ • V = χ • I - coframeTensor w 1 (Ropp * g))
    (hZV : χ • Z = χ • V + coframeTensor w 1 (g * h)) :
    Z = I + coframeTensor w 1 (g * dopp) := by
  have hcleared : χ • Z = χ • I +
      (coframeTensor w 1 (g * h) - coframeTensor w 1 (Ropp * g)) := by
    rw [hZV, hVI]
    abel
  have ht : coframeTensor w 1 (g * h) - coframeTensor w 1 (Ropp * g) =
      χ • coframeTensor w 1 (g * dopp) := by
    have hr := cap_row_affine_diff (w := w) χ g Ropp dopp
    rw [ha] at ⊢
    apply Matrix.ext
    intro i j
    have hj := congrFun hr j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hj
    simp only [coframeTensor, Matrix.vecMulVec_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, ← mul_sub, hj]
    ring
  rw [ht, ← smul_add] at hcleared
  apply Matrix.ext
  intro i j
  apply mul_left_cancel₀ hχ
  simpa only [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hcleared i) j

/-- The actual zero reference's compensated first row and last input are determined on the
full inclusive band. The first row simplifies using the quadratic pinch, not an equality
of the two individual gauges. -/
theorem ordinary_pinched_zero_endpoints (χ : K) (hχ : χ ≠ 0)
    (g h : PSˣ) (R Ropp d dopp : PS)
    (hg : PowerSeries.constantCoeff (g : PS) = 1)
    (hh : PowerSeries.constantCoeff (h : PS) = 1)
    (hRopp : PowerSeries.constantCoeff Ropp = 1)
    (hgl : (g : PS) = R + PowerSeries.C χ * d)
    (hgr : (h : PS) = Ropp + PowerSeries.C χ * dopp)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (d * dopp) = 0)
    (P V Z : Mat) (hPfirst : e₀ ᵥ* P = 0) (hPlast : P *ᵥ eₜ = coframeColumn w d)
    (hlive : χ • V = χ • normalizedInverse (capSeriesGauge w g) P -
      coframeTensor w 1 (Ropp * (g : PS)))
    (hzero : χ • Z = χ • V + coframeTensor w 1 ((g : PS) * (h : PS))) :
    Z = normalizedInverse (capSeriesGauge w g) P +
        Matrix.vecMulVec e₀ (e₀ ᵥ* Z) ∧
      e₀ ᵥ* Z = coframeRow w (R * dopp) ∧
      Z *ᵥ eₜ = coframeColumn w ((↑g⁻¹ : PS) * d) := by
  let I := normalizedInverse (capSeriesGauge w g) P
  let r := (g : PS) * dopp
  have hZ : Z = I + coframeTensor w 1 r :=
    ordinary_zero_cap_row_correction χ hχ g h Ropp dopp hgr I V Z hlive hzero
  have hTrow : e₀ ᵥ* coframeTensor w 1 r = coframeRow w r := by
    rw [Matrix.single_one_vecMul]
    funext j
    simp [Matrix.row_apply, coframeTensor, coframe_one_column, Matrix.vecMulVec_apply]
  have hrow : e₀ ᵥ* Z = coframeRow w r := by
    rw [hZ, Matrix.vecMul_add, ordinary_normalized_initial_row_zero g P hg hPfirst,
      zero_add, hTrow]
  have hrw : (coframeRow w r) (Fin.last w) = 0 := by
    rw [cap_last_row_coeff]
    change PowerSeries.constantCoeff ((g : PS) * dopp) = 0
    rw [map_mul, cap_slope_const_zero hχ hh hRopp hgr, mul_zero]
  have hTcol : coframeTensor w 1 r *ᵥ eₜ = 0 := by
    rw [Matrix.mulVec_single_one]
    funext i
    simp [Matrix.col_apply, coframeTensor, Matrix.vecMulVec_apply, hrw]
  refine ⟨?_, hrow.trans (cap_row_of_pinch hgl hquad), ?_⟩
  · simpa only [coframeTensor, coframe_one_column, hrow] using hZ
  · rw [hZ, Matrix.add_mulVec, hTcol, add_zero]
    exact ordinary_normalized_cap_last_column g d P hg hPlast

/-- The reversed whole cap product multiplies the actual last-column series into the
opposite actual first row. This identity does not require the pinch: the moving gauge
cancels. The pinch is needed for the further rewrite with the centered product. -/
theorem ordinary_opposite_row_compensation (g h : PSˣ) (d : PS) :
    coframeRow w ((g : PS) * (h : PS)) ᵥ* T[(↑g⁻¹ : PS) * d] =
      coframeRow w ((h : PS) * d) := by
  rw [cap_row_mul_series]
  congr 1
  calc
    (g : PS) * (h : PS) * ((↑g⁻¹ : PS) * d) =
        (h : PS) * ((g : PS) * (↑g⁻¹ : PS)) * d := by ring
    _ = _ := by rw [Units.mul_inv, mul_one]

/-- Reflect a complete inclusive matrix by transposing and turning its coordinate indices. -/
def ordinaryCapTurn (A : Mat) : Mat :=
  A.transpose.submatrix Fin.revPerm Fin.revPerm

private theorem ordinary_cap_turn_mul (A B : Mat) :
    ordinaryCapTurn (A * B) = ordinaryCapTurn B * ordinaryCapTurn A := by
  simp only [ordinaryCapTurn, Matrix.transpose_mul, Matrix.submatrix_mul_equiv]

private theorem ordinary_cap_turn_sub (A B : Mat) :
    ordinaryCapTurn (A - B) = ordinaryCapTurn A - ordinaryCapTurn B := rfl

private theorem ordinary_cap_turn_toeplitz (p : PS) : ordinaryCapTurn T[p] = T[p] := by
  apply Matrix.ext
  intro i j
  change T[p] j.rev i.rev = T[p] i j
  rw [cap_series_matrix_apply, cap_series_matrix_apply]
  have hi := Nat.lt_succ_iff.mp i.isLt
  have hj := Nat.lt_succ_iff.mp j.isLt
  have hf : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have hs : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  simp only [hf, hs]

private theorem ordinary_cap_turn_tensor (p q : PS) :
    ordinaryCapTurn (coframeTensor w p q) = coframeTensor w q p := by
  apply Matrix.ext
  intro i j
  change coframeColumn w p j.rev * coframeRow w q i.rev =
    coframeColumn w q i * coframeRow w p j
  simp [coframeRow, Fin.rev_rev, mul_comm]

/-- Turn a normalized matrix into its opposite frame using the *whole* pair of cap gauges. -/
noncomputable def ordinaryCapFrameTurn (g h : PSˣ) (A : Mat) : Mat :=
  T[(↑((h * g)⁻¹) : PS)] * ordinaryCapTurn A * T[(↑(h * g) : PS)]

private theorem ordinary_cap_frame_turn_sub (g h : PSˣ) (A B : Mat) :
    ordinaryCapFrameTurn g h (A - B) =
      ordinaryCapFrameTurn g h A - ordinaryCapFrameTurn g h B := by
  simp only [ordinaryCapFrameTurn, ordinary_cap_turn_sub, mul_sub, sub_mul]

/-- Raw turn precedes own normalization. Conjugation by the cap-product multiplier is
derived by canceling the opposite gauge on both sides. -/
theorem ordinary_cap_frame_turn_normalized (g h : PSˣ) (P : Mat) :
    ordinaryCapFrameTurn g h (normalizedInverse (capSeriesGauge w h) P) =
      normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn P) := by
  let A := ordinaryCapTurn P
  have hc : T[(↑h⁻¹ : PS)] * T[(h : PS)] = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hcancel (B : Mat) : T[(↑h⁻¹ : PS)] * (T[(h : PS)] * B) = B := by
    rw [← mul_assoc, hc, one_mul]
  change T[(↑((h * g)⁻¹) : PS)] *
      ordinaryCapTurn (T[(↑h⁻¹ : PS)] * P * T[(h : PS)]) *
      T[(↑(h * g) : PS)] =
    T[(↑g⁻¹ : PS)] * A * T[(g : PS)]
  simp only [ordinary_cap_turn_mul, ordinary_cap_turn_toeplitz, mul_inv_rev, Units.val_mul,
    map_mul, mul_assoc, hcancel, A]

private theorem ordinary_cap_frame_turn_boundary (g h : PSˣ) (d : PS) :
    ordinaryCapFrameTurn g h (coframeTensor w 1 ((h : PS) * d)) =
      coframeTensor w ((↑g⁻¹ : PS) * d) ((g : PS) * (h : PS)) := by
  rw [ordinaryCapFrameTurn, ordinary_cap_turn_tensor, power_series_toeplitz_mul_coframe_tensor]
  have hleft : (↑((h * g)⁻¹) : PS) * ((h : PS) * d) = (↑g⁻¹ : PS) * d := by
    simp only [mul_inv_rev, Units.val_mul, mul_assoc]
    rw [← mul_assoc (↑h⁻¹ : PS), Units.inv_mul, one_mul]
  rw [hleft, one_mul, Units.val_mul, mul_comm (h : PS)]

/-- The opposite initial correction turns into exactly the own last-column correction in
`eq:two-cap-energy-EBC`. The last input of the terminal cap is zero after normalization;
no condition on its last output row is imposed. -/
theorem ordinary_physical_EBC (g h : PSˣ) (d : PS) (Pzero Pcap : Mat)
    (hg : PowerSeries.constantCoeff (g : PS) = 1)
    (hh : PowerSeries.constantCoeff (h : PS) = 1)
    (hcap : normalizedInverse (capSeriesGauge w h) Pcap =
      normalizedInverse (capSeriesGauge w h) Pzero - coframeTensor w 1 ((h : PS) * d))
    (hlast : normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn Pzero) *ᵥ eₜ =
      coframeColumn w ((↑g⁻¹ : PS) * d)) :
    let Z := normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn Pzero)
    let J := normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn Pcap)
    let ρ := coframeRow w ((g : PS) * (h : PS))
    J = Z - Matrix.vecMulVec (Z *ᵥ eₜ) ρ ∧ J *ᵥ eₜ = 0 := by
  dsimp only
  have he := congrArg (ordinaryCapFrameTurn g h) hcap
  rw [ordinary_cap_frame_turn_sub, ordinary_cap_frame_turn_normalized,
    ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_boundary] at he
  have hρ : coframeRow w ((g : PS) * (h : PS)) (Fin.last w) = 1 := by
    rw [cap_last_row_coeff, map_mul, hg, hh, mul_one]
  refine ⟨by simpa only [coframeTensor, hlast] using he, ?_⟩
  rw [he, Matrix.sub_mulVec, hlast, Matrix.mulVec_single_one]
  funext i
  simp [coframeTensor, Matrix.col_apply, Matrix.vecMulVec_apply, hρ]

/-- Raw padding is carried as a row and a column under the true whole turn. This is a
statement about `P`, not a claim that the normalized terminal cap has zero last row. -/
theorem ordinary_cap_turn_padding (P : Mat) (hr : ∀ j, P 0 j = 0) (hc : ∀ i, P i 0 = 0) :
    (∀ j, ordinaryCapTurn P (Fin.last w) j = 0) ∧
      (∀ i, ordinaryCapTurn P i (Fin.last w) = 0) := by
  constructor
  · intro j
    change P j.rev (Fin.last w).rev = 0
    rw [Fin.rev_last, hc]
  · intro i
    change P (Fin.last w).rev i.rev = 0
    rw [Fin.rev_last, hr]

/-- EBC follows from the two actual cleared live/zero receipts and the shared quadratic
vanishing. The opposite zero head is physically turned before own normalization. -/
theorem ordinary_balanced_EBC_of_cleared_refs
    (χ : K) (hχ : χ ≠ 0) (g h : PSˣ) (R Ropp d dopp : PS)
    (hg : PowerSeries.constantCoeff (g : PS) = 1)
    (hh : PowerSeries.constantCoeff (h : PS) = 1)
    (hRopp : PowerSeries.constantCoeff Ropp = 1)
    (hgl : (g : PS) = R + PowerSeries.C χ * d)
    (hgr : (h : PS) = Ropp + PowerSeries.C χ * dopp)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (d * dopp) = 0)
    (P Popp PzeroOpp V Vopp : Mat)
    (hPfirst : e₀ ᵥ* P = 0) (hPlast : P *ᵥ eₜ = coframeColumn w d)
    (hV : χ • V = χ • normalizedInverse (capSeriesGauge w g) P -
      coframeTensor w 1 (Ropp * (g : PS)))
    (hZ : χ • normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn PzeroOpp) =
      χ • V + coframeTensor w 1 ((g : PS) * (h : PS)))
    (hVo : χ • Vopp = χ • normalizedInverse (capSeriesGauge w h) Popp -
      coframeTensor w 1 (R * (h : PS)))
    (hZo : χ • normalizedInverse (capSeriesGauge w h) PzeroOpp =
      χ • Vopp + coframeTensor w 1 ((h : PS) * (g : PS))) :
    let Z := normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn PzeroOpp)
    let ρ := coframeRow w ((g : PS) * (h : PS))
    let J := normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn Popp)
    J = Z - Matrix.vecMulVec (Z *ᵥ eₜ) ρ ∧
      J *ᵥ eₜ = 0 ∧ e₀ ᵥ* Z = coframeRow w (R * dopp) := by
  dsimp only
  obtain ⟨_, hr, hb⟩ := ordinary_pinched_zero_endpoints χ hχ g h R Ropp d dopp hg hh hRopp
    hgl hgr hquad P V _ hPfirst hPlast hV hZ
  have hop := ordinary_zero_cap_row_correction χ hχ (h : PS) (g : PS) R d hgl
    (normalizedInverse (capSeriesGauge w h) Popp) Vopp
    (normalizedInverse (capSeriesGauge w h) PzeroOpp) hVo hZo
  have hcap : normalizedInverse (capSeriesGauge w h) Popp =
      normalizedInverse (capSeriesGauge w h) PzeroOpp - coframeTensor w 1 ((h : PS) * d) := by
    rw [hop, add_sub_cancel_right]
  obtain ⟨hterm, ht⟩ := ordinary_physical_EBC g h d PzeroOpp Popp hg hh hcap hb
  exact ⟨hterm, ht, hr⟩

private theorem cap_centered_product_relatives (R Ropp : PSˣ) (d : PS) :
    ((R : PS) * (Ropp : PS)) * ((↑Ropp⁻¹ : PS) * d) = (R : PS) * d := by
  rw [mul_assoc (R : PS) (Ropp : PS), ← mul_assoc (Ropp : PS), Units.mul_inv, one_mul]

/-- Express the centered compensation with `B₀` and the relative slope of either chosen
reading. The coframe row is reversed only after the series multiplication. -/
theorem ordinary_centered_opposite_row (R Ropp : PSˣ) (d : PS) :
    coframeRow w (((R : PS) * (Ropp : PS)) * ((↑Ropp⁻¹ : PS) * d)) =
      coframeRow w ((R : PS) * d) := by
  rw [cap_centered_product_relatives]

/-- The moving row `ρ M_b` reads as `rev(B₀ a)` through the inclusive width once the
actual product of the two affine slopes vanishes there. -/
theorem ordinary_moving_row_eq_centered_relative (χ : K) (g h R Ropp : PSˣ) (d dopp : PS)
    (ha : (h : PS) = (Ropp : PS) + PowerSeries.C χ * dopp)
    (hquad : ∀ n ≤ w, PowerSeries.coeff n (d * dopp) = 0) :
    coframeRow w ((g : PS) * (h : PS)) ᵥ* T[(↑g⁻¹ : PS) * d] =
      coframeRow w (((R : PS) * (Ropp : PS)) * ((↑R⁻¹ : PS) * d)) := by
  rw [ordinary_opposite_row_compensation, cap_row_of_pinch (w := w) (e := d) ha
    (fun n hn => by simpa only [mul_comm dopp d] using hquad n hn)]
  rw [mul_comm (R : PS) (Ropp : PS), ordinary_centered_opposite_row]

end Series

section Physical

open SkewGluing SkewAreaInduction

local notation "Kp" => PhysicalCoframeField

private noncomputable abbrev physicalLowerInclude (w : ℕ) : markedCapLowerField w →+* Kp :=
  algebraMap (markedCapLowerField w) Kp

/-- The actual affine slope as a series over the original physical field. -/
noncomputable def ordinaryMappedCapSlope (D : Diagram) (w : ℕ) : PowerSeries Kp :=
  (directedMarkedCapSlope D w).map (physicalLowerInclude w)

/-- The actual cap value on the common shifted coordinate `χ = 0`. -/
noncomputable def ordinaryMappedCapCenter (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    PowerSeries Kp :=
  (directedMarkedCapCenter D w α).map (physicalLowerInclude w)

/-- Evaluation at the single fresh physical raw gives the exact affine formula used by
the compensated-row consumer. No top coefficient is omitted from the evaluation. -/
theorem ordinary_actual_cap_affine_series (D : Diagram) (w : ℕ) (α : markedCapLowerField w) :
    (directedMarkedCap D w : PowerSeries Kp) = ordinaryMappedCapCenter D w α +
      PowerSeries.C (physicalCoframeLetters w - physicalLowerInclude w α) *
        ordinaryMappedCapSlope D w := by
  let f := physicalLowerInclude w
  have hC : (markedCapRawEval w).comp Polynomial.C = f := by
    apply RingHom.ext
    intro a
    exact Polynomial.aeval_C (physicalCoframeLetters w) a
  have hα : markedCapRawEval w (C α) = f α := Polynomial.aeval_C (physicalCoframeLetters w) α
  have hX : markedCapRawEval w X = physicalCoframeLetters w := Polynomial.aeval_X _
  have h := (directed_marked_cap_affine D w α).symm
  simp only [ordinaryRawCoframe, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_sub, Polynomial.map_map, hC, hα, hX] at h
  have hp : directedMarkedCap D w = (directedMarkedCapCenter D w α).map f +
      C (physicalCoframeLetters w - f α) * (directedMarkedCapSlope D w).map f := by
    rw [h, Polynomial.C_sub]
    ring
  simpa only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
    ordinaryMappedCapCenter, ordinaryMappedCapSlope, f] using
    congrArg (fun p : Polynomial Kp => (p : PowerSeries Kp)) hp

/-- The constant of the actual cut cap is the constant of the original whole coframe. -/
theorem ordinary_actual_cap_const_one (D : Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) :
    PowerSeries.constantCoeff (directedMarkedCap D w : PowerSeries Kp) = 1 := by
  have hp : (cellPhysicalCoframe D).coeff 0 = (directedMarkedCap D w).coeff 0 :=
    physical_coframe_coeff_eq_before_cut (profileBetaDiagram_connected _) hc (Nat.zero_lt_succ w)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, ← hp,
    cellPhysicalCoframe_coeff_zero]

/-- The zero quadratic product of the actual solved slopes transfers faithfully to the
physical coefficient field used by the balanced zero and EBC identities. -/
theorem mapped_ordinary_pinch_quad_zero {D : Diagram} {w : ℕ}
    (hz : ∀ n ≤ w, (directedMarkedCapSlope D w * directedMarkedCapSlope (rotate D) w).coeff n = 0) :
    ∀ n ≤ w, PowerSeries.coeff n (ordinaryMappedCapSlope D w *
      ordinaryMappedCapSlope (rotate D) w) = 0 := by
  intro n hn
  unfold ordinaryMappedCapSlope
  rw [← Polynomial.coe_mul, ← Polynomial.map_mul, Polynomial.coeff_coe, Polynomial.coeff_map,
    hz n hn, map_zero]

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_pos colPos_pos)

local notation "Bof" D => profileBetaDiagram (Sigma.snd (cellProfile D))
local notation "Raw[" w "]" => Matrix (Fin (w + 1)) (Fin (w + 1)) Kp

private theorem pinch_embedded_zero {w : ℕ} {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ Fin (w + 1)) (cols : C ↪ Fin (w + 1)) (B : Matrix C I Kp)
    (i j : Fin (w + 1)) (h : i ∉ Set.range cols ∨ j ∉ Set.range rows) :
    embeddedNegativeInverse rows cols B i j = 0 := by
  change (-(((1 : Raw[w]).submatrix cols id).transpose * B *
    (1 : Raw[w]).submatrix rows id)) i j = 0
  rcases h with hi | hj
  · have he (c : C) : ((1 : Raw[w]).submatrix cols id).transpose i c = 0 :=
      Matrix.one_apply_ne (fun he => hi ⟨c, he⟩)
    simp only [Matrix.neg_apply, Matrix.mul_apply, he, zero_mul, Finset.sum_const_zero, neg_zero]
  · have he (r : I) : ((1 : Raw[w]).submatrix rows id) r j = 0 :=
      Matrix.one_apply_ne (fun he => hj ⟨r, he⟩)
    simp only [Matrix.neg_apply, Matrix.mul_apply, he, mul_zero, Finset.sum_const_zero, neg_zero]

private theorem pinch_embedded_at_flags {w : ℕ} {I C : Type*} [Fintype I] [Fintype C]
    (rows : I ↪ Fin (w + 1)) (cols : C ↪ Fin (w + 1)) (B : Matrix C I Kp)
    (c : C) (r : I) : embeddedNegativeInverse rows cols B (cols c) (rows r) = -B c r := by
  classical
  change (-(((1 : Raw[w]).submatrix cols id).transpose * B *
    (1 : Raw[w]).submatrix rows id)) (cols c) (rows r) = _
  rw [Matrix.neg_apply, Matrix.mul_apply, Finset.sum_eq_single r]
  · rw [Matrix.mul_apply, Finset.sum_eq_single c]
    · change -((1 : Raw[w]) (cols c) (cols c) * B c r *
        (1 : Raw[w]) (rows r) (rows r)) = -B c r
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq, one_mul, mul_one]
    · intro k _ hk
      have hn : cols k ≠ cols c := fun h => hk (cols.injective h)
      simp [hn]
    · simp
  · intro i _ hi
    have hn : rows i ≠ rows r := fun h => hi (rows.injective h)
    simp [hn]
  · simp

/-- The actual affine slope is exactly the last input column of the embedded physical cap
inverse. The given embeddings retain the literal matched row and column positions of the
same inclusive cap. Missing terminal rows and missing output flags are zero, separately. -/
theorem mapped_ordinary_cap_last_input {D : Diagram} {w : ℕ}
    (rows cols : MarkedCapSeat D w ↪ Fin (w + 1))
    (hr : ∀ i, (rows i).val = rowPos (Bof D) i.val)
    (hc : ∀ i, (cols i).val = colPos (Bof D) i.val) :
    let B := ((markedCapLowerMatrix D w)⁻¹).map (physicalLowerInclude w)
    embeddedNegativeInverse rows cols B *ᵥ (Pi.single (Fin.last w) 1) =
      coframeColumn w (ordinaryMappedCapSlope D w) := by
  classical
  intro B
  rw [Matrix.mulVec_single_one]
  funext j
  change embeddedNegativeInverse rows cols B j (Fin.last w) =
    PowerSeries.coeff j.val (ordinaryMappedCapSlope D w)
  by_cases hm : Fin.last w ∈ Set.range rows
  · obtain ⟨r, hrow⟩ := hm
    have hrw : rowPos (Bof D) r.val = w := (hr r).symm.trans (congrArg Fin.val hrow)
    by_cases hcj : j ∈ Set.range cols
    · obtain ⟨c, rfl⟩ := hcj
      rw [← hrow, pinch_embedded_at_flags, ordinaryMappedCapSlope,
        Polynomial.coeff_coe, Polynomial.coeff_map]
      have hcoef : (directedMarkedCapSlope D w).coeff (cols c).val =
          -(markedCapLowerMatrix D w)⁻¹ c r := by
        rw [directed_marked_cap_slope_of_terminal_row r hrw]
        change (∑ i : MarkedCapSeat D w,
          monomial (colPos (Bof D) i.val) (-(markedCapLowerMatrix D w)⁻¹ i r)).coeff
            (cols c).val = _
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, ← hc]
        rw [Finset.sum_eq_single c]
        · simp
        · intro i _ hi
          have hne : (cols i).val ≠ (cols c).val := fun h => hi (cols.injective (Fin.ext h))
          simp [hne]
        · simp
      simp only [B, Matrix.map_apply, hcoef, map_neg]
    · rw [pinch_embedded_zero rows cols B _ _ (Or.inl hcj)]
      have hzero : (directedMarkedCapSlope D w).coeff j.val = 0 := by
        apply directed_marked_cap_slope_coeff_zero_of_absent_column
        intro i hi
        exact hcj ⟨i, Fin.ext ((hc i).trans hi)⟩
      rw [ordinaryMappedCapSlope, Polynomial.coeff_coe, Polynomial.coeff_map, hzero, map_zero]
  · rw [pinch_embedded_zero rows cols B _ _ (Or.inr hm)]
    have hzero : directedMarkedCapSlope D w = 0 := by
      apply directed_marked_cap_slope_zero_of_absent_row
      intro i hi
      exact hm ⟨i, Fin.ext ((hr i).trans hi)⟩
    simp [ordinaryMappedCapSlope, hzero]

/-- The removed true initial row and column are both absent in the raw embedding of a
proper cap. This statement does not erase any entry of its own normalized last row. -/
theorem ordinary_embedded_initial_padding {D : Diagram} {w : ℕ}
    (rows cols : MarkedCapSeat D w ↪ Fin (w + 1))
    (hr : ∀ i, (rows i).val = rowPos (Bof D) i.val)
    (hc : ∀ i, (cols i).val = colPos (Bof D) i.val)
    (B : Matrix (MarkedCapSeat D w) (MarkedCapSeat D w) Kp) :
    (∀ j, embeddedNegativeInverse rows cols B 0 j = 0) ∧
      (∀ i, embeddedNegativeInverse rows cols B i 0 = 0) := by
  have hrow : (0 : Fin (w + 1)) ∉ Set.range rows := by
    rintro ⟨i, hi⟩
    have hz := (hr i).symm.trans (congrArg Fin.val hi)
    exact (Nat.ne_of_gt (rowPos_pos (Bof D) i.val)) hz
  have hcol : (0 : Fin (w + 1)) ∉ Set.range cols := by
    rintro ⟨i, hi⟩
    have hz := (hc i).symm.trans (congrArg Fin.val hi)
    exact (Nat.ne_of_gt (colPos_pos (Bof D) i.val)) hz
  exact ⟨fun j => pinch_embedded_zero rows cols B 0 j (Or.inl hcol),
    fun i => pinch_embedded_zero rows cols B i 0 (Or.inr hrow)⟩

/-- The actual full cap series is a unit, using its true initial constant. -/
noncomputable def ordinaryMarkedCapUnit (D : Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) : (PowerSeries Kp)ˣ :=
  normalizedSeriesUnit (directedMarkedCap D w : PowerSeries Kp)
    (ordinary_actual_cap_const_one D w hc)

private theorem ordinary_mapped_center_const_one (D : Diagram) (w : ℕ)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) (α : markedCapLowerField w) :
    PowerSeries.constantCoeff (ordinaryMappedCapCenter D w α) = 1 := by
  have hzero : (directedMarkedCapSlope D w).coeff 0 = 0 := by
    apply directed_marked_cap_slope_coeff_zero_of_absent_column
    intro i hi
    exact (Nat.ne_of_gt (colPos_pos (Bof D) i.val)) hi
  have hsl : PowerSeries.constantCoeff (ordinaryMappedCapSlope D w) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ordinaryMappedCapSlope,
      Polynomial.coeff_coe, Polynomial.coeff_map, hzero, map_zero]
  have h := congrArg (fun p : PowerSeries Kp => PowerSeries.constantCoeff p)
    (ordinary_actual_cap_affine_series D w α)
  rw [ordinary_actual_cap_const_one D w hc, map_add, map_mul, hsl, mul_zero, add_zero] at h
  exact h.symm

private theorem ordinary_shifted_raw_ne_zero {w : ℕ} (hw : 0 < w) (α : markedCapLowerField w) :
    physicalCoframeLetters w - physicalLowerInclude w α ≠ 0 := by
  intro h
  apply Polynomial.X_sub_C_ne_zero α
  apply marked_cap_raw_eval_injective hw
  rw [map_sub, map_zero,
    show markedCapRawEval w X = physicalCoframeLetters w from Polynomial.aeval_X _,
    show markedCapRawEval w (C α) = physicalLowerInclude w α from Polynomial.aeval_C _ _]
  exact h

/-- Apply the balanced EBC consumer to the original bounded proper caps. The affine series,
the endpoint padding and the negative inverse column are all read from the same actual
embedding. The four remaining receipts are the two physical live-reference comparisons
and the two live-to-nonspanning-zero comparisons. -/
theorem ordinary_balanced_EBC_of_actual_caps {D : Diagram} {w : ℕ} (hw : 0 < w)
    (cl : HasPhysicalSquareCutBefore D (w + 1))
    (cr : HasPhysicalSquareCutBefore (rotate D) (w + 1))
    (α : markedCapLowerField w)
    (rows cols : MarkedCapSeat D w ↪ Fin (w + 1))
    (rowsOpp colsOpp : MarkedCapSeat (rotate D) w ↪ Fin (w + 1))
    (hrows : ∀ i, (rows i).val = rowPos (Bof D) i.val)
    (hcols : ∀ i, (cols i).val = colPos (Bof D) i.val)
    (hrowsOpp : ∀ i, (rowsOpp i).val = rowPos (Bof(rotate D)) i.val)
    (hcolsOpp : ∀ i, (colsOpp i).val = colPos (Bof(rotate D)) i.val)
    (PzeroOpp V Vopp : Raw[w])
    (hz : ∀ n ≤ w, (directedMarkedCapSlope D w *
      directedMarkedCapSlope (rotate D) w).coeff n = 0) :
    let g := ordinaryMarkedCapUnit D w cl
    let h := ordinaryMarkedCapUnit (rotate D) w cr
    let R := ordinaryMappedCapCenter D w α
    let Ropp := ordinaryMappedCapCenter (rotate D) w α
    let dOpp := ordinaryMappedCapSlope (rotate D) w
    let χ := physicalCoframeLetters w - physicalLowerInclude w α
    let P := embeddedNegativeInverse rows cols
      (((markedCapLowerMatrix D w)⁻¹).map (physicalLowerInclude w))
    let Popp := embeddedNegativeInverse rowsOpp colsOpp
      (((markedCapLowerMatrix (rotate D) w)⁻¹).map (physicalLowerInclude w))
    let Z := normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn PzeroOpp)
    let Zo := normalizedInverse (capSeriesGauge w h) PzeroOpp
    let J := normalizedInverse (capSeriesGauge w g) (ordinaryCapTurn Popp)
    let ρ := coframeRow w ((g : PowerSeries Kp) * (h : PowerSeries Kp))
    (χ • V = χ • normalizedInverse (capSeriesGauge w g) P -
      coframeTensor w 1 (Ropp * (g : PowerSeries Kp))) →
    (χ • Z = χ • V + coframeTensor w 1 ((g : PowerSeries Kp) * (h : PowerSeries Kp))) →
    (χ • Vopp = χ • normalizedInverse (capSeriesGauge w h) Popp -
      coframeTensor w 1 (R * (h : PowerSeries Kp))) →
    (χ • Zo = χ • Vopp + coframeTensor w 1 ((h : PowerSeries Kp) * (g : PowerSeries Kp))) →
    J = Z - Matrix.vecMulVec (Z *ᵥ Pi.single (Fin.last w) 1) ρ ∧
      J *ᵥ Pi.single (Fin.last w) 1 = 0 ∧
      Pi.single 0 1 ᵥ* Z = coframeRow w (R * dOpp) ∧
      (∀ j, ordinaryCapTurn Popp (Fin.last w) j = 0) ∧
      (∀ i, ordinaryCapTurn Popp i (Fin.last w) = 0) := by
  intro g h R Ropp dOpp χ P Popp Z Zo J ρ hV hZ hVo hZo
  have hr : ∀ j, P 0 j = 0 :=
    (ordinary_embedded_initial_padding rows cols hrows hcols _).1
  have hfirst : (Pi.single 0 1 : Fin (w + 1) → Kp) ᵥ* P = 0 := by
    rw [Matrix.single_one_vecMul]
    funext j
    exact hr j
  have hEBC := ordinary_balanced_EBC_of_cleared_refs χ (ordinary_shifted_raw_ne_zero hw α)
    g h R Ropp (ordinaryMappedCapSlope D w) dOpp
    (ordinary_actual_cap_const_one D w cl) (ordinary_actual_cap_const_one (rotate D) w cr)
    (ordinary_mapped_center_const_one (rotate D) w cr α)
    (ordinary_actual_cap_affine_series D w α) (ordinary_actual_cap_affine_series (rotate D) w α)
    (mapped_ordinary_pinch_quad_zero hz) P Popp PzeroOpp V Vopp hfirst
    (mapped_ordinary_cap_last_input rows cols hrows hcols) hV hZ hVo hZo
  have hpad := ordinary_embedded_initial_padding rowsOpp colsOpp hrowsOpp hcolsOpp
    (((markedCapLowerMatrix (rotate D) w)⁻¹).map (physicalLowerInclude w))
  exact ⟨hEBC.1, hEBC.2.1, hEBC.2.2, ordinary_cap_turn_padding Popp hpad.1 hpad.2⟩

end Physical

end SkewRestorationBash
