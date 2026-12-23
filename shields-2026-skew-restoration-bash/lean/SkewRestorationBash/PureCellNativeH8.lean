/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstHighH8
import SkewRestorationBash.PureCellHeadWordBridge

/-!
# Native endpoint transport for the first-grid pencil

A terminal native contact uses its last output column. Turning the entire
terminal tensor through the pair of actual gauges puts the opposite native
column into the full regular starting row. The same product gauge occurs
on both sides; no within-head crossing is suppressed.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

variable {w : ℕ} {K : Type*} [Field K]
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "Vec" => Seat → K
local notation "PS" => PowerSeries K
local notation "e₀" => (Pi.single (0 : Seat) (1 : K) : Vec)
local notation "e𝑤" => (Pi.single (Fin.last w) (1 : K) : Vec)

private theorem h8_toeplitz_turn (g : PS) :
    ordinaryCapTurn (powerSeriesToeplitz w g) = (powerSeriesToeplitz w g : Mat) := by
  ext i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k g) (w + 1) j.rev i.rev =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k g) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  have hi := i.isLt
  have hj := j.isLt
  have h₁ : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have h₂ : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  simp only [h₁, h₂]

private theorem h8_terminal_row_reverse (B : Mat) (hB : ordinaryCapTurn B = B) :
    (e𝑤 ᵥ* B) ∘ Fin.rev = B *ᵥ e₀ := by
  rw [Matrix.single_one_vecMul, Matrix.mulVec_single_one]
  funext j
  have he := congrArg (fun M : Mat => M j 0) hB
  change B (0 : Seat).rev j.rev = B j 0 at he
  rw [Fin.rev_zero] at he
  exact he

/-- The complete terminal native tensor turns to the first output row with
the same paired product multiplier on the unreversed input. -/
theorem h8_turn_terminal_native_tensor (g h : PSˣ) (b : Vec) :
    let B : Mat := powerSeriesToeplitz w (↑(h * g) : PS)
    ordinaryCapFrameTurn g h (Matrix.vecMulVec b (e𝑤 ᵥ* B)) =
      Matrix.vecMulVec e₀ ((b ∘ Fin.rev) ᵥ* B) := by
  let B : Mat := powerSeriesToeplitz w (↑(h * g) : PS)
  let A : Mat := powerSeriesToeplitz w (↑((h * g)⁻¹) : PS)
  have he : ordinaryCapTurn (Matrix.vecMulVec b (e𝑤 ᵥ* B)) =
      Matrix.vecMulVec ((e𝑤 ᵥ* B) ∘ Fin.rev) (b ∘ Fin.rev) := by
    apply Matrix.ext
    intro i j
    change b j.rev * (e𝑤 ᵥ* B) i.rev = (e𝑤 ᵥ* B) i.rev * b j.rev
    exact mul_comm _ _
  have hB : ordinaryCapTurn B = B := h8_toeplitz_turn _
  have hA : A * B = 1 := by
    change powerSeriesToeplitz w (↑((h * g)⁻¹) : PS) *
      powerSeriesToeplitz w (↑(h * g) : PS) = _
    rw [← map_mul, Units.inv_mul, map_one]
  change A * ordinaryCapTurn (Matrix.vecMulVec b (e𝑤 ᵥ* B)) * B = _
  rw [he, h8_terminal_row_reverse B hB, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]

/-- H8a in the starting reading. The two physical turns are part of the
actual word comparison, and the *entire* terminal correction is transported. -/
theorem h8_initial_native_model_of_terminal {g h : PSˣ}
    (T I Nopp N : Mat) (b : Vec)
    (hIT : ordinaryCapTurn T = I) (hNN : ordinaryCapTurn Nopp = N)
    (hTerminal : normalizedInverse (capSeriesGauge w h) Nopp =
      normalizedInverse (capSeriesGauge w h) T +
        Matrix.vecMulVec b (e𝑤 ᵥ* powerSeriesToeplitz w (↑(h * g) : PS))) :
    normalizedInverse (capSeriesGauge w g) I = normalizedInverse (capSeriesGauge w g) N -
      Matrix.vecMulVec e₀ ((b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w (↑(h * g) : PS)) := by
  have hf := congrArg (ordinaryCapFrameTurn g h) hTerminal
  have hadd (X Y : Mat) : ordinaryCapFrameTurn g h (X + Y) =
      ordinaryCapFrameTurn g h X + ordinaryCapFrameTurn g h Y := by
    have ht : ordinaryCapTurn (X + Y) = ordinaryCapTurn X + ordinaryCapTurn Y := rfl
    simp only [ordinaryCapFrameTurn, ht, Matrix.mul_add, Matrix.add_mul]
  rw [hadd, ordinary_cap_frame_turn_normalized, ordinary_cap_frame_turn_normalized,
    hIT, hNN, h8_turn_terminal_native_tensor] at hf
  exact (eq_sub_iff_add_eq).2 hf.symm

/-- Calibrate the terminal contact using the actual reflected initial
creation column. The residual row is the paired product row in this
direction, including its value on the true terminal input. -/
theorem h8_terminal_native_model {H : Mat} (T N : OrdinaryGapBoard H)
    (g h : PSˣ) (hH : ordinaryCapTurn H = H)
    (hg : (capSeriesGauge w g : Mat) *ᵥ e₀ =
      creationColumn (ordinaryCapTurn T.physicalInverse) H e₀)
    (hh : (capSeriesGauge w h : Mat) *ᵥ e𝑤 = e𝑤)
    (hr : N.rows ⊆ insert (Fin.last w) T.rows) (hc : T.cols ⊆ N.cols) :
    normalizedInverse (capSeriesGauge w h) N.physicalInverse =
      normalizedInverse (capSeriesGauge w h) T.physicalInverse +
        Matrix.vecMulVec
          ((normalizedInverse (capSeriesGauge w h) N.physicalInverse).col (Fin.last w))
          (e𝑤 ᵥ* powerSeriesToeplitz w (↑(h * g) : PS)) := by
  have hf := ending_native_head_rank_one T N (capSeriesGauge w h) hh hr hc
  let G : Mat := powerSeriesToeplitz w (g : PS)
  have hR : terminalResidual H T.physicalInverse (Fin.last w) = e𝑤 ᵥ* G := by
    rw [native_terminal_residual_of_reflection H T.physicalInverse hH, ← hg]
    have he := congrArg (fun v : Vec => v ∘ Fin.rev)
      (h8_terminal_row_reverse G (h8_toeplitz_turn (g : PS)))
    change (G *ᵥ e₀) ∘ Fin.rev = e𝑤 ᵥ* G
    funext j
    simpa only [Function.comp_apply, Fin.rev_rev] using congrFun he.symm j
  have hRC : terminalResidual H T.physicalInverse (Fin.last w) ᵥ*
      (capSeriesGauge w h : Mat) = e𝑤 ᵥ* powerSeriesToeplitz w (↑(h * g) : PS) := by
    rw [hR, Matrix.vecMul_vecMul]
    change e𝑤 ᵥ* (powerSeriesToeplitz w (g : PS) * powerSeriesToeplitz w (h : PS)) = _
    rw [← map_mul, Units.val_mul, mul_comm (g : PS) (h : PS)]
  rw [hRC] at hf
  exact hf

/-- Agreement of the actual whole and child's starting coframe through the
head width preserves the complete short product. This is a *degree-w*
statement; it never substitutes the child gauge into the longer pole row. -/
theorem h8_short_product_of_actual_prefix {A R L T : PS}
    (hA : ∀ k ≤ w, PowerSeries.coeff k A = PowerSeries.coeff k R)
    (hT : ∀ k ≤ w, PowerSeries.coeff k (R * L) = PowerSeries.coeff k T) :
    powerSeriesToeplitz w (A * L) = (powerSeriesToeplitz w T : Mat) := by
  have hm (k : ℕ) (hk : k ≤ w) : PowerSeries.coeff k (A * L) = PowerSeries.coeff k T := by
    rw [← hT k hk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hA _ (by omega)]
  ext i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A * L)) (w + 1) i j =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k T) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  split_ifs
  · exact hm _ ((Nat.sub_le _ _).trans (Nat.le_of_lt_succ i.isLt))
  · rfl

/-- Two exact native row-zero differences related by the physical full turn
have the common product row. No orientation assumption about which flag
list changes is needed for the coefficient. -/
theorem h8_native_paired_gap {g h : PSˣ} (L₀ L₁ R₀ R₁ : Mat) (u v : Vec)
    (hL : L₁ - L₀ = Matrix.vecMulVec e₀ u)
    (hR : R₁ - R₀ = Matrix.vecMulVec e₀ v)
    (hturn : ordinaryCapFrameTurn g h (R₁ - R₀) = L₁ - L₀) :
    let B : Mat := powerSeriesToeplitz w (↑(h * g) : PS)
    ∃ c : K, L₁ - L₀ = c • Matrix.vecMulVec e₀ (e𝑤 ᵥ* B) ∧
      (L₁ ≠ L₀ → c ≠ 0) := by
  let B : Mat := powerSeriesToeplitz w (↑(h * g) : PS)
  let A : Mat := powerSeriesToeplitz w (↑((h * g)⁻¹) : PS)
  let z := A *ᵥ (v ∘ Fin.rev)
  have ht : ordinaryCapTurn (Matrix.vecMulVec e₀ v) =
      Matrix.vecMulVec (v ∘ Fin.rev) e𝑤 := by
    apply Matrix.ext
    intro i j
    change e₀ j.rev * v i.rev = v i.rev * e𝑤 j
    by_cases hj : j = Fin.last w
    · subst j
      simp
    · have hn : j.rev ≠ 0 := fun he => hj (Fin.rev_injective (he.trans (Fin.rev_last w).symm))
      rw [Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hj, zero_mul, mul_zero]
  rw [hR, hL] at hturn
  change A * ordinaryCapTurn (Matrix.vecMulVec e₀ v) * B = _ at hturn
  rw [ht, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul] at hturn
  have hrow (j : Seat) : u j = z 0 * (e𝑤 ᵥ* B) j := by
    have he := congrArg (fun M : Mat => M 0 j) hturn
    simpa only [Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] using he.symm
  refine ⟨z 0, ?_, ?_⟩
  · rw [hL]
    apply Matrix.ext
    intro i j
    simp only [Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hrow]
    ring
  · intro hne hz
    apply hne
    apply sub_eq_zero.mp
    rw [hL]
    apply Matrix.ext
    intro i j
    simp only [Matrix.vecMulVec_apply, Matrix.zero_apply, hrow, hz, zero_mul, mul_zero]

end

section PhysicalLine

variable {w : ℕ}
local notation "Head" => Fin (w + 1)
local notation "HMat" => Matrix Head Head CohField
local notation "HVec" => Head → CohField
local notation "z₀" => (Pi.single (0 : Head) (1 : CohField) : HVec)
local notation "z𝑤" => (Pi.single (Fin.last w) (1 : CohField) : HVec)

/-- The actual starting diagonal calibrates against the common native
stencil plus the native row gap. The zero-row defect of the proper initial
table is absorbed in the same one-dimensional line, not in the error. -/
theorem h8_first_start_calibration {S : ℕ} (Q I N B : HMat) (bOpp : HVec)
    (hI : I = N - Matrix.vecMulVec z₀ ((bOpp ∘ Fin.rev) ᵥ* B))
    (hlo : ((bOpp ∘ Fin.rev) ᵥ* B) (Fin.last w) ∈ centralOtherRaws S)
    (hErr : ∀ i j, centralInfinity S ((Q - (I - Matrix.vecMulVec z₀
      (((I *ᵥ z𝑤) ∘ Fin.rev) ᵥ* B))) i j) < 1) :
    FirstGridHeadCalibration S 1 Q N
      (-Matrix.vecMulVec z₀ (((N *ᵥ z𝑤 + bOpp) ∘ Fin.rev) ᵥ* B))
      (Matrix.vecMulVec z₀ (z𝑤 ᵥ* B)) := by
  let r := (bOpp ∘ Fin.rev) ᵥ* B
  let t := -(r (Fin.last w))
  let c := fun b : HVec => Matrix.vecMulVec z₀ ((b ∘ Fin.rev) ᵥ* B)
  let P := I - c (I *ᵥ z𝑤)
  have hNeg : Matrix.vecMulVec z₀ (-r) = -(Matrix.vecMulVec z₀ r) := by
    ext i j
    simp only [Matrix.vecMulVec_apply, Pi.neg_apply, Matrix.neg_apply, mul_neg]
  have hI' : I = N + Matrix.vecMulVec z₀ (-r) := by
    rw [hI, hNeg, sub_eq_add_neg]
  have hb : I *ᵥ z𝑤 = N *ᵥ z𝑤 + t • z₀ :=
    first_head_native_drive_of_row_zero I N (-r) hI'
  have hP : P = (N - c (N *ᵥ z𝑤 + bOpp) - t • c z₀) + 0 := by
    exact actual_start_native_affine B P I N 0 (I *ᵥ z𝑤) (N *ᵥ z𝑤) bOpp t
      hI (by change P = P + 0; rw [add_zero]) hb
  have hv : (z₀ ∘ Fin.rev) = z𝑤 := by
    funext i
    by_cases hi : i = Fin.last w
    · subst i
      simp
    · have hn : i.rev ≠ 0 := fun he => hi (Fin.rev_injective (he.trans (Fin.rev_last w).symm))
      simp only [Function.comp_apply, Pi.single_eq_of_ne hn, Pi.single_eq_of_ne hi]
  have hP' : P = N + (-c (N *ᵥ z𝑤 + bOpp)) +
      (-t) • (Matrix.vecMulVec z₀ (z𝑤 ᵥ* B)) := by
    have he : c z₀ = Matrix.vecMulVec z₀ (z𝑤 ᵥ* B) := by
      change Matrix.vecMulVec z₀ ((z₀ ∘ Fin.rev) ᵥ* B) = _
      rw [hv]
    have hsign : (-t) • Matrix.vecMulVec z₀ (z𝑤 ᵥ* B) =
        -(t • Matrix.vecMulVec z₀ (z𝑤 ᵥ* B)) := neg_smul t _
    simpa only [he, hsign, add_zero, sub_eq_add_neg] using hP
  refine ⟨-t, (centralOtherRaws S).neg_mem ((centralOtherRaws S).neg_mem hlo), fun i j => ?_⟩
  have h := hErr i j
  change centralInfinity S ((Q - P) i j) < 1 at h
  rw [hP'] at h
  simpa only [Nat.cast_one, one_smul, c] using h

end PhysicalLine

end SkewRestorationBash
