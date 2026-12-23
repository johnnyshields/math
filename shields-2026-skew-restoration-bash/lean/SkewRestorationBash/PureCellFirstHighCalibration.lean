/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellFirstHeadReturn

/-!
# The first high-grid calibration

The physical first-grid start fixes the affine coefficient of the whole
creation series on the *proper* last column. Its full backward coframe
then tests that coefficient through degree `p+w`, including input zero.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing (Diagram cellProfile)
open SkewCoframeRigidity.Coframe (CohField cohLetters)
open WithZero (exp)

noncomputable section

set_option maxHeartbeats 950000 in
-- The full bordered window and its own high-band coefficient family use the same span.
/-- In the actual parent, the complete unreversed starting pole row has
strict affine error. Its coefficient at local input zero uses the entire
convolution at `p+w`, not a proper terminal-column truncation. -/
theorem actual_first_start_pole_row_regular {D : Diagram} {n p w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p)
    (hw : p + (p + w + 1) ≤ n + 1) (ha : HasPhysicalSquareCutBefore D p)
    (hb : HasPhysicalSquareCutBefore D (p + (p + w + 1)))
    {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := w + 1) hw
      (wholePhysicalCoframeCap (cellProfile D).2 hTop).negativeInverse R L χ)
    (γ : CohField) (hχ : χ = cohLetters (p + w) + γ) (hχ₀ : χ ≠ 0)
    (hγ : γ ∈ centralOtherRaws (p + w))
    (hproper : ∀ i j, i.val ≤ w → B.proper i j ∈ centralOtherRaws (p + w))
    (hnum : ∀ i j, coframeTensor (p + w) R L i j ∈ centralOtherRaws (p + w))
    (hL : ∀ k ≤ p + w, PowerSeries.coeff k L ∈ centralOtherRaws (p + w))
    (j : Fin (w + 1)) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    let S := p + w
    let a := fun k : ℕ => if h : p ≤ k ∧ k ≤ S then
      B.proper ⟨k - p, by omega⟩ ⟨w, by omega⟩ else 0
    let x := χ⁻¹ * PowerSeries.coeff (S - j.val) (L * PowerSeries.mk C.coefficients)
    let y := ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (S - j.val),
      PowerSeries.coeff ij.1 L * a ij.2
    centralInfinity S x ≤ 1 ∧ centralInfinity S (x - y) < 1 := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
  let S := p + w
  let a := fun k : ℕ => if h : p ≤ k ∧ k ≤ S then
    B.proper ⟨k - p, by omega⟩ ⟨w, Nat.lt_succ_of_le (Nat.le_add_left w p)⟩ else 0
  let K := centralOtherRaws S
  have hl := whole_central_initial_coefficients_low hTop ha
  have hlo (k : ℕ) (hk : k < p) : C.coefficients k ∈ K := by
    apply Subfield.closure_mono _ (hl k hk)
    rintro _ ⟨l, hl, rfl⟩
    have hlp : l < p := hl
    exact ⟨l, ne_of_lt (hlp.trans_le (Nat.le_add_right p w)), rfl⟩
  have haf (k : ℕ) (hk : k ≤ S) : a k ∈ K := by
    dsimp only [a]
    split_ifs with h
    · apply hproper
      change k - p ≤ w
      have hk' : k ≤ p + w := hk
      omega
    · exact K.zero_mem
  have hshape (k : ℕ) : ∃ x e : CohField, k ≤ S → x ∈ K ∧ e ∈ K ∧
      C.coefficients k = x + χ * a k + χ⁻¹ * e := by
    by_cases h : k ≤ S
    · by_cases hkp : k < p
      · refine ⟨C.coefficients k, 0, fun _ => ⟨hlo k hkp, K.zero_mem, ?_⟩⟩
        simp [a, Nat.not_le_of_lt hkp]
      · have hko : k - p ≤ w := by dsimp only [S] at h; omega
        have hkn : p + (k - p) = k := by omega
        obtain ⟨x, e, hx, he, hs⟩ := first_full_cell_own_head_affine hTop hp hw ha hb B
          γ hχ hχ₀ hγ hproper hnum (k - p) hko
        rw [hkn] at hs
        have hk' : p ≤ k ∧ k ≤ S := ⟨Nat.le_of_not_gt hkp, h⟩
        exact ⟨x, e, fun _ => ⟨hx, he, by simpa only [a, dite_eq_left hk'] using hs⟩⟩
    · exact ⟨0, 0, fun h' => (h h').elim⟩
  choose x e he using hshape
  have hval := central_infinity_anchor S χ γ hχ hγ
  have h := high_start_pole_regular_constant (Nat.sub_le S j.val) χ hχ₀ hval
    L (PowerSeries.mk C.coefficients) x a e hL (fun k hk => (he k hk).1) haf
    (fun k hk => (he k hk).2.1) (by
      intro k hk
      rw [PowerSeries.coeff_mk]
      exact (he k hk).2.2)
  exact h

private theorem first_window_series_coeff {w : ℕ} (a : Fin (w + 1) → CohField)
    (i : Fin (w + 1)) : PowerSeries.coeff i.val (windowSeries a) = a i :=
  congrFun (coframe_column_window_series a) i

/-- Move the first-band slope down by the actual period. The coefficient at
the original degree `p+w-j` becomes the full inclusive reversed coefficient,
with no deletion of the slope at phase zero or at phase `w`. -/
theorem first_start_shifted_slope {p w : ℕ}
    (L : PowerSeries CohField) (a : Fin (w + 1) → CohField) (j : Fin (w + 1)) :
    let s := fun k : ℕ => if h : p ≤ k ∧ k ≤ p + w then a ⟨k - p, by omega⟩ else 0
    (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal (p + w - j.val),
      PowerSeries.coeff ij.1 L * s ij.2) = coframeRow w (L * windowSeries a) j := by
  let s := fun k : ℕ => if h : p ≤ k ∧ k ≤ p + w then a ⟨k - p, by omega⟩ else 0
  let d := p + w - j.val
  let E : PowerSeries CohField := PowerSeries.X ^ p * windowSeries a
  have hj : j.val ≤ w := Nat.le_of_lt_succ j.isLt
  have hs (k : ℕ) (hk : k ≤ d) : PowerSeries.coeff k E = s k := by
    dsimp only [E, s]
    rw [PowerSeries.coeff_X_pow_mul']
    by_cases hkp : p ≤ k
    · have hks : k ≤ p + w := hk.trans (Nat.sub_le _ _)
      rw [ite_eq_left hkp, dite_eq_left ⟨hkp, hks⟩]
      exact first_window_series_coeff a ⟨k - p, by omega⟩
    · rw [ite_eq_right hkp, dite_eq_right (fun h => hkp h.1)]
  have he : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d,
      PowerSeries.coeff ij.1 L * s ij.2) = PowerSeries.coeff d (L * E) := by
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [hs _ (by omega)]
  change (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal d, PowerSeries.coeff ij.1 L * s ij.2) =
    coframeRow w (L * windowSeries a) j
  rw [he]
  rw [show L * E = PowerSeries.X ^ p * (L * windowSeries a) by dsimp only [E]; ring,
    PowerSeries.coeff_X_pow_mul', ite_eq_left (show p ≤ d by dsimp only [d]; omega)]
  change PowerSeries.coeff (d - p) (L * windowSeries a) =
    PowerSeries.coeff j.rev.val (L * windowSeries a)
  have hd : d - p = w - j.val := by
    change p + w - j.val - p = w - j.val
    omega
  have hrev : j.rev.val = w - j.val := by rw [Fin.val_rev]; omega
  rw [hd, hrev]

section RowMultipliers

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat CohField
local notation "Vec" => Seat → CohField
local notation "e𝑤" => (Pi.single (Fin.last w) (1 : CohField) : Vec)

private theorem starting_toeplitz_last_row (a : PowerSeries CohField) :
    e𝑤 ᵥ* powerSeriesToeplitz w a = coframeRow w a := by
  rw [Matrix.single_one_vecMul]
  funext j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k a) (w + 1) (Fin.last w) j =
    PowerSeries.coeff j.rev.val a
  have hj : j.val ≤ w := Nat.le_of_lt_succ j.isLt
  have hrev : j.rev.val = w - j.val := by
    rw [Fin.val_rev]
    omega
  rw [Shields.toeplitzLower_apply, Fin.val_last, ite_eq_left hj, hrev]

private theorem starting_toeplitz_turn (a : PowerSeries CohField) :
    ordinaryCapTurn (powerSeriesToeplitz w a) = (powerSeriesToeplitz w a : Mat) := by
  ext i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k a) (w + 1) j.rev i.rev =
    Shields.toeplitzLower (fun k => PowerSeries.coeff k a) (w + 1) i j
  rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
  have hi := i.isLt
  have hj := j.isLt
  have he : i.rev.val ≤ j.rev.val ↔ j.val ≤ i.val := by simp only [Fin.val_rev]; omega
  have hs : j.rev.val - i.rev.val = i.val - j.val := by simp only [Fin.val_rev]; omega
  simp only [he, hs]

private theorem starting_reverse_column (M : Mat) (hM : ordinaryCapTurn M = M) (v : Vec) :
    (M *ᵥ v) ∘ Fin.rev = (v ∘ Fin.rev) ᵥ* M := by
  funext j
  change (M *ᵥ v) j.rev = ((v ∘ Fin.rev) ᵥ* M) j
  rw [Matrix.mulVec, Matrix.vecMul, dotProduct, dotProduct]
  refine Fintype.sum_equiv (Fin.revPerm : Equiv.Perm Seat) _ _ fun k => ?_
  simp only [Fin.revPerm_apply, Function.comp_apply, Fin.rev_rev]
  have he := congrArg (fun T : Mat => T k.rev j) hM
  simp only [ordinaryCapTurn, Matrix.submatrix_apply, Matrix.transpose_apply, Fin.revPerm_apply,
    Fin.rev_rev] at he
  rw [he, mul_comm]

/-- The shifted slope's terminal read is multiplied by the product of the
two original short gauges. This identity turns the proper column into the
full rank-one starting response, retaining every entry of the input row. -/
theorem first_start_normalized_input_row (g L : PowerSeries CohField) (b : Vec) :
    coframeRow w (L * windowSeries ((powerSeriesToeplitz w g : Mat) *ᵥ b)) =
      (b ∘ Fin.rev) ᵥ* powerSeriesToeplitz w (g * L) := by
  let a := (powerSeriesToeplitz w g : Mat) *ᵥ b
  have ha : coframeRow w (windowSeries a) = a ∘ Fin.rev := by
    funext j
    exact first_window_series_coeff a j.rev
  calc
    _ = e𝑤 ᵥ* powerSeriesToeplitz w (windowSeries a * L) := by
      rw [starting_toeplitz_last_row, mul_comm]
    _ = (a ∘ Fin.rev) ᵥ* powerSeriesToeplitz w L := by
      rw [map_mul, ← Matrix.vecMul_vecMul, starting_toeplitz_last_row, ha]
    _ = _ := by
      rw [starting_reverse_column _ (starting_toeplitz_turn g) b,
        Matrix.vecMul_vecMul, ← map_mul]

end RowMultipliers

end

end SkewRestorationBash
