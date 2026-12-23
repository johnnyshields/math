/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PureCellHeadCaller

/-!
# Exact terminal high heads

At an ending cell the pole column is the whole-gauge quotient, not the
child's own terminal coframe. The input row uses only the initial gauge,
including the actual terminal input. The affine first-head solve determines
the regular part of the quotient without setting either coframe constant.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField cohLetters)
open SkewCoframeRigidity.FixedCap (letterField)
open SkewGluing (Diagram cellProfile)
open WithZero (exp)

noncomputable section

private theorem terminal_head_coeff_mul_congr (A B C : PowerSeries CohField) {d : ℕ}
    (h : ∀ j ≤ d, PowerSeries.coeff j B = PowerSeries.coeff j C) :
    PowerSeries.coeff d (A * B) = PowerSeries.coeff d (A * C) := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  have hij' := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h _ (by omega)]

/-- Restrict the exact whole quotient to an inclusive terminal band. The
only agreement required of the moving whole and the child is below the
first grid, followed by their true difference in that band. -/
theorem terminal_head_quotient_coefficient {p i : ℕ} (hp : 0 < p)
    (A : (PowerSeries CohField)ˣ) (R D : PowerSeries CohField)
    (hlo : ∀ k < p, PowerSeries.coeff k (A : PowerSeries CohField) = PowerSeries.coeff k R)
    (hband : ∀ k ≤ i, PowerSeries.coeff (p + k) (A : PowerSeries CohField) -
      PowerSeries.coeff (p + k) R = PowerSeries.coeff k D) :
    PowerSeries.coeff (p + i) ((↑A⁻¹ : PowerSeries CohField) * R) =
      -PowerSeries.coeff i ((↑A⁻¹ : PowerSeries CohField) * D) := by
  let a : PowerSeries CohField := ↑A
  let b : PowerSeries CohField := ↑A⁻¹
  have hunit : b * a = 1 := Units.inv_mul A
  have hmain : b * R = 1 + b * (R - a) := by rw [mul_sub, hunit]; abel
  have ht (k : ℕ) (hk : k ≤ p + i) :
      PowerSeries.coeff k (R - a) = PowerSeries.coeff k (-(PowerSeries.X ^ p * D)) := by
    rw [map_sub, map_neg, PowerSeries.coeff_X_pow_mul']
    by_cases hkp : k < p
    · rw [ite_eq_right (Nat.not_le_of_lt hkp), hlo k hkp, sub_self, neg_zero]
    · have hge : p ≤ k := Nat.le_of_not_gt hkp
      have hh := hband (k - p) (by omega)
      rw [show p + (k - p) = k by omega] at hh
      rw [ite_eq_left hge, ← hh]
      abel
  change PowerSeries.coeff (p + i) (b * R) = -PowerSeries.coeff i (b * D)
  rw [hmain, map_add, PowerSeries.coeff_one, ite_eq_right (show p + i ≠ 0 by omega), zero_add,
    terminal_head_coeff_mul_congr b _ _ ht]
  rw [show b * -(PowerSeries.X ^ p * D) = -(PowerSeries.X ^ p * (b * D)) by ring,
    map_neg, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : p ≤ p + i),
    show p + i - p = i by omega]

/-- At the terminal head of an actual cell retain its entire bordered inverse
until after both whole multipliers have acted (`H4`). The proper term is
restricted at its own private terminal cut. No row of the pole is deleted. -/
theorem ending_head_complete_pole {N q p w : ℕ}
    (hw : q + ((p + w) + 1) ≤ N)
    {P : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := p) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (A : (PowerSeries CohField)ˣ)
    (hwin : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz (p + w)).toMonoidHom A)
    (i j : Fin (w + 1)) :
    let tail : Fin (w + 1) → Fin ((p + w) + 1) := strideWindow (by omega : p + (w + 1) ≤ p+w+1)
    let T := B.proper.submatrix tail tail
    normalizedInverse G P (strideWindow hw (tail i)) (strideWindow hw (tail j)) =
      normalizedInverse (Units.map (powerSeriesToeplitz w).toMonoidHom A) T i j -
        χ⁻¹ * (PowerSeries.coeff (p + i.val) ((↑A⁻¹ : PowerSeries CohField) * R) *
          PowerSeries.coeff (w - j.val) (L * (A : PowerSeries CohField))) := by
  dsimp only
  let S := p + w
  let ht : p + (w + 1) ≤ S + 1 := by dsimp only [S]; omega
  let f := strideWindow ht
  let U := Units.map (powerSeriesToeplitz S).toMonoidHom A
  have hloc := normalized_regular_window hw G P hG B.before B.after
  rw [B.border, hwin] at hloc
  have hdist : normalizedInverse U (B.proper - χ⁻¹ • coframeTensor S R L) =
      normalizedInverse U B.proper - χ⁻¹ •
        coframeTensor S ((↑A⁻¹ : PowerSeries CohField) * R) (L * (A : PowerSeries CohField)) := by
    have hten : normalizedInverse U (coframeTensor S R L) =
        coframeTensor S ((↑A⁻¹ : PowerSeries CohField) * R) (L * (A : PowerSeries CohField)) :=
      power_series_toeplitz_mul_coframe_tensor S (↑A⁻¹ : PowerSeries CohField) R L ↑A
    rw [← hten]
    simp only [normalizedInverse, Matrix.mul_smul, Matrix.smul_mul, mul_sub, sub_mul]
  change (normalizedInverse G P).submatrix (strideWindow hw) (strideWindow hw) =
    normalizedInverse U (B.proper - χ⁻¹ • coframeTensor S R L) at hloc
  rw [hdist] at hloc
  have hUl : (U : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField).IsLowerTriangular := by
    intro r s hrs
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
      (S + 1) r s = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le_of_gt (show r.val < s.val from hrs))]
  have hend : HasPhysicalInverseCut B.proper (p + (w + 1)) := by
    intro r s _ hs
    have hb : s.val < (p + w) + 1 := s.isLt
    exact False.elim ((Nat.not_lt_of_ge (show (p + w) + 1 ≤ s.val by omega)) hb)
  have hproper := normalized_regular_window ht U B.proper hUl B.private_cut hend
  have htail : regularWindowGauge ht U hUl = Units.map (powerSeriesToeplitz w).toMonoidHom A := by
    apply Units.ext
    apply Matrix.ext
    intro r s
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
      (S + 1) (f r) (f s) =
      Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
        (w + 1) r s
    simp only [Shields.toeplitzLower_apply]
    change (if p + s.val ≤ p + r.val then PowerSeries.coeff (p + r.val - (p + s.val))
      (A : PowerSeries CohField) else 0) = _
    by_cases hrs : s.val ≤ r.val
    · rw [ite_eq_left (Nat.add_le_add_left hrs p), ite_eq_left hrs,
        show p + r.val - (p + s.val) = r.val - s.val by omega]
    · rw [ite_eq_right (show ¬ p + s.val ≤ p + r.val by omega), ite_eq_right hrs]
  rw [htail] at hproper
  have hpp := congrArg (fun M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField => M i j) hproper
  have hm := congrArg (fun M : Matrix (Fin (S + 1)) (Fin (S + 1)) CohField => M (f i) (f j)) hloc
  change normalizedInverse G P (strideWindow hw (f i)) (strideWindow hw (f j)) = _ at hm
  change normalizedInverse U B.proper (f i) (f j) = _ at hpp
  rw [Matrix.sub_apply, hpp, Matrix.smul_apply, smul_eq_mul, coframeTensor, Matrix.vecMulVec_apply]
    at hm
  simp only [coframeColumn, coframeRow] at hm
  have hrev : (f j).rev.val = w - j.val := by
    rw [Fin.val_rev]
    change S + 1 - (p + j.val + 1) = w - j.val
    dsimp only [S]
    omega
  rw [hrev] at hm
  exact hm

/-- The true cap difference through the first-grid head can be represented
by three ordinary series. The entire clipped inverse of the initial gauge
acts on each coefficient; only its low convolution is used here. -/
theorem terminal_head_divided_affine {i : ℕ}
    (A D x a e : PowerSeries CohField) (χ : CohField) (hχ : χ ≠ 0)
    (hD : ∀ k ≤ i, PowerSeries.coeff k D =
      PowerSeries.coeff k (x + PowerSeries.C χ * a + PowerSeries.C χ⁻¹ * e)) :
    χ⁻¹ * PowerSeries.coeff i (A * D) =
      PowerSeries.coeff i (A * a) +
        χ⁻¹ * (PowerSeries.coeff i (A * x) + χ⁻¹ * PowerSeries.coeff i (A * e)) := by
  rw [terminal_head_coeff_mul_congr A _ _ hD, mul_add, mul_add,
    show A * (PowerSeries.C χ * a) = PowerSeries.C χ * (A * a) by ring,
    show A * (PowerSeries.C χ⁻¹ * e) = PowerSeries.C χ⁻¹ * (A * e) by ring]
  simp only [map_add, PowerSeries.coeff_C_mul]
  field_simp [hχ]
  ring

private theorem terminal_head_low_product {S i : ℕ} (a b : PowerSeries CohField)
    (ha : ∀ k ≤ i, PowerSeries.coeff k a ∈ centralOtherRaws S)
    (hb : ∀ k ≤ i, PowerSeries.coeff k b ∈ centralOtherRaws S) :
    PowerSeries.coeff i (a * b) ∈ centralOtherRaws S := by
  rw [PowerSeries.coeff_mul]
  apply (centralOtherRaws S).sum_mem
  intro ij hij
  have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  exact (centralOtherRaws S).mul_mem (ha _ (by omega)) (hb _ (by omega))

/-- Exact and regular terminal conclusions from the same original pole.
Setting the two remainders to zero gives the full H4 shadow; retaining them
gives the H5 Laurent constant, with a strict error in that physical normal. -/
theorem terminal_head_normalized_ending_affine {p S i : ℕ} (hp : 0 < p)
    (A : (PowerSeries CohField)ˣ) (R D x a e : PowerSeries CohField)
    (χ row P : CohField) (hχ₀ : χ ≠ 0) (hχ : centralInfinity S χ = exp 1)
    (hlo : ∀ k < p, PowerSeries.coeff k (A : PowerSeries CohField) = PowerSeries.coeff k R)
    (hband : ∀ k ≤ i, PowerSeries.coeff (p + k) (A : PowerSeries CohField) -
      PowerSeries.coeff (p + k) R = PowerSeries.coeff k D)
    (hD : ∀ k ≤ i, PowerSeries.coeff k D =
      PowerSeries.coeff k (x + PowerSeries.C χ * a + PowerSeries.C χ⁻¹ * e))
    (hA : ∀ k ≤ i, PowerSeries.coeff k (↑A⁻¹ : PowerSeries CohField) ∈ centralOtherRaws S)
    (hx : ∀ k ≤ i, PowerSeries.coeff k x ∈ centralOtherRaws S)
    (ha : ∀ k ≤ i, PowerSeries.coeff k a ∈ centralOtherRaws S)
    (he : ∀ k ≤ i, PowerSeries.coeff k e ∈ centralOtherRaws S)
    (hrow : row ∈ centralOtherRaws S) (hP : P ∈ centralOtherRaws S) :
    let B : PowerSeries CohField := ↑A⁻¹
    let raw := P - χ⁻¹ * (PowerSeries.coeff (p + i) (B * R) * row)
    let model := P + PowerSeries.coeff i (B * a) * row
    let rem := χ⁻¹ * (PowerSeries.coeff i (B * x) + χ⁻¹ * PowerSeries.coeff i (B * e)) * row
    raw = model + rem ∧ centralInfinity S rem < 1 ∧ centralInfinity S raw ≤ 1 := by
  let B : PowerSeries CohField := ↑A⁻¹
  let v := centralInfinity S
  let u := PowerSeries.coeff i (B * x)
  let b := PowerSeries.coeff i (B * a)
  let r := PowerSeries.coeff i (B * e)
  have hu := central_infinity_other (terminal_head_low_product B x hA hx)
  have hb := central_infinity_other (terminal_head_low_product B a hA ha)
  have hr := central_infinity_other (terminal_head_low_product B e hA he)
  have hχs : v χ⁻¹ < 1 := by
    rw [map_inv₀, hχ, ← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    decide
  have hsmall : v (χ⁻¹ * (u + χ⁻¹ * r) * row) < 1 := by
    have hin : v (u + χ⁻¹ * r) ≤ 1 := by
      apply v.map_add_le hu
      rw [map_mul, ← mul_one (1 : ℤᵐ⁰)]
      exact mul_le_mul' hχs.le hr
    rw [map_mul, map_mul]
    calc
      v χ⁻¹ * v (u + χ⁻¹ * r) * v row ≤ v χ⁻¹ * v (u + χ⁻¹ * r) :=
        mul_le_of_le_one_right zero_le (central_infinity_other hrow)
      _ ≤ v χ⁻¹ := mul_le_of_le_one_right zero_le hin
      _ < 1 := hχs
  have hmain : P - χ⁻¹ * (PowerSeries.coeff (p + i) (B * R) * row) =
      (P + b * row) + (χ⁻¹ * (u + χ⁻¹ * r) * row) := by
    rw [terminal_head_quotient_coefficient hp A R D hlo hband]
    have hc := terminal_head_divided_affine B D x a e χ hχ₀ hD
    have hrew : P - χ⁻¹ * (-PowerSeries.coeff i (B * D) * row) =
        P + (χ⁻¹ * PowerSeries.coeff i (B * D)) * row := by ring
    rw [hrew, hc]
    dsimp only [u, b, r]
    ring
  dsimp only
  refine ⟨hmain, hsmall, ?_⟩
  rw [hmain]
  apply v.map_add_le _ hsmall.le
  apply v.map_add_le (central_infinity_other hP)
  rw [map_mul, ← mul_one (1 : ℤᵐ⁰)]
  exact mul_le_mul' hb (central_infinity_other hrow)

private theorem ending_gauge_mem_other {S w : ℕ} (A : (PowerSeries CohField)ˣ)
    (hA : ∀ k ≤ w, PowerSeries.coeff k (A : PowerSeries CohField) ∈ centralOtherRaws S) :
    let U := Units.map (powerSeriesToeplitz w).toMonoidHom A
    ∀ i j : Fin (w + 1),
      (U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j ∈ centralOtherRaws S := by
  intro U i j
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (A : PowerSeries CohField))
    (w + 1) i j ∈ centralOtherRaws S
  rw [Shields.toeplitzLower_apply]
  split_ifs
  · exact hA _ (by have := i.isLt; omega)
  · exact (centralOtherRaws S).zero_mem

private theorem ending_inverse_gauge_mem_other {S w : ℕ} (A : (PowerSeries CohField)ˣ)
    (hA : ∀ k ≤ w, PowerSeries.coeff k (A : PowerSeries CohField) ∈ centralOtherRaws S) :
    let U := Units.map (powerSeriesToeplitz w).toMonoidHom A
    ∀ i j : Fin (w + 1),
      (↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j ∈ centralOtherRaws S := by
  intro U i j
  let M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := ↑U
  have he : M⁻¹ = (↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :=
    Matrix.inv_eq_right_inv (Units.mul_inv U)
  rw [← he]
  exact subfield_inverse_entries (centralOtherRaws S) M (ending_gauge_mem_other A hA) i j

/-- Low coefficient membership of the actual unit gauge pays its *moving*
inverse through the same inclusive precision, in the very same raw field. -/
theorem ending_reciprocal_low_prefix {S w : ℕ} (A : (PowerSeries CohField)ˣ)
    (hA : ∀ k ≤ w, PowerSeries.coeff k (A : PowerSeries CohField) ∈ centralOtherRaws S) :
    ∀ k ≤ w, PowerSeries.coeff k (↑A⁻¹ : PowerSeries CohField) ∈ centralOtherRaws S := by
  intro k hk
  let i : Fin (w + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
  have h := ending_inverse_gauge_mem_other A hA i 0
  let f : (PowerSeries CohField)ˣ →* (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ :=
    Units.map (powerSeriesToeplitz w).toMonoidHom
  let U := f A
  change (↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i 0 ∈ centralOtherRaws S at h
  have hu : U⁻¹ = f A⁻¹ := (map_inv f A).symm
  rw [hu] at h
  change Shields.toeplitzLower (fun k => PowerSeries.coeff k (↑A⁻¹ : PowerSeries CohField))
    (w + 1) i 0 ∈ centralOtherRaws S at h
  simpa only [Shields.toeplitzLower_apply, Fin.val_zero, Nat.zero_le, ite_true, Nat.sub_zero]
    using h

set_option maxHeartbeats 700000 in
-- Keep the gauge restriction and all regular scalar entries typed at the same window.
/-- The regular ending block is read from its actual physical bordered
window. Its error is strictly decaying after the two complete multipliers,
even for the terminal input seat. The affine first-head coefficients are
the only external lease of this step. -/
theorem actual_ending_head_regular {N q p w : ℕ} (hp : 0 < p)
    (hw : q + ((p + w) + 1) ≤ N)
    {P : Matrix (Fin N) (Fin N) CohField} {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := p) hw P R L χ)
    (G : (Matrix (Fin N) (Fin N) CohField)ˣ)
    (hG : (G : Matrix (Fin N) (Fin N) CohField).IsLowerTriangular)
    (A : (PowerSeries CohField)ˣ)
    (hwin : regularWindowGauge hw G hG = Units.map (powerSeriesToeplitz (p + w)).toMonoidHom A)
    (D x a e : PowerSeries CohField) (hχ₀ : χ ≠ 0) (hχ : centralInfinity (p + w) χ = exp 1)
    (hlo : ∀ k < p, PowerSeries.coeff k (A : PowerSeries CohField) = PowerSeries.coeff k R)
    (hband : ∀ k ≤ w, PowerSeries.coeff (p + k) (A : PowerSeries CohField) -
      PowerSeries.coeff (p + k) R = PowerSeries.coeff k D)
    (hD : ∀ k ≤ w, PowerSeries.coeff k D =
      PowerSeries.coeff k (x + PowerSeries.C χ * a + PowerSeries.C χ⁻¹ * e))
    (hA : ∀ k ≤ w, PowerSeries.coeff k (A : PowerSeries CohField) ∈ centralOtherRaws (p + w))
    (hL : ∀ k ≤ w, PowerSeries.coeff k L ∈ centralOtherRaws (p + w))
    (hx : ∀ k ≤ w, PowerSeries.coeff k x ∈ centralOtherRaws (p + w))
    (ha : ∀ k ≤ w, PowerSeries.coeff k a ∈ centralOtherRaws (p + w))
    (he : ∀ k ≤ w, PowerSeries.coeff k e ∈ centralOtherRaws (p + w))
    (hproper : let tail : Fin (w + 1) → Fin (p + w + 1) :=
        strideWindow (by omega : p + (w + 1) ≤ p + w + 1)
      ∀ i j, B.proper (tail i) (tail j) ∈ centralOtherRaws (p + w))
    (i j : Fin (w + 1)) :
    let tail : Fin (w + 1) → Fin (p + w + 1) :=
      strideWindow (by omega : p + (w + 1) ≤ p + w + 1)
    let Q := normalizedInverse G P (strideWindow hw (tail i)) (strideWindow hw (tail j))
    let T := normalizedInverse (Units.map (powerSeriesToeplitz w).toMonoidHom A)
      (B.proper.submatrix tail tail) i j
    let row := PowerSeries.coeff (w - j.val) (L * (A : PowerSeries CohField))
    let model := T + PowerSeries.coeff i.val ((↑A⁻¹ : PowerSeries CohField) * a) * row
    centralInfinity (p + w) Q ≤ 1 ∧ centralInfinity (p + w) (Q - model) < 1 := by
  let S := p + w
  let htail : p + (w + 1) ≤ S + 1 := by dsimp only [S]; omega
  let tail : Fin (w + 1) → Fin (S + 1) := strideWindow htail
  let M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := B.proper.submatrix tail tail
  let U : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ :=
    Units.map (powerSeriesToeplitz w).toMonoidHom A
  let T : CohField := normalizedInverse U M i j
  let K := centralOtherRaws S
  let row := PowerSeries.coeff (w - j.val) (L * (A : PowerSeries CohField))
  have hprod (X Y : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
      (hX : ∀ i j, X i j ∈ K) (hY : ∀ i j, Y i j ∈ K) : ∀ i j, (X * Y) i j ∈ K := by
    intro i j
    rw [Matrix.mul_apply]
    exact K.sum_mem fun k _ => K.mul_mem (hX i k) (hY k j)
  have hM : ∀ a b, M a b ∈ K := hproper
  have hinv : ∀ a b, (↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b ∈ K :=
    ending_inverse_gauge_mem_other A hA
  have hU : ∀ a b, (↑U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a b ∈ K :=
    ending_gauge_mem_other A hA
  have hT : T ∈ K := by
    change (((↑U⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) * M) *
      (↑U : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) i j ∈ K
    exact hprod _ _ (hprod _ _ hinv hM) hU i j
  have hrow : row ∈ K := terminal_head_low_product L ↑A
    (fun k hk => hL k (hk.trans (Nat.sub_le _ _))) (fun k hk => hA k (hk.trans (Nat.sub_le _ _)))
  have hi : i.val ≤ w := Nat.le_of_lt_succ i.isLt
  have ht := terminal_head_normalized_ending_affine hp A R D x a e χ row T hχ₀ hχ hlo
    (fun k hk => hband k (hk.trans hi)) (fun k hk => hD k (hk.trans hi))
    (fun k hk => ending_reciprocal_low_prefix A hA k (hk.trans hi))
    (fun k hk => hx k (hk.trans hi)) (fun k hk => ha k (hk.trans hi))
    (fun k hk => he k (hk.trans hi)) hrow hT
  obtain ⟨hraw, hstrict, hregular⟩ := ht
  have hQ := ending_head_complete_pole hw B G hG A hwin i j
  dsimp only
  rw [hQ]
  refine ⟨hregular, ?_⟩
  change (centralInfinity S) (_ - (T + _ * row)) < 1
  rw [hraw]
  simpa only [add_sub_cancel_left] using hstrict

private theorem terminal_embedded_action {I : Type*} [Fintype I] {m : ℕ}
    (r c : I ↪ Fin (m + 1)) (B : Matrix I I CohField) (u : Fin (m + 1) → CohField) (i : I) :
    (embeddedNegativeInverse r c B *ᵥ u) (c i) = -(B *ᵥ (u ∘ r)) i := by
  classical
  let s := Finset.univ.map r
  let f := fun j => embeddedNegativeInverse r c B (c i) j * u j
  have hsum : (∑ j ∈ s, f j) = ∑ j : Fin (m + 1), f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hj
    have hnot : j ∉ Set.range r := by
      rintro ⟨k, rfl⟩
      exact hj (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
    have hz : embeddedNegativeInverse r c B (c i) j = 0 :=
      embedded_entry_zero r c B (c i) j (Or.inr hnot)
    change embeddedNegativeInverse r c B (c i) j * u j = 0
    rw [hz, zero_mul]
  change (∑ j : Fin (m + 1), f j) = -(∑ j : I, B i j * u (r j))
  rw [← hsum]
  dsimp only [s]
  rw [Finset.sum_map]
  simp only [f, embedded_entry_at_flags, neg_mul, Finset.sum_neg_distrib]

private theorem terminal_head_original_cut {D : Diagram} {n k : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hk : HasPhysicalSquareCutBefore D k) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 hTop i).val)
      (fun i => (wholeProperCols (cellProfile D).2 hTop i).val) k := by
  intro i
  change (wholeProperRows (cellProfile D).2 hTop i).val < k ↔
    (wholeProperCols (cellProfile D).2 hTop i).val < k
  rw [grid_row_coordinates, grid_col_coordinates]
  exact hk i

set_option maxHeartbeats 850000 in
-- The two dependent retained flag lists must be transported through the ambient window.
/-- The complete first-band creation column follows by solving on the exact
original full window. The incoming sum is on the one physical alphabet.
This includes the entire input at `p+S` when there is a full child at `p`. -/
theorem original_first_head_band_creation {D : Diagram} {n p S : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p)
    (hw : p + (S + 1) ≤ n + 1)
    (ha : HasPhysicalSquareCutBefore D p) (hb : HasPhysicalSquareCutBefore D (p + (S + 1)))
    (i : Fin (S + 1)) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    let incoming := fun j : Fin (S + 1) =>
      ∑ k ∈ Finset.range p, C.coefficients k * physicalLetters (p + j.val - k)
    C.coefficients (p + i.val) =
      (C.negativeInverse.submatrix (strideWindow hw) (strideWindow hw) *ᵥ incoming) i := by
  let P := (cellProfile D).2
  let C := wholePhysicalCoframeCap P hTop
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let f := strideWindow hw
  let ar := terminal_head_original_cut hTop ha
  let br := terminal_head_original_cut hTop hb
  let J := CentralBandFlags (fun k => (rows k).val) p (p + (S + 1))
  let E : J → Fin (cellProfile D).1 := fun i => i.val.val
  let legs := centralBandEmbeddings rows cols ar br
  let A := (physicalRawMatrix (n + 1)).submatrix (rows ∘ E) (cols ∘ E)
  let B := (physicalRawMatrix (S + 1)).submatrix legs.1 legs.2
  let incoming := fun j : Fin (S + 1) =>
    ∑ k ∈ Finset.range p, C.coefficients k * physicalLetters (p + j.val - k)
  have hr (i : J) : p + (legs.1 i).val = (rows (E i)).val := by
    change p + ((rows (E i)).val - p) = (rows (E i)).val
    have hi : ¬ (rows (E i)).val < p := i.val.property
    omega
  have hc (i : J) : p + (legs.2 i).val = (cols (E i)).val := by
    change p + ((cols (E i)).val - p) = (cols (E i)).val
    have hi : ¬ (rows (E i)).val < p := i.val.property
    have hj : ¬ (cols (E i)).val < p := fun h => hi ((ar _).mpr h)
    omega
  have hA : A = B := by
    apply Matrix.ext
    intro i j
    change physicalRawMatrix (n + 1) (rows (E i)) (cols (E j)) =
      physicalRawMatrix (S + 1) (legs.1 i) (legs.2 j)
    rw [physical_raw_matrix_apply, physical_raw_matrix_apply, ← hr, ← hc]
    congr 1
    push_cast
    omega
  have hfull : C.negativeInverse.submatrix f f = embeddedNegativeInverse legs.1 legs.2 B⁻¹ := by
    change (wholePhysicalCoframeCap P hTop).negativeInverse.submatrix _ _ = _
    rw [grid_whole_inverse_eq]
    exact central_band_embedded_inverse hw rows cols (wholeProperInverse P)
      (whole_proper_inverse_laws P hTop).1 (whole_proper_inverse_laws P hTop).2 ar br
  change C.coefficients (p + i.val) = (C.negativeInverse.submatrix f f *ᵥ incoming) i
  rw [hfull]
  by_cases hi : i ∈ Set.range legs.2
  · obtain ⟨j, rfl⟩ := hi
    rw [hc, terminal_embedded_action]
    have he := whole_central_first_band_equation hTop hp ha hb
    change (fun i : J => C.coefficients (cols (E i)).val) = -(A⁻¹ *ᵥ
      fun i : J => ∑ k ∈ Finset.range p, C.coefficients k *
        physicalLetters ((rows (E i)).val - k)) at he
    rw [hA] at he
    have hin : (fun i : J => ∑ k ∈ Finset.range p, C.coefficients k *
        physicalLetters ((rows (E i)).val - k)) = incoming ∘ legs.1 := by
      funext i
      dsimp only [incoming, Function.comp_apply]
      rw [hr]
    rw [hin] at he
    exact congrFun he j
  · have hn : f i ∉ Set.range cols := by
      rintro ⟨j, hj⟩
      have hjv : (cols j).val = p + i.val := congrArg Fin.val hj
      have hlo : ¬ (rows j).val < p := by
        intro h
        have h' := (ar j).mp h
        change (cols j).val < p at h'
        omega
      have hhi : (rows j).val < p + (S + 1) := by
        apply (br j).mpr
        change (cols j).val < p + (S + 1)
        have hi := i.isLt
        omega
      let l : J := ⟨⟨j, hlo⟩, hhi⟩
      exact hi ⟨l, Fin.ext ((Nat.add_left_cancel ((hc l).trans hjv)))⟩
    have hP : ∀ j, C.negativeInverse (f i) j = 0 := by
      intro j
      change (wholePhysicalCoframeCap P hTop).negativeInverse (f i) j = 0
      rw [grid_whole_inverse_eq, embedded_entry_zero rows cols _ _ _ (Or.inl hn)]
    have hzero : (f i : Fin (n + 1)) ≠ 0 := by
      intro hf
      have hv : p + i.val = 0 := congrArg Fin.val hf
      omega
    have hval : p + i.val < n + 1 := (f i).isLt
    change columnCoefficients
      (creationColumn C.negativeInverse (physicalRawMatrix (n + 1)) (Pi.single 0 1))
      (p + i.val) = _
    rw [columnCoefficients, dite_eq_left hval]
    change ((Pi.single (0 : Fin (n + 1)) (1 : CohField)) : Fin (n + 1) → CohField) (f i) +
      (C.negativeInverse *ᵥ (physicalRawMatrix (n + 1) *ᵥ Pi.single 0 1)) (f i) = _
    rw [Pi.single_eq_of_ne hzero, zero_add, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    simp only [hP, embedded_entry_zero legs.1 legs.2 B⁻¹ i _ (Or.inl hi), zero_mul,
      Finset.sum_const_zero]

private theorem terminal_head_low_field {p S : ℕ} (hpS : p ≤ S) {x : CohField}
    (hx : x ∈ letterField p) : x ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ hx
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, ne_of_lt (hj.trans_le hpS), rfl⟩

/-- The two actual own coframes omit the physical anchor raw in their entire
bordering window. Membership is extracted from the normalized two-border
tensor using the two real corner units. -/
theorem terminal_own_coframes_omit_anchor {S : ℕ} (R L : PowerSeries CohField)
    (hR : PowerSeries.coeff 0 R = 1) (hL : PowerSeries.coeff 0 L = 1)
    (hnum : ∀ i j, coframeTensor S R L i j ∈ centralOtherRaws S) :
    (∀ k ≤ S, PowerSeries.coeff k R ∈ centralOtherRaws S) ∧
      (∀ k ≤ S, PowerSeries.coeff k L ∈ centralOtherRaws S) := by
  constructor
  · intro k hk
    let i : Fin (S + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have h := hnum i (Fin.last S)
    simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_last,
      Fin.val_zero, hL, mul_one] at h
    exact h
  · intro k hk
    let j : Fin (S + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have h := hnum 0 j.rev
    simp only [coframeTensor, Matrix.vecMulVec_apply, coframeColumn, coframeRow, Fin.rev_rev,
      Fin.val_zero, hR, one_mul] at h
    exact h

/-- H5's first high grid supplies the affine whole creation slope at every
original head output. The input vector still includes the true terminal row.
Only the proper input tail is killed by the original private cut. -/
theorem first_full_cell_own_head_affine {D : Diagram} {n p w : ℕ}
    (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hp : 0 < p)
    (hw : p + ((p + w) + 1) ≤ n + 1) (ha : HasPhysicalSquareCutBefore D p)
    (hb : HasPhysicalSquareCutBefore D (p + ((p + w) + 1)))
    {R L : PowerSeries CohField} {χ : CohField}
    (B : CellBorderWindow (l := w + 1) hw
      (wholePhysicalCoframeCap (cellProfile D).2 hTop).negativeInverse R L χ)
    (γ : CohField) (hχ : χ = cohLetters (p + w) + γ) (hχ₀ : χ ≠ 0)
    (hγ : γ ∈ centralOtherRaws (p + w))
    (hproper : ∀ i j, i.val ≤ w → B.proper i j ∈ centralOtherRaws (p + w))
    (hnum : ∀ i j, coframeTensor (p + w) R L i j ∈ centralOtherRaws (p + w))
    (o : ℕ) (ho : o ≤ w) :
    let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
    let i : Fin (p + w + 1) := ⟨o, by omega⟩
    let t : Fin (p + w + 1) := ⟨w, by omega⟩
    ∃ x e : CohField, x ∈ centralOtherRaws (p + w) ∧ e ∈ centralOtherRaws (p + w) ∧
      C.coefficients (p + o) = x + χ * B.proper i t + χ⁻¹ * e := by
  let C := wholePhysicalCoframeCap (cellProfile D).2 hTop
  let S := p + w
  let i : Fin (S + 1) := ⟨o, by dsimp only [S]; omega⟩
  let t : Fin (S + 1) := ⟨w, by dsimp only [S]; omega⟩
  let v := fun j : Fin (S + 1) =>
    ∑ k ∈ Finset.range p, C.coefficients k * physicalLetters (p + j.val - k)
  have hC₀ : C.coefficients 0 = 1 :=
    embedded_creation_coefficient_zero C.rowEmbedding C.colEmbedding C.inverse
      C.colEmbedding_ne_zero
  have hl := whole_central_initial_coefficients_low hTop ha
  choose x b hx hb' hv hunit using fun j : Fin (S + 1) =>
    first_head_incoming_affine (k := j.val) hp C.coefficients hC₀ hl χ γ hχ hγ
  have hV : v = x + χ • b := funext hv
  have hP (j : Fin (S + 1)) : B.proper i j ∈ centralOtherRaws S := hproper i j ho
  have hT (j : Fin (S + 1)) : coframeTensor S R L i j ∈ centralOtherRaws S := hnum i j
  have hSlope := first_head_slope_of_full_solve χ hχ₀ (Nat.le_add_left w p) ho B.proper
    (coframeTensor S R L) v x b hV hx (fun j => terminal_head_low_field (Nat.le_add_right p w)
      (hb' j)) hunit hP hT B.private_cut
  have hC := original_first_head_band_creation hTop hp hw ha hb i
  change C.coefficients (p + o) =
    (C.negativeInverse.submatrix (strideWindow hw) (strideWindow hw) *ᵥ v) i at hC
  rw [B.border] at hC
  obtain ⟨a, e, hA, hE, heq⟩ := hSlope
  exact ⟨a, e, hA, hE, hC.trans heq⟩

section NativeEnd

variable {K : Type*} [Field K] {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Mat" => Matrix Seat Seat K
local notation "Vec" => Seat → K
local notation "e₀" => (Pi.single (0 : Seat) (1 : K) : Vec)
local notation "e𝑤" => (Pi.single (Fin.last w) (1 : K) : Vec)

private def nativeStartCorrection (B : Mat) (b : Vec) : Mat :=
  Matrix.vecMulVec e₀ ((b ∘ Fin.rev) ᵥ* B)

private theorem native_start_correction_affine (B : Mat) (b : Vec) (t : K) :
    nativeStartCorrection B (b + t • e₀) =
      nativeStartCorrection B b + t • nativeStartCorrection B e₀ := by
  have hrow : ((b + t • e₀) ∘ Fin.rev) = b ∘ Fin.rev + t • (e₀ ∘ Fin.rev) := rfl
  rw [nativeStartCorrection, hrow, Matrix.add_vecMul, Matrix.smul_vecMul]
  apply Matrix.ext
  intro i j
  simp only [nativeStartCorrection, Matrix.vecMulVec_apply, Matrix.add_apply, Matrix.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem native_start_correction_add (B : Mat) (a b : Vec) :
    nativeStartCorrection B (a + b) = nativeStartCorrection B a + nativeStartCorrection B b := by
  have hrow : ((a + b) ∘ Fin.rev) = a ∘ Fin.rev + b ∘ Fin.rev := rfl
  rw [nativeStartCorrection, hrow, Matrix.add_vecMul]
  apply Matrix.ext
  intro i j
  simp only [nativeStartCorrection, Matrix.vecMulVec_apply, Matrix.add_apply, Pi.add_apply, mul_add]

/-- The exact first-grid normalized slope is native modulo the initial
coordinate when the proper/native head difference is a complete row-zero
tensor. This covers a true first high block and a previously returned free one. -/
theorem first_head_native_drive_of_row_zero (I N : Mat) (r : Vec)
    (hI : I = N + Matrix.vecMulVec e₀ r) :
    I *ᵥ e𝑤 = N *ᵥ e𝑤 + r (Fin.last w) • e₀ := by
  rw [hI, Matrix.add_mulVec]
  have hm (A : Mat) : A *ᵥ e𝑤 = fun i => A i (Fin.last w) := Matrix.mulVec_single_one _ _
  rw [hm (Matrix.vecMulVec e₀ r)]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, mul_comm]

/-- H8b's common start correction. The native opposite last columns enter
with the same sign, regardless of which directed reading is the start.
The original error is retained rather than folded into the native line. -/
theorem actual_start_native_affine
    (B Q I N E : Mat) (b b₀ b₁ : Vec) (t : K)
    (hI : I = N - nativeStartCorrection B b₁)
    (hQ : Q = I - nativeStartCorrection B b + E)
    (hb : b = b₀ + t • e₀) :
    Q = (N - nativeStartCorrection B (b₀ + b₁) -
        t • nativeStartCorrection B e₀) + E := by
  rw [hQ, hI, hb, native_start_correction_affine, native_start_correction_add]
  abel

/-- H4/H5's terminal correction has no universal start term. The complete
ending inverse instead differs from its native baseline in the same row
line, with the actual Laurent remainder kept separate. -/
theorem actual_end_native_affine (Q P N E : Mat) (b b₀ ρ : Vec) (t : K)
    (hN : N = P + Matrix.vecMulVec b₀ ρ)
    (hQ : Q = P + Matrix.vecMulVec b ρ + E)
    (hb : b = b₀ + t • e₀) :
    Q = (N + t • Matrix.vecMulVec e₀ ρ) + E := by
  rw [hN, hQ, hb]
  apply Matrix.ext
  intro i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

end NativeEnd

end

end SkewRestorationBash
