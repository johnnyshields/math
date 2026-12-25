/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThree
import SkewExistenceAyb.ForceInputs.Incoming
import SkewExistenceAyb.History.CommonInput

/-!
# Incoming response through the true scalar cut

The actual continued word supplies the heat response to the free scalar
value. Its first normalized coefficient cancels that value against the
preopening term. The remaining data are genuine preceding-tail coefficients.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Forces SkewExistenceAyb.History SkewExistenceAyb.LastColumn
  SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff coeff_zero_eq_constantCoeff_apply coeff_succ_X_mul)

private theorem post_coeff_one_inv {A : Diagram} (hA : IsConnectedSkew A) :
    coeff 1 (uS hA)⁻¹ = -uA hA 1 := by
  have u0 := constantCoeff_uS_one hA
  have inv0 : PowerSeries.constantCoeff (uS hA)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, u0, inv_one]
  have e := congrArg (coeff 1) (PowerSeries.inv_mul_cancel (uS hA) (constantCoeff_uS hA))
  rw [PowerSeries.coeff_one_mul, inv0, u0, mul_one, uS, PowerSeries.coeff_mk,
    PowerSeries.coeff_one, ite_eq_right one_ne_zero] at e
  change coeff 1 (PowerSeries.mk (uA hA))⁻¹ = -uA hA 1
  linear_combination e

/-- The heat of a unit scalar on the post interval, in the true heat variable. -/
noncomputable def gradeThreeScalarHeat (m : ℕ) : Fin (m + 1) → HField :=
  fun k => coeff (k.val + 1) hS

/-- Removing the head of the actual continued input gives the response to the
unit heat load on the whole post interval. Only its first entry is used for
cancellation, but the inverse is that of the full continued mask. -/
theorem final_grade_three_scalar_heat {A : Diagram} {m : ℕ} (M : WeakMask m)
    (hA : IsConnectedSkew A) (fit : m + 1 < span A)
    (inputs : ∀ k : Fin (m + 1), k.val + 1 ∈ boundaryY A → k ∈ M.S)
    (tests : ∀ k ∈ M.P, k.val + 1 ∈ boundaryX A) :
    (M.inverse *ᵥ gradeThreeScalarHeat m) 0 = -uA hA 1 := by
  let S : PowerSeries HField := PowerSeries.mk fun j => coeff (j + 1) (uS hA)
  let tail : Fin (m + 1) → HField := vec m S
  have e : uS hA = 1 + PowerSeries.X * S := by
    ext k
    cases k with
    | zero => simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_uS_one]
    | succ k =>
      rw [map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add, coeff_succ_X_mul]
      change coeff (k + 1) (uS hA) =
        coeff k (PowerSeries.mk fun j => coeff (j + 1) (uS hA))
      rw [PowerSeries.coeff_mk]
  have heat (p : Fin (m + 1)) (hp : p ∈ M.P) :
      (heatSquare m *ᵥ tail) p = -gradeThreeScalarHeat m p := by
    have pfit : p.val + 1 < span A := by have := p.isLt; omega
    have eq := vA_test hA (tests p hp) pfit.ne
    rw [← coeff_hS_mul_uS, e, mul_add, mul_one, mul_left_comm hS, map_add,
      show p.val + 1 = p.val.succ by omega, coeff_succ_X_mul] at eq
    rw [show tail = vec m S from rfl, heatSquare_eq_toep, toep_mulVec_vec]
    change coeff p.val (hS * S) = -coeff (p.val + 1) hS
    exact eq_neg_of_add_eq_zero_right eq
  have solTest (p : Fin (m + 1)) (hp : p ∈ M.P) :
      (heatSquare m *ᵥ (M.inverse *ᵥ gradeThreeScalarHeat m)) p = gradeThreeScalarHeat m p := by
    rw [mulVec_mulVec]
    change ∑ j, (heatSquare m * M.inverse) p j * gradeThreeScalarHeat m j = _
    rw [sum_eq_single p]
    · rw [M.isPaddedInverse.right p hp p hp, ite_eq_left rfl, one_mul]
    · intro j _ ne
      by_cases jp : j ∈ M.P
      · rw [M.isPaddedInverse.right p hp j jp, ite_eq_right ne.symm, zero_mul]
      · have z : (heatSquare m * M.inverse) p j = 0 := by
          rw [mul_apply]
          exact sum_eq_zero fun k _ => by
            have z' : M.inverse k j = 0 := by
              by_contra e
              exact jp (M.isPaddedInverse.support k j e).2
            rw [z', mul_zero]
        rw [z, zero_mul]
    · simp
  have zero := eq_zero_of_paddedInverse M.isPaddedInverse
    (M.inverse *ᵥ gradeThreeScalarHeat m + tail) (fun k hk => by
      have a : (M.inverse *ᵥ gradeThreeScalarHeat m) k = 0 := by
        unfold mulVec dotProduct
        apply sum_eq_zero
        intro j _
        have z : M.inverse k j = 0 := by
          by_contra h
          exact hk (M.isPaddedInverse.support _ _ h).1
        change M.inverse k j * gradeThreeScalarHeat m j = 0
        rw [z, zero_mul]
      have b : tail k = 0 := by
        have no : k.val + 1 ∉ boundaryY A := fun h => hk (inputs k h)
        have v := (isInput_uA hA).support (k.val + 1) no
        simpa [tail, vec, S, uS] using v
      rw [Pi.add_apply, a, b, add_zero]) (fun p hp => by
      rw [mulVec_add, Pi.add_apply, solTest p hp, heat p hp, add_neg_cancel])
  have z := congrFun zero 0
  rw [Pi.add_apply, Pi.zero_apply] at z
  have t0 : tail 0 = uA hA 1 := by simp [tail, vec, S, uS]
  rw [t0] at z
  exact eq_neg_of_add_eq_zero_left z

/-- The physical preopening history can be read by distance, including the
actual scalar value at distance one. -/
noncomputable def gradeThreeBack {A : Diagram} {N D : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (fit : D + 1 ≤ N) (k : ℕ) : HField :=
  backInput hA hN (D + 1) ⟨D - 2, by omega⟩ k

/-- Corrected load with only the strict pre-scalar history retained. -/
noncomputable def gradeThreeStrictLoad {A : Diagram} {N D : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (fit : D + 1 ≤ N) (k : ℕ) : HField :=
  coeff (k + 3) (rightUnit hA)⁻¹ -
    ∑ r ∈ Icc 2 (D + 1), coeff (k + r) hS * gradeThreeBack hA hN fit r

/-- Preopening contribution with the scalar value left out, not zeroed. -/
noncomputable def gradeThreeStrictEarlier {A : Diagram} {N D : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (fit : D + 1 ≤ N) : HField :=
  -∑ r ∈ Icc 2 (D + 1), coeff r (uS hA)⁻¹ * gradeThreeBack hA hN fit r

private theorem post_split_Icc (D : ℕ) (f : ℕ → HField) :
    (∑ r ∈ Icc 1 (D + 1), f r) = f 1 + ∑ r ∈ Icc 2 (D + 1), f r := by
  have e : Icc 1 (D + 1) = insert 1 (Icc 2 (D + 1)) := by
    ext r
    simp only [mem_Icc, mem_insert]
    omega
  rw [e, sum_insert (by simp)]

private theorem post_gap_load_split {A : Diagram} {N D m : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (D2 : 2 ≤ D) (fit : D + 1 + m < N) (k : Fin (m + 1)) :
    gapLoad hA hN (D + 1) m fit (kernelLoad hA ⟨D - 2, by omega⟩) k =
      gradeThreeStrictLoad (D := D) hA hN (by omega) k.val -
        gradeThreeBack (D := D) hA hN (by omega) 1 * gradeThreeScalarHeat m k := by
  let y : Fin (N + 1) := ⟨D - 2, by omega⟩
  have direct : kernelLoad hA y ⟨D + 1 + k.val, by have := k.isLt; omega⟩ =
      coeff (k.val + 3) (rightUnit hA)⁻¹ := by
    rw [kernelLoad_apply]
    change (if D - 2 ≤ D + 1 + k.val
      then coeff (D + 1 + k.val - (D - 2)) (rightUnit hA)⁻¹ else 0) = _
    rw [ite_eq_left (by omega), show D + 1 + k.val - (D - 2) = k.val + 3 by omega]
  have f : (∑ x ∈ univ.filter (fun x : Fin (N + 1) => x.val < D + 1),
      toep N hS ⟨D + 1 + k.val, by have := k.isLt; omega⟩ x *
        (lM hA hN *ᵥ kernelLoad hA y) x) =
        ∑ r ∈ Icc 1 (D + 1), coeff (k.val + r) hS * gradeThreeBack (D := D) hA hN (by omega) r := by
    unfold gradeThreeBack
    rw [← sum_before hA hN (s := D + 1) (M := D + 1) (by omega) le_rfl
      ⟨D - 2, by omega⟩ (fun r => coeff (k.val + r) hS)]
    apply sum_congr rfl
    intro x hx
    have lt := (mem_filter.mp hx).2
    have le : x ≤ (⟨D + 1 + k.val, by have := k.isLt; omega⟩ : Fin (N + 1)) :=
      Fin.le_def.2 (by change x.val ≤ D + 1 + k.val; omega)
    rw [toep, of_apply, ite_eq_left le,
      show D + 1 + k.val - x.val = k.val + (D + 1 - x.val) by omega]
  unfold gapLoad gradeThreeStrictLoad gradeThreeScalarHeat
  change kernelLoad hA y _ - _ = _
  rw [direct, f, post_split_Icc]
  ring

private theorem post_earlier_split {A : Diagram} {N D : ℕ} (hA : IsConnectedSkew A)
    (hN : span A = N) (fit : D + 1 ≤ N) :
    earlierTerm hA hN (D + 1) ⟨D - 2, by omega⟩ 0 =
      gradeThreeStrictEarlier hA hN fit -
        coeff 1 (uS hA)⁻¹ * gradeThreeBack hA hN fit 1 := by
  unfold earlierTerm gradeThreeStrictEarlier gradeThreeBack
  simp only [Nat.add_zero]
  rw [sum_before hA hN (s := D + 1) (M := D + 1) fit le_rfl
    ⟨D - 2, by omega⟩ (fun r => coeff r (uS hA)⁻¹), post_split_Icc]
  ring

/-- A single actual post response, with the scalar removed from both incoming
heat and preopening normalization. Removal is a cancellation, not a zero
read of the scalar. The entire continued word produces the heat response. -/
theorem final_grade_three_scalar_free_response {A W : Diagram} {N D m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (hW : IsConnectedSkew W)
    (D2 : 2 ≤ D) (cut : IsCut A D) (stop : IsCut A (D + 1 + m)) (fit : D + 1 + m < N)
    (spanW : m + 1 < span W)
    (input : ∀ k : Fin (m + 1), k.val + 1 ∈ boundaryY W → k ∈ gapS A (D + 1) m)
    (test : ∀ k ∈ gapP A (D + 1) m, k.val + 1 ∈ boundaryX W)
    (unit : uA hW 1 = uA hA 1) :
    gradeThreePostResponse hA hN cut stop fit =
      gradeThreeStrictEarlier hA hN (by omega : D + 1 ≤ N) -
        ((gapMask hA (show 0 < D + 1 by omega) (by simpa using cut) stop).inverse *ᵥ
          fun k : Fin (m + 1) => gradeThreeStrictLoad hA hN (by omega : D + 1 ≤ N) k.val) 0 := by
  let M := gapMask hA (show 0 < D + 1 by omega) (by simpa using cut) stop
  let v := gradeThreeBack hA hN (by omega : D + 1 ≤ N) 1
  have heat := final_grade_three_scalar_heat M hW spanW input test
  have corrected : gapLoad hA hN (D + 1) m fit (kernelLoad hA ⟨D - 2, by omega⟩) =
      (fun k : Fin (m + 1) => gradeThreeStrictLoad hA hN (by omega : D + 1 ≤ N) k.val) -
        v • gradeThreeScalarHeat m := by
    funext k
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, v] using
      post_gap_load_split hA hN D2 fit k
  unfold gradeThreePostResponse
  dsimp only
  rw [post_earlier_split hA hN (by omega), corrected, mulVec_sub, Pi.sub_apply, mulVec_smul,
    Pi.smul_apply, smul_eq_mul]
  change _ - coeff 1 (uS hA)⁻¹ * v -
    ((M.inverse *ᵥ fun k : Fin (m + 1) =>
      gradeThreeStrictLoad hA hN (by omega : D + 1 ≤ N) k.val) 0 -
      v * (M.inverse *ᵥ gradeThreeScalarHeat m) 0) = _
  rw [post_coeff_one_inv, heat, unit]
  ring

/-- The entire strict pre-scalar history is computed on a real preceding
cut block. Its load is supported only on the last two columns of that
block: the lead entry is one and the second is the first inverse right
unit coefficient. -/
theorem final_grade_three_tail_columns {A : Diagram} {N D R w : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (R0 : 0 < R) (w0 : 1 ≤ w) (ends : R + w + 1 = D) (fit : D + 1 ≤ N)
    (before : IsCut A (R - 1)) (last : IsCut A (R + w)) (x : Fin (w + 1)) :
    gradeThreeBack hA hN fit (w + 2 - x.val) =
      (gapMask hA R0 before last).inverse x ⟨w - 1, by omega⟩ +
        coeff 1 (rightUnit hA)⁻¹ * (gapMask hA R0 before last).inverse x ⟨w, by omega⟩ := by
  have xl : x.val ≤ w := Nat.le_of_lt_succ x.isLt
  have index : D + 1 - (w + 2 - x.val) = R + x.val := by omega
  have col : D - 2 = R + w + 1 - 2 := by omega
  unfold gradeThreeBack backInput
  rw [dite_eq_left (by omega)]
  have sol : (lM hA hN *ᵥ kernelLoad hA ⟨D - 2, by omega⟩) =
      colSol hA hN (D - 2) := by
    unfold colSol
    congr 1
    funext k
    exact toep_apply_col _ k _
  rw [sol, col]
  have e := colSol_block hA hN R0 before last (by omega : R + w < N)
    (p := 2) (by omega) x
  change colSol hA hN (R + w + 1 - 2) ⟨D + 1 - (w + 2 - x.val), _⟩ = _
  have fin : (⟨D + 1 - (w + 2 - x.val), by omega⟩ : Fin (N + 1)) =
      ⟨R + x.val, by omega⟩ := Fin.ext index
  rw [fin, e, Matrix.mulVec, dotProduct]
  have coeffs : ∀ k : Fin (w + 1),
      coeff k.val ((rightUnit hA)⁻¹ * PowerSeries.X ^ (w + 1 - 2)) =
        (if k.val = w - 1 then 1 else 0) +
          if k.val = w then coeff 1 (rightUnit hA)⁻¹ else 0 := by
    intro k
    have kl := Nat.le_of_lt_succ k.isLt
    rw [show w + 1 - 2 = w - 1 by omega, PowerSeries.coeff_mul_X_pow']
    by_cases b : k.val < w - 1
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), zero_add]
    · have cases : k.val = w - 1 ∨ k.val = w := by omega
      rcases cases with c | c
      · rw [c, ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
          PowerSeries.constantCoeff_inv, rightUnit, constantCoeff_uS_one, inv_one,
          ite_eq_left rfl, ite_eq_right (by omega), add_zero]
      · rw [c, ite_eq_left (by omega), show w - (w - 1) = 1 by omega,
          ite_eq_right (by omega), ite_eq_left rfl, zero_add]
  simp only [coeffs, mul_add, sum_add_distrib, mul_ite, mul_zero, mul_one]
  have f₁ : (∑ j : Fin (w + 1), if j.val = w - 1 then (gapMask hA R0 before last).inverse x j else 0)
      = (gapMask hA R0 before last).inverse x ⟨w - 1, by omega⟩ := by
    rw [sum_eq_single ⟨w - 1, by omega⟩]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h))
    · simp
  have f₂ : (∑ j : Fin (w + 1), if j.val = w then
      (gapMask hA R0 before last).inverse x j * coeff 1 (rightUnit hA)⁻¹ else 0) =
      (gapMask hA R0 before last).inverse x ⟨w, by omega⟩ * coeff 1 (rightUnit hA)⁻¹ := by
    rw [sum_eq_single ⟨w, by omega⟩]
    · simp
    · intro j _ hj
      exact ite_eq_right (fun h => hj (Fin.ext h))
    · simp
  rw [f₁, f₂, mul_comm (coeff 1 (rightUnit hA)⁻¹)]

private theorem post_height_of_words {A U : Diagram} (hA : IsConnectedSkew A)
    (hU : IsConnectedSkew U) {D m : ℕ} (cut : IsCut A D)
    (fitA : D + 1 + m < span A) (fitU : m + 1 < span U)
    (words : ∀ k ≤ m, wordX A (D + 1 + k) = wordX U (1 + k) ∧
      wordY A (D + 1 + k) = wordY U (1 + k)) :
    heightB A (D + 1 + m) = heightB U (m + 1) := by
  rw [height_interval hA (a := D + 1) (by omega) fitA.le,
    show m + 1 = 1 + m by omega, height_interval hU (a := 1) (by decide) (by omega),
    Nat.add_sub_cancel, cut.2]
  have start : heightB U 0 = 1 := by
    simp [heightB, wordHeight, wordX_zero, wordY_zero]
  rw [start]
  congr 1
  simp only [Nat.add_comm 1 m]
  apply sum_congr rfl
  intro k hk
  have km : k ≤ m := by have := mem_range.mp hk; omega
  obtain ⟨x, y⟩ := words k km
  have fit1 : D + 1 + k < span A + 1 := by omega
  have fit2 : 1 + k < span U + 1 := by omega
  simp only [boundaryX, boundaryY, mem_filter, mem_range, fit1, fit2, true_and, x, y]

/-- Produce the scalar-free response for a genuine heading from the actual
lag-marker continuation. The post-mask tests are those of the whole
continued word, not a guessed row at its opening. -/
theorem final_grade_three_actual_scalar_free {F G : Diagram} {N p n D c : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (fit : D + 1 ≤ N)
    (D1 : 1 < D) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (c1 : 1 ≤ c) (initial : IsCut F c) :
    ∃ (m : ℕ) (cut : IsCut F D) (stop : IsCut F (D + 1 + m)) (_fit : D + 1 + m < N),
      m + 1 ≤ c ∧
      kernelEntry h.left h.span_left (D + 1) (D - 2) =
        gradeThreeStrictEarlier h.left h.span_left fit -
          ((gapMask h.left (show 0 < D + 1 by omega) (by simpa using cut) stop).inverse *ᵥ
            fun k : Fin (m + 1) => gradeThreeStrictLoad h.left h.span_left fit k.val) 0 := by
  have D0 : 0 < D := by omega
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 (by omega) (by omega) low ne φ0 φ1 strict
  obtain ⟨vis, far⟩ := final_direct_lag_marker_strips pN Dp D1 hD minimum strict
  have no : ¬ periodLCM (fun v => listPeriod (W v)) (n - 1) ∣ 1 :=
    Nat.not_dvd_of_pos_of_lt (by decide) growth
  have early := final_direct_lag_prefix h D0 pN Dp two fit D1 n1 hD low ne φ0 φ1
    periodP strict minimum (fun j j0 j1 => by simpa [show j = 1 by omega] using no)
  obtain ⟨e, U, hU, ege, cutE, _, spanU, words, literal, _, first, _, response⟩ :=
    LagMarker.lag_polynomial_union h (J₀ := 0) (δ := 1) D0 D0 D1 low ne φ0 φ1
      (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far)
  have ur := (h.row_eq_zero_iff (i := D + 1) (by omega) (by omega)).1
    ((early.2 1 (by decide) le_rfl).2.1)
  have log := zlog_sub h D0 low (D + 1) (by omega)
  rw [ur, sub_self, eq_comm] at log
  have zn := (mul_eq_zero.mp log).resolve_left (Nat.cast_ne_zero.mpr (by omega))
  rw [(response 1 le_rfl).1] at zn
  have leading : coeff D (uS h.right * (uS h.left)⁻¹) ≠ 0 := by
    rw [first]
    exact sub_ne_zero.mpr ne.symm
  have z := (mul_eq_zero.mp zn).resolve_left leading
  have inv0 : PowerSeries.constantCoeff (uS h.left)⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, constantCoeff_uS_one, inv_one]
  rw [PowerSeries.coeff_one_mul, inv0, constantCoeff_uS_one, mul_one,
    post_coeff_one_inv, uS, PowerSeries.coeff_mk] at z
  have unit : uA hU 1 = uA h.left 1 := by linear_combination z
  have ege' : D + 1 ≤ e := by simpa using ege
  have eN : e < N := h.span_left ▸ cutE.1
  have start : IsCut F (1 - 1) := by
    refine ⟨by rw [h.span_left]; omega, ?_⟩
    simp [heightB, wordHeight, wordX_zero, wordY_zero]
  obtain ⟨r, endF, endU, _⟩ := LagMarker.item_of_inputs h.left hU (s := 1)
    (fun k k1 => by
      interval_cases k
      · rw [uA_zero, uA_zero]
      · exact unit.symm) (by rw [h.span_left]; omega) (by omega) le_rfl le_rfl start
  have rc : r ≤ c := by
    by_contra hn
    rcases endF.2 with one | item
    · omega
    · have above := item.above c c1 (by omega)
      have eq := initial.2
      change wordHeight (wordX F) (wordY F) c = 1 at eq
      omega
  have r0 : 1 ≤ r := endF.le
  have rfit : r < span U := endU.1.1
  let m := r - 1
  have mr : m + 1 = r := by dsimp [m]; omega
  have mfit : m + 1 < span U := by rwa [mr]
  have stopFit : D + 1 + m < N := by omega
  have postWords (k : ℕ) (km : k ≤ m) :
      wordX F (D + 1 + k) = wordX U (1 + k) ∧
        wordY F (D + 1 + k) = wordY U (1 + k) := by
    have w := words (k + 1) (by omega)
    have same := literal (D + (k + 1)) (by omega) (by omega)
    rw [same.1, same.2, min_self, max_self] at w
    simpa only [Nat.add_assoc, Nat.add_comm k 1] using And.intro w.1.symm w.2.symm
  have inputs (k : Fin (m + 1)) (hk : k.val + 1 ∈ boundaryY U) :
      k ∈ gapS F (D + 1) m := by
    have ks := k.isLt
    have u := (postWords k.val (by omega)).2
    unfold boundaryY at hk
    have one := (mem_filter.mp hk).2
    unfold gapS
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    unfold boundaryY
    refine mem_filter.mpr ⟨mem_range.mpr (by have := cutE.1; omega), ?_⟩
    rw [u, show 1 + k.val = k.val + 1 by omega, one]
  have tests (k : Fin (m + 1)) (hk : k ∈ gapP F (D + 1) m) :
      k.val + 1 ∈ boundaryX U := by
    have ks := k.isLt
    have u := (postWords k.val (by omega)).1
    have one := (mem_filter.mp (mem_filter.mp hk).2).2
    unfold boundaryX
    refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩
    rw [show k.val + 1 = 1 + k.val by omega, ← u, one]
  obtain ⟨_, _, cut, _⟩ := final_opposite_log_true_cuts h D0 (by omega) (by omega) low ne φ0 φ1 strict
  have spanFit : D + 1 + m < span F := h.span_left.symm ▸ stopFit
  have stop : IsCut F (D + 1 + m) := by
    refine ⟨spanFit, ?_⟩
    rw [post_height_of_words h.left hU cut spanFit mfit postWords, mr]
    exact endU.1.2
  refine ⟨m, cut, stop, stopFit, by rwa [mr], ?_⟩
  rw [final_grade_three_first_post_gap h.left h.span_left cut stop stopFit]
  exact final_grade_three_scalar_free_response h.left h.span_left hU (by omega) cut stop stopFit
    (by omega) inputs tests unit

/-- No coefficient from before the actual preceding cut occurs in the finite
preopening tape. The incoming column starts after that cut. -/
theorem final_grade_three_back_before_cut {A : Diagram} {N D c r : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N) (fit : D + 1 ≤ N)
    (cut : IsCut A c) (incoming : c < D - 2) (outside : D + 1 - r ≤ c) :
    gradeThreeBack hA hN fit r = 0 := by
  unfold gradeThreeBack backInput
  split_ifs with h
  · have col : (lM hA hN *ᵥ kernelLoad hA ⟨D - 2, by omega⟩) =
        colSol hA hN (D - 2) := by
      unfold colSol
      congr 1
      funext k
      exact toep_apply_col _ k _
    rw [col]
    exact colSol_eq_zero_of_cut hA hN cut incoming _ outside
  · rfl

private theorem post_cap_prefix_cut {A P : Diagram} {D k : ℕ}
    (C : Cap A P D 0) (kD : k < D) (cut : IsCut P k) : IsCut A k := by
  have e : heightB P k = heightB A k := by
    unfold heightB wordHeight
    apply sum_congr rfl
    intro j hj
    have jl := mem_range.mp hj
    rw [(C.agree j (by omega)).1, (C.agree j (by omega)).2]
  have lt : D < span A := by simpa using C.span_F
  exact ⟨by omega, e ▸ cut.2⟩

/-- A genuine first cap lag supplies a preceding cut on each opposite
heading in addition to the scalar before-cut. The incoming load at `D-2`
is inside both of these actual tails when the cap lag exceeds two. -/
theorem final_grade_three_cap_tail_cuts {F G P Zs : Diagram} {N D s : ℕ}
    (C : CapData F G P Zs N D 0) (s2 : 2 < s) (sD : s < D)
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    IsCut F (D - s) ∧ IsCut (rotate G) (D - s) ∧
      IsCut F (D - 1) ∧ IsCut (rotate G) (D - 1) ∧
    IsCut F (s - 1) ∧ IsCut (rotate G) (s - 1) := by
  let A : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨lg, _, _⟩ := final_cap_input_lag_of_quotient A.left A.right A.span_left A.span_right
    (by omega) sD early top
  obtain ⟨_, cutPf, _, cutZ, _⟩ := cutWindow P (rotate Zs) A.left A.right A.schur s
    (by omega) (fun j js => (lg.agree j js).symm) lg.differ.symm
  have rt := lg.rotate A.left A.right A.schur
  obtain ⟨_, cutPs, _, cutZsf, _⟩ := cutWindow (rotate P) (rotate (rotate Zs))
    (isConnectedSkew_rotate A.left) (isConnectedSkew_rotate A.right)
    A.rot.schur s (by omega) (fun j js => (rt.agree j js).symm) rt.differ.symm
  have cutP : IsCut P (D - s) := by
    refine ⟨by rw [A.span_left]; omega, ?_⟩
    have e := cutPs.2
    rw [heightB_rotate A.left (by rw [A.span_left]; omega), A.span_left,
      show D - 1 - (s - 1) = D - s by omega] at e
    exact e
  have cutZs : IsCut Zs (D - s) := by
    have sp : span Zs = D := by simpa using C.capGs.span_P
    refine ⟨by rw [sp]; omega, ?_⟩
    have e := cutZ.2
    rw [heightB_rotate C.right (by rw [sp]; omega), sp,
      show D - 1 - (s - 1) = D - s by omega] at e
    exact e
  have FD : D < span F := by simpa using C.capF.span_F
  have GD : D < span (rotate G) := by simpa using C.capGs.span_F
  exact ⟨post_cap_prefix_cut C.capF (by omega) cutP,
    post_cap_prefix_cut C.capGs (by omega) cutZs,
    ⟨by omega, C.capF.cut_before⟩, ⟨by omega, C.capGs.cut_before⟩,
    post_cap_prefix_cut C.capF (by omega) cutPf,
    post_cap_prefix_cut C.capGs (by omega) (by simpa only [rotate_rotate] using cutZsf)⟩

/-- The preceding tape is a two-column combination on the actual tail. -/
noncomputable def gradeThreeTailVector {w : ℕ} (M : WeakMask w) (V : PowerSeries HField)
    (k : Fin (w + 1)) : HField :=
  M.inverse k ⟨w - 1, by omega⟩ + coeff 1 V⁻¹ * M.inverse k ⟨w, by omega⟩

/-- Every strict preopening convolution localizes to the actual preceding
cut block. The arbitrary multiplier allows the same localization for the
heat load and the left normalized earlier term. -/
theorem final_grade_three_tail_sum {A : Diagram} {N D R w : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (R0 : 0 < R) (w0 : 1 ≤ w) (ends : R + w + 1 = D) (fit : D + 1 ≤ N)
    (before : IsCut A (R - 1)) (last : IsCut A (R + w)) (F : ℕ → HField) :
    (∑ r ∈ Icc 2 (D + 1), F r * gradeThreeBack hA hN fit r) =
      ∑ x : Fin (w + 1), F (w + 2 - x.val) *
        gradeThreeTailVector (gapMask hA R0 before last) (rightUnit hA) x := by
  symm
  refine sum_of_injOn (fun x : Fin (w + 1) => w + 2 - x.val)
    (fun a _ b _ eq => ?_) (fun a _ => ?_) (fun j hj missed => ?_) (fun a _ => ?_)
  · have aL := a.isLt
    have bL := b.isLt
    change w + 2 - a.val = w + 2 - b.val at eq
    exact Fin.ext (by omega)
  · have al := a.isLt
    apply mem_Icc.mpr
    change 2 ≤ w + 2 - a.val ∧ w + 2 - a.val ≤ D + 1
    omega
  · have h := mem_Icc.mp hj
    have large : w + 2 < j := by
      by_contra q
      apply missed
      have xr : w + 2 - j < w + 1 := by omega
      exact ⟨⟨w + 2 - j, xr⟩, mem_univ _, by change w + 2 - (w + 2 - j) = j; omega⟩
    rw [final_grade_three_back_before_cut hA hN fit before (by omega) (by omega), mul_zero]
  · exact congrArg (F (w + 2 - a.val) * ·)
      (final_grade_three_tail_columns hA hN R0 w0 ends fit before last a).symm

/-- The finite grade-three cut response, using the genuine units, two
preceding inverse columns, and the first row of the full post inverse. -/
noncomputable def gradeThreeFiniteResponse {w m : ℕ} (previous : WeakMask w)
    (post : WeakMask m) (U V : PowerSeries HField) : HField :=
  let τ := gradeThreeTailVector previous V
  let adjusted : Fin (m + 1) → HField := fun k =>
    coeff (k.val + 3) V⁻¹ -
      ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * τ x
  0 - (∑ x : Fin (w + 1), coeff (w + 2 - x.val) U⁻¹ * τ x) -
    (post.inverse *ᵥ adjusted) 0

/-- The finite response only uses the left inverse unit through `w+2` and
the right inverse unit through `m+3`. No unit at an untreated degree is needed. -/
theorem final_grade_three_finite_units {w m : ℕ} (previous : WeakMask w) (post : WeakMask m)
    {U U' V V' : PowerSeries HField}
    (left : ∀ a ≤ w + 2, coeff a U⁻¹ = coeff a U'⁻¹)
    (right : ∀ a ≤ m + 3, coeff a V⁻¹ = coeff a V'⁻¹) :
    gradeThreeFiniteResponse previous post U V = gradeThreeFiniteResponse previous post U' V' := by
  have tail : gradeThreeTailVector previous V = gradeThreeTailVector previous V' := by
    funext k
    unfold gradeThreeTailVector
    rw [right 1 (by omega)]
  have earlier :
      (∑ x : Fin (w + 1), coeff (w + 2 - x.val) U⁻¹ * gradeThreeTailVector previous V x) =
        ∑ x : Fin (w + 1), coeff (w + 2 - x.val) U'⁻¹ * gradeThreeTailVector previous V' x := by
    rw [tail]
    exact sum_congr rfl fun x _ => by rw [left _ (by omega)]
  have load :
      (fun k : Fin (m + 1) => coeff (k.val + 3) V⁻¹ -
        ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS *
          gradeThreeTailVector previous V x) =
      fun k : Fin (m + 1) => coeff (k.val + 3) V'⁻¹ -
        ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS *
          gradeThreeTailVector previous V' x := by
    funext k
    have bound := k.isLt
    rw [right _ (by omega), tail]
  unfold gradeThreeFiniteResponse
  dsimp only
  rw [earlier, load]

/-- A genuine first-post incoming response is given by the two true cut
matrices and their whole-word units. The preceding cut is produced from
the actual first cap lag, and the post stop and scalar cancellation are
produced by the true lag-marker continuation. -/
theorem final_grade_three_actual_finite_response {F G P Zs : Diagram} {N p n D s : ℕ}
    (C : CapData F G P Zs N D 0) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (fit : D + 1 ≤ N)
    (s2 : 2 < s) (sD : s < D) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (early : ∀ j, 0 < j → j < s →
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0) :
    ∃ (m : ℕ) (before : IsCut F (D - s + 1 - 1))
      (last : IsCut F (D - s + 1 + (s - 2)))
      (cut : IsCut F D) (stop : IsCut F (D + 1 + m)) (_fit : D + 1 + m < N),
      m + 3 < D ∧ kernelEntry C.pair.left C.pair.span_left (D + 1) (D - 2) =
        gradeThreeFiniteResponse (gapMask C.pair.left (by omega) before last)
          (gapMask C.pair.left (show 0 < D + 1 by omega) (by simpa using cut) stop)
         (uS C.left) (uS C.right) := by
  set h := C.pair
  obtain ⟨before, _, last, _, initial, _⟩ := final_grade_three_cap_tail_cuts C s2 sD early top
  obtain ⟨m, cut, stop, stopFit, mBound, response⟩ := final_grade_three_actual_scalar_free h pN Dp two
    fit (by omega) n1 hD low C.lag φ0 φ1 periodP strict minimum growth (by omega) initial
  have before' : IsCut F (D - s + 1 - 1) := by simpa using before
  have last' : IsCut F (D - s + 1 + (s - 2)) := by
    rwa [show D - s + 1 + (s - 2) = D - 1 by omega]
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  have half := final_tiny_coequal_first_half K.left K.right K.span_left K.span_right K.schur
    (by omega : 0 < s) early top
  refine ⟨m, before', last', cut, stop, stopFit, by omega, ?_⟩
  have ends : D - s + 1 + (s - 2) + 1 = D := by omega
  have conv (F₁ : ℕ → HField) := final_grade_three_tail_sum h.left h.span_left
    (by omega : 0 < D - s + 1) (by omega : 1 ≤ s - 2) ends fit before' last' F₁
  unfold gradeThreeStrictEarlier gradeThreeStrictLoad at response
  rw [conv] at response
  have units : gradeThreeFiniteResponse (gapMask h.left (by omega) before' last')
        (gapMask h.left (show 0 < D + 1 by omega) (by simpa using cut) stop)
        (uS h.left) (rightUnit h.left) =
      gradeThreeFiniteResponse (gapMask h.left (by omega) before' last')
        (gapMask h.left (show 0 < D + 1 by omega) (by simpa using cut) stop)
        (uS C.left) (uS C.right) := by
    apply final_grade_three_finite_units
    · intro a ha
      have eq : Agree a (uS h.left) (uS C.left) := fun j hj => by
        rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        exact Caps.uA_agree h.left C.left C.capF (by omega)
      exact (eq.inv (constantCoeff_uS _) (constantCoeff_uS _)) a le_rfl
    · intro a ha
      have eq : Agree a (rightUnit h.left) (uS C.right) := fun j hj => by
        rw [rightUnit, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
        exact Caps.uA_agree (isConnectedSkew_rotate h.left) C.right C.capFs (by omega)
      exact (eq.inv (constantCoeff_uS _) (constantCoeff_uS _)) a le_rfl
  rw [← units, response]
  unfold gradeThreeFiniteResponse
  dsimp only
  rw [zero_sub]
  have load :
      (fun k : Fin (m + 1) =>
        coeff (k.val + 3) (rightUnit h.left)⁻¹ -
          ∑ r ∈ Icc 2 (D + 1), coeff (k.val + r) hS * gradeThreeBack h.left h.span_left fit r) =
      fun k : Fin (m + 1) =>
        coeff (k.val + 3) (rightUnit h.left)⁻¹ -
          ∑ x : Fin (s - 2 + 1), coeff (k.val + (s - 2 + 2 - x.val)) hS *
            gradeThreeTailVector (gapMask h.left (by omega) before' last') (rightUnit h.left) x := by
    funext k
    rw [conv]
  rw [load]

/-- With the same actual cut masks, there are only two possible debts when
the units match strictly below their last required coefficient: the first
entry of the preceding tape and the extreme entry of the post response row.
The corresponding two unit coefficients are charged separately. -/
theorem final_grade_three_top_unit_debts {w m : ℕ} (previous : WeakMask w) (post : WeakMask m)
    {U U' V V' : PowerSeries HField}
    (left : ∀ a < w + 2, coeff a U⁻¹ = coeff a U'⁻¹)
    (right : ∀ a < m + 3, coeff a V⁻¹ = coeff a V'⁻¹) :
    gradeThreeFiniteResponse previous post U V - gradeThreeFiniteResponse previous post U' V' =
      -(coeff (w + 2) U⁻¹ - coeff (w + 2) U'⁻¹) * gradeThreeTailVector previous V 0 -
        post.inverse 0 (Fin.last m) * (coeff (m + 3) V⁻¹ - coeff (m + 3) V'⁻¹) := by
  let τ := gradeThreeTailVector previous V
  have tail : gradeThreeTailVector previous V' = τ := by
    funext k
    unfold τ gradeThreeTailVector
    rw [right 1 (by omega)]
  let E (B : PowerSeries HField) := ∑ x : Fin (w + 1), coeff (w + 2 - x.val) B⁻¹ * τ x
  let L (B : PowerSeries HField) : Fin (m + 1) → HField := fun k =>
    coeff (k.val + 3) B⁻¹ - ∑ x : Fin (w + 1), coeff (k.val + (w + 2 - x.val)) hS * τ x
  have ear : E U - E U' = (coeff (w + 2) U⁻¹ - coeff (w + 2) U'⁻¹) * τ 0 := by
    unfold E
    rw [← sum_sub_distrib, sum_eq_single 0]
    · rw [Fin.val_zero, Nat.sub_zero, sub_mul]
    · intro k _ k0
      have pos : 0 < k.val := Nat.pos_of_ne_zero fun e => k0 (Fin.ext e)
      rw [left _ (by omega), sub_self]
    · simp
  have after :
      (post.inverse *ᵥ L V) 0 - (post.inverse *ᵥ L V') 0 =
        post.inverse 0 (Fin.last m) * (coeff (m + 3) V⁻¹ - coeff (m + 3) V'⁻¹) := by
    rw [← Pi.sub_apply, ← mulVec_sub]
    change (∑ k, post.inverse 0 k * (L V k - L V' k)) = _
    rw [sum_eq_single (Fin.last m)]
    · dsimp only [L]
      rw [Fin.val_last]
      ring
    · intro k _ ne
      have kl : k.val < m := by
        have le := Fin.le_last k
        have lt := lt_of_le_of_ne le ne
        exact lt
      dsimp only [L]
      rw [right _ (by omega), sub_self, mul_zero]
    · simp
  unfold gradeThreeFiniteResponse
  dsimp only
  rw [tail]
  simp only [zero_sub]
  change -E U - (post.inverse *ᵥ L V) 0 - (-E U' - (post.inverse *ᵥ L V') 0) = _
  linear_combination -ear - after

end SkewExistenceAyb.CyclicPass
