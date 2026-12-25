/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LocalBlock

/-!
# Which letters an input involves

Formalizes the support of the inputs in the letters and `eq:opening` of
`shields-2026-skew-existence-ayb.tex` (`subsec:coefficient`): `U_A` and `χ_A - h_N` use letters
below the span; at a cut the input is that of the closed prefix; and the input at the opening of
a positive item `C` is `-[z^{l+s}] H U_P U_{C*} / χ_C`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix
open PowerSeries (coeff)

/-! ## Derivatives of quotients -/

theorem dh_quot (a : ℕ+) {x y : HField} (hy : y ≠ 0) :
    dh a (x / y) = (dh a x * y - x * dh a y) / y ^ 2 := by
  have h := dh_mul a (x / y) y
  rw [div_mul_cancel₀ x hy] at h
  rw [h]
  field_simp
  ring

theorem dh_sub (a : ℕ+) (x y : HField) : dh a (x - y) = dh a x - dh a y := by
  rw [sub_eq_add_neg, dh_add, dh_neg, ← sub_eq_add_neg]

/-! ## Letters of the inputs -/

/-- `U_A` uses only letters below the span. -/
theorem dh_uA {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ+} (ha : span A ≤ a) (i : ℕ) :
    dh a (uA hA i) = 0 := by
  obtain ⟨S⟩ := nonempty_seats hA
  have hdet : pderiv a S.properDet = 0 := by
    refine pderiv_eq_zero_of_notMem_vars fun h => ?_
    have := mem_supported.mp S.properDet_mem h
    simp only [lettersBelow, Set.mem_ofPred_eq] at this
    omega
  have hnum : ∀ j, pderiv a (S.numer j) = 0 := by
    intro j
    have hmem : S.numer j ∈ supported ℚ (lettersBelow (span A)) := by
      rw [Seats.numer, Pi.neg_apply]
      refine neg_mem ?_
      change (∑ k, S.properMatrix.adjugate j k * S.forcing k) ∈ _
      refine sum_mem fun k _ => mul_mem ?_ ?_
      · rw [adjugate_apply, det_apply]
        refine sum_mem fun σ _ => ?_
        rw [Units.smul_def]
        refine zsmul_mem (prod_mem fun t _ => ?_) _
        rw [updateRow_apply]
        split_ifs
        · rw [Pi.single_apply]
          split_ifs
          · exact one_mem _
          · exact zero_mem _
        · refine hh_mem_supported ?_
          have := S.properX_lt (σ t)
          omega
      · have hk := S.properX_lt k
        rw [Seats.forcing, ← hh_natCast]
        exact hh_mem_supported (by omega)
    refine pderiv_eq_zero_of_notMem_vars fun h => ?_
    have := mem_supported.mp hmem h
    simp only [lettersBelow, Set.mem_ofPred_eq] at this
    omega
  rw [uA_eq_input hA S, Seats.input]
  split_ifs with h
  · exact dh_one a
  rw [dh_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  split_ifs
  · rw [dh_div a _ S.properDet_ne_zero, hnum, hdet]
    simp
  · exact dh_zero a

/-- `∂_{h_a} χ_A` is `1` at `a = N` and `0` above. -/
theorem dh_chi {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ+} (ha : span A ≤ a) :
    dh a (chi hA) = if (a : ℕ) = span A then 1 else 0 := by
  obtain ⟨num, hnum, den, hden, hden0, h⟩ := chi_eq_add hA
  have key : ∀ p ∈ supported ℚ (lettersBelow (span A)), pderiv a p = 0 := by
    intro p hp
    refine pderiv_eq_zero_of_notMem_vars fun hv => ?_
    have := mem_supported.mp hp hv
    simp only [lettersBelow, Set.mem_ofPred_eq] at this
    omega
  rw [h, dh_add, dh_algebraMap, dh_div a _ hden0, key num hnum, key den hden]
  simp only [zero_mul, mul_zero, sub_zero, map_zero, zero_div, add_zero]
  split_ifs with hc
  · have : lastLetter hA = a := Subtype.ext hc.symm
    rw [this]
    exact (congrArg _ (pderiv_X_self _)).trans (map_one _)
  · exact (congrArg _ (pderiv_X_of_ne fun e => hc (by rw [← e]; rfl))).trans (map_zero _)

theorem dS_uS_eq_zero {A : Diagram} (hA : IsConnectedSkew A) {a : ℕ+} (ha : span A ≤ a) :
    dS a (uS hA) = 0 := by
  ext i
  simp only [dS, uS, PowerSeries.coeff_mk, map_zero]
  exact dh_uA hA ha i

theorem dS_hS (a : ℕ+) : dS a hS = PowerSeries.X ^ (a : ℕ) := by
  ext n
  simp only [dS, hS, PowerSeries.coeff_mk, dh_hK, PowerSeries.coeff_X_pow]

/-- The derivative of `[z^n] H P Δ` in a letter not occurring in `P` or `Δ`. -/
theorem dh_coeff_hS_mul (a : ℕ+) {P Δ : PowerSeries HField} (hP : dS a P = 0)
    (hΔ : dS a Δ = 0) (n : ℕ) :
    dh a (coeff n (hS * P * Δ)) = if (a : ℕ) ≤ n then coeff (n - a) (P * Δ) else 0 := by
  have h : dS a (hS * P * Δ) = P * Δ * PowerSeries.X ^ (a : ℕ) := by
    rw [dS_mul, dS_mul, hP, hΔ, dS_hS]
    ring
  have := congrArg (coeff n) h
  simpa only [dS, PowerSeries.coeff_mk, PowerSeries.coeff_mul_X_pow'] using this

/-! ## Prefixes -/

/-- At a cut the input is that of the closed prefix. -/
theorem exists_prefix {A : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (hc : IsCut A c) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = c + 1 ∧
      (∀ k ≤ c, wordX P k = wordX A k ∧ wordY P k = wordY A k) ∧
      (∀ i ≤ c, uA hP i = uA hA i) := by
  have hcw := closedWord_wordX_wordY hA
  have hcN := hc.1
  set X' : ℕ → ℤ := fun k => if k ≤ c then wordX A k else 1 with hX'
  set Y' : ℕ → ℤ := fun k => if k ≤ c then wordY A k else 0 with hY'
  have hh : ∀ k ≤ c, wordHeight X' Y' k = wordHeight (wordX A) (wordY A) k := by
    intro k hk
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp only [hX', hY', ite_eq_left (show i ≤ c by omega)]
  have hend : wordHeight X' Y' (c + 1) = 0 := by
    have h1 : wordHeight (wordX A) (wordY A) c = 1 := hc.2
    rw [wordHeight_succ, hh c le_rfl, h1]
    simp [hX', hY']
  have hword : ClosedWord (c + 1) X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, hend⟩
    · simpa [hX', hY'] using hcw.cap_zero
    · simp [hX', hY']
    · have hk : k ≤ c := by omega
      simp only [hX', hY', ite_eq_left hk]
      exact hcw.binary k h1 (by omega)
    · rw [hh k (by omega)]
      exact hcw.height_pos k (by omega)
  obtain ⟨P, hP, hspan, hw, -⟩ := exists_connectedSkew_of_closedWord hword
  have hwords : ∀ k ≤ c, wordX P k = wordX A k ∧ wordY P k = wordY A k := by
    intro k hk
    have := hw k (by omega)
    simpa only [hX', hY', ite_eq_left hk] using this
  refine ⟨P, hP, hspan, hwords, ?_⟩
  set w : ℕ → HField := fun i => if i ≤ c then uA hA i else 0 with hwd
  have hin : IsInput P w := by
    refine ⟨fun k hk => ?_, by simp [hwd, uA_zero], fun k hk hkN => ?_⟩
    · simp only [hwd]
      split_ifs with h
      · refine (isInput_uA hA).support k fun hm => hk ?_
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range] at hm ⊢
        exact ⟨by omega, by rw [(hwords k h).2]; exact hm.2⟩
      · rfl
    · simp only [boundaryX, Finset.mem_filter, Finset.mem_range] at hk
      have hkc : k ≤ c := by omega
      have e : heat w k = heat (uA hA) k := Finset.sum_congr rfl fun j hj => by
        have := Finset.mem_range.mp hj
        simp only [hwd, ite_eq_left (show j ≤ c by omega)]
      rw [e]
      refine (isInput_uA hA).test k ?_ (by omega)
      simp only [boundaryX, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, by rw [← (hwords k hkc).1]; exact hk.2⟩
  intro i hi
  rw [← eq_uA hP hin]
  simp only [hwd, ite_eq_left hi]

/-! ## The input at an opening -/

/-- **`eq:opening`.**  At the opening `l` of a positive item `[l, l+s]` with intrinsic word `C`,
with `P` the closed prefix, the input is `-[z^{l+s}] H U_P U_{C*} / χ_C`. -/
theorem uA_opening {A C P : Diagram} (hA : IsConnectedSkew A) (hP : IsConnectedSkew P)
    {l s : ℕ} (hC : ItemOf A l s C) (hPspan : span P = l)
    (hPu : ∀ i < l, uA hP i = uA hA i) :
    uA hA l = -(coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hC.connected))
      / chi hC.connected) := by
  have hl := hC.one_le
  have hal := hC.lt_span
  have hD := hC.connected
  have hDs := hC.span_eq
  set v : Fin (s + 1) → HField := fun y => uA hA (l + y.val) with hv
  set f : Fin (s + 1) → HField := fun x => heat (uA hP) (l + x.val) with hf
  set G := borderM hD hDs with hG
  have hsplit : ∀ x : ℕ, x ≤ s →
      heat (uA hA) (l + x) = heat (uA hP) (l + x)
        + ∑ y ∈ Finset.range (x + 1), hK (x - y) * uA hA (l + y) := by
    intro x _
    unfold heat
    rw [show l + x + 1 = l + (x + 1) by ring,
      Finset.sum_range_add (fun j => hK (l + x - j) * uA hA j) l (x + 1),
      Finset.sum_range_add (fun j => hK (l + x - j) * uA hP j) l (x + 1)]
    have e1 : ∑ j ∈ Finset.range l, hK (l + x - j) * uA hA j
        = ∑ j ∈ Finset.range l, hK (l + x - j) * uA hP j :=
      Finset.sum_congr rfl fun j hj => by rw [hPu j (Finset.mem_range.mp hj)]
    have e2 : ∑ j ∈ Finset.range (x + 1), hK (l + x - (l + j)) * uA hP (l + j) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        rw [uA_of_le hP (by omega), mul_zero]
    rw [e1, e2, add_zero]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [show l + x - (l + j) = x - j by omega]
  have hTv : ∀ x : Fin (s + 1), x.val ∈ boundaryX C → (toep s hS *ᵥ v) x = -f x := by
    intro x hx
    have hxs : x.val ≤ s := by have := x.isLt; omega
    have htest := (isInput_uA hA).test (l + x.val) ((hC.mem_boundaryX hxs).mp hx) (by omega)
    rw [hsplit _ hxs] at htest
    have e : (toep s hS *ᵥ v) x
        = ∑ y ∈ Finset.range (x.val + 1), hK (x.val - y) * uA hA (l + y) := by
      have : v = vec s (PowerSeries.mk fun y => uA hA (l + y)) := by
        funext y; simp [vec, hv]
      rw [this, toep_mulVec_vec, vec, mul_comm, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [hS, PowerSeries.coeff_mk]
      exact mul_comm _ _
    rw [e]
    exact eq_neg_of_add_eq_zero_right htest
  have hvsupp : ∀ y : Fin (s + 1), y.val ∉ boundaryY C → v y = 0 := by
    intro y hy
    have hys : y.val ≤ s := by have := y.isLt; omega
    exact (isInput_uA hA).support _ fun h => hy ((hC.mem_boundaryY hys).mpr h)
  have h0Y : (0 : ℕ) ∈ boundaryY C := by
    simp [boundaryY, wordY_zero]
  have hGsupp : ∀ x : Fin (s + 1), x.val ∉ boundaryX C → G 0 x = 0 := by
    intro x hx
    rw [hG, borderM, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      wRev_eq_zero hD hDs hx, (isProperInv_lM hD hDs).col_eq_zero (fun c => hx c.1), mul_zero,
      smul_zero, add_zero]
  have hv0 : v 0 = ∑ x, G 0 x * (toep s hS *ᵥ v) x := by
    have e : ∑ x, G 0 x * (toep s hS *ᵥ v) x = ((G * toep s hS) *ᵥ v) 0 := by
      rw [← mulVec_mulVec]; rfl
    rw [e]
    change _ = ∑ y, (G * toep s hS) 0 y * v y
    rw [Finset.sum_eq_single 0]
    · rw [hG, borderM_mul_toep hD hDs h0Y h0Y, one_apply_eq, one_mul]
    · intro y _ hy
      by_cases hyY : y.val ∈ boundaryY C
      · rw [hG, borderM_mul_toep hD hDs h0Y hyY, one_apply_ne (Ne.symm hy), zero_mul]
      · rw [hvsupp y hyY, mul_zero]
    · simp
  have hG0 : ∀ x : Fin (s + 1),
      G 0 x = (chi hD)⁻¹ * uA (isConnectedSkew_rotate hD) (s - x.val) := by
    intro x
    rw [hG, borderM, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply,
      (isProperInv_lM hD hDs).row_eq_zero (y := 0) (by simp), vec_uS_apply, Fin.val_zero,
      uA_zero, one_mul, wRev_apply, zero_add, smul_eq_mul]
  have hsum : ∑ x, G 0 x * (toep s hS *ᵥ v) x
      = -((chi hD)⁻¹ * ∑ x : Fin (s + 1), uA (isConnectedSkew_rotate hD) (s - x.val) * f x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x.val ∈ boundaryX C
    · rw [hTv x hx, hG0]; ring
    · have h0 := hGsupp x hx
      rw [hG0] at h0
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (inv_ne_zero (chi_ne_zero hD))
      · rw [hG0, h]; simp
  have hcoeff : coeff (l + s) (hS * uS hP * uS (isConnectedSkew_rotate hD))
      = ∑ x : Fin (s + 1), uA (isConnectedSkew_rotate hD) (s - x.val) * f x := by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      show (l + s).succ = l + (s + 1) by omega, Finset.sum_range_add,
      Fin.sum_univ_eq_sum_range (fun x => uA (isConnectedSkew_rotate hD) (s - x)
        * heat (uA hP) (l + x))]
    have e1 : ∑ x ∈ Finset.range l, coeff x (hS * uS hP)
        * coeff (l + s - x) (uS (isConnectedSkew_rotate hD)) = 0 :=
      Finset.sum_eq_zero fun x hx => by
        have := Finset.mem_range.mp hx
        rw [uS, uS, PowerSeries.coeff_mk, uA_of_le (isConnectedSkew_rotate hD)
          (by rw [span_rotate, hDs]; omega), mul_zero]
    rw [e1, zero_add]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [coeff_hS_mul_uS, uS, PowerSeries.coeff_mk, mul_comm,
      show l + s - (l + x) = s - x by omega]
    rfl
  have : uA hA l = v 0 := by simp [hv]
  rw [this, hv0, hsum, hcoeff, div_eq_inv_mul]

end SkewExistenceAyb
