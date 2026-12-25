/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Inputs

/-!
# The principal prefix

Formalizes `lem:principal-prefix` of `shields-2026-skew-existence-ayb.tex`: either the only
nonzero diagonal entries are at `p` and `N - p`, or `φ = z + O(z^{c+2})`, `R[p+s] = 0` for
`0 < s ≤ c`, and the rows `p + s` of `X` and `X'` vanish.

**Differs from the paper's route.**  At a switch `a` with `k_a + k_p ≠ 0` a positive item cannot
cross offset `p` unless it closes there, and the signal is read from the input of `G` after the
switch `p`, `U_G = U_F + R[p] z^p U_D`.  The second switch is taken with `k_a = k_p`, chosen
between `a` and `N - a`, and need not have a short post-switch word.

* `PrincipalSquare.principal_prefix`: the lemma.
* `PrincipalSquare.signal`, `ActiveFirst.signal`: `R[p+s] = 0` when some other diagonal entry is
  nonzero.
* `ActiveFirst.post_word_above`: the post-switch word at a switch `q` whose diagonal lies on a
  finer grid `p ℤ`, `p ∣ q`, and `R[q+s]` through it.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff X)

variable {N p M c a n s u : ℕ}

/-! ## The lemma -/

namespace PrincipalSquare

variable {F G : Diagram} {h : Coequal F G N} {φ V : PowerSeries HField}

private theorem M_le (H : PrincipalSquare h p M c φ V) (hu : u + 2 ≤ M) : u * p + 2 * p ≤ N := by
  rw [H.span_eq, ← add_mul]; exact Nat.mul_le_mul_right p hu

/-- Data of a switch `a = u p` with cuts on both words. -/
private structure Switch (H : PrincipalSquare h p M c φ V) (u : ℕ) (W : PowerSeries HField) :
    Prop where
  one_le : 1 ≤ u
  le : u + 2 ≤ M
  cut_pred : heightB F (u * p - 1) = 1
  cut : heightB F (u * p) = 1
  cut_predG : heightB G (u * p - 1) = 1
  response : h.response (u * p) = X ^ (u * p) * W

private theorem exists_switch (H : PrincipalSquare h p M c φ V) (hu : 1 ≤ u) (huM : u + 2 ≤ M)
    (c1 : heightB F (u * p - 1) = 1) (c2 : heightB F (u * p) = 1)
    (c3 : heightB G (u * p - 1) = 1) : ∃ W, Switch H u W := by
  have hp := H.pos
  have h2 := H.M_le huM
  have up : 0 < u * p := Nat.mul_pos hu hp
  have := h.span_left
  have := h.span_right
  obtain ⟨W, hW⟩ := h.X_pow_dvd_response (a := u * p) ⟨by omega, c1⟩ ⟨by omega, c3⟩ up (by omega)
  exact ⟨W, hu, huM, c1, c2, c3, hW⟩

variable {H : PrincipalSquare h p M c φ V} {W : PowerSeries HField}

/-- `(R - 1) / U_{F*}`, negated: the forcing of the response. -/
private noncomputable def force (h : Coequal F G N) (x : ℕ) : HField :=
  -coeff x ((h.ratio - 1) * (uS (isConnectedSkew_rotate h.left))⁻¹)

private theorem coeff_value (S : Switch H u W) {t : ℕ} (ht : t ≤ c) :
    coeff t W = h.diagK (u * p) * coeff t (uS h.left * (V ^ p) ^ u) := by
  have := H.coeff_response S.one_le S.le
    ⟨by have := H.M_le S.le; have := h.span_left; have := H.pos; omega, S.cut_pred⟩
    ⟨by have := H.M_le S.le; have := h.span_right; have := H.pos; omega, S.cut_predG⟩ ht
  rwa [S.response, add_comm (u * p), PowerSeries.coeff_X_pow_mul] at this

private theorem coeff_value_zero (S : Switch H u W) : coeff 0 W = h.diagK (u * p) := by
  rw [coeff_value S (Nat.zero_le _), PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    map_pow, H.constantCoeff_T, one_pow, mul_one, uS, PowerSeries.constantCoeff_mk, uA_zero,
    mul_one]

private theorem value_supp (S : Switch H u W) {t : ℕ} (ht : u * p + t ≤ N)
    (y1 : wordY F (u * p + t) ≠ 1) (y2 : wordY G (u * p + t) ≠ 1) : coeff t W = 0 := by
  have e : coeff (u * p + t) (h.response (u * p)) = coeff t W := by
    rw [S.response, add_comm, PowerSeries.coeff_X_pow_mul]
  have haN : u * p ≤ N := by omega
  rw [← e, Coequal.response, map_sub,
    coeff_uS_mul_kernelColumn_eq_zero h.right h.span_right haN ht
      (fun c => y2 (Finset.mem_filter.mp c).2),
    coeff_uS_mul_kernelColumn_eq_zero h.left h.span_left haN ht
      (fun c => y1 (Finset.mem_filter.mp c).2), sub_zero]

private theorem value_heat (S : Switch H u W) {t : ℕ} (ht : u * p + t < N)
    (x1 : wordX F (u * p + t) = 1) (x2 : wordX G (u * p + t) = 1) :
    heat (fun j => coeff j W) t = force h t := by
  have haN : u * p ≤ N := by omega
  have m : ∀ E : Diagram, span E = N → wordX E (u * p + t) = 1 → u * p + t ∈ boundaryX E := by
    intro E hE x
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hE]
    exact ⟨by omega, x⟩
  have e := h.coeff_heat_response haN (m F h.span_left x1) (m G h.span_right x2) ht
  rw [S.response, mul_left_comm, add_comm (u * p), PowerSeries.coeff_X_pow_mul,
    PowerSeries.coeff_X_pow_mul] at e
  rw [force, ← e, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, heat]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS, PowerSeries.coeff_mk, mul_comm]

private theorem ratio_sub_low (H : PrincipalSquare h p M c φ V) {t : ℕ} (ht : t < p) :
    coeff t (h.ratio - 1) = 0 := by
  rcases Nat.eq_zero_or_pos t with rfl | h0
  · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, ActiveFirst.constantCoeff_ratio,
      PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
  · rw [map_sub, H.toActiveFirst.coeff_ratio_low h0 ht, PowerSeries.coeff_one, ite_eq_right h0.ne',
      sub_zero]

private theorem force_low (H : PrincipalSquare h p M c φ V) {x : ℕ} (hx : x < p) :
    force h x = 0 := by
  rw [force, PowerSeries.coeff_mul, Finset.sum_eq_zero, neg_zero]
  intro q hq
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
  rw [ratio_sub_low H (by omega), zero_mul]

/-- Inputs below `p` see no letter from `p` on. -/
private theorem dh_low (H : PrincipalSquare h p M c φ V) (ℓ : ℕ+) (hℓ : p ≤ (ℓ : ℕ)) {t : ℕ}
    (ht : t < p) :
    dh ℓ (coeff t (uS h.left)) = 0 ∧
      dh ℓ (coeff t (uS (isConnectedSkew_rotate h.left))⁻¹) = 0 := by
  obtain ⟨P, Z, hP, hZ, hPs, hZs, hPu, hZu⟩ := H.toActiveFirst.exists_caps
  constructor
  · rw [uS, PowerSeries.coeff_mk, ← hPu t ht]
    exact dh_uA hP (hPs ▸ hℓ) t
  have c : ∀ {E : Diagram} (hE : IsConnectedSkew E), PowerSeries.constantCoeff (uS hE) ≠ 0 :=
    fun hE => by rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have ag : Agree (p - 1) (uS (isConnectedSkew_rotate hZ)) (uS (isConnectedSkew_rotate h.left)) :=
    fun k hk => by
      rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact hZu k (by omega)
  rw [← ag.inv (c _) (c _) t (by omega)]
  have z := dS_inv_zero (c (isConnectedSkew_rotate hZ)) ℓ
    (dS_uS_zero (isConnectedSkew_rotate hZ) ℓ (by rw [span_rotate, hZs]; exact hℓ))
  have := congrArg (coeff t) z
  rwa [dS, PowerSeries.coeff_mk, map_zero] at this

/-- The derivative of the forcing at a letter `ℓ ≥ p`, when `T = 1` below `x - p + 1`. -/
private theorem dh_force (H : PrincipalSquare h p M c φ V) (ℓ : ℕ+) (hℓ : p ≤ (ℓ : ℕ))
    (hℓN : (ℓ : ℕ) ≤ N) {x : ℕ} (hpx : p ≤ x) (hx2 : x < 2 * p) (hxc : x - p ≤ c)
    (T0 : ∀ t, 0 < t → t ≤ x - p → coeff t (V ^ p) = 0) :
    dh ℓ (force h x) = if (ℓ : ℕ) = p
      then -(h.diagK p * coeff (x - p) (uS (isConnectedSkew_rotate h.left))⁻¹) else 0 := by
  have hp := H.pos
  have term : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal x, dh ℓ (coeff q.1 (h.ratio - 1)
      * coeff q.2 (uS (isConnectedSkew_rotate h.left))⁻¹)
      = if q = (p, x - p) then (if (ℓ : ℕ) = p
          then h.diagK p * coeff (x - p) (uS (isConnectedSkew_rotate h.left))⁻¹ else 0)
        else 0 := by
    rintro ⟨i, j⟩ hq
    have hij := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    simp only at hij ⊢
    rcases Nat.lt_or_ge i p with q | q
    · rw [ratio_sub_low H q, zero_mul, dh_zero,
        ite_eq_right (show ¬ (i, j) = (p, x - p) by rw [Prod.mk.injEq]; omega)]
    obtain ⟨t, rfl⟩ : ∃ t, i = p + t := ⟨i - p, by omega⟩
    have r1 : coeff (p + t) (h.ratio - 1) = coeff (p + t) h.ratio := by
      rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero]
    rw [dh_mul, r1, (dh_low H ℓ hℓ (show j < p by omega)).2, mul_zero, add_zero,
      H.first_derivative (by omega) ℓ hℓ hℓN]
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [Nat.add_zero] at hij ⊢
      rw [ite_eq_left (show (p, j) = (p, x - p) by rw [show j = x - p by omega]),
        PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T, mul_one,
        show j = x - p by omega]
      split_ifs
      · rfl
      · rw [zero_mul]
    · rw [ite_eq_right (show ¬ (p + t, j) = (p, x - p) by rw [Prod.mk.injEq]; omega),
        T0 t t0 (by omega),
        mul_zero, ite_self, zero_mul]
  rw [force, dh_neg, PowerSeries.coeff_mul, dh_sum, Finset.sum_congr rfl term,
    Finset.sum_ite_eq', ite_eq_left (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega))]
  split_ifs
  · rfl
  · rw [neg_zero]

/-- `T[t]` sees no letter above `p`. -/
private theorem dh_T (H : PrincipalSquare h p M c φ V) (ℓ : ℕ+) (hℓ : p < (ℓ : ℕ))
    (hℓN : (ℓ : ℕ) ≤ N) {t : ℕ} (ht : t ≤ c) : dh ℓ (coeff t (V ^ p)) = 0 := by
  have hp := H.pos
  have h3 := H.three_lags
  set q : ℕ+ := ⟨p, hp⟩ with hq
  have e := H.first_derivative ht q le_rfl (show p ≤ N by omega)
  rw [ite_eq_left (show (q : ℕ) = p from rfl)] at e
  have z := H.first_derivative ht ℓ hℓ.le hℓN
  rw [ite_eq_right (by omega)] at z
  have kp : h.diagK p = 1 ∨ h.diagK p = -1 := by
    obtain ⟨P, Z, hP, hZ, hPs, hZs, hPu, hZu⟩ := H.toActiveFirst.exists_caps
    exact (H.toActiveFirst.switch hP hPs hPu).1
  have dk : dh ℓ (h.diagK p) = 0 := by
    rcases kp with k | k <;> rw [k] <;> simp [dh_one, dh_neg]
  have d := congrArg (dh ℓ) e
  rw [dh_comm, z, dh_zero, dh_mul, dk, zero_mul, zero_add] at d
  exact (mul_eq_zero.mp d.symm).resolve_left H.active

private theorem diagK_sign (H : PrincipalSquare h p M c φ V) :
    h.diagK p = 1 ∨ h.diagK p = -1 := by
  obtain ⟨P, Z, hP, hZ, hPs, hZs, hPu, hZu⟩ := H.toActiveFirst.exists_caps
  exact (H.toActiveFirst.switch hP hPs hPu).1

/-- Items opening off the grid are shorter than `p`. -/
private theorem item_short (H : PrincipalSquare h p M c φ V) {t l : ℕ} {D : Diagram}
    (hD : ItemOf F t l D) (hpos : IsPositiveItem (wordX F) (wordY F) t (t + l)) (ht : ¬ p ∣ t) :
    l < p := by
  obtain ⟨D', -, hD', chi_eq, -⟩ := h.lower_match_item H.lower hD hpos
  have Mt : Matched (D := D) (D' := D') h t l := ⟨hD, hD', chi_eq⟩
  rcases lt_trichotomy l p with q | q | q
  · exact q
  · subst q
    exact absurd (H.toActiveFirst.item_width_eq Mt H.grid).2.2 ht
  · exact absurd (H.toActiveFirst.item_width_gt Mt H.grid q).1 ht

/-- The words agree after a switch, up to a position before which no grid point is free. -/
private theorem agree_after (H : PrincipalSquare h p M c φ V) (S : Switch H u W) {b : ℕ}
    (hb : b < 2 * p) (grid : p ≤ b → heightB F (u * p + p - 1) ≠ 1) {j : ℕ}
    (h1 : u * p < j) (h2 : j ≤ u * p + b) :
    wordX G j = wordX F j ∧ wordY G j = wordY F j := by
  have hp := H.pos
  have h2p := H.M_le S.le
  have pa : p ∣ u * p := dvd_mul_left p u
  refine H.toActiveFirst.words_agree (by omega) (by omega) (fun t l D hD hpos tj jl => ?_)
    (fun c1 c2 => ?_)
  · have ta : u * p < t := by
      by_contra q
      have := hpos.above (u * p) (by omega) (by omega)
      have e := S.cut
      unfold heightB at e
      omega
    by_cases dt : p ∣ t
    swap
    · exact (item_short H hD hpos dt).le
    exfalso
    obtain ⟨m, hm⟩ := Nat.dvd_sub dt pa
    have m1 : m = 1 := by
      have : 0 < m := Nat.pos_of_ne_zero fun c0 => by rw [c0, mul_zero] at hm; omega
      have : m < 2 := by
        by_contra q
        have := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
        omega
      omega
    rw [m1, mul_one] at hm
    refine grid (by omega) ?_
    have := hpos.cut
    rwa [show t - 1 = u * p + p - 1 by omega] at this
  · by_contra ne
    have dj := H.grid j (by omega) ne
    obtain ⟨m, hm⟩ := Nat.dvd_sub dj pa
    have m1 : m = 1 := by
      have : 0 < m := Nat.pos_of_ne_zero fun c0 => by rw [c0, mul_zero] at hm; omega
      have : m < 2 := by
        by_contra q
        have := Nat.mul_le_mul_left p (show 2 ≤ m by omega)
        omega
      omega
    rw [m1, mul_one] at hm
    exact grid (by omega) (by rwa [show j - 1 = u * p + p - 1 by omega] at c1)

/-- **The post-switch word**: if `F` has a cut at offset `n < p` from the switch, the response is
`k_a U_D` through `n`. -/
private theorem post_word (H : PrincipalSquare h p M c φ V) (S : Switch H u W)
    (k0 : h.diagK (u * p) ≠ 0) (hn : n < p) (cut : heightB F (u * p + n) = 1) :
    ∃ (D : Diagram) (hD : IsConnectedSkew D), span D = n + 1 ∧
      (∀ k, 1 ≤ k → k ≤ n →
        wordX D k = wordX F (u * p + k) ∧ wordY D k = wordY F (u * p + k)) ∧
      ∀ t ≤ n, h.diagK (u * p) * uA hD t = coeff t W := by
  have hp := H.pos
  have h2p := H.M_le S.le
  have := h.span_left
  obtain ⟨D, hD, Ds, Dw⟩ := exists_post h.left S.cut cut (by omega)
  refine ⟨D, hD, Ds, Dw, fun t ht => ?_⟩
  set k := h.diagK (u * p) with hk
  have agree : ∀ j, u * p < j → j ≤ u * p + n →
      wordX G j = wordX F j ∧ wordY G j = wordY F j := fun j h1 h2 =>
    agree_after H S (b := n) (by omega) (fun q => by omega) h1 h2
  set z : ℕ → HField := fun j => if j ≤ n then k⁻¹ * coeff j W else 0 with hz
  have input : IsInput D z := by
    refine ⟨fun j hj => ?_, ?_, fun j hj hjN => ?_⟩
    · rw [hz]; dsimp only
      split_ifs with q
      swap
      · rfl
      have j0 : 0 < j := Nat.pos_of_ne_zero fun e => hj (by
        rw [e]
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, wordY_zero D⟩)
      have y1 : wordY F (u * p + j) ≠ 1 := fun c => hj (by
        simp only [boundaryY, Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by rw [(Dw j j0 q).2]; exact c⟩)
      rw [value_supp S (by omega) y1 (by
        rw [(agree _ (by omega) (by omega)).2]; exact y1), mul_zero]
    · rw [hz]; dsimp only
      rw [ite_eq_left (Nat.zero_le _), coeff_value_zero S, inv_mul_cancel₀ k0]
    · simp only [boundaryX, Finset.mem_filter, Finset.mem_range] at hj
      have jn : j ≤ n := by omega
      have j0 : 0 < j := Nat.pos_of_ne_zero fun e => by
        rw [e, wordX_zero] at hj; exact zero_ne_one hj.2
      have x1 : wordX F (u * p + j) = 1 := by rw [← (Dw j j0 jn).1]; exact hj.2
      have x2 : wordX G (u * p + j) = 1 := by
        rw [(agree _ (by omega) (by omega)).1]; exact x1
      have e : heat z j = k⁻¹ * heat (fun i => coeff i W) j := by
        unfold heat
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have := Finset.mem_range.mp hi
        rw [hz]; dsimp only
        rw [ite_eq_left (by omega)]
        ring
      rw [e, value_heat S (by omega) x1 x2, force_low H (by omega), mul_zero]
  have := congrFun (eq_uA hD input) t
  rw [hz] at this
  dsimp only at this
  rw [ite_eq_left ht] at this
  rw [← this, mul_inv_cancel_left₀ k0]

/-- **The crossing item**: an item opening at offset `r ≤ c` and closing at offset at least `p`
closes at `p`, and `χ_C k_a u ∂_p T[r] = -(k_p + k_a)`. -/
private theorem crossing (H : PrincipalSquare h p M c φ V) (S : Switch H u W)
    (k0 : h.diagK (u * p) ≠ 0) (ka : h.diagK (u * p) = 1 ∨ h.diagK (u * p) = -1) {r l : ℕ}
    {E : Diagram} (hE : ItemOf F (u * p + r) l E)
    (hpos : IsPositiveItem (wordX F) (wordY F) (u * p + r) (u * p + r + l)) (hr : 0 < r)
    (hrc : r ≤ c) (hb : p ≤ r + l) (T0 : ∀ t, 0 < t → t < r → coeff t (V ^ p) = 0) :
    r + l = p ∧ ∀ q : ℕ+, (q : ℕ) = p →
      chi hE.connected * (h.diagK (u * p) * u * dh q (coeff r (V ^ p)))
        = -(h.diagK p + h.diagK (u * p)) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have h2p := H.M_le S.le
  have h3 := H.three_lags
  have pa : p ∣ u * p := dvd_mul_left p u
  have lp : l < p := item_short H hE hpos (fun c0 => by
    have := Nat.le_of_dvd hr ((Nat.dvd_add_right pa).mp c0)
    omega)
  have gridcut : heightB F (u * p + p - 1) ≠ 1 := by
    intro e
    have := hpos.above (u * p + p - 1) (by omega) (by omega)
    unfold heightB at e
    omega
  have agree : ∀ j, u * p < j → j ≤ u * p + (r + l) →
      wordX G j = wordX F j ∧ wordY G j = wordY F j := fun j h1 h2 =>
    agree_after H S (b := r + l) (by omega) (fun _ => gridcut) h1 h2
  set b : ℕ+ := ⟨r + l, by omega⟩ with hbdef
  have bv : (b : ℕ) = r + l := rfl
  have bN : (b : ℕ) ≤ N := by omega
  set k := h.diagK (u * p) with hk
  have dk : dh b k = 0 := by
    rcases ka with e | e <;> rw [e] <;> simp [dh_one, dh_neg]
  have dkp : dh b (h.diagK p) = 0 := by
    rcases diagK_sign H with e | e <;> rw [e] <;> simp [dh_one, dh_neg]
  -- the response below offset `r`
  have small : ∀ t ≤ r, coeff t ((V ^ p) ^ u - 1 - u • (V ^ p - 1)) = 0 := by
    intro t ht
    have d : (X : PowerSeries HField) ^ r ∣ V ^ p - 1 := by
      refine PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_
      rcases Nat.eq_zero_or_pos i with rfl | i0
      · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
          PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
      · rw [map_sub, T0 i i0 hi, PowerSeries.coeff_one, ite_eq_right i0.ne', sub_zero]
    obtain ⟨g, hg⟩ := d
    have e : V ^ p = 1 + X ^ r * g := by rw [← hg]; ring
    have sq : ∀ m : ℕ, (X : PowerSeries HField) ^ (r + r)
        ∣ (V ^ p) ^ m - 1 - m • (V ^ p - 1) := by
      intro m
      induction m with
      | zero => rw [pow_zero, sub_self, zero_smul, sub_zero]; exact dvd_zero _
      | succ m ih =>
        have step : (V ^ p) ^ (m + 1) - 1 - (m + 1) • (V ^ p - 1)
            = ((V ^ p) ^ m - 1 - m • (V ^ p - 1)) * V ^ p
              + m • (X ^ (r + r) * g ^ 2) := by
          rw [pow_succ, succ_nsmul, pow_add]
          simp only [nsmul_eq_mul]
          rw [e]
          ring
        rw [step]
        exact dvd_add (ih.mul_right _) (by
          rw [nsmul_eq_mul]; exact (dvd_mul_right _ _).mul_left _)
    exact PowerSeries.X_pow_dvd_iff.mp (sq u) t (by omega)
  have Tu : ∀ t, t ≤ r → 0 < t → coeff t ((V ^ p) ^ u) = u * coeff t (V ^ p) := by
    intro t ht t0
    have := small t ht
    rw [map_sub, map_sub, PowerSeries.coeff_one, ite_eq_right t0.ne', sub_zero, map_nsmul,
      map_sub, PowerSeries.coeff_one, ite_eq_right t0.ne', sub_zero, nsmul_eq_mul,
      sub_eq_zero] at this
    exact this
  have Tu0 : coeff 0 ((V ^ p) ^ u) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, H.constantCoeff_T, one_pow]
  have U0 : coeff 0 (uS h.left) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  have prod : ∀ t ≤ r, 0 < t → coeff t (uS h.left * (V ^ p) ^ u)
      = coeff t (uS h.left) + (if t = r then u * coeff r (V ^ p) else 0) := by
    intro t ht t0
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ, Nat.sub_self, Tu0, mul_one, add_comm]
    congr 1
    rw [Finset.sum_eq_single 0]
    · rw [U0, one_mul, Nat.sub_zero, Tu t ht t0]
      split_ifs with q
      · rw [q]
      · rw [T0 t t0 (by omega), mul_zero]
    · intro i hi i0
      have := Finset.mem_range.mp hi
      rw [Tu (t - i) (by omega) (by omega), T0 (t - i) (by omega) (by omega), mul_zero, mul_zero]
    · exact fun c0 => absurd (Finset.mem_range.mpr t0) c0
  have wlow : ∀ t < r, dh b (coeff t W) = 0 := by
    intro t ht
    rw [coeff_value S (by omega), dh_mul, dk, zero_mul, zero_add]
    rcases Nat.eq_zero_or_pos t with rfl | t0
    · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, U0, Tu0, mul_one, dh_one, mul_zero]
    · rw [prod t ht.le t0, ite_eq_right (by omega), add_zero,
        (dh_low H b (by omega) (show t < p by omega)).1, mul_zero]
  have dforce : ∀ x, x < r + l → dh b (force h x) = 0 := by
    intro x hx
    rcases Nat.lt_or_ge x p with q | q
    · rw [force_low H q, dh_zero]
    · rw [dh_force H b (by omega) bN q (by omega) (by omega)
        (fun t t0 ht => T0 t t0 (by omega)), ite_eq_right (by omega)]
  have dforceb : dh b (force h (r + l)) = if r + l = p then -h.diagK p else 0 := by
    rw [dh_force H b (by omega) bN hb (by omega) (by omega) (fun t t0 ht => T0 t t0 (by omega)),
      bv]
    split_ifs with q
    · rw [show r + l - p = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_inv, uS, PowerSeries.constantCoeff_mk, uA_zero, inv_one, mul_one]
    · rfl
  -- the corner
  set xx : ℕ → HField := fun y => coeff (r + y) W with hxx
  set GG : ℕ → HField := fun y => force h (r + y)
    - ∑ j ∈ Finset.range r, hK (r + y - j) * coeff j W with hGG
  have mX : ∀ y ∈ boundaryX E, 1 ≤ y ∧ y ≤ l ∧ wordX F (u * p + r + y) = 1 := by
    intro y hy
    simp only [boundaryX, Finset.mem_filter, Finset.mem_range, hE.span_eq] at hy
    have y0 : 1 ≤ y := Nat.pos_of_ne_zero fun e => by
      rw [e, wordX_zero] at hy; exact zero_ne_one hy.2
    exact ⟨y0, by omega, by rw [← hE.wordX_eq y (by omega)]; exact hy.2⟩
  have tests : ∀ y ∈ boundaryX E, heat xx y = GG y := by
    intro y hy
    obtain ⟨y0, yl, x1⟩ := mX y hy
    have x2 : wordX G (u * p + r + y) = 1 := by
      rw [(agree _ (by omega) (by omega)).1]; exact x1
    have pos := h.span_left ▸ hE.lt_span
    have e := value_heat S (t := r + y) (by omega) (by rwa [← add_assoc]) (by rwa [← add_assoc])
    rw [heat, show r + y + 1 = r + (y + 1) by omega, Finset.sum_range_add] at e
    rw [hGG]
    dsimp only
    rw [← e, add_sub_cancel_left, heat]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hxx, show r + y - (r + j) = y - j by omega]
  have supp : ∀ y ≤ l, y ∉ boundaryY E → xx y = 0 := by
    intro y yl hy
    have y0 : 1 ≤ y := Nat.pos_of_ne_zero fun e => hy (by
      rw [e]
      simp only [boundaryY, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, wordY_zero E⟩)
    have y1 : wordY F (u * p + r + y) ≠ 1 := fun c0 => hy (by
      simp only [boundaryY, Finset.mem_filter, Finset.mem_range, hE.span_eq]
      exact ⟨by omega, by rw [hE.wordY_eq y yl]; exact c0⟩)
    have y2 : wordY G (u * p + r + y) ≠ 1 := by
      rw [(agree _ (by omega) (by omega)).2]; exact y1
    have pos := h.span_left ▸ hE.lt_span
    exact value_supp S (t := r + y) (by omega) (by rwa [← add_assoc]) (by rwa [← add_assoc])
  have indep : ∀ y ∈ boundaryX E, y ≠ l → dh b (GG y) = 0 := by
    intro y hy yl
    obtain ⟨y0, yl', -⟩ := mX y hy
    rw [hGG]
    dsimp only
    rw [sub_eq_add_neg, dh_add, dh_neg, dforce (r + y) (by omega), dh_sum, Finset.sum_eq_zero,
      neg_zero, add_zero]
    intro j hj
    have := Finset.mem_range.mp hj
    rw [dh_mul, dh_hK, ite_eq_right (by omega), zero_mul, zero_add, wlow j this, mul_zero]
  have main := corner hE.connected hE.span_eq b (by omega) xx GG supp tests indep
  have lhs : dh b (GG l) = (if r + l = p then -h.diagK p else 0) - k := by
    rw [hGG]
    dsimp only
    rw [sub_eq_add_neg, dh_add, dh_neg, dforceb, dh_sum, Finset.sum_eq_single 0, ← sub_eq_add_neg]
    · rw [dh_mul, dh_hK, ite_eq_left (show r + l - 0 = (b : ℕ) from bv.symm), one_mul, wlow 0
        hr, mul_zero, add_zero,
        coeff_value_zero S]
    · intro j hj j0
      have := Finset.mem_range.mp hj
      rw [dh_mul, dh_hK, ite_eq_right (by omega), zero_mul, zero_add, wlow j this, mul_zero]
    · exact fun c0 => absurd (Finset.mem_range.mpr hr) c0
  have rhs : dh b (xx 0) = k * (u * dh b (coeff r (V ^ p))) := by
    rw [hxx]
    dsimp only
    rw [Nat.add_zero, coeff_value S hrc, dh_mul, dk, zero_mul, zero_add, prod r le_rfl hr,
      ite_eq_left rfl, dh_add, (dh_low H b (by omega) (show r < p by omega)).1, zero_add, dh_mul]
    have : dh b (u : HField) = 0 := by
      have := dh_algebraMap b (u : Lambda)
      simpa using this
    rw [this, zero_mul, zero_add]
  rw [lhs, rhs] at main
  have rp : r + l = p := by
    by_contra q
    rw [ite_eq_right q, dh_T H b (by omega) bN hrc, mul_zero, mul_zero, mul_zero, zero_sub,
      neg_eq_zero] at main
    exact k0 main
  refine ⟨rp, fun q hq => ?_⟩
  have e : q = b := PNat.eq (by rw [hq, bv, rp])
  rw [e, mul_assoc, ← main, ite_eq_left rp]
  ring

/-- At a switch with `k_a + k_p ≠ 0`, either the post-switch word reaches offset `s` before `p`,
or an item opens at offset `s` and closes at `p`. -/
private theorem alternative (H : PrincipalSquare h p M c φ V) (S : Switch H u W)
    (k0 : h.diagK (u * p) ≠ 0) (ka : h.diagK (u * p) = 1 ∨ h.diagK (u * p) = -1)
    (sum : h.diagK p + h.diagK (u * p) ≠ 0) (hs0 : 0 < s) (hsc : s ≤ c)
    (T0 : ∀ t, 0 < t → t < s → coeff t (V ^ p) = 0) :
    (∃ n, s ≤ n ∧ n < p ∧ heightB F (u * p + n) = 1) ∨
      ∃ (l : ℕ) (E : Diagram) (hE : IsConnectedSkew E), l = p - s ∧ span E = l ∧
        ∀ q : ℕ+, (q : ℕ) = p → chi hE * (h.diagK (u * p) * u * dh q (coeff s (V ^ p)))
          = -(h.diagK p + h.diagK (u * p)) := by
  have hp := H.pos
  have hcp := H.lt_lag
  have h2p := H.M_le S.le
  have := h.span_left
  by_cases closed : ∃ n, s ≤ n ∧ n < p ∧ heightB F (u * p + n) = 1
  · exact Or.inl closed
  refine Or.inr ?_
  push Not at closed
  obtain ⟨t, l, E, hE, hpos, t1, t2⟩ := exists_item_cover h.left (m := u * p + s) (by omega)
    (closed s le_rfl (by omega))
  have ta : u * p < t := by
    by_contra q
    have := hpos.above (u * p) (by omega) (by omega)
    have e := S.cut
    unfold heightB at e
    omega
  obtain ⟨r, rfl⟩ : ∃ r, t = u * p + r := ⟨t - u * p, by omega⟩
  have rl : p ≤ r + l := by
    by_contra q
    refine closed (r + l) (by omega) (by omega) ?_
    have := hpos.ret
    rwa [add_assoc] at this
  obtain ⟨rp, eq⟩ := crossing H S k0 ka hE hpos (by omega) (by omega) rl
    (fun i i0 ir => T0 i i0 (by omega))
  have rs : r = s := by
    by_contra q
    set qq : ℕ+ := ⟨p, hp⟩ with hqq
    have e := eq qq rfl
    rw [T0 r (by omega) (by omega), dh_zero, mul_zero, mul_zero, eq_comm, neg_eq_zero] at e
    exact sum e
  subst rs
  exact ⟨l, E, hE.connected, by omega, hE.span_eq, eq⟩

/-- **`T = 1` through `c`**, unless the only diagonal entries are at `p` and `N - p`. -/
private theorem T_eq_one (H : PrincipalSquare h p M c φ V)
    (other : ¬ ∀ a ≤ N, h.diagK a ≠ 0 → a = p ∨ a = N - p) :
    ∀ s, 0 < s → s ≤ c → coeff s (V ^ p) = 0 := by
  have hp := H.pos
  have hcp := H.lt_lag
  have h3 := H.three_lags
  have hM := H.three_le
  have := h.span_left
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
  intro hs0 hsc
  have T0 : ∀ t, 0 < t → t < s → coeff t (V ^ p) = 0 := fun t t0 ts => ih t ts t0 (by omega)
  set q : ℕ+ := ⟨p, hp⟩ with hq
  have qv : (q : ℕ) = p := rfl
  have kp := diagK_sign H
  have kp0 : h.diagK p ≠ 0 := H.active
  have two : h.diagK p + h.diagK p ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero kp0
  obtain ⟨-, -, -, -, c1, c2, c3, -⟩ := H.toActiveFirst.lag
  obtain ⟨W1, S1⟩ := H.exists_switch (u := 1) le_rfl (by omega)
    (by rw [one_mul]; exact c1.2) (by rw [one_mul]; exact c2.2) (by rw [one_mul]; exact c3.2)
  have k1 : h.diagK (1 * p) = h.diagK p := by rw [one_mul]
  obtain ⟨P, Z, hP, hZ, hPs, hZs, hPu, hZu⟩ := H.toActiveFirst.exists_caps
  have sP : s < span P := by omega
  -- the post-switch word as a first coefficient
  have source : ∀ {u : ℕ} {W : PowerSeries HField}, Switch H u W → h.diagK (u * p) ≠ 0 →
      (∃ n, s ≤ n ∧ n < p ∧ heightB F (u * p + n) = 1) →
      (∃ (D : Diagram) (hD : IsConnectedSkew D), s < span D ∧ (∀ t < s, uA hP t = uA hD t) ∧
        uA hD s - uA hP s = u * coeff s (V ^ p)) ∧ (u : HField) * dh q (coeff s (V ^ p)) = 0 := by
    rintro u W S k0 ⟨n, sn, np, cut⟩
    obtain ⟨D, hD, Ds, -, Du⟩ := post_word H S k0 np cut
    have val : ∀ t ≤ s, uA hD t = coeff t (uS h.left * (V ^ p) ^ u) := by
      intro t ht
      have e := Du t (by omega)
      rw [coeff_value S (by omega)] at e
      exact mul_left_cancel₀ k0 e
    have Tu : ∀ t ≤ s, coeff t (uS h.left * (V ^ p) ^ u)
        = coeff t (uS h.left) + if t = s then u * coeff s (V ^ p) else 0 := by
      intro t ht
      have d : (X : PowerSeries HField) ^ s ∣ V ^ p - 1 := by
        refine PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
            PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
        · rw [map_sub, T0 i i0 hi, PowerSeries.coeff_one, ite_eq_right i0.ne', sub_zero]
      obtain ⟨g, hg⟩ := d
      have e : V ^ p = 1 + X ^ s * g := by rw [← hg]; ring
      have sq : ∀ m : ℕ, (X : PowerSeries HField) ^ (s + s)
          ∣ (V ^ p) ^ m - 1 - m • (V ^ p - 1) := by
        intro m
        induction m with
        | zero => rw [pow_zero, sub_self, zero_smul, sub_zero]; exact dvd_zero _
        | succ m ih =>
          have step : (V ^ p) ^ (m + 1) - 1 - (m + 1) • (V ^ p - 1)
              = ((V ^ p) ^ m - 1 - m • (V ^ p - 1)) * V ^ p + m • (X ^ (s + s) * g ^ 2) := by
            rw [pow_succ, succ_nsmul, pow_add]
            simp only [nsmul_eq_mul]
            rw [e]
            ring
          rw [step]
          exact dvd_add (ih.mul_right _) (by
            rw [nsmul_eq_mul]; exact (dvd_mul_right _ _).mul_left _)
      have diff : (X : PowerSeries HField) ^ (s + s)
          ∣ uS h.left * (V ^ p) ^ u - (uS h.left + u • (uS h.left * (V ^ p - 1))) := by
        have : uS h.left * (V ^ p) ^ u - (uS h.left + u • (uS h.left * (V ^ p - 1)))
            = uS h.left * ((V ^ p) ^ u - 1 - u • (V ^ p - 1)) := by
          simp only [nsmul_eq_mul]; ring
        rw [this]
        exact (sq u).mul_left _
      have z := PowerSeries.X_pow_dvd_iff.mp diff t (by omega)
      rw [map_sub, sub_eq_zero] at z
      rw [z, map_add, map_nsmul, nsmul_eq_mul]
      congr 1
      have U0 : coeff 0 (uS h.left) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
      have tl : coeff t (uS h.left * (V ^ p - 1)) = if t = s then coeff s (V ^ p) else 0 := by
        rw [hg, mul_left_comm, PowerSeries.coeff_X_pow_mul']
        split_ifs with a1 a2 a2
        · rw [a2, Nat.sub_self]
          have gs : coeff 0 g = coeff s (V ^ p) := by
            rw [e, map_add, PowerSeries.coeff_one, ite_eq_right hs0.ne', zero_add,
              PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
          rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
            ← PowerSeries.coeff_zero_eq_constantCoeff_apply, U0, one_mul, gs]
        · omega
        · omega
        · rfl
      rw [tl, mul_ite, mul_zero]
    have low : ∀ t < s, uA hP t = uA hD t := by
      intro t ht
      rw [val t ht.le, Tu t ht.le, ite_eq_right (by omega), add_zero, uS, PowerSeries.coeff_mk,
        hPu t (by omega)]
    have top : uA hD s - uA hP s = u * coeff s (V ^ p) := by
      rw [val s le_rfl, Tu s le_rfl, ite_eq_left rfl, uS, PowerSeries.coeff_mk, hPu s (by omega),
        add_sub_cancel_left]
    refine ⟨⟨D, hD, by omega, low, top⟩, ?_⟩
    have d1 : dh q (uA hD s) = 0 := dh_uA hD (by rw [qv]; omega) s
    have d2 : dh q (uA hP s) = 0 := dh_uA hP (by rw [qv]; omega) s
    have d := congrArg (dh q) top
    have du : dh q (u : HField) = 0 := by
      have := dh_algebraMap q (u : Lambda)
      simpa using this
    rw [sub_eq_add_neg, dh_add, dh_neg, d1, d2, neg_zero, add_zero, dh_mul, du, zero_mul,
      zero_add] at d
    exact d.symm
  have alt1 := alternative H S1 (by rwa [k1]) (by rwa [k1]) (by rwa [k1]) hs0 hsc T0
  by_cases wide : ∃ t l, ∃ D : Diagram, ItemOf F t l D ∧
      IsPositiveItem (wordX F) (wordY F) t (t + l) ∧ p ≤ l
  · -- a long item supplies a second power
    obtain ⟨t, l, D, hD, hpos, pl⟩ := wide
    obtain ⟨D', -, hD', chi_eq, -⟩ := h.lower_match_item H.lower hD hpos
    have Mt : Matched (D := D) (D' := D') h t l := ⟨hD, hD', chi_eq⟩
    obtain ⟨j, j2, tj, nu⟩ := H.nu_eq_pow Mt hpos pl
    have val : ∀ i ≤ c, uA hD.connected i = coeff i (uS h.left * (V ^ p) ^ j) := by
      intro i hi
      have e : uS hD.connected = (hD.nu h.left) * uS h.left := by
        rw [ItemOf.nu, mul_assoc, PowerSeries.inv_mul_cancel _ (by
          rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero), mul_one]
      have ag : Agree c (hD.nu h.left) ((V ^ p) ^ j) := fun k hk => nu k hk
      have := (ag.mul (show Agree c (uS h.left) (uS h.left) from fun _ _ => rfl)) i hi
      rw [← e, mul_comm] at this
      rw [← this, uS, PowerSeries.coeff_mk]
    have d0 : dh q (uA hD.connected s) = 0 := by
      rcases pl.eq_or_lt with e | e
      · exact dh_uA hD.connected (by rw [hD.span_eq, qv]; omega) s
      obtain ⟨-, pdl, two_l⟩ := H.toActiveFirst.item_width_gt Mt H.grid e
      have l3 : 3 * p ≤ l := by
        obtain ⟨m, rfl⟩ := pdl
        have : 2 < m := Nat.lt_of_mul_lt_mul_left (a := p) (by rw [mul_comm p 2]; exact two_l)
        rw [mul_comm]; exact Nat.mul_le_mul_left p this
      have act : ActiveFirst Mt.coequal p := by
        refine ⟨Mt.lower_intrinsic H.lower, hp, fun i hi => ?_, ?_⟩
        · rcases Nat.eq_zero_or_pos i with rfl | i0
          · unfold Coequal.diagK
            rw [ent_of_lt _ (Nat.succ_pos l) (by omega)]
            exact Mt.coequal.xM_zero_row _
          rw [← Mt.lower_diag H.lower i0 (by omega)]
          by_contra ne
          have lt := Mt.lt_top
          have := H.grid (t + i) (by omega) ne
          have pt : p ∣ t := tj ▸ dvd_mul_left p j
          have := Nat.le_of_dvd i0 ((Nat.dvd_add_right pt).mp this)
          omega
        · have := (H.intrinsic_row Mt l3 (Nat.zero_le c)).2
          rw [Nat.add_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
            mul_one] at this
          unfold Coequal.diagK
          rw [this]
          exact kp0
      have cut := act.lag.2.2.2.2.1
      obtain ⟨Q, hQ, Qs, -, Qu⟩ := exists_prefix hD.connected cut
      rw [← Qu s (by omega)]
      exact dh_uA hQ (by rw [qv]; omega) s
    have low : ∀ i < s, uA hP i = uA hD.connected i := by
      intro i hi
      rw [val i (by omega), hPu i (by omega)]
      have : coeff i (uS h.left * (V ^ p) ^ j) = coeff i (uS h.left) := by
        have ag : Agree i ((V ^ p) ^ j) 1 := by
          have : Agree i (V ^ p) 1 := fun k hk => by
            rcases Nat.eq_zero_or_pos k with rfl | k0
            · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
                PowerSeries.coeff_one, ite_eq_left rfl]
            · rw [T0 k k0 (by omega), PowerSeries.coeff_one, ite_eq_right k0.ne']
          clear val
          induction j with
          | zero => rw [pow_zero]; exact fun _ _ => rfl
          | succ j ih =>
            rw [pow_succ]
            rcases Nat.eq_zero_or_pos j with rfl | j0
            · rw [pow_zero, one_mul]; exact this
            have all : ∀ m : ℕ, Agree i ((V ^ p) ^ m) 1 := by
              intro m
              induction m with
              | zero => rw [pow_zero]; exact fun _ _ => rfl
              | succ m ihm =>
                rw [pow_succ]
                simpa using ihm.mul this
            simpa using (all j).mul this
        have := (show Agree i (uS h.left) (uS h.left) from fun _ _ => rfl).mul ag
        simpa using this i le_rfl
      rw [this, uS, PowerSeries.coeff_mk]
    have top : uA hD.connected s - uA hP s = j * coeff s (V ^ p) := by
      rw [val s hsc, hPu s (by omega)]
      have d : (X : PowerSeries HField) ^ s ∣ V ^ p - 1 := by
        refine PowerSeries.X_pow_dvd_iff.mpr fun i hi => ?_
        rcases Nat.eq_zero_or_pos i with rfl | i0
        · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
            PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
        · rw [map_sub, T0 i i0 hi, PowerSeries.coeff_one, ite_eq_right i0.ne', sub_zero]
      obtain ⟨g, hg⟩ := d
      have e : V ^ p = 1 + X ^ s * g := by rw [← hg]; ring
      have sq : ∀ m : ℕ, (X : PowerSeries HField) ^ (s + s)
          ∣ (V ^ p) ^ m - 1 - m • (V ^ p - 1) := by
        intro m
        induction m with
        | zero => rw [pow_zero, sub_self, zero_smul, sub_zero]; exact dvd_zero _
        | succ m ih =>
          have step : (V ^ p) ^ (m + 1) - 1 - (m + 1) • (V ^ p - 1)
              = ((V ^ p) ^ m - 1 - m • (V ^ p - 1)) * V ^ p + m • (X ^ (s + s) * g ^ 2) := by
            rw [pow_succ, succ_nsmul, pow_add]
            simp only [nsmul_eq_mul]
            rw [e]
            ring
          rw [step]
          exact dvd_add (ih.mul_right _) (by
            rw [nsmul_eq_mul]; exact (dvd_mul_right _ _).mul_left _)
      have diff : (X : PowerSeries HField) ^ (s + s)
          ∣ uS h.left * (V ^ p) ^ j - (uS h.left + j • (uS h.left * (V ^ p - 1))) := by
        have : uS h.left * (V ^ p) ^ j - (uS h.left + j • (uS h.left * (V ^ p - 1)))
            = uS h.left * ((V ^ p) ^ j - 1 - j • (V ^ p - 1)) := by
          simp only [nsmul_eq_mul]; ring
        rw [this]
        exact (sq j).mul_left _
      have z := PowerSeries.X_pow_dvd_iff.mp diff s (by omega)
      rw [map_sub, sub_eq_zero] at z
      rw [z, map_add, map_nsmul, nsmul_eq_mul, uS, PowerSeries.coeff_mk, add_sub_cancel_left]
      congr 1
      have gs : coeff 0 g = coeff s (V ^ p) := by
        rw [e, map_add, PowerSeries.coeff_one, ite_eq_right hs0.ne', zero_add,
          PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
      rw [hg, mul_left_comm, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk, uA_zero, one_mul,
        gs]
    rcases alt1 with cl | ⟨l1, E1, hE1, -, -, eq⟩
    · obtain ⟨⟨D1, hD1, sD1, low1, top1⟩, -⟩ := source S1 (by rwa [k1]) cl
      rw [Nat.cast_one, one_mul] at top1
      refine coeff_of_ratio hP hD1 hP hD.connected sP sD1 sP (by rw [hD.span_eq]; omega) low1 low
        j2 top1 top
    · have e := eq q qv
      have dj : dh q (j : HField) = 0 := by
        have := dh_algebraMap q (j : Lambda)
        simpa using this
      have d := congrArg (dh q) top
      rw [sub_eq_add_neg, dh_add, dh_neg, d0, dh_uA hP (by rw [qv]; omega), neg_zero, add_zero,
        dh_mul, dj, zero_mul, zero_add, eq_comm, mul_eq_zero] at d
      have dT := d.resolve_left (Nat.cast_ne_zero.mpr (by omega))
      rw [dT, mul_zero, mul_zero, eq_comm, neg_eq_zero, k1] at e
      exact absurd e two
  · -- a second scalar switch
    have short : ∀ t l, ∀ D : Diagram, ItemOf F t l D →
        IsPositiveItem (wordX F) (wordY F) t (t + l) → l < p := fun t l D hD hpos =>
      not_le.mp fun c0 => wide ⟨t, l, D, hD, hpos, c0⟩
    push Not at other
    obtain ⟨a, aN, ka0, a1, a2⟩ := other
    have pa : p ∣ a := H.grid a aN ka0
    have a0 : a ≠ 0 := fun e => ka0 (by
      rw [e]; unfold Coequal.diagK
      rw [ent_of_lt _ (Nat.succ_pos N) (by omega)]
      exact h.xM_zero_row _)
    have aN' : a ≠ N := fun e => ka0 (by
      rw [e]; unfold Coequal.diagK
      rw [ent_of_lt _ (by omega) (by omega)]
      simp only [Nat.sub_self]
      exact h.xM_zero_col _)
    obtain ⟨u, ua⟩ := pa
    rw [mul_comm] at ua
    have u1 : 1 ≤ u := Nat.pos_of_ne_zero fun c0 => a0 (by rw [ua, c0, zero_mul])
    have uM : u + 2 ≤ M := by
      have e0 : u * p ≤ M * p := by rw [← ua, ← H.span_eq]; exact aN
      have le := Nat.le_of_mul_le_mul_right e0 hp
      have n1 : u ≠ M := fun c0 => aN' (by rw [ua, c0, ← H.span_eq])
      have n2 : u + 1 ≠ M := fun c0 => a2 (by
        rw [H.span_eq, ua, ← c0, add_one_mul, Nat.add_sub_cancel])
      omega
    have cuts : heightB F (a - 1) = 1 ∧ heightB F a = 1 := by
      by_contra c0
      obtain ⟨m, hm, ncut⟩ : ∃ m, (m = a - 1 ∨ m = a) ∧ heightB F m ≠ 1 := by
        by_cases e1 : heightB F (a - 1) = 1
        · exact ⟨a, Or.inr rfl, fun e2 => c0 ⟨e1, e2⟩⟩
        · exact ⟨a - 1, Or.inl rfl, e1⟩
      obtain ⟨t, l, D, hD, hpos, t1, t2⟩ :=
        exists_item_cover h.left (m := m) (by omega) ncut
      exact ka0 (H.toActiveFirst.item_diag_zero hD hpos (short t l D hD hpos) (by omega)
        (by omega))
    have u2 : u ≠ 1 := fun c0 => a1 (by rw [ua, c0, one_mul])
    have h2p := H.M_le uM
    have aN2 : a < N := by omega
    have cutsG : heightB G (a - 1) = 1 ∧ heightB G a = 1 :=
      ⟨(ActiveFirst.cut_iff H.lower (by omega)).mp cuts.1,
        (ActiveFirst.cut_iff H.lower aN2).mp cuts.2⟩
    subst ua
    obtain ⟨W, S⟩ := H.exists_switch u1 uM cuts.1 cuts.2 cutsG.1
    have sign : h.diagK (u * p) = 1 ∨ h.diagK (u * p) = -1 := by
      refine ActiveFirst.diag_of_letters_ne H.lower (by omega) aN2 cuts.1 cuts.2 fun same => ?_
      refine ka0 ?_
      rw [← coeff_value_zero S]
      have bin := (closedWord_wordX_wordY h.left).binary (u * p) (by omega) (by omega)
      have step : wordY F (u * p) = wordX F (u * p) := by
        have h1 := wordHeight_succ (wordX F) (wordY F) (u * p - 1)
        rw [show u * p - 1 + 1 = u * p by omega] at h1
        have e1 : wordHeight (wordX F) (wordY F) (u * p - 1) = 1 := cuts.1
        have e2 : wordHeight (wordX F) (wordY F) (u * p) = 1 := cuts.2
        omega
      rcases bin.1 with x | x
      · have y1 : wordY F (u * p + 0) ≠ 1 := by
          rw [Nat.add_zero, step, x]; exact zero_ne_one
        exact value_supp S (by omega) y1 (by rw [Nat.add_zero] at y1 ⊢; rw [same.2]; exact y1)
      · have e := value_heat S (t := 0) (by omega) (by rwa [Nat.add_zero])
          (by rw [Nat.add_zero, same.1]; exact x)
        rw [force_low H hp, heat, Finset.sum_range_one, Nat.sub_zero,
          show hK 0 = 1 by rw [hK, hPos_zero, map_one], one_mul] at e
        exact e
    -- take the switch whose entry is `k_p`
    obtain ⟨u', W', S', u2', k'⟩ : ∃ u' W', Switch H u' W' ∧ 2 ≤ u' ∧
        h.diagK (u' * p) = h.diagK p := by
      rcases eq_or_ne (h.diagK (u * p)) (h.diagK p) with e | e
      · exact ⟨u, W, S, by omega, e⟩
      have neg : h.diagK (u * p) = -h.diagK p := by
        rcases sign with s1 | s1 <;> rcases kp with s2 | s2 <;> rw [s1, s2] at e ⊢ <;>
          first
          | exact absurd rfl e
          | rw [neg_neg]
      have turned : (M - u) * p = N - u * p := by rw [Nat.sub_mul, ← H.span_eq]
      have kturn : h.diagK ((M - u) * p) = h.diagK p := by
        rw [turned]
        have : h.diagK (N - u * p) = -h.diagK (u * p) := by
          unfold Coequal.diagK
          rw [show N - (N - u * p) = u * p by omega, h.ent_skew]
        rw [this, neg, neg_neg]
      have u3 : u + 2 ≤ M := uM
      have m2 : 2 ≤ M - u := by
        have : u ≤ M - 2 := by omega
        omega
      have mM : M - u + 2 ≤ M := by omega
      have h2p' := H.M_le mM
      have lt : (M - u) * p < N := by omega
      have c0 : (M - u) * p ≠ 0 := Nat.mul_ne_zero (by omega) hp.ne'
      have ne : h.diagK ((M - u) * p) ≠ 0 := by rw [kturn]; exact kp0
      have cuts' : heightB F ((M - u) * p - 1) = 1 ∧ heightB F ((M - u) * p) = 1 := by
        by_contra cc
        obtain ⟨m, hm, ncut⟩ : ∃ m, (m = (M - u) * p - 1 ∨ m = (M - u) * p) ∧
            heightB F m ≠ 1 := by
          by_cases e1 : heightB F ((M - u) * p - 1) = 1
          · exact ⟨_, Or.inr rfl, fun e2 => cc ⟨e1, e2⟩⟩
          · exact ⟨_, Or.inl rfl, e1⟩
        obtain ⟨t, l, D, hD, hpos, t1, t2⟩ :=
          exists_item_cover h.left (m := m) (by omega) ncut
        exact ne (H.toActiveFirst.item_diag_zero hD hpos (short t l D hD hpos) (by omega)
          (by omega))
      obtain ⟨W', S'⟩ := H.exists_switch (by omega) mM cuts'.1 cuts'.2
        ((ActiveFirst.cut_iff H.lower (by omega)).mp cuts'.1)
      exact ⟨M - u, W', S', m2, kturn⟩
    have alt2 := alternative H S' (by rw [k']; exact kp0) (by rw [k']; exact kp)
      (by rw [k']; exact two) hs0 hsc T0
    have uc : (u' : HField) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rcases alt1 with cl1 | ⟨l1, E1, hE1, el1, es1, eq1⟩ <;>
      rcases alt2 with cl2 | ⟨l2, E2, hE2, el2, es2, eq2⟩
    · obtain ⟨⟨D1, hD1, sD1, low1, top1⟩, -⟩ := source S1 (by rwa [k1]) cl1
      obtain ⟨⟨D2, hD2, sD2, low2, top2⟩, -⟩ := source S' (by rw [k']; exact kp0) cl2
      rw [Nat.cast_one, one_mul] at top1
      exact coeff_of_ratio hP hD1 hP hD2 sP sD1 sP sD2 low1 low2 u2' top1 top2
    · have d0 := (source S1 (by rwa [k1]) cl1).2
      rw [Nat.cast_one, one_mul] at d0
      have e := eq2 q qv
      rw [d0, mul_zero, mul_zero, eq_comm, neg_eq_zero, k'] at e
      exact absurd e two
    · have d0 := (mul_eq_zero.mp (source S' (by rw [k']; exact kp0) cl2).2).resolve_left uc
      have e := eq1 q qv
      rw [d0, mul_zero, mul_zero, eq_comm, neg_eq_zero, k1] at e
      exact absurd e two
    · have e1 := eq1 q qv
      have e2 := eq2 q qv
      rw [k1, Nat.cast_one, mul_one] at e1
      rw [k'] at e2
      set d := dh q (coeff s (V ^ p)) with hd
      have r1 : chi hE1 * d = -2 := by
        have : h.diagK p * (chi hE1 * d) = h.diagK p * (-2) := by linear_combination e1
        exact mul_left_cancel₀ kp0 this
      have r2 : (u' : HField) * chi hE2 * d = -2 := by
        have : h.diagK p * ((u' : HField) * chi hE2 * d) = h.diagK p * (-2) := by
          linear_combination e2
        exact mul_left_cancel₀ kp0 this
      have d0 : d ≠ 0 := fun c0 => by
        rw [c0, mul_zero, eq_comm, neg_eq_zero] at r1
        exact two_ne_zero r1
      have eqchi : chi hE1 = (u' : HField) * chi hE2 :=
        mul_right_cancel₀ d0 (r1.trans r2.symm)
      set z : ℕ+ := ⟨p - s, by omega⟩ with hz
      have zv : (z : ℕ) = p - s := rfl
      have du : dh z (u' : HField) = 0 := by
        have := dh_algebraMap z (u' : Lambda)
        simpa using this
      have d1 : dh z (chi hE1) = 1 := by
        rw [dh_chi hE1 (by rw [es1, el1, zv]), ite_eq_left (by rw [es1, el1, zv])]
      have d2 : dh z (chi hE2) = 1 := by
        rw [dh_chi hE2 (by rw [es2, el2, zv]), ite_eq_left (by rw [es2, el2, zv])]
      have := congrArg (dh z) eqchi
      rw [dh_mul, d1, d2, du, zero_mul, zero_add, mul_one] at this
      have : u' = 1 := by exact_mod_cast this.symm
      omega

/-- **`lem:principal-prefix`, the signal**: if some diagonal entry off `p` and `N - p` is nonzero,
then `R[p+s] = 0` for `0 < s ≤ c`. -/
theorem signal (H : PrincipalSquare h p M c φ V)
    (other : ¬ ∀ a ≤ N, h.diagK a ≠ 0 → a = p ∨ a = N - p) :
    ∀ s, 0 < s → s ≤ c → coeff (p + s) h.ratio = 0 := by
  intro s hs0 hsc
  have hp := H.pos
  have hcp := H.lt_lag
  have h3 := H.three_lags
  have hM := H.three_le
  have := h.span_left
  have := h.span_right
  have T0 := H.T_eq_one other
  have kp0 : h.diagK p ≠ 0 := H.active
  have two : h.diagK p + h.diagK p ≠ 0 := by
    rw [← two_mul]; exact mul_ne_zero two_ne_zero kp0
  obtain ⟨-, low, -, words, c1, c2, c3, c4⟩ := H.toActiveFirst.lag
  obtain ⟨W, S⟩ := H.exists_switch (u := 1) le_rfl (by omega)
    (by rw [one_mul]; exact c1.2) (by rw [one_mul]; exact c2.2) (by rw [one_mul]; exact c3.2)
  have k1 : h.diagK (1 * p) = h.diagK p := by rw [one_mul]
  have c0 : 0 < c := by omega
  have cl : ∃ n, c ≤ n ∧ n < p ∧ heightB F (1 * p + n) = 1 := by
    rcases alternative H S (by rw [k1]; exact kp0) (by rw [k1]; exact diagK_sign H)
        (by rw [k1]; exact two) c0 le_rfl (fun t t0 ht => T0 t t0 ht.le) with
      cl | ⟨l, E, hE, -, -, eq⟩
    · exact cl
    have e := eq ⟨p, hp⟩ rfl
    have z : dh ⟨p, hp⟩ (coeff c (V ^ p)) = 0 := by
      rw [T0 c c0 le_rfl]; exact dh_zero _
    rw [z, mul_zero, mul_zero, eq_comm, neg_eq_zero, k1] at e
    exact absurd e two
  obtain ⟨n, cn, np, cut⟩ := cl
  obtain ⟨D, hD, Ds, Dw, Du⟩ := post_word H S (by rw [k1]; exact kp0) np cut
  rw [one_mul] at cut Dw
  have UD : ∀ t ≤ c, uA hD t = uA h.left t := by
    intro t ht
    have e := Du t (by omega)
    rw [coeff_value S ht] at e
    have e' := mul_left_cancel₀ (show h.diagK (1 * p) ≠ 0 by rw [k1]; exact kp0) e
    rw [e', pow_one]
    have ag : Agree t (V ^ p) 1 := fun k hk => by
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, H.constantCoeff_T,
          PowerSeries.coeff_one, ite_eq_left rfl]
      · rw [T0 k k0 (by omega), PowerSeries.coeff_one, ite_eq_right k0.ne']
    have := (show Agree t (uS h.left) (uS h.left) from fun _ _ => rfl).mul ag
    rw [this t le_rfl, mul_one, uS, PowerSeries.coeff_mk]
  have pnN : p + n < N := by omega
  have cutG : IsCut G (p + n) := ⟨by omega, (ActiveFirst.cut_iff H.lower pnN).mp cut⟩
  have W1 : Switch H 1 W := S
  have same : ∀ k ≤ p + n, k ≠ p → wordX G k = wordX F k ∧ wordY G k = wordY F k := by
    intro k hk kp
    rcases Nat.lt_or_ge k p with q | q
    · exact words k q
    exact agree_after H W1 (b := n) (by omega) (fun c' => by omega) (by omega) (by omega)
  have rel := uA_after_switch h.left h.right hD hp (Nat.le_add_right p n) cutG (by omega)
    (by omega) same (fun k k1' k2 => Dw k k1' (by omega))
    (fun k hk => (low k hk).symm)
  set κ := uA h.right p - uA h.left p with hκ
  have series : Agree (p + s) (uS h.right)
      (uS h.left + PowerSeries.C κ * (X ^ p * uS hD)) := by
    intro k hk
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', uS,
      PowerSeries.coeff_mk, rel k (by omega), uS, PowerSeries.coeff_mk]
    congr 1
    split_ifs
    · rw [uS, PowerSeries.coeff_mk]
    · rw [mul_zero]
  have cc : PowerSeries.constantCoeff (uS h.left) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have R := series.mul (show Agree (p + s) (uS h.left)⁻¹ (uS h.left)⁻¹ from fun _ _ => rfl)
    (p + s) le_rfl
  rw [show uS h.right * (uS h.left)⁻¹ = h.ratio from rfl] at R
  have e : (uS h.left + PowerSeries.C κ * (X ^ p * uS hD)) * (uS h.left)⁻¹
      = 1 + PowerSeries.C κ * (X ^ p * (uS hD * (uS h.left)⁻¹)) := by
    rw [add_mul, PowerSeries.mul_inv_cancel _ cc]
    ring
  rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (by omega), zero_add,
    PowerSeries.coeff_C_mul, add_comm p, PowerSeries.coeff_X_pow_mul] at R
  have ag : Agree s (uS hD) (uS h.left) := fun k hk => by
    rw [uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, UD k (by omega)]
  have one := (ag.mul (show Agree s (uS h.left)⁻¹ (uS h.left)⁻¹ from fun _ _ => rfl)) s le_rfl
  rw [PowerSeries.mul_inv_cancel _ cc, PowerSeries.coeff_one, ite_eq_right hs0.ne'] at one
  rw [add_comm p, R, one, mul_zero]

/-- **`lem:principal-prefix`**: either the only nonzero diagonal entries are at `p` and `N - p`,
or `φ = z + O(z^{c+2})`, the signal `R[p+s]` vanishes and the rows `p + s` of `X` and `X'`
vanish, `0 < s ≤ c`. -/
theorem principal_prefix (H : PrincipalSquare h p M c φ V) :
    (∀ a ≤ N, h.diagK a ≠ 0 → a = p ∨ a = N - p) ∨
      (∀ k ≤ c + 1, coeff k φ = coeff k X) ∧
        (∀ s, 0 < s → s ≤ c → coeff (p + s) h.ratio = 0) ∧
          ∀ r, 0 < r → r ≤ c → ∀ j ≤ N,
            ent h.xM (p + r) j = 0 ∧
              substXY φ (fun a b => ent h.xM a b) (p + r) j = 0 := by
  by_cases two : ∀ a ≤ N, h.diagK a ≠ 0 → a = p ∨ a = N - p
  · exact Or.inl two
  have sg := H.signal two
  obtain ⟨h1, h2⟩ := H.conclusion sg
  exact Or.inr ⟨h1, sg, h2⟩

end PrincipalSquare

/-! ## The forms used on a full diagonal -/

namespace ActiveFirst

variable {F G D D' : Diagram} {h : Coequal F G N} {l q : ℕ}

/-- **`lem:principal-prefix`, the signal**, from the hypotheses of the lemma. -/
theorem signal (H : ActiveFirst h p) (hpN : p ∣ N) (h3 : 3 * p ≤ N)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i)
    (other : ∃ a, p < a ∧ a < N - p ∧ h.diagK a ≠ 0) {φ : PowerSeries HField}
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1) (hc : c < p)
    (above : ∀ a b, a ≤ N - p → b ≤ N - p → N < a + b → a + b ≤ N + c →
      substXY φ (fun i j => ent h.xM i j) a b = 0) :
    ∀ s, 0 < s → s ≤ c → coeff (p + s) h.ratio = 0 := by
  obtain ⟨V, hV, hinv⟩ := exists_subst_inverse h0 h1
  have hQ : PrincipalSquare h p (N / p) c φ V :=
    { toActiveFirst := H
      span_eq := (Nat.div_mul_cancel hpN).symm
      three_le := (Nat.le_div_iff_mul_le H.pos).2 h3
      grid := grid
      lt_lag := hc
      zero := h0
      one := h1
      unit := hV
      inverse := hinv
      above := above }
  refine hQ.signal fun two => ?_
  obtain ⟨a, pa, aN, ka⟩ := other
  rcases two a (by omega) ka with e | e <;> omega

/-- A matched item wider than the lag `q` has a nonzero diagonal entry at relative position
`q`. -/
theorem diag_inside (H : ActiveFirst h q) (M : Matched (D := D) (D' := D') h a l) (hl : q < l) :
    h.diagK (a + q) ≠ 0 := by
  have hp := H.pos
  have hl0 : 0 < l := by omega
  have hbR := (M.lower_beta H.lower hl0).1
  have hβ0 : ∀ k < q, coeff k M.beta = if k = 0 then 1 else 0 := by
    intro k hk
    rw [hbR k (by omega)]
    split_ifs with c0
    · rw [c0, PowerSeries.coeff_zero_eq_constantCoeff_apply, ActiveFirst.constantCoeff_ratio]
    · exact H.coeff_ratio_low (Nat.pos_of_ne_zero c0) hk
  have hβp : coeff q M.beta ≠ 0 := by rw [hbR q hl]; exact H.coeff_ratio_lag
  have cc : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      PowerSeries.constantCoeff (uS hE) ≠ 0 := fun hE => by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have e : uS M.right.connected = M.beta * uS M.left.connected := by
    rw [Matched.beta, mul_assoc, PowerSeries.inv_mul_cancel _ (cc _), mul_one]
  have low : ∀ k < q, uA M.right.connected k = uA M.left.connected k := by
    intro k hk
    have ag : Agree k M.beta 1 := fun t ht => by
      rw [hβ0 t (by omega), PowerSeries.coeff_one]
    have := ag.mul (g := uS M.left.connected) (g' := uS M.left.connected) (fun _ _ => rfl) k le_rfl
    rw [one_mul, ← e] at this
    simpa only [uS, PowerSeries.coeff_mk] using this
  have atp : uA M.right.connected q ≠ uA M.left.connected q := by
    intro c0
    refine hβp ?_
    have ag : Agree q (uS M.right.connected) (uS M.left.connected) := fun t ht => by
      simp only [uS, PowerSeries.coeff_mk]
      rcases ht.lt_or_eq with h' | h'
      · exact low t h'
      · rw [h', c0]
    have := ag.mul (g := (uS M.left.connected)⁻¹) (g' := (uS M.left.connected)⁻¹)
      (fun _ _ => rfl) q le_rfl
    rw [uS_mul_inv, PowerSeries.coeff_one, ite_eq_right hp.ne'] at this
    exact this
  have hne : ¬ IsTranslate D D' := by
    rintro ⟨v, hv⟩
    refine atp ?_
    have : uA M.right.connected = uA M.left.connected := by
      refine uA_congr M.right.connected M.left.connected
        (M.right.span_eq.trans M.left.span_eq.symm) fun k hk => ?_
      have hk' : k ≤ span D := by rw [M.left.span_eq, ← M.right.span_eq]; exact hk
      have := words_of_isTranslate M.left.connected ⟨v, hv⟩ hk'
      exact ⟨this.1.symm, this.2.symm⟩
    rw [this]
  obtain ⟨d, hd0, hdl, hu, hdne, hrows, j, hj, hjne⟩ := M.coequal.exists_pivot_row cutWindow hne
  have hdp : d = q := by
    rcases lt_trichotomy d q with c0 | c0 | c0
    · exact absurd (low d c0).symm hdne
    · exact c0
    · exact absurd (hu q c0).symm atp
  subst hdp
  have half : 2 * d < l :=
    M.left.span_eq ▸ eq_half M.left.connected M.right.connected M.coequal.schur hne hd0 hu hdne
  have low' := M.lower_intrinsic H.lower
  have vN := Coequal.Lower.vanishesBelow low'
  have hjD : j = l - d := le_antisymm (by omega)
    (not_lt.mp fun c0 => hjne (vN d j (by omega) (by omega) (by omega)))
  have kD : M.coequal.diagK d ≠ 0 := by rw [Coequal.diagK, ← hjD]; exact hjne
  rw [M.lower_diag H.lower hp hl]
  exact kD

/-- **The post-switch word at a switch `q` on a finer grid.**  Let the diagonal lie on `p ℤ`,
`p ∣ q`, `q` the first diagonal, and `c < p`.  There is a word `D` carrying the letters of `F`
after `q`, closed at a cut `q + n` with `c ≤ n`, along which the two words agree and
`R[q+s] = (U_G[q] - U_F[q]) [z^s] U_D / U_F` for `s ≤ n`. -/
theorem post_word_above (H : ActiveFirst h q) {P : ℕ} (hPq : P ∣ q)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → P ∣ i) (hc : c < P) (room : q + c < N) :
    ∃ (n : ℕ) (E : Diagram) (hE : IsConnectedSkew E), c ≤ n ∧ q + n < N ∧
      heightB F (q + n) = 1 ∧ span E = n + 1 ∧
      (∀ k, 1 ≤ k → k ≤ n → wordX E k = wordX F (q + k) ∧ wordY E k = wordY F (q + k)) ∧
      (∀ j, q < j → j ≤ q + n → wordX G j = wordX F j ∧ wordY G j = wordY F j) ∧
      ∀ s ≤ n, coeff (q + s) h.ratio
        = (if s = 0 ∧ q = 0 then 1 else 0)
          + (uA h.right q - uA h.left q) * coeff s (uS hE * (uS h.left)⁻¹) := by
  have hq := H.pos
  have := h.span_left
  have := h.span_right
  obtain ⟨-, low, -, words, c1, c2, -, -⟩ := H.lag
  classical
  have ex : ∃ n, c ≤ n ∧ q + n < N ∧ heightB F (q + n) = 1 := by
    refine ⟨N - 1 - q, by omega, by omega, ?_⟩
    rw [show q + (N - 1 - q) = N - 1 by omega, ← h.span_left]
    exact (closedWord_wordX_wordY h.left).height_pred
  obtain ⟨cn, qnN, cut⟩ := Nat.find_spec ex
  set n := Nat.find ex with hn
  have first : ∀ m, c ≤ m → m < n → heightB F (q + m) ≠ 1 := fun m cm mn e =>
    Nat.find_min ex (hn ▸ mn) ⟨cm, by omega, e⟩
  have agree : ∀ j, q < j → j ≤ q + n → wordX G j = wordX F j ∧ wordY G j = wordY F j := by
    intro j h1 h2
    have off : ∀ t, q < t → t ≤ q + c → ¬ P ∣ t := fun t a1 a2 d => by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub d hPq)
      omega
    refine H.words_agree (by omega) (by omega) (fun t l D hD hpos tj jl => ?_) (fun e1 e2 => ?_)
    · have qt : q < t := by
        by_contra q'
        have := hpos.above q (by omega) (by omega)
        have e := c2.2
        unfold heightB at e
        omega
      have tc : t ≤ q + c := by
        by_contra q'
        have := hpos.cut
        exact first (t - 1 - q) (by omega) (by omega)
          (by rwa [show q + (t - 1 - q) = t - 1 by omega])
      obtain ⟨D', -, hD', chi_eq, -⟩ := h.lower_match_item H.lower hD hpos
      have Mt : Matched (D := D) (D' := D') h t l := ⟨hD, hD', chi_eq⟩
      by_contra wide
      have ql : q < l := by omega
      have := H.diag_inside Mt ql
      have lt := Mt.lt_top
      have d := grid (t + q) (by omega) this
      exact off t qt tc ((Nat.dvd_add_left hPq).mp d)
    · by_contra ne
      have jc : j ≤ q + c := by
        by_contra q'
        exact first (j - 1 - q) (by omega) (by omega)
          (by rwa [show q + (j - 1 - q) = j - 1 by omega])
      exact off j h1 jc (grid j (by omega) ne)
  obtain ⟨E, hE, Es, Ew⟩ := exists_post h.left c2.2 cut (by omega)
  refine ⟨n, E, hE, cn, qnN, cut, Es, Ew, agree, fun s hs => ?_⟩
  have cutG : IsCut G (q + n) := ⟨by omega, (ActiveFirst.cut_iff H.lower qnN).mp cut⟩
  have same : ∀ k ≤ q + n, k ≠ q → wordX G k = wordX F k ∧ wordY G k = wordY F k := by
    intro k hk kq
    rcases Nat.lt_or_ge k q with q' | q'
    · exact words k q'
    exact agree k (by omega) hk
  have rel := uA_after_switch h.left h.right hE hq (Nat.le_add_right q n) cutG (by omega)
    (by omega) same (fun k k1 k2 => Ew k k1 (by omega)) (fun k hk => (low k hk).symm)
  set κ := uA h.right q - uA h.left q with hκ
  have series : Agree (q + s) (uS h.right)
      (uS h.left + PowerSeries.C κ * (X ^ q * uS hE)) := by
    intro k hk
    rw [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', uS,
      PowerSeries.coeff_mk, rel k (by omega), uS, PowerSeries.coeff_mk]
    congr 1
    split_ifs
    · rw [uS, PowerSeries.coeff_mk]
    · rw [mul_zero]
  have cc : PowerSeries.constantCoeff (uS h.left) ≠ 0 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]; exact one_ne_zero
  have R := series.mul (show Agree (q + s) (uS h.left)⁻¹ (uS h.left)⁻¹ from fun _ _ => rfl)
    (q + s) le_rfl
  rw [show uS h.right * (uS h.left)⁻¹ = h.ratio from rfl] at R
  have e : (uS h.left + PowerSeries.C κ * (X ^ q * uS hE)) * (uS h.left)⁻¹
      = 1 + PowerSeries.C κ * (X ^ q * (uS hE * (uS h.left)⁻¹)) := by
    rw [add_mul, PowerSeries.mul_inv_cancel _ cc]
    ring
  rw [R, e, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul, add_comm q,
    PowerSeries.coeff_X_pow_mul]
  congr 1
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

end ActiveFirst

end SkewExistenceAyb
