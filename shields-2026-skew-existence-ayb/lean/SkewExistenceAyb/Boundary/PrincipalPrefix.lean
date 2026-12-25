/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Active
import SkewExistenceAyb.Boundary.Pure

/-!
# The principal prefix: the first derivative and the short and long items

Formalizes the first half of the proof of `lem:principal-prefix` of
`shields-2026-skew-existence-ayb.tex`: `eq:first-derivative`, and the classification of the
positive items by their width against the lag `p`.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N p a l : ℕ}

namespace ActiveFirst

variable {F G D D' : Diagram} {h : Coequal F G N}

/-- `R = 1` below the lag. -/
theorem coeff_ratio_low (H : ActiveFirst h p) {i : ℕ} (hi0 : 0 < i) (hi : i < p) :
    coeff i h.ratio = 0 := by
  have hu := H.lag.2.1
  have e : h.ratio = 1 + (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
    have := uS_mul_inv h.left
    rw [Coequal.ratio]
    linear_combination this
  have dvd : (PowerSeries.X : PowerSeries HField) ^ p ∣ uS h.right - uS h.left := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun d hd => ?_
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hu d hd, sub_self]
  rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (show i ≠ 0 by omega), zero_add]
  exact PowerSeries.X_pow_dvd_iff.mp (dvd.mul_right _) i hi

theorem constantCoeff_ratio (h : Coequal F G N) :
    PowerSeries.constantCoeff h.ratio = 1 := by
  rw [Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, uS, uS,
    PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]

/-- `R[p] ≠ 0`. -/
theorem coeff_ratio_lag (H : ActiveFirst h p) : coeff p h.ratio ≠ 0 := by
  have hp := H.pos
  have hu := H.lag.2.1
  have hne := H.lag.2.2.1
  have e : h.ratio = 1 + (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
    have := uS_mul_inv h.left
    rw [Coequal.ratio]
    linear_combination this
  have dvd : (PowerSeries.X : PowerSeries HField) ^ p ∣ uS h.right - uS h.left := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun d hd => ?_
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, hu d hd, sub_self]
  obtain ⟨q, hq⟩ := dvd
  have hq0 : PowerSeries.constantCoeff q = uA h.right p - uA h.left p := by
    have := congrArg (coeff p) hq
    rw [map_sub, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, uS, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk] at this
    exact this.symm
  rw [e, map_add, PowerSeries.coeff_one, ite_eq_right (show p ≠ 0 by omega), zero_add, hq,
    mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hq0,
    PowerSeries.constantCoeff_inv, uS, PowerSeries.constantCoeff_mk, uA_zero, inv_one, mul_one]
  exact sub_ne_zero.mpr hne.symm

/-- Below `2 p` the logarithmic coefficient of `R` is that of `R`. -/
theorem coeff_zlog_sub (H : ActiveFirst h p) {i : ℕ} (hi : i < 2 * p) :
    coeff i (zlog h.right) - coeff i (zlog h.left) = i * coeff i h.ratio := by
  have hp := H.pos
  have c1 : PowerSeries.constantCoeff h.ratio ≠ 0 := by
    rw [constantCoeff_ratio]; exact one_ne_zero
  have hR : uS h.right = uS h.left * h.ratio := by
    rw [Coequal.ratio, mul_left_comm, uS_mul_inv, mul_one]
  have e : zlog h.right = zlog h.left + zl h.ratio := by
    change zl (uS h.right) = zl (uS h.left) + _
    rw [hR, zl_mul (constantCoeff_uS _) c1]
  rw [e, map_add, add_sub_cancel_left]
  -- `z R' / R = z R' + O(z^{2p})`
  set t := PowerSeries.X * PowerSeries.derivative h.ratio with ht
  have tc : ∀ n, coeff n t = n * coeff n h.ratio := by
    intro n
    cases n with
    | zero => simp [ht]
    | succ n =>
      rw [ht, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  have t0 : (PowerSeries.X : PowerSeries HField) ^ p ∣ t := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun d hd => ?_
    rcases Nat.eq_zero_or_pos d with rfl | hd0
    · rw [tc, Nat.cast_zero, zero_mul]
    · rw [tc, H.coeff_ratio_low hd0 hd, mul_zero]
  have i0 : (PowerSeries.X : PowerSeries HField) ^ p ∣ h.ratio⁻¹ - 1 := by
    have d1 : (PowerSeries.X : PowerSeries HField) ^ p ∣ h.ratio - 1 := by
      refine PowerSeries.X_pow_dvd_iff.mpr fun d hd => ?_
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · rw [map_sub, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_ratio,
          PowerSeries.coeff_one, ite_eq_left rfl, sub_self]
      · rw [map_sub, H.coeff_ratio_low hd0 hd, PowerSeries.coeff_one, ite_eq_right hd0.ne',
          sub_zero]
    have : h.ratio⁻¹ - 1 = -(h.ratio⁻¹ * (h.ratio - 1)) := by
      have := PowerSeries.inv_mul_cancel _ c1
      linear_combination this
    rw [this]
    exact (d1.mul_left _).neg_right
  have key : (PowerSeries.X : PowerSeries HField) ^ (2 * p) ∣ t * (h.ratio⁻¹ - 1) := by
    rw [two_mul, pow_add]
    exact mul_dvd_mul t0 i0
  have split : zl h.ratio = t + t * (h.ratio⁻¹ - 1) := by
    rw [zl, ← ht]; ring
  rw [split, map_add, PowerSeries.X_pow_dvd_iff.mp key i hi, add_zero, tc]

/-- **`eq:first-derivative`.**  For `p ≤ i < 2 p`, `i ≤ N - p`: when the columns `j ∈ (p, i]` of
row `i` of `[X]` vanish, `∂_{h_p} R[i] = [X]_{ip}` and `∂_{h_ℓ} R[i] = 0` for `p < ℓ ≤ N`. -/
theorem first_derivative (H : ActiveFirst h p) {i : ℕ} (hpi : p ≤ i) (hi : i < 2 * p)
    (hiN : i ≤ N) (hcol : ∀ j, p < j → j ≤ i → ent h.xM i (N - j) = 0) (ℓ : ℕ+)
    (hℓ : p ≤ (ℓ : ℕ)) (hℓN : (ℓ : ℕ) ≤ N) :
    dh ℓ (coeff i h.ratio) = if (ℓ : ℕ) = p then ent h.xM i (N - p) else 0 := by
  have hp := H.pos
  have hi0 : (i : HField) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have row : dh ℓ (coeff i h.ratio)
      = coeff i (qS h.right ℓ) - coeff i (qS h.left ℓ) := by
    have e := congrArg (dh ℓ) (H.coeff_zlog_sub hi)
    have dn : dh ℓ (i : HField) = 0 := by
      have := dh_algebraMap ℓ (i : Lambda)
      simpa using this
    rw [dh_sub, dh_coeff_zlog, dh_coeff_zlog, ← mul_sub, dh_mul, dn, zero_mul, zero_add] at e
    exact (mul_left_cancel₀ hi0 e).symm
  rw [row, h.log_row ℓ hℓN hiN]
  -- only the column `p` can contribute
  have zero : ∀ b ∈ Finset.range (N - (ℓ : ℕ) + 1), (ℓ : ℕ) ≠ p ∨ b ≠ N - p →
      ent h.xM i b = 0 := by
    intro b hb hne
    have hbN := Finset.mem_range.mp hb
    set j := N - b with hj
    have hbj : b = N - j := by omega
    have hjl : (ℓ : ℕ) ≤ j := by omega
    rcases lt_trichotomy j i with c | c | c
    · by_cases cp : j = p
      · rcases hne with d | d
        · exact absurd (show (ℓ : ℕ) = p by omega) d
        · exact absurd (show b = N - p by omega) d
      rw [hbj]; exact hcol j (by omega) c.le
    · by_cases cp : j = p
      · rcases hne with d | d
        · exact absurd (show (ℓ : ℕ) = p by omega) d
        · exact absurd (show b = N - p by omega) d
      rw [hbj]; exact hcol j (by omega) c.le
    · rw [hbj]; exact H.lower i j c (by omega)
  split_ifs with c
  · rw [Finset.sum_eq_single (N - p)]
    · have w0 : coeff 0 (wS h.left) = 1 := by rw [coeff_wS, pairedW]; simp [uA_zero]
      rw [show N - (ℓ : ℕ) - (N - p) = 0 by omega, w0, mul_one]
    · exact fun b hb hne => by rw [zero b hb (Or.inr hne), zero_mul]
    · exact fun hn => absurd (Finset.mem_range.mpr (by omega)) hn
  · exact Finset.sum_eq_zero fun b hb => by rw [zero b hb (Or.inl c), zero_mul]

/-! ## The items by width -/

private theorem uA_eq_of_beta (M : Matched (D := D) (D' := D') h a l)
    (hb : ∀ k < l, coeff k M.beta = if k = 0 then 1 else 0) : IsTranslate D D' := by
  have e : uS M.right.connected = M.beta * uS M.left.connected := by
    rw [Matched.beta, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), mul_one]
  have low : ∀ k < l, uA M.right.connected k = uA M.left.connected k := by
    intro k hk
    have ag : Agree k M.beta 1 := fun j hj => by
      rw [hb j (by omega), PowerSeries.coeff_one]
    have := ag.mul (g := uS M.left.connected) (g' := uS M.left.connected) (fun _ _ => rfl) k le_rfl
    rw [one_mul, ← e] at this
    simpa only [uS, PowerSeries.coeff_mk] using this
  refine eq_translate_of_uA_eq M.left.connected M.right.connected
    (M.left.span_eq.trans M.right.span_eq.symm) (funext fun k => ?_)
  rcases Nat.lt_or_ge k l with c | c
  · exact (low k c).symm
  · rw [uA_of_le _ (M.left.span_eq ▸ c), uA_of_le _ (M.right.span_eq ▸ c)]

/-- **A positive item of width at most `p` is literal.** -/
theorem item_literal (H : ActiveFirst h p) (M : Matched (D := D) (D' := D') h a l)
    (hl0 : 0 < l) (hl : l ≤ p) : IsTranslate D D' := by
  refine uA_eq_of_beta M fun k hk => ?_
  rw [(M.lower_beta H.lower hl0).1 k hk]
  split_ifs with c
  · rw [c, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_ratio]
  · exact H.coeff_ratio_low (Nat.pos_of_ne_zero c) (by omega)

/-- **A width `p` item starts on the grid**: `k_a = -R[p] / χ_D ≠ 0`. -/
theorem item_width_eq (H : ActiveFirst h p) (M : Matched (D := D) (D' := D') h a p)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i) :
    chi M.left.connected * h.diagK a = -coeff p h.ratio ∧ h.diagK a ≠ 0 ∧ p ∣ a := by
  have hp := H.pos
  obtain ⟨v, hv⟩ := H.item_literal M hp le_rfl
  have hu : uS M.right.connected = uS M.left.connected := by
    have : uA M.right.connected = uA M.left.connected := by
      refine uA_congr M.right.connected M.left.connected
        (M.right.span_eq.trans M.left.span_eq.symm) fun k hk => ?_
      have hk' : k ≤ span D := by rw [M.left.span_eq, ← M.right.span_eq]; exact hk
      have := words_of_isTranslate M.left.connected ⟨v, hv⟩ hk'
      exact ⟨this.1.symm, this.2.symm⟩
    rw [uS, uS, this]
  have beta : coeff p M.beta = 0 := by
    rw [Matched.beta, hu, uS_mul_inv, PowerSeries.coeff_one, ite_eq_right hp.ne']
  have e := (M.lower_beta H.lower hp).2
  rw [beta, zero_sub] at e
  have ne : h.diagK a ≠ 0 := fun c => by
    rw [c, mul_zero] at e
    exact H.coeff_ratio_lag (neg_eq_zero.mp e.symm)
  have ha : a ≤ N := by have := M.lt_top; omega
  exact ⟨e, ne, grid a ha ne⟩

/-- **A width above `p` item** starts and ends on the grid, and its width exceeds `2 p`. -/
theorem item_width_gt (H : ActiveFirst h p) (M : Matched (D := D) (D' := D') h a l)
    (grid : ∀ i ≤ N, h.diagK i ≠ 0 → p ∣ i) (hl : p < l) : p ∣ a ∧ p ∣ l ∧ 2 * p < l := by
  have hp := H.pos
  have hl0 : 0 < l := by omega
  have hbR := (M.lower_beta H.lower hl0).1
  have hβ0 : ∀ k < p, coeff k M.beta = if k = 0 then 1 else 0 := by
    intro k hk
    rw [hbR k (by omega)]
    split_ifs with c
    · rw [c, PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_ratio]
    · exact H.coeff_ratio_low (Nat.pos_of_ne_zero c) hk
  have hβp : coeff p M.beta ≠ 0 := by rw [hbR p hl]; exact H.coeff_ratio_lag
  have hne : ¬ IsTranslate D D' := by
    rintro ⟨v, hv⟩
    refine hβp ?_
    have hu : uS M.right.connected = uS M.left.connected := by
      have : uA M.right.connected = uA M.left.connected := by
        refine uA_congr M.right.connected M.left.connected
          (M.right.span_eq.trans M.left.span_eq.symm) fun k hk => ?_
        have hk' : k ≤ span D := by rw [M.left.span_eq, ← M.right.span_eq]; exact hk
        have := words_of_isTranslate M.left.connected ⟨v, hv⟩ hk'
        exact ⟨this.1.symm, this.2.symm⟩
      rw [uS, uS, this]
    rw [Matched.beta, hu, uS_mul_inv, PowerSeries.coeff_one, ite_eq_right hp.ne']
  -- the intrinsic pair has lag `p`
  obtain ⟨d, hd0, hdl, hu, hdne, hrows, j, hj, hjne⟩ :=
    M.coequal.exists_pivot_row cutWindow hne
  have e : uS M.right.connected = M.beta * uS M.left.connected := by
    rw [Matched.beta, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), mul_one]
  have low : ∀ k < p, uA M.right.connected k = uA M.left.connected k := by
    intro k hk
    have ag : Agree k M.beta 1 := fun t ht => by
      rw [hβ0 t (by omega), PowerSeries.coeff_one]
    have := ag.mul (g := uS M.left.connected) (g' := uS M.left.connected) (fun _ _ => rfl) k le_rfl
    rw [one_mul, ← e] at this
    simpa only [uS, PowerSeries.coeff_mk] using this
  have atp : uA M.right.connected p ≠ uA M.left.connected p := by
    intro c
    refine hβp ?_
    have ag : Agree p (uS M.right.connected) (uS M.left.connected) := fun t ht => by
      simp only [uS, PowerSeries.coeff_mk]
      rcases ht.lt_or_eq with h' | h'
      · exact low t h'
      · rw [h', c]
    have := ag.mul (g := (uS M.left.connected)⁻¹) (g' := (uS M.left.connected)⁻¹)
      (fun _ _ => rfl) p le_rfl
    rw [uS_mul_inv, PowerSeries.coeff_one, ite_eq_right hp.ne'] at this
    exact this
  have hdp : d = p := by
    rcases lt_trichotomy d p with c | c | c
    · exact absurd (low d c).symm hdne
    · exact c
    · exact absurd (hu p c).symm atp
  subst hdp
  have half : 2 * d < l :=
    M.left.span_eq ▸ eq_half M.left.connected M.right.connected M.coequal.schur hne hd0 hu hdne
  have low' := M.lower_intrinsic H.lower
  have vN := Coequal.Lower.vanishesBelow low'
  have hjD : j = l - d := le_antisymm (by omega)
    (not_lt.mp fun c => hjne (vN d j (by omega) (by omega) (by omega)))
  have kD : M.coequal.diagK d ≠ 0 := by rw [Coequal.diagK, ← hjD]; exact hjne
  have kD' : M.coequal.diagK (l - d) = -M.coequal.diagK d := by
    unfold Coequal.diagK
    rw [show l - (l - d) = d by omega, M.coequal.ent_skew]
  have hN := M.lt_top
  have k1 : h.diagK (a + d) ≠ 0 := by rw [M.lower_diag H.lower hp (by omega)]; exact kD
  have k2 : h.diagK (a + (l - d)) ≠ 0 := by
    rw [M.lower_diag H.lower (by omega) (by omega), kD', neg_ne_zero]; exact kD
  have d1 := grid (a + d) (by omega) k1
  have d2 := grid (a + (l - d)) (by omega) k2
  have pa : d ∣ a := (Nat.dvd_add_left (dvd_refl d)).mp d1
  refine ⟨pa, ?_, half⟩
  have h3 : d ∣ l - d := (Nat.dvd_add_right pa).mp d2
  have := Nat.dvd_add h3 (dvd_refl d)
  rwa [Nat.sub_add_cancel (by omega : d ≤ l)] at this

end ActiveFirst

end SkewExistenceAyb
