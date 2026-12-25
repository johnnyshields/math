/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMinimumAssembly
import SkewExistenceAyb.CyclicPass.FinalShortMixed

/-!
# The sub-`d` mixed width

The lag floor is used only on the two genuine raw exponents.  A nonzero short mate
is stationary: its shift lies on `d`, so it is not a regular moving product.
-/

namespace SkewExistenceAyb.CyclicPass

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Layers SkewExistenceAyb.Shifted

/-- The exact numerical hypotheses needed for the reduced geometry.  Divisibility of `D`
is not needed: the lag floor and `d ≤ D` already force `D=d`. -/
theorem final_tiny_mixed_geometry {N n d D r : ℕ}
    (hd : 0 < d) (hn0 : 0 < n) (hnd : n < d) (dN : d ∣ N) (dr : d ∣ r)
    (fit : r + n ≤ N) (width : N - n - r < d) (dD : d ≤ D) (floor : D ≤ N - r) :
    N - r = d ∧ D = d ∧ N - n - r = d - n ∧ 0 < N - n - r := by
  have diff : d ∣ N - r := Nat.dvd_sub dN dr
  have ge : d ≤ N - r := le_trans dD floor
  have lt : N - r < 2 * d := by omega
  have eq : N - r = d := by
    by_contra h
    have pos : 0 < (N - r) - d := by omega
    have dv : d ∣ (N - r) - d := Nat.dvd_sub diff (dvd_refl d)
    have := Nat.le_of_dvd pos dv
    omega
  refine ⟨eq, by omega, by omega, by omega⟩

/-- The actual normalized lag supplies exactly the floor used in the tiny-width arithmetic.
The two displayed indices are physical indices of the same substituted skew carrier. -/
theorem final_tiny_mixed_lag_geometry {F G : Diagram} {N n d D r : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (hD : 0 < D) (hDN : D ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i)
    (hd : 0 < d) (hn0 : 0 < n) (hnd : n < d) (dN : d ∣ N) (dr : d ∣ r)
    (fit : r + n ≤ N) (width : N - n - r < d) (dD : d ≤ D)
    (active : carrierList (substXY φ (ent h.xM)) N n r ≠ 0) :
    N - r = d ∧ D = d ∧ N - n - r = d - n ∧ 0 < N - n - r := by
  have floor := (final_minimum_lag_carrier_bounds h φ hD hDN low active).1
  exact final_tiny_mixed_geometry hd hn0 hnd dN dr fit width dD floor

/-- In the reduced geometry the true skew mate is precisely `d-n`, is nonzero,
and has its shift on `d`; no moving-regular conclusion is claimed for it. -/
theorem final_tiny_mixed_stationary_mate {X : ℕ → ℕ → HField} {N p n d D r : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (hdp : d ∣ p)
    (hd : 0 < d) (hn0 : 0 < n) (hnd : n < d) (dr : d ∣ r)
    (offShift : ¬ d ∣ r + n) (fit : r + n ≤ N) (width : N - n - r < d)
    (dD : d ≤ D) (floor : D ≤ N - r) (active : carrierList X N n r ≠ 0) :
    0 < d - n ∧ ¬ d ∣ d - n ∧ ¬ p ∣ d - n ∧ d ∣ (d - n) + n ∧
      carrierList X N n (d - n) ≠ 0 := by
  have geo := final_tiny_mixed_geometry hd hn0 hnd (hdp.trans pN) dr fit width dD floor
  have mate := final_minimum_stationary_short_mate skX pN hdp dr offShift fit (by omega) active
  rw [geo.2.2.1] at mate
  exact ⟨by omega, mate.2.1, mate.2.2.1, mate.2.2.2.1, mate.2.2.2.2⟩

/-- At the reduced tiny mixed site, every genuine positive split of `d-n` has zero
leading-level sum.  The two other physical products are retained and paid by the already
proved global regular exclusion, not by declaring their multipliers zero. -/
theorem final_tiny_mixed_forces_zero_sum {X Y : ℕ → ℕ → HField}
    {N p n d j k : ℕ} (F₀ : ℕ → HField)
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm X Y a b c + SkewExistenceAyb.polTerm X Y b c a +
        SkewExistenceAyb.polTerm X Y c a b = 0)
    (vY : ∀ a b, a + b < N → Y a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList Y N z (b + p) = oppositeList Y N z b)
    (strict : ∀ a b, a + b < N → X a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hn0 : 0 < n) (hnd : n < d)
    (periodD : listPeriod (fittedCompletion Y N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n → carrierList X N n a = 0)
    (active : carrierList X N n (N - d) ≠ 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d → fittedCompletion Y N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion Y N p F₀) N)
    (x0 : carrierList X N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList Y N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList Y N 0 (b + p) = oppositeList Y N 0 b)
    (positive : ∀ u < n, PositiveBox X (fittedCompletion Y N p F₀) N p n u)
    (hj : 0 < j) (hk : 0 < k) (hsplit : j + k = d - n) :
    B j + B k = 0 := by
  let W := fittedCompletion Y N p F₀
  have hp : 0 < p := by omega
  have jd : j < d := by omega
  have kd : k < d := by omega
  have hjd : ¬ d ∣ j := Nat.not_dvd_of_pos_of_lt hj jd
  have hkd : ¬ d ∣ k := Nat.not_dvd_of_pos_of_lt hk kd
  have hjp : ¬ p ∣ j := Nat.not_dvd_of_pos_of_lt hj (by omega)
  have hkp : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk (by omega)
  have roff : ¬ p ∣ N - d := by
    intro h
    have pd : p ∣ d := by
      have e := Nat.dvd_sub pN h
      rwa [Nat.sub_sub_self (by omega : d ≤ N)] at e
    exact (Nat.not_dvd_of_pos_of_lt hd (by omega)) pd
  have hs : (N - d) + j + k + n = N := by omega
  have Ar : Admissible X N (N - d) := admissible_of_strict strict pN (by omega) (Or.inr roff)
  have Aj : Admissible X N j := admissible_of_strict strict pN (by omega) (Or.inr hjp)
  have Ak : Admissible X N k := admissible_of_strict strict pN (by omega) (Or.inr hkp)
  have reg := final_regular_fitted_no_moving F₀ skX skY pol vY fitPeriod strict pN hd h2 hdp
    periodD small B odd least initial refl x0 hzero base step positive
  have eqn := final_grade_zero_triple F₀ skX skY pol vY fitPeriod pN hp hs Ar Aj Ak
    (Or.inr roff) (Or.inr hjp) (Or.inr hkp) x0 hzero base step positive
  have paidJ := final_mixed_regular_paid hjd hjp hkp (by omega) reg
  have paidK := final_mixed_regular_paid hkd hkp roff (by omega) reg
  unfold triple at eqn
  rw [paidJ, paidK, add_zero, add_zero] at eqn
  have inc : W 0 j = W 0 (j + (N - d) + n) := by
    unfold mv at eqn
    simp only [Nat.sub_self] at eqn
    exact sub_eq_zero.mp ((mul_eq_zero.mp eqn).resolve_left active)
  have ref := refl 0 k (by omega)
  have index : j + (N - d) + n = N - k := by omega
  rw [index] at inc
  have sum : W 0 j + W 0 k = 0 := by
    simp only [Nat.sub_zero] at ref
    linear_combination inc + ref
  dsimp [W] at sum
  rwa [initial j hj jd, initial k hk kd] at sum

/-- Vanishing of all actual positive split sums is exactly the forced `n`-step on the
uncovered positive interval.  It says nothing at the two excluded endpoints. -/
theorem final_tiny_split_sums_force_prefix_step {d n : ℕ}
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (zeroSum : ∀ j k, 0 < j → 0 < k → j + k = d - n → B j + B k = 0) :
    ∀ j, 0 < j → j + n < d → B (j + n) = B j := by
  intro j hj hfit
  let k := d - n - j
  have hk : 0 < k := by dsimp [k]; omega
  have sumIndex : j + k = d - n := by dsimp [k]; omega
  have eq : (k : ZMod d) = -((j + n : ℕ) : ZMod d) := by
    have z : ((j + n : ℕ) : ZMod d) + (k : ZMod d) = 0 := by
      rw [← Nat.cast_add, show j + n + k = d by dsimp [k]; omega, ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_right z
  have value := zeroSum j k hj hk sumIndex
  rw [eq, odd] at value
  simpa [Nat.cast_add] using (sub_eq_zero.mp value).symm

/-- In the reduced geometry the genuine tiny carrier is the transverse marker entry.
This is the exact physical/substituted endpoint identity, with its nonzero pivot. -/
theorem final_tiny_endpoint_identity {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (hd : 0 < d) (hdN : d ≤ N) (hdp : d < p) (hn : 0 < n)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n → PowerSeries.coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    carrierList (substXY φ (ent h.xM)) N n (N - d) =
      ent h.xM d (N - d + n) +
        ((N - d : ℕ) : HField) * PowerSeries.coeff (n + 1) φ * ent h.xM d (N - d) ∧
      substXY φ (ent h.xM) d (N - d) ≠ 0 := by
  obtain ⟨pivot, last⟩ := small_regular_pivot h hd hdN hdp low ne h0 h1 strict
  have rect := LagMarker.rect_of_subst h (m := d) (r := d) hd le_rfl le_rfl hdN low h0 h1
    (fun i _ hi hid _ _ => by omega) last
  have rawlast : ∀ a < N - d, ent h.xM d a = 0 := fun a ha => rect.1 d le_rfl a ha
  have e := transverse_entry h (D := d) (m := d) hd hdN hn low rawlast h0 h1 flat
  refine ⟨?_, pivot⟩
  unfold carrierList
  rw [show N - (N - d) = d by omega]
  exact e

/-- Once the gauge is cleared through `n`, the tiny carrier is exactly the genuine raw
transverse entry.  No vertical-row zero implies this transverse zero. -/
theorem final_tiny_raw_endpoint_after_gauge {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField}
    (hd : 0 < d) (hdN : d ≤ N) (hdp : d < p) (hn : 0 < n)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → PowerSeries.coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b) :
    carrierList (substXY φ (ent h.xM)) N n (N - d) = ent h.xM d (N - d + n) := by
  have e := (final_tiny_endpoint_identity h hd hdN hdp hn low ne h0 h1
    (fun t a b => flat t a (by omega)) strict).1
  rw [flat (n + 1) (by omega) le_rfl, mul_zero, zero_mul, add_zero] at e
  exact e

/-- The minimum already kills every earlier genuine transverse entry on the lag row in the
reduced geometry.  It does not say anything at cost `j=n`. -/
theorem final_tiny_earlier_transverse {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hnd : n ≤ d)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d) :
    ∀ j, 0 < j → j < n → substXY φ (ent h.xM) d (N - d + j) = 0 := by
  have hdN : d ∣ N := hdp.trans pN
  have dr : d ∣ N - d := Nat.dvd_sub hdN (dvd_refl d)
  have dp : d < p := by omega
  have rp : ¬ p ∣ N - d := by
    intro h
    have e := Nat.dvd_sub pN h
    have pd : p ∣ d := by rwa [Nat.sub_sub_self (by omega : d ≤ N)] at e
    exact (Nat.not_dvd_of_pos_of_lt hd dp) pd
  intro j hj hjn
  have jlt : j < d := by omega
  have shiftD : ¬ d ∣ (N - d) + j := by
    intro h
    exact (Nat.not_dvd_of_pos_of_lt hj jlt) ((Nat.dvd_add_right dr).mp h)
  have shiftP : ¬ p ∣ (N - d) + j := by
    have off := Nat.not_dvd_of_pos_of_lt (show 0 < d - j by omega) (show d - j < p by omega)
    have e := off_axis_box_reflect pN (b := d - j) (by omega) off
    rwa [show N - (d - j) = (N - d) + j by omega] at e
  have zero := small_regular_zero_delay minimum periodD hjn rp shiftP shiftD
  unfold carrierList at zero
  rwa [show N - (N - d) = d by omega] at zero

/-- With the genuine gauge flat through `n`, the remaining tiny carrier is the first
possible coefficient of a quotient of two actual coequal caps of span `d`.  Every earlier
positive quotient coefficient is proved zero from the minimum. -/
theorem final_tiny_cap_endpoint {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hn : 0 < n) (hnd : n < d)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → PowerSeries.coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = d ∧ span Z = d ∧ cellSchur P = cellSchur Z ∧
      (∀ j, 0 < j → j < n → PowerSeries.coeff j (uS hZ * (uS hP)⁻¹) = 0) ∧
      ent h.xM d (N - d) ≠ 0 ∧
      carrierList (substXY φ (ent h.xM)) N n (N - d) =
        ent h.xM d (N - d) * PowerSeries.coeff n (uS hZ * (uS hP)⁻¹) := by
  have hdN : d ≤ N := by omega
  obtain ⟨pivot, last⟩ := small_regular_pivot h hd hdN (by omega) low ne h0 h1 strict
  have rect := LagMarker.rect_of_subst h (m := d) (r := d) hd le_rfl le_rfl hdN low h0 h1
    (fun i _ hi hid _ _ => by omega) last
  have rawlast : ∀ a < N - d, ent h.xM d a = 0 := fun a ha => rect.1 d le_rfl a ha
  have rawpivot : ent h.xM d (N - d) ≠ 0 := by rwa [← rect.2.1]
  obtain ⟨_, P, Z, hP, hZ, sP, sZ, coeq, amp⟩ :=
    LagMarker.lag_caps_subst h hd le_rfl (by omega) low ne h0 h1
      (fun i _ hi hid _ _ => by omega) pivot last
  have earlier := final_tiny_earlier_transverse h φ pN hdp hd h2 wide (by omega) minimum periodD
  have rawzero : ∀ j, 0 < j → j < n → ent h.xM d (N - d + j) = 0 := by
    intro j hj hjn
    have tr := transverse_entry h (D := d) (m := d) hd hdN hj low rawlast h0 h1
      (fun t a b => flat t a (by omega))
    rw [earlier j hj hjn, flat (j + 1) (by omega) (by omega), mul_zero, zero_mul, add_zero] at tr
    exact tr.symm
  have quotient : ∀ j, 0 < j → j < n → PowerSeries.coeff j (uS hZ * (uS hP)⁻¹) = 0 := by
    intro j hj hjn
    have e := amp j (by omega)
    rw [rawzero j hj hjn] at e
    exact (mul_eq_zero.mp e.symm).resolve_left rawpivot
  refine ⟨P, Z, hP, hZ, sP, sZ, coeq, quotient, rawpivot, ?_⟩
  rw [final_tiny_raw_endpoint_after_gauge h hd hdN (by omega) hn low ne h0 h1 flat strict]
  exact amp n hnd

/-- A first nonzero input-quotient coefficient of coequal connected caps lies strictly
below half their span. -/
theorem final_tiny_coequal_first_half {P Z : Diagram} {d n : ℕ}
    (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z)
    (spanP : span P = d) (spanZ : span Z = d) (coeq : cellSchur P = cellSchur Z)
    (hn : 0 < n)
    (earlier : ∀ j, 0 < j → j < n → PowerSeries.coeff j (uS hZ * (uS hP)⁻¹) = 0)
    (nonzero : PowerSeries.coeff n (uS hZ * (uS hP)⁻¹) ≠ 0) :
    2 * n < d := by
  let R : PowerSeries HField := uS hZ * (uS hP)⁻¹
  have R0 : PowerSeries.constantCoeff R = 1 := by
    dsimp [R]
    rw [map_mul, PowerSeries.constantCoeff_inv, constantCoeff_uS_one,
      constantCoeff_uS_one, inv_one, mul_one]
  have div : (PowerSeries.X : PowerSeries HField) ^ n ∣ R - 1 := by
    apply PowerSeries.X_pow_dvd_iff.mpr
    intro i hi
    rw [map_sub, PowerSeries.coeff_one]
    by_cases i0 : i = 0
    · subst i
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, R0]
      simp
    · rw [earlier i (by omega) hi]
      simp [i0]
  have prod : uS hZ - uS hP = (R - 1) * uS hP := by
    dsimp [R]
    rw [sub_mul, one_mul, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hP), mul_one]
  have low : ∀ i < n, uA hP i = uA hZ i := by
    intro i hi
    have z := PowerSeries.X_pow_dvd_iff.mp (div.mul_right (uS hP)) i hi
    rw [← prod, map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, sub_eq_zero] at z
    exact z.symm
  obtain ⟨q, hq⟩ := div
  have cR : PowerSeries.coeff n (R - 1) = PowerSeries.constantCoeff q := by
    rw [hq]
    have z := PowerSeries.coeff_X_pow_mul q n 0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using z
  have cU : PowerSeries.coeff n (uS hZ - uS hP) = PowerSeries.constantCoeff q := by
    rw [prod, hq, mul_assoc]
    have z := PowerSeries.coeff_X_pow_mul (q * uS hP) n 0
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_uS_one] using z
  have diff : uA hZ n - uA hP n = PowerSeries.coeff n R := by
    rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega), sub_zero] at cR
    rw [map_sub, uS, uS, PowerSeries.coeff_mk, PowerSeries.coeff_mk, ← cR] at cU
    exact cU
  have ne : uA hP n ≠ uA hZ n := by
    intro e
    apply nonzero
    change PowerSeries.coeff n R = 0
    rw [← diff, e, sub_self]
  have nontranslate : ¬ IsTranslate P Z := fun ht => ne (congrFun
    (uA_congr hP hZ (spanP.trans spanZ.symm)
      fun i hi => words_of_isTranslate hP ht hi) n)
  have half := eq_half hP hZ coeq nontranslate hn low ne
  simpa [spanP] using half

/-- The tiny mixed carrier vanishes when `2n ≥ d`, once the actual gauge is flat through
`n`.  A nonzero endpoint would force two coequal caps of span `d` to have first lag `n`,
contradicting the strict half-span theorem. -/
theorem final_tiny_high_offset_zero {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hn : 0 < n) (hnd : n < d) (high : d ≤ 2 * n)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → PowerSeries.coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d) :
    carrierList (substXY φ (ent h.xM)) N n (N - d) = 0 := by
  obtain ⟨P, Z, hP, hZ, sP, sZ, coeq, earlier, _, value⟩ :=
    final_tiny_cap_endpoint h pN hdp hd h2 wide hn hnd low ne h0 h1 flat strict minimum periodD
  by_contra nz
  have cnz : PowerSeries.coeff n (uS hZ * (uS hP)⁻¹) ≠ 0 := by
    intro z
    apply nz
    rw [value, z, mul_zero]
  have half := final_tiny_coequal_first_half hP hZ sP sZ coeq hn earlier cnz
  omega

/-- If the gauge is flat but the tiny endpoint is nonzero, the only remaining lag geometry
is an actual coequal cap comparison of span `d` whose first quotient difference is at `n`,
with `2n<d`. -/
theorem final_tiny_nonzero_cap_residual {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (hdp : d ∣ p) (hd : 0 < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hn : 0 < n) (hnd : n < d)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ n + 1 → PowerSeries.coeff t φ = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d)
    (active : carrierList (substXY φ (ent h.xM)) N n (N - d) ≠ 0) :
    ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
      span P = d ∧ span Z = d ∧ cellSchur P = cellSchur Z ∧
      (∀ j, 0 < j → j < n → PowerSeries.coeff j (uS hZ * (uS hP)⁻¹) = 0) ∧
      PowerSeries.coeff n (uS hZ * (uS hP)⁻¹) ≠ 0 ∧ 2 * n < d := by
  obtain ⟨P, Z, hP, hZ, sP, sZ, coeq, earlier, _, value⟩ :=
    final_tiny_cap_endpoint h pN hdp hd h2 wide hn hnd low ne h0 h1 flat strict minimum periodD
  have cnz : PowerSeries.coeff n (uS hZ * (uS hP)⁻¹) ≠ 0 := by
    intro z
    apply active
    rw [value, z, mul_zero]
  exact ⟨P, Z, hP, hZ, sP, sZ, coeq, earlier, cnz,
    final_tiny_coequal_first_half hP hZ sP sZ coeq hn earlier cnz⟩

/-- The **vertical** marker test at offset `n` is paid by a different, wide mixed site at
`r=d`.  This is an actual carrier zero and must not be confused with the unresolved
transverse entry at `r=N-d`. -/
theorem final_tiny_vertical_at_n {F G : Diagram} {N p n d : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (F₀ : ℕ → HField)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) a b c +
      SkewExistenceAyb.polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) b c a +
      SkewExistenceAyb.polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) c a b = 0)
    (vY : ∀ a b, a + b < N → substXY φ (ent h.turn.xM) a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hn : 0 < n) (hnd : n < d)
    (periodD : listPeriod (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n →
      carrierList (substXY φ (ent h.xM)) N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀) N)
    (x0 : carrierList (substXY φ (ent h.xM)) N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY φ (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
    (positive : ∀ u < n, PositiveBox (substXY φ (ent h.xM))
      (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀) N p n u) :
    carrierList (substXY φ (ent h.xM)) N n d = 0 ∧
      substXY φ (ent h.xM) (d + n) (N - d) = 0 := by
  have dp : d < p := by omega
  have off : ¬ d ∣ d + n := by
    intro h
    have hnD : d ∣ n := (Nat.dvd_add_right (dvd_refl d)).mp h
    exact (Nat.not_dvd_of_pos_of_lt hn hnd) hnD
  have hd0 : carrierList (substXY φ (ent h.xM)) N n d = 0 := by
    by_contra active
    exact final_short_mixed_fitted_contradiction F₀
      (substXY_skew φ (ent h.xM) h.ent_skew)
      (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew)
      pol vY fitPeriod strict pN hd h2 hdp periodD small hd (dvd_refl d)
      (Nat.not_dvd_of_pos_of_lt hd dp) (by omega) off active B odd least initial refl
      x0 hzero base step positive
  refine ⟨hd0, ?_⟩
  unfold carrierList at hd0
  rw [substXY_skew φ (ent h.xM) h.ent_skew] at hd0
  exact neg_eq_zero.mp hd0

/-- Given the actual top vertical zero (produced by `final_tiny_vertical_at_n`) and the
proper-opening comparison, the width-zero marker clears the gauge through offset `n`.
The earlier vertical tests are derived from the minimum, not assumed. -/
theorem final_tiny_gauge_from_vertical {F G : Diagram} {N p n d Q : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (hd : 0 < d) (hn : 0 < n) (hnd : n < d) (h2 : 2 * d ≤ p) (wide : 4 * p ≤ N)
    (hdp : d ∣ p) (hDQ : d < Q)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY φ (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (periodD : listPeriod (W 0) = d)
    (verticalTop : substXY φ (ent h.xM) (d + n) (N - d) = 0)
    (opening : ∀ j, 0 < j → j ≤ n →
      (∀ t, 2 ≤ t → t ≤ j → PowerSeries.coeff t φ = 0) →
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = span Z ∧
        (∀ i, 0 < i → i < j → PowerSeries.coeff i (uS hZ * (uS hP)⁻¹) = 0) ∧
        PowerSeries.coeff j (uS hZ * (uS hP)⁻¹) =
          -((Q : HField) * PowerSeries.coeff (j + 1) φ)) :
    (∀ t, 2 ≤ t → t ≤ n + 1 → PowerSeries.coeff t φ = 0) ∧
      ∀ j, 0 < j → j ≤ n →
        (∀ a ≤ N, ent h.xM (d + j) a = 0) ∧
        ∀ a ≤ N, substXY φ (ent h.xM) (d + j) a = 0 := by
  obtain ⟨pivot, last⟩ := small_regular_pivot h hd (by omega) (by omega) low ne h0 h1 strict
  have grid := small_regular_visible_grid hdp strict leading
  apply small_regular_marker_grid h hd (dvd_refl d) hnd hDQ low ne h0 h1 grid pivot last
  · intro j hj hjn
    rcases hjn.lt_or_eq with hjn' | rfl
    · exact small_regular_zero_strip strict leading (substXY_skew φ (ent h.xM) h.ent_skew)
        minimum periodD hd (dvd_refl d) hj (by omega) hjn' (by omega) (by omega) le_rfl (by omega)
    · exact verticalTop
  · exact opening

/-- The high-offset tiny case with its gauge-flatness derived from the actual vertical zero
and the supplied proper-opening comparison. -/
theorem final_tiny_high_offset_from_opening {F G : Diagram} {N p n d Q : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (F₀ : ℕ → HField)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      SkewExistenceAyb.polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) a b c +
      SkewExistenceAyb.polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) b c a +
      SkewExistenceAyb.polTerm (substXY φ (ent h.xM)) (substXY φ (ent h.turn.xM)) c a b = 0)
    (vY : ∀ a b, a + b < N → substXY φ (ent h.turn.xM) a b = 0)
    (fitPeriod : ∀ z b, 0 < z → z ≤ n → z + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z b)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (leading : ∀ a, a ≤ N → substXY φ (ent h.xM) a (N - a) ≠ 0 → d ∣ a)
    (pN : p ∣ N) (wide : 4 * p ≤ N) (hd : 0 < d) (h2 : 2 * d ≤ p) (hdp : d ∣ p)
    (hn : 0 < n) (hnd : n < d) (high : d ≤ 2 * n) (hDQ : d < Q)
    (low : ∀ i < d, uA h.left i = uA h.right i)
    (ne : uA h.left d ≠ uA h.right d)
    (h0 : PowerSeries.constantCoeff φ = 0) (h1 : PowerSeries.coeff 1 φ = 1)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N)
      (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀) n p)
    (periodD : listPeriod (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ 0) = d)
    (small : ∀ a, 0 < a → a < d → ¬ d ∣ a + n →
      carrierList (substXY φ (ent h.xM)) N n a = 0)
    (B : ZMod d → HField) (odd : ∀ x, B (-x) = -B x)
    (least : ∀ s, (∀ x, B (x + s) = B x) → s = 0)
    (initial : ∀ a, 0 < a → a < d →
      fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ 0 a = B a)
    (refl : Reflect (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀) N)
    (x0 : carrierList (substXY φ (ent h.xM)) N n 0 = 0) (hzero : F₀ 0 = 0)
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY φ (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
    (positive : ∀ u < n, PositiveBox (substXY φ (ent h.xM))
      (fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀) N p n u)
    (opening : ∀ j, 0 < j → j ≤ n →
      (∀ t, 2 ≤ t → t ≤ j → PowerSeries.coeff t φ = 0) →
      ∃ (P Z : Diagram) (hP : IsConnectedSkew P) (hZ : IsConnectedSkew Z),
        span P = span Z ∧
        (∀ i, 0 < i → i < j → PowerSeries.coeff i (uS hZ * (uS hP)⁻¹) = 0) ∧
        PowerSeries.coeff j (uS hZ * (uS hP)⁻¹) =
          -((Q : HField) * PowerSeries.coeff (j + 1) φ)) :
    carrierList (substXY φ (ent h.xM)) N n (N - d) = 0 := by
  have vertical := (final_tiny_vertical_at_n h F₀ pol vY fitPeriod strict pN wide hd h2 hdp hn
    hnd periodD small B odd least initial refl x0 hzero base step positive).2
  have flat := (final_tiny_gauge_from_vertical h hd hn hnd h2 wide hdp hDQ low ne h0 h1
    strict leading minimum periodD vertical opening).1
  exact final_tiny_high_offset_zero h pN hdp hd h2 wide hn hnd high low ne h0 h1 flat strict
    minimum periodD

/-- In a reduced tiny interval there need not be any positive split at all; this numerical
case does not assert a coequal or array example. -/
theorem final_tiny_one_cell_no_positive_split :
    ∃ d n : ℕ, 0 < n ∧ n < d ∧ ¬ ∃ j k : ℕ, 0 < j ∧ 0 < k ∧ j + k = d - n := by
  refine ⟨3, 2, by omega, by omega, ?_⟩
  intro h
  obtain ⟨j, k, hj, hk, eq⟩ := h
  omega

/-- The forced proper-interval step alone need not extend across the omitted endpoints,
even for a primitive odd cycle.  This is a cycle-level example, not an array instance. -/
theorem final_tiny_prefix_step_cycle_example :
    ∃ B : ZMod 7 → ℚ, (∀ x, B (-x) = -B x) ∧
      (∀ s, (∀ x, B (x + s) = B x) → s = 0) ∧
      (∀ j : ℕ, 0 < j → j + 2 < 7 → B (j + 2) = B j) ∧
      B 2 ≠ B 0 := by
  let B : ZMod 7 → ℚ := fun x =>
    if x = 0 then 0 else if x.val % 2 = 1 then 1 else -1
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · dsimp [B]
    decide
  · dsimp [B]
    decide
  · intro j j0 jf
    have cases : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> dsimp [B] <;> decide
  · dsimp [B]
    decide

end SkewExistenceAyb.CyclicPass
