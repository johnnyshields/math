/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Prefix.Inputs
import SkewExistenceAyb.Layers.StoppedPower

/-!
# The two weights of a holder

Parts of `lem:holder-price`.  Two first input differences whose ratio is not `±1` vanish
(`lem:first-coefficient`).  With the two near gauges `T ^ a` and `T ^ z₀` of the holders this
gives the claim `θ = 1`, and it closes each step of the exact-width induction from the brackets
`eq:sole-brackets` and `eq:two-brackets`.  The brackets themselves are hypotheses here.
-/

namespace SkewExistenceAyb.Layers

open SkewGluing SkewRestorationClock.Words
open PowerSeries (coeff)

/-- **Two first differences with a rational ratio other than `±1` vanish**
(`lem:first-coefficient`, for words of any spans). -/
theorem first_differences_of_ratio {A B A' B' : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hA' : IsConnectedSkew A') (hB' : IsConnectedSkew B') {s : ℕ}
    (sA : s < span A) (sB : s < span B) (sA' : s < span A') (sB' : s < span B')
    (low : ∀ t < s, uA hA t = uA hB t) (low' : ∀ t < s, uA hA' t = uA hB' t) (q : ℚ)
    (q1 : q ≠ 1) (q2 : q ≠ -1) (q0 : q ≠ 0)
    (e : uA hB' s - uA hA' s = algebraMap ℚ HField q * (uA hB s - uA hA s)) :
    uA hB s - uA hA s = 0 := by
  by_contra hx
  have first : ∀ {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
      s < span A → s < span B → (∀ t < s, uA hA t = uA hB t) → uA hB s - uA hA s ≠ 0 →
        Coefficient.GaussUnit (uA hB s - uA hA s) := by
    intro A B hA hB sA sB low ne
    set L := span A + span B with hL
    have pA := SkewRestorationClock.Words.span_pos hA
    have pB := SkewRestorationClock.Words.span_pos hB
    obtain ⟨J, hJ, Js, Ju⟩ := exists_pad hA (L := L) (by omega)
    obtain ⟨K, hK', Ks, Ku⟩ := exists_pad hB (L := L) (by omega)
    have low'' : ∀ i < s, uA hJ i = uA hK' i := fun i hi => by
      rw [Ju i (by omega), Ku i (by omega), low i hi]
    have ne'' : uA hJ s ≠ uA hK' s := fun c => ne (by
      rw [← Ju s sA, ← Ku s sB, c, sub_self])
    have := Coefficient.gaussUnit_first_difference hJ hK' (Js.trans Ks.symm) low'' ne''
    rwa [Ju s sA, Ku s sB] at this
  have hq : algebraMap ℚ HField q ≠ 0 := fun c =>
    q0 ((algebraMap ℚ HField).injective (by rw [c, map_zero]))
  have g1 := first hA hB sA sB low hx
  have g2 := first hA' hB' sA' sB' low' (e ▸ mul_ne_zero hq hx)
  rcases Coefficient.GaussUnit.ratio_eq_one_or g1 g2 q e with r | r
  · exact q1 r
  · exact q2 r

/-- Two first differences in the ratio of two distinct positive weights vanish. -/
theorem weighted_differences {A B A' B' : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) (hA' : IsConnectedSkew A') (hB' : IsConnectedSkew B') {s : ℕ}
    (sA : s < span A) (sB : s < span B) (sA' : s < span A') (sB' : s < span B')
    (low : ∀ t < s, uA hA t = uA hB t) (low' : ∀ t < s, uA hA' t = uA hB' t) {a z₀ : ℕ}
    (a0 : 0 < a) (az : a < z₀)
    (e : (a : HField) * (uA hB' s - uA hA' s) = (z₀ : HField) * (uA hB s - uA hA s)) :
    uA hB s - uA hA s = 0 ∧ uA hB' s - uA hA' s = 0 := by
  have aK : (a : HField) ≠ 0 := Nat.cast_ne_zero.2 a0.ne'
  have aQ : (0 : ℚ) < a := by exact_mod_cast a0
  have gt : (1 : ℚ) < (z₀ : ℚ) / a := by
    rw [one_lt_div aQ]
    exact_mod_cast az
  have e' : uA hB' s - uA hA' s
      = algebraMap ℚ HField ((z₀ : ℚ) / a) * (uA hB s - uA hA s) := by
    rw [map_div₀, map_natCast, map_natCast, div_mul_eq_mul_div, eq_div_iff aK, mul_comm]
    exact e
  have h := first_differences_of_ratio hA hB hA' hB' sA sB sA' sB' low low' _ gt.ne'
    (by linarith) (by linarith) e'
  refine ⟨h, ?_⟩
  rw [e', h, mul_zero]

/-! ### The angular change -/

theorem coeff_pow_first {T : PowerSeries HField} (T0 : coeff 0 T = 1) {k : ℕ} (k0 : 0 < k)
    (low : ∀ j, 0 < j → j < k → coeff j T = 0) (U : PowerSeries HField)
    (U0 : coeff 0 U = 1) (n : ℕ) :
    (∀ j < k, coeff j (T ^ n * U) = coeff j U) ∧
      coeff k (T ^ n * U) - coeff k U = n * coeff k T := by
  have T1 : PowerSeries.X ^ k ∣ T - 1 := by
    refine PowerSeries.X_pow_dvd_iff.2 fun j hj => ?_
    rw [map_sub, PowerSeries.coeff_one]
    split_ifs with e
    · rw [e, T0, sub_self]
    · rw [low j (by omega) hj, sub_zero]
  have dn : PowerSeries.X ^ k ∣ T ^ n - 1 := by
    have := sub_dvd_pow_sub_pow T 1 n
    rw [one_pow] at this
    exact T1.trans this
  have lown : ∀ j < k, coeff j (T ^ n - 1) = 0 := PowerSeries.X_pow_dvd_iff.1 dn
  have split : T ^ n * U - U = (T ^ n - 1) * U := by ring
  constructor
  · intro j hj
    rw [← sub_eq_zero, ← map_sub, split]
    exact coeff_mul_eq_zero_below (a := k) (b := 0) lown (fun _ h => absurd h (by omega)) j
      (by omega)
  have top : coeff k (T ^ n - 1) = n * coeff k T := by
    have sq : ∀ n : ℕ, PowerSeries.X ^ (k + 1) ∣ T ^ n - 1 - (n : PowerSeries HField) * (T - 1)
        := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        have e : T ^ (n + 1) - 1 - ((n + 1 : ℕ) : PowerSeries HField) * (T - 1)
            = (T ^ n - 1 - (n : PowerSeries HField) * (T - 1)) * T
              + (n : PowerSeries HField) * ((T - 1) * (T - 1)) := by
          rw [Nat.cast_add, Nat.cast_one, pow_succ]; ring
        rw [e]
        refine dvd_add (ih.mul_right _) (Dvd.dvd.mul_left ?_ _)
        have := mul_dvd_mul T1 T1
        rw [← pow_add] at this
        exact (pow_dvd_pow _ (by omega)).trans this
    have h := PowerSeries.X_pow_dvd_iff.1 (sq n) k (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [h, ← map_natCast (PowerSeries.C (R := HField)), PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_one, if_neg (by omega), sub_zero]
  have U0' : PowerSeries.constantCoeff U = 1 := by
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have rest : coeff k ((T ^ n - 1) * (U - 1)) = 0 :=
    coeff_mul_eq_zero_below (a := k) (b := 1) lown (fun j hj => by
      rw [show j = 0 by omega, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_sub, U0',
        map_one, sub_self]) k (by omega)
  rw [mul_sub, mul_one, map_sub, sub_eq_zero] at rest
  rw [← map_sub, split, rest, top]

/-- **`lem:holder-price`, the claim `θ = 1`.**  If the input of a holder is `T ^ a` times that of
its word through `b - 1`, and the input of the turned holder is `T ^ z₀` times that of the turned
word, with `0 < a < z₀`, then `T = 1` below `z^b`. -/
theorem theta_one {I F J G : Diagram} (hI : IsConnectedSkew I) (hF : IsConnectedSkew F)
    (hJ : IsConnectedSkew J) (hG : IsConnectedSkew G) (T : PowerSeries HField)
    (T0 : coeff 0 T = 1) {a z₀ b : ℕ} (a0 : 0 < a) (az : a < z₀) (bI : b ≤ span I)
    (bF : b ≤ span F) (bJ : b ≤ span J) (bG : b ≤ span G)
    (near : ∀ k < b, uA hI k = coeff k (T ^ a * uS hF))
    (far : ∀ k < b, uA hJ k = coeff k (T ^ z₀ * uS hG)) :
    ∀ k, 0 < k → k < b → coeff k T = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro k0 kb
    have low : ∀ j, 0 < j → j < k → coeff j T = 0 := fun j j0 jk => ih j jk j0 (by omega)
    have one : ∀ {A : Diagram} (hA : IsConnectedSkew A), coeff 0 (uS hA) = 1 := fun hA => by
      rw [uS, PowerSeries.coeff_mk, uA_zero]
    have val : ∀ {A : Diagram} (hA : IsConnectedSkew A) (j : ℕ), coeff j (uS hA) = uA hA j :=
      fun hA j => by rw [uS, PowerSeries.coeff_mk]
    have pa := coeff_pow_first T0 k0 low (uS hF) (one hF) a
    have pz := coeff_pow_first T0 k0 low (uS hG) (one hG) z₀
    have dI : uA hI k - uA hF k = a * coeff k T := by rw [near k kb, ← val hF]; exact pa.2
    have dJ : uA hJ k - uA hG k = z₀ * coeff k T := by rw [far k kb, ← val hG]; exact pz.2
    have h := weighted_differences (s := k) hF hI hG hJ (by omega) (by omega) (by omega)
      (by omega) (fun t tk => by rw [near t (by omega), pa.1 t tk, val])
      (fun t tk => by rw [far t (by omega), pz.1 t tk, val]) a0 az (by rw [dI, dJ]; ring)
    rw [dI] at h
    exact (mul_eq_zero.1 h.1).resolve_left (Nat.cast_ne_zero.2 a0.ne')

/-! ### The brackets of the exact width -/

/-- At a sole owner the slope in the top letter kills both reciprocals. -/
theorem sole_reciprocals {χ χ₁ χ₂ ν μ R S : HField} {a z₀ : ℕ} (a0 : 0 < a) (az : a < z₀)
    (lH lw : ℕ+) (top : dh lH χ = 1) (hν : dh lH ν = 0) (hμ : dh lH μ = 0) (hR : dh lH R = 0)
    (hS : dh lH S = 0) (cR : R = 0 ∨ χ₁ * R = 1) (cS : S = 0 ∨ χ₂ * S = 1)
    (m1 : dh lw χ₁ = 1) (m2 : dh lw χ₂ = 1)
    (e : (z₀ : HField) * (ν - χ * R) = (a : HField) * (μ - χ * S)) : R = 0 ∧ S = 0 := by
  have aK : (a : HField) ≠ 0 := Nat.cast_ne_zero.2 a0.ne'
  have zK : (z₀ : HField) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have nat : ∀ (ℓ : ℕ+) (n : ℕ), dh ℓ (n : HField) = 0 := fun ℓ n => by
    have := dh_algebraMap ℓ (n : Lambda)
    rw [map_natCast] at this
    rw [this]
    simp
  have sub : ∀ (ℓ : ℕ+) (x y : HField), dh ℓ (x - y) = dh ℓ x - dh ℓ y := fun ℓ x y =>
    (dhHom ℓ).map_sub x y
  have slope : (z₀ : HField) * R = a * S := by
    have h := congrArg (dh lH) e
    rw [dh_mul, dh_mul, nat, nat, zero_mul, zero_mul, zero_add, zero_add, sub, sub, dh_mul,
      dh_mul, top, hν, hμ, hR, hS] at h
    linear_combination -h
  by_cases r : R = 0
  · rw [r, mul_zero] at slope
    exact ⟨r, (mul_eq_zero.1 slope.symm).resolve_left aK⟩
  have s : S ≠ 0 := fun s => by
    rw [s, mul_zero] at slope
    exact r ((mul_eq_zero.1 slope).resolve_left zK)
  have r1 := cR.resolve_left r
  have s1 := cS.resolve_left s
  have eq : (z₀ : HField) * χ₂ = a * χ₁ := by
    linear_combination (χ₁ * χ₂) * slope - (z₀ : HField) * χ₂ * r1 + (a : HField) * χ₁ * s1
  have h := congrArg (dh lw) eq
  rw [dh_mul, dh_mul, nat, nat, zero_mul, zero_mul, zero_add, zero_add, m1, m2, mul_one,
    mul_one] at h
  exact absurd (Nat.cast_injective (R := HField) h) (by omega)

/-- **A step of the exact-width induction at a sole owner** (`eq:sole-brackets`): the column
ratios `ν - χ R = -a α`, `μ - χ S = -z₀ α`, with `ν`, `μ` the first input differences of the
two readings, force `α = 0`. -/
theorem sole_step {A B A' B' : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hA' : IsConnectedSkew A') (hB' : IsConnectedSkew B') {s : ℕ} (sA : s < span A)
    (sB : s < span B) (sA' : s < span A') (sB' : s < span B')
    (low : ∀ t < s, uA hA t = uA hB t) (low' : ∀ t < s, uA hA' t = uA hB' t)
    {χ χ₁ χ₂ R S α : HField} {a z₀ : ℕ} (a0 : 0 < a) (az : a < z₀) (lH lw : ℕ+)
    (top : dh lH χ = 1) (hν : dh lH (uA hB s - uA hA s) = 0)
    (hμ : dh lH (uA hB' s - uA hA' s) = 0) (hR : dh lH R = 0) (hS : dh lH S = 0)
    (cR : R = 0 ∨ χ₁ * R = 1) (cS : S = 0 ∨ χ₂ * S = 1) (m1 : dh lw χ₁ = 1)
    (m2 : dh lw χ₂ = 1) (near : uA hB s - uA hA s - χ * R = -((a : HField) * α))
    (far : uA hB' s - uA hA' s - χ * S = -((z₀ : HField) * α)) :
    α = 0 ∧ uA hB s - uA hA s = 0 ∧ uA hB' s - uA hA' s = 0 := by
  obtain ⟨r, s0⟩ := sole_reciprocals a0 az lH lw top hν hμ hR hS cR cS m1 m2
    (by rw [near, far]; ring)
  rw [r, mul_zero, sub_zero] at near
  rw [s0, mul_zero, sub_zero] at far
  obtain ⟨h1, h2⟩ := weighted_differences hA hB hA' hB' sA sB sA' sB' low low' a0 az
    (by rw [near, far]; ring)
  refine ⟨?_, h1, h2⟩
  rw [h1] at near
  exact (mul_eq_zero.1 (neg_eq_zero.1 near.symm)).resolve_left (Nat.cast_ne_zero.2 a0.ne')

/-- **A step at two owners** (`eq:two-brackets`): with distinct monics of slope one in the top
letter, the first input differences of each owner vanish. -/
theorem two_step {A B A' B' : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hA' : IsConnectedSkew A') (hB' : IsConnectedSkew B') {s : ℕ} (sA : s < span A)
    (sB : s < span B) (sA' : s < span A') (sB' : s < span B')
    (low : ∀ t < s, uA hA t = uA hB t) (low' : ∀ t < s, uA hA' t = uA hB' t)
    {χ χ' P' : HField} {a z₀ : ℕ} (a0 : 0 < a) (az : a < z₀) (lH : ℕ+) (top : dh lH χ = 1)
    (top' : dh lH χ' = 1) (distinct : χ ≠ χ') (hν : dh lH (uA hB s - uA hA s) = 0)
    (hμ : dh lH (uA hB' s - uA hA' s) = 0) (hP : dh lH P' = 0)
    (brackets : χ' * ((z₀ : HField) * (uA hB s - uA hA s) - a * (uA hB' s - uA hA' s))
      = χ * P') :
    uA hB s - uA hA s = 0 ∧ uA hB' s - uA hA' s = 0 := by
  have nat : ∀ (n : ℕ), dh lH (n : HField) = 0 := fun n => by
    have := dh_algebraMap lH (n : Lambda)
    rw [map_natCast] at this
    rw [this]
    simp
  set P := (z₀ : HField) * (uA hB s - uA hA s) - a * (uA hB' s - uA hA' s) with hPd
  have dP : dh lH P = 0 := by
    have sub : ∀ x y : HField, dh lH (x - y) = dh lH x - dh lH y := fun x y =>
      (dhHom lH).map_sub x y
    rw [hPd, sub, dh_mul, dh_mul, nat, nat, hν, hμ]
    ring
  have eq : P = P' := by
    have h := congrArg (dh lH) brackets
    rwa [dh_mul, dh_mul, top, top', dP, hP, mul_zero, mul_zero, add_zero, add_zero, one_mul,
      one_mul] at h
  have P0 : P = 0 := by
    rw [← eq] at brackets
    have : (χ' - χ) * P = 0 := by linear_combination brackets
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 distinct.symm)
  exact weighted_differences hA hB hA' hB' sA sB sA' sB' low low' a0 az
    (by rw [hPd] at P0; linear_combination -P0)

end SkewExistenceAyb.Layers
