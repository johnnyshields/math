/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Pure
import SkewExistenceAyb.Coefficient.LagMarkerComplete

/-!
# The vertical test

The first item of `lem:lag-marker` of `shields-2026-skew-existence-ayb.tex`, with the transverse
entry used by its second item.  Under a common
substitution `z ↦ z θ(z)` with `θ = 1` through order `j - 1`, the substituted entry at
`(D + j, N - m)` is the physical one plus `D θ_j [X]_{D,m}`.  Hence the vertical test makes
`D θ_j [X]_{D,m}` integral at every prime, and at `θ_j = 0` the entire row `D + j` vanishes before
and after the substitution.
-/

namespace SkewExistenceAyb.Coefficient

open Finset Matrix SkewGluing MvPolynomial SkewCofactorIndependence
open PowerSeries (coeff)

/-! ## Integrality at every prime -/

/-- **Integral at every rational prime**: `x` is a quotient of integer polynomials in the letters
whose denominator does not vanish modulo any prime. -/
def GaussIntegral (x : HField) : Prop :=
  ∃ n d : Base.CompleteRing,
    (∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) d ≠ 0) ∧
    x * SkewCoframeRigidity.RowCap.toFrac (integerLift d)
      = SkewCoframeRigidity.RowCap.toFrac (integerLift n)

private theorem den_mul {d d' : Base.CompleteRing}
    (hd : ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) d ≠ 0)
    (hd' : ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) d' ≠ 0) :
    ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) (d * d') ≠ 0 := by
  intro ℓ hℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [map_mul]
  exact mul_ne_zero (hd ℓ hℓ) (hd' ℓ hℓ)

private theorem den_one :
    ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) (1 : Base.CompleteRing) ≠ 0 := by
  intro ℓ hℓ
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  rw [map_one]
  exact one_ne_zero

theorem GaussIntegral.poly (n : Base.CompleteRing) :
    GaussIntegral (SkewCoframeRigidity.RowCap.toFrac (integerLift n)) :=
  ⟨n, 1, den_one, by rw [map_one, map_one, mul_one]⟩

theorem GaussIntegral.zero : GaussIntegral 0 := by
  have := GaussIntegral.poly 0
  rwa [map_zero, map_zero] at this

theorem GaussIntegral.one : GaussIntegral 1 := by
  have := GaussIntegral.poly 1
  rwa [map_one, map_one] at this

theorem GaussIntegral.add {x y : HField} (hx : GaussIntegral x) (hy : GaussIntegral y) :
    GaussIntegral (x + y) := by
  obtain ⟨n, d, hd, e⟩ := hx
  obtain ⟨n', d', hd', e'⟩ := hy
  refine ⟨n * d' + n' * d, d * d', den_mul hd hd', ?_⟩
  simp only [map_add, map_mul]
  linear_combination
    (SkewCoframeRigidity.RowCap.toFrac (integerLift d')) * e
      + (SkewCoframeRigidity.RowCap.toFrac (integerLift d)) * e'

theorem GaussIntegral.mul {x y : HField} (hx : GaussIntegral x) (hy : GaussIntegral y) :
    GaussIntegral (x * y) := by
  obtain ⟨n, d, hd, e⟩ := hx
  obtain ⟨n', d', hd', e'⟩ := hy
  refine ⟨n * n', d * d', den_mul hd hd', ?_⟩
  simp only [map_mul]
  linear_combination
    (y * SkewCoframeRigidity.RowCap.toFrac (integerLift d')) * e
      + (SkewCoframeRigidity.RowCap.toFrac (integerLift n)) * e'

theorem GaussIntegral.neg {x : HField} (hx : GaussIntegral x) : GaussIntegral (-x) := by
  obtain ⟨n, d, hd, e⟩ := hx
  exact ⟨-n, d, hd, by rw [neg_mul, e, map_neg, map_neg]⟩

theorem GaussIntegral.sub {x y : HField} (hx : GaussIntegral x) (hy : GaussIntegral y) :
    GaussIntegral (x - y) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

theorem GaussIntegral.sum {ι : Type*} (s : Finset ι) (f : ι → HField)
    (h : ∀ i ∈ s, GaussIntegral (f i)) : GaussIntegral (∑ i ∈ s, f i) :=
  Finset.sum_induction f GaussIntegral (fun _ _ => GaussIntegral.add) GaussIntegral.zero h

/-- Division by a Gauss unit preserves integrality. -/
theorem GaussIntegral.of_mul_unit {x u : HField} (hu : GaussUnit u) (h : GaussIntegral (x * u)) :
    GaussIntegral x := by
  have u0 := hu.ne_zero
  obtain ⟨a, b, ha, hb, e⟩ := hu
  have inv : GaussIntegral u⁻¹ :=
    ⟨b, a, ha, by rw [← e, ← mul_assoc, inv_mul_cancel₀ u0, one_mul]⟩
  have := h.mul inv
  rwa [mul_assoc, mul_inv_cancel₀ u0, mul_one] at this

/-! ## Integrality of the inverse matrices -/

/-- A proper determinant does not vanish modulo any prime. -/
private theorem properDet_lift {A : Diagram} (S : Seats A) :
    ∃ d : Base.CompleteRing, integerLift d = S.properDet ∧
      ∀ ℓ : ℕ, ℓ.Prime → MvPolynomial.map (Int.castRingHom (ZMod ℓ)) d ≠ 0 := by
  obtain ⟨d, hd⟩ := properDet_integral S
  refine ⟨d, hd, fun ℓ hℓ h0 => ?_⟩
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have c : (integerLift d).coeff (sortedExp S.properX S.properY) = 1 := by
    rw [hd]
    exact coeff_sortedExp_jtDet S.properX_mono S.properY_mono S.properY_le
  have c' : d.coeff (sortedExp S.properX S.properY) = 1 := by
    rw [integerLift, coeff_map] at c
    have c'' : ((d.coeff (sortedExp S.properX S.properY) : ℤ) : ℚ) = 1 := by simpa using c
    exact_mod_cast c''
  have := DFunLike.congr_fun (congrArg
    (fun p : MvPolynomial ℕ+ (ZMod ℓ) => p.coeff) h0) (sortedExp S.properX S.properY)
  simp only [coeff_map, c', map_one] at this
  simp at this

/-- A quotient of an integral polynomial by a proper determinant is integral. -/
private theorem integral_div {A : Diagram} (S : Seats A) {p : Lambda} (hp : p ∈ integral) :
    GaussIntegral (algebraMap Lambda HField p / algebraMap Lambda HField S.properDet) := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨d, hd, hd'⟩ := properDet_lift S
  refine ⟨n, d, hd', ?_⟩
  rw [hn, hd]
  exact div_mul_cancel₀ _ S.properDet_map_ne_zero

theorem gaussIntegral_uA {A : Diagram} (hA : IsConnectedSkew A) (i : ℕ) :
    GaussIntegral (uA hA i) := by
  obtain ⟨S⟩ := nonempty_seats hA
  rw [uA_eq_cleared hA S]
  exact integral_div S (clearedNum_integral S i)

theorem gaussIntegral_inv_uS {A : Diagram} (hA : IsConnectedSkew A) (t : ℕ) :
    GaussIntegral (coeff t (uS hA)⁻¹) := by
  have c0 : PowerSeries.constantCoeff (uS hA) = 1 := by
    rw [uS, PowerSeries.constantCoeff_mk, uA_zero]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rw [PowerSeries.coeff_inv]
    split_ifs
    · rw [c0, inv_one]
      exact GaussIntegral.one
    rw [c0, inv_one, neg_one_mul]
    refine (GaussIntegral.sum _ _ fun p _ => ?_).neg
    split_ifs with q
    · refine GaussIntegral.mul ?_ (ih _ q)
      rw [uS, PowerSeries.coeff_mk]
      exact gaussIntegral_uA hA _
    · exact GaussIntegral.zero

theorem gaussIntegral_lM {A : Diagram} (hA : IsConnectedSkew A) {N : ℕ} (hN : span A = N)
    (y x : Fin (N + 1)) : GaussIntegral (lM hA hN y x) := by
  obtain ⟨S⟩ := nonempty_seats hA
  have inv := isProperInv_lM hA hN
  by_cases hy : y.val ∈ boundaryY A ∧ y.val ≠ 0
  swap
  · rw [inv.row_eq_zero hy]
    exact GaussIntegral.zero
  by_cases hx : x.val ∈ boundaryX A ∧ x.val ≠ N
  swap
  · rw [inv.col_eq_zero hx]
    exact GaussIntegral.zero
  have hxN : ∀ i : Fin S.rows, S.properX i < N + 1 := fun i => by
    have := S.properX_lt i; omega
  have hyN : ∀ i : Fin S.rows, S.properY i < N + 1 := fun i => by
    have := S.y_lt i.succ; simp only [Seats.properY]; omega
  set px : Fin S.rows → Fin (N + 1) := fun i => ⟨S.properX i, hxN i⟩ with hpx
  set py : Fin S.rows → Fin (N + 1) := fun i => ⟨S.properY i, hyN i⟩ with hpy
  have memY : ∀ q : Fin (N + 1), q.val ∈ boundaryY A → q.val ≠ 0 → ∃ j, py j = q := by
    intro q h1 h2
    obtain ⟨i, hi⟩ := S.mem_boundaryY.mp h1
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact absurd (hi.symm.trans S.y_zero) h2
    · exact ⟨j, Fin.ext hi⟩
  have memX : ∀ q : Fin (N + 1), q.val ∈ boundaryX A → q.val ≠ N → ∃ i, px i = q := by
    intro q h1 h2
    obtain ⟨i, hi⟩ := S.mem_boundaryX.mp h1
    obtain ⟨j, rfl⟩ : ∃ j : Fin S.rows, j.castSucc = i :=
      Fin.exists_castSucc_eq.mpr fun e => h2 (by rw [← hi, e, S.x_last, hN])
    exact ⟨j, Fin.ext hi⟩
  have pyinj : Function.Injective py := fun a b e =>
    S.properY_mono.injective (Fin.ext_iff.mp e)
  have pxinj : Function.Injective px := fun a b e =>
    S.properX_mono.injective (Fin.ext_iff.mp e)
  set P : Matrix (Fin S.rows) (Fin S.rows) HField :=
    S.properMatrix.map (algebraMap Lambda HField) with hP
  set M : Matrix (Fin S.rows) (Fin S.rows) HField :=
    Matrix.of fun j i => lM hA hN (py j) (px i) with hM
  have entry : ∀ i j, toep N hS (px i) (py j) = P i j := by
    intro i j
    simp only [toep, of_apply, hP, map_apply, Seats.properMatrix, hpx, hpy, Fin.le_def]
    split_ifs with h
    · rw [← Nat.cast_sub h, hh_natCast, hS, PowerSeries.coeff_mk, hK]
    · rw [hh_of_neg (by omega), map_zero]
  have PM : P * M = 1 := by
    ext i i'
    have e := inv.right (px i) (px i')
      (S.mem_boundaryX.mpr ⟨_, rfl⟩) (by have := S.properX_lt i; simp only [hpx]; omega)
      (S.mem_boundaryX.mpr ⟨_, rfl⟩) (by have := S.properX_lt i'; simp only [hpx]; omega)
    have : ∑ q, toep N hS (px i) q * lM hA hN q (px i')
        = ∑ j, toep N hS (px i) (py j) * lM hA hN (py j) (px i') := by
      symm
      refine Finset.sum_of_injOn py pyinj.injOn (fun _ _ => mem_univ _) (fun q _ hq => ?_)
        (fun _ _ => rfl)
      have : ¬ (q.val ∈ boundaryY A ∧ q.val ≠ 0) := fun c => by
        obtain ⟨j, hj⟩ := memY q c.1 c.2
        exact hq ⟨j, by simp, hj⟩
      rw [inv.row_eq_zero this, mul_zero]
    rw [mul_apply, this] at e
    rw [mul_apply]
    simp only [hM, of_apply, ← entry]
    rw [e, one_apply, one_apply]
    exact if_congr pxinj.eq_iff rfl rfl
  have Pdet : P.det = algebraMap Lambda HField S.properDet := by
    have := (algebraMap Lambda HField).map_det S.properMatrix
    rw [RingHom.mapMatrix_apply] at this
    rw [hP, ← this, S.det_properMatrix]
  have Minv : M = P⁻¹ := (Matrix.inv_eq_right_inv PM).symm
  obtain ⟨j, hj⟩ := memY y hy.1 hy.2
  obtain ⟨i, hi⟩ := memX x hx.1 hx.2
  have e : lM hA hN y x = M j i := by rw [hM, of_apply, hj, hi]
  have adj : P.adjugate j i
      = algebraMap Lambda HField (S.properMatrix.adjugate j i) := by
    have := (algebraMap Lambda HField).map_adjugate S.properMatrix
    rw [RingHom.mapMatrix_apply, RingHom.mapMatrix_apply] at this
    rw [hP, ← this, map_apply]
  rw [e, Minv, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Pdet, adj,
    inv_mul_eq_div]
  refine integral_div S ?_
  rw [adjugate_apply]
  refine det_integral _ fun a b => ?_
  rw [updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  · exact properMatrix_integral S _ _

/-- **The entries of `[X]` are integral at every prime.** -/
theorem gaussIntegral_xM {F G : Diagram} {N : ℕ} (h : Coequal F G N) (i a : ℕ) :
    GaussIntegral (ent h.xM i a) := by
  have ind : ∀ {A : Diagram} (hA : IsConnectedSkew A) (hAN : span A = N) (p q : Fin (N + 1)),
      GaussIntegral (cM hA hAN p q) := by
    intro A hA hAN p q
    rw [cM_eq hA hAN, Matrix.neg_apply, submatrix_apply, mul_apply]
    have toepI : ∀ (B : Diagram) (hB : IsConnectedSkew B) (r s : Fin (N + 1)),
        GaussIntegral (toep N (uS hB)⁻¹ r s) := by
      intro B hB r s
      simp only [toep, of_apply]
      split_ifs
      · exact gaussIntegral_inv_uS hB _
      · exact GaussIntegral.zero
    refine (GaussIntegral.sum _ _ fun k _ => GaussIntegral.mul ?_ (toepI _ _ _ _)).neg
    rw [mul_apply]
    exact GaussIntegral.sum _ _ fun l _ =>
      (toepI _ _ _ _).mul (gaussIntegral_lM hA hAN _ _)
  unfold ent
  split_ifs
  · simp only [Coequal.xM, Matrix.sub_apply]
    exact (ind _ _ _ _).sub (ind _ _ _ _)
  · exact GaussIntegral.zero

/-! ## The substitution near the diagonal -/

/-- For `φ = z θ` with `θ = 1` through order `j - 1`, the coefficients `[z^{p+t}] φ^p`, `t ≤ j`,
are `1`, `0, …, 0`, `p θ_j`. -/
theorem powC_near {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0)
    (h1 : coeff 1 φ = 1) {j : ℕ} (hj : 0 < j) (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0)
    (p t : ℕ) (ht : t ≤ j) :
    powC φ (p + t) p = (if t = 0 then 1 else 0) + if t = j then p * coeff (j + 1) φ else 0 := by
  obtain ⟨u, hu⟩ := PowerSeries.X_dvd_iff.mpr h0
  have uc : ∀ t, coeff t u = coeff (t + 1) φ := fun t => by
    rw [hu, PowerSeries.coeff_succ_X_mul]
  set θ := coeff (j + 1) φ with hθ
  have base : (PowerSeries.X : PowerSeries HField) ^ (j + 1) ∣
      u - (1 + PowerSeries.C θ * PowerSeries.X ^ j) := by
    refine PowerSeries.X_pow_dvd_iff.mpr fun s hs => ?_
    rw [map_sub, map_add, PowerSeries.coeff_C_mul_X_pow, PowerSeries.coeff_one, uc]
    rcases Nat.eq_zero_or_pos s with c | c
    · subst c
      rw [zero_add, h1, ite_eq_left rfl, ite_eq_right (by omega), add_zero, sub_self]
    rw [ite_eq_right c.ne', zero_add]
    split_ifs with q
    · rw [q, ← hθ, sub_self]
    · rw [flat (s + 1) (by omega) (by omega), sub_self]
  have pow : ∀ p : ℕ, (PowerSeries.X : PowerSeries HField) ^ (j + 1) ∣
      u ^ p - (1 + PowerSeries.C (p * θ) * PowerSeries.X ^ j) := by
    intro p
    induction p with
    | zero => simp
    | succ p ih =>
      have sq : (PowerSeries.X : PowerSeries HField) ^ (j + 1) ∣
          PowerSeries.C (p * θ) * PowerSeries.X ^ j * (PowerSeries.C θ * PowerSeries.X ^ j) := by
        have : (PowerSeries.X : PowerSeries HField) ^ (j + 1) ∣
            PowerSeries.X ^ j * PowerSeries.X ^ j := by
          rw [← pow_add]
          exact pow_dvd_pow _ (by omega)
        have e : PowerSeries.C (p * θ) * PowerSeries.X ^ j * (PowerSeries.C θ * PowerSeries.X ^ j)
            = PowerSeries.C (p * θ) * PowerSeries.C θ
              * (PowerSeries.X ^ j * PowerSeries.X ^ j) := by ring
        rw [e]
        exact this.mul_left _
      have e : u ^ (p + 1) - (1 + PowerSeries.C (((p + 1 : ℕ) : HField) * θ) * PowerSeries.X ^ j)
          = (u ^ p - (1 + PowerSeries.C (p * θ) * PowerSeries.X ^ j)) * u
            + (1 + PowerSeries.C (p * θ) * PowerSeries.X ^ j)
              * (u - (1 + PowerSeries.C θ * PowerSeries.X ^ j))
            + PowerSeries.C (p * θ) * PowerSeries.X ^ j
              * (PowerSeries.C θ * PowerSeries.X ^ j) := by
        have : PowerSeries.C (((p + 1 : ℕ) : HField) * θ)
            = PowerSeries.C (p * θ) + PowerSeries.C θ := by
          rw [← map_add]
          congr 1
          push_cast
          ring
        rw [this, pow_succ]
        ring
      rw [e]
      exact dvd_add (dvd_add (ih.mul_right _) (base.mul_left _)) sq
  have c : coeff (p + t) (φ ^ p) = coeff t (u ^ p) := by
    rw [hu, mul_pow, add_comm, PowerSeries.coeff_X_pow_mul]
  have d := PowerSeries.X_pow_dvd_iff.mp (pow p) t (by omega)
  rw [map_sub, sub_eq_zero, map_add, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow] at d
  rw [powC, c, d]

/-! ## The vertical test -/

/-- The rows below the lag vanish. -/
theorem rows_below_lag {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D : ℕ} (hD : 0 < D)
    (low : ∀ i < D, uA h.left i = uA h.right i) {p : ℕ} (hp : p < D) (hpN : p ≤ N) :
    ∀ a ≤ N, ent h.xM p a = 0 := by
  intro a ha
  rcases Nat.eq_zero_or_pos p with c | c
  · rw [c, ent_of_lt _ (Nat.succ_pos N) (by omega)]
    exact h.xM_zero_row _
  refine (h.row_eq_zero_iff hpN c).2 (sub_eq_zero.1 ?_) a ha
  rw [zlog_sub h hD low p (by omega)]
  have : coeff p (uS h.right * (uS h.left)⁻¹) = 0 := by
    have e : uS h.right * (uS h.left)⁻¹ = 1 + (uS h.right - uS h.left) * (uS h.left)⁻¹ := by
      rw [sub_mul, PowerSeries.mul_inv_cancel _ (constantCoeff_uS h.left)]
      ring
    have z : (PowerSeries.X : PowerSeries HField) ^ D ∣ (uS h.right - uS h.left) * (uS h.left)⁻¹ :=
      (PowerSeries.X_pow_dvd_iff.mpr fun k hk => by
        simp only [uS, map_sub, PowerSeries.coeff_mk, low k hk, sub_self]).mul_right _
    rw [e, map_add, PowerSeries.coeff_one, ite_eq_right c.ne', zero_add]
    exact PowerSeries.X_pow_dvd_iff.mp z p hp
  rw [this, mul_zero]

/-- **The vertical entry under a substitution flat to order `j - 1`**:
`X'_{D+j, N-m} = X_{D+j, N-m} + D θ_j X_{D, N-m}`. -/
theorem vertical_entry {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m j : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (hmN : m ≤ N) (hj : 0 < j) (hjN : D + j ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i) (last : ∀ a < N - m, ent h.xM D a = 0)
    (visible : ∀ c, D + j ≤ c → c ≤ N → ent h.xM (D + j) (N - c) = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) :
    substXY φ (ent h.xM) (D + j) (N - m)
      = ent h.xM (D + j) (N - m) + D * coeff (j + 1) φ * ent h.xM D (N - m) := by
  classical
  have col : ∀ p, (p = D ∨ p = D + j) →
      ∑ q ∈ range (N - m + 1), powC φ (N - m) q * ent h.xM p q = ent h.xM p (N - m) := by
    intro p hp
    rw [sum_eq_single (N - m), powC_self h0 h1, one_mul]
    · intro q hq hne
      have := mem_range.mp hq
      rcases Nat.lt_or_ge (N - m - q) j with c | c
      · have e := powC_near h0 h1 hj flat q (N - m - q) c.le
        rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right c.ne,
          add_zero] at e
        rw [e, zero_mul]
      have z : ent h.xM p q = 0 := by
        rcases hp with rfl | rfl
        · exact last q (by omega)
        · have v := visible (N - q) (by omega) (by omega)
          rwa [show N - (N - q) = q by omega] at v
      rw [z, mul_zero]
    · intro c
      exact absurd (mem_range.mpr (Nat.lt_succ_self _)) c
  have e : substXY φ (ent h.xM) (D + j) (N - m)
      = ∑ p ∈ range (D + j + 1), powC φ (D + j) p
          * ∑ q ∈ range (N - m + 1), powC φ (N - m) q * ent h.xM p q := by
    unfold substXY
    exact sum_congr rfl fun p _ => by
      rw [mul_sum]; exact sum_congr rfl fun q _ => by ring
  rw [e, ← sum_subset (s₁ := {D, D + j}), sum_pair (by omega), col D (Or.inl rfl),
    col (D + j) (Or.inr rfl), powC_self h0 h1, one_mul, powC_near h0 h1 hj flat D j le_rfl,
    ite_eq_right hj.ne', ite_eq_left rfl, zero_add, add_comm]
  · intro p hp
    rw [mem_insert, mem_singleton] at hp
    exact mem_range.mpr (by omega)
  · intro p hp hnot
    have := mem_range.mp hp
    rw [mem_insert, mem_singleton, not_or] at hnot
    rcases Nat.lt_or_ge p D with c | c
    · rw [sum_eq_zero, mul_zero]
      intro q hq
      have := mem_range.mp hq
      rw [rows_below_lag h hD low c (by omega) q (by omega), mul_zero]
    · have e := powC_near h0 h1 hj flat p (D + j - p) (by omega)
      rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero] at e
      rw [e, zero_mul]

/-- **The transverse entry under a substitution flat to order `j - 1`**:
`X'_{D, N-m+j} = X_{D, N-m+j} + (N - m) θ_j X_{D, N-m}`. -/
theorem transverse_entry {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m j : ℕ} (hD : 0 < D)
    (hDN : D ≤ N) (hj : 0 < j) (low : ∀ i < D, uA h.left i = uA h.right i)
    (last : ∀ a < N - m, ent h.xM D a = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0) :
    substXY φ (ent h.xM) D (N - m + j)
      = ent h.xM D (N - m + j) + (N - m : ℕ) * coeff (j + 1) φ * ent h.xM D (N - m) := by
  classical
  have first : substXY φ (ent h.xM) D (N - m + j)
      = ∑ q ∈ range (N - m + j + 1), powC φ (N - m + j) q * ent h.xM D q := by
    unfold substXY
    rw [sum_eq_single D, powC_self h0 h1]
    · exact sum_congr rfl fun q _ => by rw [one_mul]
    · intro p hp hne
      have := mem_range.mp hp
      refine sum_eq_zero fun q hq => ?_
      have := mem_range.mp hq
      rcases Nat.lt_or_ge N q with c | c
      · have : ent h.xM p q = 0 := by
          unfold ent
          rw [dite_eq_right fun d => by omega]
        rw [this, mul_zero]
      rw [rows_below_lag h hD low (by omega : p < D) (by omega) q c, mul_zero]
    · intro c
      exact absurd (mem_range.mpr (Nat.lt_succ_self _)) c
  rw [first, ← sum_subset (s₁ := {N - m, N - m + j}), sum_pair (by omega), powC_self h0 h1,
    one_mul, powC_near h0 h1 hj flat (N - m) j le_rfl, ite_eq_right hj.ne', ite_eq_left rfl,
    zero_add, add_comm]
  · intro q hq
    rw [mem_insert, mem_singleton] at hq
    exact mem_range.mpr (by omega)
  · intro q hq hnot
    have := mem_range.mp hq
    rw [mem_insert, mem_singleton, not_or] at hnot
    rcases Nat.lt_or_ge q (N - m) with c | c
    · rw [last q c, mul_zero]
    · have e := powC_near h0 h1 hj flat q (N - m + j - q) (by omega)
      rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        add_zero] at e
      rw [e, zero_mul]

/-- **`lem:lag-marker`(1), integrality.**  If the vertical test `X'_{D+j, N-m} = 0` holds, then
`D θ_j [X]_{D,m}` is integral at every prime, and `D θ_j` is when `[X]_{D,m}` is a Gauss unit. -/
theorem vertical_integral {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D m j : ℕ} (hD : 0 < D)
    (hDm : D ≤ m) (hmN : m ≤ N) (hj : 0 < j) (hjN : D + j ≤ N)
    (low : ∀ i < D, uA h.left i = uA h.right i) (last : ∀ a < N - m, ent h.xM D a = 0)
    (visible : ∀ c, D + j ≤ c → c ≤ N → ent h.xM (D + j) (N - c) = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0)
    (test : substXY φ (ent h.xM) (D + j) (N - m) = 0) :
    GaussIntegral (D * coeff (j + 1) φ * ent h.xM D (N - m)) ∧
      (GaussUnit (ent h.xM D (N - m)) → GaussIntegral (D * coeff (j + 1) φ)) := by
  have e := vertical_entry h hD hDm hmN hj hjN low last visible h0 h1 flat
  rw [test] at e
  have i : GaussIntegral (D * coeff (j + 1) φ * ent h.xM D (N - m)) := by
    rw [show D * coeff (j + 1) φ * ent h.xM D (N - m) = -ent h.xM (D + j) (N - m) by
      linear_combination -e]
    exact (gaussIntegral_xM h _ _).neg
  exact ⟨i, fun u => i.of_mul_unit u⟩

/-- **`lem:lag-marker`(1), the whole row.**  If the vertical test holds and `θ_j = 0`, the entire
row `D + j` vanishes before and after the substitution. -/
theorem vertical_row {F G : Diagram} {N : ℕ} (h : Coequal F G N) {D J₀ j : ℕ} (hD : 0 < D)
    (hJ : J₀ < D) (hj : 0 < j) (hjD : j < D) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (far : ∀ y, D + J₀ < y → y ≤ D + j → y + (D + J₀) ≤ N →
      ent h.xM (y + D) (N - (y + (D + J₀))) = 0)
    (visible : ∀ i c, D < i → i ≤ D + max J₀ j → i ≤ c → c ≤ N → ent h.xM i (N - c) = 0)
    (input : ent h.xM D (N - (D + J₀)) ≠ 0) (last : ∀ a < N - (D + J₀), ent h.xM D a = 0)
    {φ : PowerSeries HField} (h0 : PowerSeries.constantCoeff φ = 0) (h1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ j + 1 → coeff t φ = 0)
    (test : substXY φ (ent h.xM) (D + j) (N - (D + J₀)) = 0) :
    (∀ a ≤ N, ent h.xM (D + j) a = 0) ∧ ∀ q ≤ N, substXY φ (ent h.xM) (D + j) q = 0 := by
  classical
  have hne : ¬ IsTranslate F G := fun ht => ne (congrFun
    (uA_congr h.left h.right (h.span_left.trans h.span_right.symm)
      fun k hk => words_of_isTranslate h.left ht hk) D)
  have half : 2 * D < N := h.span_left ▸ eq_half h.left h.right h.schur hne hD low ne
  have θ0 : coeff (j + 1) φ = 0 := flat (j + 1) (by omega) le_rfl
  have flat' : ∀ t, 2 ≤ t → t ≤ j → coeff t φ = 0 := fun t a b => flat t a (by omega)
  have row : ∀ a ≤ N, ent h.xM (D + j) a = 0 := by
    rcases Nat.lt_or_ge j J₀ with c | c
    · obtain ⟨-, -, -, rows⟩ := lag_corner_complete h hD (show D ≤ D + J₀ by omega) (by omega)
        low ne (fun i k a b d e => visible i k a (by omega) d e) input last
      exact rows (D + j) (by omega) (by omega)
    · have e := vertical_entry h hD (show D ≤ D + J₀ by omega) (by omega) hj (by omega) low last
        (fun k a b => visible (D + j) k (by omega) (by omega) a b) h0 h1 flat'
      rw [test, θ0, mul_zero, zero_mul, add_zero] at e
      exact lag_marker h hD c hjD low ne far
        (fun i k a b d e => visible i k a (by omega) d e) input last e.symm
  refine ⟨row, fun q hq => ?_⟩
  unfold substXY
  refine sum_eq_zero fun p hp => sum_eq_zero fun r hr => ?_
  have := mem_range.mp hp
  have := mem_range.mp hr
  rcases (show p < D ∨ p = D ∨ (D < p ∧ p < D + j) ∨ p = D + j by omega) with c | c | c | c
  · rw [rows_below_lag h hD low c (by omega) r (by omega), mul_zero]
  · have e := powC_near h0 h1 hj flat' D j le_rfl
    rw [ite_eq_right hj.ne', ite_eq_left rfl, zero_add, θ0, mul_zero] at e
    rw [c, e, zero_mul, zero_mul]
  · have e := powC_near h0 h1 hj flat' p (D + j - p) (by omega)
    rw [Nat.add_sub_cancel' (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      add_zero] at e
    rw [e, zero_mul, zero_mul]
  · rw [c, row r (by omega), mul_zero]

end SkewExistenceAyb.Coefficient
