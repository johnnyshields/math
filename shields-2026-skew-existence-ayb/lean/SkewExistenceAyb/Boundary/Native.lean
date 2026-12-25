/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.LowerIdentities

/-!
# Differentiation in a native coordinate

Formalizes `eq:native-hole` of `shields-2026-skew-existence-ayb.tex` and its consequence at a
literal loss: the diagonal entry of `[X]` there is `1` for a loss of an input and `-1` for a loss
of an output.
-/

namespace SkewExistenceAyb

open SkewGluing SkewRestorationClock.Words Matrix
open PowerSeries (coeff)

variable {N : ℕ}

/-- The derivation `∑_{1 ≤ j ≤ N} δ_j ∂_{h_j}`. -/
noncomputable def dv (N : ℕ) (δ : ℕ → HField) (f : HField) : HField :=
  ∑ j ∈ Finset.range N, δ (j + 1) * dh (j + 1).toPNat' f

theorem dv_add (δ : ℕ → HField) (f g : HField) : dv N δ (f + g) = dv N δ f + dv N δ g := by
  simp only [dv, dh_add, mul_add, Finset.sum_add_distrib]

theorem dv_mul (δ : ℕ → HField) (f g : HField) :
    dv N δ (f * g) = dv N δ f * g + f * dv N δ g := by
  simp only [dv, dh_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem dv_sum (δ : ℕ → HField) {ι : Type*} (s : Finset ι) (f : ι → HField) :
    dv N δ (∑ i ∈ s, f i) = ∑ i ∈ s, dv N δ (f i) := by
  simp only [dv, dh_sum, Finset.mul_sum]
  exact Finset.sum_comm

theorem dv_zero (δ : ℕ → HField) : dv N δ 0 = 0 := by simp [dv, dh_zero]

theorem dv_one (δ : ℕ → HField) : dv N δ 1 = 0 := by simp [dv, dh_one]

theorem dv_hK (δ : ℕ → HField) (h0 : δ 0 = 0) {k : ℕ} (hk : k ≤ N) : dv N δ (hK k) = δ k := by
  have val : ∀ j : ℕ, ((j + 1).toPNat' : ℕ) = j + 1 := fun j => by simp
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show hK 0 = 1 by simp [hK], dv_one, h0]
  rw [dv, Finset.sum_eq_single (k - 1)]
  · rw [dh_hK, val, ite_eq_left (by omega), mul_one, show k - 1 + 1 = k by omega]
  · intro j _ hj
    rw [dh_hK, val, ite_eq_right (by omega), mul_zero]
  · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h

/-- The direction of the native coordinate `U_A[i]`: `δH = -z^i H / U_A`. -/
noncomputable def dirU {A : Diagram} (hA : IsConnectedSkew A) (i : ℕ) : ℕ → HField :=
  fun j => -coeff j (PowerSeries.X ^ i * hS * (uS hA)⁻¹)

/-- The direction of the native coordinate `V_A[i]`: `δH = z^i / U_A`. -/
noncomputable def dirV {A : Diagram} (hA : IsConnectedSkew A) (i : ℕ) : ℕ → HField :=
  fun j => coeff j (PowerSeries.X ^ i * (uS hA)⁻¹)

theorem dirU_zero {A : Diagram} (hA : IsConnectedSkew A) {i : ℕ} (hi : 0 < i) :
    dirU hA i 0 = 0 := by
  rw [dirU, neg_eq_zero, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

theorem dirV_zero {A : Diagram} (hA : IsConnectedSkew A) {i : ℕ} (hi : 0 < i) :
    dirV hA i 0 = 0 := by
  rw [dirV, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]

/-- The series of `δ`-derivatives. -/
noncomputable def dvS (N : ℕ) (δ : ℕ → HField) (f : PowerSeries HField) : PowerSeries HField :=
  PowerSeries.mk fun n => dv N δ (coeff n f)

theorem dvS_mul (δ : ℕ → HField) (f g : PowerSeries HField) :
    dvS N δ (f * g) = dvS N δ f * g + f * dvS N δ g := by
  refine PowerSeries.ext fun n => ?_
  simp only [dvS, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul, dv_sum, dv_mul,
    Finset.sum_add_distrib]

private theorem coeff_dvS_hS (δ : ℕ → HField) (h0 : δ 0 = 0) {k : ℕ} (hk : k ≤ N) :
    coeff k (dvS N δ hS) = δ k := by
  rw [dvS, PowerSeries.coeff_mk, hS, PowerSeries.coeff_mk, dv_hK δ h0 hk]

/-- The derivative of the input in the direction `δH`, when `δH U = c` on the proper tests. -/
private theorem dv_input {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N)
    (δ : ℕ → HField) (h0 : δ 0 = 0) (w : ℕ → HField)
    (hw : ∀ k, k ∉ boundaryY A → w k = 0) (hw0 : w 0 = 0)
    (htest : ∀ x ∈ boundaryX A, x ≠ span A →
      heat w x + coeff x (dvS N δ hS * uS hA) = 0) (n : ℕ) :
    dv N δ (uA hA n) = w n := by
  set z : ℕ → HField := fun k => dv N δ (uA hA k) - w k with hz
  have hin : IsInput A (fun k => uA hA k + z k) := by
    refine ⟨fun k hk => ?_, ?_, fun x hx hxs => ?_⟩
    · simp only [hz, (isInput_uA hA).support k hk, dv_zero, hw k hk, sub_zero, add_zero]
    · simp only [hz, uA_zero, dv_one, hw0, sub_zero, add_zero]
    have hxN : x ≤ N := by
      have := (Finset.mem_filter.mp hx).1
      rw [Finset.mem_range] at this
      omega
    have e : heat (fun k => uA hA k + z k) x = heat (uA hA) x + heat z x := by
      simp only [heat, mul_add, Finset.sum_add_distrib]
    have h1 := (isInput_uA hA).test x hx hxs
    rw [e, h1, zero_add]
    have hd := congrArg (dv N δ) h1
    rw [dv_zero, heat, dv_sum] at hd
    simp only [dv_mul, Finset.sum_add_distrib] at hd
    have first : ∑ y ∈ Finset.range (x + 1), dv N δ (hK (x - y)) * uA hA y
        = coeff x (dvS N δ hS * uS hA) := by
      rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun y hy => ?_
      have := Finset.mem_range.mp hy
      rw [coeff_dvS_hS δ h0 (by omega), dv_hK δ h0 (by omega), uS, PowerSeries.coeff_mk,
        mul_comm]
    have ez : heat z x
        = (∑ y ∈ Finset.range (x + 1), hK (x - y) * dv N δ (uA hA y)) - heat w x := by
      rw [heat, heat, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by rw [hz]; ring
    rw [ez]
    have h2 := htest x hx hxs
    rw [first] at hd
    linear_combination hd - h2
  have := congrFun (eq_uA hA hin) n
  have h : z n = 0 := add_left_cancel (this.trans (add_zero _).symm)
  exact sub_eq_zero.mp h

/-- `δU_A = z^i` in the direction of the native coordinate `U_A[i]`. -/
theorem dv_dirU {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) {i : ℕ} (hi : 0 < i)
    (hiY : i ∈ boundaryY A) (n : ℕ) :
    dv N (dirU hA i) (uA hA n) = if n = i then 1 else 0 := by
  refine dv_input hA hN _ (dirU_zero hA hi) (fun n => if n = i then 1 else 0)
    (fun k hk => ite_eq_right fun h => hk (by rw [h]; exact hiY)) (ite_eq_right hi.ne)
    (fun x hx _ => ?_) n
  have hxN : x ≤ N := by
    have := (Finset.mem_filter.mp hx).1
    rw [Finset.mem_range] at this
    omega
  have h1 : heat (fun n => if n = i then 1 else 0) x = coeff x (PowerSeries.X ^ i * hS) := by
    rw [PowerSeries.coeff_X_pow_mul']
    unfold heat
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_range,
      Nat.lt_succ_iff, hS, PowerSeries.coeff_mk]
  have h2 : coeff x (dvS N (dirU hA i) hS * uS hA)
      = -coeff x (PowerSeries.X ^ i * hS) := by
    have e : coeff x (dvS N (dirU hA i) hS * uS hA)
        = coeff x (-(PowerSeries.X ^ i * hS * (uS hA)⁻¹) * uS hA) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [coeff_dvS_hS _ (dirU_zero hA hi) (by omega), map_neg, dirU]
    rw [e, neg_mul, map_neg, mul_assoc (PowerSeries.X ^ i * hS),
      PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one]
  rw [h1, h2, add_neg_cancel]

/-- `δU_A = 0` in the direction of a free output coordinate. -/
theorem dv_dirV {A : Diagram} (hA : IsConnectedSkew A) (hN : span A = N) {i : ℕ} (hi : 0 < i)
    (hiX : i ∉ boundaryX A) (n : ℕ) : dv N (dirV hA i) (uA hA n) = 0 := by
  refine dv_input hA hN _ (dirV_zero hA hi) (fun _ => 0) (fun _ _ => rfl) rfl
    (fun x hx _ => ?_) n
  have hxN : x ≤ N := by
    have := (Finset.mem_filter.mp hx).1
    rw [Finset.mem_range] at this
    omega
  have h1 : heat (fun _ => 0) x = 0 := by simp [heat]
  have e : coeff x (dvS N (dirV hA i) hS * uS hA)
      = coeff x (PowerSeries.X ^ i * (uS hA)⁻¹ * uS hA) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [coeff_dvS_hS _ (dirV_zero hA hi) (by omega), dirV]
  rw [h1, zero_add, e, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS hA), mul_one,
    PowerSeries.coeff_X_pow, ite_eq_right]
  exact fun h => hiX (by rw [← h]; exact hx)

namespace Coequal

variable {F G : Diagram}

/-- **`eq:native-hole`**: `q[p] = ∑_{a ≤ N} X_{pa} [z^{N-a}] (δH W)` with `q = δ log R`. -/
theorem native_hole (h : Coequal F G N) (δ : ℕ → HField) (h0 : δ 0 = 0) {p : ℕ} (hp : p ≤ N) :
    ∑ j ∈ Finset.range N, δ (j + 1) * (coeff p (qS h.right (j + 1).toPNat')
        - coeff p (qS h.left (j + 1).toPNat'))
      = ∑ a ∈ Finset.range (N + 1), ent h.xM p a
          * coeff (N - a) (PowerSeries.mk δ * wS h.left) := by
  have val : ∀ j : ℕ, ((j + 1).toPNat' : ℕ) = j + 1 := fun j => by simp
  have conv : ∀ a ≤ N, coeff (N - a) (PowerSeries.mk δ * wS h.left)
      = ∑ j ∈ Finset.range N, δ (j + 1)
          * (if j + 1 ≤ N - a then coeff (N - a - (j + 1)) (wS h.left) else 0) := by
    intro a ha
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.sum_range_succ']
    simp only [PowerSeries.coeff_mk, h0, zero_mul, add_zero, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  have row : ∀ j < N, coeff p (qS h.right (j + 1).toPNat') - coeff p (qS h.left (j + 1).toPNat')
      = ∑ a ∈ Finset.range (N + 1), ent h.xM p a
          * (if j + 1 ≤ N - a then coeff (N - a - (j + 1)) (wS h.left) else 0) := by
    intro j hj
    rw [h.log_row (j + 1).toPNat' (by rw [val]; omega) hp]
    simp only [val, mul_ite, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun a _ => by rw [show N - (j + 1) - a = N - a - (j + 1) by omega]
    ext a
    simp only [Finset.mem_range, Finset.mem_filter]
    omega
  rw [Finset.sum_congr rfl fun j hj => by rw [row j (Finset.mem_range.mp hj), Finset.mul_sum],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have := Finset.mem_range.mp ha
  rw [conv a (by omega), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `q = δ log R` from the two derivatives of the inputs. -/
private theorem coeff_q (h : Coequal F G N) (δ : ℕ → HField) (p : ℕ) :
    coeff p (dvS N δ (uS h.right) * (uS h.right)⁻¹ - dvS N δ (uS h.left) * (uS h.left)⁻¹)
      = ∑ j ∈ Finset.range N, δ (j + 1) * (coeff p (qS h.right (j + 1).toPNat')
          - coeff p (qS h.left (j + 1).toPNat')) := by
  have key : ∀ {E : Diagram} (hE : IsConnectedSkew E),
      coeff p (dvS N δ (uS hE) * (uS hE)⁻¹)
        = ∑ j ∈ Finset.range N, δ (j + 1) * coeff p (qS hE (j + 1).toPNat') := by
    intro E hE
    have e : dvS N δ (uS hE)
        = ∑ j ∈ Finset.range N, PowerSeries.C (δ (j + 1)) * dS (j + 1).toPNat' (uS hE) := by
      refine PowerSeries.ext fun n => ?_
      simp only [dvS, dv, dS, PowerSeries.coeff_mk, map_sum, PowerSeries.coeff_C_mul]
    rw [e, Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, PowerSeries.coeff_C_mul, qS]
  rw [map_sub, key, key, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **A literal loss of an input** at `i` gives `[X]_{ii} = 1`. -/
theorem diagK_of_loss_input (h : Coequal F G N) (hl : h.Lower) {i : ℕ} (hi : 0 < i) (hiN : i < N)
    (hF : i ∈ boundaryY F) (hG : i ∉ boundaryY G) : h.diagK i = 1 := by
  set δ := dirU h.left i with hδ
  have h0 : δ 0 = 0 := dirU_zero h.left hi
  set uF := uS h.left with huF
  set uG := uS h.right with huG
  set q := dvS N δ uG * uG⁻¹ - dvS N δ uF * uF⁻¹ with hq
  have dF : ∀ n, dv N δ (coeff n uF) = if n = i then 1 else 0 := fun n => by
    rw [huF, uS, PowerSeries.coeff_mk]
    exact dv_dirU h.left h.span_left hi hF n
  -- `q[p] = 0` below `i`, and `q[i]` is `-k_i`
  have qrow : ∀ p ≤ i, coeff p q = if p = i then -h.diagK i else 0 := by
    intro p hp
    rw [hq, huG, huF, coeff_q h δ p, h.native_hole δ h0 (by omega)]
    have W : ∀ a ≤ N, coeff (N - a) (PowerSeries.mk δ * wS h.left)
        = if a ≤ N - i then -coeff (N - a - i) (hS * uS (isConnectedSkew_rotate h.left))
          else 0 := by
      intro a ha
      have e : coeff (N - a) (PowerSeries.mk δ * wS h.left)
          = coeff (N - a) (-(PowerSeries.X ^ i * hS * (uS h.left)⁻¹) * wS h.left) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [PowerSeries.coeff_mk, map_neg, hδ, dirU]
      have e2 : -(PowerSeries.X ^ i * hS * (uS h.left)⁻¹) * wS h.left
          = -(PowerSeries.X ^ i * (hS * uS (isConnectedSkew_rotate h.left))) := by
        have := PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left)
        rw [wS]
        linear_combination (-(PowerSeries.X ^ i * hS
          * uS (isConnectedSkew_rotate h.left))) * this
      rw [e, e2, map_neg, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · exact neg_zero
    have term : ∀ a ∈ Finset.range (N + 1),
        ent h.xM p a * coeff (N - a) (PowerSeries.mk δ * wS h.left)
          = if a = N - i ∧ p = i then -h.diagK i else 0 := by
      intro a ha
      have haN := Finset.mem_range.mp ha
      rw [W a (by omega)]
      split_ifs with h1 h2 h2
      · obtain ⟨rfl, rfl⟩ := h2
        have v0 : coeff (N - (N - p) - p) (hS * uS (isConnectedSkew_rotate h.left)) = 1 := by
          rw [show N - (N - p) - p = 0 by omega, coeff_hS_mul_uS, vA_zero]
        rw [v0, mul_neg, mul_one]
        rfl
      · have : ent h.xM p a = 0 := by
          have := hl p (N - a) (by omega) (by omega)
          rwa [show N - (N - a) = a by omega] at this
        rw [this, zero_mul]
      · exact absurd h2.1 (by omega)
      · rw [mul_zero]
    rw [Finset.sum_congr rfl term]
    by_cases hpi : p = i
    · simp only [hpi, and_true, ite_true]
      rw [Finset.sum_ite_eq' (Finset.range (N + 1)) (N - i),
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    · simp only [hpi, and_false, ite_false, Finset.sum_const_zero]
  -- `U_G = R U_F` and `U_G[i] = 0`
  set R := h.ratio with hR
  have hRF : uG = R * uF := by
    rw [hR, Coequal.ratio, mul_assoc, ← huF, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _),
      mul_one]
  have hqR : dvS N δ uG = q * uG + R * dvS N δ uF := by
    have h1 := PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.right)
    have h2 := PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left)
    rw [← huG] at h1
    rw [← huF] at h2
    rw [hq, hR, Coequal.ratio, ← huG, ← huF]
    linear_combination (-(dvS N δ uG)) * h1
  have zeroG : coeff i (dvS N δ uG) = 0 := by
    have : coeff i uG = 0 := by
      rw [huG, uS, PowerSeries.coeff_mk, (isInput_uA h.right).support i hG]
    rw [dvS, PowerSeries.coeff_mk, this, dv_zero]
  have R0 : PowerSeries.constantCoeff R = 1 := by
    rw [hR, Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one,
      mul_one]
  have hXF : dvS N δ uF = PowerSeries.X ^ i := by
    refine PowerSeries.ext fun n => ?_
    rw [dvS, PowerSeries.coeff_mk, dF, PowerSeries.coeff_X_pow]
  have c1 : coeff i (q * uG) = -h.diagK i := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (i, 0)]
    · rw [qrow i le_rfl, ite_eq_left rfl, huG, uS, PowerSeries.coeff_mk, uA_zero, mul_one]
    · intro b hb hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb1 : b.1 ≠ i := fun c => hne (Prod.ext c (show b.2 = 0 by omega))
      rw [qrow b.1 (by omega), ite_eq_right hb1, zero_mul]
    · exact fun hc => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero i)) hc
  have c2 : coeff i (R * PowerSeries.X ^ i) = 1 := by
    rw [PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, R0]
  have := congrArg (coeff i) hqR
  rw [zeroG, map_add, c1, hXF, c2] at this
  linear_combination this

/-- **A literal loss of an output** at `i` gives `[X]_{ii} = -1`. -/
theorem diagK_of_loss_output (h : Coequal F G N) (hl : h.Lower) {i : ℕ} (hi : 0 < i)
    (hiN : i < N) (hF : i ∉ boundaryX F) (hG : i ∈ boundaryX G) : h.diagK i = -1 := by
  set δ := dirV h.left i with hδ
  have h0 : δ 0 = 0 := dirV_zero h.left hi
  set uF := uS h.left with huF
  set uG := uS h.right with huG
  set q := dvS N δ uG * uG⁻¹ - dvS N δ uF * uF⁻¹ with hq
  have hUF : dvS N δ uF = 0 := by
    refine PowerSeries.ext fun n => ?_
    rw [dvS, PowerSeries.coeff_mk, huF, uS, PowerSeries.coeff_mk, map_zero]
    exact dv_dirV h.left h.span_left hi hF n
  have qrow : ∀ p ≤ i, coeff p q = if p = i then h.diagK i else 0 := by
    intro p hp
    rw [hq, huG, huF, coeff_q h δ p, h.native_hole δ h0 (by omega)]
    have W : ∀ a ≤ N, coeff (N - a) (PowerSeries.mk δ * wS h.left)
        = if a ≤ N - i then coeff (N - a - i) (uS (isConnectedSkew_rotate h.left)) else 0 := by
      intro a ha
      have e : coeff (N - a) (PowerSeries.mk δ * wS h.left)
          = coeff (N - a) (PowerSeries.X ^ i * (uS h.left)⁻¹ * wS h.left) := by
        rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [PowerSeries.coeff_mk, hδ, dirV]
      have e2 : PowerSeries.X ^ i * (uS h.left)⁻¹ * wS h.left
          = PowerSeries.X ^ i * uS (isConnectedSkew_rotate h.left) := by
        have := PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.left)
        rw [wS]
        linear_combination (PowerSeries.X ^ i * uS (isConnectedSkew_rotate h.left)) * this
      rw [e, e2, PowerSeries.coeff_X_pow_mul']
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
    have term : ∀ a ∈ Finset.range (N + 1),
        ent h.xM p a * coeff (N - a) (PowerSeries.mk δ * wS h.left)
          = if a = N - i ∧ p = i then h.diagK i else 0 := by
      intro a ha
      have haN := Finset.mem_range.mp ha
      rw [W a (by omega)]
      split_ifs with h1 h2 h2
      · obtain ⟨rfl, rfl⟩ := h2
        have v0 : coeff (N - (N - p) - p) (uS (isConnectedSkew_rotate h.left)) = 1 := by
          rw [show N - (N - p) - p = 0 by omega, uS, PowerSeries.coeff_mk, uA_zero]
        rw [v0, mul_one]
        rfl
      · have : ent h.xM p a = 0 := by
          have := hl p (N - a) (by omega) (by omega)
          rwa [show N - (N - a) = a by omega] at this
        rw [this, zero_mul]
      · exact absurd h2.1 (by omega)
      · rw [mul_zero]
    rw [Finset.sum_congr rfl term]
    by_cases hpi : p = i
    · simp only [hpi, and_true, ite_true]
      rw [Finset.sum_ite_eq' (Finset.range (N + 1)) (N - i),
        ite_eq_left (Finset.mem_range.mpr (by omega))]
    · simp only [hpi, and_false, ite_false, Finset.sum_const_zero]
  set R := h.ratio with hR
  have hRF : uG = R * uF := by
    rw [hR, Coequal.ratio, mul_assoc, ← huF, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _),
      mul_one]
  have R0 : PowerSeries.constantCoeff R = 1 := by
    rw [hR, Coequal.ratio, map_mul, PowerSeries.constantCoeff_inv, uS, uS,
      PowerSeries.constantCoeff_mk, PowerSeries.constantCoeff_mk, uA_zero, uA_zero, inv_one,
      mul_one]
  -- `δV_G = R δV_F^{(H)} + q V_G`
  have hsplit : dvS N δ (hS * uG) = R * (dvS N δ hS * uF) + q * (hS * uG) := by
    have h1 := PowerSeries.inv_mul_cancel _ (constantCoeff_uS h.right)
    rw [← huG] at h1
    rw [dvS_mul, hq, hUF, zero_mul, sub_zero, hRF]
    have e : (R * uF)⁻¹ * (R * uF) = 1 := by rw [← hRF]; exact h1
    linear_combination (-(hS * dvS N δ (R * uF))) * e
  have zeroG : coeff i (dvS N δ (hS * uG)) = 0 := by
    have : coeff i (hS * uG) = 0 := by
      rw [huG, coeff_hS_mul_uS]
      exact vA_test h.right hG (by rw [h.span_right]; omega)
    rw [dvS, PowerSeries.coeff_mk, this, dv_zero]
  have partF : ∀ n ≤ N, coeff n (dvS N δ hS * uF) = coeff n (PowerSeries.X ^ i) := by
    intro n hn
    have e : coeff n (dvS N δ hS * uF) = coeff n (PowerSeries.X ^ i * uF⁻¹ * uF) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [dvS, PowerSeries.coeff_mk, hS, PowerSeries.coeff_mk, dv_hK δ h0 (by omega), hδ, dirV]
    rw [e, mul_assoc, PowerSeries.inv_mul_cancel _ (constantCoeff_uS _), mul_one]
  have c2 : coeff i (R * (dvS N δ hS * uF)) = 1 := by
    have e : coeff i (R * (dvS N δ hS * uF)) = coeff i (R * PowerSeries.X ^ i) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      rw [partF p.2 (by omega)]
    rw [e, PowerSeries.coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, R0]
  have c1 : coeff i (q * (hS * uG)) = h.diagK i := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (i, 0)]
    · rw [qrow i le_rfl, ite_eq_left rfl, huG, coeff_hS_mul_uS, vA_zero, mul_one]
    · intro b hb hne
      have := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
      have hb1 : b.1 ≠ i := fun c => hne (Prod.ext c (show b.2 = 0 by omega))
      rw [qrow b.1 (by omega), ite_eq_right hb1, zero_mul]
    · exact fun hc => absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (add_zero i)) hc
  have := congrArg (coeff i) hsplit
  rw [zeroG, map_add, c1, c2] at this
  linear_combination -this

end Coequal

end SkewExistenceAyb
