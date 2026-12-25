/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.PrivateCommutator
import SkewExistenceAyb.Grids.ExactGrid
import SkewExistenceAyb.Grids.ExactGridWitness
import SkewExistenceAyb.Boundary.Derivation

/-!
# The true proper projections of two words, and `eq:priv-comm` for them

For a connected diagram `A` of span `N` the true proper projection is realized in the series
truncated at `X ^ N`: inputs supported on the positive positions of `Y_A`, tests on the positions
of `X_A` below `N`, the signal `U_A`.  The log-heat derivations are built from the derivations in
the complete letters.

For a coequal pair `A`, `B` whose ratio lies on the grid of `p`, the difference of the two
projections has all its entries on rows divisible by `p`, and the private commutator identity
`eq:priv-comm` holds in the entries, at every pair of inputs, including the input one.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words MvPolynomial Matrix PowerSeries Finset
open SkewExistenceAyb.Classification SkewExistenceAyb.Induction

/-- Series truncated at `X ^ N`. -/
abbrev Trunc (N : ℕ) : Type :=
  PowerSeries HField ⧸ Ideal.span {(PowerSeries.X : PowerSeries HField) ^ N}

variable {N : ℕ}

/-- The truncation map. -/
noncomputable abbrev tr (N : ℕ) : PowerSeries HField →+* Trunc N := Ideal.Quotient.mk _

theorem tr_eq_iff (f g : PowerSeries HField) :
    tr N f = tr N g ↔ ∀ k < N, coeff k f = coeff k g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

/-- The coefficient of a truncated series. -/
noncomputable def cf (k : ℕ) (x : Trunc N) : HField := coeff k x.out

theorem tr_out (x : Trunc N) : tr N x.out = x := Ideal.Quotient.mk_out x

theorem cf_tr {k : ℕ} (hk : k < N) (f : PowerSeries HField) : cf k (tr N f) = coeff k f :=
  (tr_eq_iff _ _).1 (tr_out _) k hk

theorem trunc_ext {x y : Trunc N} (h : ∀ k < N, cf k x = cf k y) : x = y := by
  rw [← tr_out x, ← tr_out y, tr_eq_iff]
  exact h

theorem cf_add {k : ℕ} (hk : k < N) (x y : Trunc N) : cf k (x + y) = cf k x + cf k y := by
  conv_lhs => rw [← tr_out x, ← tr_out y, ← map_add, cf_tr hk, map_add]
  rfl

theorem cf_sub {k : ℕ} (hk : k < N) (x y : Trunc N) : cf k (x - y) = cf k x - cf k y := by
  conv_lhs => rw [← tr_out x, ← tr_out y, ← map_sub, cf_tr hk, map_sub]
  rfl

theorem cf_zero {k : ℕ} (hk : k < N) : cf k (0 : Trunc N) = 0 := by
  rw [← map_zero (tr N), cf_tr hk, map_zero]

theorem cf_mul {k : ℕ} (hk : k < N) (x y : Trunc N) :
    cf k (x * y) = ∑ i ∈ range (k + 1), cf i x * cf (k - i) y := by
  conv_lhs => rw [← tr_out x, ← tr_out y, ← map_mul, cf_tr hk, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- The constant `c`. -/
noncomputable abbrev cst (N : ℕ) (c : HField) : Trunc N := tr N (PowerSeries.C c)

/-- The monomial `X ^ k`. -/
noncomputable abbrev mon (N k : ℕ) : Trunc N := tr N (PowerSeries.X ^ k)

theorem cf_cst_mul {k : ℕ} (hk : k < N) (c : HField) (x : Trunc N) :
    cf k (cst N c * x) = c * cf k x := by
  conv_lhs => rw [← tr_out x, ← map_mul, cf_tr hk, PowerSeries.coeff_C_mul]
  rfl

theorem sum_cf_mon (x : Trunc N) : x = ∑ k ∈ range N, cst N (cf k x) * mon N k := by
  refine trunc_ext fun i hi => ?_
  have h : ∑ k ∈ range N, cst N (cf k x) * mon N k
      = tr N (∑ k ∈ range N, PowerSeries.C (cf k x) * PowerSeries.X ^ k) := by
    rw [map_sum]
    simp only [map_mul]
  rw [h, cf_tr hi, map_sum, sum_eq_single_of_mem i (mem_range.2 hi)]
  · rw [coeff_C_mul_X_pow, ite_eq_left rfl]
  · intro k _ hk
    rw [coeff_C_mul_X_pow, ite_eq_right hk.symm]

/-! ### The log-heat derivations -/

/-- The derivation `∑_ℓ c_ℓ ∂_{h_ℓ}` of the coefficient field. -/
noncomputable def dirK (N : ℕ) (c : ℕ → HField) (z : HField) : HField :=
  ∑ ℓ ∈ range N, c ℓ * if h : 0 < ℓ then dh ⟨ℓ, h⟩ z else 0

theorem dirK_add (c : ℕ → HField) (x y : HField) :
    dirK N c (x + y) = dirK N c x + dirK N c y := by
  unfold dirK
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · exact (congrArg _ (SkewExistenceAyb.dh_add _ x y)).trans (mul_add _ _ _)
  · simp

theorem dirK_mul (c : ℕ → HField) (x y : HField) :
    dirK N c (x * y) = dirK N c x * y + x * dirK N c y := by
  unfold dirK
  rw [sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ℓ _ => ?_
  split_ifs
  · exact (congrArg _ (SkewExistenceAyb.dh_mul _ x y)).trans (by ring)
  · simp

noncomputable def dirHom (N : ℕ) (c : ℕ → HField) : HField →+ HField :=
  AddMonoidHom.mk' (dirK N c) (dirK_add c)

/-- The derivation applied to each coefficient. -/
noncomputable def dirS (N : ℕ) (c : ℕ → HField) (f : PowerSeries HField) : PowerSeries HField :=
  PowerSeries.mk fun k => dirK N c (coeff k f)

theorem dirS_mul (c : ℕ → HField) (f g : PowerSeries HField) :
    dirS N c (f * g) = dirS N c f * g + f * dirS N c g := by
  ext n
  rw [map_add, dirS, coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, ← sum_add_distrib]
  change dirHom N c (∑ x ∈ antidiagonal n, _) = _
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  change dirK N c (_ * _) = _
  rw [dirK_mul, dirS, dirS, coeff_mk, coeff_mk]

theorem dirS_add (c : ℕ → HField) (f g : PowerSeries HField) :
    dirS N c (f + g) = dirS N c f + dirS N c g := by
  ext n
  rw [map_add, dirS, dirS, dirS, coeff_mk, coeff_mk, coeff_mk, map_add, dirK_add]

/-- The derivation on truncated series. -/
noncomputable def dirT (N : ℕ) (c : ℕ → HField) (x : Trunc N) : Trunc N := tr N (dirS N c x.out)

theorem dirT_tr (c : ℕ → HField) (f : PowerSeries HField) :
    dirT N c (tr N f) = tr N (dirS N c f) := by
  refine (tr_eq_iff _ _).2 fun k hk => ?_
  rw [dirS, dirS, coeff_mk, coeff_mk, (tr_eq_iff _ _).1 (tr_out (tr N f)) k hk]

theorem cf_dirT (c : ℕ → HField) {k : ℕ} (hk : k < N) (x : Trunc N) :
    cf k (dirT N c x) = dirK N c (cf k x) := by
  rw [dirT, cf_tr hk, dirS, coeff_mk]
  rfl

theorem dirT_add (c : ℕ → HField) (x y : Trunc N) :
    dirT N c (x + y) = dirT N c x + dirT N c y := by
  rw [← tr_out x, ← tr_out y, ← map_add, dirT_tr, dirT_tr, dirT_tr, dirS_add, map_add]

theorem dirT_mul (c : ℕ → HField) (x y : Trunc N) :
    dirT N c (x * y) = x * dirT N c y + y * dirT N c x := by
  rw [← tr_out x, ← tr_out y, ← map_mul, dirT_tr, dirT_tr, dirT_tr, dirS_mul, map_add, map_mul,
    map_mul]
  ring

/-- The heat `H`, truncated. -/
noncomputable def heatT (N : ℕ) : Trunc N := tr N (PowerSeries.mk hK)

private def derOfAdd {R : Type*} [CommRing R] (f : R →+ R)
    (leib : ∀ a b, f (a * b) = a * f b + b * f a) : Derivation ℤ R R :=
  Derivation.mk' f.toIntLinearMap fun a b => by
    simpa only [AddMonoidHom.coe_toIntLinearMap, smul_eq_mul] using leib a b

/-- The log-heat derivation in the direction `e`. -/
noncomputable def logHeat (N : ℕ) (e : Trunc N) :=
  derOfAdd (AddMonoidHom.mk' (dirT N fun ℓ => cf ℓ (heatT N * e)) (dirT_add _)) (dirT_mul _)

theorem logHeat_apply (e x : Trunc N) :
    logHeat N e x = dirT N (fun ℓ => cf ℓ (heatT N * e)) x := by
  rfl

theorem cf_logHeat (e x : Trunc N) {k : ℕ} (hk : k < N) :
    cf k (logHeat N e x) = dirK N (fun ℓ => cf ℓ (heatT N * e)) (cf k x) := by
  rw [logHeat_apply, cf_dirT _ hk]

/-- The directions: series without constant term. -/
noncomputable def directions (N : ℕ) : Ideal (Trunc N) := Ideal.span {tr N PowerSeries.X}

theorem mem_directions (N0 : 0 < N) (x : Trunc N) : x ∈ directions N ↔ cf 0 x = 0 := by
  rw [directions, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [cf_mul N0, sum_range_one, cf_tr N0, PowerSeries.coeff_zero_X, zero_mul]
  · intro h
    have : (PowerSeries.X : PowerSeries HField) ∣ x.out := by
      rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
      exact h
    obtain ⟨g, hg⟩ := this
    exact ⟨tr N g, by rw [← map_mul, ← hg, tr_out]⟩

theorem dirK_zero (c : ℕ → HField) : dirK N c 0 = 0 := map_zero (dirHom N c)

/-- `δ_e H = H e` for a direction `e`. -/
theorem logHeat_heat (N0 : 0 < N) {e : Trunc N} (he : e ∈ directions N) :
    logHeat N e (heatT N) = heatT N * e := by
  refine trunc_ext fun k hk => ?_
  rw [cf_logHeat _ _ hk, heatT, cf_tr hk, coeff_mk]
  unfold dirK
  have dvar : ∀ ℓ, ∀ h : 0 < ℓ, dh ⟨ℓ, h⟩ (hK k) = if k = ℓ then 1 else 0 := fun ℓ h => by
    exact dh_hK _ _
  rcases Nat.eq_zero_or_pos k with rfl | k0
  · have z : cf 0 (tr N (PowerSeries.mk hK) * e) = 0 := by
      rw [cf_mul N0, sum_range_one, (mem_directions N0 e).1 he, mul_zero]
    rw [z]
    refine sum_eq_zero fun ℓ _ => ?_
    split_ifs with h
    · rw [dvar ℓ h, ite_eq_right h.ne, mul_zero]
    · rw [mul_zero]
  · rw [sum_eq_single_of_mem k (mem_range.2 hk)]
    · rw [dite_eq_left k0, dvar k k0, ite_eq_left rfl, mul_one]
    · intro ℓ _ hℓ
      split_ifs with h
      · rw [dvar ℓ h, ite_eq_right hℓ.symm, mul_zero]
      · rw [mul_zero]

/-! ### The proper word of a diagram -/

variable {A : Diagram}

/-- The proper square over the coefficient field. -/
noncomputable def squareK (S : Seats A) : Matrix (Fin S.rows) (Fin S.rows) HField :=
  S.properMatrix.map (algebraMap Lambda HField)

theorem squareK_det (S : Seats A) : (squareK S).det ≠ 0 := by
  have := (algebraMap Lambda HField).map_det S.properMatrix
  rw [RingHom.mapMatrix_apply] at this
  rw [squareK, ← this, Seats.det_properMatrix]
  exact S.properDet_map_ne_zero

/-- The input with coefficient `w j` at the `j`-th positive position. -/
noncomputable def inputOf (S : Seats A) (N : ℕ) (w : Fin S.rows → HField) : Trunc N :=
  ∑ j, cst N (w j) * mon N (S.y j.succ)

theorem cf_inputOf (S : Seats A) (w : Fin S.rows → HField) {k : ℕ} (hk : k < N) :
    cf k (inputOf S N w) = ∑ j, if k = S.y j.succ then w j else 0 := by
  have h : inputOf S N w = tr N (∑ j, PowerSeries.C (w j) * PowerSeries.X ^ S.y j.succ) := by
    rw [inputOf, map_sum]
    simp only [map_mul]
  rw [h, cf_tr hk, map_sum]
  simp only [coeff_C_mul_X_pow]

theorem heat_inputOf (S : Seats A) (hN : N = span A) (w : Fin S.rows → HField) (i : Fin S.rows) :
    cf (S.properX i) (heatT N * inputOf S N w) = (squareK S *ᵥ w) i := by
  have xi : S.properX i < N := hN ▸ S.properX_lt i
  rw [inputOf, mul_sum]
  have h : ∑ j, heatT N * (cst N (w j) * mon N (S.y j.succ))
      = tr N (∑ j, PowerSeries.C (w j) * (PowerSeries.mk hK * PowerSeries.X ^ S.y j.succ)) := by
    rw [map_sum, heatT]
    refine sum_congr rfl fun j _ => ?_
    simp only [map_mul]
    ring
  rw [h, cf_tr xi, map_sum]
  unfold squareK Matrix.mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow', Matrix.map_apply, mul_comm]
  congr 1
  have e : S.properMatrix i j = hh ((S.properX i : ℤ) - (S.y j.succ : ℤ)) := rfl
  rw [e]
  split_ifs with c
  · rw [coeff_mk, ← Nat.cast_sub c, SkewGluing.hh_natCast]
    rfl
  · rw [hh_of_neg (by omega), map_zero]

/-- The positions of `Y_A` other than the head are the positive positions of the seats. -/
theorem mem_positive (S : Seats A) (k : ℕ) :
    (k ∈ boundaryY A ∧ 0 < k) ↔ ∃ j : Fin S.rows, k = S.y j.succ := by
  rw [S.mem_boundaryY]
  constructor
  · rintro ⟨⟨i, rfl⟩, h⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [S.y_zero] at h
      exact absurd h (lt_irrefl _)
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨_, rfl⟩, S.y_succ_pos j⟩

theorem eq_inputOf (S : Seats A) {x : Trunc N}
    (hx : ∀ k < N, ¬(k ∈ boundaryY A ∧ 0 < k) → cf k x = 0) :
    x = inputOf S N fun j : Fin S.rows => cf (S.y j.succ) x := by
  refine trunc_ext fun k hk => ?_
  rw [cf_inputOf S _ hk]
  by_cases h : k ∈ boundaryY A ∧ 0 < k
  · obtain ⟨j, rfl⟩ := (mem_positive S k).1 h
    rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left rfl]
    intro i _ hij
    rw [ite_eq_right]
    exact fun e => hij (Fin.succ_injective _ (S.y_mono.injective e.symm))
  · rw [hx k hk h, sum_eq_zero]
    intro j _
    rw [ite_eq_right]
    exact fun e => h ((mem_positive S k).2 ⟨j, e⟩)

/-- The truncated signal `U_A`, a unit. -/
noncomputable def signalT (hA : IsConnectedSkew A) (N : ℕ) : (Trunc N)ˣ :=
  Units.map (tr N).toMonoidHom <| Units.mkOfMulEqOne (PowerSeries.mk (uA hA))
    (PowerSeries.mk (uA hA))⁻¹ (PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero))

theorem signalT_val (hA : IsConnectedSkew A) (N : ℕ) :
    (signalT hA N : Trunc N) = tr N (PowerSeries.mk (uA hA)) := rfl

theorem cf_inputProj (S : Seats A) (hN : N = span A) (x : Trunc N) (i : Fin S.rows) :
    cf (S.properX i) (heatT N * inputOf S N ((squareK S)⁻¹ *ᵥ
      fun i => cf (S.properX i) (heatT N * x))) = cf (S.properX i) (heatT N * x) := by
  rw [heat_inputOf S hN, mulVec_mulVec,
    mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (squareK_det S)), one_mulVec]

/-- **The proper word of a connected diagram**, in series truncated at its span. -/
noncomputable def properWord (hA : IsConnectedSkew A) (hN : N = span A) :
    ProperWord (Trunc N) (heatT N) := by
  classical
  let S : Seats A := Classical.choice (nonempty_seats hA)
  have xlt : ∀ i, S.properX i < N := fun i => hN ▸ S.properX_lt i
  refine
    { X :=
        { carrier := {x | ∀ k < N, ¬(k ∈ boundaryY A ∧ 0 < k) → cf k x = 0}
          zero_mem' := fun k hk _ => cf_zero hk
          add_mem' := fun ha hb k hk h => by rw [cf_add hk, ha k hk h, hb k hk h, add_zero]
          neg_mem' := fun ha k hk h => by
            rw [← zero_sub, cf_sub hk, cf_zero hk, ha k hk h, sub_zero] }
      Z :=
        { carrier := {x | ∀ i, cf (S.properX i) x = 0}
          zero_mem' := fun i => cf_zero (xlt i)
          add_mem' := fun ha hb i => by rw [cf_add (xlt i), ha i, hb i, add_zero]
          neg_mem' := fun ha i => by
            rw [← zero_sub, cf_sub (xlt i), cf_zero (xlt i), ha i, sub_zero] }
      proj := AddMonoidHom.mk' (fun x => inputOf S N ((squareK S)⁻¹ *ᵥ
        fun i => cf (S.properX i) (heatT N * x))) fun x y => ?_
      mem := fun x k hk h => ?_
      compl := fun x i => ?_
      indep := fun w hw hz => ?_
      u := signalT hA N
      umem := fun k hk h => ?_
      utest := fun i => ?_ }
  · have e : (fun i => cf (S.properX i) (heatT N * (x + y)))
        = (fun i => cf (S.properX i) (heatT N * x))
          + fun i => cf (S.properX i) (heatT N * y) := by
      funext i
      rw [mul_add, cf_add (xlt i)]
      rfl
    rw [e, mulVec_add]
    simp only [inputOf, cst, Pi.add_apply, map_add, add_mul, sum_add_distrib]
  · change cf k (inputOf S N _) = 0
    rw [cf_inputOf S _ hk, sum_eq_zero]
    intro j _
    rw [ite_eq_right]
    exact fun e => h ((mem_positive S k).2 ⟨j, e⟩)
  · change cf (S.properX i) (heatT N * (x - inputOf S N _)) = 0
    rw [mul_sub, cf_sub (xlt i), cf_inputProj S hN, sub_self]
  · have e := eq_inputOf S hw
    have h0 : squareK S *ᵥ (fun j : Fin S.rows => cf (S.y j.succ) w) = 0 := by
      funext i
      rw [← heat_inputOf S hN, ← e]
      exact hz i
    have h1 : (fun j : Fin S.rows => cf (S.y j.succ) w) = 0 :=
      eq_zero_of_mulVec_eq_zero (squareK_det S) h0
    rw [e, h1]
    simp [inputOf, cst]
  · rw [cf_sub hk, signalT_val, cf_tr hk, coeff_mk, show (1 : Trunc N) = tr N 1 from
      (map_one _).symm, cf_tr hk, PowerSeries.coeff_one]
    split_ifs with k0
    · rw [k0, uA_zero, sub_self]
    · rw [sub_zero]
      refine (isInput_uA hA).support k fun c => h ⟨c, Nat.pos_of_ne_zero k0⟩
  · change cf (S.properX i) (heatT N * (signalT hA N : Trunc N)) = 0
    rw [signalT_val, heatT, ← map_mul, cf_tr (xlt i), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have h := (isInput_uA hA).test (S.properX i) (S.mem_boundaryX.mpr ⟨_, rfl⟩)
      (S.properX_lt i).ne
    unfold heat at h
    rw [← h, ← sum_range_reflect (fun j => hK (S.properX i - j) * uA hA j) (S.properX i + 1)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [coeff_mk, coeff_mk, show S.properX i + 1 - 1 - j = S.properX i - j by omega,
      show S.properX i - (S.properX i - j) = j by omega]

/-! ### The two words -/

variable {B : Diagram}

/-- The entry of the true proper projection at output `o` and input `x`. -/
noncomputable def trueEntry (hA : IsConnectedSkew A) (hN : N = span A) (o x : ℕ) : HField :=
  cf o ((properWord hA hN).P (mon N x))

theorem P_cst_mul (W : ProperWord (Trunc N) (heatT N))
    (hsm : ∀ (c : HField) (x : Trunc N), W.proj (cst N c * x) = cst N c * W.proj x)
    (c : HField) (x : Trunc N) : W.P (cst N c * x) = cst N c * W.P x := by
  rw [ProperWord.P, ProperWord.P, mul_assoc, hsm, mul_assoc]

theorem proj_cst_mul (hA : IsConnectedSkew A) (hN : N = span A) (c : HField) (x : Trunc N) :
    (properWord hA hN).proj (cst N c * x) = cst N c * (properWord hA hN).proj x := by
  set S : Seats A := Classical.choice (nonempty_seats hA) with hS
  have xlt : ∀ i, S.properX i < N := fun i => hN ▸ S.properX_lt i
  change inputOf S N ((squareK S)⁻¹ *ᵥ fun i => cf (S.properX i) (heatT N * (cst N c * x)))
    = cst N c * inputOf S N ((squareK S)⁻¹ *ᵥ fun i => cf (S.properX i) (heatT N * x))
  have e : (fun i => cf (S.properX i) (heatT N * (cst N c * x)))
      = c • fun i => cf (S.properX i) (heatT N * x) := by
    funext i
    rw [mul_left_comm, cf_cst_mul (xlt i)]
    rfl
  rw [e, mulVec_smul]
  unfold inputOf
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, show cst N (c * ((squareK S)⁻¹ *ᵥ
      fun i => cf (S.properX i) (heatT N * x)) j) = cst N c * cst N (((squareK S)⁻¹ *ᵥ
      fun i => cf (S.properX i) (heatT N * x)) j) by simp only [cst, map_mul], mul_assoc]

/-- The series supported on the multiples of `p`. -/
noncomputable def gridRing (N p : ℕ) : Subring (Trunc N) where
  carrier := {x | ∀ k < N, ¬p ∣ k → cf k x = 0}
  zero_mem' := fun k hk _ => cf_zero hk
  one_mem' := fun k hk h => by
    rw [← map_one (tr N), cf_tr hk, PowerSeries.coeff_one, ite_eq_right]
    exact fun c => h (c ▸ dvd_zero p)
  add_mem' := fun ha hb k hk h => by rw [cf_add hk, ha k hk h, hb k hk h, add_zero]
  neg_mem' := fun ha k hk h => by rw [← zero_sub, cf_sub hk, cf_zero hk, ha k hk h, sub_zero]
  mul_mem' := fun {a b} ha hb k hk h => by
    rw [cf_mul hk]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    by_cases c : p ∣ i
    · rw [hb (k - i) (by omega) fun d => h ?_, mul_zero]
      have := Nat.dvd_add d c
      rwa [Nat.sub_add_cancel (by omega)] at this
    · rw [ha i (by omega) c, zero_mul]

/-- A unit of constant term one on the grid has its inverse on the grid. -/
theorem inv_mem_gridRing {p : ℕ} (N0 : 0 < N) (r : (Trunc N)ˣ) (hr : (r : Trunc N) ∈ gridRing N p)
    (h0 : cf 0 (r : Trunc N) = 1) : (↑r⁻¹ : Trunc N) ∈ gridRing N p := by
  set n : Trunc N := 1 - r with hn
  have nG : n ∈ gridRing N p := sub_mem (one_mem _) hr
  have ndir : n ∈ directions N := by
    rw [mem_directions N0, hn, cf_sub N0, h0, ← map_one (tr N), cf_tr N0,
      coeff_zero_eq_constantCoeff_apply, map_one, sub_self]
  have nil : n ^ N = 0 := by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 ndir
    rw [hy, mul_pow, ← map_pow]
    have : tr N (PowerSeries.X ^ N) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    rw [this, zero_mul]
  have geo : (r : Trunc N) * ∑ k ∈ range N, n ^ k = 1 := by
    have := mul_geom_sum n N
    rw [nil] at this
    have e : (r : Trunc N) = 1 - n := by rw [hn]; ring
    rw [e]
    linear_combination -this
  have : (↑r⁻¹ : Trunc N) = ∑ k ∈ range N, n ^ k := by
    rw [← mul_one (↑r⁻¹ : Trunc N), ← geo, Units.inv_mul_cancel_left]
  rw [this]
  exact sum_mem fun k _ => pow_mem nG k

/-- **`eq:priv-comm` for the true projections of two words**, as operators: for a coequal pair
whose ratio is on the grid of `p`, `(P - P') g` is on the grid for every input `g`, and so is the
symmetrized commutator, for all monomial inputs `X ^ j`, `X ^ l`. -/
theorem priv_comm_words (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hsA : N = span A) (hsB : N = span B) {p : ℕ}
    (hgrid : ∀ k < N, ¬p ∣ k → coeff k (ratio hA hB) = 0) :
    (∀ g ∈ directions N,
      (properWord hA hsA).P g - (properWord hB hsB).P g ∈ gridRing N p) ∧
    (∀ j, (properWord hA hsA).P (mon N j) - (properWord hB hsB).P (mon N j) ∈ gridRing N p) ∧
    ∀ j l,
      let W := properWord hA hsA
      let W' := properWord hB hsB
      ((W.P (mon N j) - W'.P (mon N j)) * W.P (mon N l)
          - W.P ((W.P (mon N j) - W'.P (mon N j)) * mon N l))
        + ((W.P (mon N l) - W'.P (mon N l)) * W.P (mon N j)
          - W.P ((W.P (mon N l) - W'.P (mon N l)) * mon N j)) ∈ gridRing N p := by
  have N0 : 0 < N := hsA ▸ span_pos hA
  set W := properWord hA hsA with hW
  set W' := properWord hB hsB with hW'
  set r : (Trunc N)ˣ := signalT hB N * (signalT hA N)⁻¹ with hr
  have hu : (W'.u : Trunc N) = r * W.u := by
    change (signalT hB N : Trunc N) = r * (signalT hA N : Trunc N)
    rw [hr, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have rval : (r : Trunc N) = tr N (ratio hA hB) := by
    have h1 : tr N (ratio hA hB) * (signalT hA N : Trunc N) = (signalT hB N : Trunc N) := by
      rw [signalT_val, signalT_val, ← map_mul, ratio_mul]
    rw [hr, Units.val_mul, ← h1, Units.mul_inv_cancel_right]
  have rG : (r : Trunc N) ∈ gridRing N p := fun k hk h => by
    rw [rval, cf_tr hk]
    exact hgrid k hk h
  have riG := inv_mem_gridRing N0 r rG (by
    rw [rval, cf_tr N0, constantCoeff_ratio])
  have hH : ∀ e ∈ directions N, logHeat N e (heatT N) = heatT N * e :=
    fun e he => logHeat_heat N0 he
  have pres : ∀ (e : Trunc N) (k : ℕ), k < N → ∀ x : Trunc N, cf k x = 0 →
      cf k (logHeat N e x) = 0 := fun e k hk x h => by
    rw [cf_logHeat _ _ hk, h, dirK_zero]
  have hI : ∀ e ∈ directions N, ∀ x ∈ directions N, logHeat N e x ∈ directions N :=
    fun e _ x hx => (mem_directions N0 _).2 (pres e 0 N0 x ((mem_directions N0 x).1 hx))
  have hG : ∀ e ∈ directions N, ∀ x ∈ gridRing N p, logHeat N e x ∈ gridRing N p :=
    fun e _ x hx k hk h => pres e k hk x (hx k hk h)
  have hX : ∀ (C : Diagram) (hC : IsConnectedSkew C) (hsC : N = span C),
      ∀ e ∈ directions N, ∀ x ∈ (properWord hC hsC).X, logHeat N e x ∈ (properWord hC hsC).X :=
    fun C hC hsC e _ x hx k hk h => pres e k hk x (hx k hk h)
  have hZ : ∀ (C : Diagram) (hC : IsConnectedSkew C) (hsC : N = span C),
      ∀ e ∈ directions N, ∀ z ∈ (properWord hC hsC).Z, logHeat N e z ∈ (properWord hC hsC).Z := by
    intro C hC hsC e _ z hz i
    have xlt : (Classical.choice (nonempty_seats hC)).properX i < N :=
      hsC ▸ (Classical.choice (nonempty_seats hC)).properX_lt i
    exact pres e _ xlt z (hz i)
  have main := fun (e g : Trunc N) (he : e ∈ directions N) (hg : g ∈ directions N) =>
    private_commutator W W' (gridRing N p) (directions N) r rG riG hu (logHeat N) hH hI
      (hX A hA hsA) (hZ A hA hsA) (hX B hB hsB) (hZ B hB hsB) hG he hg
  have Xdir : directions N = directions N := rfl
  have monI : ∀ j, 0 < j → mon N j ∈ directions N := fun j j0 => by
    refine Ideal.mem_span_singleton.2 ⟨tr N (PowerSeries.X ^ (j - 1)), ?_⟩
    rw [← map_mul, ← pow_succ']
    congr 2
    omega
  -- the input one
  have P1 : ∀ V : ProperWord (Trunc N) (heatT N), V.P 1 = 0 := by
    intro V
    have : V.proj (V.u : Trunc N) = 0 :=
      V.proj_eq_of _ _ V.X.zero_mem (by rw [sub_zero]; exact V.utest)
    rw [ProperWord.P, one_mul, this, zero_mul]
  have Λg : ∀ g ∈ directions N, W.P g - W'.P g ∈ gridRing N p := fun g hg => (main g g hg hg).1
  have Λj : ∀ j, W.P (mon N j) - W'.P (mon N j) ∈ gridRing N p := by
    intro j
    rcases Nat.eq_zero_or_pos j with rfl | j0
    · have : mon N 0 = 1 := by simp only [mon, pow_zero, map_one]
      rw [this, P1, P1, sub_self]
      exact zero_mem _
    · exact Λg _ (monI j j0)
  -- a proper image has no constant term
  have imI : ∀ (C : Diagram) (hC : IsConnectedSkew C) (hsC : N = span C) (x : Trunc N),
      (properWord hC hsC).P x ∈ directions N := by
    intro C hC hsC x
    have h0 : cf 0 ((properWord hC hsC).proj (x * (properWord hC hsC).u)) = 0 :=
      (properWord hC hsC).mem _ 0 N0 fun c => lt_irrefl _ c.2
    rw [mem_directions N0, ProperWord.P, cf_mul N0, sum_range_one, h0, zero_mul]
  have idem : ∀ (V : ProperWord (Trunc N) (heatT N)) x, V.P (V.P x) = V.P x := by
    intro V x
    have h : V.proj (V.P x * V.u) = V.P x * V.u := by
      rw [← V.proj_add_P]
      exact V.proj_eq_of _ _ (V.mem _) (by rw [sub_self, mul_zero]; exact zero_mem _)
    rw [ProperWord.P, h, mul_assoc, Units.mul_inv, mul_one]
  have PΛ : ∀ g ∈ directions N, W.P (W.P g - W'.P g) ∈ gridRing N p := by
    intro g hg
    have h1 := Λg _ (imI B hB hsB g)
    rw [← hW', idem] at h1
    have e : W.P (W.P g - W'.P g) = (W.P g - W'.P g) - (W.P (W'.P g) - W'.P g) := by
      have : W.P (W.P g - W'.P g) = W.P (W.P g) - W.P (W'.P g) := by
        simp only [ProperWord.P, sub_mul, map_sub]
      rw [this, idem]
      ring
    rw [e]
    exact sub_mem (Λg g hg) h1
  refine ⟨Λg, Λj, fun j l => ?_⟩
  change ((W.P (mon N j) - W'.P (mon N j)) * W.P (mon N l)
      - W.P ((W.P (mon N j) - W'.P (mon N j)) * mon N l))
    + ((W.P (mon N l) - W'.P (mon N l)) * W.P (mon N j)
      - W.P ((W.P (mon N l) - W'.P (mon N l)) * mon N j)) ∈ gridRing N p
  have one : mon N 0 = 1 := by simp only [mon, pow_zero, map_one]
  have P0 : W.P 0 = 0 := by simp only [ProperWord.P, zero_mul, map_zero]
  have atOne : ∀ i, ((W.P (mon N 0) - W'.P (mon N 0)) * W.P (mon N i)
          - W.P ((W.P (mon N 0) - W'.P (mon N 0)) * mon N i))
        + ((W.P (mon N i) - W'.P (mon N i)) * W.P (mon N 0)
          - W.P ((W.P (mon N i) - W'.P (mon N i)) * mon N 0)) ∈ gridRing N p := by
    intro i
    rw [one, P1, P1, sub_self, zero_mul, zero_mul, P0, mul_zero, mul_one, sub_self, zero_add,
      zero_sub]
    refine neg_mem ?_
    rcases Nat.eq_zero_or_pos i with rfl | i0
    · rw [one, P1, P1, sub_self, P0]
      exact zero_mem _
    · exact PΛ _ (monI i i0)
  rcases Nat.eq_zero_or_pos j with rfl | j0
  · exact atOne l
  rcases Nat.eq_zero_or_pos l with rfl | l0
  · rw [add_comm]
    exact atOne j
  exact (main _ _ (monI j j0) (monI l l0)).2

/-- **`eq:priv-comm` in the entries.**  With `Λ (k, j)` the entry of `P - P'` and `P (o, x)` that
of `P`, both at output then input: `Λ` vanishes off the rows divisible by `p`, and at every output
`i < N` off the grid the symmetrized commutator vanishes. -/
theorem priv_comm_entries (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hsA : N = span A) (hsB : N = span B) {p : ℕ}
    (hgrid : ∀ k < N, ¬p ∣ k → coeff k (ratio hA hB) = 0) :
    (∀ k < N, ∀ j, ¬p ∣ k → trueEntry hA hsA k j - trueEntry hB hsB k j = 0) ∧
    ∀ j l i, i < N → ¬p ∣ i →
      let Λ := fun k j => trueEntry hA hsA k j - trueEntry hB hsB k j
      let P := trueEntry hA hsA
      ((∑ k ∈ range (i + 1), Λ k j * P (i - k) l) - ∑ k ∈ range N, Λ k j * P i (l + k))
        + ((∑ k ∈ range (i + 1), Λ k l * P (i - k) j)
          - ∑ k ∈ range N, Λ k l * P i (j + k)) = 0 := by
  obtain ⟨-, Λj, comm⟩ := priv_comm_words hA hB hsA hsB hgrid
  refine ⟨fun k hk j h => ?_, fun j l i hi h => ?_⟩
  · have := Λj j k hk h
    rwa [cf_sub hk] at this
  intro Λ P
  have c := comm j l i hi h
  set W := properWord hA hsA with hW
  set W' := properWord hB hsB with hW'
  have Pzero : W.P 0 = 0 := by simp only [ProperWord.P, zero_mul, map_zero]
  have Padd : ∀ x y, W.P (x + y) = W.P x + W.P y := fun x y => by
    simp only [ProperWord.P, add_mul, map_add]
  let Ph : Trunc N →+ Trunc N := AddMonoidHom.mk' W.P Padd
  have entry : ∀ k < N, ∀ j, cf k (W.P (mon N j) - W'.P (mon N j)) = Λ k j := fun k hk j => by
    rw [cf_sub hk]
    rfl
  have half : ∀ j l, cf i ((W.P (mon N j) - W'.P (mon N j)) * W.P (mon N l)
        - W.P ((W.P (mon N j) - W'.P (mon N j)) * mon N l))
      = (∑ k ∈ range (i + 1), Λ k j * P (i - k) l) - ∑ k ∈ range N, Λ k j * P i (l + k) := by
    intro j l
    rw [cf_sub hi, cf_mul hi]
    congr 1
    · refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [entry k (by omega)]
      rfl
    have e : (W.P (mon N j) - W'.P (mon N j)) * mon N l
        = ∑ k ∈ range N, cst N (Λ k j) * mon N (l + k) := by
      conv_lhs => rw [sum_cf_mon (W.P (mon N j) - W'.P (mon N j))]
      rw [sum_mul]
      refine sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [entry k hk, mul_assoc]
      congr 1
      simp only [mon, ← map_mul, ← pow_add, add_comm]
    rw [e]
    change cf i (Ph (∑ k ∈ range N, cst N (Λ k j) * mon N (l + k))) = _
    rw [map_sum]
    have cfsum : ∀ f : ℕ → Trunc N, cf i (∑ k ∈ range N, f k) = ∑ k ∈ range N, cf i (f k) := by
      intro f
      induction (range N) using Finset.induction with
      | empty => simp [cf_zero hi]
      | insert a s ha ih => rw [sum_insert ha, sum_insert ha, cf_add hi, ih]
    rw [cfsum]
    refine sum_congr rfl fun k _ => ?_
    change cf i (W.P (cst N (Λ k j) * mon N (l + k))) = _
    rw [P_cst_mul W (proj_cst_mul hA hsA), cf_cst_mul hi]
    rfl
  rw [cf_add hi, half, half] at c
  exact c

/-- A ratio is on the grid of the divisor of its arrow. -/
theorem coeff_ratio_of_not_dvd (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hsA : N = span A) {k : ℕ} (hk : k < N) (h : ¬gridDivisor hA hB ∣ k) :
    coeff k (ratio hA hB) = 0 := by
  by_contra c
  have k0 : 0 < k := Nat.pos_of_ne_zero fun z => h (z ▸ dvd_zero _)
  exact h (gridDivisor_dvd k0 (by omega) c)

/-- The hypotheses of `priv_comm_entries` hold with `p = 3` for the two composites of span `9`, a
nonrotation pair.  Conditional on three statements of the companion paper, through the grid of
their ratio. -/
theorem priv_comm_witness (hP : Induction.PitchStatement) (hfix : Induction.FixedInnerMarkStatement)
    (hfaith : Induction.FaithfulCompositionStatement) :
    (9 = span Witness.A) ∧ (9 = span Witness.B) ∧ ∀ k < 9, ¬3 ∣ k →
      coeff k (ratio Witness.isConnectedSkew_A Witness.isConnectedSkew_B) = 0 := by
  have sA := Witness.span_A
  have sB : span Witness.B = 9 :=
    (coequal_invariants Witness.isConnectedSkew_A Witness.isConnectedSkew_B
      Witness.cellSchur_eq).1.symm.trans sA
  refine ⟨sA.symm, sB.symm, fun k hk h => ?_⟩
  exact coeff_ratio_of_not_dvd _ _ sA.symm hk fun c =>
    h ((Witness.three_dvd_gridDivisor hP hfix hfaith).1.trans c)

end SkewExistenceAyb.Grids
