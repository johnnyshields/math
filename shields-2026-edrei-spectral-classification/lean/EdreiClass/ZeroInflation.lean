import EdreiClass.Symbol
import EdreiClass.Duality

/-!
# Zero inflation: the coefficient pencil as a mixture with an atom at the origin

Formalizes `shields-2026-edrei-spectral-classification.tex`, §2
«Schoenberg--Edrei symbols, pencils, and principal results» (`sec:setup-main`,
`subsec:setup-pencils` / `rem:zero-inflation`), together with the coefficient
pencil `eq:candD` it deforms.

For a finitely supported Schoenberg--Edrei coefficient sequence (no convergence
hypothesis is then needed, and the disk-of-convergence proviso of the remark is
vacuous) this module proves:

* `FiniteLaw.one_le_value` — `D(r) ≥ 1` for `r ≥ 0`, and `1 ≤ 1 - p + p D(r)`;
* `FiniteLaw.gCoeff_nonneg`, `FiniteLaw.sum_gCoeff`, `FiniteLaw.gpCoeff_nonneg`,
  `FiniteLaw.sum_gpCoeff` — both `G` and `G_p` are probability generating
  functions, with `G_p` having value `1/(1-p+pD(r))` at the origin;
* `FiniteLaw.gVal_eq`, `FiniteLaw.gpVal_eq` — the coefficient sums agree with the
  closed forms `D(ru)/D(r)` and `(1-p+pD(ru))/(1-p+pD(r))` of the remark;
* `FiniteLaw.gpVal_eq_mixture`, `FiniteLaw.wVal_mem_Icc` — the mixture identity
  `G_p = 1 - w(p) + w(p) G` with `w(p) ∈ [0,1]`, and the atom
  `FiniteLaw.gCoeff_zero_pos` of mass `1/D(r) > 0` that `G` puts at the origin;
* `det_toeplitz_scale` — the scaling law: replacing `c_m` by `c_m r^m / S`
  multiplies the staircase Toeplitz determinant `eq:candD` by `r^{kn} S^{-n}`;
* `FiniteLaw.calD_eq_zero_iff`, `FiniteLaw.zeroSet_eq` — the zeros of
  `𝒟_{n,k}` in `[0,1]` are exactly the parameters at which the rank-`k` staircase
  minor of the deformed law vanishes.

The exponent `r^{kn}` claimed by `rem:zero-inflation` is proved, not assumed:
`det_toeplitz_scale` derives it from the row and column factors.

Sorry-free.
-/

open scoped BigOperators

namespace EdreiClass

/-! ### The coefficient pencil `eq:candD` -/

/-- The pencil coefficients of `eq:candD`, extended by `0` to negative indices:
`c_0(p) = 1` and `c_m(p) = p d_m` for `m ≥ 1`. -/
noncomputable def candC (p : ℝ) (d : ℕ → ℝ) : ℤ → ℝ :=
  fun m => if m = 0 then 1 else if 0 < m then p * d m.toNat else 0

@[simp] theorem candC_zero (p : ℝ) (d : ℕ → ℝ) : candC p d 0 = 1 := by
  simp [candC]

theorem candC_natCast_succ (p : ℝ) (d : ℕ → ℝ) (m : ℕ) :
    candC p d ((m + 1 : ℕ) : ℤ) = p * d (m + 1) := by
  unfold candC
  rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  simp

theorem candC_of_neg (p : ℝ) (d : ℕ → ℝ) {m : ℤ} (hm : m < 0) : candC p d m = 0 := by
  unfold candC
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem candC_nonneg (p : ℝ) (d : ℕ → ℝ) (hp : 0 ≤ p) (hd : ∀ m, 0 ≤ d m) (m : ℤ) :
    0 ≤ candC p d m := by
  unfold candC
  split
  · exact zero_le_one
  · split
    · exact mul_nonneg hp (hd _)
    · exact le_rfl

/-! ### Finitely supported Schoenberg--Edrei coefficient sequences

A finitely supported `d` carries all of `rem:zero-inflation` without any
convergence hypothesis: every generating function below is a finite sum, so `r`
ranges over all of `(0, ∞)` rather than a disk. -/

/-- A nonnegative coefficient sequence with `d_0 = 1` and finite support, as
`eq:intro-SE` supplies for a Schoenberg--Edrei symbol with finitely many
parameters. -/
structure FiniteLaw where
  /-- The coefficients `d_n` of the symbol. -/
  d : ℕ → ℝ
  /-- A bound past which the coefficients vanish. -/
  N : ℕ
  /-- Normalization `d_0 = 1` of `eq:SE-symbol`. -/
  d_zero : d 0 = 1
  /-- Nonnegativity, from `eq:intro-SE`. -/
  d_nonneg : ∀ m, 0 ≤ d m
  /-- Finite support. -/
  d_supp : ∀ m, N ≤ m → d m = 0

namespace FiniteLaw

variable (L : FiniteLaw)

theorem pos_N : 0 < L.N := by
  rcases Nat.eq_zero_or_pos L.N with h | h
  · exact absurd (L.d_supp 0 (by omega)) (by rw [L.d_zero]; norm_num)
  · exact h

/-- `D(r) = ∑ d_m r^m`, a finite sum. -/
noncomputable def value (r : ℝ) : ℝ := ∑ m ∈ Finset.range L.N, L.d m * r ^ m

/-- `D(r) ≥ 1` for `r ≥ 0`: the `m = 0` term is `d_0 = 1` and the rest are
nonnegative.  This is the inequality `1 - p + pD(r) ≥ 1` of `rem:zero-inflation`
before the pencil weight is applied. -/
theorem one_le_value {r : ℝ} (hr : 0 ≤ r) : 1 ≤ L.value r := by
  have h0 : (0 : ℕ) ∈ Finset.range L.N := Finset.mem_range.mpr L.pos_N
  have hle : L.d 0 * r ^ 0 ≤ ∑ m ∈ Finset.range L.N, L.d m * r ^ m :=
    Finset.single_le_sum (f := fun m => L.d m * r ^ m)
      (fun i _ => mul_nonneg (L.d_nonneg i) (pow_nonneg hr i)) h0
  rw [L.d_zero] at hle
  simpa [value] using hle

theorem value_pos {r : ℝ} (hr : 0 ≤ r) : 0 < L.value r :=
  lt_of_lt_of_le zero_lt_one (L.one_le_value hr)

/-- The normalizer `S = 1 - p + p D(r)` of `rem:zero-inflation`. -/
noncomputable def sVal (p r : ℝ) : ℝ := 1 - p + p * L.value r

/-- The coefficients of `1 - p + p D(ru)` sum to `1 - p + p D(r) ≥ 1`, which is
why `rem:zero-inflation` normalizes. -/
theorem one_le_sVal {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : 1 ≤ L.sVal p r := by
  have h := L.one_le_value hr
  have : 0 ≤ p * (L.value r - 1) := mul_nonneg hp (by linarith)
  simp only [sVal]
  nlinarith

theorem sVal_pos {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) : 0 < L.sVal p r :=
  lt_of_lt_of_le zero_lt_one (L.one_le_sVal hp hr)

/-- The coefficient sums of `1 - p + p D(ru)`: the pencil `eq:candD` weighted by
`r^m` totals `S`. -/
theorem sum_candC_mul_pow (p r : ℝ) :
    ∑ m ∈ Finset.range L.N, candC p L.d (m : ℤ) * r ^ m = L.sVal p r := by
  obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero L.pos_N.ne'
  have hval : L.value r = (∑ i ∈ Finset.range N', L.d (i + 1) * r ^ (i + 1)) + 1 := by
    rw [value, hN', Finset.sum_range_succ']
    simp [L.d_zero]
  rw [hN', Finset.sum_range_succ']
  have hterm : ∀ i ∈ Finset.range N',
      candC p L.d ((i + 1 : ℕ) : ℤ) * r ^ (i + 1) = p * (L.d (i + 1) * r ^ (i + 1)) := by
    intro i _
    rw [candC_natCast_succ]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  simp only [sVal, hval, Nat.cast_zero, candC_zero, pow_zero, mul_one]
  ring

/-! ### `G` and `G_p` are probability generating functions -/

/-- The coefficients of `G(u) = D(ru)/D(r)`. -/
noncomputable def gCoeff (r : ℝ) (m : ℕ) : ℝ := L.d m * r ^ m / L.value r

/-- The coefficients of `G_p(u) = (1 - p + p D(ru))/(1 - p + p D(r))`.  These are
exactly `c_m(p) r^m / S` for the pencil `eq:candD`. -/
noncomputable def gpCoeff (p r : ℝ) (m : ℕ) : ℝ :=
  candC p L.d (m : ℤ) * r ^ m / L.sVal p r

theorem gCoeff_nonneg {r : ℝ} (hr : 0 ≤ r) (m : ℕ) : 0 ≤ L.gCoeff r m :=
  div_nonneg (mul_nonneg (L.d_nonneg m) (pow_nonneg hr m)) (L.value_pos hr).le

theorem gpCoeff_nonneg {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (m : ℕ) : 0 ≤ L.gpCoeff p r m :=
  div_nonneg (mul_nonneg (candC_nonneg p L.d hp L.d_nonneg _) (pow_nonneg hr m))
    (L.sVal_pos hp hr).le

theorem sum_gCoeff {r : ℝ} (hr : 0 ≤ r) : ∑ m ∈ Finset.range L.N, L.gCoeff r m = 1 := by
  simp only [gCoeff, ← Finset.sum_div]
  rw [← value]
  exact div_self (L.value_pos hr).ne'

theorem sum_gpCoeff {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    ∑ m ∈ Finset.range L.N, L.gpCoeff p r m = 1 := by
  simp only [gpCoeff, ← Finset.sum_div]
  rw [L.sum_candC_mul_pow p r]
  exact div_self (L.sVal_pos hp hr).ne'

/-- The mass `G` puts at the origin: `1/D(r) > 0`, so the mixed-in component of
`rem:zero-inflation` is not supported away from the origin. -/
theorem gCoeff_zero (r : ℝ) : L.gCoeff r 0 = 1 / L.value r := by
  simp [gCoeff, L.d_zero]

theorem gCoeff_zero_pos {r : ℝ} (hr : 0 ≤ r) : 0 < L.gCoeff r 0 := by
  rw [L.gCoeff_zero]
  exact one_div_pos.mpr (L.value_pos hr)

/-- The `m = 0` coefficient of `G_p`, which is `1/S` and not `1`: the numerator
contributes `1 - p + p d_0 = 1`. -/
theorem gpCoeff_zero (p r : ℝ) : L.gpCoeff p r 0 = 1 / L.sVal p r := by
  simp [gpCoeff]

theorem gpCoeff_succ (p r : ℝ) (m : ℕ) :
    L.gpCoeff p r (m + 1) = p * L.d (m + 1) * r ^ (m + 1) / L.sVal p r := by
  rw [gpCoeff, candC_natCast_succ]

/-! ### The closed forms of `rem:zero-inflation` -/

/-- `G(u)` as a coefficient sum. -/
noncomputable def gVal (r u : ℝ) : ℝ := ∑ m ∈ Finset.range L.N, L.gCoeff r m * u ^ m

/-- `G_p(u)` as a coefficient sum. -/
noncomputable def gpVal (p r u : ℝ) : ℝ := ∑ m ∈ Finset.range L.N, L.gpCoeff p r m * u ^ m

/-- The coefficient sum agrees with the closed form `G(u) = D(ru)/D(r)`. -/
theorem gVal_eq (r u : ℝ) : L.gVal r u = L.value (r * u) / L.value r := by
  simp only [gVal, gCoeff, value, Finset.sum_div, div_mul_eq_mul_div]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]
  ring

/-- The coefficient sum agrees with the closed form
`G_p(u) = (1 - p + p D(ru))/(1 - p + p D(r))`. -/
theorem gpVal_eq (p r u : ℝ) : L.gpVal p r u = L.sVal p (r * u) / L.sVal p r := by
  have h : ∑ m ∈ Finset.range L.N, candC p L.d (m : ℤ) * (r * u) ^ m = L.sVal p (r * u) :=
    L.sum_candC_mul_pow p (r * u)
  simp only [gpVal, gpCoeff, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_pow]
  ring

/-! ### The mixture identity -/

/-- The mixing weight `w(p) = p D(r) / (1 - p + p D(r))`. -/
noncomputable def wVal (p r : ℝ) : ℝ := p * L.value r / L.sVal p r

theorem wVal_mem_Icc {p r : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : 0 ≤ r) :
    L.wVal p r ∈ Set.Icc (0 : ℝ) 1 := by
  have hS := L.sVal_pos hp0 hr
  have hV := L.value_pos hr
  constructor
  · exact div_nonneg (mul_nonneg hp0 hV.le) hS.le
  · rw [wVal, div_le_one hS]
    simp only [sVal]
    linarith

/-- At the origin the pencil coefficient is the mixture of an atom of weight
`1 - w(p)` with the `G`-coefficient. -/
theorem gpCoeff_zero_eq_mixture {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) :
    L.gpCoeff p r 0 = 1 - L.wVal p r + L.wVal p r * L.gCoeff r 0 := by
  have hS := (L.sVal_pos hp hr).ne'
  have hV := (L.value_pos hr).ne'
  rw [L.gpCoeff_zero, L.gCoeff_zero, wVal]
  field_simp
  simp only [sVal]
  ring

/-- Away from the origin the pencil coefficient is `w(p)` times the
`G`-coefficient. -/
theorem gpCoeff_succ_eq_mixture {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (m : ℕ) :
    L.gpCoeff p r (m + 1) = L.wVal p r * L.gCoeff r (m + 1) := by
  have hS := (L.sVal_pos hp hr).ne'
  have hV := (L.value_pos hr).ne'
  rw [L.gpCoeff_succ, gCoeff, wVal]
  field_simp

/-- `G_p = 1 - w(p) + w(p) G` of `rem:zero-inflation`: after normalization the
coefficient pencil `eq:candD` is the law of `G` mixed with an atom at the origin
of weight `1 - w(p)`. -/
theorem gpVal_eq_mixture {p r : ℝ} (hp : 0 ≤ p) (hr : 0 ≤ r) (u : ℝ) :
    L.gpVal p r u = 1 - L.wVal p r + L.wVal p r * L.gVal r u := by
  obtain ⟨N', hN'⟩ := Nat.exists_eq_succ_of_ne_zero L.pos_N.ne'
  have hg : L.gVal r u = (∑ i ∈ Finset.range N', L.gCoeff r (i + 1) * u ^ (i + 1))
      + L.gCoeff r 0 := by
    rw [gVal, hN', Finset.sum_range_succ']
    simp
  rw [gpVal, hN', Finset.sum_range_succ']
  have hterm : ∀ i ∈ Finset.range N', L.gpCoeff p r (i + 1) * u ^ (i + 1)
      = L.wVal p r * (L.gCoeff r (i + 1) * u ^ (i + 1)) := by
    intro i _
    rw [L.gpCoeff_succ_eq_mixture hp hr]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hg,
    show ((0 : ℕ) : ℕ) = 0 from rfl, pow_zero, mul_one,
    L.gpCoeff_zero_eq_mixture hp hr]
  ring

/-! ### The determinant scaling law -/

end FiniteLaw

private theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) {r : ℝ} (hr : r ≠ 0)
    (f : ι → ℤ) : ∏ i ∈ s, r ^ f i = r ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hr, ih]

/-- The scaling law of `rem:zero-inflation`.  Replacing the coefficient sequence
`c` of `eq:candD` by `c_m r^m / S` multiplies the `n × n` staircase Toeplitz
determinant of rank `k` by `r^{kn} S^{-n}`.

The exponent is forced: entry `(i,j)` acquires `r^{k+j-i}`, and factoring
`r^{-i}/S` out of row `i` and `r^{k+j}` out of column `j` leaves
`r^{-T} · r^{nk+T} S^{-n}` with `T = ∑_{i<n} i`, which is `r^{kn} S^{-n}`.

No hypothesis on `S` is needed: the `S^{-1}` factors out of each of the `n` rows
whether or not it is invertible. -/
theorem det_toeplitz_scale (c : ℤ → ℝ) {r S : ℝ} (hr : r ≠ 0) (k n : ℕ) :
    (toeplitz (fun m => c m * r ^ m / S) k n).det
      = r ^ (k * n) / S ^ n * (toeplitz c k n).det := by
  classical
  set T : ℤ := ∑ i : Fin n, (i.val : ℤ) with hT
  set A : Matrix (Fin n) (Fin n) ℝ := toeplitz c k n with hA
  have key : toeplitz (fun m => c m * r ^ m / S) k n
      = Matrix.of fun i j : Fin n => (r ^ (-(i.val : ℤ)) / S) *
          ((Matrix.of fun i j : Fin n => r ^ ((k : ℤ) + (j.val : ℤ)) * A i j) i j) := by
    ext i j
    simp only [toeplitz, Matrix.of_apply, hA]
    rw [show ((k : ℤ) + (j.val : ℤ) - (i.val : ℤ))
        = ((k : ℤ) + (j.val : ℤ)) + (-(i.val : ℤ)) by ring, zpow_add₀ hr]
    ring
  rw [key, Matrix.det_mul_column, Matrix.det_mul_row]
  have h1 : (∏ i : Fin n, r ^ (-(i.val : ℤ)) / S) = r ^ (-T) / S ^ n := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      prod_zpow_eq_zpow_sum _ hr]
    congr 2
    rw [hT, ← Finset.sum_neg_distrib]
  have h2 : (∏ j : Fin n, r ^ ((k : ℤ) + (j.val : ℤ))) = r ^ ((n : ℤ) * k + T) := by
    rw [prod_zpow_eq_zpow_sum _ hr]
    congr 1
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hT]
  have hz : r ^ (-T) * r ^ ((n : ℤ) * k + T) = r ^ (k * n) := by
    rw [← zpow_add₀ hr, show (-T + ((n : ℤ) * k + T)) = ((k * n : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  rw [h1, h2, show r ^ (-T) / S ^ n * (r ^ ((n : ℤ) * k + T) * A.det)
      = (r ^ (-T) * r ^ ((n : ℤ) * k + T)) / S ^ n * A.det by ring, hz]

/-- The scaling factor is positive, so the deformation moves no zeros. -/
theorem det_toeplitz_scale_eq_zero_iff (c : ℤ → ℝ) {r S : ℝ} (hr : 0 < r) (hS : 0 < S)
    (k n : ℕ) :
    (toeplitz (fun m => c m * r ^ m / S) k n).det = 0 ↔ (toeplitz c k n).det = 0 := by
  have hpos : 0 < r ^ (k * n) / S ^ n := by positivity
  rw [det_toeplitz_scale c hr.ne', mul_eq_zero]
  simp [hpos.ne']

namespace FiniteLaw

variable (L : FiniteLaw)

/-- The paper's `𝒟_{n,k}(p) = det[c_{k+j-i}(p)]_{i,j=0}^{n-1}` of `eq:candD`. -/
noncomputable def calD (p : ℝ) (n k : ℕ) : ℝ := (toeplitz (candC p L.d) k n).det

/-- The coefficients of the deformed law, as a two-sided sequence. -/
noncomputable def deformedCoeff (p r : ℝ) : ℤ → ℝ :=
  fun m => candC p L.d m * r ^ m / L.sVal p r

/-- On nonnegative indices the deformed coefficients are exactly the coefficients
of `G_p`. -/
theorem deformedCoeff_natCast (p r : ℝ) (m : ℕ) :
    L.deformedCoeff p r (m : ℤ) = L.gpCoeff p r m := by
  rw [deformedCoeff, gpCoeff, zpow_natCast]

/-- Passing from `c_m(p)` to the coefficients of `G_p` multiplies `𝒟_{n,k}(p)` by
`r^{kn}(1 - p + p D(r))^{-n} > 0`, exactly as `rem:zero-inflation` states. -/
theorem det_deformed_eq (p : ℝ) {r : ℝ} (hr : 0 < r) (n k : ℕ) :
    (toeplitz (L.deformedCoeff p r) k n).det
      = r ^ (k * n) / (L.sVal p r) ^ n * L.calD p n k :=
  det_toeplitz_scale _ hr.ne' k n

/-- Consequently `𝒟_{n,k}` vanishes exactly where the rank-`k` staircase Toeplitz
minor of the deformed law does. -/
theorem calD_eq_zero_iff {p r : ℝ} (hp : 0 ≤ p) (hr : 0 < r) (n k : ℕ) :
    L.calD p n k = 0 ↔ (toeplitz (L.deformedCoeff p r) k n).det = 0 :=
  (det_toeplitz_scale_eq_zero_iff _ hr (L.sVal_pos hp hr.le) k n).symm

/-- The zeros of `𝒟_{n,k}` in `[0,1]` are exactly the parameters at which the
rank-`k` staircase Toeplitz minor of the deformed law vanishes. -/
theorem zeroSet_eq {r : ℝ} (hr : 0 < r) (n k : ℕ) :
    {p ∈ Set.Icc (0 : ℝ) 1 | L.calD p n k = 0}
      = {p ∈ Set.Icc (0 : ℝ) 1 | (toeplitz (L.deformedCoeff p r) k n).det = 0} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, (L.calD_eq_zero_iff hp.1 hr n k).mp h⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, (L.calD_eq_zero_iff hp.1 hr n k).mpr h⟩

end FiniteLaw

end EdreiClass
