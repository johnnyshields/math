/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.MinimumModulusBands

/-!
# The arithmetic behind the minimum modulus

Formalizes the two quantitative inputs that turn
`MinimumModulusBands.log_norm_canonicalProduct_ge` into an order-`< 1` bound, which is what
Hadamard's constancy step in `thm:ML-spectrum` consumes.  Both are arithmetic; neither touches
complex analysis.

* **The middle band is short.**  From `(cj)^m ≤ w_j` a zero below `2R` forces
  `j < (2R)^{1/m}/c`, so the band is contained in a `Finset.range` of that size —
  `band_subset_range`, `card_band_le`.  The count is therefore `O(R^{1/m})`, and `R^{1/m}\log R`
  is `o(R)` for `m ≥ 2`, which is what the middle band costs.

* **The far tail is small.**  `∑_{j≥n}j^{-2} ≤ (n-1)^{-1}` by telescoping
  `j^{-2} ≤ (j-1)^{-1} - j^{-1}` — `tsum_inv_sq_shift_le`.  Against `(cj)^m ≤ w_j` with `m ≥ 2`
  this makes `∑_{w_j ≥ 2R}w_j^{-1}` decay like `R^{-1/m}`, so the far band costs
  `2R·O(R^{-1/m}) = O(R^{1-1/m})`, and `1 - 1/m ≤ 1/2 < 1`.

The far-band bound of `log_norm_canonicalProduct_ge` is stated against the *whole* reciprocal
sum, which is only `O(R)`; `tsum_farRecip_le` is the sharpening to the tail, which is what makes
the exponent less than one.

Sorry-free.
-/

open Metric Filter Topology

namespace NewtonBoundary

/-! ### The far tail of a `p`-series -/

/-- The telescoping step: `(k+n)^{-2} ≤ (k+n-1)^{-1} - (k+n)^{-1}` for `n ≥ 2`. -/
theorem inv_sq_le_telescope {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    ((((k + n : ℕ) : ℝ)) ^ 2)⁻¹
      ≤ (((k + n - 1 : ℕ) : ℝ))⁻¹ - (((k + 1 + n - 1 : ℕ) : ℝ))⁻¹ := by
  have hA1 : 1 ≤ k + n - 1 := by omega
  have hsucc : k + n = (k + n - 1) + 1 := by omega
  have hsucc' : k + 1 + n - 1 = (k + n - 1) + 1 := by omega
  set A : ℕ := k + n - 1 with hA
  have hApos : (0 : ℝ) < (A : ℝ) := by
    have : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA1
    linarith
  have hA1pos : (0 : ℝ) < ((A : ℝ) + 1) := by linarith
  rw [hsucc, hsucc']
  push_cast
  have key : ((A : ℝ))⁻¹ - ((A : ℝ) + 1)⁻¹ = (((A : ℝ)) * ((A : ℝ) + 1))⁻¹ := by
    field_simp
    ring
  rw [key, inv_le_inv₀ (by positivity) (by positivity)]
  nlinarith

/-- **The tail of `∑ j^{-2}`.**  `∑_{k}(k+n)^{-2} ≤ (n-1)^{-1}`, by telescoping. -/
theorem tsum_inv_sq_shift_le {n : ℕ} (hn : 2 ≤ n) :
    ∑' k : ℕ, ((((k + n : ℕ) : ℝ)) ^ 2)⁻¹ ≤ (((n - 1 : ℕ) : ℝ))⁻¹ := by
  have hnn : ∀ k : ℕ, (0 : ℝ) ≤ ((((k + n : ℕ) : ℝ)) ^ 2)⁻¹ := fun k => by positivity
  refine Real.tsum_le_of_sum_range_le hnn fun N => ?_
  have hstep : ∀ k ∈ Finset.range N, ((((k + n : ℕ) : ℝ)) ^ 2)⁻¹
      ≤ (((k + n - 1 : ℕ) : ℝ))⁻¹ - (((k + 1 + n - 1 : ℕ) : ℝ))⁻¹ :=
    fun k _ => inv_sq_le_telescope hn k
  refine le_trans (Finset.sum_le_sum hstep) ?_
  have htel : ∑ k ∈ Finset.range N,
      ((((k + n - 1 : ℕ) : ℝ))⁻¹ - (((k + 1 + n - 1 : ℕ) : ℝ))⁻¹)
        = (((0 + n - 1 : ℕ) : ℝ))⁻¹ - (((N + n - 1 : ℕ) : ℝ))⁻¹ :=
    Finset.sum_range_sub' (fun k => (((k + n - 1 : ℕ) : ℝ))⁻¹) N
  rw [htel]
  have hpos : (0 : ℝ) ≤ (((N + n - 1 : ℕ) : ℝ))⁻¹ := by positivity
  have hz : (0 + n - 1 : ℕ) = n - 1 := by omega
  rw [hz]
  linarith

/-! ### From an eventual growth bound to a global one -/

/-- **An eventual growth bound is a global one, after shrinking the constant.**  The alignment
of the cited enumeration holds only for large `j`, while every consumer here wants `(cj)^m ≤ w_j`
for all `j`; the finitely many exceptional indices are absorbed by taking the constant below
`w_j^{1/m}/j` on each of them, which is positive because the zeros are. -/
theorem exists_global_growth {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hm : 1 ≤ m) (hev : ∀ᶠ j : ℕ in atTop, (c * (j : ℝ)) ^ m ≤ w j) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ j : ℕ, (c' * (j : ℝ)) ^ m ≤ w j := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
  set J' : ℕ := max J 1 with hJ'def
  have hJ'1 : 1 ≤ J' := le_max_right _ _
  set q : ℕ → ℝ := fun j : ℕ => (w j) ^ ((m : ℝ)⁻¹) / (j : ℝ) with hqdef
  have hne : (Finset.Icc 1 J').Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_refl 1, hJ'1⟩⟩
  set c' : ℝ := min c ((Finset.Icc 1 J').inf' hne q) with hc'def
  have hqpos : ∀ j ∈ Finset.Icc 1 J', 0 < q j := by
    intro j hj
    have h1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast h1
    exact div_pos (Real.rpow_pos_of_pos (hpos j) _) hjR
  have hc'pos : 0 < c' := lt_min hc ((Finset.lt_inf'_iff hne).mpr hqpos)
  refine ⟨c', hc'pos, fun j => ?_⟩
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · have hz : (c' * ((0 : ℕ) : ℝ)) ^ m = 0 := by
      rw [Nat.cast_zero, mul_zero, zero_pow (by omega : m ≠ 0)]
    rw [hz]
    exact (hpos 0).le
  have hjR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj1
  have hnn : (0 : ℝ) ≤ c' * (j : ℝ) := mul_nonneg hc'pos.le hjR.le
  by_cases hjJ : j ≤ J'
  · have hmem : j ∈ Finset.Icc 1 J' := Finset.mem_Icc.mpr ⟨hj1, hjJ⟩
    have hle : c' ≤ q j := le_trans (min_le_right _ _) (Finset.inf'_le _ hmem)
    rw [hqdef, le_div_iff₀ hjR] at hle
    calc (c' * (j : ℝ)) ^ m ≤ ((w j) ^ ((m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ hnn hle m
      _ = w j := Real.rpow_inv_natCast_pow (hpos j).le (by omega)
  · have hjge : J ≤ j := le_trans (le_max_left J 1) (le_of_not_ge hjJ)
    have hcc : c' * (j : ℝ) ≤ c * (j : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hjR.le
    exact le_trans (pow_le_pow_left₀ hnn hcc m) (hJ j hjge)

/-- The reciprocals of a sequence growing like `j^m` with `m ≥ 2` are summable, by comparison
with `∑ j^{-2}`. -/
theorem summable_inv_of_growth {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j) {c : ℝ} (hc : 0 < c) {m : ℕ}
    (hm : 2 ≤ m) (hgrow : ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j) :
    Summable fun j => (w j)⁻¹ := by
  have hbase : Summable fun k : ℕ => ((c ^ m)⁻¹) * ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
    have h0 : Summable fun j : ℕ => (((j : ℝ)) ^ 2)⁻¹ :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    exact ((h0.comp_injective (add_left_injective 1)).mul_left _)
  refine (summable_nat_add_iff 1).mp (hbase.of_nonneg_of_le (fun k => ?_) fun k => ?_)
  · exact le_of_lt (inv_pos.mpr (hpos (k + 1)))
  · have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have : (1 : ℕ) ≤ k + 1 := by omega
      exact_mod_cast this
    have hcm : (0 : ℝ) < (c * ((k + 1 : ℕ) : ℝ)) ^ m := by positivity
    have hsq : ((((k + 1 : ℕ) : ℝ)) ^ 2) ≤ ((((k + 1 : ℕ) : ℝ)) ^ m) := pow_le_pow_right₀ hk1 hm
    have hsplit : ((c * ((k + 1 : ℕ) : ℝ)) ^ m)⁻¹
        = ((c ^ m)⁻¹) * ((((k + 1 : ℕ) : ℝ)) ^ m)⁻¹ := by rw [mul_pow, mul_inv]
    calc (w (k + 1))⁻¹ ≤ ((c * ((k + 1 : ℕ) : ℝ)) ^ m)⁻¹ := inv_anti₀ hcm (hgrow (k + 1))
      _ = ((c ^ m)⁻¹) * ((((k + 1 : ℕ) : ℝ)) ^ m)⁻¹ := hsplit
      _ ≤ ((c ^ m)⁻¹) * ((((k + 1 : ℕ) : ℝ)) ^ 2)⁻¹ := by
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hsq) (by positivity)

/-! ### The middle band is short -/

/-- **The index bound.**  A zero below `S` forces `j < S^{1/m}/c`: the growth `(cj)^m ≤ w_j` is
the only input, and it is used in this one place. -/
theorem index_lt_ceil {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (hgrow : ∀ j : ℕ, (c * j) ^ m ≤ w j) {S : ℝ} (hS : 0 ≤ S) {j : ℕ} (hj : w j < S) :
    j < ⌈S ^ ((m : ℝ)⁻¹) / c⌉₊ := by
  by_contra hcon
  have hle : ((⌈S ^ ((m : ℝ)⁻¹) / c⌉₊ : ℕ) : ℝ) ≤ (j : ℝ) := by
    exact_mod_cast Nat.not_lt.mp hcon
  have hceil : S ^ ((m : ℝ)⁻¹) / c ≤ (j : ℝ) := le_trans (Nat.le_ceil _) hle
  have hmul : S ^ ((m : ℝ)⁻¹) ≤ c * (j : ℝ) := by
    rw [div_le_iff₀ hc] at hceil
    linarith [hceil]
  have hbase : (0 : ℝ) ≤ S ^ ((m : ℝ)⁻¹) := Real.rpow_nonneg hS _
  have hpow : (S ^ ((m : ℝ)⁻¹)) ^ m ≤ (c * (j : ℝ)) ^ m := pow_le_pow_left₀ hbase hmul m
  rw [Real.rpow_inv_natCast_pow hS (by omega : m ≠ 0)] at hpow
  linarith [hgrow j]

/-- **The band count.**  A zero below `2R` forces a small index, so the middle band sits inside
a `Finset.range` of size `⌈(2R)^{1/m}/c⌉`. -/
theorem band_subset_range {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (hgrow : ∀ j : ℕ, (c * j) ^ m ≤ w j) {R : ℝ} (hR : 0 < R) {j : ℕ} (hj : w j < 2 * R) :
    j < ⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ :=
  index_lt_ceil hc hm hgrow (by linarith) hj

/-- The band's cardinality, as the bound the minimum modulus consumes. -/
theorem card_band_le {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 1 ≤ m)
    (hgrow : ∀ j : ℕ, (c * j) ^ m ≤ w j) {R : ℝ} (hR : 0 < R) :
    ∀ j, ¬ (w j ≤ R / 2) → ¬ (2 * R ≤ w j) →
      j ∈ Finset.range ⌈(2 * R) ^ ((m : ℝ)⁻¹) / c⌉₊ := by
  intro j _ hB
  exact Finset.mem_range.mpr (band_subset_range hc hm hgrow hR (lt_of_not_ge hB))

/-! ### The far band's reciprocal sum -/

/-- **The far tail, sharpened.**  Splitting the index range at any `j₁ ≥ 2`, the far band's
reciprocal sum is at most `j₁/(2R) + (c^m)^{-1}(j₁-1)^{-1}`: below `j₁` each term is at most
`(2R)^{-1}`, and above it the growth `(cj)^m ≤ w_j` with `m ≥ 2` puts the tail under a
`p`-series.  Taking `j₁ ≈ √R` makes the whole thing `O(R^{-1/2})`, so the far band costs
`2R·O(R^{-1/2}) = O(R^{1/2})` — an exponent below one, which is what
`log_norm_canonicalProduct_ge`'s use of the *whole* reciprocal sum could not give.  Only the
lower growth bound is used; no upper bound on `w_j` is needed. -/
theorem tsum_farRecip_le {w : ℕ → ℝ} {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m)
    (hpos : ∀ j, 0 < w j) (hgrow : ∀ j : ℕ, (c * j) ^ m ≤ w j)
    (hsum : Summable fun j => (w j)⁻¹) {R : ℝ} (hR : 0 < R) {j₁ : ℕ} (hj₁ : 2 ≤ j₁) :
    ∑' j, farRecip w R j ≤ (j₁ : ℝ) / (2 * R) + ((c ^ m)⁻¹) * (((j₁ - 1 : ℕ) : ℝ))⁻¹ := by
  have hfsum : Summable (farRecip w R) := summable_farRecip hpos hsum
  rw [← hfsum.sum_add_tsum_nat_add j₁]
  have hhead : ∑ i ∈ Finset.range j₁, farRecip w R i ≤ (j₁ : ℝ) / (2 * R) := by
    have hle : ∀ i ∈ Finset.range j₁, farRecip w R i ≤ (2 * R)⁻¹ := by
      intro i _
      rw [farRecip]
      split_ifs with h
      · exact inv_anti₀ (by linarith) h
      · exact le_of_lt (inv_pos.mpr (by linarith))
    refine le_trans (Finset.sum_le_sum hle) ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [div_eq_mul_inv]
  have htail : ∑' k : ℕ, farRecip w R (k + j₁)
      ≤ ((c ^ m)⁻¹) * (((j₁ - 1 : ℕ) : ℝ))⁻¹ := by
    have hmaj : ∀ k : ℕ, farRecip w R (k + j₁)
        ≤ ((c ^ m)⁻¹) * ((((k + j₁ : ℕ) : ℝ)) ^ 2)⁻¹ := by
      intro k
      have hkpos : (1 : ℝ) ≤ ((k + j₁ : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ k + j₁ := by omega
        exact_mod_cast this
      have hcm : (0 : ℝ) < (c * ((k + j₁ : ℕ) : ℝ)) ^ m := by positivity
      have hsq : ((((k + j₁ : ℕ) : ℝ)) ^ 2) ≤ ((((k + j₁ : ℕ) : ℝ)) ^ m) :=
        pow_le_pow_right₀ hkpos hm
      have hsplit : ((c * ((k + j₁ : ℕ) : ℝ)) ^ m)⁻¹
          = ((c ^ m)⁻¹) * ((((k + j₁ : ℕ) : ℝ)) ^ m)⁻¹ := by
        rw [mul_pow, mul_inv]
      have hstep : ((c * ((k + j₁ : ℕ) : ℝ)) ^ m)⁻¹
          ≤ ((c ^ m)⁻¹) * ((((k + j₁ : ℕ) : ℝ)) ^ 2)⁻¹ := by
        rw [hsplit]
        have hcpos : (0 : ℝ) < (c ^ m)⁻¹ := by positivity
        refine mul_le_mul_of_nonneg_left ?_ hcpos.le
        exact inv_anti₀ (by positivity) hsq
      refine le_trans ?_ hstep
      rw [farRecip]
      split_ifs with h
      · exact inv_anti₀ hcm (hgrow (k + j₁))
      · exact le_of_lt (inv_pos.mpr hcm)
    have hsumsq : Summable fun k : ℕ => ((c ^ m)⁻¹) * ((((k + j₁ : ℕ) : ℝ)) ^ 2)⁻¹ := by
      have h0 : Summable fun j : ℕ => (((j : ℝ)) ^ 2)⁻¹ :=
        Real.summable_nat_pow_inv.mpr (by norm_num)
      exact ((h0.comp_injective (add_left_injective j₁)).mul_left _)
    refine le_trans ((hfsum.comp_injective (add_left_injective j₁)).tsum_le_tsum hmaj hsumsq) ?_
    rw [tsum_mul_left]
    have := tsum_inv_sq_shift_le (n := j₁) hj₁
    have hcpos : (0 : ℝ) < (c ^ m)⁻¹ := by positivity
    exact mul_le_mul_of_nonneg_left this hcpos.le
  linarith

end NewtonBoundary
