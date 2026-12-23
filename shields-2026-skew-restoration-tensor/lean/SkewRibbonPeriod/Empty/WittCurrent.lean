-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/WittCurrent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/WittCurrent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/WittCurrent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.GradientProduct
import SkewRibbonPeriod.Response.ClockCommutators

/-!
# The Witt operator on the normalized function as a coefficient sum

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, `prop:empty-exit`, `μ = 1`), the passage from the annihilator `𝓛_s f = 0` to the
endpoint currents, through `eq:gradient-product`.

With `f = f_S = h_N - w A⁻¹ b` and `𝓛_s = V_s - (N - s) δ_s` (`clockDer s (N - s)`), which sends
`h_z` to `(z - N) h_{z-s}`, the extension of `𝓛_s` to the fraction field satisfies
`𝓛_s f = ∑_{k=0}^{N} (k - N) h_{k-s} [z^{N-k}] (R_S L_S)`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix

variable {n : ℕ} (I C : Fin n → ℤ) (N : ℤ)

/-- The Witt operator on the fraction field. -/
noncomputable def wittK (s : ℕ) : Derivation ℚ LamK LamK :=
  fracDer (clockDer s ((N - s : ℤ) : ℚ))

theorem wittK_iota_hh {s : ℕ} (hs : 1 ≤ s) (z : ℤ) :
    wittK N s (iota (hh z)) = ((z - N : ℤ) : ℚ) • iota (hh (z - s)) := by
  unfold wittK
  rw [fracDer_algebraMap, clockDer_hh hs]
  have : ∀ (q : ℚ) (x : Lambda), iota (q • x) = q • iota x := fun q x => by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
  rw [this]
  congr 2
  push_cast; ring

/-- The coefficient of the Witt operator at an index `z` vanishes unless `s < z ≤ N`'s window. -/
theorem wittK_coeff_zero {s : ℕ} (hs : 1 ≤ s) {z : ℤ} (hz : z ≤ 0) :
    wittK N s (iota (hh z)) = 0 := by
  rw [wittK_iota_hh N hs, hh_of_neg (by omega)]
  simp

/-- The entry-sum form of a derivation of the Schur complement with `D (ι h_z) = φ z`. -/
noncomputable def schurSum (φ : ℤ → LamK) : LamK :=
  φ N - ∑ j, φ (N - C j) * srcU I C j - ∑ i, srcV I C N i * φ (I i)
    + ∑ i, ∑ j, srcV I C N i * φ (I i - C j) * srcU I C j

/-- A derivation sending `ι h_z` to `φ z` differentiates the normalized function by `schurSum φ`. -/
theorem derivation_srcF (D : Derivation ℚ LamK LamK) (φ : ℤ → LamK)
    (hD : ∀ z, D (iota (hh z)) = φ z) (hκ : (jtMatrix I C).det ≠ 0) :
    D (srcF I C N) = schurSum I C N φ := by
  have hM := srcMat_unit I C hκ
  unfold srcF
  rw [derivation_schur_complement D (srcMat I C) hM (srcW C N) (srcB I) (iota (hh N)), hD]
  have hDe : ∀ i j, D ((srcMat I C) i j) = φ (I i - C j) := by
    intro i j
    simp only [srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply]
    rw [hD]
  have h1 : (fun i => D (srcW C N i)) ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ srcB I)
      = ∑ j, φ (N - C j) * srcU I C j := by
    simp only [dotProduct, srcW, hD, srcU]
  have h2 : srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ (fun i => D (srcB I i)))
      = ∑ i, srcV I C N i * φ (I i) := by
    rw [Matrix.dotProduct_mulVec]
    simp only [dotProduct, srcB, hD, srcV]
  have h3 : srcW C N ⬝ᵥ ((srcMat I C)⁻¹ *ᵥ (((srcMat I C).map fun x => D x) *ᵥ
      ((srcMat I C)⁻¹ *ᵥ srcB I)))
      = ∑ i, ∑ j, srcV I C N i * φ (I i - C j) * srcU I C j := by
    rw [Matrix.dotProduct_mulVec]
    change srcV I C N ⬝ᵥ (((srcMat I C).map fun x => D x) *ᵥ srcU I C) = _
    simp only [dotProduct, mulVec, Matrix.map_apply, hDe, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1, h2, h3]
  unfold schurSum
  ring

/-- Summing an indicator against `φ` over `k ∈ [1, N]` evaluates `φ`, when `φ` vanishes at
non-positive arguments. -/
theorem sum_indicator (φ : ℤ → LamK) (hφ : ∀ z, z ≤ 0 → φ z = 0) {z : ℤ} (hz : z ≤ N) (x : LamK) :
    ∑ k ∈ Finset.Icc 1 N.toNat, (if z = (k : ℤ) then φ k * x else 0) = φ z * x := by
  by_cases h1 : 1 ≤ z
  · rw [Finset.sum_eq_single z.toNat]
    · rw [if_pos (by omega), Int.toNat_of_nonneg (by omega)]
    · intro b _ hb
      rw [if_neg]; omega
    · intro hn
      exfalso; apply hn
      rw [Finset.mem_Icc]; omega
  · rw [hφ z (by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [if_neg]; omega

/-- The Witt operator on the normalized function as the weighted sum of its partial derivatives:
`𝓛_s f = ∑_{k=1}^{N} (k - N) h_{k-s} ∂_{h_k} f`. -/
theorem wittK_srcF_eq_sum {s : ℕ} (hs : 1 ≤ s) (hκ : (jtMatrix I C).det ≠ 0)
    (hC : ∀ j, 0 ≤ C j) (hI : ∀ i, I i ≤ N) :
    wittK N s (srcF I C N) =
      ∑ k ∈ Finset.Icc 1 N.toNat,
        wittK N s (iota (hh (k : ℤ))) * gradK (Nat.toPNat' k) (srcF I C N) := by
  set φ : ℤ → LamK := fun z => wittK N s (iota (hh z)) with hφdef
  have hφ0 : ∀ z, z ≤ 0 → φ z = 0 := fun z hz => wittK_coeff_zero N hs hz
  rw [derivation_srcF I C N (wittK N s) φ (fun z => rfl) hκ]
  have hgk : ∀ k ∈ Finset.Icc 1 N.toNat, gradK (Nat.toPNat' k) (srcF I C N) =
      (if N = (k : ℤ) then 1 else 0) - ∑ j, (if N - C j = (k : ℤ) then srcU I C j else 0)
        - ∑ i, (if I i = (k : ℤ) then srcV I C N i else 0)
        + ∑ i, ∑ j, (if I i - C j = (k : ℤ) then srcV I C N i * srcU I C j else 0) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have := gradK_srcF I C N hκ (Nat.toPNat' k)
    have e : ((Nat.toPNat' k : ℕ+) : ℕ) = k := by simp [Nat.toPNat']; omega
    rw [e] at this
    exact this
  rw [Finset.sum_congr rfl (fun k hk => by rw [hgk k hk])]
  simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hind : ∀ (z : ℤ) (x : LamK), z ≤ N →
      ∑ k ∈ Finset.Icc 1 N.toNat, wittK N s (iota (hh (k : ℤ))) * (if z = (k : ℤ) then x else 0)
        = φ z * x := by
    intro z x hz
    rw [← sum_indicator N φ hφ0 hz x]
    exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp [hφdef]
  have e1 := hind N 1 le_rfl
  simp only [mul_one] at e1
  unfold schurSum
  rw [e1]
  have e2 : ∀ j, ∑ k ∈ Finset.Icc 1 N.toNat, wittK N s (iota (hh (k : ℤ))) *
      (if N - C j = (k : ℤ) then srcU I C j else 0) = φ (N - C j) * srcU I C j :=
    fun j => hind _ _ (by linarith [hC j])
  have e3 : ∀ i, ∑ k ∈ Finset.Icc 1 N.toNat, wittK N s (iota (hh (k : ℤ))) *
      (if I i = (k : ℤ) then srcV I C N i else 0) = φ (I i) * srcV I C N i :=
    fun i => hind _ _ (hI i)
  have e4 : ∀ i j, ∑ k ∈ Finset.Icc 1 N.toNat, wittK N s (iota (hh (k : ℤ))) *
      (if I i - C j = (k : ℤ) then srcV I C N i * srcU I C j else 0)
        = φ (I i - C j) * (srcV I C N i * srcU I C j) :=
    fun i j => hind _ _ (by linarith [hC j, hI i])
  have e2' : ∑ x ∈ Finset.Icc 1 N.toNat, ∑ j, wittK N s (iota (hh (x : ℤ))) *
      (if N - C j = (x : ℤ) then srcU I C j else 0) = ∑ j, φ (N - C j) * srcU I C j := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => e2 j
  have e3' : ∑ x ∈ Finset.Icc 1 N.toNat, ∑ i, wittK N s (iota (hh (x : ℤ))) *
      (if I i = (x : ℤ) then srcV I C N i else 0) = ∑ i, φ (I i) * srcV I C N i := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => e3 i
  have e4' : ∑ x ∈ Finset.Icc 1 N.toNat, ∑ i, ∑ j, wittK N s (iota (hh (x : ℤ))) *
      (if I i - C j = (x : ℤ) then srcV I C N i * srcU I C j else 0) =
      ∑ i, ∑ j, srcV I C N i * φ (I i - C j) * srcU I C j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [e4 i j]; ring
  rw [e2', e3', e4']
  have e3'' : ∑ i, φ (I i) * srcV I C N i = ∑ i, srcV I C N i * φ (I i) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [e3'']

/-- **The Witt operator as the endpoint current**: `𝓛_s f_S = ∑_{k=1}^{N} (k - N) h_{k-s}
[z^{N-k}] (R_S L_S)`. -/
theorem wittK_srcF_current {s : ℕ} (hs : 1 ≤ s) (hκ : (jtMatrix I C).det ≠ 0)
    (hC : ∀ j, 0 ≤ C j) (hI : ∀ i, I i ≤ N) :
    wittK N s (srcF I C N) =
      ∑ k ∈ Finset.Icc 1 N.toNat, (((k : ℤ) - N : ℤ) : ℚ) • iota (hh ((k : ℤ) - s)) *
        (srcR I C * srcL I C N).coeff (N - (k : ℤ)).toNat := by
  rw [wittK_srcF_eq_sum I C N hs hκ hC hI]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  rw [wittK_iota_hh N hs]
  have e : ((Nat.toPNat' k : ℕ+) : ℕ) = k := by simp [Nat.toPNat']; omega
  have := gradient_product I C N hκ hC hI (Nat.toPNat' k) (by rw [e]; omega)
  rw [this, e]

end SkewRibbonPeriod.Response
