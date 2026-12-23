/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import NewtonBoundary.PhiProduct
import NewtonBoundary.MLSeparation

/-!
# The cited input of `thm:ML-spectrum` is zero data

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, `thm:ML-spectrum`.

`MLSpectrumProduct` cut the five cited fields of `MLSpectrumData` to two by showing that once
`Φ_m` is recognized as a canonical product the other three come with it.  `PhiProduct` proves
`prod` itself, so what is left to cite is the **zero set** of `E_{m,m}`: positive, strictly
increasing, exhaustive, simple.  Nothing about the *indexing* — that was a field here too, and
`SmallIndexBase` proves it for every `m ≥ 3`.

`MLZeroData` is that bundle and `MLZeroData.toProductData` rebuilds `MLProductData` from it, so
the whole chain `MLZeroData → MLProductData → MLSpectrumData` runs on zero data alone.  No
factorization theorem is assumed anywhere in it.

The growth `(cj)^m ≤ w_j` the factorization argument needs is an argument to `toProductData`
rather than a field, because its two sources are different: `MLSeparation.exists_growth_of_zeros`
reads it off the zero set for `m ≥ 3`, the zeros being separated by their own Rouché discs, and
`MLZeroTwo.exists_growth_two` has the zeros outright at `m = 2`.  `exists_growth_of_align`, which
read the same growth off the alignment, is kept as the comparison it is measured against.

Sorry-free.
-/

open Complex Filter Topology

open scoped Real

namespace NewtonBoundary

/-- The alignment forces linear growth of `w_j^{1/m}`, stated without the surrounding bundle:
past a fixed index the `j`-th zero's `m`-th root exceeds half the slope of `mlZero`. -/
theorem eventually_half_slope_le_of_align {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} {radius : ℝ}
    (halign : ∀ᶠ j : ℕ in atTop, |w j ^ ((m : ℝ)⁻¹) - mlZero m (j + 1)| < radius) :
    ∀ᶠ j : ℕ in atTop,
      Real.pi / Real.sin (Real.pi / m) / 2 * j ≤ w j ^ ((m : ℝ)⁻¹) := by
  set K : ℝ := Real.pi / Real.sin (Real.pi / m) with hK
  have hKpos : 0 < K := slope_pos_of_two_le hm
  have hhalf : (0 : ℝ) ≤ 1 / 2 - 1 / m := by
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have : (1 : ℝ) / m ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hm2
    linarith
  filter_upwards [halign, eventually_ge_atTop (Nat.ceil (2 * radius / K))] with j hal hj
  have hlow : mlZero m (j + 1) - radius < w j ^ ((m : ℝ)⁻¹) := by
    have := (abs_lt.mp hal).1
    linarith
  have hml : mlZero m (j + 1) = K * ((j : ℝ) + 1 + 1 / 2 - 1 / m) := by
    rw [mlZero, ← hK]; push_cast; ring
  have hjr : 2 * radius / K ≤ (j : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hj)
  have hj4 : 2 * radius ≤ K * j := by
    rw [div_le_iff₀ hKpos] at hjr; linarith
  have hnn : 0 ≤ K * (1 / 2 - 1 / m) := mul_nonneg hKpos.le hhalf
  rw [hml] at hlow
  nlinarith [hlow, hj4, hnn]

/-- **The growth the factorization consumes, from the alignment.**  Half the slope of `mlZero`
works past a fixed index, and shrinking the constant covers the rest. -/
theorem exists_growth_of_align {m : ℕ} (hm : 2 ≤ m) {w : ℕ → ℝ} (hpos : ∀ j, 0 < w j)
    {radius : ℝ} (halign : ∀ᶠ j : ℕ in atTop, |w j ^ ((m : ℝ)⁻¹) - mlZero m (j + 1)| < radius) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ w j := by
  have hKpos : 0 < Real.pi / Real.sin (Real.pi / m) := slope_pos_of_two_le hm
  refine exists_global_growth hpos (by linarith : 0 < Real.pi / Real.sin (Real.pi / m) / 2)
    (by omega) ?_
  filter_upwards [eventually_half_slope_le_of_align hm halign] with j hj
  have hnn : (0 : ℝ) ≤ Real.pi / Real.sin (Real.pi / m) / 2 * (j : ℝ) := by positivity
  calc (Real.pi / Real.sin (Real.pi / m) / 2 * (j : ℝ)) ^ m
      ≤ (w j ^ ((m : ℝ)⁻¹)) ^ m := pow_le_pow_left₀ hnn hj m
    _ = w j := Real.rpow_inv_natCast_pow (hpos j).le (by omega)

/-- **The cited input, reduced to the zero set.**  `MLProductData` with the genus-zero product
replaced by the four statements about the zeros of `E_{m,m}` that the cited enumeration actually
provides. -/
structure MLZeroData (m : ℕ) where
  /-- The zeros of `Φ_m`, in increasing order. -/
  w : ℕ → ℝ
  /-- `2 ≤ m`, the range of `thm:ML-spectrum`. -/
  two_le : 2 ≤ m
  /-- Positivity of the zeros. -/
  pos : ∀ j, 0 < w j
  /-- The enumeration is increasing. -/
  mono : StrictMono w
  /-- Each listed point is a zero. -/
  zero : ∀ j, Phi m ((w j : ℝ) : ℂ) = 0
  /-- The list exhausts the zero set. -/
  exhaust : ∀ z : ℂ, Phi m z = 0 → ∃ j, ((w j : ℝ) : ℂ) = z
  /-- Each zero is simple. -/
  simple : ∀ j, deriv (Phi m) ((w j : ℝ) : ℂ) ≠ 0

namespace MLZeroData

variable {m : ℕ} (Z : MLZeroData m)

theorem prod_of_growth (hgrow : ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ Z.w j)
    (lam : ℂ) :
    Tendsto (fun N => ∏ i ∈ Finset.range N, (1 - lam / ((Z.w i : ℝ) : ℂ)))
      atTop (𝓝 (Phi m lam)) := by
  obtain ⟨c, hc, hg⟩ := hgrow
  exact tendsto_partialProduct_Phi Z.two_le hc Z.pos Z.mono hg Z.zero Z.exhaust Z.simple lam

/-- The reduced bundle rebuilds `MLProductData`, hence `MLSpectrumData` through
`MLProductData.toData`.  The growth is an argument rather than a field because its two sources
are different: the zero set for `m ≥ 3`, and the explicit zeros at `m = 2`. -/
def toProductData (hgrow : ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ Z.w j) :
    MLProductData m where
  w := Z.w
  two_le := Z.two_le
  pos := Z.pos
  mono := Z.mono
  prod := Z.prod_of_growth hgrow
  growth := hgrow

@[simp] theorem toProductData_w (hgrow : ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ Z.w j) :
    (Z.toProductData hgrow).w = Z.w := rfl

/-- **The growth without the alignment**, for `m ≥ 3`.  `exists_growth` reads the growth off
`align`, the one field carrying an index; `MLSeparation.exists_growth_of_zeros` reads it off the
zero *set* instead — the zeros are separated because each sits in its own Rouché disc, and a
separated increasing sequence grows linearly whatever it is indexed by. -/
theorem exists_growth_of_zeroSet (hm : 3 ≤ m) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, (c * (j : ℝ)) ^ m ≤ Z.w j :=
  exists_growth_of_zeros hm Z.pos Z.mono Z.zero

/-- **`eq:Phi-product` without the alignment**, for `m ≥ 3`.  The factorization — and so
everything the canonical product carries: local uniformity, exhaustion, simplicity, `eq:Phi-sums`
— rests on the zero set alone.  What still needs the cited indexing is `zero_asymptotic`, the
sharp placement `eq:ML-zero-asymptotic`, which is a statement *of* the paper rather than an input
to anything else here.  At `m = 2` nothing is cited at all (`MLZeroTwo`). -/
theorem prod_of_zeroSet (hm : 3 ≤ m) (lam : ℂ) :
    Tendsto (fun N => ∏ i ∈ Finset.range N, (1 - lam / ((Z.w i : ℝ) : ℂ)))
      atTop (𝓝 (Phi m lam)) :=
  Z.prod_of_growth (Z.exists_growth_of_zeroSet hm) lam

end MLZeroData

end NewtonBoundary
