/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/TransformBridge.lean (neutral strip)
import SkewRestorationClock.Domino.Evaluation

/-!
# The transformed matrix as a Laurent series

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, «The upper diagonals»): the transformed matrices `(d_{ij})`, `(b_{ij})` have entries
that are Laurent series in `s` of order at least `1 - p`.

`transformE_map_apply`: the `(i, j)` entry of the transform `F T F⁻¹` of the matrix `T` of
`subP`-images of the phase matrix `D` is the Laurent series `tSeries p ζ D i j`, whose coefficients
`tCoeff` were computed from the formula `d_{ij} = (1/p) Σ s^{a-b} ζ^{ia-jb} D_{ab}(s^p)`.
`OrdGe n x` says that `x` is `O(s^n)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open PowerSeries

variable {K K' : Type*} [Field K] [Field K'] [Algebra K K'] {p : ℕ}

/-- `x = O(s^n)`: no coefficient of `s^e` for `e < n`. -/
def OrdGe {F : Type*} [Field F] (n : ℤ) (x : LaurentSeries F) : Prop :=
  ∀ e : ℤ, e < n → x.coeff e = 0

theorem OrdGe.add {F : Type*} [Field F] {n : ℤ} {x y : LaurentSeries F} (hx : OrdGe n x)
    (hy : OrdGe n y) : OrdGe n (x + y) := fun e he => by
  rw [HahnSeries.coeff_add', Pi.add_apply, hx e he, hy e he, add_zero]

theorem OrdGe.sub {F : Type*} [Field F] {n : ℤ} {x y : LaurentSeries F} (hx : OrdGe n x)
    (hy : OrdGe n y) : OrdGe n (x - y) := fun e he => by
  rw [HahnSeries.coeff_sub', Pi.sub_apply, hx e he, hy e he, sub_zero]

theorem OrdGe.neg {F : Type*} [Field F] {n : ℤ} {x : LaurentSeries F} (hx : OrdGe n x) :
    OrdGe n (-x) := fun e he => by
  rw [HahnSeries.coeff_neg', Pi.neg_apply, hx e he, neg_zero]

theorem OrdGe.mono {F : Type*} [Field F] {m n : ℤ} {x : LaurentSeries F} (hx : OrdGe n x)
    (h : m ≤ n) : OrdGe m x := fun e he => hx e (lt_of_lt_of_le he h)

theorem OrdGe.mul {F : Type*} [Field F] {m n : ℤ} {x y : LaurentSeries F} (hx : OrdGe m x)
    (hy : OrdGe n y) : OrdGe (m + n) (x * y) := by
  by_cases hx0 : x = 0
  · simp [hx0, OrdGe]
  by_cases hy0 : y = 0
  · simp [hy0, OrdGe]
  intro e he
  apply HahnSeries.coeff_eq_zero_of_lt_order
  rw [HahnSeries.order_mul hx0 hy0]
  have h1 : m ≤ x.order := (HahnSeries.le_order_iff_forall hx0).mpr hx
  have h2 : n ≤ y.order := (HahnSeries.le_order_iff_forall hy0).mpr hy
  omega

theorem OrdGe.zero {F : Type*} [Field F] (n : ℤ) : OrdGe n (0 : LaurentSeries F) :=
  fun e _ => by simp


/-- At most one `k` solves `a - b + p k = e`, and it lies in the range `[0, e⁺ + 2)`. -/
theorem sum_range_solve (hp : 0 < p) (a b : Fin p) (e : ℤ) (f : ℕ → K') :
    ∑ k ∈ Finset.range (e.toNat + 2), (if (a : ℤ) - b + p * k = e then f k else 0) =
      if e - ((a : ℤ) - b) < 0 ∨ ¬ p ∣ (e - ((a : ℤ) - b)).natAbs then 0
      else f ((e - ((a : ℤ) - b)).natAbs / p) := by
  have ha := a.2
  have hb := b.2
  split_ifs with h
  · refine Finset.sum_eq_zero fun k _ => ?_
    have hk : ¬ ((a : ℤ) - b + p * k = e) := by
      intro hk
      have h0 : e - ((a : ℤ) - b) = (p : ℤ) * k := by omega
      have hpk0 : (0 : ℤ) ≤ (p : ℤ) * k := by positivity
      rcases h with h | h
      · omega
      · apply h
        rw [h0, Int.natAbs_mul]
        simp
    simp [hk]
  · obtain ⟨h1, h2⟩ := not_or.mp h
    have h1 := not_lt.mp h1
    have h2 := not_not.mp h2
    set k0 := (e - ((a : ℤ) - b)).natAbs / p with hk0
    have hk : (e - ((a : ℤ) - b)).natAbs = p * k0 := by
      rw [hk0]; exact (Nat.mul_div_cancel' h2).symm
    have hk' : (a : ℤ) - b + p * k0 = e := by omega
    rw [Finset.sum_eq_single k0]
    · simp [hk']
    · intro k _ hne
      have hk2 : ¬ ((a : ℤ) - b + p * k = e) := by
        intro hk2
        apply hne
        have : (p : ℤ) * k = p * k0 := by omega
        have := mul_left_cancel₀ (by exact_mod_cast hp.ne') this
        exact_mod_cast this
      simp [hk2]
    · intro hn
      exfalso
      apply hn
      rw [Finset.mem_range]
      have hpk : (p : ℤ) * k0 = e - ((a : ℤ) - b) := by omega
      by_cases he : 0 ≤ e
      · have hkp : (k0 : ℤ) ≤ e := by
          have h3 : (p : ℤ) * k0 ≤ e + p := by omega
          by_contra hc
          have hc := not_le.mp hc
          have : (p : ℤ) * (e + 1) ≤ p * k0 := by
            apply mul_le_mul_of_nonneg_left (by omega) (by omega)
          nlinarith
        omega
      · have : (p : ℤ) * k0 < p := by omega
        have : (k0 : ℤ) < 1 := by
          by_contra hc
          have hc := not_lt.mp hc
          nlinarith
        omega

theorem inv_sL_pow (b : ℕ) : ((sL K') ^ b)⁻¹ = HahnSeries.single (-(b : ℤ)) (1 : K') := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [show (sL K') ^ b = HahnSeries.single (b : ℤ) (1 : K') by
    rw [HahnSeries.single_pow]; simp, HahnSeries.single_mul_single]
  simp

theorem single_sub_eq (c : K') (a b : ℕ) :
    (HahnSeries.single ((a : ℤ) - b) c : LaurentSeries K') =
      HahnSeries.C c * (sL K') ^ a * ((sL K') ^ b)⁻¹ := by
  rw [inv_sL_pow, show (sL K') ^ a = HahnSeries.single (a : ℤ) (1 : K') by
    rw [HahnSeries.single_pow]; simp, HahnSeries.C_apply, HahnSeries.single_mul_single,
    HahnSeries.single_mul_single]
  simp [sub_eq_add_neg]

/-- **The bridge.**  The `(i, j)` entry of the transform of the `subP`-image of a phase matrix is
the Laurent series `tSeries`, with coefficients `tCoeff`. -/
theorem transformE_map_apply (hp : 0 < p) {ζ : K'}
    (M : Matrix (Fin p) (Fin p) K⟦X⟧) (i j : Fin p) :
    transformE (HahnSeries.C ζ) (sL K') (M.map (subP K' p hp.ne')) i j =
      tSeries p ζ (fun a b => M a b) i j := by
  have hζ0 : ∀ n : ℕ, (HahnSeries.C ζ : LaurentSeries K') ^ n =
      HahnSeries.C (ζ ^ n) := fun n => (map_pow _ _ _).symm
  have term : ∀ a b : Fin p, fourier p (HahnSeries.C ζ) (sL K') i a *
      (M.map (subP K' p hp.ne')) a b * fourierInv p (HahnSeries.C ζ) (sL K') b j =
      HahnSeries.single ((a : ℤ) - b)
        (ζ ^ ((i : ℕ) * a) * (ζ ^ ((j : ℕ) * b))⁻¹ * (p : K')⁻¹) * subP K' p hp.ne' (M a b) := by
    intro a b
    simp only [fourier, fourierInv, Matrix.of_apply, Matrix.map_apply]
    rw [single_sub_eq, hζ0, hζ0]
    have : ((p : LaurentSeries K')) = HahnSeries.C (p : K') := by simp
    rw [this, ← map_inv₀, ← map_inv₀]
    simp only [map_mul]
    ring
  ext e
  rw [coeff_tSeries]
  unfold transformE
  simp only [Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [term]
  simp only [HahnSeries.coeff_sum, HahnSeries.coeff_single_mul, coeff_subP]
  unfold tCoeff
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_range_solve hp a b e (fun k => ζ ^ ((i : ℕ) * a) * (ζ ^ ((j : ℕ) * b))⁻¹ *
    algebraMap K K' (coeff k (M a b)))]
  split_ifs <;> ring

end SkewRestorationClock.Domino
