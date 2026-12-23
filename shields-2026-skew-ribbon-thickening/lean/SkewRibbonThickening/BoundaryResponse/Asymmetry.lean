/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# The quadratic reflected-end response

The reflected-cut defect and the nonzero principal Hessian minor of the explicit
quadratic in `eq:quadratic` use signed physical generator indices.
-/

open scoped BigOperators

namespace SkewRibbonThickening.BoundaryResponse

/-- The signed difference of the interior cut indicator and its reflection. -/
def cutDefect (I : Finset ℤ) (B u : ℤ) : ℤ :=
  (if u ∈ I then 1 else 0) - (if B - u ∈ I then 1 else 0)

@[simp] theorem cutDefect_reflect (I : Finset ℤ) (B u : ℤ) :
    cutDefect I B (B - u) = -cutDefect I B u := by
  unfold cutDefect
  rw [show B - (B - u) = u by omega]
  abel

/-- Any first asymmetry lies strictly before its reflected position. -/
theorem first_asymmetry_lt_reflect (I : Finset ℤ) (B u₀ : ℤ)
    (hu : cutDefect I B u₀ ≠ 0) (hmin : ∀ u < u₀, cutDefect I B u = 0) : 2 * u₀ < B := by
  by_contra! h
  rcases eq_or_lt_of_le (show B - u₀ ≤ u₀ by omega) with he | hl
  · have hh := cutDefect_reflect I B u₀
    rw [he] at hh
    exact hu (by omega)
  · exact hu (neg_eq_zero.mp ((cutDefect_reflect I B u₀).symm.trans (hmin _ hl)))

/-- Reflecting the first position of disagreement bounds the support on the other side. -/
theorem defect_support (I : Finset ℤ) (B u₀ u : ℤ)
    (hmin : ∀ v < u₀, cutDefect I B v = 0) (hu : cutDefect I B u ≠ 0) :
    u₀ ≤ u ∧ u ≤ B - u₀ := by
  constructor
  · exact le_of_not_gt (fun h => hu (hmin _ h))
  · apply le_of_not_gt
    intro h
    exact hu (neg_eq_zero.mp ((cutDefect_reflect I B u).symm.trans (hmin _ (by omega))))

/-- The base quadratic from `eq:quadratic`. -/
def reflectedQuadratic {R : Type*} [Ring R] (I : Finset ℤ) (a B : ℤ) (h : ℤ → R) : R :=
  ∑ u ∈ Finset.Icc 0 B, (cutDefect I B u : R) * h (3 * a + B - u) * h (2 * a + u)

/-- The signed cut defect is exactly the difference of the two facing quadratic contractions. -/
theorem reflectedQuadratic_eq_contractions {R : Type*} [CommRing R]
    (I : Finset ℤ) (a B : ℤ) (h : ℤ → R) (hI : I ⊆ Finset.Icc 0 B) :
    reflectedQuadratic I a B h =
      (∑ u ∈ I, h (3 * a + B - u) * h (2 * a + u)) -
      (∑ u ∈ I, h (2 * a + B - u) * h (3 * a + u)) := by
  let T := Finset.Icc (0 : ℤ) B
  let f (u : ℤ) := h (3 * a + B - u) * h (2 * a + u)
  have hf : T.filter (fun u => u ∈ I) = I := by
    ext u
    simp only [Finset.mem_filter]
    exact ⟨And.right, fun hm => ⟨hI hm, hm⟩⟩
  have h1 : (∑ u ∈ T, if u ∈ I then f u else 0) = ∑ u ∈ I, f u := by
    rw [← Finset.sum_filter, hf]
  have h2 : (∑ u ∈ T, if B - u ∈ I then f u else 0) =
      ∑ u ∈ I, h (2 * a + B - u) * h (3 * a + u) := by
    calc
      _ = ∑ v ∈ T, if v ∈ I then f (B - v) else 0 := by
        refine Finset.sum_nbij' (fun u => B - u) (fun u => B - u) ?_ ?_ ?_ ?_ ?_
        · intro u hu
          simp only [T, Finset.mem_Icc] at hu ⊢
          omega
        · intro u hu
          simp only [T, Finset.mem_Icc] at hu ⊢
          omega
        · intro u _
          omega
        · intro u _
          omega
        · intro u _
          rw [show B - (B - u) = u by omega]
      _ = ∑ u ∈ I, h (2 * a + B - u) * h (3 * a + u) := by
        rw [← Finset.sum_filter, hf]
        apply Finset.sum_congr rfl
        intro u _
        change h (3 * a + B - (B - u)) * h (2 * a + (B - u)) =
          h (2 * a + B - u) * h (3 * a + u)
        rw [show 3 * a + B - (B - u) = 3 * a + u by omega,
          show 2 * a + (B - u) = 2 * a + B - u by omega, mul_comm]
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hleft : u ∈ I <;> by_cases hright : B - u ∈ I <;>
    simp [cutDefect, hleft, hright, f, neg_mul]

/-- The exponent pair of every surviving term uses only high variables below one period. -/
theorem reflected_quadratic_indices (I : Finset ℤ) (a B L u₀ u : ℤ)
    (ha : 0 < a) (hL : a ≤ L) (hLu : L < u₀)
    (hmin : ∀ v < u₀, cutDefect I B v = 0) (hu : cutDefect I B u ≠ 0) :
    (a + L < 3 * a + B - u ∧ 3 * a + B - u < 2 * a + B) ∧
    (a + L < 2 * a + u ∧ 2 * a + u < 2 * a + B) := by
  obtain ⟨hlo, hhi⟩ := defect_support I B u₀ u hmin hu
  omega

/-- The exact Hessian of the explicit quadratic, counting both orders of a pair. -/
def reflectedHessian (I : Finset ℤ) (a B i j : ℤ) : ℤ :=
  ∑ u ∈ Finset.Icc 0 B, cutDefect I B u *
    ((if i = 3 * a + B - u ∧ j = 2 * a + u then 1 else 0) +
      (if j = 3 * a + B - u ∧ i = 2 * a + u then 1 else 0))

private theorem hessian_symm (I : Finset ℤ) (a B i j : ℤ) :
    reflectedHessian I a B i j = reflectedHessian I a B j i := by
  unfold reflectedHessian
  apply Finset.sum_congr rfl
  intro u _
  rw [add_comm]

/-- The opposite ordering of the first mixed monomial has zero defect, so that
monomial survives with coefficient `Δ(u₀)`. -/
theorem reflected_hessian_mixed (I : Finset ℤ) (a B u₀ : ℤ)
    (ha : 0 < a) (hu₀ : u₀ ∈ Finset.Icc 0 B)
    (hmin : ∀ u < u₀, cutDefect I B u = 0) :
    reflectedHessian I a B (3 * a + B - u₀) (2 * a + u₀) = cutDefect I B u₀ := by
  have hflip : cutDefect I B (B + a - u₀) = 0 := by
    rw [show B + a - u₀ = B - (u₀ - a) by omega,
      cutDefect_reflect I B (u₀ - a), hmin (u₀ - a) (by omega), neg_zero]
  unfold reflectedHessian
  rw [Finset.sum_eq_single u₀]
  · by_cases h : (2 * a + u₀ = 3 * a + B - u₀ ∧ 3 * a + B - u₀ = 2 * a + u₀)
    · have he : B + a - u₀ = u₀ := by omega
      have hzero : cutDefect I B u₀ = 0 := he ▸ hflip
      simp [hzero]
    · rw [ite_eq_right h]
      simp
  · intro u _ hu
    have hstraight : ¬ (3 * a + B - u₀ = 3 * a + B - u ∧ 2 * a + u₀ = 2 * a + u) := by
      intro h
      exact hu (by omega)
    by_cases hrev : 2 * a + u₀ = 3 * a + B - u ∧ 3 * a + B - u₀ = 2 * a + u
    · have he : u = B + a - u₀ := by omega
      rw [he, hflip, zero_mul]
    · rw [ite_eq_right hstraight, ite_eq_right hrev]
      simp
  · exact fun h => (h hu₀).elim

/-- The largest index in the first mixed monomial cannot form a square term. -/
theorem reflected_hessian_top_diag (I : Finset ℤ) (a B u₀ : ℤ)
    (ha : 0 < a) (hu : 2 * u₀ < B) :
    reflectedHessian I a B (3 * a + B - u₀) (3 * a + B - u₀) = 0 := by
  unfold reflectedHessian
  apply Finset.sum_eq_zero
  intro u _
  have h : ¬ (3 * a + B - u₀ = 3 * a + B - u ∧ 3 * a + B - u₀ = 2 * a + u) := by
    omega
  simp only [ite_eq_right h, add_zero, mul_zero]

/-- The exact nonzero principal minor used by `eq:high-minor`. -/
theorem reflected_hessian_minor (I : Finset ℤ) (a B u₀ : ℤ)
    (ha : 0 < a) (hu₀ : u₀ ∈ Finset.Icc 0 B)
    (hn : cutDefect I B u₀ ≠ 0) (hmin : ∀ u < u₀, cutDefect I B u = 0) :
    let i := 3 * a + B - u₀
    let j := 2 * a + u₀
    reflectedHessian I a B i i * reflectedHessian I a B j j -
      reflectedHessian I a B i j * reflectedHessian I a B j i = -(cutDefect I B u₀ ^ 2) ∧
      -(cutDefect I B u₀ ^ 2) ≠ 0 := by
  dsimp
  rw [reflected_hessian_top_diag I a B u₀ ha (first_asymmetry_lt_reflect I B u₀ hn hmin),
    hessian_symm I a B (2 * a + u₀) (3 * a + B - u₀),
    reflected_hessian_mixed I a B u₀ ha hu₀ hmin, zero_mul, zero_sub, pow_two]
  exact ⟨rfl, neg_ne_zero.mpr (mul_ne_zero hn hn)⟩

/-- The first disagreement exists and is strictly after the last shared prefix index. -/
theorem exists_first_asymmetry (I : Finset ℤ) (B L : ℤ)
    (hI : ∀ u ∈ I, 0 ≤ u ∧ u ≤ B)
    (hp : ∀ u ≤ L, u ∈ I ↔ B - u ∈ I)
    (hn : ∃ u, cutDefect I B u ≠ 0) :
    ∃ u ∈ Finset.Icc 0 B,
      L < u ∧ 2 * u < B ∧ cutDefect I B u ≠ 0 ∧
        ∀ v < u, cutDefect I B v = 0 := by
  have hsupport (u : ℤ) (hu : cutDefect I B u ≠ 0) : u ∈ Finset.Icc 0 B := by
    rw [Finset.mem_Icc]
    by_cases huI : u ∈ I
    · exact hI u huI
    · have hrev : B - u ∈ I := by
        by_contra h
        exact hu (by simp [cutDefect, huI, h])
      obtain ⟨ha, hb⟩ := hI _ hrev
      omega
  let S := (Finset.Icc 0 B).filter (fun u => cutDefect I B u ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨u, hu⟩ := hn
    exact ⟨u, Finset.mem_filter.mpr ⟨hsupport u hu, hu⟩⟩
  let u := S.min' hS
  obtain ⟨hu, hne⟩ := Finset.mem_filter.mp (S.min'_mem hS)
  have hmin (v : ℤ) (hv : v < u) : cutDefect I B v = 0 := by
    by_contra! h
    have hle : u ≤ v := S.min'_le v (Finset.mem_filter.mpr ⟨hsupport v h, h⟩)
    omega
  refine ⟨u, hu, ?_, first_asymmetry_lt_reflect I B u hne hmin, hne, hmin⟩
  apply lt_of_not_ge
  intro h
  have hh := hp u h
  apply hne
  change cutDefect I B u = 0
  by_cases huI : u ∈ I
  · simp [cutDefect, huI, hh.mp huI]
  · have huR : B - u ∉ I := fun h => huI (hh.mpr h)
    simp [cutDefect, huI, huR]

/-- Keep the physical index labels when treating the leading quadratic as a polynomial. -/
noncomputable def reflectedPolynomial (I : Finset ℤ) (a B : ℤ) : MvPolynomial ℤ ℤ :=
  ∑ u ∈ Finset.Icc 0 B, MvPolynomial.C (cutDefect I B u) *
    (MvPolynomial.X (3 * a + B - u) * MvPolynomial.X (2 * a + u))

theorem eval_reflectedPolynomial (I : Finset ℤ) (a B : ℤ) (h : ℤ → ℤ) :
    MvPolynomial.eval h (reflectedPolynomial I a B) = reflectedQuadratic I a B h := by
  simp [reflectedPolynomial, reflectedQuadratic, mul_assoc]

/-- The matrix used in the nonvanishing test is the actual formal Hessian. -/
theorem pderiv_pderiv_reflectedPolynomial (I : Finset ℤ) (a B i j : ℤ) :
    MvPolynomial.pderiv j (MvPolynomial.pderiv i (reflectedPolynomial I a B)) =
      MvPolynomial.C (reflectedHessian I a B i j) := by
  classical
  unfold reflectedPolynomial reflectedHessian
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro u _
  let k := 3 * a + B - u
  let l := 2 * a + u
  change MvPolynomial.pderiv j (MvPolynomial.pderiv i
    (MvPolynomial.C (cutDefect I B u) * (MvPolynomial.X k * MvPolynomial.X l))) =
    MvPolynomial.C (cutDefect I B u *
      ((if i = k ∧ j = l then 1 else 0) + (if j = k ∧ i = l then 1 else 0)))
  let δ (p q : ℤ) : ℤ := if p = q then 1 else 0
  have hX (p q : ℤ) : MvPolynomial.pderiv p (MvPolynomial.X q : MvPolynomial ℤ ℤ) =
      MvPolynomial.C (δ p q) := by
    by_cases hp : p = q
    · subst q
      simp [δ]
    · simp only [δ, ite_eq_right hp, map_zero]
      exact MvPolynomial.pderiv_X_of_ne (Ne.symm hp)
  have h1 : MvPolynomial.pderiv i (MvPolynomial.X k * MvPolynomial.X l : MvPolynomial ℤ ℤ) =
      MvPolynomial.C (δ i k) * MvPolynomial.X l +
        MvPolynomial.X k * MvPolynomial.C (δ i l) := by
    rw [MvPolynomial.pderiv_mul, hX i k, hX i l]
  have h2 : MvPolynomial.pderiv j (MvPolynomial.X k * MvPolynomial.C (δ i l)) =
      MvPolynomial.C (δ j k) * MvPolynomial.C (δ i l) := by
    rw [MvPolynomial.pderiv_mul, hX j k, MvPolynomial.pderiv_C, mul_zero, add_zero]
  rw [MvPolynomial.pderiv_C_mul, h1, MvPolynomial.pderiv_C_mul, map_add,
    MvPolynomial.pderiv_C_mul, hX j l, h2, ← MvPolynomial.C_mul, ← MvPolynomial.C_mul,
    ← MvPolynomial.C_add, ← MvPolynomial.C_mul]
  congr 2
  have hδ (p q u v : ℤ) :
      δ p q * δ u v = if p = q ∧ u = v then 1 else 0 := by
    by_cases h₁ : p = q <;> by_cases h₂ : u = v <;> simp [δ, h₁, h₂]
  rw [hδ, hδ]

/-- A Hessian minor of the reflected quadratic gives a nonzero exterior product
with any nonzero constant gradient, over any characteristic-zero low-index field. -/
theorem reflected_gradient_minor {K : Type*} [Field K] [CharZero K]
    (I : Finset ℤ) (a B u₀ : ℤ)
    (ha : 0 < a) (hu₀ : u₀ ∈ Finset.Icc 0 B) (hn : cutDefect I B u₀ ≠ 0)
    (hmin : ∀ u < u₀, cutDefect I B u = 0)
    (g : ℤ → K) (p : ℤ) (hp : g p ≠ 0) :
    let S := MvPolynomial.map (Int.castRingHom K) (reflectedPolynomial I a B)
    ∃ s, MvPolynomial.C (g p) * MvPolynomial.pderiv s S -
      MvPolynomial.C (g s) * MvPolynomial.pderiv p S ≠ 0 := by
  dsimp
  let S := MvPolynomial.map (Int.castRingHom K) (reflectedPolynomial I a B)
  let H (i j : ℤ) : K := reflectedHessian I a B i j
  let k := 3 * a + B - u₀
  let l := 2 * a + u₀
  have hH (i j : ℤ) : MvPolynomial.pderiv j (MvPolynomial.pderiv i S) =
      MvPolynomial.C (H i j) := by
    simp only [S, H, MvPolynomial.pderiv_map, pderiv_pderiv_reflectedPolynomial,
      MvPolynomial.map_C]
    rfl
  have hminor : H k k * H l l - H k l * H l k ≠ 0 := by
    have hh := (reflected_hessian_minor I a B u₀ ha hu₀ hn hmin).1
    have hd := (reflected_hessian_minor I a B u₀ ha hu₀ hn hmin).2
    have hnz : reflectedHessian I a B k k * reflectedHessian I a B l l -
        reflectedHessian I a B k l * reflectedHessian I a B l k ≠ 0 := hh ▸ hd
    unfold H
    exact_mod_cast hnz
  change ∃ s, MvPolynomial.C (g p) * MvPolynomial.pderiv s S -
      MvPolynomial.C (g s) * MvPolynomial.pderiv p S ≠ 0
  by_contra! h
  have collinear (i j : ℤ) : g p * H i j = g i * H p j := by
    have h0 := congrArg (fun q => MvPolynomial.pderiv j q) (h i)
    simp only [map_sub, map_zero, MvPolynomial.pderiv_C_mul, hH,
      ← MvPolynomial.C_mul] at h0
    exact MvPolynomial.C_injective ℤ K (sub_eq_zero.mp h0)
  apply hminor
  refine (mul_right_inj' (pow_ne_zero 2 hp)).mp ?_
  calc
    g p ^ 2 * (H k k * H l l - H k l * H l k) =
        (g p * H k k) * (g p * H l l) - (g p * H k l) * (g p * H l k) := by ring
    _ = 0 := by rw [collinear k k, collinear l l, collinear k l, collinear l k]; ring
    _ = g p ^ 2 * 0 := (mul_zero _).symm

end SkewRibbonThickening.BoundaryResponse
