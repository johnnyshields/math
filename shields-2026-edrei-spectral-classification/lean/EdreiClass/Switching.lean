/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johnny Shields
-/
import EdreiClass.Deformation
import Shields.Order.OrderStatistic

/-!
# Switching of the minimum-modulus cluster

Formalizes `shields-2026-edrei-spectral-classification.tex`, §7 «Meromorphic exterior
asymptotics» (`sec:exterior-asymptotics`, `lem:no-escape`, `lem:rank-critical-points`,
`lem:real-switching`, `lem:switching-parity`).

The level roots at a parameter `z` are the zeros of the pencil `H_z = (1-z)C + zA` of
`eq:app-Hz`; equivalently the solutions of `f(t) = 1 - 1/z`.  This file proves:

* `SwitchingData.deriv_pencil_ne_zero_of_im_ne_zero` and
  `SwitchingData.norm_ne_norm_of_im_ne_zero`, the two halves of `lem:real-switching`:
  off the real axis the level roots are simple and have pairwise distinct moduli.
  Hence `SwitchingData.not_hasEquimodularPair`, `SwitchingData.not_hasMultipleRoot` and
  `SwitchingData.injOn_norm_levelRoots`, which is `eq:Sigma-real`, and
  `SwitchingData.no_collision_of_subset_compl_real`, the statement that no set disjoint
  from the real axis carries a collision.
* `odd_of_level_pos` and `even_of_level_neg`, the argument-principle sign bookkeeping of
  `lem:switching-parity`, together with the sign trichotomy `levelValue_neg`,
  `levelValue_pos_of_neg`, `levelValue_pos_of_one_lt` for `c = 1 - 1/z`; and the
  deductions `sigma_subset_Icc_of_odd`, `sigma_inter_Ioo_eq_empty_of_even`,
  `SwitchingData.switchingSet_subset_Icc_of_odd` giving `eq:Sigma-unit`.
* `no_escape_coefficients`, `not_polynomial_of_esymm_pos` and `eq_zero_of_esymm_pos`, the
  coefficient obstruction of `lem:no-escape`: for a symbol with no exponential factor,
  `A + qC` is a polynomial for no `q ≠ 0`.
* `exists_critical_point_Ioo_of_eq` and `exists_critical_point_of_tendsto_atBot`, the
  Rolle and interior-maximum halves of `lem:rank-critical-points`, and
  `existsUnique_critical_point_of_pick` for the uniqueness supplied by
  `lem:pick-rigidity`.
* the sorting half of the ordered-moduli continuity used in the proof of `lem:no-escape`:
  the `k`-th smallest of `n` reals in min-max form, agreeing with the `k`-th entry of an
  ordered family and `1`-Lipschitz for the sup norm.  That is `Shields.orderStat` with
  `orderStat_of_monotone`, `lipschitzWith_orderStat` and `continuous_orderStat`, shared
  across the papers in this repository and re-exported at the end of this file together with
  the counting characterization `orderStat_eq_of_card` and
  `orderStat_pair_eq_of_coalescence`.

Pick-class theory is absent from Mathlib, so `lem:pick-rigidity` and
`lem:circular-rigidity` enter as the fields `SwitchingData.pick` and
`SwitchingData.circular`, in the type of every theorem that consumes them.  The multiplicity
count that Rouché and the argument principle produce enters `odd_of_level_pos` and
`even_of_level_neg` as the hypothesis `hwind`; both are now available, in `RoucheCount` and
`ArgPrinciple`, so that hypothesis is dischargeable by a caller.

The two steps of `lem:no-escape` that this file leaves alone are **not** out of reach, and the
earlier text here saying so was wrong.  `NoEscape` proves both: the reduction of a finite zero
count to `A + qC = Pe^{ct}` is Hadamard factorization at order one, which comes out of Mathlib's
primitive, Borel--Carathéodory, Cauchy-estimate and Liouville lemmas (`exists_poly_exp`); and the
indicator comparison that rules out a nonzero exponential factor is not needed at all — on the
two real rays the exponential cancels from `F(r)F(-r)`, which then has to be a polynomial while
growing like `e^{γr}`.  Mathlib carries no order, type or indicator theory of entire functions,
and none is required.  This file proves the coefficient contradiction that closes the reduced
case; `NoEscape.infinite_setOf_levelRoot` closes the `γ > 0` case outright.

Sorry-free.
-/

open Set Filter Topology ComplexConjugate

namespace EdreiClass

/-! ## The hypothesis bundle -/

/-- The standing data of §7: an entire symbol `f = A / C` in the normalized form of
`eq:fAC`, together with the two rigidity statements that Mathlib cannot supply.

`pick` is `lem:pick-rigidity` in Wronskian form — a nonzero critical point of `f` is
real — and `circular` is `lem:circular-rigidity` — equal modulus and equal `|f|`, at points
where `f` is finite and nonzero, force equality or conjugation.  Both rest on the Pick property of
`-z f' / f`, which needs Herglotz/Nevanlinna theory.  The remaining fields are the
conventions of `eq:fAC`: `A` and `C` are entire, take the value `1` at the origin,
share no zero, and have real Taylor coefficients. -/
structure SwitchingData where
  /-- The numerator of `eq:fAC`. -/
  A : ℂ → ℂ
  /-- The denominator of `eq:fAC`. -/
  C : ℂ → ℂ
  /-- `A` is entire. -/
  diffA : Differentiable ℂ A
  /-- `C` is entire. -/
  diffC : Differentiable ℂ C
  /-- Normalization `A(0) = 1`. -/
  A_zero : A 0 = 1
  /-- Normalization `C(0) = 1`. -/
  C_zero : C 0 = 1
  /-- `A` and `C` share no zero. -/
  coprime : ∀ t : ℂ, A t = 0 → C t ≠ 0
  /-- `A` has real Taylor coefficients. -/
  conjA : ∀ t : ℂ, A (conj t) = conj (A t)
  /-- `C` has real Taylor coefficients. -/
  conjC : ∀ t : ℂ, C (conj t) = conj (C t)
  /-- `lem:pick-rigidity`: every nonzero critical point of `f = A / C` at which `f` is finite
  and nonzero is real.  These are the lemma's own hypotheses, `A t ≠ 0` included.  Dropping
  that one gives a statement that is **false** for a general `A` with real Taylor coefficients —
  `A = (t² + 1)²` has a double zero at `i`, and every other field of this structure is
  satisfied there — although for the symbol of `eq:fAC` the wider form is a theorem,
  `Rigidity.pick_rigidity`, `A`'s roots `1/αᵢ` being real.  The restriction costs a consumer
  nothing: `A_ne_zero_of_mem_levelRoots` supplies it at every level root of a pencil with
  `z ≠ 1`. -/
  pick : ∀ t : ℂ, t ≠ 0 → C t ≠ 0 → A t ≠ 0 →
    deriv A t * C t - A t * deriv C t = 0 → t.im = 0
  /-- `lem:circular-rigidity`: equal modulus and equal `|f|`, with `f` finite and nonzero at
  one of the two points, force equality or conjugation.  The modulus hypothesis is the weaker
  one: equal `f`-values give it at once. -/
  circular : ∀ w t : ℂ, ‖w‖ = ‖t‖ → C w ≠ 0 → C t ≠ 0 → A w ≠ 0 →
    ‖A w * C t‖ = ‖A t * C w‖ → w = t ∨ w = conj t

namespace SwitchingData

variable (S : SwitchingData)

/-- The pencil `H_z = (1-z)C + zA` of `eq:app-Hz`. -/
noncomputable def pencil (z : ℂ) : ℂ → ℂ := pencilFun S.A S.C z

/-- The level roots at `z`: the solutions of `f(t) = 1 - 1/z`, i.e. the zeros of
`H_z`. -/
def levelRoots (z : ℂ) : Set ℂ := {t | S.pencil z t = 0}

variable {S}

theorem pencil_apply (z t : ℂ) : S.pencil z t = (1 - z) * S.C t + z * S.A t := rfl

theorem mem_levelRoots_iff {z t : ℂ} :
    t ∈ S.levelRoots z ↔ (1 - z) * S.C t + z * S.A t = 0 := Iff.rfl

@[simp] theorem pencil_zero (z : ℂ) : S.pencil z 0 = 1 := by
  rw [pencil_apply, S.A_zero, S.C_zero]; ring

/-- No level root sits at the origin: `H_z(0) = 1`. -/
theorem ne_zero_of_mem_levelRoots {z t : ℂ} (ht : t ∈ S.levelRoots z) : t ≠ 0 := by
  rintro rfl
  exact one_ne_zero ((pencil_zero (S := S) z).symm.trans ht)

/-- A level root is not a pole: `A` and `C` share no zero. -/
theorem C_ne_zero_of_mem_levelRoots {z t : ℂ} (hz : z ≠ 0) (ht : t ∈ S.levelRoots z) :
    S.C t ≠ 0 := by
  intro hC
  have h : (1 - z) * S.C t + z * S.A t = 0 := ht
  rw [hC, mul_zero, zero_add] at h
  exact S.coprime t ((mul_eq_zero.mp h).resolve_left hz) hC

/-- Every level root carries the level value `f(τ) = 1 - 1/z`, cross-multiplied so that
no quotient appears. -/
theorem level_eq {z t : ℂ} (ht : t ∈ S.levelRoots z) : z * S.A t = (z - 1) * S.C t := by
  have h : (1 - z) * S.C t + z * S.A t = 0 := ht
  linear_combination h

/-- A level root is not a zero of `f`: it carries the level `1 - 1/z`, which is nonzero for
`z ≠ 1`, so `A(τ) = 0` would put a pole of `f` there as well. -/
theorem A_ne_zero_of_mem_levelRoots {z t : ℂ} (hz : z ≠ 0) (hz1 : z ≠ 1)
    (ht : t ∈ S.levelRoots z) : S.A t ≠ 0 := by
  intro h
  have hl := level_eq ht
  rw [h, mul_zero] at hl
  rcases mul_eq_zero.mp hl.symm with h' | h'
  · exact hz1 (by linear_combination h')
  · exact C_ne_zero_of_mem_levelRoots hz ht h'

theorem deriv_pencil (z t : ℂ) :
    deriv (S.pencil z) t = (1 - z) * deriv S.C t + z * deriv S.A t :=
  (((S.diffC t).hasDerivAt.const_mul (1 - z)).add
    ((S.diffA t).hasDerivAt.const_mul z)).deriv

/-- At a level root the pencil derivative is `z f'(τ) C(τ)`: a multiple root of `H_z` is
a critical point of `f`. -/
theorem C_mul_deriv_pencil {z t : ℂ} (ht : t ∈ S.levelRoots z) :
    S.C t * deriv (S.pencil z) t = z * (deriv S.A t * S.C t - S.A t * deriv S.C t) := by
  have h : (1 - z) * S.C t + z * S.A t = 0 := ht
  rw [deriv_pencil]
  linear_combination (deriv S.C t) * h

/-! ## `lem:real-switching` -/

/-- The level relation at a point and at its conjugate force a real parameter.  This is
the common core of both halves of `lem:real-switching`. -/
theorem im_eq_zero_of_conj_pair {z a c : ℂ} (hc : c ≠ 0) (h₁ : z * a = (z - 1) * c)
    (h₂ : conj z * a = (conj z - 1) * c) : z.im = 0 := by
  have hdiff : (z - conj z) * (a - c) = 0 := by linear_combination h₁ - h₂
  rcases mul_eq_zero.mp hdiff with h | h
  · exact Complex.conj_eq_iff_im.mp (by linear_combination -h)
  · have hac : a = c := by linear_combination h
    rw [hac] at h₁
    exact absurd (by linear_combination h₁ : c = 0) hc

/-- A real level root forces a real parameter. -/
theorem im_eq_zero_of_real_levelRoot {z t : ℂ} (hz : z ≠ 0) (ht : t ∈ S.levelRoots z)
    (hre : t.im = 0) : z.im = 0 := by
  have hC := C_ne_zero_of_mem_levelRoots hz ht
  have htc : conj t = t := Complex.conj_eq_iff_im.mpr hre
  have hA' : conj (S.A t) = S.A t := by rw [← S.conjA, htc]
  have hC' : conj (S.C t) = S.C t := by rw [← S.conjC, htc]
  refine im_eq_zero_of_conj_pair hC (level_eq ht) ?_
  have := congrArg conj (level_eq ht)
  simpa [map_mul, map_sub, hA', hC'] using this

/-- **`lem:real-switching`, simplicity.**  Off the real axis every zero of `H_z` is
simple: a multiple zero is a critical point of `f`, `lem:pick-rigidity` makes it real,
and a real level root forces `z` real. -/
theorem deriv_pencil_ne_zero_of_im_ne_zero {z t : ℂ} (hz : z.im ≠ 0)
    (ht : t ∈ S.levelRoots z) : deriv (S.pencil z) t ≠ 0 := by
  intro hd
  have hz0 : z ≠ 0 := by rintro rfl; exact hz Complex.zero_im
  have hz1 : z ≠ 1 := by rintro rfl; exact hz Complex.one_im
  have hC := C_ne_zero_of_mem_levelRoots hz0 ht
  have hA := A_ne_zero_of_mem_levelRoots hz0 hz1 ht
  have hW : deriv S.A t * S.C t - S.A t * deriv S.C t = 0 := by
    have h := C_mul_deriv_pencil ht
    rw [hd, mul_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hz0
  exact hz (im_eq_zero_of_real_levelRoot hz0 ht
    (S.pick t (ne_zero_of_mem_levelRoots ht) hC hA hW))

/-- **`lem:real-switching`, distinct moduli.**  Off the real axis two distinct zeros of
`H_z` cannot share a modulus: `lem:circular-rigidity` would make them conjugate, and the
level relation at a conjugate pair forces `z` real. -/
theorem norm_ne_norm_of_im_ne_zero {z t₁ t₂ : ℂ} (hz : z.im ≠ 0)
    (h₁ : t₁ ∈ S.levelRoots z) (h₂ : t₂ ∈ S.levelRoots z) (hne : t₁ ≠ t₂) :
    ‖t₁‖ ≠ ‖t₂‖ := by
  intro hnorm
  refine hz ?_
  have hz0 : z ≠ 0 := by rintro rfl; exact absurd Complex.zero_im hz
  have hz1 : z ≠ 1 := by rintro rfl; exact absurd Complex.one_im hz
  have hC₁ := C_ne_zero_of_mem_levelRoots hz0 h₁
  have hC₂ := C_ne_zero_of_mem_levelRoots hz0 h₂
  have hl₁ := level_eq h₁
  have hl₂ := level_eq h₂
  have hA₁ : S.A t₁ ≠ 0 := A_ne_zero_of_mem_levelRoots hz0 hz1 h₁
  have hcross : S.A t₁ * S.C t₂ = S.A t₂ * S.C t₁ :=
    mul_left_cancel₀ hz0 (by linear_combination (S.C t₂) * hl₁ - (S.C t₁) * hl₂)
  rcases S.circular t₁ t₂ hnorm hC₁ hC₂ hA₁ (congrArg norm hcross) with h | h
  · exact absurd h hne
  · subst h
    refine im_eq_zero_of_conj_pair (a := S.A (conj t₂)) (c := S.C (conj t₂)) hC₁ hl₁ ?_
    rw [S.conjA, S.conjC]
    have := congrArg conj hl₂
    simpa [map_mul, map_sub] using this

/-! ### `eq:Sigma-real` -/

/-- `eq:Sigma-k` without reference to a rank: `z` carries two distinct level roots of
equal modulus.  Every `Σ_k` is contained in this set. -/
def HasEquimodularPair (S : SwitchingData) (z : ℂ) : Prop :=
  ∃ t₁ ∈ S.levelRoots z, ∃ t₂ ∈ S.levelRoots z, t₁ ≠ t₂ ∧ ‖t₁‖ = ‖t₂‖

/-- A level root of multiplicity at least two: the coincident case of an equimodular
pair. -/
def HasMultipleRoot (S : SwitchingData) (z : ℂ) : Prop :=
  ∃ t ∈ S.levelRoots z, deriv (S.pencil z) t = 0

theorem not_hasEquimodularPair {z : ℂ} (hz : z.im ≠ 0) : ¬ S.HasEquimodularPair z := by
  rintro ⟨t₁, h₁, t₂, h₂, hne, hnorm⟩
  exact norm_ne_norm_of_im_ne_zero hz h₁ h₂ hne hnorm

theorem not_hasMultipleRoot {z : ℂ} (hz : z.im ≠ 0) : ¬ S.HasMultipleRoot z := by
  rintro ⟨t, ht, hd⟩
  exact deriv_pencil_ne_zero_of_im_ne_zero hz ht hd

/-- **`eq:Sigma-real`.**  Off the real axis the modulus separates the level roots. -/
theorem injOn_norm_levelRoots {z : ℂ} (hz : z.im ≠ 0) :
    InjOn (fun t : ℂ => ‖t‖) (S.levelRoots z) := by
  intro t₁ h₁ t₂ h₂ h
  by_contra hne
  exact norm_ne_norm_of_im_ne_zero hz h₁ h₂ hne h

/-- No set disjoint from the real axis carries a collision, whether or not it is
compact: the two conclusions of `lem:real-switching` hold at every one of its points. -/
theorem no_collision_of_subset_compl_real {K : Set ℂ} (hK : K ⊆ {z : ℂ | z.im ≠ 0}) :
    ∀ z ∈ K, ¬ S.HasEquimodularPair z ∧ ¬ S.HasMultipleRoot z :=
  fun _ hz => ⟨not_hasEquimodularPair (hK hz), not_hasMultipleRoot (hK hz)⟩

end SwitchingData

/-! ## `lem:switching-parity`: the level value and its sign -/

/-- The level `c = 1 - 1/z` of `eq:level`, read on the real axis. -/
noncomputable def levelValue (z : ℝ) : ℝ := 1 - z⁻¹

theorem levelValue_neg {z : ℝ} (h₀ : 0 < z) (h₁ : z < 1) : levelValue z < 0 := by
  have h : z * z⁻¹ = 1 := mul_inv_cancel₀ h₀.ne'
  unfold levelValue
  nlinarith [h, h₀, h₁]

theorem levelValue_pos_of_neg {z : ℝ} (h : z < 0) : 0 < levelValue z := by
  have hz : z * z⁻¹ = 1 := mul_inv_cancel₀ h.ne
  unfold levelValue
  nlinarith [hz, h]

theorem levelValue_pos_of_one_lt {z : ℝ} (h : 1 < z) : 0 < levelValue z := by
  have hz : (0 : ℝ) < z := lt_trans one_pos h
  have hzi : z * z⁻¹ = 1 := mul_inv_cancel₀ hz.ne'
  unfold levelValue
  nlinarith [hzi, hz, h]

/-- The sign trichotomy of `eq:level`: the level value is negative exactly on the unit
segment, so `z` outside it carries a positive level. -/
theorem levelValue_pos_of_notMem_Icc {z : ℝ} (h : z ∉ Icc (0 : ℝ) 1) : 0 < levelValue z := by
  simp only [mem_Icc, not_and_or, not_le] at h
  rcases h with h | h
  · exact levelValue_pos_of_neg h
  · exact levelValue_pos_of_one_lt h

/-! ### The argument-principle bookkeeping -/

/-- **`lem:switching-parity` at a positive level.**

`hwind` is the winding count the argument principle supplies: the contribution `n` from
the positive ray is odd exactly when the level `c` separates `f(r)` from `f(-r)`.
`hsgn` is `eq:radial-signs`, `sgn f(-r) = (-1)^P` with `P` the number of poles inside the
contour, and `hN` is the total `N = n + P`.  With `|f(r)| < c < |f(-r)|` the total is
odd, so the switching rank `k = N + 1` is even: an even rank does not switch at a
positive level. -/
theorem odd_of_level_pos {c fr fmr : ℝ} {P : ℕ} {n N : ℤ} (hc : 0 < c)
    (hfr : |fr| < c) (hfmr : c < |fmr|) (hsgn : 0 < (-1 : ℝ) ^ P * fmr)
    (hwind : Odd n ↔ (fr - c) * (fmr - c) < 0) (hN : N = n + P) : Odd N := by
  have hfrc : fr - c < 0 := by have := (abs_lt.mp hfr).2; linarith
  rcases Nat.even_or_odd P with hP | hP
  · rw [hP.neg_one_pow, one_mul] at hsgn
    rw [abs_of_pos hsgn] at hfmr
    obtain ⟨m, hm⟩ := hwind.mpr (mul_neg_of_neg_of_pos hfrc (by linarith))
    obtain ⟨p, hp⟩ := hP
    exact ⟨m + p, by rw [hN, hm, hp]; push_cast; ring⟩
  · rw [hP.neg_one_pow, neg_one_mul, neg_pos] at hsgn
    rw [abs_of_neg hsgn] at hfmr
    have hfmrc : fmr - c < 0 := by linarith
    have hne : ¬ Odd n := fun h => absurd (hwind.mp h) (asymm (mul_pos_of_neg_of_neg hfrc hfmrc))
    obtain ⟨m, hm⟩ := (Int.even_or_odd n).resolve_right hne
    obtain ⟨p, hp⟩ := hP
    exact ⟨m + p, by rw [hN, hm, hp]; push_cast; ring⟩

/-- **`lem:switching-parity` at a negative level.**  The mirror of `odd_of_level_pos`:
with `c < 0` and `|f(r)| < |c| < |f(-r)|` the total `N` is even, so the switching rank
`k = N + 1` is odd.  An odd rank is the only one that switches inside `(0,1)`. -/
theorem even_of_level_neg {c fr fmr : ℝ} {P : ℕ} {n N : ℤ} (hc : c < 0)
    (hfr : |fr| < |c|) (hfmr : |c| < |fmr|) (hsgn : 0 < (-1 : ℝ) ^ P * fmr)
    (hwind : Odd n ↔ (fr - c) * (fmr - c) < 0) (hN : N = n + P) : Even N := by
  rw [abs_of_neg hc] at hfr hfmr
  have hfrc : 0 < fr - c := by have := (abs_lt.mp hfr).1; linarith
  rcases Nat.even_or_odd P with hP | hP
  · rw [hP.neg_one_pow, one_mul] at hsgn
    rw [abs_of_pos hsgn] at hfmr
    have hfmrc : 0 < fmr - c := by linarith
    have hne : ¬ Odd n := fun h => absurd (hwind.mp h) (asymm (mul_pos hfrc hfmrc))
    obtain ⟨m, hm⟩ := (Int.even_or_odd n).resolve_right hne
    obtain ⟨p, hp⟩ := hP
    exact ⟨m + p, by rw [hN, hm, hp]; push_cast; ring⟩
  · rw [hP.neg_one_pow, neg_one_mul, neg_pos] at hsgn
    rw [abs_of_neg hsgn] at hfmr
    obtain ⟨m, hm⟩ := hwind.mpr (mul_neg_of_pos_of_neg hfrc (by linarith))
    obtain ⟨p, hp⟩ := hP
    exact ⟨m + p + 1, by rw [hN, hm, hp]; push_cast; ring⟩

/-- The rank form: the switching rank is `k = N + 1`, so a positive level carries an
even rank. -/
theorem even_rank_of_level_pos {c fr fmr : ℝ} {P : ℕ} {n N : ℤ} (hc : 0 < c)
    (hfr : |fr| < c) (hfmr : c < |fmr|) (hsgn : 0 < (-1 : ℝ) ^ P * fmr)
    (hwind : Odd n ↔ (fr - c) * (fmr - c) < 0) (hN : N = n + P) : Even (N + 1) := by
  obtain ⟨m, hm⟩ := odd_of_level_pos hc hfr hfmr hsgn hwind hN
  exact ⟨m + 1, by omega⟩

/-- The rank form at a negative level: the rank is odd. -/
theorem odd_rank_of_level_neg {c fr fmr : ℝ} {P : ℕ} {n N : ℤ} (hc : c < 0)
    (hfr : |fr| < |c|) (hfmr : |c| < |fmr|) (hsgn : 0 < (-1 : ℝ) ^ P * fmr)
    (hwind : Odd n ↔ (fr - c) * (fmr - c) < 0) (hN : N = n + P) : Odd (N + 1) := by
  obtain ⟨m, hm⟩ := even_of_level_neg hc hfr hfmr hsgn hwind hN
  exact ⟨m, by omega⟩

/-! ### `eq:Sigma-unit` -/

/-- **`eq:Sigma-unit`, odd ranks.**  `parity` is the conclusion of `lem:switching-parity`
in the form it is proved — a positive level carries an even rank — so an odd rank
switches only inside the unit segment. -/
theorem sigma_subset_Icc_of_odd {Sigma : ℕ → Set ℝ}
    (parity : ∀ (k : ℕ) (z : ℝ), z ∈ Sigma k → 0 < levelValue z → Even k)
    {k : ℕ} (hk : Odd k) : Sigma k ⊆ Icc (0 : ℝ) 1 := by
  intro z hz
  by_contra h
  exact (Nat.not_even_iff_odd.mpr hk) (parity k z hz (levelValue_pos_of_notMem_Icc h))

/-- **`eq:Sigma-unit`, even ranks.**  An even rank does not switch inside `(0,1)` at
all. -/
theorem sigma_inter_Ioo_eq_empty_of_even {Sigma : ℕ → Set ℝ}
    (parity : ∀ (k : ℕ) (z : ℝ), z ∈ Sigma k → levelValue z < 0 → Odd k)
    {k : ℕ} (hk : Even k) : Sigma k ∩ Ioo (0 : ℝ) 1 = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro z ⟨hz, h₀, h₁⟩
  exact (Nat.not_odd_iff_even.mpr hk) (parity k z hz (levelValue_neg h₀ h₁))

namespace SwitchingData

/-- The closing sentence of `lem:switching-parity`.  For a nonrational symbol
`lem:real-switching` puts the whole switching set on the real axis, which upgrades
`eq:Sigma-unit` from `Σ_k ∩ ℝ ⊆ [0,1]` to `Σ_k ⊆ [0,1]`. -/
theorem switchingSet_subset_Icc_of_odd (S : SwitchingData) {Sigma : ℕ → Set ℂ} {k : ℕ}
    (hcoll : ∀ z ∈ Sigma k, S.HasEquimodularPair z ∨ S.HasMultipleRoot z)
    (hunit : ∀ z ∈ Sigma k, z.im = 0 → z.re ∈ Icc (0 : ℝ) 1) :
    Sigma k ⊆ {z : ℂ | z.im = 0 ∧ z.re ∈ Icc (0 : ℝ) 1} := by
  intro z hz
  have him : z.im = 0 := by
    by_contra h
    rcases hcoll z hz with hc | hc
    · exact not_hasEquimodularPair h hc
    · exact not_hasMultipleRoot h hc
  exact ⟨him, hunit z hz him⟩

end SwitchingData

/-! ## `lem:no-escape`: the coefficient obstruction -/

/-- **The coefficient obstruction of `lem:no-escape`.**  If `A + qC` were a polynomial,
every Taylor coefficient above its degree would vanish; with
`A(t) = Σ (-1)^m e_m(α) t^m` and `C(t) = Σ e_m(β) t^m` that reads
`(-1)^m e_m(α) + q e_m(β) = 0`.  Positivity of the numerator coefficients makes it
impossible.

A single coefficient can vanish — for `α = β` and `q = 1` every odd one does — so the
hypotheses are taken at two consecutive indices, which is what eliminates `q`. -/
theorem no_escape_coefficients {ea eb : ℕ → ℝ} {q : ℂ} {M : ℕ}
    (hea : ∀ m, M ≤ m → 0 < ea m) (heb : ∀ m, M ≤ m → 0 ≤ eb m)
    (h : ∀ m, M ≤ m → (-1 : ℂ) ^ m * (ea m : ℂ) + q * (eb m : ℂ) = 0) : False := by
  have hne : ∀ m : ℕ, ((-1 : ℂ)) ^ m ≠ 0 := fun m => pow_ne_zero _ (by norm_num)
  have hpos : ∀ m, M ≤ m → 0 < eb m := by
    intro m hm
    rcases (heb m hm).lt_or_eq with h' | h'
    · exact h'
    · exfalso
      have hz : ((eb m : ℝ) : ℂ) = 0 := by rw [← h']; norm_num
      have hm' := h m hm
      rw [hz, mul_zero, add_zero] at hm'
      exact absurd (Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp hm').resolve_left (hne m)))
        (hea m hm).ne'
  have h0 := h M le_rfl
  have h1 := h (M + 1) (Nat.le_succ M)
  have key : ((-1 : ℂ)) ^ M * ((ea M * eb (M + 1) + ea (M + 1) * eb M : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination (eb (M + 1) : ℂ) * h0 - (eb M : ℂ) * h1
  have hreal := Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp key).resolve_left (hne M))
  nlinarith [hea M le_rfl, hea (M + 1) (Nat.le_succ M), hpos M le_rfl,
    hpos (M + 1) (Nat.le_succ M), hreal]

/-- **`lem:no-escape` when the exponential factor is absent.**  With both parameter
families infinite, `A + qC` has no polynomial Taylor expansion, for any `q`.

Reaching the lemma's conclusion from this needs the step the paper takes first and
Mathlib cannot: finitely many zeros would give `A + qC = P e^{ct}` by Hadamard
factorization, and the indicator comparison forces `c = 0`.  Non-polynomiality on its
own bounds no zero count — `exp` is entire, transcendental and zero-free. -/
theorem not_polynomial_of_esymm_pos {ea eb : ℕ → ℝ} {q : ℂ} (P : Polynomial ℂ)
    (hea : ∀ m, 0 < ea m) (heb : ∀ m, 0 ≤ eb m)
    (h : ∀ m, P.coeff m = (-1 : ℂ) ^ m * (ea m : ℂ) + q * (eb m : ℂ)) : False := by
  refine no_escape_coefficients (q := q) (M := P.natDegree + 1) (fun m _ => hea m)
    (fun m _ => heb m) (fun m hm => ?_)
  rw [← h m]
  exact P.coeff_eq_zero_of_natDegree_lt (by omega)

/-- The one-sided branch: when only the pole family is infinite, a polynomial `A + qC`
forces `q = 0`, which `lem:no-escape` excludes by hypothesis. -/
theorem eq_zero_of_esymm_pos {eb : ℕ → ℝ} {q : ℂ} {M : ℕ}
    (heb : ∀ m, M ≤ m → 0 < eb m) (h : ∀ m, M ≤ m → q * (eb m : ℂ) = 0) : q = 0 := by
  rcases mul_eq_zero.mp (h M le_rfl) with h' | h'
  · exact h'
  · exact absurd (Complex.ofReal_eq_zero.mp h') (heb M le_rfl).ne'

/-! ## `lem:rank-critical-points` -/

/-- **`lem:rank-critical-points`, the zero gap.**  Between consecutive zeros of the
symbol Rolle supplies an interior critical point, and the symbol is negative there, so
the critical value is negative. -/
theorem exists_critical_point_Ioo_of_eq {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hval : f a = f b)
    (hneg : ∀ t ∈ Ioo a b, f t < 0) :
    ∃ τ ∈ Ioo a b, deriv f τ = 0 ∧ f τ < 0 := by
  obtain ⟨τ, hτ, hd⟩ := exists_deriv_eq_zero hab hcont hval
  exact ⟨τ, hτ, hd, hneg τ hτ⟩

/-- **`lem:rank-critical-points`, the pole gap.**  Between consecutive poles the symbol
is negative and tends to `-∞` at both ends, so it attains an interior maximum. -/
theorem exists_isLocalMax_of_tendsto_atBot {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hneg : ∀ t ∈ Ioo a b, f t < 0)
    (ha : Tendsto f (𝓝[>] a) atBot) (hb : Tendsto f (𝓝[<] b) atBot) :
    ∃ τ ∈ Ioo a b, IsLocalMax f τ ∧ f τ < 0 := by
  set c := (a + b) / 2 with hcdef
  have hca : a < c := by rw [hcdef]; linarith
  have hcb : c < b := by rw [hcdef]; linarith
  obtain ⟨a', ha', hA⟩ :=
    mem_nhdsGT_iff_exists_Ioo_subset.mp (ha.eventually (eventually_lt_atBot (f c)))
  obtain ⟨b', hb', hB⟩ :=
    mem_nhdsLT_iff_exists_Ioo_subset.mp (hb.eventually (eventually_lt_atBot (f c)))
  set p := (a + min a' c) / 2 with hpdef
  set q := (max b' c + b) / 2 with hqdef
  have hap : a < p := by
    have : a < min a' c := lt_min ha' hca
    rw [hpdef]; linarith
  have hpc : p < c := by
    have : min a' c ≤ c := min_le_right _ _
    rw [hpdef]; linarith
  have hpa' : p < a' := by
    have : min a' c ≤ a' := min_le_left _ _
    rw [hpdef]; linarith
  have hcq : c < q := by
    have : c ≤ max b' c := le_max_right _ _
    rw [hqdef]; linarith
  have hqb : q < b := by
    have : max b' c < b := max_lt hb' hcb
    rw [hqdef]; linarith
  have hb'q : b' < q := by
    have : b' ≤ max b' c := le_max_left _ _
    rw [hqdef]; linarith
  have hfp : f p < f c := hA ⟨hap, hpa'⟩
  have hfq : f q < f c := hB ⟨hb'q, hqb⟩
  have hpq : p < q := lt_trans hpc hcq
  have hsub : Icc p q ⊆ Ioo a b := fun t ht => ⟨lt_of_lt_of_le hap ht.1, lt_of_le_of_lt ht.2 hqb⟩
  obtain ⟨τ, hτmem, hτmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hpq.le) (hcont.mono hsub)
  have hcmem : c ∈ Icc p q := ⟨hpc.le, hcq.le⟩
  have hfc : f c ≤ f τ := hτmax hcmem
  have hτp : p < τ := by
    rcases hτmem.1.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hfc) (by linarith)
  have hτq : τ < q := by
    rcases hτmem.2.lt_or_eq with h | h
    · exact h
    · exact absurd (h ▸ hfc) (by linarith)
  exact ⟨τ, hsub hτmem, hτmax.isLocalMax (Icc_mem_nhds hτp hτq), hneg τ (hsub hτmem)⟩

/-- The critical point of `exists_isLocalMax_of_tendsto_atBot`, in derivative form. -/
theorem exists_critical_point_of_tendsto_atBot {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hneg : ∀ t ∈ Ioo a b, f t < 0)
    (ha : Tendsto f (𝓝[>] a) atBot) (hb : Tendsto f (𝓝[<] b) atBot) :
    ∃ τ ∈ Ioo a b, deriv f τ = 0 ∧ f τ < 0 := by
  obtain ⟨τ, hτ, hmax, hv⟩ := exists_isLocalMax_of_tendsto_atBot hab hcont hneg ha hb
  exact ⟨τ, hτ, hmax.deriv_eq_zero, hv⟩

/-- **`lem:rank-critical-points`, uniqueness.**  `lem:pick-rigidity` makes the Pick
function `R(x) = -x f'(x) / f(x)` strictly increasing, so it vanishes at most once on a
gap; where its zeros are exactly the critical points of `f`, at most one critical point
survives. -/
theorem subsingleton_critical_of_strictMonoOn {f R : ℝ → ℝ} {a b : ℝ}
    (hR : StrictMonoOn R (Ioo a b)) (hzero : ∀ x ∈ Ioo a b, R x = 0 ↔ deriv f x = 0) :
    ∀ σ ∈ Ioo a b, ∀ τ ∈ Ioo a b, deriv f σ = 0 → deriv f τ = 0 → σ = τ :=
  fun σ hσ τ hτ hdσ hdτ =>
    hR.injOn hσ hτ (((hzero σ hσ).mpr hdσ).trans ((hzero τ hτ).mpr hdτ).symm)

/-- **`lem:rank-critical-points` on a zero gap.**  Exactly one critical point, with a
negative critical value: Rolle for existence, `lem:pick-rigidity` for uniqueness. -/
theorem existsUnique_critical_point_of_pick {f R : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Icc a b)) (hval : f a = f b) (hneg : ∀ t ∈ Ioo a b, f t < 0)
    (hR : StrictMonoOn R (Ioo a b)) (hzero : ∀ x ∈ Ioo a b, R x = 0 ↔ deriv f x = 0) :
    ∃! τ, τ ∈ Ioo a b ∧ deriv f τ = 0 ∧ f τ < 0 := by
  obtain ⟨τ, hτ, hd, hv⟩ := exists_critical_point_Ioo_of_eq hab hcont hval hneg
  exact ⟨τ, ⟨hτ, hd, hv⟩, fun σ hσ =>
    subsingleton_critical_of_strictMonoOn hR hzero σ hσ.1 τ hτ hσ.2.1 hd⟩

/-- The pole-gap counterpart of `existsUnique_critical_point_of_pick`. -/
theorem existsUnique_critical_point_of_pick_atBot {f R : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn f (Ioo a b)) (hneg : ∀ t ∈ Ioo a b, f t < 0)
    (ha : Tendsto f (𝓝[>] a) atBot) (hb : Tendsto f (𝓝[<] b) atBot)
    (hR : StrictMonoOn R (Ioo a b)) (hzero : ∀ x ∈ Ioo a b, R x = 0 ↔ deriv f x = 0) :
    ∃! τ, τ ∈ Ioo a b ∧ deriv f τ = 0 ∧ f τ < 0 := by
  obtain ⟨τ, hτ, hd, hv⟩ := exists_critical_point_of_tendsto_atBot hab hcont hneg ha hb
  exact ⟨τ, ⟨hτ, hd, hv⟩, fun σ hσ =>
    subsingleton_critical_of_strictMonoOn hR hzero σ hσ.1 τ hτ hσ.2.1 hd⟩

/-! ## Ordered moduli

The proof of `lem:no-escape` orders the level roots by modulus and needs each ordered
modulus to depend continuously on `z`.  That splits into local continuity of the zero
multiset, which is a Rouché argument, and continuity of the sorting.  The sorting half is
`Shields.orderStat`, the `k`-th smallest of a finite family of reals in min–max form, together
with its `1`-Lipschitz bound for the sup norm and the two counts that pin its value; it is
shared across the papers in this repository.  The names are re-exported here, so every
reference in this development resolves exactly as before. -/

export Shields (subsetMax orderStat bddBelow_range_subsetMax orderStat_le_subsetMax
  subsetMax_le_add orderStat_le_add abs_orderStat_sub_le lipschitzWith_orderStat
  continuous_orderStat orderStat_of_monotone orderStat_le_of_card_le le_orderStat_of_card_le
  orderStat_eq_of_card card_filter_le_eq_add orderStat_pair_eq_of_coalescence)

end EdreiClass
