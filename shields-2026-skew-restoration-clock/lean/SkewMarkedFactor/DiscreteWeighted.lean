-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteWeighted.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteWeighted.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewMarkedFactor.MixedChain

/-!
# The `h₂` coefficient of the penultimate iterate

«Weighted activity for discrete interiors» (`prop:weighted-activity`) of
`shields-2026-skew-marked-factor.tex`.

In the complete-homogeneous coordinates `B = B₁ = p V₁ + ρ δ₁` is the derivation
`h_j ↦ c_j h_{j-1}`, `c_j = p (j-1) + ρ`.  With the derivations
`E h_j = j(j-1) h_j`, `W h_j = (j-1) c_j h_{j-1}`, `Z h_j = c_j c_{j-1} h_{j-2}`,
one has `[B,E] = 2W`, `[B,W] = Z`, `[B,Z] = 0`, hence for `Q` of weight `a = n+2`
`B^a (E Q) = a (a-1) Z (B^{a-2} Q)`, and `Z (α h₂ + β h₁²) = α c₂ c₁`.
Applying the terminal evaluation to `E Q` gives
`α · a(a-1) ρ (p+ρ) = a! p^a (E Q)(1^{ρ/p})`.
-/

noncomputable section
namespace SkewMarkedFactor
open SkewGluing SkewGluing.Plan MvPolynomial

/-! ### Coefficients -/

def aB (p ρ : ℚ) (j : ℤ) : ℚ := p * ((j : ℚ) - 1) + ρ
def aE (j : ℤ) : ℚ := (j : ℚ) * ((j : ℚ) - 1)
def aW (p ρ : ℚ) (j : ℤ) : ℚ := ((j : ℚ) - 1) * aB p ρ j
def aZ (p ρ : ℚ) (j : ℤ) : ℚ := aB p ρ j * aB p ρ (j - 1)

/-- `E h_j = j (j-1) h_j`. -/
def Edd : Derivation ℚ Lambda Lambda :=
  MvPolynomial.mkDerivation ℚ fun m : ℕ+ => C (aE (m : ℤ)) * hh ((m : ℤ) - 0)

def Wd (p ρ : ℚ) : Derivation ℚ Lambda Lambda :=
  MvPolynomial.mkDerivation ℚ fun m : ℕ+ => C (aW p ρ (m : ℤ)) * hh ((m : ℤ) - 1)

def Zd (p ρ : ℚ) : Derivation ℚ Lambda Lambda :=
  MvPolynomial.mkDerivation ℚ fun m : ℕ+ => C (aZ p ρ (m : ℤ)) * hh ((m : ℤ) - 2)

theorem Edd_X (m : ℕ+) : Edd (X m) = C (aE (m : ℤ)) * hh ((m : ℤ) - 0) := by
  unfold Edd
  exact MvPolynomial.mkDerivation_X ℚ _ m

theorem Wd_X (p ρ : ℚ) (m : ℕ+) : Wd p ρ (X m) = C (aW p ρ (m : ℤ)) * hh ((m : ℤ) - 1) := by
  unfold Wd
  exact MvPolynomial.mkDerivation_X ℚ _ m

theorem Zd_X (p ρ : ℚ) (m : ℕ+) : Zd p ρ (X m) = C (aZ p ρ (m : ℤ)) * hh ((m : ℤ) - 2) := by
  unfold Zd
  exact MvPolynomial.mkDerivation_X ℚ _ m

theorem mixedOp_X (p ρ : ℚ) (m : ℕ+) :
    mixedOp p ρ 1 (X m) = C (aB p ρ (m : ℤ)) * hh ((m : ℤ) - 1) := by
  rw [mixedOp_apply, wDeriv_X, pDeriv_X]
  simp only [aB, Nat.cast_one, Int.cast_natCast, map_add, map_mul, map_sub, map_one]
  ring

theorem Dmul_C (D : Derivation ℚ Lambda Lambda) (a : ℚ) (y : Lambda) :
    D (C a * y) = C a * D y := by
  rw [Derivation.leibniz, MvPolynomial.derivation_C]
  simp

theorem Dnat (D : Derivation ℚ Lambda Lambda) (n : ℕ) (y : Lambda) :
    D ((n : Lambda) * y) = (n : Lambda) * D y := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

/-- A derivation acting on generators by `X m ↦ a(m) h_{m-t}` acts so on every `h_j`. -/
theorem deriv_hh (D : Derivation ℚ Lambda Lambda) (a : ℤ → ℚ) (t : ℤ) (ht : 0 ≤ t)
    (hX : ∀ m : ℕ+, D (X m) = C (a (m : ℤ)) * hh ((m : ℤ) - t))
    (h0 : a 0 = 0 ∨ 1 ≤ t) (j : ℤ) : D (hh j) = C (a j) * hh (j - t) := by
  rcases lt_trichotomy j 0 with hj | hj | hj
  · rw [hh_of_neg hj, hh_of_neg (by omega : j - t < 0)]
    simp
  · subst hj
    rw [hh_zero, Derivation.map_one_eq_zero]
    rcases h0 with h | h
    · rw [h]; simp
    · rw [hh_of_neg (by omega : (0 : ℤ) - t < 0)]; simp
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj.le
    have hn : 0 < n := by omega
    have h1 : hPos n = (X ⟨n, hn⟩ : Lambda) := hPos_pnat ⟨n, hn⟩
    have h2 := hX ⟨n, hn⟩
    simp only [PNat.mk_coe] at h2
    rw [hh_natCast, h1]
    exact h2

theorem mixedOp_hh (p ρ : ℚ) (j : ℤ) :
    mixedOp p ρ 1 (hh j) = C (aB p ρ j) * hh (j - 1) :=
  deriv_hh (mixedOp p ρ 1) (aB p ρ) 1 (by norm_num) (mixedOp_X p ρ) (Or.inr le_rfl) j

theorem Edd_hh (j : ℤ) : Edd (hh j) = C (aE j) * hh (j - 0) :=
  deriv_hh Edd aE 0 le_rfl Edd_X (Or.inl (by simp [aE])) j

theorem Wd_hh (p ρ : ℚ) (j : ℤ) : Wd p ρ (hh j) = C (aW p ρ j) * hh (j - 1) :=
  deriv_hh (Wd p ρ) (aW p ρ) 1 (by norm_num) (Wd_X p ρ) (Or.inr le_rfl) j

theorem Zd_hh (p ρ : ℚ) (j : ℤ) : Zd p ρ (hh j) = C (aZ p ρ j) * hh (j - 2) :=
  deriv_hh (Zd p ρ) (aZ p ρ) 2 (by norm_num) (Zd_X p ρ) (Or.inr (by norm_num)) j

/-! ### Commutators -/

theorem comm_BE (p ρ : ℚ) : ⁅mixedOp p ρ 1, Edd⁆ = (2 : ℚ) • Wd p ρ := by
  apply MvPolynomial.derivation_ext
  intro m
  rw [Derivation.commutator_apply, Derivation.smul_apply, Edd_X, mixedOp_X, Dmul_C, Dmul_C,
    mixedOp_hh, Edd_hh, Wd_X, MvPolynomial.smul_eq_C_mul]
  have hsc : aE (m : ℤ) * aB p ρ ((m : ℤ) - 0) - aB p ρ (m : ℤ) * aE ((m : ℤ) - 1) =
      2 * aW p ρ (m : ℤ) := by
    simp only [aE, aB, aW, Int.cast_sub, Int.cast_one, sub_zero]
    ring
  have hC := congrArg (C : ℚ →+* Lambda) hsc
  simp only [map_sub, map_mul] at hC
  simp only [sub_zero]
  simp only [sub_zero] at hC
  linear_combination (hh ((m : ℤ) - 1)) * hC

theorem comm_BW (p ρ : ℚ) : ⁅mixedOp p ρ 1, Wd p ρ⁆ = Zd p ρ := by
  apply MvPolynomial.derivation_ext
  intro m
  rw [Derivation.commutator_apply, Wd_X, mixedOp_X, Dmul_C, Dmul_C, mixedOp_hh, Wd_hh, Zd_X]
  have e : (m : ℤ) - 1 - 1 = (m : ℤ) - 2 := by ring
  rw [e]
  have hsc : aW p ρ (m : ℤ) * aB p ρ ((m : ℤ) - 1) - aB p ρ (m : ℤ) * aW p ρ ((m : ℤ) - 1) =
      aZ p ρ (m : ℤ) := by
    simp only [aZ, aB, aW, Int.cast_sub, Int.cast_one]
    ring
  have hC := congrArg (C : ℚ →+* Lambda) hsc
  simp only [map_sub, map_mul] at hC
  linear_combination (hh ((m : ℤ) - 2)) * hC

theorem comm_BZ (p ρ : ℚ) : ⁅mixedOp p ρ 1, Zd p ρ⁆ = 0 := by
  apply MvPolynomial.derivation_ext
  intro m
  rw [Derivation.commutator_apply, Zd_X, mixedOp_X, Dmul_C, Dmul_C, mixedOp_hh, Zd_hh]
  have e : (m : ℤ) - 2 - 1 = (m : ℤ) - 1 - 2 := by ring
  rw [e]
  have hsc : aZ p ρ (m : ℤ) * aB p ρ ((m : ℤ) - 2) - aB p ρ (m : ℤ) * aZ p ρ ((m : ℤ) - 1) = 0 := by
    simp only [aZ, aB, Int.cast_sub, Int.cast_one, Int.cast_ofNat]
    ring
  have hC := congrArg (C : ℚ →+* Lambda) hsc
  simp only [map_sub, map_mul, map_zero] at hC
  simp only [Derivation.zero_apply]
  linear_combination (hh ((m : ℤ) - 1 - 2)) * hC

/-! ### Function-level identities -/

theorem B_E (p ρ : ℚ) (f : Lambda) :
    mixedOp p ρ 1 (Edd f) = Edd (mixedOp p ρ 1 f) + 2 * Wd p ρ f := by
  have h := congrArg (fun D : Derivation ℚ Lambda Lambda => D f) (comm_BE p ρ)
  simp only [Derivation.commutator_apply, two_smul, Derivation.add_apply] at h
  linear_combination h

theorem B_W (p ρ : ℚ) (f : Lambda) :
    mixedOp p ρ 1 (Wd p ρ f) = Wd p ρ (mixedOp p ρ 1 f) + Zd p ρ f := by
  have h := congrArg (fun D : Derivation ℚ Lambda Lambda => D f) (comm_BW p ρ)
  simp only [Derivation.commutator_apply] at h
  linear_combination h

theorem B_Z (p ρ : ℚ) (f : Lambda) :
    mixedOp p ρ 1 (Zd p ρ f) = Zd p ρ (mixedOp p ρ 1 f) := by
  have h := congrArg (fun D : Derivation ℚ Lambda Lambda => D f) (comm_BZ p ρ)
  simp only [Derivation.commutator_apply, Derivation.zero_apply] at h
  linear_combination h

theorem iter_BZ (p ρ : ℚ) : ∀ (n : ℕ) (f : Lambda),
    (mixedOp p ρ 1)^[n] (Zd p ρ f) = Zd p ρ ((mixedOp p ρ 1)^[n] f) := by
  intro n
  induction n with
  | zero => intro f; rfl
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, B_Z, ih]

theorem iter_BW (p ρ : ℚ) : ∀ (n : ℕ) (f : Lambda),
    (mixedOp p ρ 1)^[n + 1] (Wd p ρ f) =
      Wd p ρ ((mixedOp p ρ 1)^[n + 1] f) +
        ((n + 1 : ℕ) : Lambda) * Zd p ρ ((mixedOp p ρ 1)^[n] f) := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [Function.iterate_one, Function.iterate_zero, id, B_W, Nat.cast_one, one_mul,
      zero_add]
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply' _ (n + 1), ih, map_add, B_W, Dnat, B_Z,
      Function.iterate_succ_apply' _ (n + 1), Function.iterate_succ_apply' _ n]
    push_cast
    ring

theorem iter_BE (p ρ : ℚ) : ∀ (n : ℕ) (f : Lambda),
    (mixedOp p ρ 1)^[n + 2] (Edd f) =
      Edd ((mixedOp p ρ 1)^[n + 2] f) +
        ((2 * (n + 2) : ℕ) : Lambda) * Wd p ρ ((mixedOp p ρ 1)^[n + 1] f) +
        (((n + 2) * (n + 1) : ℕ) : Lambda) * Zd p ρ ((mixedOp p ρ 1)^[n] f) := by
  intro n
  induction n with
  | zero =>
    intro f
    simp only [Function.iterate_succ_apply', Function.iterate_zero, id]
    rw [B_E, map_add, B_E, ← Nat.cast_ofNat (R := Lambda) (n := 2), Dnat, B_W]
    push_cast
    ring
  | succ n ih =>
    intro f
    rw [Function.iterate_succ_apply' _ (n + 2), ih, map_add, map_add, B_E, Dnat, Dnat, B_W, B_Z,
      Function.iterate_succ_apply' _ (n + 2), Function.iterate_succ_apply' _ (n + 1),
      Function.iterate_succ_apply' _ n]
    push_cast
    ring

/-! ### `E` preserves weight -/

theorem Edd_C (c : ℚ) : Edd (C c : Lambda) = 0 := MvPolynomial.derivation_C _ _

theorem Edd_X' (m : ℕ+) : Edd (X m) = C (aE (m : ℤ)) * X m := by
  rw [Edd_X, sub_zero, hh_pnat]

theorem Edd_monomial_one (d : ℕ+ →₀ ℕ) :
    ∃ s : ℚ, Edd (monomial d (1 : ℚ)) = C s * monomial d (1 : ℚ) := by
  induction d using Finsupp.induction with
  | zero =>
    refine ⟨0, ?_⟩
    have : (monomial (0 : ℕ+ →₀ ℕ) (1 : ℚ) : Lambda) = 1 := by
      rw [← MvPolynomial.C_apply, map_one]
    rw [this, Derivation.map_one_eq_zero]
    simp
  | single_add i n d' hi hn ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hm : (monomial (Finsupp.single i (k + 1) + d') (1 : ℚ) : Lambda) =
        X i ^ (k + 1) * monomial d' (1 : ℚ) := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
    have hs : Edd (X i ^ (k + 1)) = C (((k + 1 : ℕ) : ℚ) * aE (i : ℤ)) * X i ^ (k + 1) := by
      rw [Derivation.leibniz_pow, Edd_X']
      simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel, map_mul, map_natCast]
      ring
    refine ⟨((k + 1 : ℕ) : ℚ) * aE (i : ℤ) + t, ?_⟩
    rw [hm, Derivation.leibniz, hs, ht]
    simp only [smul_eq_mul, map_add]
    ring

theorem Edd_homogeneous {a : ℕ} {f : Lambda} (hf : IsWeightedHomogeneous degWeight f a) :
    IsWeightedHomogeneous degWeight (Edd f) a := by
  classical
  have hmono : f = ∑ d ∈ f.support, monomial d (f.coeff d) := MvPolynomial.as_sum f
  have hd : ∀ d ∈ f.support, Finsupp.weight degWeight d = a := fun d hd =>
    hf (MvPolynomial.mem_support_iff.mp hd)
  rw [hmono, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hdm => ?_
  obtain ⟨s, hs⟩ := Edd_monomial_one d
  have e : (monomial d (f.coeff d) : Lambda) = C (f.coeff d) * monomial d (1 : ℚ) := by
    rw [MvPolynomial.C_mul_monomial, mul_one]
  rw [e, Dmul_C, hs]
  have h1 : IsWeightedHomogeneous degWeight (monomial d (1 : ℚ) : Lambda) a :=
    isWeightedHomogeneous_monomial _ _ _ (hd d hdm)
  exact (h1.C_mul s).C_mul _

/-! ### Weight two -/

theorem weight_two_cases (d : ℕ+ →₀ ℕ) (hd : Finsupp.weight degWeight d = 2) :
    d = Finsupp.single (1 : ℕ+) 2 ∨ d = Finsupp.single (2 : ℕ+) 1 := by
  classical
  have hsup : d.support ⊆ ({1, 2} : Finset ℕ+) := by
    intro k hk
    have hne : d k ≠ 0 := Finsupp.mem_support_iff.mp hk
    have ht := Finsupp.le_weight_of_ne_zero' degWeight hne
    simp only [degWeight, hd] at ht
    have hk1 : 0 < (k : ℕ) := k.pos
    have hcases : (k : ℕ) = 1 ∨ (k : ℕ) = 2 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hcases with h | h
    · exact Or.inl (PNat.coe_injective (by simpa using h))
    · exact Or.inr (PNat.coe_injective (by simpa using h))
  have h1 := Finsupp.sum_of_support_subset d hsup Finsupp.single
    (fun i _ => Finsupp.single_zero i)
  rw [Finsupp.sum_single,
    Finset.sum_insert (show (1 : ℕ+) ∉ ({2} : Finset ℕ+) by decide),
    Finset.sum_singleton] at h1
  have hw : Finsupp.weight degWeight d = Finsupp.weight degWeight
      (Finsupp.single (1 : ℕ+) (d 1) + Finsupp.single (2 : ℕ+) (d 2)) := by
    rw [← h1]
  rw [hd] at hw
  simp [Finsupp.weight_single, degWeight] at hw
  have hcases : (d 1 = 2 ∧ d 2 = 0) ∨ (d 1 = 0 ∧ d 2 = 1) := by omega
  rcases hcases with ⟨a, b⟩ | ⟨a, b⟩
  · left
    rw [h1, a, b]
    simp
  · right
    rw [h1, a, b]
    simp

/-- A homogeneous function of weight two is `α h₂ + β h₁²`. -/
theorem homogeneous_two {f : Lambda} (hf : IsWeightedHomogeneous degWeight f 2) :
    ∃ α β : ℚ, f = C α * X 2 + C β * X 1 ^ 2 := by
  classical
  refine ⟨f.coeff (Finsupp.single 2 1), f.coeff (Finsupp.single 1 2), ?_⟩
  ext d
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X_pow]
  by_cases h2 : d = Finsupp.single 2 1
  · subst h2
    have : (Finsupp.single (2 : ℕ+) 1 : ℕ+ →₀ ℕ) ≠ Finsupp.single 1 2 := by
      intro h
      have := congrArg (fun g : ℕ+ →₀ ℕ => g 2) h
      simp at this
    simp [Ne.symm this]
  · by_cases h1 : d = Finsupp.single 1 2
    · subst h1
      have : (Finsupp.single (1 : ℕ+) 2 : ℕ+ →₀ ℕ) ≠ Finsupp.single 2 1 := by
        intro h
        have := congrArg (fun g : ℕ+ →₀ ℕ => g 2) h
        simp at this
      simp [Ne.symm this]
    · have hz : f.coeff d = 0 := by
        by_contra hne
        rcases weight_two_cases d (hf hne) with h | h
        · exact h1 h
        · exact h2 h
      rw [hz]
      simp [Ne.symm h2, Ne.symm h1]

/-! ### Extraction of the `h₂` coefficient -/

theorem iter_homogeneous (p ρ : ℚ) : ∀ (j a : ℕ) {f : Lambda},
    IsWeightedHomogeneous degWeight f a →
      IsWeightedHomogeneous degWeight ((mixedOp p ρ 1)^[j] f) (a - j) := by
  intro j
  induction j with
  | zero => intro a f hf; simpa using hf
  | succ j ih =>
    intro a f hf
    rw [Function.iterate_succ_apply]
    have h := (mixedOp_homogeneous p ρ (k := 1) one_pos hf).1
    have := ih (a - 1) h
    rwa [show a - 1 - j = a - (j + 1) by omega] at this

theorem Wd_C_X1 (p ρ κ : ℚ) : Wd p ρ (C κ * X 1) = 0 := by
  rw [Dmul_C, Wd_X]
  simp [aW]

theorem Zd_weight_two (p ρ α β : ℚ) :
    Zd p ρ (C α * X 2 + C β * X 1 ^ 2) = C (α * (aB p ρ 2 * aB p ρ 1)) := by
  have h2 : Zd p ρ (X 2) = C (aB p ρ 2 * aB p ρ 1) := by
    have := Zd_X p ρ 2
    simp only [aZ] at this
    rw [this]
    have e : (((2 : ℕ+) : ℕ) : ℤ) - 2 = 0 := by simp
    simp only [PNat.val_ofNat, Nat.cast_ofNat, sub_self, hh_zero, mul_one]
    norm_num
  have h1 : Zd p ρ (X 1) = 0 := by
    rw [Zd_X]
    have e : (((1 : ℕ+) : ℕ) : ℤ) - 2 < 0 := by simp
    rw [hh_of_neg e, mul_zero]
  rw [map_add, Dmul_C, Dmul_C, Derivation.leibniz_pow, h2, h1]
  simp only [smul_eq_mul, mul_zero, smul_zero, add_zero]
  simp only [map_mul]

/-- **Differs from the paper's route.** The commutators give the weight-two coefficient without
expanding the iterated Leibniz rule over every complete-generator monomial. -/
theorem h2_extraction (p ρ : ℚ) (hp : p ≠ 0) {n : ℕ} {Q : Lambda}
    (hQ : IsWeightedHomogeneous degWeight Q (n + 2)) :
    ∃ α β : ℚ, (mixedOp p ρ 1)^[n] Q = C α * X 2 + C β * X 1 ^ 2 ∧
      α * (((n + 2) * (n + 1) : ℕ) : ℚ) * (ρ * (p + ρ)) =
        ((n + 2).factorial : ℚ) * p ^ (n + 2) * powerSumSpecialize (ρ / p) (Edd Q) := by
  have hR := iter_homogeneous p ρ n (n + 2) hQ
  rw [show n + 2 - n = 2 by omega] at hR
  obtain ⟨α, β, hαβ⟩ := homogeneous_two hR
  have hR1 := iter_homogeneous p ρ (n + 1) (n + 2) hQ
  rw [show n + 2 - (n + 1) = 1 by omega] at hR1
  obtain ⟨κ, hκ⟩ := homogeneous_one hR1
  refine ⟨α, β, hαβ, ?_⟩
  have hE := iter_BE p ρ n Q
  rw [mixedOp_iterate_terminal hp hQ, Edd_C, hκ, hαβ, hPos_one, Wd_C_X1, Zd_weight_two] at hE
  have hT := mixedOp_iterate_terminal (ρ := ρ) hp (Edd_homogeneous hQ)
  rw [hT] at hE
  have hE' : (C (((n + 2).factorial : ℚ) * p ^ (n + 2) * powerSumSpecialize (ρ / p) (Edd Q)) :
      Lambda) = C ((((n + 2) * (n + 1) : ℕ) : ℚ) * (α * (aB p ρ 2 * aB p ρ 1))) := by
    rw [hE]
    simp only [mul_zero, zero_add, map_mul, map_natCast]
  have := MvPolynomial.C_injective ℕ+ ℚ hE'
  have e1 : aB p ρ 2 = p + ρ := by norm_num [aB]
  have e2 : aB p ρ 1 = ρ := by norm_num [aB]
  rw [e1, e2] at this
  linear_combination -this

/-! ### Transport through `ω` -/

theorem omega_C (a : ℚ) : schurInvolution (C a : Lambda) = C a := by
  rw [← MvPolynomial.algebraMap_eq]; exact AlgHom.commutes _ a

theorem mixedOp_omega (p ρ : ℚ) (g : Lambda) :
    mixedOp p ρ 1 (schurInvolution g) = - schurInvolution (mixedOp p (-ρ) 1 g) := by
  rw [mixedOp_apply, mixedOp_apply, wDeriv_schurInvolution, pDeriv_schurInvolution one_pos,
    map_add, map_mul, map_mul, omega_C, omega_C, map_neg]
  simp only [pow_one, Nat.sub_self, pow_zero, one_mul]
  ring

theorem iter_mixedOp_omega (p ρ : ℚ) : ∀ (n : ℕ) (g : Lambda),
    (mixedOp p ρ 1)^[n] (schurInvolution g) =
      C ((-1 : ℚ) ^ n) * schurInvolution ((mixedOp p (-ρ) 1)^[n] g) := by
  intro n
  induction n with
  | zero => intro g; simp
  | succ n ih =>
    intro g
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Dmul_C, mixedOp_omega]
    simp only [pow_succ, map_mul, map_neg, map_one]
    ring

theorem elem_one : elem 1 = (X 1 : Lambda) := by
  have h1 : hPos 1 = (X 1 : Lambda) := hPos_pnat 1
  rw [elem_succ]
  simp [elem, h1]

/-- **Weighted activity from the negative specialization.**  For `f` of weight `n+2` with
`f(1^{-ρ/p}) ≠ 0` and `(E f)(1^{-ρ/p}) ≠ 0`, with nonzero period `p`, the transposed function `ω f`
has nonzero terminal iterate and a penultimate iterate `α h₂ + β h₁²` with `α ≠ 0`. -/
theorem activity_of_negative (p ρ : ℚ) (hp0 : p ≠ 0) {n : ℕ}
    {f : Lambda} (hf : IsWeightedHomogeneous degWeight f (n + 2))
    (h1 : powerSumSpecialize ((-ρ) / p) f ≠ 0)
    (h2 : powerSumSpecialize ((-ρ) / p) (Edd f) ≠ 0) :
    (mixedOp p ρ 1)^[n + 2] (schurInvolution f) ≠ 0 ∧
      ∃ α β : ℚ, α ≠ 0 ∧
        (mixedOp p ρ 1)^[n] (schurInvolution f) = C α * X 2 + C β * X 1 ^ 2 := by
  constructor
  · rw [iter_mixedOp_omega, mixedOp_iterate_terminal (ρ := -ρ) hp0 hf, omega_C]
    intro h
    rw [← map_mul] at h
    have h' := MvPolynomial.C_eq_zero.mp h
    rcases mul_eq_zero.mp h' with h3 | h3
    · exact (pow_ne_zero _ (by norm_num)) h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · exact (mul_ne_zero (by exact_mod_cast (Nat.factorial_ne_zero _))
          (pow_ne_zero _ hp0)) h4
      · exact h1 h4
  · obtain ⟨α, β, hR, hrel⟩ := h2_extraction p (-ρ) hp0 hf
    have hα : α ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hrel
      have hfp : ((n + 2).factorial : ℚ) * p ^ (n + 2) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (pow_ne_zero _ hp0)
      exact h2 ((mul_eq_zero.mp hrel.symm).resolve_left hfp)
    refine ⟨-((-1 : ℚ) ^ n * α), (-1 : ℚ) ^ n * (α + β), ?_, ?_⟩
    · have : (-1 : ℚ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
      exact neg_ne_zero.mpr (mul_ne_zero this hα)
    · rw [iter_mixedOp_omega, hR]
      have e2 : schurInvolution (X 2 : Lambda) = X 1 ^ 2 - X 2 := by
        rw [schurInvolution_X, show ((2 : ℕ+) : ℕ) = 2 from rfl, elem_two]
      have e1 : schurInvolution (X 1 : Lambda) = X 1 := by
        rw [schurInvolution_X, show ((1 : ℕ+) : ℕ) = 1 from rfl, elem_one]
      simp only [map_add, map_mul, omega_C, map_pow, e1, e2]
      simp only [map_mul, map_neg, map_pow, map_one]
      ring

/-- The two negative-alphabet nonvanishing conditions on the transpose supply exactly the
terminal specialization and weight-two data consumed by mixed recovery and probe decoding. -/
theorem cellSchur_activity_of_negative {D : Diagram} (hD : IsConnectedSkew D)
    (ha : 2 ≤ D.card) (p ρ : ℚ) (hp : p ≠ 0)
    (h1 : powerSumSpecialize (-ρ / p) (cellSchur (transpose D)) ≠ 0)
    (h2 : powerSumSpecialize (-ρ / p) (Edd (cellSchur (transpose D))) ≠ 0) :
    powerSumSpecialize (ρ / p) (cellSchur D) ≠ 0 ∧
      ∃ α β : ℚ, α ≠ 0 ∧
        (mixedOp p ρ 1)^[D.card - 2] (cellSchur D) = C α * hPos 2 + C β * hPos 1 ^ 2 := by
  have hcard : (transpose D).card = D.card := Finset.card_image_of_injective _
    (fun _ _ eq => by simpa only [Prod.swap_swap] using congrArg Prod.swap eq)
  have he : D.card - 2 + 2 = D.card := Nat.sub_add_cancel ha
  have hf := isWeightedHomogeneous_cellSchur (isConnectedSkew_transpose hD).1
  rw [hcard, ← he] at hf
  obtain ⟨hT, α, β, hα, htwo⟩ := activity_of_negative p ρ hp hf h1 h2
  have hs : schurInvolution (cellSchur (transpose D)) = cellSchur D := by
    rw [cellSchur_transpose, schurInvolution_involutive]
  rw [hs, he] at hT
  refine ⟨fun hz => hT ?_, α, β, hα, ?_⟩
  · rw [mixedOp_iterate_terminal hp (isWeightedHomogeneous_cellSchur hD.1), hz, mul_zero, map_zero]
  · have hpos1 : hPos 1 = (X 1 : Lambda) := hPos_pnat 1
    have hpos2 : hPos 2 = (X 2 : Lambda) := hPos_pnat 2
    simpa only [hs, hpos1, hpos2] using htwo

end SkewMarkedFactor
