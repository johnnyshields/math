/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiClass.PickEdrei
import Shields.Analysis.Complex.EntirePick

/-!
# `AtomicPickData` discharged

Formalizes `shields-2026-edrei-spectral-classification.tex`, `thm:Pick-Edrei`: the analytic
input that `PickEdrei.AtomicPickData` carries as its `hrepr` field.

`hrepr` is the Nevanlinna--Pick canonical representation of `Donoghue1974`, Ch. II, Thm. I,
specialized by the reflection lemma (Ch. II, Lem. 2) to an atomic measure on the pole set.  It
sat in the type of every result that consumed it.  It is now proved.

`Shields.eq_affine_add_principalParts_of_pick` does the work, and what it needs in place of the
representation is only that `Im E · Im z` be bounded below after the principal parts are
subtracted.  A **real** pole `λ` satisfies `|λ - z| ≥ |Im z|`, so its term contributes at most
`c` to that defect, uniformly in `z`; the entire part is therefore never shown to be a Pick
function, only to be one up to `Σ cᵢ`, which is what removes the need for the reflection lemma.

## The change of coordinates

`edreiR` is written in the paper's coordinates,
`R(z) = γz + Σᵢ mᵢ z/(xᵢ - z) + Σⱼ nⱼ z/(z + yⱼ)`, which is not a partial fraction: each
summand carries a constant.  `edreiR_eq_affine_add_principalParts` separates them,

  `mᵢ z/(xᵢ - z) = -mᵢ + mᵢxᵢ/(xᵢ - z)`,  `nⱼ z/(z + yⱼ) = nⱼ + nⱼyⱼ/((-yⱼ) - z)`,

so the poles are `atomPoint` -- the zeros `xᵢ` of `f` together with its poles `-yⱼ` -- with
weights `atomWeight`, and the accumulated constant is `Σⱼ nⱼ - Σᵢ mᵢ`.  That constant is not
assumed: `R(0) = 0` holds definitionally for `R = -z f'/f`, and evaluating the representation
at the origin pins it.

Sorry-free.
-/

open Set

namespace EdreiClass

namespace PickEdrei

variable {a b : ℕ} {x : Fin a → ℝ} {m : Fin a → ℕ} {y : Fin b → ℝ} {n : Fin b → ℕ}

/-! ## The pole data of `R = -z f'/f` -/

/-- The poles of `R = -z f'/f`: the zeros `xᵢ` of `f` and the poles `-yⱼ`. -/
def atomPoint (x : Fin a → ℝ) (y : Fin b → ℝ) : Fin a ⊕ Fin b → ℝ :=
  Sum.elim x fun j => -(y j)

/-- The weight at each pole, so that the residue of `R` there is its negative:
`mᵢxᵢ` at `xᵢ` and `nⱼyⱼ` at `-yⱼ`.  Both are positive. -/
def atomWeight (x : Fin a → ℝ) (m : Fin a → ℕ) (y : Fin b → ℝ) (n : Fin b → ℕ) :
    Fin a ⊕ Fin b → ℝ :=
  Sum.elim (fun i => (m i : ℝ) * x i) fun j => (n j : ℝ) * y j

theorem atomWeight_nonneg (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) :
    ∀ k, 0 ≤ atomWeight x m y n k := by
  rintro (i | j)
  · exact mul_nonneg (Nat.cast_nonneg _) (hx i).le
  · exact mul_nonneg (Nat.cast_nonneg _) (hy j).le

/-- Avoiding every `atomPoint` is avoiding the atom set. -/
theorem forall_atomPoint_ne_iff {z : ℂ} :
    (∀ k, ((atomPoint x y k : ℝ) : ℂ) ≠ z) ↔ z ∈ (atomSet x y)ᶜ := by
  rw [mem_compl_atomSet_iff]
  constructor
  · intro h
    refine ⟨fun i => sub_ne_zero_of_ne (h (Sum.inl i)), fun j => ?_⟩
    have := h (Sum.inr j)
    simp only [atomPoint, Sum.elim_inr, Complex.ofReal_neg] at this
    intro hz
    exact this (by linear_combination -hz)
  · rintro ⟨h1, h2⟩ (i | j)
    · intro hz
      simp only [atomPoint, Sum.elim_inl] at hz
      exact h1 i (sub_eq_zero.mpr hz)
    · intro hz
      simp only [atomPoint, Sum.elim_inr, Complex.ofReal_neg] at hz
      exact h2 j (by linear_combination -hz)

/-! ## The paper's coordinates against a partial fraction -/

/-- `edreiR` written as an affine term plus genuine principal parts.  Each of the paper's
summands carries a constant, and this is where they are collected. -/
theorem edreiR_eq_affine_add_principalParts (γ : ℝ) {z : ℂ}
    (hz : z ∈ (atomSet x y)ᶜ) :
    edreiR γ x m y n z
      = (γ : ℂ) * z + (((∑ j, (n j : ℕ) : ℕ) : ℂ) - ((∑ i, (m i : ℕ) : ℕ) : ℂ))
        + ∑ k, ((atomWeight x m y n k : ℝ) : ℂ) / (((atomPoint x y k : ℝ) : ℂ) - z) := by
  obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
  rw [edreiR, Fintype.sum_sum_type]
  have hL : ∀ i : Fin a, ((atomWeight x m y n (Sum.inl i) : ℝ) : ℂ)
      / (((atomPoint x y (Sum.inl i) : ℝ) : ℂ) - z)
      = (m i : ℂ) * z / ((x i : ℂ) - z) + (m i : ℂ) := by
    intro i
    have hxi : ((x i : ℝ) : ℂ) - z ≠ 0 := hzx i
    simp only [atomWeight, atomPoint, Sum.elim_inl, Complex.ofReal_mul, Complex.ofReal_natCast]
    field_simp
    ring
  have hR : ∀ j : Fin b, ((atomWeight x m y n (Sum.inr j) : ℝ) : ℂ)
      / (((atomPoint x y (Sum.inr j) : ℝ) : ℂ) - z)
      = (n j : ℂ) * z / (z + (y j : ℂ)) - (n j : ℂ) := by
    intro j
    simp only [atomWeight, atomPoint, Sum.elim_inr, Complex.ofReal_mul, Complex.ofReal_natCast,
      Complex.ofReal_neg]
    have hne : -((y j : ℝ) : ℂ) - z ≠ 0 := fun h => hzy j (by linear_combination -h)
    have hne2 : z + ((y j : ℝ) : ℂ) ≠ 0 := hzy j
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun j _ => hR j,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  push_cast
  ring

/-! ## The representation -/

/-- **`AtomicPickData` without its analytic hypothesis.**  What is assumed of `f` is structural:
it is holomorphic and nonvanishing off the listed zeros and poles, normalized by `f(0) = 1`, and
`R = -z f'/f` is meromorphic on `ℂ` with **exactly** the listed simple poles and their residues,
which is stated by exhibiting the entire remainder `E`.  Analytically, only that `R` is real on
the axis and Pick on the upper half-plane.

The canonical representation is not assumed: the exponent `γ` is *produced*, and the additive
constant is pinned by `R(0) = 0`, which holds definitionally for `-z f'/f`. -/
theorem exists_atomicPickData_of_pick {f E : ℂ → ℂ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hf0 : f 0 = 1)
    (hdiff : DifferentiableOn ℂ f (atomSet x y)ᶜ)
    (hne : ∀ z ∈ (atomSet x y)ᶜ, f z ≠ 0)
    (hE : Differentiable ℂ E)
    (hsplit : ∀ z : ℂ, z ∈ (atomSet x y)ᶜ → pickTransform f z
      = E z + ∑ k, ((atomWeight x m y n k : ℝ) : ℂ) / (((atomPoint x y k : ℝ) : ℂ) - z))
    (hconjR : ∀ z : ℂ, z ∈ (atomSet x y)ᶜ →
      pickTransform f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (pickTransform f z))
    (hpick : IsPick f) :
    ∃ γ : ℝ, 0 ≤ γ ∧ AtomicPickData f γ x m y n := by
  classical
  -- transport the hypotheses to the shared theorem's index type
  have hsplit' : ∀ u : ℂ, (∀ k, ((atomPoint x y k : ℝ) : ℂ) ≠ u) → pickTransform f u
      = E u + ∑ k, ((atomWeight x m y n k : ℝ) : ℂ) / (((atomPoint x y k : ℝ) : ℂ) - u) :=
    fun u hu => hsplit u (forall_atomPoint_ne_iff.mp hu)
  have hconjR' : ∀ u : ℂ, (∀ k, ((atomPoint x y k : ℝ) : ℂ) ≠ u) →
      pickTransform f ((starRingEnd ℂ) u) = (starRingEnd ℂ) (pickTransform f u) :=
    fun u hu => hconjR u (forall_atomPoint_ne_iff.mp hu)
  obtain ⟨gam, hgam, c₀, hrep⟩ := Shields.eq_affine_add_principalParts_of_pick
    (atomWeight_nonneg (m := m) (n := n) hx hy) hE hsplit' hconjR' (fun z hz => hpick z hz)
  -- `R(0) = 0` pins the additive constant
  have h0 : (0 : ℂ) ∈ (atomSet x y)ᶜ := zero_mem_compl_atomSet hx hy
  have hR0 : pickTransform f 0 = 0 := by simp [pickTransform]
  have hsum0 : ∑ k, ((atomWeight x m y n k : ℝ) : ℂ) / (((atomPoint x y k : ℝ) : ℂ) - 0)
      = ((∑ i, (m i : ℕ) : ℕ) : ℂ) - ((∑ j, (n j : ℕ) : ℕ) : ℂ) := by
    rw [Fintype.sum_sum_type]
    have hL : ∀ i : Fin a, ((atomWeight x m y n (Sum.inl i) : ℝ) : ℂ)
        / (((atomPoint x y (Sum.inl i) : ℝ) : ℂ) - 0) = (m i : ℂ) := by
      intro i
      simp only [atomWeight, atomPoint, Sum.elim_inl, Complex.ofReal_mul, Complex.ofReal_natCast,
        sub_zero]
      rw [mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 (hx i).ne'), mul_one]
    have hR : ∀ j : Fin b, ((atomWeight x m y n (Sum.inr j) : ℝ) : ℂ)
        / (((atomPoint x y (Sum.inr j) : ℝ) : ℂ) - 0) = -(n j : ℂ) := by
      intro j
      simp only [atomWeight, atomPoint, Sum.elim_inr, Complex.ofReal_mul, Complex.ofReal_natCast,
        Complex.ofReal_neg, sub_zero]
      rw [div_neg, mul_div_assoc, div_self (Complex.ofReal_ne_zero.2 (hy j).ne'), mul_one]
    rw [Finset.sum_congr rfl fun i _ => hL i, Finset.sum_congr rfl fun j _ => hR j,
      Finset.sum_neg_distrib]
    push_cast
    ring
  have hc₀ : (c₀ : ℂ) = ((∑ j, (n j : ℕ) : ℕ) : ℂ) - ((∑ i, (m i : ℕ) : ℕ) : ℂ) := by
    have h := hrep 0 (forall_atomPoint_ne_iff.mpr h0)
    rw [hR0, hsum0, mul_zero, zero_add] at h
    linear_combination -h
  refine ⟨gam, hgam, ?_⟩
  exact
    { hγ := hgam
      hx := hx
      hy := hy
      hf0 := hf0
      hdiff := hdiff
      hne := hne
      hrepr := fun z hz => by
        rw [hrep z (forall_atomPoint_ne_iff.mpr hz), hc₀,
          edreiR_eq_affine_add_principalParts gam hz] }

/-- **Paper `thm:Pick-Edrei`, the forward direction, unconditionally.**  The canonical
representation is no longer a hypothesis: it is derived from the Pick property, reality on the
axis, and the pole structure of `R = -z f'/f`. -/
theorem eqOn_edreiProduct_of_pick {f E : ℂ → ℂ}
    (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (hf0 : f 0 = 1)
    (hdiff : DifferentiableOn ℂ f (atomSet x y)ᶜ)
    (hne : ∀ z ∈ (atomSet x y)ᶜ, f z ≠ 0)
    (hE : Differentiable ℂ E)
    (hsplit : ∀ z : ℂ, z ∈ (atomSet x y)ᶜ → pickTransform f z
      = E z + ∑ k, ((atomWeight x m y n k : ℝ) : ℂ) / (((atomPoint x y k : ℝ) : ℂ) - z))
    (hconjR : ∀ z : ℂ, z ∈ (atomSet x y)ᶜ →
      pickTransform f ((starRingEnd ℂ) z) = (starRingEnd ℂ) (pickTransform f z))
    (hpick : IsPick f) :
    ∃ γ : ℝ, 0 ≤ γ ∧ Set.EqOn f (edreiProduct γ x m y n) (atomSet x y)ᶜ := by
  obtain ⟨γ, hγ, D⟩ :=
    exists_atomicPickData_of_pick hx hy hf0 hdiff hne hE hsplit hconjR hpick
  exact ⟨γ, hγ, eqOn_edreiProduct_of_atomicPickData D⟩

/-! ## Non-vacuity -/

/-- The entire part that `eq:Pick-factorization` itself presents. -/
noncomputable def edreiEntirePart (γ : ℝ) (m : Fin a → ℕ) (n : Fin b → ℕ) (z : ℂ) : ℂ :=
  (γ : ℂ) * z + (((∑ j, (n j : ℕ) : ℕ) : ℂ) - ((∑ i, (m i : ℕ) : ℕ) : ℂ))

theorem differentiable_edreiEntirePart (γ : ℝ) (m : Fin a → ℕ) (n : Fin b → ℕ) :
    Differentiable ℂ (edreiEntirePart γ m n) := by
  unfold edreiEntirePart
  fun_prop

/-- **The hypothesis set is satisfiable**, exactly as `atomicPickData_edreiProduct` witnesses the
bundle: `eq:Pick-factorization` splits with entire part `γz + (Σⱼ nⱼ - Σᵢ mᵢ)`.  So nothing in
`exists_atomicPickData_of_pick` is vacuous, and the entire part it produces is the right one. -/
theorem split_edreiProduct (hx : ∀ i, 0 < x i) (hy : ∀ j, 0 < y j) (γ : ℝ) :
    ∀ z : ℂ, z ∈ (atomSet x y)ᶜ → pickTransform (edreiProduct γ x m y n) z
      = edreiEntirePart γ m n z
        + ∑ k, ((atomWeight x m y n k : ℝ) : ℂ) / (((atomPoint x y k : ℝ) : ℂ) - z) := by
  intro z hz
  obtain ⟨hzx, hzy⟩ := mem_compl_atomSet_iff.mp hz
  rw [pickTransform_edreiProduct hx hy hzx hzy, edreiR_eq_affine_add_principalParts γ hz,
    edreiEntirePart]

end PickEdrei

end EdreiClass
