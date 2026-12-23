-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Elimination.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Elimination.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Elimination.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Rigidity
import Mathlib.RingTheory.HahnSeries.PowerSeries
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Anchor elimination and the `ν`-expansion of a contact system

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `lem:contact-leading`, `eq:contact-coherent-block`, `eq:contact-anchor-forcing`,
`eq:contact-absent-leading`, `eq:contact-own-leading`).

Over the Laurent series in `ν⁻¹`, with all matrix entries other than the diagonal unit `ν` real
constants, the contact system splits into an anchor block `D`, whose left inverse is constant, and
the block `νI + E₀` of the other restored units, where `E₀ = S - Q D⁻¹ P`.  Its inverse is
`ν⁻¹ (I + ν⁻¹ E₀)⁻¹`, with `(I + ν⁻¹ E₀)⁻¹` a power series equal to the identity modulo `ν⁻¹`.  Hence
the nonanchor coefficients are `ν^{ε-1}(-A_z + O(ν⁻¹))` and the residual on an absent unit is
`ν^ε (A + O(ν⁻¹))`, where `ε = 1` when the anchor input carries the unit `ν` and `ε = 0` otherwise.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open HahnSeries Matrix

/-- The unit `ν` as a Laurent series in `ν⁻¹`. -/
noncomputable def nu : HahnSeries ℤ ℝ := single (-1) 1

/-- The variable `ν⁻¹`. -/
noncomputable def nuInv : HahnSeries ℤ ℝ := single 1 1

theorem nuInv_mul_nu : nuInv * nu = 1 := by
  rw [nuInv, nu, single_mul_single]
  simp

theorem nuInv_mul_C (a : ℝ) : nuInv * HahnSeries.C a = HahnSeries.single 1 a := by
  show HahnSeries.single 1 (1 : ℝ) * HahnSeries.single 0 a = _
  rw [single_mul_single]; simp

theorem nuInv_mul_single0 (a : ℝ) : nuInv * HahnSeries.single 0 a = HahnSeries.single 1 a :=
  nuInv_mul_C a

theorem coeff_ofPowerSeries_neg (p : PowerSeries ℝ) {n : ℤ} (hn : n < 0) :
    (ofPowerSeries ℤ ℝ p).coeff n = 0 := by
  rw [ofPowerSeries_apply]
  apply embDomain_of_notMem_range
  rintro ⟨m, hm⟩
  simp only [Nat.castOrderEmbedding_apply] at hm
  omega

/-- `x = ν^{-k}(a + O(ν⁻¹))` in series form has leading exponent `-k` and coefficient `a ≠ 0`. -/
theorem hasLead_of_series (k : ℤ) (p : PowerSeries ℝ) (hp : PowerSeries.constantCoeff p ≠ 0) :
    HasLead (single k 1 * ofPowerSeries ℤ ℝ p) (-k) (PowerSeries.constantCoeff p) := by
  have h0 : (ofPowerSeries ℤ ℝ p).coeff 0 = PowerSeries.constantCoeff p := by
    simpa using ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  have hne : ofPowerSeries ℤ ℝ p ≠ 0 := by
    intro h; rw [h] at h0; simp at h0; exact hp h0.symm
  have hord : (ofPowerSeries ℤ ℝ p).order = 0 := by
    apply le_antisymm
    · exact order_le_of_coeff_ne_zero (by rw [h0]; exact hp)
    · exact (le_order_iff_forall hne).mpr fun j hj => coeff_ofPowerSeries_neg p hj
  have hs : (single k (1 : ℝ)) ≠ 0 := single_ne_zero one_ne_zero
  refine ⟨hp, ?_, ?_⟩
  · rw [order_mul hs hne, order_single one_ne_zero, hord]; simp
  · have : (single k (1 : ℝ) * ofPowerSeries ℤ ℝ p).leadingCoeff =
        (single k (1 : ℝ)).leadingCoeff * (ofPowerSeries ℤ ℝ p).leadingCoeff := leadingCoeff_mul _ _
    rw [this, leadingCoeff_eq, leadingCoeff_eq, order_single one_ne_zero, hord]
    simp [h0]

section System

variable {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq ζ]

/-- A real matrix as a matrix of constant series. -/
noncomputable def cm {a b : Type*} (M : Matrix a b ℝ) : Matrix a b (HahnSeries ℤ ℝ) :=
  M.map HahnSeries.C

/-- A real vector as a vector of constant series. -/
noncomputable def cv {a : Type*} (x : a → ℝ) : a → HahnSeries ℤ ℝ := fun i => HahnSeries.C (x i)

theorem cm_mulVec_cv {a b : Type*} [Fintype b] (M : Matrix a b ℝ) (x : b → ℝ) :
    cm M *ᵥ cv x = cv (M *ᵥ x) := by
  ext i
  simp [cm, cv, Matrix.mulVec, dotProduct, map_sum]

theorem cm_mul {a b c : Type*} [Fintype b] (M : Matrix a b ℝ) (N : Matrix b c ℝ) :
    cm (M * N) = cm M * cm N := by
  simp only [cm]
  exact Matrix.map_mul (f := (HahnSeries.C : ℝ →+* HahnSeries ℤ ℝ))

theorem cm_one {a : Type*} [DecidableEq a] : cm (1 : Matrix a a ℝ) = 1 := by
  simp only [cm]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem cm_sub {a b : Type*} (M N : Matrix a b ℝ) : cm (M - N) = cm M - cm N := by
  ext i j; simp [cm]

/-- Elimination of the anchor block: the reduced equation for the nonanchor unknowns. -/
theorem reduced_equation (D : Matrix ι κ ℝ) (Dinv : Matrix κ ι ℝ) (hD : Dinv * D = 1)
    (P : Matrix ι ζ ℝ) (Q : Matrix ζ κ ℝ) (S : Matrix ζ ζ ℝ) (b₀ β : ι → ℝ) (c : ζ → ℝ)
    (u : κ → HahnSeries ℤ ℝ) (v : ζ → HahnSeries ℤ ℝ)
    (e1 : cm D *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv β = 0)
    (e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0) :
    (nu • v + cm (S - Q * Dinv * P) *ᵥ v + cv (c - (Q * Dinv) *ᵥ b₀) +
        nu • cv (-((Q * Dinv) *ᵥ β)) = 0) ∧
      u = -(cm Dinv *ᵥ (cm P *ᵥ v + cv b₀ + nu • cv β)) := by
  have hDK : cm Dinv * cm D = 1 := by rw [← cm_mul, hD, cm_one]
  have hu : u = -(cm Dinv *ᵥ (cm P *ᵥ v + cv b₀ + nu • cv β)) := by
    have e1' : cm D *ᵥ u = -(cm P *ᵥ v + cv b₀ + nu • cv β) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← e1]; abel
    have : u = cm Dinv *ᵥ (cm D *ᵥ u) := by
      rw [Matrix.mulVec_mulVec, hDK, Matrix.one_mulVec]
    rw [this, e1', Matrix.mulVec_neg]
  refine ⟨?_, hu⟩
  have h2 : cm Q *ᵥ u = -(cm (Q * Dinv * P) *ᵥ v) - cv ((Q * Dinv) *ᵥ b₀) -
      nu • cv ((Q * Dinv) *ᵥ β) := by
    rw [hu]
    simp only [Matrix.mulVec_neg, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_smul,
      cm_mulVec_cv, ← cm_mul, Matrix.mul_assoc]
    abel
  rw [h2] at e2
  have hc1 : cv (c - (Q * Dinv) *ᵥ b₀) = cv c - cv ((Q * Dinv) *ᵥ b₀) := by
    ext i; simp [cv]
  have hc2 : cv (-((Q * Dinv) *ᵥ β)) = -cv ((Q * Dinv) *ᵥ β) := by
    ext i; simp [cv]
  rw [cm_sub, Matrix.sub_mulVec, hc1, hc2, ← e2]
  ext z
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The constant coefficient of a power series over `ℝ`, as a ring homomorphism. -/
noncomputable abbrev ccR : PowerSeries ℝ →+* ℝ := PowerSeries.constantCoeff

@[simp] theorem ccR_X : ccR PowerSeries.X = 0 := PowerSeries.constantCoeff_X

@[simp] theorem ccR_C (a : ℝ) : ccR (PowerSeries.C a) = a := PowerSeries.constantCoeff_C a

/-- The nonanchor unknowns are power series `-f₁ - ν⁻¹ r`, with `r` of known constant term. -/
theorem nonanchor_series (E₀ : Matrix ζ ζ ℝ) (f₀ f₁ : ζ → ℝ) (v : ζ → HahnSeries ℤ ℝ)
    (hv : nu • v + cm E₀ *ᵥ v + cv f₀ + nu • cv f₁ = 0) :
    ∃ r : ζ → PowerSeries ℝ,
      (∀ z, v z = ofPowerSeries ℤ ℝ (-PowerSeries.C (f₁ z) - PowerSeries.X * r z)) ∧
      ∀ z, PowerSeries.constantCoeff (r z) = f₀ z - ∑ z', E₀ z z' * f₁ z' := by
  classical
  set ι' := ofPowerSeries ℤ ℝ with hι'
  let E₀C : Matrix ζ ζ (PowerSeries ℝ) := E₀.map PowerSeries.C
  let Nn : Matrix ζ ζ (PowerSeries ℝ) := 1 + (PowerSeries.X : PowerSeries ℝ) • E₀C
  let fPS : ζ → PowerSeries ℝ := fun z => PowerSeries.X * PowerSeries.C (f₀ z) +
    PowerSeries.C (f₁ z)
  have hccRNn : Nn.map ccR = 1 := by
    ext i j
    by_cases hij : i = j <;> simp [Nn, E₀C, hij, Matrix.one_apply]
  have hdet : IsUnit Nn.det := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have : ccR Nn.det = (Nn.map ccR).det := by
      exact RingHom.map_det ccR Nn
    change IsUnit (ccR Nn.det)
    rw [this, hccRNn]; simp
  set Ni := Nn⁻¹ with hNi
  have hNiNn : Ni * Nn = 1 := Matrix.nonsing_inv_mul Nn hdet
  have hccRNi : Ni.map ccR = 1 := by
    have h := congrArg (fun M => M.map ccR) hNiNn
    simp only [Matrix.map_mul, hccRNn, Matrix.mul_one, Matrix.map_one _ (map_zero _) (map_one _)]
      at h
    exact h
  -- the multiplied equation
  have h2 : (Nn.map ι') *ᵥ v = -(fun z => ι' (fPS z)) := by
    funext z
    have hz := congrFun hv z
    have hz' : nuInv * (nu * v z + (cm E₀ *ᵥ v) z + HahnSeries.C (f₀ z) +
        nu * HahnSeries.C (f₁ z)) = 0 := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cv] at hz
      rw [hz, mul_zero]
    have hX : ι' PowerSeries.X = nuInv := by rw [hι', ofPowerSeries_X]; rfl
    have hN : ∀ i j, ι' (Nn i j) = (if i = j then 1 else 0) + nuInv * HahnSeries.C (E₀ i j) := by
      intro i j
      by_cases hij : i = j
      · simp [Nn, E₀C, hij, Matrix.one_apply, hX, hι', nuInv_mul_C, nuInv_mul_single0]
      · simp [Nn, E₀C, hij, Matrix.one_apply, hX, hι', nuInv_mul_C, nuInv_mul_single0]
    have hf : ι' (fPS z) = nuInv * HahnSeries.C (f₀ z) + HahnSeries.C (f₁ z) := by
      simp [fPS, hX, hι', nuInv_mul_C, nuInv_mul_single0]
    have hmv : (cm E₀ *ᵥ v) z = ∑ j, HahnSeries.C (E₀ z j) * v j := by
      simp [cm, Matrix.mulVec, dotProduct]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.neg_apply, hN, hf, add_mul,
      Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    rw [hmv] at hz'
    have hS : ∑ j, nuInv * HahnSeries.C (E₀ z j) * v j =
        nuInv * ∑ j, HahnSeries.C (E₀ z j) * v j := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [hS]
    rw [mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc, nuInv_mul_nu, one_mul,
      one_mul] at hz'
    linear_combination hz'
  have h3 : ∀ z, v z = ι' (-(Ni *ᵥ fPS) z) := by
    have h4 : (Ni.map ι') *ᵥ ((Nn.map ι') *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hNiNn,
        Matrix.map_one ι' (map_zero ι') (map_one ι'), Matrix.one_mulVec]
    rw [h2, Matrix.mulVec_neg] at h4
    intro z
    have := congrFun h4 z
    rw [← this]
    simp [Matrix.mulVec, dotProduct, map_sum]
  have hNi2 : Ni = 1 - (PowerSeries.X : PowerSeries ℝ) • (Ni * E₀C) := by
    have : Ni * (1 + (PowerSeries.X : PowerSeries ℝ) • E₀C) = 1 := hNiNn
    rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul] at this
    rw [← this]; abel
  refine ⟨fun z => PowerSeries.C (f₀ z) - ((Ni * E₀C) *ᵥ fPS) z, fun z => ?_, fun z => ?_⟩
  · rw [h3 z]
    congr 1
    conv_lhs => rw [hNi2]
    simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.one_mulVec, fPS]
    ring
  · have hm : (Ni * E₀C).map ccR = E₀ := by
      rw [Matrix.map_mul, hccRNi, Matrix.one_mul]
      ext i j; simp [E₀C]
    have hfc : ∀ j, ccR (fPS j) = f₁ j := fun j => by simp [fPS]
    have : ccR (((Ni * E₀C) *ᵥ fPS) z) = ∑ z', E₀ z z' * f₁ z' := by
      have h5 : ccR (((Ni * E₀C) *ᵥ fPS) z) =
          (((Ni * E₀C).map ccR) *ᵥ (ccR ∘ fPS)) z := RingHom.map_mulVec ccR _ _ z
      rw [h5, hm]
      simp [Matrix.mulVec, dotProduct, hfc]
    simp [this]

theorem cv_vecMul_cm {a b : Type*} [Fintype a] (x : a → ℝ) (M : Matrix a b ℝ) :
    cv x ᵥ* cm M = cv (x ᵥ* M) := by
  funext j
  simp [cm, cv, Matrix.vecMul, dotProduct, map_sum]

theorem cv_dotProduct_cv {a : Type*} [Fintype a] (x y : a → ℝ) :
    cv x ⬝ᵥ cv y = HahnSeries.C (x ⬝ᵥ y) := by
  simp [cv, dotProduct, map_sum]

/-- The residual on an absent row, after elimination of the anchor block. -/
theorem absent_residual (D : Matrix ι κ ℝ) (Dinv : Matrix κ ι ℝ) (hD : Dinv * D = 1)
    (P : Matrix ι ζ ℝ) (Q : Matrix ζ κ ℝ) (S : Matrix ζ ζ ℝ) (b₀ β : ι → ℝ) (c : ζ → ℝ)
    (u : κ → HahnSeries ℤ ℝ) (v : ζ → HahnSeries ℤ ℝ)
    (e1 : cm D *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv β = 0)
    (e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0)
    (q' : κ → ℝ) (p' : ζ → ℝ) (c' : ℝ) :
    HahnSeries.C c' + cv q' ⬝ᵥ u + cv p' ⬝ᵥ v =
      HahnSeries.C (c' - (q' ᵥ* Dinv) ⬝ᵥ b₀) +
        nu * HahnSeries.C (-((q' ᵥ* Dinv) ⬝ᵥ β)) +
        cv (p' - (q' ᵥ* Dinv) ᵥ* P) ⬝ᵥ v := by
  obtain ⟨-, hu⟩ := reduced_equation D Dinv hD P Q S b₀ β c u v e1 e2
  rw [hu, dotProduct_neg, Matrix.dotProduct_mulVec, cv_vecMul_cm, dotProduct_add, dotProduct_add,
    dotProduct_smul, Matrix.dotProduct_mulVec, cv_vecMul_cm, cv_dotProduct_cv, cv_dotProduct_cv]
  have hg : cv (p' - (q' ᵥ* Dinv) ᵥ* P) = cv p' - cv ((q' ᵥ* Dinv) ᵥ* P) := by
    funext i; simp [cv]
  rw [hg, sub_dotProduct, map_sub, map_neg, smul_eq_mul]
  ring

/-- The contact system with the anchor input carrying the unit `ν`: the nonanchor unknowns are
`ν⁰(-A_z + O(ν⁻¹))` with `A_z = -((Q D⁻¹) β)_z`, and an absent residual is
`ν¹(A' + O(ν⁻¹))` with `A' = -((q' D⁻¹) β)`. -/
theorem system_leading_one (D : Matrix ι κ ℝ) (Dinv : Matrix κ ι ℝ) (hD : Dinv * D = 1)
    (P : Matrix ι ζ ℝ) (Q : Matrix ζ κ ℝ) (S : Matrix ζ ζ ℝ) (b₀ β : ι → ℝ) (c : ζ → ℝ)
    (u : κ → HahnSeries ℤ ℝ) (v : ζ → HahnSeries ℤ ℝ)
    (e1 : cm D *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv β = 0)
    (e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0)
    (q' : κ → ℝ) (p' : ζ → ℝ) (c' : ℝ) :
    (∀ z, (-((Q * Dinv) *ᵥ β)) z ≠ 0 →
        HasLead (v z) 0 (-(-((Q * Dinv) *ᵥ β)) z)) ∧
      (-((q' ᵥ* Dinv) ⬝ᵥ β) ≠ 0 →
        HasLead (HahnSeries.C c' + cv q' ⬝ᵥ u + cv p' ⬝ᵥ v) 1 (-((q' ᵥ* Dinv) ⬝ᵥ β))) := by
  obtain ⟨hred, -⟩ := reduced_equation D Dinv hD P Q S b₀ β c u v e1 e2
  obtain ⟨r, hr, hrc⟩ := nonanchor_series (S - Q * Dinv * P) (c - (Q * Dinv) *ᵥ b₀)
    (-((Q * Dinv) *ᵥ β)) v hred
  refine ⟨fun z hz => ?_, fun hz => ?_⟩
  · have h := hasLead_of_series 0 (-PowerSeries.C ((-((Q * Dinv) *ᵥ β)) z) - PowerSeries.X * r z)
      (by simpa using hz)
    rw [hr z]
    simpa using h
  · rw [absent_residual D Dinv hD P Q S b₀ β c u v e1 e2 q' p' c']
    set f₁' : ℝ := -((q' ᵥ* Dinv) ⬝ᵥ β)
    set f₀' : ℝ := c' - (q' ᵥ* Dinv) ⬝ᵥ b₀
    set g : ζ → ℝ := p' - (q' ᵥ* Dinv) ᵥ* P
    have hvz : ∀ z, v z = ofPowerSeries ℤ ℝ (-PowerSeries.C ((-((Q * Dinv) *ᵥ β)) z) -
        PowerSeries.X * r z) := hr
    have hsum : ofPowerSeries ℤ ℝ (∑ z, PowerSeries.C (g z) *
        (-PowerSeries.C ((-((Q * Dinv) *ᵥ β)) z) - PowerSeries.X * r z)) = cv g ⬝ᵥ v := by
      simp only [dotProduct, map_sum, map_mul, ofPowerSeries_C, cv]
      exact Finset.sum_congr rfl fun z _ => by rw [hvz z]
    set T : PowerSeries ℝ := PowerSeries.C f₁' +
      PowerSeries.X * (PowerSeries.C f₀' + ∑ z, PowerSeries.C (g z) *
        (-PowerSeries.C ((-((Q * Dinv) *ᵥ β)) z) - PowerSeries.X * r z)) with hT
    have hT' : ofPowerSeries ℤ ℝ T = HahnSeries.C f₁' + nuInv * (HahnSeries.C f₀' + cv g ⬝ᵥ v) := by
      rw [hT]
      simp only [map_add, map_mul, ofPowerSeries_C, ofPowerSeries_X, hsum]
      rfl
    have h1 : nu * nuInv = 1 := by rw [mul_comm]; exact nuInv_mul_nu
    have hform : HahnSeries.C f₀' + nu * HahnSeries.C f₁' + cv g ⬝ᵥ v =
        HahnSeries.single (-1) 1 * ofPowerSeries ℤ ℝ T := by
      rw [hT']
      change _ = nu * _
      linear_combination (-(HahnSeries.C f₀' + cv g ⬝ᵥ v)) * h1
    rw [hform]
    have h := hasLead_of_series (-1) T (by simpa [hT] using hz)
    simpa [hT] using h

/-- The contact system with no `ν` in the anchor input: the nonanchor unknowns are
`ν⁻¹(-A_z + O(ν⁻¹))` with `A_z = (c - Q D⁻¹ b₀)_z`, and an absent residual is
`ν⁰(A' + O(ν⁻¹))` with `A' = c' - (q' D⁻¹) b₀`. -/
theorem system_leading_zero (D : Matrix ι κ ℝ) (Dinv : Matrix κ ι ℝ) (hD : Dinv * D = 1)
    (P : Matrix ι ζ ℝ) (Q : Matrix ζ κ ℝ) (S : Matrix ζ ζ ℝ) (b₀ : ι → ℝ) (c : ζ → ℝ)
    (u : κ → HahnSeries ℤ ℝ) (v : ζ → HahnSeries ℤ ℝ)
    (e1 : cm D *ᵥ u + cm P *ᵥ v + cv b₀ = 0)
    (e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0)
    (q' : κ → ℝ) (p' : ζ → ℝ) (c' : ℝ) :
    (∀ z, (c - (Q * Dinv) *ᵥ b₀) z ≠ 0 →
        HasLead (v z) (-1) (-(c - (Q * Dinv) *ᵥ b₀) z)) ∧
      (c' - (q' ᵥ* Dinv) ⬝ᵥ b₀ ≠ 0 →
        HasLead (HahnSeries.C c' + cv q' ⬝ᵥ u + cv p' ⬝ᵥ v) 0 (c' - (q' ᵥ* Dinv) ⬝ᵥ b₀)) := by
  have hcv0 : cv (0 : ι → ℝ) = 0 := by funext i; simp [cv]
  have e1' : cm D *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv (0 : ι → ℝ) = 0 := by
    rw [hcv0, smul_zero, add_zero]; exact e1
  obtain ⟨hred, -⟩ := reduced_equation D Dinv hD P Q S b₀ 0 c u v e1' e2
  have hz0 : -((Q * Dinv) *ᵥ (0 : ι → ℝ)) = 0 := by simp
  rw [hz0] at hred
  obtain ⟨r, hr, hrc⟩ := nonanchor_series (S - Q * Dinv * P) (c - (Q * Dinv) *ᵥ b₀) 0 v hred
  have hvz : ∀ z, v z = ofPowerSeries ℤ ℝ (-(PowerSeries.X * r z)) := by
    intro z; rw [hr z]; simp
  refine ⟨fun z hz => ?_, fun hz => ?_⟩
  · have hc : PowerSeries.constantCoeff (-r z) = -(c - (Q * Dinv) *ᵥ b₀) z := by
      simp [hrc z]
    have h := hasLead_of_series 1 (-r z) (by rw [hc]; exact neg_ne_zero.mpr hz)
    rw [hc] at h
    rw [hvz z]
    convert h using 2
    simp [map_mul, map_neg, ofPowerSeries_X]
  · have := absent_residual D Dinv hD P Q S b₀ 0 c u v e1' e2 q' p' c'
    rw [this]
    set f₀' : ℝ := c' - (q' ᵥ* Dinv) ⬝ᵥ b₀
    set g : ζ → ℝ := p' - (q' ᵥ* Dinv) ᵥ* P
    have hsum : ofPowerSeries ℤ ℝ (∑ z, PowerSeries.C (g z) * (-(PowerSeries.X * r z))) =
        cv g ⬝ᵥ v := by
      simp only [dotProduct, map_sum, map_mul, ofPowerSeries_C, cv]
      exact Finset.sum_congr rfl fun z _ => by rw [hvz z]
    set T : PowerSeries ℝ := PowerSeries.C f₀' +
      ∑ z, PowerSeries.C (g z) * (-(PowerSeries.X * r z)) with hT
    have hform : HahnSeries.C f₀' + nu * HahnSeries.C (-((q' ᵥ* Dinv) ⬝ᵥ (0 : ι → ℝ))) +
        cv g ⬝ᵥ v = HahnSeries.single 0 1 * ofPowerSeries ℤ ℝ T := by
      rw [hT]
      simp only [map_add, ofPowerSeries_C, hsum]
      simp
    rw [hform]
    have hc : PowerSeries.constantCoeff T = f₀' := by simp [hT]
    have h := hasLead_of_series 0 T (by rw [hc]; exact hz)
    rw [hc] at h
    simpa using h

end System

end Contacts

end SkewRibbonPeriod
