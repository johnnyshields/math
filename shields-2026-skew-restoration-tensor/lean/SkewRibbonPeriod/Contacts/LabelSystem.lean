-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/LabelSystem.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/LabelSystem.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/LabelSystem.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Elimination

/-!
# The contact system on integer labels

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `eq:contact-anchor-lists`, `eq:contact-anchor-forcing`, `lem:contact-leading`).

A contact system on row labels `Rw` and column labels `Cl` has entries `ν` on the diagonal and
real constants `g a b` elsewhere.  A vector `x` supported on `Cl` with `x τ = 1` solves every row
equation except the one at `ρ`.  The units present as both a row and a column, other than the
contacts, are the nonanchor block; the remaining rows and columns form the anchor block `D`,
disjoint by construction.  `Elimination.lean` then gives the leading terms of `x` on the nonanchor
units and of the residual on an absent label.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries Matrix

/-- The entry `ν` on the diagonal and the real constant `g a b` elsewhere. -/
noncomputable def ent (g : ℤ → ℤ → ℝ) (a b : ℤ) : HahnSeries ℤ ℝ :=
  if a = b then nu else HahnSeries.C (g a b)

/-- The nonanchor units: those that are both a row and a column, other than the contacts. -/
def nonanchor (Rw Cl : Finset ℤ) (ρ τ : ℤ) : Finset ℤ := (Rw ∩ Cl) \ {ρ, τ}

/-- The anchor rows. -/
def anchorRows (Rw Cl : Finset ℤ) (ρ τ : ℤ) : Finset ℤ :=
  (Rw \ {ρ}) \ nonanchor Rw Cl ρ τ

/-- The anchor columns. -/
def anchorCols (Rw Cl : Finset ℤ) (ρ τ : ℤ) : Finset ℤ :=
  (Cl \ {τ}) \ nonanchor Rw Cl ρ τ

theorem anchorRows_disjoint_cols (Rw Cl : Finset ℤ) (ρ τ : ℤ) :
    Disjoint (anchorRows Rw Cl ρ τ) (anchorCols Rw Cl ρ τ) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  rw [anchorRows, mem_sdiff, mem_sdiff, mem_singleton] at ha
  rw [anchorCols, mem_sdiff, mem_sdiff, mem_singleton] at hb
  obtain ⟨⟨haR, haρ⟩, haN⟩ := ha
  obtain ⟨⟨haC, haτ⟩, -⟩ := hb
  apply haN
  unfold nonanchor
  rw [mem_sdiff, mem_inter]
  refine ⟨⟨haR, haC⟩, ?_⟩
  simp [haρ, haτ]

section Decomposition

variable {Rw Cl : Finset ℤ} {ρ τ : ℤ}

theorem cols_eq (hτ : τ ∈ Cl) :
    Cl = (anchorCols Rw Cl ρ τ ∪ nonanchor Rw Cl ρ τ) ∪ {τ} := by
  ext b
  simp only [anchorCols, nonanchor, mem_union, mem_sdiff, mem_inter, mem_singleton, mem_insert,
    not_or]
  by_cases hbτ : b = τ
  · subst hbτ; simp [hτ]
  · by_cases hbρ : b = ρ
    · subst hbρ; simp [hbτ]
    · simp [hbτ, hbρ]; tauto

theorem rows_eq :
    Rw \ {ρ} = anchorRows Rw Cl ρ τ ∪ nonanchor Rw Cl ρ τ := by
  ext a
  simp only [anchorRows, nonanchor, mem_union, mem_sdiff, mem_inter, mem_singleton, mem_insert,
    not_or]
  by_cases haτ : a = τ
  · subst haτ; by_cases haρ : a = ρ <;> simp [haρ]
  · by_cases haρ : a = ρ
    · subst haρ; simp [haτ]
    · simp [haτ, haρ]; tauto

theorem sum_cols {M : Type*} [AddCommMonoid M] (hτ : τ ∈ Cl) (F : ℤ → M) :
    ∑ b ∈ Cl, F b = ∑ k ∈ anchorCols Rw Cl ρ τ, F k + ∑ z ∈ nonanchor Rw Cl ρ τ, F z + F τ := by
  have hdisj1 : Disjoint (anchorCols Rw Cl ρ τ) (nonanchor Rw Cl ρ τ) := by
    rw [Finset.disjoint_left]
    intro a ha hb
    exact (mem_sdiff.mp ha).2 hb
  have hdisj2 : Disjoint (anchorCols Rw Cl ρ τ ∪ nonanchor Rw Cl ρ τ) {τ} := by
    rw [Finset.disjoint_singleton_right, mem_union]
    rintro (h | h)
    · simpa [anchorCols] using (mem_sdiff.mp h).1
    · simp [nonanchor] at h
  conv_lhs => rw [cols_eq (Rw := Rw) (ρ := ρ) hτ]
  rw [sum_union hdisj2, sum_union hdisj1, sum_singleton]

theorem ent_of_ne (g : ℤ → ℤ → ℝ) {a b : ℤ} (h : a ≠ b) : ent g a b = HahnSeries.C (g a b) := by
  simp [ent, h]

theorem mem_anchorRows {a : ℤ} : a ∈ anchorRows Rw Cl ρ τ ↔
    a ∈ Rw ∧ a ≠ ρ ∧ a ∉ nonanchor Rw Cl ρ τ := by
  simp [anchorRows, and_assoc]

theorem mem_anchorCols {a : ℤ} : a ∈ anchorCols Rw Cl ρ τ ↔
    a ∈ Cl ∧ a ≠ τ ∧ a ∉ nonanchor Rw Cl ρ τ := by
  simp [anchorCols, and_assoc]

theorem mem_nonanchor {a : ℤ} : a ∈ nonanchor Rw Cl ρ τ ↔
    a ∈ Rw ∧ a ∈ Cl ∧ a ≠ ρ ∧ a ≠ τ := by
  simp [nonanchor, and_assoc]

variable (g : ℤ → ℤ → ℝ) (x : ℤ → HahnSeries ℤ ℝ)

/-- The row equation at an anchor row. -/
theorem expand_anchor_row (hτ : τ ∈ Cl) {a : ℤ} (ha : a ∈ anchorRows Rw Cl ρ τ) :
    ∑ b ∈ Cl, ent g a b * x b =
      ∑ k ∈ anchorCols Rw Cl ρ τ, HahnSeries.C (g a k) * x k +
      ∑ z ∈ nonanchor Rw Cl ρ τ, HahnSeries.C (g a z) * x z + ent g a τ * x τ := by
  rw [sum_cols hτ]
  congr 2
  · refine sum_congr rfl fun k hk => ?_
    have : a ≠ k := fun h => (Finset.disjoint_left.mp (anchorRows_disjoint_cols Rw Cl ρ τ) ha)
      (h ▸ hk)
    rw [ent_of_ne g this]
  · refine sum_congr rfl fun z hz => ?_
    have : a ≠ z := fun h => (mem_anchorRows.mp ha).2.2 (h ▸ hz)
    rw [ent_of_ne g this]

/-- The row equation at a nonanchor unit. -/
theorem expand_nonanchor_row (hτ : τ ∈ Cl) {a : ℤ} (ha : a ∈ nonanchor Rw Cl ρ τ) :
    ∑ b ∈ Cl, ent g a b * x b =
      ∑ k ∈ anchorCols Rw Cl ρ τ, HahnSeries.C (g a k) * x k +
      (nu * x a + ∑ z ∈ nonanchor Rw Cl ρ τ,
        HahnSeries.C (if a = z then 0 else g a z) * x z) +
      HahnSeries.C (g a τ) * x τ := by
  rw [sum_cols hτ]
  have haτ : a ≠ τ := (mem_nonanchor.mp ha).2.2.2
  congr 2
  · refine sum_congr rfl fun k hk => ?_
    have : a ≠ k := fun h => (mem_anchorCols.mp hk).2.2 (h ▸ ha)
    rw [ent_of_ne g this]
  · have : ∀ z ∈ nonanchor Rw Cl ρ τ, ent g a z * x z =
        (if a = z then nu * x z else 0) +
          HahnSeries.C (if a = z then 0 else g a z) * x z := by
      intro z _
      by_cases haz : a = z
      · simp [ent, haz]
      · simp [ent, haz]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq, if_pos ha]
  · rw [ent_of_ne g haτ]

/-- The residual at a label that is not a column. -/
theorem expand_absent_row (hτ : τ ∈ Cl) {a : ℤ} (ha : a ∉ Cl) :
    ∑ b ∈ Cl, ent g a b * x b =
      ∑ k ∈ anchorCols Rw Cl ρ τ, HahnSeries.C (g a k) * x k +
      ∑ z ∈ nonanchor Rw Cl ρ τ, HahnSeries.C (g a z) * x z + HahnSeries.C (g a τ) * x τ := by
  rw [sum_cols hτ]
  have hne : ∀ b ∈ Cl, a ≠ b := fun b hb h => ha (h ▸ hb)
  congr 2
  · exact sum_congr rfl fun k hk => by rw [ent_of_ne g (hne k (mem_anchorCols.mp hk).1)]
  · exact sum_congr rfl fun z hz => by rw [ent_of_ne g (hne z (mem_nonanchor.mp hz).2.1)]
  · rw [ent_of_ne g (hne τ hτ)]

end Decomposition

section Leading

variable {Rw Cl : Finset ℤ} {ρ τ : ℤ}

/-- The anchor block `D = (g i k)` on the anchor rows and columns. -/
def anchorBlock (g : ℤ → ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ) :
    Matrix ↥(anchorRows Rw Cl ρ τ) ↥(anchorCols Rw Cl ρ τ) ℝ :=
  Matrix.of fun i k => g i k

theorem mulVec_single_ite {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (Q : Matrix ζ κ ℝ) (Dinv : Matrix κ ι ℝ) (i0 : ι) (z : ζ) :
    ((Q * Dinv) *ᵥ (fun i => if i = i0 then (1 : ℝ) else 0)) z = ∑ k, Q z k * Dinv k i0 := by
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_ite]

theorem vecMul_dot_single_ite {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (q : κ → ℝ) (Dinv : Matrix κ ι ℝ) (i0 : ι) :
    ((q ᵥ* Dinv) ⬝ᵥ (fun i => if i = i0 then (1 : ℝ) else 0)) = ∑ k, q k * Dinv k i0 := by
  simp [Matrix.vecMul, dotProduct, mul_ite]

/-- The forcing coefficient `A` when the contact column is itself an anchor row. -/
noncomputable def forcingOne (g : ℤ → ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ)
    (hτI : τ ∈ anchorRows Rw Cl ρ τ) (a : ℤ) : ℝ :=
  -∑ k : ↥(anchorCols Rw Cl ρ τ), g a k * Dinv k ⟨τ, hτI⟩

/-- `lem:contact-leading`, anchor unit case: nonanchor coefficients and the absent residual. -/
theorem label_leading_one (g : ℤ → ℤ → ℝ) (hρ : ρ ∈ Rw) (hτ : τ ∈ Cl)
    (x : ℤ → HahnSeries ℤ ℝ) (hxτ : x τ = 1)
    (hx : ∀ a ∈ Rw, a ≠ ρ → ∑ b ∈ Cl, ent g a b * x b = 0)
    (hτI : τ ∈ anchorRows Rw Cl ρ τ)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ)
    (hD : Dinv * anchorBlock g Rw Cl ρ τ = 1) (a0 : ℤ) (ha0 : a0 ∉ Cl) :
    (∀ z ∈ nonanchor Rw Cl ρ τ, forcingOne g Rw Cl ρ τ Dinv hτI z ≠ 0 →
        HasLead (x z) 0 (-(forcingOne g Rw Cl ρ τ Dinv hτI z))) ∧
      (forcingOne g Rw Cl ρ τ Dinv hτI a0 ≠ 0 →
        HasLead (∑ b ∈ Cl, ent g a0 b * x b) 1 (forcingOne g Rw Cl ρ τ Dinv hτI a0)) := by
  classical
  let P : Matrix ↥(anchorRows Rw Cl ρ τ) ↥(nonanchor Rw Cl ρ τ) ℝ := Matrix.of fun i z => g i z
  let Q : Matrix ↥(nonanchor Rw Cl ρ τ) ↥(anchorCols Rw Cl ρ τ) ℝ := Matrix.of fun z k => g z k
  let S : Matrix ↥(nonanchor Rw Cl ρ τ) ↥(nonanchor Rw Cl ρ τ) ℝ := Matrix.of fun z z' => if (z : ℤ) = z' then 0 else g z z'
  let b₀ : ↥(anchorRows Rw Cl ρ τ) → ℝ := fun i => if (i : ℤ) = τ then 0 else g i τ
  let β : ↥(anchorRows Rw Cl ρ τ) → ℝ := fun i => if i = ⟨τ, hτI⟩ then 1 else 0
  let c : ↥(nonanchor Rw Cl ρ τ) → ℝ := fun z => g z τ
  let u : ↥(anchorCols Rw Cl ρ τ) → HahnSeries ℤ ℝ := fun k => x k
  let v : ↥(nonanchor Rw Cl ρ τ) → HahnSeries ℤ ℝ := fun z => x z
  have hsC : ∀ F : ℤ → HahnSeries ℤ ℝ, ∑ k ∈ (anchorCols Rw Cl ρ τ), F k = ∑ k : ↥(anchorCols Rw Cl ρ τ), F k :=
    fun F => (Finset.sum_coe_sort (anchorCols Rw Cl ρ τ) F).symm
  have hsZ : ∀ F : ℤ → HahnSeries ℤ ℝ, ∑ k ∈ (nonanchor Rw Cl ρ τ), F k = ∑ k : ↥(nonanchor Rw Cl ρ τ), F k :=
    fun F => (Finset.sum_coe_sort (nonanchor Rw Cl ρ τ) F).symm
  have e1 : cm (anchorBlock g Rw Cl ρ τ) *ᵥ u + cm P *ᵥ v + cv b₀ + nu • cv β = 0 := by
    funext i
    have h := hx i (mem_anchorRows.mp i.2).1 (mem_anchorRows.mp i.2).2.1
    rw [expand_anchor_row g x hτ i.2, hxτ, mul_one, hsC, hsZ] at h
    have hent : ent g i τ = HahnSeries.C (b₀ i) + nu * HahnSeries.C (β i) := by
      by_cases hi : (i : ℤ) = τ
      · have : i = ⟨τ, hτI⟩ := Subtype.ext hi
        simp [ent, hi, b₀, β, this]
      · have : i ≠ ⟨τ, hτI⟩ := fun h' => hi (congrArg Subtype.val h')
        simp [ent, hi, b₀, β, this]
    rw [hent] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cm, cv, Matrix.mulVec,
      dotProduct, Matrix.map_apply, anchorBlock, P, Matrix.of_apply, u, v]
    linear_combination h
  have e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0 := by
    funext z
    have h := hx z (mem_nonanchor.mp z.2).1 (mem_nonanchor.mp z.2).2.2.1
    rw [expand_nonanchor_row g x hτ z.2, hxτ, mul_one, hsC, hsZ] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cm, cv, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Q, S, Matrix.of_apply, u, v, c]
    linear_combination h
  obtain ⟨h1, h2⟩ := system_leading_one (anchorBlock g Rw Cl ρ τ) Dinv hD P Q S b₀ β c u v e1 e2
    (fun k => g a0 k) (fun z => g a0 z) (g a0 τ)
  have hF : ∀ a : ℤ, forcingOne g Rw Cl ρ τ Dinv hτI a =
      -∑ k : ↥(anchorCols Rw Cl ρ τ), g a k * Dinv k ⟨τ, hτI⟩ := fun a => rfl
  refine ⟨fun z hz hne => ?_, fun hne => ?_⟩
  · have hz' : (-((Q * Dinv) *ᵥ β)) ⟨z, hz⟩ = forcingOne g Rw Cl ρ τ Dinv hτI z := by
      simp only [Pi.neg_apply, β, hF]
      rw [mulVec_single_ite]
      rfl
    have := h1 ⟨z, hz⟩ (by rw [hz']; exact hne)
    rw [hz'] at this
    exact this
  · have hz' : -(((fun k : ↥(anchorCols Rw Cl ρ τ) => g a0 k) ᵥ* Dinv) ⬝ᵥ β) =
        forcingOne g Rw Cl ρ τ Dinv hτI a0 := by
      simp only [β, hF]
      rw [vecMul_dot_single_ite]
    have hres : ∑ b ∈ Cl, ent g a0 b * x b =
        HahnSeries.C (g a0 τ) + cv (fun k : ↥(anchorCols Rw Cl ρ τ) => g a0 k) ⬝ᵥ u +
          cv (fun z : ↥(nonanchor Rw Cl ρ τ) => g a0 z) ⬝ᵥ v := by
      rw [expand_absent_row g x hτ ha0, hxτ, mul_one, hsC, hsZ]
      simp only [cv, dotProduct, u, v]
      ring
    rw [hres]
    have := h2 (by rw [hz']; exact hne)
    rw [hz'] at this
    exact this

/-- The forcing coefficient `A` when the contact column is not an anchor row. -/
noncomputable def forcingZero (g : ℤ → ℤ → ℝ) (Rw Cl : Finset ℤ) (ρ τ : ℤ)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ) (a : ℤ) : ℝ :=
  g a τ - ∑ k : ↥(anchorCols Rw Cl ρ τ), g a k *
    ∑ i : ↥(anchorRows Rw Cl ρ τ), Dinv k i * g i τ

/-- `lem:contact-leading`, core contact case. -/
theorem label_leading_zero (g : ℤ → ℤ → ℝ) (hρ : ρ ∈ Rw) (hτ : τ ∈ Cl)
    (x : ℤ → HahnSeries ℤ ℝ) (hxτ : x τ = 1)
    (hx : ∀ a ∈ Rw, a ≠ ρ → ∑ b ∈ Cl, ent g a b * x b = 0)
    (hτI : τ ∉ anchorRows Rw Cl ρ τ)
    (Dinv : Matrix ↥(anchorCols Rw Cl ρ τ) ↥(anchorRows Rw Cl ρ τ) ℝ)
    (hD : Dinv * anchorBlock g Rw Cl ρ τ = 1) (a0 : ℤ) (ha0 : a0 ∉ Cl) :
    (∀ z ∈ nonanchor Rw Cl ρ τ, forcingZero g Rw Cl ρ τ Dinv z ≠ 0 →
        HasLead (x z) (-1) (-(forcingZero g Rw Cl ρ τ Dinv z))) ∧
      (forcingZero g Rw Cl ρ τ Dinv a0 ≠ 0 →
        HasLead (∑ b ∈ Cl, ent g a0 b * x b) 0 (forcingZero g Rw Cl ρ τ Dinv a0)) := by
  classical
  let P : Matrix ↥(anchorRows Rw Cl ρ τ) ↥(nonanchor Rw Cl ρ τ) ℝ := Matrix.of fun i z => g i z
  let Q : Matrix ↥(nonanchor Rw Cl ρ τ) ↥(anchorCols Rw Cl ρ τ) ℝ := Matrix.of fun z k => g z k
  let S : Matrix ↥(nonanchor Rw Cl ρ τ) ↥(nonanchor Rw Cl ρ τ) ℝ :=
    Matrix.of fun z z' => if (z : ℤ) = z' then 0 else g z z'
  let b₀ : ↥(anchorRows Rw Cl ρ τ) → ℝ := fun i => g i τ
  let c : ↥(nonanchor Rw Cl ρ τ) → ℝ := fun z => g z τ
  let u : ↥(anchorCols Rw Cl ρ τ) → HahnSeries ℤ ℝ := fun k => x k
  let v : ↥(nonanchor Rw Cl ρ τ) → HahnSeries ℤ ℝ := fun z => x z
  have hsC : ∀ F : ℤ → HahnSeries ℤ ℝ, ∑ k ∈ anchorCols Rw Cl ρ τ, F k = ∑ k : ↥(anchorCols Rw Cl ρ τ), F k :=
    fun F => (Finset.sum_coe_sort (anchorCols Rw Cl ρ τ) F).symm
  have hsZ : ∀ F : ℤ → HahnSeries ℤ ℝ, ∑ k ∈ nonanchor Rw Cl ρ τ, F k = ∑ k : ↥(nonanchor Rw Cl ρ τ), F k :=
    fun F => (Finset.sum_coe_sort (nonanchor Rw Cl ρ τ) F).symm
  have e1 : cm (anchorBlock g Rw Cl ρ τ) *ᵥ u + cm P *ᵥ v + cv b₀ = 0 := by
    funext i
    have h := hx i (mem_anchorRows.mp i.2).1 (mem_anchorRows.mp i.2).2.1
    rw [expand_anchor_row g x hτ i.2, hxτ, mul_one, hsC, hsZ] at h
    have hne : (i : ℤ) ≠ τ := fun h' => hτI (by have := i.2; rwa [h'] at this)
    rw [ent_of_ne g hne] at h
    simp only [Pi.add_apply, Pi.zero_apply, cm, cv, Matrix.mulVec,
      dotProduct, Matrix.map_apply, anchorBlock, P, Matrix.of_apply, u, v, b₀]
    linear_combination h
  have e2 : cm Q *ᵥ u + nu • v + cm S *ᵥ v + cv c = 0 := by
    funext z
    have h := hx z (mem_nonanchor.mp z.2).1 (mem_nonanchor.mp z.2).2.2.1
    rw [expand_nonanchor_row g x hτ z.2, hxτ, mul_one, hsC, hsZ] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, cm, cv, Matrix.mulVec,
      dotProduct, Matrix.map_apply, Q, S, Matrix.of_apply, u, v, c]
    linear_combination h
  obtain ⟨h1, h2⟩ := system_leading_zero (anchorBlock g Rw Cl ρ τ) Dinv hD P Q S b₀ c u v e1 e2
    (fun k => g a0 k) (fun z => g a0 z) (g a0 τ)
  have hF : ∀ a : ℤ, forcingZero g Rw Cl ρ τ Dinv a = g a τ - ∑ k : ↥(anchorCols Rw Cl ρ τ),
      g a k * ∑ i : ↥(anchorRows Rw Cl ρ τ), Dinv k i * g i τ := fun a => rfl
  refine ⟨fun z hz hne => ?_, fun hne => ?_⟩
  · have hz' : (c - (Q * Dinv) *ᵥ b₀) ⟨z, hz⟩ = forcingZero g Rw Cl ρ τ Dinv z := by
      simp only [Pi.sub_apply, c, hF, b₀, Q]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
        Matrix.of_apply]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have := h1 ⟨z, hz⟩ (by rw [hz']; exact hne)
    rw [hz'] at this
    exact this
  · have hz' : g a0 τ - ((fun k : ↥(anchorCols Rw Cl ρ τ) => g a0 k) ᵥ* Dinv) ⬝ᵥ b₀ =
        forcingZero g Rw Cl ρ τ Dinv a0 := by
      simp only [hF, b₀]
      congr 1
      simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
    have hres : ∑ b ∈ Cl, ent g a0 b * x b =
        HahnSeries.C (g a0 τ) + cv (fun k : ↥(anchorCols Rw Cl ρ τ) => g a0 k) ⬝ᵥ u +
          cv (fun z : ↥(nonanchor Rw Cl ρ τ) => g a0 z) ⬝ᵥ v := by
      rw [expand_absent_row g x hτ ha0, hxτ, mul_one, hsC, hsZ]
      simp only [cv, dotProduct, u, v]
      ring
    rw [hres]
    have := h2 (by rw [hz']; exact hne)
    rw [hz'] at this
    exact this

end Leading

end Contacts

end SkewRibbonPeriod
