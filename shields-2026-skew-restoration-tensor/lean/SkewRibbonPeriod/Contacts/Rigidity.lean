-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Rigidity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Rigidity.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Rigidity.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Lagrange
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.LaurentSeries

/-!
# Same-core contact rigidity from the leading terms

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `thm:contact-rigidity`, `eq:contact-first-coefficients`,
`eq:contact-rigidity-conclusions`, `eq:contact-reverse-rigidity`, `cor:contact-graph`).

Expansions in `ν` at infinity are Laurent series in `ν⁻¹` over `ℝ`; `x = ν^a (A + O(ν⁻¹))` with
`A ≠ 0` is `HasLead x a A`.  Given the exact Lagrange identities (`Lagrange.lean`) and the leading
terms of `lem:contact-leading` with one sign of the products `A_z G_z`, the first coefficients of
the three currents are the signed sums of `eq:contact-first-coefficients`, and the rigidity
conclusions follow.

The leading terms themselves (`lem:contact-leading`) are an input here, packaged as
`LeadingData`; this module does not derive them.

**Differs from the paper's route.**  The paper reads the first coefficient of the sum at the
specialization of `lem:contact-leading`; here the single sign is carried by the hypothesis
`sign`, so the sum of positive weights times same-signed terms is nonzero directly.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

/-- `x = ν^a (A + O(ν⁻¹))` with `A ≠ 0`, for `x` a Laurent series in `ν⁻¹`. -/
def HasLead (x : HahnSeries ℤ ℝ) (a : ℤ) (A : ℝ) : Prop :=
  A ≠ 0 ∧ x.order = -a ∧ x.leadingCoeff = A

theorem HasLead.coeff_mul {x y : HahnSeries ℤ ℝ} {a b : ℤ} {A B : ℝ}
    (hx : HasLead x a A) (hy : HasLead y b B) :
    (x * y).coeff (-(a + b)) = A * B := by
  have h := coeff_mul_order_add_order x y
  rw [hx.2.1, hy.2.1, hx.2.2, hy.2.2] at h
  rw [show -(a + b) = -a + -b by ring]
  exact h

theorem coeff_sum_series {ι : Type*} (s : Finset ι) (f : ι → HahnSeries ℤ ℝ) (n : ℤ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, coeff_add, ih]

theorem coeff_intCast_mul (m : ℤ) (x : HahnSeries ℤ ℝ) (n : ℤ) :
    (((m : ℤ) : HahnSeries ℤ ℝ) * x).coeff n = (m : ℝ) * x.coeff n := by
  rw [← zsmul_eq_mul, coeff_smul]
  simp

/-- The leading terms of `lem:contact-leading` that the first coefficients consume: those of
`w_E`, `v_F`, and of the own-side values `L_F`, `R_E` at the differing labels `z`. -/
structure LeadingTerms (w v LF RE : ℤ → HahnSeries ℤ ℝ) (A G : ℤ → ℝ) (εr εt : ℤ)
    (onlyF onlyE : Finset ℤ) : Prop where
  abs_w : ∀ z ∈ onlyF, HasLead (w z) εt (A z)
  abs_v : ∀ z ∈ onlyE, HasLead (v z) εr (G z)
  own_L : ∀ z ∈ onlyF, HasLead (LF z) (εr - 1) (-G z)
  own_R : ∀ z ∈ onlyE, HasLead (RE z) (εt - 1) (-A z)

/-- The leading terms together with one nonzero sign of the products `A_z G_z`. -/
structure LeadingData (w v LF RE : ℤ → HahnSeries ℤ ℝ) (A G : ℤ → ℝ) (εr εt : ℤ)
    (onlyF onlyE : Finset ℤ) : Prop extends LeadingTerms w v LF RE A G εr εt onlyF onlyE where
  sign : (∀ z ∈ onlyF ∪ onlyE, 0 < A z * G z) ∨ (∀ z ∈ onlyF ∪ onlyE, A z * G z < 0)

variable {h : ℤ → HahnSeries ℤ ℝ}

/-- A finite sum of weighted same-signed terms is nonzero unless it is empty. -/
theorem weighted_sum_ne_zero {ι : Type*} (s : Finset ι) (c P : ι → ℝ)
    (hs : s.Nonempty) (hc : ∀ i ∈ s, 0 < c i)
    (hP : (∀ i ∈ s, 0 < P i) ∨ (∀ i ∈ s, P i < 0)) :
    ∑ i ∈ s, c i * P i ≠ 0 := by
  rcases hP with hP | hP
  · exact (sum_pos (fun i hi => mul_pos (hc i hi) (hP i hi)) hs).ne'
  · exact (sum_neg (fun i hi => mul_neg_of_pos_of_neg (hc i hi) (hP i hi)) hs).ne


theorem two_sum_eq_zero (s₁ s₂ : Finset ℤ) (c₁ c₂ P : ℤ → ℝ)
    (hc₁ : ∀ z ∈ s₁, 0 ≤ c₁ z) (hc₂ : ∀ z ∈ s₂, 0 ≤ c₂ z)
    (hP : (∀ z ∈ s₁ ∪ s₂, 0 < P z) ∨ (∀ z ∈ s₁ ∪ s₂, P z < 0))
    (h0 : ∑ z ∈ s₁, c₁ z * P z + ∑ z ∈ s₂, c₂ z * P z = 0) :
    (∀ z ∈ s₁, c₁ z = 0) ∧ (∀ z ∈ s₂, c₂ z = 0) := by
  have m₁ : ∀ z ∈ s₁, z ∈ s₁ ∪ s₂ := fun z hz => mem_union_left _ hz
  have m₂ : ∀ z ∈ s₂, z ∈ s₁ ∪ s₂ := fun z hz => mem_union_right _ hz
  rcases hP with hP | hP
  · have t₁ : ∀ z ∈ s₁, 0 ≤ c₁ z * P z := fun z hz => mul_nonneg (hc₁ z hz) (hP z (m₁ z hz)).le
    have t₂ : ∀ z ∈ s₂, 0 ≤ c₂ z * P z := fun z hz => mul_nonneg (hc₂ z hz) (hP z (m₂ z hz)).le
    have a₁ := sum_nonneg t₁
    have a₂ := sum_nonneg t₂
    have e₁ : ∑ z ∈ s₁, c₁ z * P z = 0 := by linarith
    have e₂ : ∑ z ∈ s₂, c₂ z * P z = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonneg t₁] at e₁
    rw [sum_eq_zero_iff_of_nonneg t₂] at e₂
    exact ⟨fun z hz => (mul_eq_zero.mp (e₁ z hz)).resolve_right (hP z (m₁ z hz)).ne',
      fun z hz => (mul_eq_zero.mp (e₂ z hz)).resolve_right (hP z (m₂ z hz)).ne'⟩
  · have t₁ : ∀ z ∈ s₁, c₁ z * P z ≤ 0 := fun z hz => mul_nonpos_of_nonneg_of_nonpos (hc₁ z hz) (hP z (m₁ z hz)).le
    have t₂ : ∀ z ∈ s₂, c₂ z * P z ≤ 0 := fun z hz => mul_nonpos_of_nonneg_of_nonpos (hc₂ z hz) (hP z (m₂ z hz)).le
    have a₁ := sum_nonpos t₁
    have a₂ := sum_nonpos t₂
    have e₁ : ∑ z ∈ s₁, c₁ z * P z = 0 := by linarith
    have e₂ : ∑ z ∈ s₂, c₂ z * P z = 0 := by linarith
    rw [sum_eq_zero_iff_of_nonpos t₁] at e₁
    rw [sum_eq_zero_iff_of_nonpos t₂] at e₂
    exact ⟨fun z hz => (mul_eq_zero.mp (e₁ z hz)).resolve_right (hP z (m₁ z hz)).ne,
      fun z hz => (mul_eq_zero.mp (e₂ z hz)).resolve_right (hP z (m₂ z hz)).ne⟩

/-- The current with integer weights `a`, `b` on the labels only `F` (resp. only `E`) carries. -/
noncomputable def currentSeries (w v LF RE : ℤ → HahnSeries ℤ ℝ) (onlyF onlyE : Finset ℤ) (a b : ℤ → ℤ) :
    HahnSeries ℤ ℝ :=
  ∑ z ∈ onlyF, ((a z : ℤ) : HahnSeries ℤ ℝ) * (LF z * w z) +
    ∑ z ∈ onlyE, ((b z : ℤ) : HahnSeries ℤ ℝ) * (v z * RE z)

/-- First coefficient of a current, `-(Σ a_z P_z + Σ b_z P_z)`, at order `ν^{e-1}`. -/
theorem coeff_current {w v LF RE : ℤ → HahnSeries ℤ ℝ} {A G : ℤ → ℝ} {εr εt : ℤ}
    {onlyF onlyE : Finset ℤ} (ld : LeadingTerms w v LF RE A G εr εt onlyF onlyE)
    (a b : ℤ → ℤ) :
    (currentSeries w v LF RE onlyF onlyE a b).coeff (1 - εr - εt) =
      -(∑ z ∈ onlyF, (a z : ℝ) * (A z * G z) + ∑ z ∈ onlyE, (b z : ℝ) * (A z * G z)) := by
  unfold currentSeries
  rw [coeff_add, coeff_sum_series, coeff_sum_series]
  have h1 : ∀ z ∈ onlyF, (((a z : ℤ) : HahnSeries ℤ ℝ) * (LF z * w z)).coeff (1 - εr - εt) =
      -((a z : ℝ) * (A z * G z)) := by
    intro z hz
    rw [coeff_intCast_mul, show 1 - εr - εt = -((εr - 1) + εt) by ring,
      (ld.own_L z hz).coeff_mul (ld.abs_w z hz)]
    ring
  have h2 : ∀ z ∈ onlyE, (((b z : ℤ) : HahnSeries ℤ ℝ) * (v z * RE z)).coeff (1 - εr - εt) =
      -((b z : ℝ) * (A z * G z)) := by
    intro z hz
    rw [coeff_intCast_mul, show 1 - εr - εt = -(εr + (εt - 1)) by ring,
      (ld.abs_v z hz).coeff_mul (ld.own_R z hz)]
    ring
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_neg_distrib, sum_neg_distrib]
  ring


/-- The standing data of `thm:contact-rigidity`: restored sets disjoint from the core lists, the
contact vectors, the interior domain `Z_E Δ Z_F ⊂ (t, r)`, and the leading terms. -/
structure RigidSetup (h : ℤ → HahnSeries ℤ ℝ) (X Y ZE ZF : Finset ℤ) (r t : ℤ)
    (RE LE RF LF : ℤ → HahnSeries ℤ ℝ) (A G : ℤ → ℝ) (εr εt : ℤ) : Prop where
  disjE : Disjoint ZE (X ∪ Y)
  disjF : Disjoint ZF (X ∪ Y)
  contact : ContactData h (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF
  interior : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, t < z ∧ z < r
  leading : LeadingData (rightImage h ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE)
    (leftImage h ((X ∪ ZE) ∪ (X ∪ ZF)) LF) LF RE A G εr εt (ZF \ ZE) (ZE \ ZF)

variable {X Y ZE ZF : Finset ℤ} {r t : ℤ} {RE LE RF LF : ℤ → HahnSeries ℤ ℝ}
  {A G : ℤ → ℝ} {εr εt : ℤ}

theorem union_sdiff_union {S Z Z' : Finset ℤ} (h : Disjoint Z S) :
    (S ∪ Z) \ (S ∪ Z') = Z \ Z' := by
  ext z
  simp only [mem_sdiff, mem_union, not_or]
  constructor
  · rintro ⟨hz | hz, hzS, hz'⟩
    · exact absurd hz hzS
    · exact ⟨hz, hz'⟩
  · rintro ⟨hz, hz'⟩
    exact ⟨Or.inr hz, fun hzS => (Finset.disjoint_left.mp h) hz hzS, hz'⟩

namespace RigidSetup

variable {h : ℤ → HahnSeries ℤ ℝ}
  (s : RigidSetup h X Y ZE ZF r t RE LE RF LF A G εr εt)

include s

theorem rowsDiff : (X ∪ ZF) \ (X ∪ ZE) = ZF \ ZE :=
  union_sdiff_union (Finset.disjoint_of_subset_right Finset.subset_union_left s.disjF)

theorem colsDiff : (Y ∪ ZE) \ (Y ∪ ZF) = ZE \ ZF :=
  union_sdiff_union (Finset.disjoint_of_subset_right Finset.subset_union_right s.disjE)

/-- A current with nonnegative weights vanishes only if every weight on a differing label is zero
(`eq:contact-first-coefficients`). -/
theorem current_eq_zero (a b : ℤ → ℤ) (ha : ∀ z ∈ ZF \ ZE, 0 ≤ a z)
    (hb : ∀ z ∈ ZE \ ZF, 0 ≤ b z) :
    (currentSeries (rightImage h ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE)
        (leftImage h ((X ∪ ZE) ∪ (X ∪ ZF)) LF) LF RE (ZF \ ZE) (ZE \ ZF) a b) = 0 →
      (∀ z ∈ ZF \ ZE, a z = 0) ∧ (∀ z ∈ ZE \ ZF, b z = 0) := by
  intro h0
  have hc := coeff_current s.leading.toLeadingTerms a b
  rw [h0, coeff_zero] at hc
  have := two_sum_eq_zero (ZF \ ZE) (ZE \ ZF) (fun z => (a z : ℝ)) (fun z => (b z : ℝ))
    (fun z => A z * G z) (fun z hz => by exact_mod_cast ha z hz)
    (fun z hz => by exact_mod_cast hb z hz) s.leading.sign (by linarith)
  exact ⟨fun z hz => by exact_mod_cast this.1 z hz, fun z hz => by exact_mod_cast this.2 z hz⟩

end RigidSetup

end Contacts

end SkewRibbonPeriod
