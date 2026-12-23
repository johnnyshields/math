-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/ContactGraph.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/ContactGraph.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/ContactGraph.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.ContactRigidity

/-!
# Positive combinations of contact currents

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `cor:contact-graph`).

A positive constant-weight sum of balanced contact currents on one fixed literal core with the same
contacts vanishes only if every edge joins identical diagrams; the corresponding sums of `K - f_E`
and `K - f_F` give the edgewise inclusions, and the same holds for the compensated current.  The
edges share the anchor orders `ε_r`, `ε_t` and one sign of every product `A_z G_z`.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {ι : Type*} {X Y : Finset ℤ} {r t : ℤ} {h : ℤ → HahnSeries ℤ ℝ} {εr εt : ℤ}
  {ZE ZF : ι → Finset ℤ} {RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ} {A G : ι → ℤ → ℝ}

/-- The edgewise vanishing of weights, from one vanishing positive combination of currents. -/
theorem sum_current_eq_zero (S : Finset ι) (c : ι → ℝ) (hc : ∀ k ∈ S, 0 < c k)
    (s : ∀ k, RigidSetup h X Y (ZE k) (ZF k) r t (RE k) (LE k) (RF k) (LF k) (A k) (G k) εr εt)
    (sign : (∀ k ∈ S, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 < A k z * G k z) ∨
      (∀ k ∈ S, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0))
    (a b : ι → ℤ → ℤ) (ha : ∀ k ∈ S, ∀ z ∈ ZF k \ ZE k, 0 ≤ a k z)
    (hb : ∀ k ∈ S, ∀ z ∈ ZE k \ ZF k, 0 ≤ b k z)
    (h0 : ∑ k ∈ S, c k • currentSeries
        (rightImage h ((Y ∪ ZE k) ∪ (Y ∪ ZF k)) (RE k))
        (leftImage h ((X ∪ ZE k) ∪ (X ∪ ZF k)) (LF k)) (LF k) (RE k) (ZF k \ ZE k) (ZE k \ ZF k)
        (a k) (b k) = 0) :
    ∀ k ∈ S, (∀ z ∈ ZF k \ ZE k, a k z = 0) ∧ (∀ z ∈ ZE k \ ZF k, b k z = 0) := by
  set T : ι → ℝ := fun k => ∑ z ∈ ZF k \ ZE k, (a k z : ℝ) * (A k z * G k z) +
    ∑ z ∈ ZE k \ ZF k, (b k z : ℝ) * (A k z * G k z) with hT
  have hcoef : ∑ k ∈ S, c k * T k = 0 := by
    have := congrArg (fun x => x.coeff (1 - εr - εt)) h0
    simp only [coeff_sum_series, coeff_smul, smul_eq_mul, coeff_zero] at this
    have e : ∀ k ∈ S, c k * ((currentSeries
        (rightImage h ((Y ∪ ZE k) ∪ (Y ∪ ZF k)) (RE k))
        (leftImage h ((X ∪ ZE k) ∪ (X ∪ ZF k)) (LF k)) (LF k) (RE k) (ZF k \ ZE k) (ZE k \ ZF k)
        (a k) (b k)).coeff (1 - εr - εt)) = -(c k * T k) := by
      intro k _
      rw [coeff_current (s k).leading.toLeadingTerms]
      ring
    rw [sum_congr rfl e, sum_neg_distrib, neg_eq_zero] at this
    exact this
  have hTk : ∀ k ∈ S, T k = 0 := by
    have pos_case : (∀ k ∈ S, 0 ≤ T k) ∨ (∀ k ∈ S, T k ≤ 0) := by
      rcases sign with sg | sg
      · left
        intro k hk
        refine add_nonneg (sum_nonneg fun z hz => ?_) (sum_nonneg fun z hz => ?_)
        · exact mul_nonneg (by exact_mod_cast ha k hk z hz)
            (sg k hk z (mem_union_left _ hz)).le
        · exact mul_nonneg (by exact_mod_cast hb k hk z hz)
            (sg k hk z (mem_union_right _ hz)).le
      · right
        intro k hk
        refine add_nonpos (sum_nonpos fun z hz => ?_) (sum_nonpos fun z hz => ?_)
        · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast ha k hk z hz)
            (sg k hk z (mem_union_left _ hz)).le
        · exact mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast hb k hk z hz)
            (sg k hk z (mem_union_right _ hz)).le
    rcases pos_case with hp | hp
    · have := (sum_eq_zero_iff_of_nonneg (fun k hk => mul_nonneg (hc k hk).le (hp k hk))).mp hcoef
      intro k hk
      exact (mul_eq_zero.mp (this k hk)).resolve_left (hc k hk).ne'
    · have := (sum_eq_zero_iff_of_nonpos (fun k hk =>
        mul_nonpos_of_nonneg_of_nonpos (hc k hk).le (hp k hk))).mp hcoef
      intro k hk
      exact (mul_eq_zero.mp (this k hk)).resolve_left (hc k hk).ne'
  intro k hk
  exact two_sum_eq_zero (ZF k \ ZE k) (ZE k \ ZF k) (fun z => (a k z : ℝ)) (fun z => (b k z : ℝ))
    (fun z => A k z * G k z) (fun z hz => by exact_mod_cast ha k hk z hz)
    (fun z hz => by exact_mod_cast hb k hk z hz) (s k).leading.sign (hTk k hk) |>.imp
    (fun H z hz => by exact_mod_cast H z hz) (fun H z hz => by exact_mod_cast H z hz)

section Corollary

variable (S : Finset ι) (c : ι → ℝ) (hc : ∀ k ∈ S, 0 < c k)
  (s : ∀ k, RigidSetup h X Y (ZE k) (ZF k) r t (RE k) (LE k) (RF k) (LF k) (A k) (G k) εr εt)
  (sign : (∀ k ∈ S, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, 0 < A k z * G k z) ∨
      (∀ k ∈ S, ∀ z ∈ ZF k \ ZE k ∪ ZE k \ ZF k, A k z * G k z < 0))

include hc s sign

private theorem empty_of_pos {k : ι} (hk : k ∈ S) (hF : ∀ z ∈ ZF k \ ZE k, False)
    (hE : ∀ z ∈ ZE k \ ZF k, False) : ZE k = ZF k :=
  RigidSetup.sets_empty_iff_eq (s k) (Finset.eq_empty_iff_forall_notMem.mpr hF)
    (Finset.eq_empty_iff_forall_notMem.mpr hE)

/-- `cor:contact-graph`, balanced currents: every edge joins identical diagrams. -/
theorem contact_graph_balanced
    (h0 : ∑ k ∈ S, c k • balanced h (RigidSetup.rows X (ZE k) (ZF k))
      (RigidSetup.cols Y (ZE k) (ZF k)) r t (LF k) (RE k) = 0) :
    ∀ k ∈ S, ZE k = ZF k := by
  have hint : ∀ k, ∀ z, z ∈ ZE k \ ZF k ∪ ZF k \ ZE k → t < z ∧ z < r := fun k => (s k).interior
  simp only [RigidSetup.current_of_B (s _)] at h0
  have := sum_current_eq_zero S c hc s sign (fun _ z => r - z) (fun _ z => z - t)
    (fun k _ z hz => by have := hint k z (mem_union_right _ hz); omega)
    (fun k _ z hz => by have := hint k z (mem_union_left _ hz); omega) h0
  intro k hk
  refine empty_of_pos S c hc s sign hk (fun z hz => ?_) (fun z hz => ?_)
  · have := (this k hk).1 z hz
    have := hint k z (mem_union_right _ hz)
    omega
  · have := (this k hk).2 z hz
    have := hint k z (mem_union_left _ hz)
    omega

/-- `cor:contact-graph`, sums of `K - f_E`: edgewise `Z_F ⊆ Z_E`. -/
theorem contact_graph_inclusion_E
    (h0 : ∑ k ∈ S, c k • (pairing h (RigidSetup.rows X (ZE k) (ZF k))
        (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k) -
      pairing h (RigidSetup.rows X (ZE k) (ZF k))
        (RigidSetup.cols Y (ZE k) (ZF k)) (LE k) (RE k)) = 0) :
    ∀ k ∈ S, ZF k ⊆ ZE k := by
  simp only [RigidSetup.current_of_K_E (s _)] at h0
  have := sum_current_eq_zero S c hc s sign (fun _ _ => 1) (fun _ _ => 0)
    (fun _ _ _ _ => by norm_num) (fun _ _ _ _ => le_rfl) h0
  intro k hk
  rw [← Finset.sdiff_eq_empty_iff_subset, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  exact absurd ((this k hk).1 z hz) one_ne_zero

/-- `cor:contact-graph`, sums of `K - f_F`: edgewise `Z_E ⊆ Z_F`. -/
theorem contact_graph_inclusion_F
    (h0 : ∑ k ∈ S, c k • (pairing h (RigidSetup.rows X (ZE k) (ZF k))
        (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k) -
      pairing h (RigidSetup.rows X (ZE k) (ZF k))
        (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RF k)) = 0) :
    ∀ k ∈ S, ZE k ⊆ ZF k := by
  simp only [RigidSetup.current_of_K_F (s _)] at h0
  have := sum_current_eq_zero S c hc s sign (fun _ _ => 0) (fun _ _ => 1)
    (fun _ _ _ _ => le_rfl) (fun _ _ _ _ => by norm_num) h0
  intro k hk
  rw [← Finset.sdiff_eq_empty_iff_subset, Finset.eq_empty_iff_forall_notMem]
  intro z hz
  exact absurd ((this k hk).2 z hz) one_ne_zero

/-- `cor:contact-graph`, compensated currents: every edge joins identical diagrams. -/
theorem contact_graph_reverse
    (h0 : ∑ k ∈ S, c k • (balanced h (RigidSetup.rows X (ZE k) (ZF k))
          (RigidSetup.cols Y (ZE k) (ZF k)) r t (LF k) (RE k)
        - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) * pairing h (RigidSetup.rows X (ZE k) (ZF k))
          (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k)
        + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
          (pairing h (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) (LE k) (RE k) +
           pairing h (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RF k))) = 0) :
    ∀ k ∈ S, ZE k = ZF k := by
  have hint : ∀ k, ∀ z, z ∈ ZE k \ ZF k ∪ ZF k \ ZE k → t < z ∧ z < r := fun k => (s k).interior
  simp only [RigidSetup.current_of_reverse (s _), smul_neg, sum_neg_distrib, neg_eq_zero] at h0
  have := sum_current_eq_zero S c hc s sign (fun _ z => z - t) (fun _ z => r - z)
    (fun k _ z hz => by have := hint k z (mem_union_right _ hz); omega)
    (fun k _ z hz => by have := hint k z (mem_union_left _ hz); omega) h0
  intro k hk
  refine empty_of_pos S c hc s sign hk (fun z hz => ?_) (fun z hz => ?_)
  · have := (this k hk).1 z hz
    have := hint k z (mem_union_right _ hz)
    omega
  · have := (this k hk).2 z hz
    have := hint k z (mem_union_left _ hz)
    omega

end Corollary

end Contacts

end SkewRibbonPeriod
