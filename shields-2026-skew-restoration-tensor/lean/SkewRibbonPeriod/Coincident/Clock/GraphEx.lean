-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Clock/GraphEx.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Clock/GraphEx.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Clock/GraphEx.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.ShiftedGraph

/-!
# The graph sums with prescribed nonvanishing minors
Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`; `eq:coincident-leading`).
`shifted_graph_literal_ex` is `shifted_graph_literal` with the generator specialization also
making a prescribed finite set of feasible sorted minors nonzero (`sdet hr R C ≠ 0`), which is
what the residue calculation needs for the private blocks, the band blocks and the cap minors at
the one specialization it reads.
**Differs from the paper's route.**  The paper fixes the specialization once and checks the minors
there; here the minors are requested of the generator choice.
Sorry-free.
-/
namespace SkewRibbonPeriod
open Finset HahnSeries Contacts

theorem shifted_graph_literal_ex {ι : Type*} [Fintype ι] [Nonempty ι] {X Y : Finset ℤ} {m u : ℤ}
    {ZE ZF : ι → Finset ℤ} (S : ∀ k, StandingF X Y (ZE k) (ZF k) m u 0)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, 0 < z ∧ z < u)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ RE LE RF LF : ι → ℤ → HahnSeries ℤ ℝ,
        (∀ k, ContactData (hSeries hr) (X ∪ ZE k) (X ∪ ZF k) (Y ∪ ZE k) (Y ∪ ZF k) u 0
          (RE k) (LE k) (RF k) (LF k)) →
        ((∃ θ : ℤ, 0 ≤ θ ∧ ∑ k, shiftedCurrent (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
            (RigidSetup.cols Y (ZE k) (ZF k)) u 0 θ (LE k) (LF k) (RE k) = 0) ∨
          (∃ R : ℤ, u - 1 ≤ R ∧
            (∀ k, pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
                (RigidSetup.cols Y (ZE k) (ZF k)) (LE k) (RE k) =
              pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
                (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RF k)) ∧
            ∑ k, shiftedCurrent (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
              (RigidSetup.cols Y (ZE k) (ZF k)) u 0 (-R - u) (LE k) (LF k) (RE k) = 0) ∨
          ((∀ k, (ZE k).card = (ZF k).card) ∧
            ∑ k, (pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
                (RigidSetup.cols Y (ZE k) (ZF k)) (LF k) (RE k) -
              pairing (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
                (RigidSetup.cols Y (ZE k) (ZF k)) (LE k) (RE k)) = 0)) →
        ∀ k, ZE k = ZF k := by
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_setup_family_ex S (fun k z hz => by
    have := hint k z hz; exact ⟨this.1, this.2⟩) Ex hEx
  refine ⟨hr, hneg, hExnz, fun RE LE RF LF c hsum => ?_⟩
  obtain ⟨A, G, εr, εt, -, -, s, sg⟩ := H RE LE RF LF c
  -- one sign `σ` with `σ A_z G_z > 0` on every differing label
  obtain ⟨σ, hσ, hpos⟩ : ∃ σ : ℝ, σ * σ = 1 ∧
      ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, 0 < σ * (A k z * G k z) := by
    rcases sg with h | h
    · exact ⟨1, by norm_num, fun k z hz => by
        rw [one_mul]; exact h k z (by rwa [Finset.union_comm])⟩
    · exact ⟨-1, by norm_num, fun k z hz => by
        have := h k z (by rwa [Finset.union_comm]); linarith⟩
  set P : ι → ℤ → ℝ := fun k z => σ * (A k z * G k z) with hP
  have hrange : ∀ k ∈ (univ : Finset ι), ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, 1 ≤ z ∧ z ≤ u - 1 :=
    fun k _ z hz => by have := hint k z hz; omega
  -- the shifted graph sum, read at its first coherent coefficient
  have lead_shift : ∀ θ : ℤ, ∑ k, shiftedCurrent (hSeries hr) (RigidSetup.rows X (ZE k) (ZF k))
      (RigidSetup.cols Y (ZE k) (ZF k)) u 0 θ (LE k) (LF k) (RE k) = 0 →
      ∑ k, currentLead ZE ZF P u (θ : ℝ) k = 0 := fun θ h0 => by
    have c0 := congrArg (fun x => x.coeff (1 - εr - εt)) h0
    simp only [coeff_sum_series, coeff_zero] at c0
    rw [sum_congr rfl fun k _ => (s k).coeff_shifted θ] at c0
    have e : ∀ k ∈ (univ : Finset ι), currentLead ZE ZF P u (θ : ℝ) k =
        σ * -(∑ z ∈ ZF k \ ZE k, ((u - z + θ : ℤ) : ℝ) * (A k z * G k z) +
          ∑ z ∈ ZE k \ ZF k, ((z - 0 : ℤ) : ℝ) * (A k z * G k z)) := fun k _ => by
      have a1 : ∑ z ∈ ZE k \ ZF k, (z : ℝ) * P k z =
          σ * ∑ z ∈ ZE k \ ZF k, ((z - 0 : ℤ) : ℝ) * (A k z * G k z) := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by simp only [hP]; push_cast; ring
      have a2 : ∑ z ∈ ZF k \ ZE k, ((u : ℝ) - z + θ) * P k z =
          σ * ∑ z ∈ ZF k \ ZE k, ((u - z + θ : ℤ) : ℝ) * (A k z * G k z) := by
        rw [mul_sum]; exact sum_congr rfl fun z _ => by simp only [hP]; push_cast; ring
      unfold currentLead
      rw [a1, a2]; ring
    rw [sum_congr rfl e, ← mul_sum, c0, mul_zero]
  rcases hsum with ⟨θ, hθ, h0⟩ | ⟨R, hR, hf, h0⟩ | ⟨hcard, h0⟩
  · exact fun k => positive_clock_literal (fun k _ z hz => hpos k z hz) hrange
      (by exact_mod_cast hθ) (lead_shift θ h0) k (mem_univ k)
  · have hD : SignData univ ZE ZF P u :=
      { pos := fun k _ z hz => hpos k z hz
        range := hrange
        balance := fun k _ => by
          simp only [hP, ← mul_sum]
          rw [(s k).balance_of_self (hf k)] }
    have h1 := lead_shift (-R - u) h0
    have e : (((-R - u : ℤ)) : ℝ) = -(R : ℝ) - u := by push_cast; ring
    rw [e] at h1
    exact fun k => negative_clock_literal hD (by exact_mod_cast hR) h1 k (mem_univ k)
  · -- the Hall sum: every edge has `Z_F ⊆ Z_E`, and the sizes agree
    have c0 := congrArg (fun x => x.coeff (1 - εr - εt)) h0
    simp only [coeff_sum_series, coeff_zero] at c0
    rw [sum_congr rfl fun k _ => (s k).coeff_hall] at c0
    have e : ∀ k ∈ (univ : Finset ι), hallLead ZE ZF P k = σ * -∑ z ∈ ZF k \ ZE k, A k z * G k z :=
      fun k _ => by unfold hallLead; simp only [hP, mul_neg, mul_sum]
    have hl : ∑ k, hallLead ZE ZF P k = 0 := by rw [sum_congr rfl e, ← mul_sum, c0, mul_zero]
    have hnp : ∀ k ∈ (univ : Finset ι), hallLead ZE ZF P k ≤ 0 := fun k _ => by
      unfold hallLead
      have : 0 ≤ ∑ z ∈ ZF k \ ZE k, P k z :=
        sum_nonneg fun z hz => (hpos k z (mem_union_right _ hz)).le
      linarith
    have h00 := each_zero_of_sum_nonpos hnp hl
    intro k
    have hS : ∑ z ∈ ZF k \ ZE k, P k z = 0 := by
      have := h00 k (mem_univ k); unfold hallLead at this; linarith
    have e2 : ZF k \ ZE k = ∅ :=
      empty_of_sum_pos_zero (fun z hz => hpos k z (mem_union_right _ hz)) hS
    have hsub : ZF k ⊆ ZE k := sdiff_eq_empty_iff_subset.mp e2
    exact (Finset.eq_of_subset_of_card_le hsub (hcard k).le).symm


end SkewRibbonPeriod
