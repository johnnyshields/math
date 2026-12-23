-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/ShiftedGraph.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/ShiftedGraph.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/ShiftedGraph.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.Unconditional
import SkewRibbonPeriod.Coincident.Entry.LiteralEdges

/-!
# The three graph sums of the coincident reader on actual contact data

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`; `eq:coincident-leading`, `eq:class-balance`), the step
from a vanishing residue graph sum to literal edges, with the leading terms read off the contact
systems of `thm:contact-rigidity` rather than supplied as numbers.

Over a common zero-free core `(X, Y)` of span `m` with the endpoint contacts `(u, 0)`, an edge is a
pair of restored sets `Z_E`, `Z_F` whose differing positions lie in `(0, u)`.

* `shiftedCurrent` is the top-free shifted current `J^θ(E, F) = J(E, F) + θ (K(E, F) - f_E)`.
* `RigidSetup.coeff_shifted`: its first coherent coefficient is
  `-(∑_{Z_F ∖ Z_E} (u - z + θ) A_z G_z + ∑_{Z_E ∖ Z_F} z A_z G_z)`, which is `eq:coincident-leading`
  with `P_z = ± A_z G_z`; `RigidSetup.coeff_hall` is the Hall line `-∑_{Z_F ∖ Z_E} A_z G_z`.
* `RigidSetup.balance_of_self`: equal self kernels `f_E = f_F` give `eq:class-balance`.
* `shifted_graph_literal`: for a finite family of edges there is one generator specialization at
  which, for all contact data, a vanishing positive-clock sum (`θ ≥ 0`), a vanishing negative-clock
  sum (`θ = -R - u`, `R ≥ u - 1`, with equal self kernels on every edge), or a vanishing Hall sum
  (with equal restored-set sizes) makes every edge literal, `Z_E = Z_F`.

**Differs from the paper's route.**  The paper takes `P_z > 0` at one separated negative-lex
specialization; here the specialization of `contact_setup_family` fixes one common sign of the
products `A_z G_z`, and `P_z` is that sign times the product.  The Hall case uses the equal
restored-set sizes, which is how the paper words it, in place of the class balance.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset HahnSeries Contacts

/-- The top-free shifted current `J^θ(E, F) = J(E, F) + θ (K(E, F) - f_E)` of
`lem:coincident-reader`, with `J` the balanced contact current at the contacts `(r, t)`. -/
noncomputable def shiftedCurrent (h : ℤ → HahnSeries ℤ ℝ) (rows cols : Finset ℤ) (r t θ : ℤ)
    (LE LF RE : ℤ → HahnSeries ℤ ℝ) : HahnSeries ℤ ℝ :=
  balanced h rows cols r t LF RE +
    ((θ : ℤ) : HahnSeries ℤ ℝ) * (pairing h rows cols LF RE - pairing h rows cols LE RE)

namespace Contacts.RigidSetup

variable {h : ℤ → HahnSeries ℤ ℝ} {X Y ZE ZF : Finset ℤ} {r t : ℤ}
  {RE LE RF LF : ℤ → HahnSeries ℤ ℝ} {A G : ℤ → ℝ} {εr εt : ℤ}
  (s : RigidSetup h X Y ZE ZF r t RE LE RF LF A G εr εt)

include s

/-- The shifted current as a weighted sum over the differing labels. -/
theorem current_of_shifted (θ : ℤ) :
    shiftedCurrent h (rows X ZE ZF) (cols Y ZE ZF) r t θ LE LF RE =
      currentSeries (rightImage h (cols Y ZE ZF) RE) (leftImage h (rows X ZE ZF) LF) LF RE
        (ZF \ ZE) (ZE \ ZF) (fun z => r - z + θ) (fun z => z - t) := by
  unfold shiftedCurrent
  rw [current_of_B s, current_of_K_E s, currentSeries_const_mul, currentSeries_add]
  unfold currentSeries
  refine congrArg₂ (· + ·) (sum_congr rfl fun z _ => ?_) (sum_congr rfl fun z _ => ?_)
  · congr 2; push_cast; ring
  · congr 2; push_cast; ring

/-- **`eq:coincident-leading`**, shifted current: the first coherent coefficient. -/
theorem coeff_shifted (θ : ℤ) :
    (shiftedCurrent h (rows X ZE ZF) (cols Y ZE ZF) r t θ LE LF RE).coeff (1 - εr - εt) =
      -(∑ z ∈ ZF \ ZE, ((r - z + θ : ℤ) : ℝ) * (A z * G z) +
        ∑ z ∈ ZE \ ZF, ((z - t : ℤ) : ℝ) * (A z * G z)) := by
  rw [current_of_shifted s, coeff_current s.leading.toLeadingTerms]

/-- **`eq:coincident-leading`**, Hall line: the first coherent coefficient of `K(E, F) - f_E`. -/
theorem coeff_hall :
    (pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE).coeff (1 - εr - εt) =
      -∑ z ∈ ZF \ ZE, A z * G z := by
  rw [current_of_K_E s, coeff_current s.leading.toLeadingTerms]
  simp

/-- **`eq:class-balance`**: equal self kernels `f_E = f_F` balance the endpoint products. -/
theorem balance_of_self
    (hf : pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE =
      pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF) :
    ∑ z ∈ ZE \ ZF, A z * G z = ∑ z ∈ ZF \ ZE, A z * G z := by
  have e : (pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF) -
      (pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE) = 0 := by
    rw [hf]; ring
  rw [current_of_K_F s, current_of_K_E s] at e
  have c := congrArg (fun x => x.coeff (1 - εr - εt)) e
  simp only [coeff_sub, coeff_zero] at c
  rw [coeff_current s.leading.toLeadingTerms, coeff_current s.leading.toLeadingTerms] at c
  simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, sum_const_zero, zero_add,
    add_zero] at c
  linarith

end Contacts.RigidSetup

/-- **The three graph sums of `lem:coincident-reader`, on actual contact data.**  Over one
zero-free core `(X, Y)` with the endpoint contacts `(u, 0)`, let a finite family of edges have
restored sets `Z_E`, `Z_F` differing only inside `(0, u)`.  One generator specialization serves
every contact datum of the family: if the positive-clock graph sum of shifted currents vanishes
(`θ ≥ 0`), or the negative-clock one (`θ = -R - u`, `R ≥ u - 1`) with equal self kernels on every
edge, or the Hall graph sum with equal restored-set sizes, then every edge is literal. -/
theorem shifted_graph_literal {ι : Type*} [Fintype ι] {X Y : Finset ℤ} {m u : ℤ}
    {ZE ZF : ι → Finset ℤ} (S : ∀ k, StandingF X Y (ZE k) (ZF k) m u 0)
    (hint : ∀ k, ∀ z ∈ ZE k \ ZF k ∪ ZF k \ ZE k, 0 < z ∧ z < u) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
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
  obtain ⟨hr, hneg, H⟩ := contact_setup_family S fun k z hz => by
    have := hint k z hz; exact ⟨this.1, this.2⟩
  refine ⟨hr, hneg, fun RE LE RF LF c hsum => ?_⟩
  obtain ⟨A, G, εr, εt, s, sg⟩ := H RE LE RF LF c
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

/-- The standing data are satisfiable with a nonliteral edge: core rows `{2}`, columns `{0}`,
span `2`, contacts `(2, 0)`, restored sets `{1}` and `∅`. -/
example : StandingF {2} {0} {1} ∅ 2 2 0 ∧
    ∀ z ∈ ({1} : Finset ℤ) \ ∅ ∪ (∅ : Finset ℤ) \ {1}, 0 < z ∧ z < 2 := by
  refine ⟨⟨⟨⟨by decide, ?_, ?_, ?_⟩, by decide, by decide, by norm_num, by norm_num, by norm_num,
    by decide, by decide⟩, by decide, by decide, by decide⟩, by decide⟩
  · intro x hx; simp at hx; omega
  · intro y hy; simp at hy; omega
  · intro x h1 h2
    interval_cases x <;> decide

end SkewRibbonPeriod

