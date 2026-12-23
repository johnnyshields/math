-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/ContactRigidity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/ContactRigidity.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/ContactRigidity.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Rigidity

/-!
# Same-core contact rigidity

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `thm:contact-rigidity`, `eq:contact-rigidity-conclusions`,
`eq:contact-reverse-rigidity`, `cor:contact-graph`).

With `E`, `F` the diagrams obtained from the core by restoring `Z_E`, `Z_F`, the three currents
`B_{r,t}`, `K - f_E`, `K - f_F` and the compensated current are expressed by the exact Lagrange
identities as weighted sums over `Z_E Δ Z_F`; their first coefficients at infinity have one sign,
so each vanishes exactly when the corresponding comparison of `Z_E`, `Z_F` is an equality or an
inclusion.  The leading terms of `lem:contact-leading` enter through `RigidSetup`.

**Differs from the paper's route.**  The conclusions are stated for the restored sets, since a
diagram is determined by its set of restored betas over the fixed core; the corollary on constant
weight sums over a graph is stated as the same statement for a positive combination of currents.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {r t : ℤ} {RE LE RF LF : ℤ → HahnSeries ℤ ℝ}
  {A G : ℤ → ℝ} {εr εt : ℤ} {h : ℤ → HahnSeries ℤ ℝ}

theorem currentSeries_add (w v LF RE : ℤ → HahnSeries ℤ ℝ) (onlyF onlyE : Finset ℤ)
    (a b a' b' : ℤ → ℤ) :
    currentSeries w v LF RE onlyF onlyE a b + currentSeries w v LF RE onlyF onlyE a' b' =
      currentSeries w v LF RE onlyF onlyE (fun z => a z + a' z) (fun z => b z + b' z) := by
  unfold currentSeries
  simp only [Int.cast_add, add_mul, sum_add_distrib]
  ring

theorem currentSeries_neg (w v LF RE : ℤ → HahnSeries ℤ ℝ) (onlyF onlyE : Finset ℤ)
    (a b : ℤ → ℤ) :
    -currentSeries w v LF RE onlyF onlyE a b =
      currentSeries w v LF RE onlyF onlyE (fun z => -a z) (fun z => -b z) := by
  unfold currentSeries
  rw [neg_add, ← sum_neg_distrib, ← sum_neg_distrib]
  congr 1 <;> exact sum_congr rfl fun z _ => by push_cast; ring

theorem currentSeries_const_mul (w v LF RE : ℤ → HahnSeries ℤ ℝ) (onlyF onlyE : Finset ℤ)
    (a b : ℤ → ℤ) (c : ℤ) :
    ((c : ℤ) : HahnSeries ℤ ℝ) * currentSeries w v LF RE onlyF onlyE a b =
      currentSeries w v LF RE onlyF onlyE (fun z => c * a z) (fun z => c * b z) := by
  unfold currentSeries
  simp only [Int.cast_mul, mul_add, mul_sum, mul_assoc]

namespace RigidSetup

variable (s : RigidSetup h X Y ZE ZF r t RE LE RF LF A G εr εt)

include s

/-- The row and column label sets on which all vectors are padded. -/
abbrev rows (X ZE ZF : Finset ℤ) : Finset ℤ := (X ∪ ZE) ∪ (X ∪ ZF)

/-- The column label set on which all vectors are padded. -/
abbrev cols (Y ZE ZF : Finset ℤ) : Finset ℤ := (Y ∪ ZE) ∪ (Y ∪ ZF)

/-- The cross pairing `K(E,F)`. -/
noncomputable abbrev crossK (h : ℤ → HahnSeries ℤ ℝ) (X Y ZE ZF : Finset ℤ)
    (LF RE : ℤ → HahnSeries ℤ ℝ) : HahnSeries ℤ ℝ :=
  pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE

theorem current_of_K_E :
    pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE =
      currentSeries (rightImage h (cols Y ZE ZF) RE) (leftImage h (rows X ZE ZF) LF) LF RE
        (ZF \ ZE) (ZE \ ZF) (fun _ => 1) (fun _ => 0) := by
  rw [pairing_sub_self_E s.contact, s.rowsDiff]
  simp [currentSeries]

theorem current_of_K_F :
    pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF =
      currentSeries (rightImage h (cols Y ZE ZF) RE) (leftImage h (rows X ZE ZF) LF) LF RE
        (ZF \ ZE) (ZE \ ZF) (fun _ => 0) (fun _ => 1) := by
  rw [pairing_sub_self_F s.contact, s.colsDiff]
  simp [currentSeries]

theorem current_of_B :
    balanced h (rows X ZE ZF) (cols Y ZE ZF) r t LF RE =
      currentSeries (rightImage h (cols Y ZE ZF) RE) (leftImage h (rows X ZE ZF) LF) LF RE
        (ZF \ ZE) (ZE \ ZF) (fun z => r - z) (fun z => z - t) := by
  rw [balanced_eq_sum s.contact, s.rowsDiff, s.colsDiff]
  simp only [currentSeries, mul_assoc]

theorem current_of_reverse :
    balanced h (rows X ZE ZF) (cols Y ZE ZF) r t LF RE
        - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) * pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE
        + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
          (pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE +
            pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF) =
      -currentSeries (rightImage h (cols Y ZE ZF) RE) (leftImage h (rows X ZE ZF) LF) LF RE
        (ZF \ ZE) (ZE \ ZF) (fun z => z - t) (fun z => r - z) := by
  have hE := current_of_K_E s
  have hF := current_of_K_F s
  have hB := current_of_B s
  have e : balanced h (rows X ZE ZF) (cols Y ZE ZF) r t LF RE
        - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) * pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE
        + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
          (pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE +
            pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF) =
      balanced h (rows X ZE ZF) (cols Y ZE ZF) r t LF RE
        - ((r - t : ℤ) : HahnSeries ℤ ℝ) *
          (pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
            pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE)
        - ((r - t : ℤ) : HahnSeries ℤ ℝ) *
          (pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE -
            pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF) := by ring
  rw [e, hE, hF, hB, currentSeries_const_mul, currentSeries_const_mul, sub_eq_add_neg,
    sub_eq_add_neg, currentSeries_neg, currentSeries_neg, currentSeries_add, currentSeries_add,
    currentSeries_neg]
  unfold currentSeries
  refine congrArg₂ (· + ·) (sum_congr rfl fun z _ => ?_) (sum_congr rfl fun z _ => ?_)
  · congr 2; push_cast; ring
  · congr 2; push_cast; ring

theorem sets_empty_iff_eq (hF : ZF \ ZE = ∅) (hE : ZE \ ZF = ∅) : ZE = ZF :=
  subset_antisymm (sdiff_eq_empty_iff_subset.mp hE) (sdiff_eq_empty_iff_subset.mp hF)

/-- `thm:contact-rigidity`, first assertion: the balanced current vanishes exactly when `E = F`. -/
theorem balanced_eq_zero_iff :
    balanced h (rows X ZE ZF) (cols Y ZE ZF) r t LF RE = 0 ↔ ZE = ZF := by
  constructor
  · intro h0
    rw [current_of_B s] at h0
    have hint : ∀ z, z ∈ ZE \ ZF ∪ ZF \ ZE → t < z ∧ z < r := s.interior
    have := current_eq_zero s (fun z => r - z) (fun z => z - t)
      (fun z hz => by have := hint z (mem_union_right _ hz); omega)
      (fun z hz => by have := hint z (mem_union_left _ hz); omega) h0
    have hF : ZF \ ZE = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have := this.1 z hz
      have := hint z (mem_union_right _ hz)
      omega
    have hE : ZE \ ZF = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have := this.2 z hz
      have := hint z (mem_union_left _ hz)
      omega
    exact sets_empty_iff_eq s hF hE
  · rintro rfl
    rw [current_of_B s]
    simp [currentSeries]

/-- `thm:contact-rigidity`, second assertion: `K(E,F) = f_E` exactly when `Z_F ⊆ Z_E`. -/
theorem crossK_eq_fE_iff :
    pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE =
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE ↔ ZF ⊆ ZE := by
  rw [← sub_eq_zero, current_of_K_E s, ← sdiff_eq_empty_iff_subset]
  constructor
  · intro h0
    have := (current_eq_zero s (fun _ => 1) (fun _ => 0) (fun _ _ => by norm_num)
      (fun _ _ => le_rfl) h0).1
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact absurd (this z hz) one_ne_zero
  · intro h0
    simp [currentSeries, h0]

/-- `thm:contact-rigidity`, third assertion: `K(E,F) = f_F` exactly when `Z_E ⊆ Z_F`. -/
theorem crossK_eq_fF_iff :
    pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE =
        pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF ↔ ZE ⊆ ZF := by
  rw [← sub_eq_zero, current_of_K_F s, ← sdiff_eq_empty_iff_subset]
  constructor
  · intro h0
    have := (current_eq_zero s (fun _ => 0) (fun _ => 1) (fun _ _ => le_rfl)
      (fun _ _ => by norm_num) h0).2
    rw [Finset.eq_empty_iff_forall_notMem]
    intro z hz
    exact absurd (this z hz) one_ne_zero
  · intro h0
    simp [currentSeries, h0]

/-- `eq:contact-reverse-rigidity`: the compensated current vanishes exactly when `E = F`. -/
theorem reverse_eq_zero_iff :
    balanced h (rows X ZE ZF) (cols Y ZE ZF) r t LF RE
        - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) * pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RE
        + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
          (pairing h (rows X ZE ZF) (cols Y ZE ZF) LE RE +
            pairing h (rows X ZE ZF) (cols Y ZE ZF) LF RF) = 0 ↔ ZE = ZF := by
  rw [current_of_reverse s, neg_eq_zero]
  have hint : ∀ z, z ∈ ZE \ ZF ∪ ZF \ ZE → t < z ∧ z < r := s.interior
  constructor
  · intro h0
    have := current_eq_zero s (fun z => z - t) (fun z => r - z)
      (fun z hz => by have := hint z (mem_union_right _ hz); omega)
      (fun z hz => by have := hint z (mem_union_left _ hz); omega) h0
    have hF : ZF \ ZE = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have := this.1 z hz
      have := hint z (mem_union_right _ hz)
      omega
    have hE : ZE \ ZF = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have := this.2 z hz
      have := hint z (mem_union_left _ hz)
      omega
    exact sets_empty_iff_eq s hF hE
  · rintro rfl
    simp [currentSeries]

end RigidSetup

end Contacts

end SkewRibbonPeriod
