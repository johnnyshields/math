-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Directional.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Directional.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Directional.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.ContactRigidity

/-!
# Directional contact rigidity

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `lem:directional-contact`, `eq:directional-domain`).

With the interior domain replaced by `Z_E \ Z_F ⊂ (0, r)` and `Z_F \ Z_E ⊂ (t, m)`, the balanced
current still has the exact Lagrange expansion.  The products `A_z G_z` carry the sorting sign
`η₀ (-1)^{[z<t] + [z>r]}`, and an `E`-only unit below `t` (an `F`-only unit above `r`) flips both
its product and its distance weight, so every nonempty summand has one strict sign.

The leading terms and the sorting sign are inputs of `DirectionalSetup`; this module does not
derive them.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

/-- The sorting sign `(-1)^{[z<t] + [z>r]}` of a differing label `z`. -/
def sortSign (r t z : ℤ) : ℝ := (if z < t then -1 else 1) * (if r < z then -1 else 1)

theorem sortSign_mul_self (r t z : ℤ) : sortSign r t z * sortSign r t z = 1 := by
  unfold sortSign
  split_ifs <;> norm_num


theorem weightF {r t z : ℤ} (h1 : t < z) (h3 : z ≠ r) :
    0 < sortSign r t z * ((r - z : ℤ) : ℝ) := by
  have hz : ¬ z < t := by omega
  unfold sortSign
  rcases lt_or_gt_of_ne h3 with h | h
  · have hr : ¬ r < z := by omega
    have h' : (z : ℝ) < r := by exact_mod_cast h
    simp only [hz, hr, ite_false]
    push_cast
    linarith
  · have h' : (r : ℝ) < z := by exact_mod_cast h
    simp only [hz, h, ite_false, ite_true]
    push_cast
    linarith

theorem weightE {r t z : ℤ} (h2 : z < r) (h3 : z ≠ t) :
    0 < sortSign r t z * ((z - t : ℤ) : ℝ) := by
  have hr : ¬ r < z := by omega
  unfold sortSign
  rcases lt_or_gt_of_ne h3 with h | h
  · have h' : (z : ℝ) < t := by exact_mod_cast h
    simp only [hr, h, ite_false, ite_true]
    push_cast
    linarith
  · have hz : ¬ z < t := by omega
    have h' : (t : ℝ) < z := by exact_mod_cast h
    simp only [hz, hr, ite_false]
    push_cast
    linarith

/-- The standing data of `lem:directional-contact` with span `m`. -/
structure DirectionalSetup (h : ℤ → HahnSeries ℤ ℝ) (X Y ZE ZF : Finset ℤ) (r t m : ℤ)
    (RE LE RF LF : ℤ → HahnSeries ℤ ℝ) (A G : ℤ → ℝ) (εr εt : ℤ) : Prop where
  disjE : Disjoint ZE (X ∪ Y)
  disjF : Disjoint ZF (X ∪ Y)
  contact : ContactData h (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF
  domainE : ∀ z ∈ ZE \ ZF, 0 < z ∧ z < r
  domainF : ∀ z ∈ ZF \ ZE, t < z ∧ z < m
  leading : LeadingTerms (rightImage h ((Y ∪ ZE) ∪ (Y ∪ ZF)) RE)
    (leftImage h ((X ∪ ZE) ∪ (X ∪ ZF)) LF) LF RE A G εr εt (ZF \ ZE) (ZE \ ZF)
  sign : (∀ z ∈ ZF \ ZE ∪ ZE \ ZF, 0 < sortSign r t z * (A z * G z)) ∨
    (∀ z ∈ ZF \ ZE ∪ ZE \ ZF, sortSign r t z * (A z * G z) < 0)

variable {h : ℤ → HahnSeries ℤ ℝ} {X Y ZE ZF : Finset ℤ} {r t m : ℤ}
  {RE LE RF LF : ℤ → HahnSeries ℤ ℝ} {A G : ℤ → ℝ} {εr εt : ℤ}

namespace DirectionalSetup

variable (s : DirectionalSetup h X Y ZE ZF r t m RE LE RF LF A G εr εt)

include s

theorem rowsDiff : (X ∪ ZF) \ (X ∪ ZE) = ZF \ ZE :=
  union_sdiff_union (Finset.disjoint_of_subset_right Finset.subset_union_left s.disjF)

theorem colsDiff : (Y ∪ ZE) \ (Y ∪ ZF) = ZE \ ZF :=
  union_sdiff_union (Finset.disjoint_of_subset_right Finset.subset_union_right s.disjE)

/-- The contacts are shared units, so no differing label equals `r` or `t`. -/
theorem ne_contact_E {z : ℤ} (hz : z ∈ ZE \ ZF) : z ≠ r ∧ z ≠ t := by
  have hzE := (mem_sdiff.mp hz).1
  have hzF := (mem_sdiff.mp hz).2
  have hX := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_left s.disjE)
  have hY := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_right s.disjE)
  constructor
  · rintro rfl
    rcases mem_union.mp s.contact.r_mem_F with h1 | h1
    · exact hX hzE h1
    · exact hzF h1
  · rintro rfl
    rcases mem_union.mp s.contact.t_mem_F with h1 | h1
    · exact hY hzE h1
    · exact hzF h1

theorem ne_contact_F {z : ℤ} (hz : z ∈ ZF \ ZE) : z ≠ r ∧ z ≠ t := by
  have hzF := (mem_sdiff.mp hz).1
  have hzE := (mem_sdiff.mp hz).2
  have hX := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_left s.disjF)
  have hY := Finset.disjoint_left.mp (Finset.disjoint_of_subset_right Finset.subset_union_right s.disjF)
  constructor
  · rintro rfl
    rcases mem_union.mp s.contact.r_mem_E with h1 | h1
    · exact hX hzF h1
    · exact hzE h1
  · rintro rfl
    rcases mem_union.mp s.contact.t_mem_E with h1 | h1
    · exact hY hzF h1
    · exact hzE h1

/-- `lem:directional-contact`: the balanced current vanishes exactly when `E = F`. -/
theorem balanced_eq_zero_iff :
    balanced h (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0 ↔ ZE = ZF := by
  have hB : balanced h (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE =
      currentSeries (rightImage h (RigidSetup.cols Y ZE ZF) RE)
        (leftImage h (RigidSetup.rows X ZE ZF) LF) LF RE (ZF \ ZE) (ZE \ ZF)
        (fun z => r - z) (fun z => z - t) := by
    rw [balanced_eq_sum s.contact, s.rowsDiff, s.colsDiff]
    simp only [currentSeries, mul_assoc]
  rw [hB]
  constructor
  · intro h0
    have hc := coeff_current s.leading (fun z => r - z) (fun z => z - t)
    rw [h0, coeff_zero] at hc
    have := two_sum_eq_zero (ZF \ ZE) (ZE \ ZF)
      (fun z => sortSign r t z * ((r - z : ℤ) : ℝ)) (fun z => sortSign r t z * ((z - t : ℤ) : ℝ))
      (fun z => sortSign r t z * (A z * G z))
      (fun z hz => (weightF (s.domainF z hz).1 (s.ne_contact_F hz).1).le)
      (fun z hz => (weightE (s.domainE z hz).2 (s.ne_contact_E hz).2).le) s.sign
      (by
        have e : ∀ (z : ℤ) (w P : ℝ),
            sortSign r t z * w * (sortSign r t z * P) = w * P := fun z w P => by
          calc sortSign r t z * w * (sortSign r t z * P)
              = (sortSign r t z * sortSign r t z) * (w * P) := by ring
            _ = w * P := by rw [sortSign_mul_self, one_mul]
        simp only [e]
        linarith)
    have hF : ZF \ ZE = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact (weightF (s.domainF z hz).1 (s.ne_contact_F hz).1).ne' (this.1 z hz)
    have hE : ZE \ ZF = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro z hz
      exact (weightE (s.domainE z hz).2 (s.ne_contact_E hz).2).ne' (this.2 z hz)
    exact subset_antisymm (sdiff_eq_empty_iff_subset.mp hE) (sdiff_eq_empty_iff_subset.mp hF)
  · rintro rfl
    simp [currentSeries]

end DirectionalSetup

end Contacts

end SkewRibbonPeriod
