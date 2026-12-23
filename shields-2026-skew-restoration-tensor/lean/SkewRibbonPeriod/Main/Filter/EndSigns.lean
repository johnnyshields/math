-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/Filter/EndSigns.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/Filter/EndSigns.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/Filter/EndSigns.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.Filter.SpecFamily
import SkewRibbonPeriod.Main.Filter.PosComponent

/-!
# Simultaneous positivity of the endpoint products of the two ends

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:local-forcing`, `thm:end-filter`: "every nonempty summand has a
simultaneous strictly positive specialization").

A `Comp` is the label data of one end's component: the row and column labels `I`, `C` in
`[1, s - 1]`, and a finite set `zs` of unit labels in `(0, s)` outside both.  For two such
components, `comp_pos` gives one specialization under which every endpoint product `f_z g_z` of
either component is a positive element of the ring of the specialization.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing Contacts Finset Matrix

/-- The label data of the component of one end. -/
structure Comp where
  I : Finset ℤ
  C : Finset ℤ
  s : ℤ
  zs : Finset ℤ
  hI : ∀ x ∈ I, 1 ≤ x ∧ x < s
  hC : ∀ x ∈ C, 1 ≤ x ∧ x < s
  hdisj : Disjoint I C
  hz : ∀ z ∈ zs, 0 < z ∧ z < s ∧ z ∉ I ∧ z ∉ C
  hF : Feas I C

namespace Comp

variable (E : Bool → Comp)

/-- The index set of the boards of the two components. -/
abbrev Idx : Type := Σ k : Bool, (Unit ⊕ ↥(E k).zs ⊕ ↥(E k).zs)

/-- The row set of a board. -/
def rowSet : Idx E → Finset ℤ
  | ⟨k, .inl _⟩ => (E k).I
  | ⟨k, .inr (.inl z)⟩ => (numA (E k).I (E k).C 0 z).1
  | ⟨k, .inr (.inr z)⟩ => (numG (E k).I (E k).C (E k).s z).1

/-- The column set of a board. -/
def colSet : Idx E → Finset ℤ
  | ⟨k, .inl _⟩ => (E k).C
  | ⟨k, .inr (.inl z)⟩ => (numA (E k).I (E k).C 0 z).2
  | ⟨k, .inr (.inr z)⟩ => (numG (E k).I (E k).C (E k).s z).2

theorem feas_all (t : Idx E) : Feas (rowSet E t) (colSet E t) := by
  obtain ⟨k, t⟩ := t
  have h0I : (0 : ℤ) ∉ (E k).I := fun h => by have := ((E k).hI 0 h).1; omega
  have h0C : (0 : ℤ) ∉ (E k).C := fun h => by have := ((E k).hC 0 h).1; omega
  have hsI : (E k).s ∉ (E k).I := fun h => by have := ((E k).hI _ h).2; omega
  rcases t with _ | z | z
  · exact (E k).hF
  · obtain ⟨hz0, -, hzI, -⟩ := (E k).hz z z.2
    exact feas_numA_of_feas (E k).hF h0C hzI hz0.le
  · obtain ⟨-, hzs, -, hzC⟩ := (E k).hz z z.2
    exact feas_numG_of_feas (E k).hF hsI hzC hzs.le

/-- **One specialization for both components.** -/
theorem comp_signs : ∃ φ : Lambda →+* ℝ, ∀ k : Bool,
    0 < (-1 : ℝ) ^ seta (E k).I (E k).C * sdet (fun x => φ (hh x)) (E k).I (E k).C ∧
    ∀ z ∈ (E k).zs,
      0 < (-1 : ℝ) ^ seta (numA (E k).I (E k).C 0 z).1 (numA (E k).I (E k).C 0 z).2 *
        sdet (fun x => φ (hh x)) (numA (E k).I (E k).C 0 z).1 (numA (E k).I (E k).C 0 z).2 ∧
      0 < (-1 : ℝ) ^ seta (numG (E k).I (E k).C (E k).s z).1 (numG (E k).I (E k).C (E k).s z).2 *
        sdet (fun x => φ (hh x)) (numG (E k).I (E k).C (E k).s z).1
          (numG (E k).I (E k).C (E k).s z).2 := by
  obtain ⟨φ, hφ⟩ := exists_spec_family (rowSet E) (colSet E) (fun t => (feas_all E t).1)
    (feas_all E)
  refine ⟨φ, fun k => ⟨hφ ⟨k, .inl ()⟩, fun z hz => ⟨hφ ⟨k, .inr (.inl ⟨z, hz⟩)⟩,
    hφ ⟨k, .inr (.inr ⟨z, hz⟩)⟩⟩⟩⟩

end Comp

end SkewRibbonPeriod.Response
