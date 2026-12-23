-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Contacts/Leading/RigidityDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Contacts/Leading/RigidityDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Contacts/Leading/RigidityDet.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Contacts.Leading.DetLift

/-!
# Contact rigidity with the proper matrices of both diagrams invertible

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Same-core contact currents"
(`app:contacts`, `thm:contact-rigidity`).

The proper matrix of the restored diagram with row set `X ∪ Z` and column set `Y ∪ Z`, with the
row `r` and the column `t` deleted and `h_0 = ν`, is the board of the two sorted lists.  It is
weakly feasible (the height of the core lowered by one on `(t, r]`), so at the generator function
chosen by `contact_setup_family_ex` its determinant is nonzero over the Laurent series.

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m r t : ℤ}

theorem cnt_union_disj {S T : Finset ℤ} (h : Disjoint S T) (x : ℤ) :
    cnt (S ∪ T) x = cnt S x + cnt T x := by
  unfold cnt
  rw [Finset.filter_union, card_union_of_disjoint]
  exact Finset.disjoint_filter_filter h

theorem Standing.proper_feas (S : Standing X Y ZE m r t) :
    Feas ((X ∪ ZE).erase r) ((Y ∪ ZE).erase t) := by
  have dXZ : Disjoint X ZE := (Finset.disjoint_of_subset_right subset_union_left S.dE).symm
  have dYZ : Disjoint Y ZE := (Finset.disjoint_of_subset_right subset_union_right S.dE).symm
  have hc : (X ∪ ZE).card = (Y ∪ ZE).card := by
    rw [card_union_of_disjoint dXZ, card_union_of_disjoint dYZ, S.H.card_eq]
  refine ⟨?_, fun x => ?_⟩
  · rw [card_erase_of_mem S.rmem, card_erase_of_mem S.tmem, hc]
  · have e1 := cnt_erase' (S := X ∪ ZE) r x
    have e2 := cnt_erase' (S := Y ∪ ZE) t x
    have u1 := cnt_union_disj dXZ x
    have u2 := cnt_union_disj dYZ x
    have hle := S.H.le x
    have hp : (1 ≤ x → x ≤ m → cnt Y x + 1 ≤ cnt X x) := S.H.pos x
    have := S.t0
    have := S.tr
    have := S.rm
    change cnt ((Y ∪ ZE).erase t) x ≤ cnt ((X ∪ ZE).erase r) x
    simp only [S.rmem, S.tmem, true_and] at e1 e2
    split_ifs at e1 e2 <;> first | omega | (exfalso; omega)

/-- The determinant, over the Laurent series, of the proper matrix of the diagram with rows `R`
and columns `C` (both read in decreasing order), entries `h_{i-j}` with `h_0 = ν`. -/
noncomputable def properDet (hr : ℤ → ℝ) (R C : Finset ℤ) (h : C.card = R.card) :
    HahnSeries ℤ ℝ :=
  (nuBoard hr (desc R rfl) (desc C h)).det

theorem properDet_ne_zero (hr : ℤ → ℝ) {R C : Finset ℤ} (h : C.card = R.card)
    (hs : sdet hr R C ≠ 0) : properDet hr R C h ≠ 0 := by
  rw [sdet_eq hr rfl h] at hs
  exact nuBoard_det_ne_zero hr _ _ (desc_injective rfl) (desc_injective h) hs

/-- `thm:contact-rigidity` with the proper matrices of `E` and `F` shown invertible. -/
theorem contact_rigidity_det (S : StandingF X Y ZE ZF m r t)
    (hint : ∀ z ∈ ZE \ ZF ∪ ZF \ ZE, t < z ∧ z < r) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧
      (∃ h : ((Y ∪ ZE).erase t).card = ((X ∪ ZE).erase r).card,
        properDet hr ((X ∪ ZE).erase r) ((Y ∪ ZE).erase t) h ≠ 0) ∧
      (∃ h : ((Y ∪ ZF).erase t).card = ((X ∪ ZF).erase r).card,
        properDet hr ((X ∪ ZF).erase r) ((Y ∪ ZF).erase t) h ≠ 0) ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
            ↔ ZE = ZF) ∧
          (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE =
              pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE
            ↔ ZF ⊆ ZE) ∧
          (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE =
              pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RF
            ↔ ZE ⊆ ZF) ∧
          (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE
              - 2 * ((r - t : ℤ) : HahnSeries ℤ ℝ) *
                pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RE
              + ((r - t : ℤ) : HahnSeries ℤ ℝ) *
                (pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LE RE +
                  pairing (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) LF RF)
              = 0 ↔ ZE = ZF) := by
  classical
  have SF : Standing X Y ZF m r t := ⟨S.H, S.dXY, S.dF, S.t0, S.tr, S.rm, S.rmemF, S.tmemF⟩
  have fE := S.toStanding.proper_feas
  have fF := SF.proper_feas
  haveI : Nonempty Unit := ⟨()⟩
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_setup_family_ex (ι := Unit) (ZE := fun _ => ZE)
    (ZF := fun _ => ZF) (fun _ => S) (fun _ => hint)
    {((X ∪ ZE).erase r, (Y ∪ ZE).erase t), ((X ∪ ZF).erase r, (Y ∪ ZF).erase t)}
    (by intro q hq; simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl
        exacts [fE, fF])
  refine ⟨hr, hneg, ⟨fE.1, properDet_ne_zero hr fE.1 (hExnz _ (mem_insert_self _ _))⟩,
    ⟨fF.1, properDet_ne_zero hr fF.1 (hExnz _ (mem_insert_of_mem (mem_singleton_self _)))⟩, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, -, -, hs, -⟩ := H (fun _ => RE) (fun _ => LE) (fun _ => RF)
    (fun _ => LF) (fun _ => c)
  have s := hs ()
  exact ⟨s.balanced_eq_zero_iff, s.crossK_eq_fE_iff, s.crossK_eq_fF_iff, s.reverse_eq_zero_iff⟩

end Contacts

end SkewRibbonPeriod
