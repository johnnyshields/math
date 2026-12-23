/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Contacts.Leading.Unconditional
import SkewRibbonPeriod.Coincident.Clock.SelfLimitEx

/-!
# Directional contact rigidity at a generator with prescribed boards nonvanishing

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `lem:directional-contact`, `eq:directional-domain`).

`directional_contact_ex` is `directional_contact` for one generator function at which finitely many
further prescribed feasible sorted boards are also nonvanishing.  The source readers are
normalized at global column `0` and global row `m`, and the passage to the contact normalization
divides by the coframe entries at the contacts, which are nonvanishing exactly when the exchanged
boards are (`SpliceBoard`).

Sorry-free.
-/

namespace SkewRibbonPeriod

namespace Contacts

open Finset HahnSeries

variable {X Y ZE ZF : Finset ℤ} {m r t : ℤ}

/-- `lem:directional-contact`, at one generator function for which finitely many further
prescribed feasible sorted boards are also nonvanishing. -/
theorem directional_contact_ex (S : StandingF X Y ZE ZF m r t)
    (hE : ∀ z ∈ ZE \ ZF, 0 < z ∧ z < r) (hF : ∀ z ∈ ZF \ ZE, t < z ∧ z < m)
    (Ex : Finset (Finset ℤ × Finset ℤ)) (hEx : ∀ q ∈ Ex, Feas q.1 q.2) :
    ∃ hr : ℤ → ℝ, (∀ k < 0, hr k = 0) ∧ (∀ q ∈ Ex, sdet hr q.1 q.2 ≠ 0) ∧
      ∀ RE LE RF LF : ℤ → HahnSeries ℤ ℝ,
        ContactData (hSeries hr) (X ∪ ZE) (X ∪ ZF) (Y ∪ ZE) (Y ∪ ZF) r t RE LE RF LF →
        (balanced (hSeries hr) (RigidSetup.rows X ZE ZF) (RigidSetup.cols Y ZE ZF) r t LF RE = 0
          ↔ ZE = ZF) := by
  have : Nonempty Unit := ⟨()⟩
  obtain ⟨hr, hneg, hExnz, H⟩ := contact_setup_general_ex (ι := Unit) (ZE := fun _ => ZE)
    (ZF := fun _ => ZF) (fun _ => S) (fun _ z hz => by
      rcases mem_union.mp hz with h | h
      · have := hF z h
        exact ⟨by have := S.t0; omega, this.2.le, this.1.ne', S.ne_r_of_F h⟩
      · have := hE z h
        exact ⟨this.1.le, by have := S.rm; omega, S.ne_t_of_E h, this.2.ne⟩) Ex hEx
  refine ⟨hr, hneg, hExnz, fun RE LE RF LF c => ?_⟩
  obtain ⟨A, G, εr, εt, -, -, lt, σ, hσ, hsg⟩ := H (fun _ => RE) (fun _ => LE) (fun _ => RF)
    (fun _ => LF) (fun _ => c)
  have sg : (∀ z ∈ ZF \ ZE ∪ ZE \ ZF, 0 < sortSign r t z * (A () z * G () z)) ∨
      (∀ z ∈ ZF \ ZE ∪ ZE \ ZF, sortSign r t z * (A () z * G () z) < 0) := by
    rcases hσ with rfl | rfl
    · left
      intro z hz
      have := hsg () z hz
      linarith
    · right
      intro z hz
      have := hsg () z hz
      linarith
  have D : DirectionalSetup (hSeries hr) X Y ZE ZF r t m RE LE RF LF (A ()) (G ()) εr εt :=
    { disjE := S.dE
      disjF := S.dF
      contact := c
      domainE := hE
      domainF := hF
      leading := lt ()
      sign := sg }
  exact D.balanced_eq_zero_iff

end Contacts

end SkewRibbonPeriod
