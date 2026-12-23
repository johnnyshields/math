-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Poles/EndFilter/CapSetupDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Poles/EndFilter/CapSetupDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Poles/EndFilter/CapSetupDet.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.CapBridge
import SkewRibbonPeriod.Poles.WeakSignSpecialization
import SkewRibbonPeriod.Contacts.Leading.Anchor
import SkewRibbonPeriod.Contacts.Leading.Sorted

/-!
# The core block of a return setup is invertible

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Endpoint poles and outward boundary
defects" (`sec:poles`, `lem:first-response`, `eq:vacancy-resolvent`).

For a `ProjSetup` whose core bijection `e : I₀ ≃ C₀` is order preserving with `e k ≤ k`, the core
block `A` is the Jacobi--Trudi matrix of the two sorted lists, so `det A ≠ 0` by the weak
determinant lemma (`projA_det_ne_zero`).

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open Matrix SkewGluing SkewRibbonPeriod.Contacts ProjSetup

theorem hK_eq_iota {z : ℤ} (hz : z ≠ 0) : hK z = iota (hh z) := by
  unfold hK
  split_ifs with h
  · rfl
  · rw [hh_of_neg (by omega), map_zero]

theorem projA_det_ne_zero (S : ProjSetup)
    (hmono : ∀ k k' : S.I₀, (k : ℤ) < k' → (S.e k : ℤ) < S.e k')
    (hle : ∀ k : S.I₀, (S.e k : ℤ) ≤ k) : S.A.det ≠ 0 := by
  classical
  set n := S.I₀.card with hn
  have hcI : S.I₀.card = n := rfl
  have hcC : S.C₀.card = n := by
    have := Fintype.card_congr S.e
    simpa [Fintype.card_coe] using this.symm
  set φ := descEquiv S.I₀ hcI with hφ
  have hφv : ∀ i, (φ i : ℤ) = desc S.I₀ hcI i := fun i => rfl
  have he' : (fun i => (S.e (φ i) : ℤ)) = desc S.C₀ hcC := by
    refine desc_unique hcC (fun a b hab => ?_) (fun i => (S.e (φ i)).2)
    have : (φ b : ℤ) < φ a := by rw [hφv, hφv]; exact desc_strictAnti hcI hab
    exact hmono _ _ this
  have hsub : S.A.submatrix φ φ =
      (jtMatrix (desc S.I₀ hcI) (desc S.C₀ hcC)).map iota := by
    ext i j
    have hne : (φ i : ℤ) - S.e (φ j) ≠ 0 := by
      intro h
      have h1 : (φ i : ℤ) = S.e (φ j) := by omega
      exact Finset.disjoint_left.mp S.hIC (φ i).2 (h1 ▸ (S.e (φ j)).2)
    have := congrFun he' j
    simp only [ProjSetup.A, Matrix.submatrix_apply, Matrix.of_apply, jtMatrix, Matrix.map_apply]
    rw [hK_eq_iota hne, ← this, hφv]
  have hdet : S.A.det = iota (jtMatrix (desc S.I₀ hcI) (desc S.C₀ hcC)).det := by
    rw [← Matrix.det_submatrix_equiv_self φ S.A, hsub, RingHom.map_det]
    rfl
  rw [hdet]
  refine fun h => ?_
  have hinj : Function.Injective iota := IsFractionRing.injective Lambda LamK
  have h0 : (jtMatrix (desc S.I₀ hcI) (desc S.C₀ hcC)).det = 0 := by
    apply hinj; rw [h, map_zero]
  refine jtMatrix_det_ne_zero _ _ (desc_strictAnti hcI) (desc_strictAnti hcC) (fun i => ?_) h0
  have := hle (φ i)
  have h2 := congrFun he' i
  rw [← h2]
  exact this


/-- The order-preserving bijection between two finite sets of equal cardinality. -/
noncomputable def sortedEquiv (I C : Finset ℤ) (h : I.card = C.card) : I ≃ C :=
  (descEquiv I rfl).symm.trans (descEquiv C h.symm)

theorem sortedEquiv_mono (I C : Finset ℤ) (h : I.card = C.card) (k k' : I) (hk : (k : ℤ) < k') :
    (sortedEquiv I C h k : ℤ) < sortedEquiv I C h k' := by
  classical
  set a := (descEquiv I rfl).symm k with ha
  set b := (descEquiv I rfl).symm k' with hb
  have hka : (k : ℤ) = desc I rfl a := by
    have := desc_descEquiv_symm I rfl k; rw [← this]
  have hkb : (k' : ℤ) = desc I rfl b := by
    have := desc_descEquiv_symm I rfl k'; rw [← this]
  have hba : b < a := by
    by_contra hh
    have := (desc_strictAnti (S := I) rfl).antitone (not_lt.mp hh)
    omega
  have : (sortedEquiv I C h k : ℤ) = desc C h.symm a := rfl
  have h2 : (sortedEquiv I C h k' : ℤ) = desc C h.symm b := rfl
  rw [this, h2]
  exact desc_strictAnti h.symm hba

theorem sortedEquiv_le (I C : Finset ℤ) (h : I.card = C.card) (hF : Feas I C) (k : I) :
    (sortedEquiv I C h k : ℤ) ≤ k := by
  classical
  set a := (descEquiv I rfl).symm k with ha
  have hka : (k : ℤ) = desc I rfl a := by
    have := desc_descEquiv_symm I rfl k; rw [← this]
  have : (sortedEquiv I C h k : ℤ) = desc C h.symm a := rfl
  rw [this, hka]
  exact feas_le (R := I) (C := C) rfl h.symm hF.2 a


end SkewRibbonPeriod.Response
