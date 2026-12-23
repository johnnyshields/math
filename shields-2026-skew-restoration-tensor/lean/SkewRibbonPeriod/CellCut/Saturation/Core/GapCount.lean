-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Core/GapCount.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Core/GapCount.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Core/GapCount.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Core.Gaps
import SkewRibbonPeriod.CellCut.Saturation.Contraction.MinimumChild

/-!
# The number of gap-one edges is `c`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`): "there are exactly `c` gap-one edges".  The diagonal
monomial of `κ = h_1^c` is `h_1^{#gap-one edges}`, so the count is `c`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative SkewGluing MvPolynomial

/-- If `κ = h_1^c`, there are exactly `c` gap-one edges. -/
theorem card_gapOne_eq {n : ℕ} (P : Profile n) (c : ℕ)
    (h : betaDet (fun i : Fin n => P.xi i.succ) (fun i : Fin n => P.zeta i.castSucc) =
      (X 1 : Lam) ^ c) : (gapOne P.xi P.zeta).card = c := by
  classical
  have hξ : StrictAnti (fun i : Fin n => P.xi i.succ) :=
    P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ)
  have hζ : StrictAnti (fun i : Fin n => P.zeta i.castSucc) :=
    P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc)
  have hext := (betaDet_extremal hξ hζ (fun i => P.zeta_le_xi_succ i)).1
  rw [h, coeff_X_pow] at hext
  have hmon : Finsupp.single (1 : ℕ+) c = betaMon (fun i : Fin n => P.xi i.succ)
      (fun i : Fin n => P.zeta i.castSucc) := by
    by_contra hne
    rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hext
    exact zero_ne_one hext
  have h1 := congrArg (fun m : ℕ+ →₀ ℕ => m 1) hmon
  simp only [betaMon, Finsupp.coe_finsetSum, Finset.sum_apply, hExp_apply,
    Finsupp.single_apply, ite_true] at h1
  have e1 : ∀ j : Fin n, ((P.xi j.succ - P.zeta j.castSucc).toNat = ((1 : ℕ+) : ℕ)) ↔
      P.g j = 1 := by
    intro j
    have := P.xi_succ_sub_zeta_castSucc j
    simp only [PNat.one_coe]
    omega
  simp only [e1] at h1
  rw [h1, Finset.sum_boole]
  simp only [Nat.cast_id]
  symm
  apply Finset.card_nbij (fun j : Fin n => j.castSucc)
  · intro j hj
    rw [Finset.mem_coe, Finset.mem_filter] at hj
    rw [Finset.mem_coe]
    simp only [gapOne, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨j.succ, by simp, ?_⟩
    have := P.xi_succ_sub_zeta_castSucc j
    have := hj.2
    omega
  · intro a _ b _ hab; exact Fin.castSucc_injective _ hab
  · intro j hj
    rw [Finset.mem_coe] at hj
    simp only [gapOne, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨k, hk, hkg⟩ := hj
    have hjn : (j : ℕ) < n := by have := k.2; omega
    refine ⟨⟨j, hjn⟩, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have e2 : k = (⟨j, hjn⟩ : Fin n).succ := Fin.ext (by simp [hk])
    have := P.xi_succ_sub_zeta_castSucc ⟨j, hjn⟩
    rw [e2] at hkg
    have e3 : (⟨j, hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
    rw [e3] at this
    omega

end SkewRibbonPeriod
