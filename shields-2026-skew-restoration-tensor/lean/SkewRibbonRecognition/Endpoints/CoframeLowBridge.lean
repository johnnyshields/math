-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/CoframeLowBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/CoframeLowBridge.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/CoframeLowBridge.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.TransposeChild
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolveActual
import SkewRibbonRecognition.Endpoints.CapCoframe
import SkewRibbonRecognition.Endpoints.CofactorEquality

/-!
# The low right coframe of an ordinary finer is that of its lower copy

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`): "the small coframes are the actual `G_W`,
`C_W`" at the contacts `(s, t) = (v, 0)`.

Every coefficient `G_j` of a right coframe is the cofactor ratio `A_{ξ_0, ζ_j} / A_{ξ_0, 0}` of
its own profile (`cofaceG_self`, the mark solve of a profile against itself).  At an ordinary
finer the coefficients of `J` at the columns `y ≤ v` are `A_{v,y}(W) / A_{v,0}(W)`
(`ordinary_mark_solve`), so the two right coframes agree in degrees `1, …, v`
(`rightCoframe_low_eq`).

* `coeff_rightCoframe_of_not_col`: the coefficient vanishes in positive degrees that are no column.
* `cofaceG_self`: `G_j = A_{ξ_0, ζ_j} / A_{ξ_0, 0}`.
* `rightCoframe_low_eq`: `[z^k] G_J = [z^k] G_W` for `0 < k ≤ v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints
  SkewCoframeRigidity SkewCoframeRigidity.Coframe

section Self

variable {n : ℕ} (P : Profile n)

/-- The coefficient of the right coframe vanishes in a positive degree that is no column. -/
theorem coeff_rightCoframe_of_not_col {k : ℕ} (hk : 0 < k)
    (h : ∀ j : Fin n, (properCols P j).toNat ≠ k) : (rightCoframe fracLetters P).coeff k = 0 := by
  unfold rightCoframe
  rw [coeff_coframeOf fracLetters]
  simp only [show k ≠ 0 by omega, if_false, zero_add]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  intro hjk
  have := colPos_betaDiagramOf P j
  have hp := properCols_pos P j
  apply h j
  simp only [properCols] at *
  omega

/-- **A coframe coordinate of a profile is a cofactor ratio of the profile itself.** -/
theorem cofaceG_self (j : Fin n) :
    cofaceG P j = algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) (properCols P j)) /
      algebraMap Lambda (FractionRing Lambda) (keyedAdj P (P.xi 0) 0) := by
  have hX : ∀ y, (∃ i, P.xi i = y) ↔
      y = P.xi 0 ∨ ((∃ i, properRows P i = y) ∧ y ≤ P.xi 0) := fun y => by
    constructor
    · rintro ⟨i, rfl⟩
      induction i using Fin.cases with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr ⟨⟨k, rfl⟩, P.xi_strictAnti.antitone (Fin.zero_le _)⟩
    · rintro (rfl | ⟨⟨i, rfl⟩, -⟩)
      · exact ⟨0, rfl⟩
      · exact ⟨i.succ, rfl⟩
  have hY : ∀ y, (∃ j, P.zeta j = y) ↔
      y = 0 ∨ ((∃ j, properCols P j = y) ∧ y ≤ P.xi 0) := fun y => by
    constructor
    · rintro ⟨j, rfl⟩
      induction j using Fin.lastCases with
      | last => exact Or.inl P.zeta_last
      | cast k =>
        refine Or.inr ⟨⟨k, rfl⟩, ?_⟩
        have := P.xi_sub_zeta k.castSucc
        have := P.r_pos k.castSucc
        have := P.xi_strictAnti.antitone (Fin.zero_le k.castSucc)
        omega
    · rintro (rfl | ⟨⟨j, rfl⟩, -⟩)
      · exact ⟨Fin.last _, P.zeta_last⟩
      · exact ⟨j.castSucc, rfl⟩
  have hs : ∀ i, properRows P i ≠ P.xi 0 := fun i h =>
    absurd (P.xi_strictAnti.injective h) (Fin.succ_ne_zero i)
  obtain ⟨-, hG, -⟩ := mark_solve_lists P P hX hY hs le_rfl
  exact hG j _ rfl (by
    have := P.xi_sub_zeta j.castSucc
    have := P.r_pos j.castSucc
    have := P.xi_strictAnti.antitone (Fin.zero_le j.castSucc)
    simp only [properCols]; omega)

end Self

section Ordinary

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a)
  (hph : μ.IsPhases (μ.width : ℤ) 0) (hW : μ.W.Nonempty)
include hl hc hph hW

/-- **The right coframes of `J` and `W` agree in degrees `1, …, v`.** -/
theorem rightCoframe_low_eq {k : ℕ} (hk0 : 0 < k) (hkv : k ≤ μ.width) :
    (rightCoframe fracLetters (cellProfile μ.E).2).coeff k =
      (rightCoframe fracLetters (cellProfile μ.W).2).coeff k := by
  classical
  obtain ⟨hcol0, hX, hY, hs⟩ := ordinary_mark_flags hl hc hph hW
  obtain ⟨-, hGm, -⟩ := mark_solve_lists (cellProfile μ.E).2 (cellProfile μ.W).2 hX hY hs le_rfl
  have hWc := pivot_connected_W hl hc hph hW
  have hxi0 : (cellProfile μ.W).2.xi 0 = (μ.width : ℤ) := by
    rw [← span_eq_xi_zero hWc]; rfl
  by_cases hj : ∃ j, properCols (cellProfile μ.E).2 j = (k : ℤ)
  · obtain ⟨j, hj⟩ := hj
    have hcolW : ∃ j', properCols (cellProfile μ.W).2 j' = (k : ℤ) := by
      obtain ⟨j', hj'⟩ := (hY k).2 (Or.inr ⟨⟨j, hj⟩, by omega⟩)
      obtain ⟨j'', rfl⟩ := Fin.exists_castSucc_eq.mpr (show j' ≠ Fin.last _ from by
        rintro rfl; rw [Profile.zeta_last] at hj'; omega)
      exact ⟨j'', hj'⟩
    obtain ⟨j', hj'⟩ := hcolW
    have e1 := coeff_rightCoframe_properCol (cellProfile μ.E).2 j
    have e2 := coeff_rightCoframe_properCol (cellProfile μ.W).2 j'
    rw [hj, Int.toNat_natCast] at e1
    rw [hj', Int.toNat_natCast] at e2
    rw [e1, e2, hGm j _ hj (by omega), cofaceG_self, hj', hxi0]
  · rw [coeff_rightCoframe_of_not_col _ hk0 (fun j h => hj ⟨j, by omega⟩)]
    symm
    refine coeff_rightCoframe_of_not_col _ hk0 (fun j' h => hj ?_)
    obtain ⟨j, hj⟩ := ((hY k).1 ⟨j'.castSucc, by simp only [properCols] at h; omega⟩).resolve_left
      (by have := properCols_pos (cellProfile μ.W).2 j'; omega) |>.1
    exact ⟨j, hj⟩

end Ordinary

end SkewRibbonRecognition
