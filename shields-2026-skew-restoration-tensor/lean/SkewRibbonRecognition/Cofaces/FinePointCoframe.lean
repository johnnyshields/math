-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FinePointCoframe.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FinePointCoframe.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FinePointCoframe.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.RowRecordGen

/-!
# The full right coframe vector of a profile and its row equations

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-pair`: the vector
`gfull y = 1` at `y = 0`, `cofaceGK y` at a column `y = ζ_j`, and `0` elsewhere, supported on the
column set `Y` of a profile, satisfies `∑_{y ∈ Y} gfull y h_{ξ_i - y} = 0` at every proper row.

* `gfullK`, `gfullK_zeta`, `gfullK_row`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {K : Type*} [Field K] (hk : ℤ → K) {n : ℕ}

/-- The full right coframe vector of a profile. -/
noncomputable def gfullK (P : Profile n) (y : ℤ) : K :=
  open Classical in
  if y = 0 then 1 else if h : ∃ j : Fin n, P.zeta j.castSucc = y then cofaceGK hk P h.choose else 0

theorem zeta_castSucc_ne_zero (P : Profile n) (j : Fin n) : P.zeta j.castSucc ≠ 0 := by
  have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
  rw [Profile.zeta_last] at this
  omega

theorem gfullK_zero (P : Profile n) : gfullK hk P 0 = 1 := by simp [gfullK]

theorem gfullK_castSucc (P : Profile n) (j : Fin n) :
    gfullK hk P (P.zeta j.castSucc) = cofaceGK hk P j := by
  classical
  have hne := zeta_castSucc_ne_zero P j
  have hex : ∃ j' : Fin n, P.zeta j'.castSucc = P.zeta j.castSucc := ⟨j, rfl⟩
  unfold gfullK
  rw [if_neg hne, dif_pos hex]
  have := hex.choose_spec
  have hj : hex.choose = j := by
    have := P.zeta_strictAnti.injective this
    exact Fin.castSucc_injective _ this
  rw [hj]

theorem gfullK_eq_zero (P : Profile n) (y : ℤ) (hy : ∀ i, P.zeta i ≠ y) : gfullK hk P y = 0 := by
  classical
  unfold gfullK
  have h0 : y ≠ 0 := fun h => hy (Fin.last n) (by rw [Profile.zeta_last, h])
  rw [if_neg h0, dif_neg]
  rintro ⟨j, hj⟩
  exact hy j.castSucc hj

theorem gfullK_row (P : Profile n)
    (hdet : (jtK hk (properRows P) (properCols P)).det ≠ 0) (i : Fin n) :
    ∑ y ∈ Finset.univ.image P.zeta, gfullK hk P y * hk (P.xi i.succ - y) = 0 := by
  rw [Finset.sum_image (fun a _ b _ h => P.zeta_strictAnti.injective h), Fin.sum_univ_castSucc,
    Profile.zeta_last, gfullK_zero]
  have := cofaceGK_relation_det hk P hdet i
  simp only [gfullK_castSucc]
  simp only [properRows, properCols] at this
  rw [sub_zero]
  have e : ∑ x, cofaceGK hk P x * hk (P.xi i.succ - P.zeta x.castSucc) =
      ∑ j, hk (P.xi i.succ - P.zeta j.castSucc) * cofaceGK hk P j :=
    Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [e]
  linear_combination this

end SkewRibbonRecognition
