-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/RowRecordCofaceF.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/RowRecordCofaceF.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/RowRecordCofaceF.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedNormalization
import SkewRibbonRecognition.Cofaces.CoherentLeft

/-!
# The left coframe of a profile as a vector on its row flag

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:transpose`): the left coframe of a connected
`J` with profile `P` is the right coframe of the half-turn `P.rotate`.  As a function of the row
`x` of `J`, `cfF P x = G*_{N - x}`: it is `1` at the top row `N = P.xi 0` and
`cofaceG P.rotate j.rev` at the row `P.xi j.succ`.

* `cfF_relation`: for every column `y = P.zeta k.castSucc ≠ 0` of `J`,
  `∑_{x ∈ X} cfF_x h_{x - y} = 0`, the defining relation of the left null vector.
* `cfF_ne_zero`: `cfF P x ≠ 0` at every row `x` of `J`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix

variable {n : ℕ}

/-- The letter `h_m` over the fraction field of `Λ`. -/
noncomputable def hF (m : ℤ) : FractionRing Lambda := algebraMap Lambda (FractionRing Lambda) (hh m)

theorem hF_neg {m : ℤ} (hm : m < 0) : hF m = 0 := by simp [hF, hm]

/-- The left coframe of the profile `P` as a function of the row. -/
noncomputable def cfF (P : Profile n) (x : ℤ) : FractionRing Lambda :=
  open Classical in
  if x = P.xi 0 then 1
  else if hx : ∃ j : Fin n, P.xi j.succ = x then cofaceG P.rotate (Fin.rev hx.choose) else 0

theorem cfF_xi_zero (P : Profile n) : cfF P (P.xi 0) = 1 := by simp [cfF]

theorem cfF_xi_succ (P : Profile n) (j : Fin n) : cfF P (P.xi j.succ) = cofaceG P.rotate j.rev := by
  classical
  have hne : P.xi j.succ ≠ P.xi 0 := fun h =>
    absurd (P.xi_strictAnti.injective h) (Fin.succ_ne_zero j)
  have hx : ∃ c : Fin n, P.xi c.succ = P.xi j.succ := ⟨j, rfl⟩
  unfold cfF
  rw [if_neg hne, dif_pos hx]
  have : hx.choose = j :=
    Fin.succ_injective _ (P.xi_strictAnti.injective hx.choose_spec)
  rw [this]

theorem cofaceG_relation (Q : Profile n) (i : Fin n) :
    ∑ j, hF (properRows Q i - properCols Q j) * cofaceG Q j = -hF (properRows Q i) := by
  have hdet := det_jtF_ne_zero (properRows_strictAnti Q) (properCols_strictAnti Q)
    (fun i => Q.zeta_le_xi_succ i)
  have hu : IsUnit (jtF (properRows Q) (properCols Q)).det := isUnit_iff_ne_zero.mpr hdet
  have h1 : (jtF (properRows Q) (properCols Q)) *ᵥ
      ((jtF (properRows Q) (properCols Q))⁻¹ *ᵥ zeroCol (properRows Q)) = zeroCol (properRows Q) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have h2 := congrFun h1 i
  simp only [Matrix.mulVec, dotProduct, jtF, jtMatrix, Matrix.map_apply, Matrix.of_apply,
    zeroCol] at h2
  unfold cofaceG
  simp only [mul_neg, Finset.sum_neg_distrib, hF]
  rw [neg_eq_iff_eq_neg, neg_neg]
  exact h2

/-- **The defining relation of the left coframe**: `∑_{x ∈ X} cf_x h_{x - y} = 0` at every column
`y = P.zeta k.castSucc` (every column of `J` except `0`). -/
theorem cfF_relation (P : Profile n) (k : Fin n) :
    ∑ x ∈ Finset.univ.image P.xi, cfF P x * hF (x - P.zeta k.castSucc) = 0 := by
  rw [Finset.sum_image (fun a _ b _ h => P.xi_strictAnti.injective h), Fin.sum_univ_succ,
    cfF_xi_zero]
  have hrel := cofaceG_relation P.rotate k.rev
  have hr : properRows P.rotate k.rev = P.xi 0 - P.zeta k.castSucc := by
    simp only [properRows, Profile.xi_rotate, Fin.rev_succ, Fin.rev_rev]
  rw [hr] at hrel
  have hc : ∀ j, properCols P.rotate j = P.xi 0 - P.xi j.rev.succ := fun j => by
    rw [properCols_rotate]; rfl
  simp only [hc] at hrel
  rw [← Equiv.sum_comp Fin.revPerm] at hrel
  simp only [Fin.revPerm_apply, Fin.rev_rev] at hrel
  have e : ∀ j' : Fin n, hF (P.xi 0 - P.zeta k.castSucc - (P.xi 0 - P.xi j'.succ)) =
      hF (P.xi j'.succ - P.zeta k.castSucc) := fun j' => by congr 1; ring
  simp only [e] at hrel
  simp only [cfF_xi_succ, one_mul]
  have : ∑ x : Fin n, cofaceG P.rotate x.rev * hF (P.xi x.succ - P.zeta k.castSucc) =
      ∑ x : Fin n, hF (P.xi x.succ - P.zeta k.castSucc) * cofaceG P.rotate x.rev :=
    Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [this, hrel]; ring

/-- The left coframe is nonzero at every row of `J`. -/
theorem cfF_ne_zero (P : Profile n) {x : ℤ} (hx : x ∈ Finset.univ.image P.xi) : cfF P x ≠ 0 := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hx
  induction k using Fin.cases with
  | zero => rw [cfF_xi_zero]; exact one_ne_zero
  | succ j => rw [cfF_xi_succ]; exact cofaceG_ne_zero P.rotate j.rev

end SkewRibbonRecognition
