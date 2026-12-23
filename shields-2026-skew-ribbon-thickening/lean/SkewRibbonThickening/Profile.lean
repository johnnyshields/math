/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.CellSchur
import SkewClassInflation.NoEscape

/-!
# Constant-overlap diagrams

Formalizes the profile underlying `lem:admission` and `eq:jt` in
`shields-2026-skew-ribbon-thickening.tex`. Profiles read from top to bottom;
reversing the index reads the paper's word. Sorry-free.
-/

namespace SkewRibbonThickening

open SkewGluing

variable {n : ℕ}

/-- A ribbon profile with the given positive row lengths, from top to bottom. -/
def ribbonProfile (r : Fin (n + 1) → ℕ) (hr : ∀ i, 0 < r i) : Profile n where
  r := r
  g := fun _ => 0
  r_pos := hr
  g_lt_castSucc j := hr j.castSucc
  g_lt_succ j := hr j.succ

/-- Increase every row length and every adjacent overlap by the same amount. -/
def thickening (w : ℕ) (P : Profile n) : Profile n where
  r i := P.r i + w
  g j := P.g j + w
  r_pos i := (P.r_pos i).trans_le (Nat.le_add_right _ _)
  g_lt_castSucc j := Nat.add_lt_add_right (P.g_lt_castSucc j) w
  g_lt_succ j := Nat.add_lt_add_right (P.g_lt_succ j) w

@[simp] theorem thickening_r (w : ℕ) (P : Profile n) (i : Fin (n + 1)) :
    (thickening w P).r i = P.r i + w := rfl

@[simp] theorem thickening_g (w : ℕ) (P : Profile n) (i : Fin n) :
    (thickening w P).g i = P.g i + w := rfl

@[simp] theorem thickening_zero (P : Profile n) : thickening 0 P = P := rfl

theorem thickening_add (v w : ℕ) (P : Profile n) :
    thickening w (thickening v P) = thickening (v + w) P := by
  apply Profile.ext <;> funext i <;> simp [Nat.add_assoc]

theorem thickening_injective (w : ℕ) :
    Function.Injective (thickening w : Profile n → Profile n) := by
  intro P Q h
  apply Profile.ext
  · funext i
    exact Nat.add_right_cancel (congrArg (fun R : Profile n => R.r i) h)
  · funext i
    exact Nat.add_right_cancel (congrArg (fun R : Profile n => R.g i) h)

@[simp] theorem thickening_rotate (w : ℕ) (P : Profile n) :
    (thickening w P).rotate = thickening w P.rotate := rfl

/-- Additive thickening fixes every lower beta flag and shifts every upper flag. -/
theorem thickening_beta (w : ℕ) (P : Profile n) :
    (thickening w P).xi = (fun i => P.xi i + w) ∧ (thickening w P).zeta = P.zeta := by
  have hz : (thickening w P).zeta = P.zeta := by
    funext i
    unfold Profile.zeta
    apply Finset.sum_congr rfl
    intro j _
    simp only [thickening_r, thickening_g, Nat.cast_add]
    split_ifs <;> omega
  constructor
  · funext i
    simp only [Profile.xi, hz, thickening_r, Nat.cast_add]
    ring
  · exact hz

/-- The connected-profile representation used by the full-board lowering theorem. -/
def loweringProfile (P : Profile n) : SkewClassInflation.Profile n where
  r := P.r
  g := P.g
  r_pos := P.r_pos
  g_lt_castSucc := P.g_lt_castSucc
  g_lt_succ := P.g_lt_succ

@[simp] theorem loweringProfile_thickening (w : ℕ) (P : Profile n) :
    loweringProfile (thickening w P) = SkewClassInflation.Profile.inflate w (loweringProfile P) :=
  rfl

private theorem lower_schur_eq (P : Profile n) :
    SkewClassInflation.profileSchur (loweringProfile P) = P.schur := by
  rw [SkewClassInflation.profileSchur_eq_inherited]
  rfl

/-- The top-row-degree lowering map acts on the actual full determinant. -/
theorem lowering_thickening (P : Profile n) (w : ℕ) (hw : 0 < w) :
    SkewClassInflation.lowering w (n + 1) (thickening w P).schur = P.schur := by
  rw [← lower_schur_eq (thickening w P), loweringProfile_thickening,
    SkewClassInflation.lowering_inflated_profile _ _ hw, lower_schur_eq]

/-- Equality at a larger width implies equality at each smaller width. -/
theorem schur_eq_at_smaller_width {P Q : Profile n} {v w : ℕ} (hvw : v ≤ w)
    (h : (thickening w P).schur = (thickening w Q).schur) :
    (thickening v P).schur = (thickening v Q).schur := by
  have hl : SkewClassInflation.profileSchur (loweringProfile (thickening w P)) =
      SkewClassInflation.profileSchur (loweringProfile (thickening w Q)) := by
    simpa only [lower_schur_eq] using h
  rw [loweringProfile_thickening, loweringProfile_thickening] at hl
  have he := SkewClassInflation.equality_at_earlier_inflation _ _ hvw hl
  simpa only [← loweringProfile_thickening, lower_schur_eq] using he

end SkewRibbonThickening
