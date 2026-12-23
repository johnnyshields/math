/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSettingRotate.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinOccRotate
import SkewRestorationClock.Windows.AssemblyConcrete

/-!
# The `Setting` of the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the half-turn of a source and a mate with the occurrences of a prime is again a
source and a mate with the occurrences of that prime.

`Setting.rotate S : Setting p w s f P₁.rotate P₂.rotate`: the occurrences are the reflected ones
(`ProfileOcc.rotate`), the Schur functions agree (`Profile.schur_rotate`), the proper minors are
the reflected ones (`bd_toep_reflect`), and the border spans `e_j - a_j` of the source are those of
the source reflected.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- The proper Jacobi–Trudi determinant of the half-turn is that of the profile. -/
theorem det_jtMatrix_rotate {n : ℕ} (P : Profile n) :
    (jtMatrix (P.rotate.xi ∘ Fin.succ) (P.rotate.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  rw [← bd_profile_proper, ← bd_profile_proper, profRows_rotate, profCols_rotate]
  exact bd_toep_reflect (profRows P) (profCols P) (fun x hx => (rows_lt_span P hx).le)
    (fun x hx => (cols_lt_span P hx).le)

/-- **The `Setting` of the half-turn.** -/
noncomputable def Setting.rotate (S : Setting p w s f P₁ P₂) :
    Setting p w s f P₁.rotate P₂.rotate where
  hf := S.hf
  hfs := S.hfs
  hs := S.hs
  hp := S.hp
  top_mem := S.top_mem
  hd := S.hd
  O₁ := S.O₁.rotate
  O₂ := S.O₂.rotate
  hM := by rw [Profile.schur_rotate, Profile.schur_rotate]; exact S.hM
  hMne := by rw [Profile.schur_rotate]; exact S.hMne
  hP := by rw [det_jtMatrix_rotate, det_jtMatrix_rotate]; exact S.hP
  hsrc := fun j hj => by
    have h := S.hsrc (S.O₁.r - j) (by omega)
    have h1 := S.O₁.a_le_e (j := S.O₁.r - j) (by omega)
    have h2 := S.O₁.e_le_span (j := S.O₁.r - j) (by omega)
    have h3 := S.O₁.a_le_span (j := S.O₁.r - j) (by omega)
    show (p : ℤ) ∣ ((Prof.span P₁ - S.O₁.a (S.O₁.r - j) : ℕ) : ℤ) -
      ((Prof.span P₁ - S.O₁.e (S.O₁.r - j) : ℕ) : ℤ) - w
    have e : ((Prof.span P₁ - S.O₁.a (S.O₁.r - j) : ℕ) : ℤ) -
        ((Prof.span P₁ - S.O₁.e (S.O₁.r - j) : ℕ) : ℤ) - w =
        (S.O₁.e (S.O₁.r - j) : ℤ) - S.O₁.a (S.O₁.r - j) - w := by
      push_cast [Nat.cast_sub h2, Nat.cast_sub h3]
      ring
    rw [e]
    exact h
  hsw := S.hsw

end SkewRestorationClock.Windows
