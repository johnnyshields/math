-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/CofaceSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/CofaceSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/CofaceSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ThetaPointCofaceP
import SkewRibbonRecognition.Boundary.TerminalCore
import SkewRibbonRecognition.Cofaces.FinePointExists

/-!
# The support of the coframe polynomials is the complement of the flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`, "the actual numerator
support makes `V'` a row": for a profile `P` and `0 < n < ξ_0`, the numerator coefficient
`P_n` (`cofaceP`) is nonzero exactly when `n` is not a row beta value, and the full right coframe
`G_n` (`gfullK`) is nonzero exactly when `n` is a column beta value.

* `cofaceP_ne_zero_iff`, `gfullK_ne_zero_iff`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

theorem cofaceP_ne_zero_iff {k : ℕ} (P : Profile k) (n : ℤ) (h0 : 0 < n) (hN : n < P.xi 0) :
    cofaceP P n ≠ 0 ↔ ∀ i, P.xi i ≠ n := by
  constructor
  · intro h i hi
    have hi0 : i ≠ 0 := by
      rintro rfl; omega
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi0
    exact h (hi ▸ cofaceP_row_zero P j)
  · intro h
    exact cofaceP_ne_zero P n h0 h hN

theorem gfullK_ne_zero_iff {k : ℕ} (P : Profile k) (n : ℤ) (h0 : 0 < n) :
    gfullK hΛ P n ≠ 0 ↔ ∃ j : Fin k, P.zeta j.castSucc = n := by
  constructor
  · intro h
    by_contra hno
    push Not at hno
    apply h
    apply gfullK_eq_zero
    intro i hi
    by_cases hl : i = Fin.last k
    · subst hl; rw [Profile.zeta_last] at hi; omega
    · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.mpr hl
      exact hno j hi
  · rintro ⟨j, rfl⟩
    rw [gfullK_castSucc, cofaceGK_hΛ_eq]
    exact cofaceG_ne_zero P j

end SkewRibbonRecognition
