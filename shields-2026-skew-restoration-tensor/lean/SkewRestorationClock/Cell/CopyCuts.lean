/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyCuts.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyEnds

/-!
# The four end cuts of the mate board from two heights

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:tied`) and «Terminal support inclusion admits a mark» (`lem:admit-test`): "The cuts of `K`
give `H_K(w) = H_K(p - 1) = 1`".

For a board `L` of span `m = a + w`, a cut of `antiT L` at `d` is a cut of `L` at `m + 1 - d`
(`isCut_antiT_of`).  The four cuts of `L` and `antiT L` at `w + 1` and `a` are therefore the two cuts
of `L` at `w + 1` and `a` (`endCuts_of_two_cuts`), and the two heights `H(w) = H(a - 1) = 1` of the
mate give them (`endCuts_of_two_heights`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Domino Matrix

/-- A cut of `L` at `m + 1 - d` is a cut of the turned board at `d`. -/
theorem isCut_antiT_of {m : ℕ} (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) {d : ℕ}
    (h : IsCut L (m + 1 - d)) : IsCut (antiT L) d := by
  intro k l hk hl
  by_cases hkl : k < m + 1 ∧ l < m + 1
  · have h2 : m - l < m + 1 ∧ m - k < m + 1 := by omega
    have e : Operators.ext (antiT L) k l = Operators.ext L (m - l) (m - k) := by
      simp only [Operators.ext, hkl, h2, and_self, dite_true]
      rw [antiT_apply]
      congr 2 <;> (apply Fin.ext; simp only [Fin.val_rev]; omega)
    rw [e]
    exact h (m - l) (m - k) (by omega) (by omega)
  · simp only [Operators.ext, hkl, dite_false]

/-- **The four end cuts of a board of span `a + w` from the cuts of `L` at `w + 1` and `a`.** -/
theorem endCuts_of_two_cuts {m a w : ℕ} (hmw : a + w = m)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) (c1 : IsCut L (w + 1)) (c2 : IsCut L a) :
    IsCut L (w + 1) ∧ IsCut (antiT L) (w + 1) ∧ IsCut L a ∧ IsCut (antiT L) a :=
  ⟨c1, isCut_antiT_of L (by rw [show m + 1 - (w + 1) = a by omega]; exact c2), c2,
    isCut_antiT_of L (by rw [show m + 1 - a = w + 1 by omega]; exact c1)⟩

/-- **The four end cuts of the mate board from the heights `H(w) = H(a - 1) = 1` of the mate.** -/
theorem endCuts_of_two_heights {n n' : ℕ} (PF : Profile n) (PH : Profile n')
    (hm : Prof.span PH = Prof.span PF) {w a : ℕ} (hmw : a + w = Prof.span PF) (ha1 : 1 ≤ a)
    (hh1 : heightB PH.cells w = 1) (hh2 : heightB PH.cells (a - 1) = 1) :
    IsCut (hm ▸ Prof.properPaddedInverse PH) (w + 1) ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (w + 1) ∧
      IsCut (hm ▸ Prof.properPaddedInverse PH) a ∧
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) a := by
  have key : ∀ (m : ℕ) (hm' : Prof.span PH = m), a + w = m →
      IsCut (hm' ▸ Prof.properPaddedInverse PH) (w + 1) ∧
      IsCut (antiT (hm' ▸ Prof.properPaddedInverse PH)) (w + 1) ∧
      IsCut (hm' ▸ Prof.properPaddedInverse PH) a ∧
      IsCut (antiT (hm' ▸ Prof.properPaddedInverse PH)) a := by
    intro m hm' hmw'
    subst hm'
    exact endCuts_of_two_cuts hmw' _
      (Strip.isCut_properPadded_generic PH (by omega) (by omega) hh1)
      (Strip.isCut_properPadded_generic PH ha1 (by omega) hh2)
  exact key _ hm hmw

end SkewRestorationClock.Cell
