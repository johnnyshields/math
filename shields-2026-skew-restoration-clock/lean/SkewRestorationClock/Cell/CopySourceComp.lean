/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.CopyNoMate
import SkewRestorationClock.Grid.SettingOfComponent

/-!
# An occurrence of a prime in a mate gives a component of the source with the same function

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`sec:cell`): "Match each occurrence with a source component of the same function."

`source_component_of_mate_occ`: if the mate `PH` has an occurrence `O : ProfileOcc PH f s` of a prime
`f` with `∂_s f ∉ (f)`, and `PF` has the same Schur function and span, then some positive component of
the proper flags of `PF` has the schur function associated to `f`.  The proof is
`dvd_properDet_of_mate` (`f` divides the proper determinant of `PF`), `exists_comp_of_dvd` (a prime
dividing the proper minor divides the minor of a positive component) and the irreducibility of the
schur function of a component (`compSchur_irreducible`).  For a row strip `PF` no such component
exists with span `≥ p` (`Cell/CopyRowStripEmpty`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  SkewRestorationClock.Grid MvPolynomial

theorem source_component_of_mate_occ {n n' : ℕ} {PF : Profile n} {PH : Profile n'} {f : Lambda}
    {s : ℕ} (hf : Prime f) (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f})
    (O : ProfileOcc PH f s) (hS : PF.schur = PH.schur) (hm : PH.xi 0 = PF.xi 0) :
    ∃ A B : ℕ, ∃ h : IsPosComp (profRows PF, profCols PF) A B,
      Associated f (compProfile h).schur := by
  have hdvd := dvd_properDet_of_mate hf hs hd O hS hm
  have hdvd' : f ∣ bd toep (profRows PF) (profCols PF) := by
    rw [bd_profile_proper]; exact hdvd
  obtain ⟨A, B, h, hd1⟩ := exists_comp_of_dvd hf _ _ _ rfl (validFlags_profile PF) hdvd'
  rw [← compProfile_schur h] at hd1
  exact ⟨A, B, h, hf.irreducible.associated_of_dvd (compSchur_irreducible h) hd1⟩

end SkewRestorationClock.Cell
