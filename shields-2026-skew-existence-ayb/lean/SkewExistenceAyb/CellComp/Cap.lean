/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CellComp.Step
import SkewExistenceAyb.Caps.Ends

/-!
# The end pieces of a natural head at a narrow reference

`lem:narrow-reference` (`sec:cells`), for the end pieces `P`, `Z` of `lem:cap-input`: either
`P = Z` up to translation, the literal case, or the two forward words have a common template at
`b`.  The literal case and the private upper rows on the parent are not included.
-/

namespace SkewExistenceAyb.CellComp

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers

variable {F G : Diagram} {N t c g b ε : ℕ}

/-- **The end pieces of `eq:real-caps`, with their templates.**  From the two natural heads at `t`
and the transverse zeros, there are end pieces `P` and `Z = Zs*` of span `t + c` which are
translates or have a common template at `b`.  The hypothesis `measured` supplies, for nonliteral
end pieces of `F`, `G`, the measured data on the opposed reading and the bounds of
`lem:center-reading`. -/
theorem narrow_end_pieces (E : Caps.EndData F G N t c) (cb : c < b) (bt : b ≤ t)
    (transverse : ∀ j, 0 < j → j < b → ent E.pair.xM t (N - (t + c) + j) = 0)
    (bdt : b ∣ t)
    (first : FirstMarkBelow N) {B : ZMod g → HField} {Φ : ℕ → ZMod b → HField}
    (grow : Growth g b c ε Φ)
    (measured : ∀ (P Zs : Diagram) (D : CapData F G P Zs N t c), ¬ IsTranslate P (rotate Zs) →
      Measured (cap_input D).1 g b c ε B Φ ∧
        ∀ f, b ∣ f → b < f → 3 * f ≤ span P → CommonTemplate f P (rotate Zs) →
          ∃ lo up : Label → ℕ → ℤ, CellsSec.TwoFree b lo up ∧ CellsSec.Obeys b lo up P ∧
            CellsSec.Obeys b lo up (rotate Zs)) :
    ∃ P Zs : Diagram, ∃ _ : CapData F G P Zs N t c, Coequal P (rotate Zs) (t + c) ∧
      (IsTranslate P (rotate Zs) ∨ CommonTemplate b P (rotate Zs)) := by
  obtain ⟨P, Zs, D, agree, -⟩ := Caps.end_pieces E cb bt transverse
  have coeq := (cap_input D).1
  refine ⟨P, Zs, D, coeq, ?_⟩
  by_cases lit : IsTranslate P (rotate Zs)
  · exact Or.inl lit
  obtain ⟨M, center⟩ := measured P Zs D lit
  have sM : span P = t + c := D.capF.span_P
  have short : t + c < N := D.room
  exact Or.inr (narrow_nonliteral coeq lit short first (fun i hi => (agree i hi).symm) M grow (by
    omega)
    (by
      have h1 : (g : ℤ) ∣ (t : ℤ) := Int.natCast_dvd_natCast.2 (M.dvd.trans bdt)
      rw [Nat.cast_add, add_sub_cancel_right]
      exact h1) (fun f d1 d2 d3 d4 => center f d1 d2 (sM ▸ d3) d4)).1
end SkewExistenceAyb.CellComp
