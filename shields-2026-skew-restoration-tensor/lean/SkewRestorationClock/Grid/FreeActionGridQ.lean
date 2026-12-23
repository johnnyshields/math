/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionGridQ.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.FreeActionTermKinds
import SkewRestorationClock.Grid.FreeActionEndData
import SkewRestorationClock.Strip.WordsHG

/-!
# The board of an occurrence over the row strip of the same mark is gridded

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`) and «Inputs of a marked strip» (`lem:strip`): "the quotient is gridded below `M p`
by `eq:strip` through `E`".

`gridded_G_endData`: for an end `E : EndData p a` (outer `A` of span `M`, row `R`, mark `ω`) and a
turned padded inverse `Lc'` of the coarse board of `A^*`, the ratio `G_{ω ∘ A} Γ_{ω ∘ R}⁻¹` is gridded
below `n` for `n ≤ M p`.  It is `Strip.gridded_G_composite` with the coarse inputs `l`, `l'` taken from
the padded inverses of `E` (`unitU_flags`).

`gridded_G_comp`: the same for the board of a profile `Q` whose cells are a translate of `ω ∘ A`:
`gOf (span Q) jtSeries (properPaddedInverse Q) = G_{ω ∘ A}` (`forwardEnd_eq`, `turnedEnd_eq`).  This is
the hypothesis `hgridQ` of `actionR0_of_free_action_strip_tm3` for a source occurrence `Q` over the
mark `ω` of the strip, `n = S - a p + 1 ≤ t p`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip PowerSeries Matrix

/-- **`G_{ω ∘ A} Γ_{ω ∘ R}⁻¹` is gridded below `M p` for an end.** -/
theorem gridded_G_endData {p a : ℕ} (E : EndData p a)
    (Lc' : Matrix (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1)) LambdaField)
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate E.A)).2) E.c') Lc'
        (Finset.univ.image (Prof.properCol (cellProfile (rotate E.A)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (rotate E.A)).2)))
    {n : ℕ} (hn : n ≤ E.M * p) :
    GriddedBelow p n (gOf (Prof.span (cellProfile (E.ω.compose E.A)).2) jtSeries
        (bdL (E.ω.compose E.A)) * (gammaPair (E.ω.compose E.R))⁻¹) := by
  have hAr : IsConnectedSkew (rotate E.A) := SkewGluing.isConnectedSkew_rotate E.hA
  have hsA : Prof.span (cellProfile E.A).2 = E.M := by rw [span_cellProfile E.hA, E.hspA]
  have hsAr : Prof.span (cellProfile (rotate E.A)).2 = E.M := by
    rw [span_cellProfile hAr, SkewGluing.span_rotate, E.hspA]
  obtain ⟨hl0, hlY, hlX⟩ := unitU_flags (cellProfile E.A).2 E.hLc
  obtain ⟨hl0', hlY', hlX'⟩ := unitU_flags (cellProfile (rotate E.A)).2 hLc'
  refine gridded_G_composite E.hω E.hp E.hf2 E.hph E.hph' E.hA E.hR E.hspA E.hspR E.hMN.le E.hRrow
    (l := unitU (Prof.span (cellProfile E.A).2) E.Lc E.c) (Hc := E.c)
    (l' := unitU (Prof.span (cellProfile (rotate E.A)).2) Lc' E.c') (Hc' := E.c')
    E.hσ E.hHc hl0 ?_ ?_ E.hσ' E.hHc' hl0' ?_ ?_ hn
  · intro j h1 hj hy
    exact hlY j h1 (by omega) (by rw [← wordY_cellProfile E.hA] ; exact hy)
  · intro j hj hx
    refine hlX j (by omega) (by rw [← wordX_cellProfile E.hA]; exact hx)
  · intro j h1 hj hy
    exact hlY' j h1 (by omega) (by rw [← wordY_cellProfile hAr]; exact hy)
  · intro j hj hx
    refine hlX' j (by omega) (by rw [← wordX_cellProfile hAr]; exact hx)

/-- **`G_Q Γ_{ω ∘ R}⁻¹` is gridded below `M p` for the board of a profile `Q` whose cells are a
translate of `ω ∘ A`.** -/
theorem gridded_G_comp {p a : ℕ} (E : EndData p a)
    (Lc' : Matrix (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1))
      (Fin (Prof.span (cellProfile (rotate E.A)).2 + 1)) LambdaField)
    (hLc' : IsPaddedInverse (mulMat (Prof.span (cellProfile (rotate E.A)).2) E.c') Lc'
        (Finset.univ.image (Prof.properCol (cellProfile (rotate E.A)).2))
        (Finset.univ.image (Prof.properRow (cellProfile (rotate E.A)).2)))
    {q : ℕ} (Q : Profile q) {v : ℤ × ℤ} (hcells : Q.cells = translate v (E.ω.compose E.A))
    {n : ℕ} (hn : n ≤ E.M * p) :
    GriddedBelow p n (gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) *
      (gammaPair (E.ω.compose E.R))⁻¹) := by
  have h := gridded_G_endData E Lc' hLc' hn
  have e : gOf (Prof.span Q) jtSeries (Prof.properPaddedInverse Q) =
      gOf (Prof.span (cellProfile (E.ω.compose E.A)).2) jtSeries (bdL (E.ω.compose E.A)) := by
    unfold gOf
    rw [forwardEnd_eq hcells, turnedEnd_eq hcells]
    rfl
  rw [e]; exact h

end SkewRestorationClock.Grid
