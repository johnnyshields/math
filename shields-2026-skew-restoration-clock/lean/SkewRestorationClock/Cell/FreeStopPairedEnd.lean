/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.FreeStopPivot
import SkewRestorationClock.Cell.MateHeadsOfWindows

/-!
# The paired end equality of the mate from that of the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, l. 586-589): "`A_σ, T_σ` for the initial and terminal proper head projections of the mate.
They agree with the corresponding proper heads of `K` by the two windows. [...] Apply the paired end
equalities to obtain `π(Δ_+ + Δ_-)|_{R_0} = 0`."

`pairedEndEq_of_cell`: for the board data `D` of `lem:enter`, with the mate board `D.LH` and a cell board
`LY` of span `p + w` having the same first `w + 1` selections in both reads (the hypotheses of
`mateHeads_of_sel`: the windows), the paired end equality of the mate blocks at `0` and `b` follows from
that of the cell blocks at `0` and `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon PowerSeries Matrix

variable {m w s : ℕ}

/-- **`PairedEndEq` of the mate from the paired end equality of the cell.** -/
theorem pairedEndEq_of_cell (D : EnterBoardData m w s) {b p sK : ℕ} (hps : p + w = sK)
    (hb : b + w = m) {LY : Matrix (Fin (sK + 1)) (Fin (sK + 1)) LambdaField}
    {CY IY : Finset (Fin (sK + 1))}
    (hY : IsPaddedInverse (mulMat sK jtSeries) LY CY IY) (h0 : (0 : Fin (sK + 1)) ∉ CY)
    (hlY : Fin.last sK ∉ IY) (c1 : IsCut LY (w + 1)) (c2 : IsCut LY p)
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈ D.CH ↔
      Fin.castLE (by omega : w + 1 ≤ sK + 1) x ∈ CY)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈ D.IH ↔
      Fin.castLE (by omega : w + 1 ≤ sK + 1) x ∈ IY)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈
        D.IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ sK + 1) x ∈ IY.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ m + 1) x ∈
        D.CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ sK + 1) x ∈ CY.map Fin.revPerm.toEmbedding)
    (hpairedK : ∀ x, rhoRow w (boardW sK LY jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp sK LY jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp sK LY jtSeries) p p (w + 1)) -
        adj (gram w (boardW sK LY jtSeries)) (Operators.blk (projOp sK LY jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp sK LY jtSeries) p p (w + 1))) *ᵥ x)) :
    PairedEndEq D b := by
  obtain ⟨hA, hW, hT, -, -⟩ := mateHeads_of_sel hps hb (by omega) D.hH D.h0H D.hlastH hY h0 hlY c1 c2
    (by simpa using D.cH0) (by simpa using D.cK0) hCF hIF hCT hIT
  intro x hx
  have hρ : rhoRow w (boardW m D.LH jtSeries) = rhoRow w (boardW sK LY jtSeries) :=
    rhoRow_congr (fun i hi => (hW i hi).symm)
  rw [hρ] at hx
  rw [hA, hT, Cell.gram_congr (fun n hn => (hW n hn).symm)]
  exact hpairedK x hx

end SkewRestorationClock.Cell
