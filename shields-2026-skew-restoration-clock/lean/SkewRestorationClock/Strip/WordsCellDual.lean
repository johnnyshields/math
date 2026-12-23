/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Strip.WordsCellBlocks
import SkewRestorationClock.Strip.WordsCap

/-!
# Star duality of the cell blocks of a composite

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`) and «Compensated inputs and the last column» (star duality of the heads).

A cell `[c p, (c + 1) p + w]` of `ω ∘ A` with `heightB A (c - 1) = heightB A (c + 1) = 1` is cut at
both ends, and so is its mirror `[k p, (k + 1) p + w]`, `M = c + 1 + k`, on the turned board.  The
block of size `p + w + 1` of the turned projection at the mirror cell is the adjoint, for the Gram
matrix of `H Γ` of size `p + w + 1`, of the block at the cell (`cellBlock_turn_adj`).  This replaces
`neutralHeadTurn_eq_adj` at cell windows, where the heads of size `w + 1` have a cut at one end only.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Domino SkewRestorationClock.Compensation PowerSeries

variable {ω : MarkedInner} {s' t' p : ℕ}

/-- **Star duality of the blocks of a cell.** -/
theorem cellBlock_turn_adj (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {A : Diagram} (hA : IsConnectedSkew A) {M : ℕ} (hspA : span A = M) {c k : ℕ}
    (hck : M = c + 1 + k) (hc1 : 1 ≤ c) (hk1 : 1 ≤ k) (hcM : c + 1 < M)
    (hb1 : heightB A (c - 1) = 1) (hb2 : heightB A (c + 1) = 1) :
    Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2)
        (antiT (bdL (ω.compose A))) jtSeries) (k * p) (k * p) (p + ω.width + 1) =
      adj (gram (p + ω.width) (jtSeries * gammaPair (ω.compose A)))
        (Operators.blk (projOp (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
          jtSeries) (c * p) (c * p) (p + ω.width + 1)) := by
  have hw := width_lt_of_legal hω hp
  have hsp := strip_span hω hp hA
  rw [hspA] at hsp
  have hp0 : 0 < p := by omega
  obtain ⟨hL₁, h0₁, hl₁⟩ := bdL_facts (ω.compose A)
  have g1 : (c + 1) * p = c * p + p := by ring
  have hMp : M * p = c * p + p + k * p := by rw [hck]; ring
  have c1 : IsCut (bdL (ω.compose A)) (c * p) := by
    have := isCut_compose_private hω hp hf hA (j := c - 1) (by omega) hb1
    rwa [Nat.sub_add_cancel hc1] at this
  have c2 : IsCut (bdL (ω.compose A)) (c * p + (p + ω.width + 1)) := by
    have := isCut_compose_head hω hp hf hA (j := c + 1) (by omega) hb2
    rwa [g1, show (c * p + p + ω.width + 1) = c * p + (p + ω.width + 1) by ring] at this
  have hU : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
      jtSeries) ≠ 0 := by rw [unitU_const hL₁ h0₁]; exact one_ne_zero
  have h0' : (0 : Fin (Prof.span (cellProfile (ω.compose A)).2 + 1)) ∉
      (Finset.univ.image (Prof.properRow (cellProfile (ω.compose A)).2)).map
        Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₁
  have hU' : constantCoeff (unitU (Prof.span (cellProfile (ω.compose A)).2)
      (antiT (bdL (ω.compose A))) jtSeries) ≠ 0 := by
    rw [unitU_const (isPaddedInverse_antiT hL₁) h0']; exact one_ne_zero
  have h := blk_projOp_antiT_adj (w := p + ω.width)
    (m := Prof.span (cellProfile (ω.compose A)).2) (a := c * p) (a' := k * p)
    (by rw [hsp]; omega) c1 c2
    (by
      refine isCut_antiT_of _ (by rw [hsp]; omega) ?_
      have e : Prof.span (cellProfile (ω.compose A)).2 + 1 - k * p = c * p + (p + ω.width + 1) := by
        rw [hsp]; omega
      rw [e]; exact c2)
    (by
      refine isCut_antiT_of _ (by rw [hsp]; omega) ?_
      have e : Prof.span (cellProfile (ω.compose A)).2 + 1 - (k * p + (p + ω.width + 1)) =
          c * p := by
        rw [hsp]; omega
      rw [e]; exact c1)
    hU hU'
  have eW : jtSeries * unitU (Prof.span (cellProfile (ω.compose A)).2) (bdL (ω.compose A))
      jtSeries * unitU (Prof.span (cellProfile (ω.compose A)).2) (antiT (bdL (ω.compose A)))
      jtSeries = jtSeries * gammaPair (ω.compose A) := by
    unfold gammaPair diagU
    ring
  rw [eW] at h
  exact h

end SkewRestorationClock.Strip
