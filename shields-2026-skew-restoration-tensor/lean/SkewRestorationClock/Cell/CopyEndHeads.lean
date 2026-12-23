/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CopyEndHeads.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyNeutralCap
import SkewRestorationClock.Cell.AdmitBoard
import SkewRestorationClock.Operators.StarDuality

/-!
# The end heads of the mate board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:cell-blocks`, `eq:free-first`): the end heads `A_σ`, `T_σ` of the mate on `R = 𝕂[z]/z^{w+1}`
with `T^σ = (A^{-σ})^*` and the paired end equalities `π(Δ_+ + Δ_-)|_{R_0} = 0`.

For a board `L` of span `m = a + w` (padded inverse of `M_H`, `0 ∉ C`, last position `∉ I`) with the
cuts of the end windows (`IsCut L (w + 1)`, `IsCut (antiT L) (w + 1)`, `IsCut L a`,
`IsCut (antiT L) a`):
* `exists_endHeads_of_board`: `EndHeads LambdaField w (boardW m L jtSeries)` with
  `A(1) = blk P 0 0`, `T(1) = blk P a a`, `A(-1) = blk P' 0 0`, `T(-1) = blk P' a a`,
  `P = projOp m L jtSeries`, `P' = projOp m (antiT L) jtSeries`, from the paired condition `hpair`
  (star duality `blk_projOp_antiT_adj` gives `turn`);
* `paired_of_cap_pair`: `hpair` follows from one cap pair `N, Nt = N^*` of a source with
  `InitialCap I N`, `InitialCap J Nt` and the common initial sum `A(1) + A(-1) = I + J`, the same
  inputs as `hneut_of_cap_pair`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Compensation Matrix PowerSeries

variable {K : Type*} [Field K] {w : ℕ}

/-- A matrix supported on the first row sends every vector to a constant of `R`. -/
theorem inKe_of_firstRow (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hD : ∀ i j, i ≠ 0 → D i j = 0) (x : Fin (w + 1) → K) : InKe w (D *ᵥ x) := by
  refine ⟨(D *ᵥ x) 0, ?_⟩
  funext i
  by_cases hi : i = 0
  · subst hi; simp [e0]
  · have : (D *ᵥ x) i = 0 := by
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun j _ => by rw [hD i j hi, zero_mul]
    simp [e0, hi, this]

/-- **The paired end equality from one cap pair.** -/
theorem paired_of_cap_pair {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (A T : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hturn : ∀ σ, T σ = adj (gram w W) (A (-σ)))
    (N Nt I J : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (hBA : Nt = adj (gram w W) N)
    (cA : InitialCap I N) (cB : InitialCap J Nt) (hsum : A 1 + A (-1) = I + J)
    (x : Fin (w + 1) → K) (hx : rhoRow w W ⬝ᵥ x = 0) :
    InKe w ((A 1 - T 1 + (A (-1) - T (-1))) *ᵥ x) := by
  have hG := isUnit_det_gram (w := w) hW
  have hs := gram_symm (w := w) W
  have hNN : N = adj (gram w W) Nt := by rw [hBA, adj_adj hG hs]
  have e1 := neutral_eq_adj_of_cap hW N Nt J hBA cB x hx
  have e2 := neutral_eq_adj_of_cap hW Nt N I hNN cA x hx
  have hT1 := hturn 1
  have hT2 := hturn (-1)
  rw [neg_neg] at hT2
  have hdiff : (A 1 - T 1 + (A (-1) - T (-1))) *ᵥ x =
      ((I - N) + (J - Nt)) *ᵥ x := by
    have h1 : (A 1 + A (-1)) *ᵥ x - (T 1 + T (-1)) *ᵥ x = (I + J) *ᵥ x - (N + Nt) *ᵥ x := by
      have hTT : (T 1 + T (-1)) *ᵥ x = (N + Nt) *ᵥ x := by
        rw [hT1, hT2, ← adj_add, add_comm (A (-1)) (A 1), hsum, Matrix.add_mulVec, e1, e2,
          ← Matrix.add_mulVec, ← adj_add, add_comm J I]
      rw [hTT, hsum]
    have h2 : (A 1 - T 1 + (A (-1) - T (-1))) = (A 1 + A (-1)) - (T 1 + T (-1)) := by abel
    rw [h2, Matrix.sub_mulVec, h1, ← Matrix.sub_mulVec]
    congr 1
    abel
  rw [hdiff]
  exact inKe_of_firstRow _ (fun i j hi => by
    simp only [Matrix.add_apply, Matrix.sub_apply, cA i j hi, cB i j hi, sub_self, add_zero]) x

section Board

variable {m a : ℕ}

/-- **Star duality of the end blocks of a board**: the terminal block of each reading is the adjoint
of the initial block of the other, for the Gram matrix of `W = boardW`. -/
theorem board_turn_blocks (hmw : a + w = m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (cL : IsCut L (w + 1)) (cT : IsCut (antiT L) (w + 1)) (dL : IsCut L a)
    (dT : IsCut (antiT L) a) :
    Operators.blk (projOp m L jtSeries) a a (w + 1) =
        adj (gram w (boardW m L jtSeries))
          (Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) ∧
      Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1) =
        adj (gram w (boardW m L jtSeries)) (Operators.blk (projOp m L jtSeries) 0 0 (w + 1)) := by
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hlast
  have hU : constantCoeff (unitU m L jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT L) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  have d1 := blk_projOp_antiT_adj (w := w) (m := m) (a := 0) (a' := a) (by omega) (L := L)
    (isCut_zero L) (by simpa using cL) (by simpa using dT) (by
      have : a + (w + 1) = m + 1 := by omega
      rw [this]; exact isCut_top _) hU hU'
  have d2 := blk_projOp_antiT_adj (w := w) (m := m) (a := 0) (a' := a) (by omega)
    (L := antiT L) (isCut_zero _) (by simpa using cT) (by simpa [antiT_antiT] using dL) (by
      have : a + (w + 1) = m + 1 := by omega
      rw [this]; exact isCut_top _) hU' (by simpa [antiT_antiT] using hU)
  simp only [antiT_antiT] at d2
  have hW1 : jtSeries * unitU m L jtSeries * unitU m (antiT L) jtSeries = boardW m L jtSeries := by
    unfold boardW wOf; ring
  have hW2 : jtSeries * unitU m (antiT L) jtSeries * unitU m L jtSeries = boardW m L jtSeries := by
    unfold boardW wOf; ring
  rw [hW1] at d1
  rw [hW2] at d2
  exact ⟨d2, d1⟩

/-- **The end heads of a mate board.** -/
theorem exists_endHeads_of_board (hmw : a + w = m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (cL : IsCut L (w + 1)) (cT : IsCut (antiT L) (w + 1)) (dL : IsCut L a)
    (dT : IsCut (antiT L) a)
    (hpair : ∀ x : Fin (w + 1) → LambdaField,
      rhoRow w (boardW m L jtSeries) ⬝ᵥ x = 0 →
      InKe w ((Operators.blk (projOp m L jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp m L jtSeries) a a (w + 1) +
        (Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) -
          Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1))) *ᵥ x)) :
    ∃ E : EndHeads LambdaField w (boardW m L jtSeries),
      E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1) ∧
      E.T 1 = Operators.blk (projOp m L jtSeries) a a (w + 1) ∧
      E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) ∧
      E.T (-1) = Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1) := by
  obtain ⟨d2, d1⟩ := board_turn_blocks hmw hL h0 hlast cL cT dL dT
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨{ A := fun σ => if σ = 1 then Operators.blk (projOp m L jtSeries) 0 0 (w + 1)
                else Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)
            T := fun σ => if σ = 1 then Operators.blk (projOp m L jtSeries) a a (w + 1)
                else Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1)
            turn := fun σ => ?_
            paired := fun x hx => ?_ }, by simp, by simp, by simp [hne], by simp [hne]⟩
  · rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa [hne] using d2
    · simpa [hne] using d1
  · simpa [hne] using hpair x hx

/-- **The end heads of a mate board, with the paired equality from one cap pair of a source.** -/
theorem exists_endHeads_of_board_caps (hmw : a + w = m)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (cL : IsCut L (w + 1)) (cT : IsCut (antiT L) (w + 1)) (dL : IsCut L a)
    (dT : IsCut (antiT L) a)
    (N Nt I' J : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hBA : Nt = adj (gram w (boardW m L jtSeries)) N)
    (cA : InitialCap I' N) (cB : InitialCap J Nt)
    (hsum : Operators.blk (projOp m L jtSeries) 0 0 (w + 1) +
        Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) = I' + J) :
    ∃ E : EndHeads LambdaField w (boardW m L jtSeries),
      E.A 1 = Operators.blk (projOp m L jtSeries) 0 0 (w + 1) ∧
      E.T 1 = Operators.blk (projOp m L jtSeries) a a (w + 1) ∧
      E.A (-1) = Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1) ∧
      E.T (-1) = Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1) := by
  obtain ⟨d2, d1⟩ := board_turn_blocks hmw hL h0 hlast cL cT dL dT
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨hL', h0', -⟩ := Ribbon.board_antiT hL h0 hlast
  have hW : constantCoeff (boardW m L jtSeries) ≠ 0 := by
    have hH : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
      rw [constantCoeff_jtSeries]; exact one_ne_zero
    refine constantCoeff_wOf hH ?_ ?_
    · rw [constantCoeff_unitU _ _ (hL.row_eq_zero 0 h0)]; exact one_ne_zero
    · rw [constantCoeff_unitU _ _ (hL'.row_eq_zero 0 h0')]; exact one_ne_zero
  refine exists_endHeads_of_board hmw hL h0 hlast cL cT dL dT (fun x hx => ?_)
  have hturn : ∀ σ : ℤˣ, (if σ = 1 then Operators.blk (projOp m L jtSeries) a a (w + 1)
      else Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1)) =
      adj (gram w (boardW m L jtSeries)) (if -σ = 1 then Operators.blk (projOp m L jtSeries) 0 0 (w + 1)
        else Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1)) := by
    intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · simpa [hne] using d2
    · simpa [hne] using d1
  have := paired_of_cap_pair hW
    (fun σ => if σ = 1 then Operators.blk (projOp m L jtSeries) 0 0 (w + 1)
      else Operators.blk (projOp m (antiT L) jtSeries) 0 0 (w + 1))
    (fun σ => if σ = 1 then Operators.blk (projOp m L jtSeries) a a (w + 1)
      else Operators.blk (projOp m (antiT L) jtSeries) a a (w + 1)) hturn N Nt I' J hBA cA cB
    (by simpa [hne] using hsum) x hx
  simpa [hne] using this

end Board

end SkewRestorationClock.Cell
