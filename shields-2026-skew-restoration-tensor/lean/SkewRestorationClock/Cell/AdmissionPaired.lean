/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmissionPaired.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmissionEnd
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Cell.MateHeadsOfWindows

/-!
# The paired end equality of the cell, from the mate, the source and the windows

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, l. 586-589): "Write `A_σ, T_σ` for the initial and terminal proper head projections of the
mate.  They agree with the corresponding proper heads of `K` by the two windows.  Write
`Δ_σ = A_σ - T_σ`.  On the source an intermediate neutral choice agrees with the initial head modulo the
first row and with the terminal on `R_0`.  Apply the paired end equalities to obtain
`π(Δ_+ + Δ_-)|_{R_0} = 0`."

The paired end equalities are the common sums of `lem:paired` (`Compensation.hsum_of_profiles`): the
initial and terminal blocks of `P^+ + P^-` of the mate and of the source agree.

`paired_of_source_neutral` is the algebra of the passage, over any `w` and `W`:
* `hA`, `hT`: the paired end equalities `A^m_+ + A^m_- = A^s_+ + A^s_-`, `T^m_+ + T^m_- = T^s_+ + T^s_-`;
* `hneut`: in each read the source has an intermediate head `B` with the rows `≥ 1` of the initial head
  and acting as the terminal head on `R_0`;
* the windows: the mate's end heads are those of `K` (`hAp`, `hTp`, `hAm`, `hTm`), and the heads of `K`
  satisfy the reflection `A_- = T_+^*`, `T_- = A_+^*` (`EndHeads.turn`);
conclusion: the hypothesis `hpaired` of `endHeadsOfCell` for the heads `A = A^K_+`, `T = T^K_+`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

/-- **Source neutral head**: a matrix agreeing with the head `A` on the rows `≥ 1` and with the head `T`
on `R_0`. -/
def NeutralRows {w : ℕ} (ρ : Fin (w + 1) → LambdaField)
    (A T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  ∃ B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
    (∀ i : Fin (w + 1), i ≠ 0 → ∀ j, B i j = A i j) ∧ ∀ x, ρ ⬝ᵥ x = 0 → B *ᵥ x = T *ᵥ x

/-- A neutral head makes `π (A - T)|_{R_0}` vanish. -/
theorem inKe_of_sourceNeutral {w : ℕ} {ρ : Fin (w + 1) → LambdaField}
    {A T : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (h : NeutralRows ρ A T) {x : Fin (w + 1) → LambdaField}
    (hx : ρ ⬝ᵥ x = 0) : InKe w ((A - T) *ᵥ x) := by
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨((A - B) *ᵥ x) 0, ?_⟩
  funext i
  have e : (A - T) *ᵥ x = (A - B) *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, hT x hx]
  rw [e]
  by_cases hi : i = 0
  · subst hi; simp [e0]
  · have : ((A - B) *ᵥ x) i = 0 := by
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, hB i hi, sub_self, zero_mul,
        Finset.sum_const_zero]
    simp [this, e0, hi]

theorem paired_of_source_neutral {w : ℕ} {W : LambdaField⟦X⟧}
    (Amp Amm Tmp Tmm Asp Asm Tsp Tsm AK TK AKm TKm :
      Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hA : Amp + Amm = Asp + Asm) (hT : Tmp + Tmm = Tsp + Tsm)
    (hnp : NeutralRows (rhoRow w W) Asp Tsp) (hnm : NeutralRows (rhoRow w W) Asm Tsm)
    (hAp : Amp = AK) (hTp : Tmp = TK) (hAm : Amm = AKm) (hTm : Tmm = TKm)
    (hturnA : AKm = adj (gram w W) TK) (hturnT : TKm = adj (gram w W) AK) :
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → InKe w (((AK - TK) - adj (gram w W) (AK - TK)) *ᵥ x) := by
  intro x hx
  have key : (AK - TK) - adj (gram w W) (AK - TK) =
      (Asp - Tsp) + (Asm - Tsm) := by
    rw [adj_sub]
    have h1 : (AK - TK) + (AKm - TKm) = (Amp + Amm) - (Tmp + Tmm) := by
      rw [hAp, hTp, hAm, hTm]; abel
    rw [hA, hT] at h1
    rw [hturnA, hturnT] at h1
    rw [show (Asp - Tsp) + (Asm - Tsm) = (Asp + Asm) - (Tsp + Tsm) by abel, ← h1]
    abel
  rw [key, Matrix.add_mulVec]
  exact (inKe_of_sourceNeutral hnp hx).add (inKe_of_sourceNeutral hnm hx)

/-- **The paired end equality of the heads of `K`, from the mate, the source and the windows**
(tex l. 587-589), for profiles.  `PF` is the source, `PH` a mate of the same Schur function and span,
`K` the cell with `W_K = boardW K`, `b` the terminal window of the mate.  The paired end equalities
are `hsum_of_profiles'` at the windows `0` and `b`; `hnp`, `hnm` are the intermediate neutral heads of
the source in the two reads; `hAp`, `hTp`, `hAm`, `hTm` are the windows (the mate's end heads in both
reads are those of `K`, in the reflected form `A_- = T_+^*`, `T_- = A_+^*` of `EndHeads.turn`). -/
theorem paired_cell_of_mate_source {n n' k : ℕ} (PF : Profile n) (PH : Profile n') (K : Profile k)
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {w b p : ℕ}
    (hnp : NeutralRows (rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) b b (w + 1)))
    (hnm : NeutralRows (rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0
        (w + 1))
      (Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) b b
        (w + 1)))
    (hAp : Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) 0 0
        (w + 1) = headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries)
    (hTp : Operators.blk (projOp (Prof.span PF) (hm ▸ Prof.properPaddedInverse PH) jtSeries) b b
        (w + 1) = headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)
    (hAm : Operators.blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
        0 0 (w + 1) = adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries))
    (hTm : Operators.blk (projOp (Prof.span PF) (antiT (hm ▸ Prof.properPaddedInverse PH)) jtSeries)
        b b (w + 1) = adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries)) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) -
        adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)) *ᵥ x) := by
  have s0 := (Compensation.hsum_of_profiles' PF PH hm hS hw0 0 (w + 1)).symm
  have sb := (Compensation.hsum_of_profiles' PF PH hm hS hw0 b (w + 1)).symm
  refine paired_of_source_neutral _ _ _ _ _ _ _ _ _ _ (adj (gram w (boardW (Prof.span K)
    (Prof.properPaddedInverse K) jtSeries)) (headT (Prof.span K) w p (Prof.properPaddedInverse K)
      jtSeries)) (adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
        (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries)) s0 sb hnp hnm hAp hTp hAm hTm
    rfl rfl

/-- **The paired end equality of the heads of `K` from the windows, the source and the mate**
(tex l. 586-589), with the window identifications derived (`mateHeads_of_sel`): the mate's board `Lm`
(selection `(CH, IH)`, span `b + w`) and the proper board of `K` (span `p + w`) have equal selections in
the first `w + 1` positions in both readings, with the cuts of `K` at `w + 1`, `p` and of the mate at
`w + 1`; the source has the intermediate neutral heads `hnp`, `hnm`. -/
theorem paired_cell_of_windows {n n' k : ℕ} (PF : Profile n) (PH : Profile n') (K : Profile k)
    (hm : Prof.span PH = Prof.span PF) (hS : PF.schur = PH.schur) (hw0 : 0 < Prof.span PF)
    {w b p : ℕ} (hbm : b + w = Prof.span PF) (hps : p + w = Prof.span K)
    {CH IH : Finset (Fin (Prof.span PF + 1))}
    (hH : IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (hm ▸ Prof.properPaddedInverse PH) CH IH)
    (h0H : (0 : Fin (Prof.span PF + 1)) ∉ CH) (hlastH : Fin.last (Prof.span PF) ∉ IH)
    (c1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (c2 : IsCut (Prof.properPaddedInverse K) p)
    (cM : IsCut (hm ▸ Prof.properPaddedInverse PH) (w + 1))
    (cMT : IsCut (antiT (hm ▸ Prof.properPaddedInverse PH)) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈ CH ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈ Finset.univ.image (Prof.properCol K))
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈ IH ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈ Finset.univ.image (Prof.properRow K))
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈
        IH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈
        (Finset.univ.image (Prof.properRow K)).map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span PF + 1) x ∈
        CH.map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ Prof.span K + 1) x ∈
        (Finset.univ.image (Prof.properCol K)).map Fin.revPerm.toEmbedding)
    (hnp : NeutralRows (rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp (Prof.span PF) (Prof.properPaddedInverse PF) jtSeries) b b (w + 1)))
    (hnm : NeutralRows (rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
      (Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) 0 0
        (w + 1))
      (Operators.blk (projOp (Prof.span PF) (antiT (Prof.properPaddedInverse PF)) jtSeries) b b
        (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
          headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries) -
        adj (gram w (boardW (Prof.span K) (Prof.properPaddedInverse K) jtSeries))
          (headA (Prof.span K) w (Prof.properPaddedInverse K) jtSeries -
            headT (Prof.span K) w p (Prof.properPaddedInverse K) jtSeries)) *ᵥ x) := by
  obtain ⟨hAp, -, hTp, hAm, hTm⟩ := mateHeads_of_sel hps hbm (by omega) hH h0H hlastH
    (Prof.isPaddedInverse_properPaddedInverse K) (Prof.properPadded_zero_notMem K)
    (Prof.properPadded_last_notMem K) c1 c2 cM cMT hCF hIF hCT hIT
  exact paired_cell_of_mate_source PF PH K hm hS hw0 hnp hnm hAp hTp hAm hTm

end SkewRestorationClock.Cell
