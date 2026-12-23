/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairRunEdge.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairSrcRefJ
import SkewRestorationClock.Compensation.Comp2PairEdgeRef
import SkewRestorationClock.Operators.HeadsEdgePair
import SkewRestorationClock.Domino.OrderedMotion2

/-!
# `EdgePairMod` at an edge of the run, on the actual boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column» (`eq:outgoing`).

`edgePair_on_boards`: for the head split `S` of a mate, at the edge `l → l + 1` with the driver head `1`
(all three heads in the reflection-closed set `J`), `EdgePairMod S u l 1 (l + 1)` holds for every `u ∈ R_0`
given that the source heads are references of the mate modulo `K E_0` (`source_refs_of_initial_J`) and that
the paired sums of source and mate agree at `l` and `l + 1`.  The paired edge value of the mate equals the
source's by `edge_pair_common` (the Schur equality); the variation of `z^p u` exists on `Frac Λ`
(`exists_variation_series`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem edgePair_on_boards {m w M p l : ℕ} (hmM : m = M * p + w) (hp : 1 ≤ p) (hwp : w < p)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hl1 : 1 ≤ l) (hl2 : l + 1 < M)
    (cutsF : ∀ i, i = 1 ∨ i = l ∨ i = l + 1 →
      IsCut LF (i * p) ∧ IsCut LF (i * p + (w + 1)) ∧
        IsCut (antiT LF) (i * p) ∧ IsCut (antiT LF) (i * p + (w + 1)))
    (cutsH : ∀ i, i = 1 ∨ i = l ∨ i = l + 1 →
      IsCut LH (i * p) ∧ IsCut LH (i * p + (w + 1)) ∧
        IsCut (antiT LH) (i * p) ∧ IsCut (antiT LH) (i * p + (w + 1)))
    (S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M)
    (hSBp : ∀ i, i = 1 ∨ i = l ∨ i = l + 1 →
      S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (hSBm : ∀ i, i = 1 ∨ i = l ∨ i = l + 1 →
      S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    (hrefP : ∀ i, i = 1 ∨ i = l ∨ i = l + 1 → ∃ ν : LambdaField,
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) =
        S.A + ν • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hrefM : ∀ i, i = 1 ∨ i = l ∨ i = l + 1 → ∃ ν : LambdaField,
      blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) =
        S.B + ν • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hpsum : ∀ i, i = l ∨ i = l + 1 →
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) +
          blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) =
        blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) +
          blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    {u : LambdaField⟦X⟧}
    (hu : rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
      coeffVec w u = 0) :
    EdgePairMod S u l 1 (l + 1) := by
  have hbound : (l + 2) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
  have e2 : (l + 2) * p = l * p + p + p := by ring
  have e1 : (l + 1) * p = l * p + 1 * p := Nat.add_mul l 1 p
  have hws : l * p + 1 * p + (w + 1) ≤ m + 1 := by omega
  have hs' : 1 * p + (w + 1) ≤ m + 1 := by omega
  have c4F := cutsF (l + 1) (Or.inr (Or.inr rfl))
  have c4H := cutsH (l + 1) (Or.inr (Or.inr rfl))
  have e3 : (l + 1) * p + (w + 1) = l * p + 1 * p + (w + 1) := by rw [e1]
  rw [e3] at c4F c4H
  have c1F := cutsF 1 (Or.inl rfl)
  have c1H := cutsH 1 (Or.inl rfl)
  have c3F := cutsF l (Or.inr (Or.inl rfl))
  have c3H := cutsH l (Or.inr (Or.inl rfl))
  have hpz : constantCoeff ((X : LambdaField⟦X⟧) ^ (1 * p) * u) = 0 := by
    rw [map_mul, map_pow, constantCoeff_X, zero_pow (by omega), zero_mul]
  obtain ⟨D1, hD1⟩ := Domino.exists_variation_series m ((X : LambdaField⟦X⟧) ^ (1 * p) * u) hpz
  refine edgePairMod_of_common hF hH h0F h0H hlastF hlastH hχ hws hs'
    ⟨c1F.1, c1F.2.2.1, c1H.1, c1H.2.2.1⟩ ⟨c1F.2.1, c1F.2.2.2, c1H.2.1, c1H.2.2.2⟩
    ⟨c3F.1, c3F.2.2.1, c3H.1, c3H.2.2.1⟩ ⟨c4F.2.1, c4F.2.2.2, c4H.2.1, c4H.2.2.2⟩ hD1 S (fun i hi => hSBp i (by tauto)) (fun i hi => hSBm i (by tauto)) ?_
  obtain ⟨c, hc⟩ : ∃ c : LambdaField, c = 0 := ⟨0, rfl⟩
  refine ⟨c, ?_⟩
  have hs := hsrc_of_source_references
    (hW := by
      have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
        rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
      obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
      have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
        rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
      rw [map_mul, map_mul, constantCoeff_jtSeries]
      exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU')
    S hu l 1 (l + 1)
    (fun i => blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1))
    (fun i => blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1))
    (fun i hi => hrefP i (by tauto)) (fun i hi => hrefM i (by tauto))
    (fun i hi => by
      change blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) +
        blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) = _
      rw [hpsum i (by tauto), hSBp i (by tauto), hSBm i (by tauto)])
  simp only [e1] at hs
  rw [hc, zero_smul, add_zero]
  exact hs

end SkewRestorationClock.Compensation
