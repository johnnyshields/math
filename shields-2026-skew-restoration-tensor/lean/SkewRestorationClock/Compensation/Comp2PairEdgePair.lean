/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairEdgePair.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairBoardSplit
import SkewRestorationClock.Operators.HeadsEdgePair
import SkewRestorationClock.Compensation.Comp2Outgoing

/-!
# The paired edge value on the boards of a mate: `EdgePairMod` from the source's reference value

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:outgoing`) and «The end inclusions for ribbon outers» (`eq:transverse`): "the paired value is common
to the boards".

`edgePairMod_of_common`: for the head split `S` of the boards of a mate (the heads of `S` at the indices
`j`, `d`, `j + d` are the actual principal blocks), `EdgePairMod S u j d (j + d)` follows from
`edge_pair_common_var` (the paired edge value of the mate equals that of the source) and the transfer
`hsrc`: the paired edge value of the source equals the paired edge value of the references `A + λ E_0`,
`B + λ E_0` modulo `K E_0`.  `hsrc` is the one hypothesis not proved in the tree: it identifies the actual
source heads, which are reference heads plus first-row terms, with the references inside the nonlinear
edge block.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem edgePairMod_of_common {m w M p j d : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : j * p + d * p + (w + 1) ≤ m + 1) (hs' : d * p + (w + 1) ≤ m + 1)
    (c1 : Cuts4 LF LH (d * p)) (c2 : Cuts4 LF LH (d * p + (w + 1))) (c3 : Cuts4 LF LH (j * p))
    (c4 : Cuts4 LF LH (j * p + d * p + (w + 1)))
    {D1 : DerL} {u : LambdaField⟦X⟧}
    (hD1 : IsVariation D1 m jtSeries ((X : LambdaField⟦X⟧) ^ (d * p) * u))
    (S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M)
    (hBp : ∀ i, i = j ∨ i = d ∨ i = j + d →
      S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (hBm : ∀ i, i = j ∨ i = d ∨ i = j + d →
      S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    (hsrc : ∃ c : LambdaField,
      edgeBlockU (blk (projOp m LF jtSeries) (j * p + d * p) (j * p + d * p) (w + 1))
          (blk (projOp m LF jtSeries) (j * p) (j * p) (w + 1))
          (blk (projOp m LF jtSeries) (d * p) (d * p) (w + 1)) u +
        edgeBlockU (blk (projOp m (antiT LF) jtSeries) (j * p + d * p) (j * p + d * p) (w + 1))
          (blk (projOp m (antiT LF) jtSeries) (j * p) (j * p) (w + 1))
          (blk (projOp m (antiT LF) jtSeries) (d * p) (d * p) (w + 1)) u =
      edgeBlock (S.A + S.lamP (j + d) • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) (S.A + S.lamP j • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) (mulMat w (act S.A u))
          (mulMat w u) +
        edgeBlock (S.B + S.lamM (j + d) • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) (S.B + S.lamM j • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
          (mulMat w (act S.B u)) (mulMat w u) + c • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) :
    EdgePairMod S u j d (j + d) := by
  obtain ⟨c, hc⟩ := hsrc
  refine ⟨c, ?_⟩
  have hcom := edge_pair_common_var (a := j * p) (s := d * p) hF hH h0F h0H hlastF hlastH hχ hws hs'
    c1 c2 c3 c4 hD1
  have e : (j + d) * p = j * p + d * p := Nat.add_mul j d p
  rw [hBp (j + d) (Or.inr (Or.inr rfl)), hBp j (Or.inl rfl), hBp d (Or.inr (Or.inl rfl)),
    hBm (j + d) (Or.inr (Or.inr rfl)), hBm j (Or.inl rfl), hBm d (Or.inr (Or.inl rfl)), e]
  exact hcom.trans hc

end SkewRestorationClock.Compensation
