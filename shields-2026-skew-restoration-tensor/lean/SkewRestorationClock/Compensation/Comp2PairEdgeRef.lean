/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairEdgeRef.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairEdgePair
import SkewRestorationClock.Compensation.Comp2PairBoardSplitSub

/-!
# `hsrc` from the source heads being the references of the mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`eq:outgoing`): "mate and source share it and the reference pair depends only on the sums of references
and corners".

* `hsrc_of_references`: if the source heads at the indices `j`, `d`, `j + d` are the references of the
  head split of the mate plus corner terms, `P^F_i = A + λ_i^+ E_0` and `T^F_i = B + λ_i^- E_0`, then
  `hsrc` of `edgePairMod_of_common` holds with `c = 0` for every `u` with `ρ(u) = 0`.
* `edgePairMod_of_references`: hence `EdgePairMod` for the board split of the mate.  The two board
  inputs are `edge_pair_common_var` and the identification of the source heads with the references.

`hsrc` is equivalent to `EdgePairMod` once the paired edge value is common to mate and source: the
content is the identification of the source heads with the references of the mate.  The hypothesis of
`hsrc_of_references` asks for the exact corner offsets `λ_i^±` of the mate; at the mates of the `N = 14`
census the source heads equal the references only modulo `K E_0`, with other offsets, while `hsrc` itself
holds there.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem hsrc_of_references {m w M p j d : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M)
    {u : LambdaField⟦X⟧}
    (hu : rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
      coeffVec w u = 0)
    (hP : ∀ i, i = j ∨ i = d ∨ i = j + d →
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) =
        S.A + S.lamP i • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hT : ∀ i, i = j ∨ i = d ∨ i = j + d →
      blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) =
        S.B + S.lamM i • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) :
    ∃ c : LambdaField,
      edgeBlockU (blk (projOp m LF jtSeries) (j * p + d * p) (j * p + d * p) (w + 1))
          (blk (projOp m LF jtSeries) (j * p) (j * p) (w + 1))
          (blk (projOp m LF jtSeries) (d * p) (d * p) (w + 1)) u +
        edgeBlockU (blk (projOp m (antiT LF) jtSeries) (j * p + d * p) (j * p + d * p) (w + 1))
          (blk (projOp m (antiT LF) jtSeries) (j * p) (j * p) (w + 1))
          (blk (projOp m (antiT LF) jtSeries) (d * p) (d * p) (w + 1)) u =
      edgeBlock (S.A + S.lamP (j + d) • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
          (S.A + S.lamP j • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
          (mulMat w (act S.A u)) (mulMat w u) +
        edgeBlock (S.B + S.lamM (j + d) • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
          (S.B + S.lamM j • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
          (mulMat w (act S.B u)) (mulMat w u) +
        c • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) := by
  refine ⟨0, ?_⟩
  have e : (j + d) * p = j * p + d * p := Nat.add_mul j d p
  have h1 := hP (j + d) (Or.inr (Or.inr rfl))
  have h2 := hP j (Or.inl rfl)
  have h3 := hP d (Or.inr (Or.inl rfl))
  have g1 := hT (j + d) (Or.inr (Or.inr rfl))
  have g2 := hT j (Or.inl rfl)
  have g3 := hT d (Or.inr (Or.inl rfl))
  rw [e] at h1 g1
  rw [h1, h2, h3, g1, g2, g3, zero_smul, add_zero]
  unfold edgeBlockU
  rw [act_add, act_add, act_E0_smul_zero _ u hu, act_E0_smul_zero _ u hu, add_zero, add_zero]

/-- **`EdgePairMod` for the board split of the mate**, from `edge_pair_common_var` and the identification
of the source heads with the references of the mate. -/
theorem edgePairMod_of_references {m w M p j d : ℕ}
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
    (hu : rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
      coeffVec w u = 0)
    (S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M)
    (hBp : ∀ i, i = j ∨ i = d ∨ i = j + d →
      S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (hBm : ∀ i, i = j ∨ i = d ∨ i = j + d →
      S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    (hP : ∀ i, i = j ∨ i = d ∨ i = j + d →
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) =
        S.A + S.lamP i • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hT : ∀ i, i = j ∨ i = d ∨ i = j + d →
      blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) =
        S.B + S.lamM i • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries)) :
    EdgePairMod S u j d (j + d) :=
  edgePairMod_of_common hF hH h0F h0H hlastF hlastH hχ hws hs' c1 c2 c3 c4 hD1 S hBp hBm
    (hsrc_of_references S hu hP hT)

end SkewRestorationClock.Compensation
