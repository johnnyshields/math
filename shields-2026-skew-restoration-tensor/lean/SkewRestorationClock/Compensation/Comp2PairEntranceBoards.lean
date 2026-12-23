/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairEntranceBoards.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairEntranceFrom

/-!
# The entrance on the boards of a mate

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge».

`enteringEdgeEntrance_on_boards`: for the board split `S` of a mate, a predecessor `j` with `X_j = 0`, the
driver `d`, and the entering edge `j → j + d`, the entrance `X_{j+d} U_u x = 0` on `R_0` follows from

* `edge_pair_common`: the paired edge value of the mate equals the source's, for every `u` (the Schur
  equality enters only here, through the common paired sum and the motion of each reading `eq:edge`);
* `hsrc`: the source's paired edge value equals the references' value modulo `K E_0`, for every `u ∈ R_0`;
* the vanishing of `X_d` on `R_0` (`lem:free-action`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem enteringEdgeEntrance_on_boards {m w M p j d : ℕ}
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hws : j * p + d * p + (w + 1) ≤ m + 1) (hs' : d * p + (w + 1) ≤ m + 1) (hs1 : 1 ≤ d * p)
    (c1 : Cuts4 LF LH (d * p)) (c2 : Cuts4 LF LH (d * p + (w + 1))) (c3 : Cuts4 LF LH (j * p))
    (c4 : Cuts4 LF LH (j * p + d * p + (w + 1)))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries ((X : LambdaField⟦X⟧) ^ k))
    (S : HeadSplit w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) M)
    (hBp : ∀ i, i = j ∨ i = d ∨ i = j + d →
      S.Bp i = blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1))
    (hBm : ∀ i, i = j ∨ i = d ∨ i = j + d →
      S.Bm i = blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    (hsrc : ∀ u : LambdaField⟦X⟧,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ coeffVec w u = 0 →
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
        c • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hXj : S.X j = 0)
    (hXd : ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ v = 0 →
        S.X d *ᵥ v = 0) :
    EnteringEdgeEntrance S (j + d) := by
  refine enteringEdgeEntrance_of_pair S j d (j + d) hXj hXd ?_
  intro u hu
  obtain ⟨c, hc⟩ := hsrc u hu
  refine ⟨c, ?_⟩
  have hcom := edge_pair_common (a := j * p) (s := d * p) hF hH h0F h0H hlastF hlastH hχ hws hs' hs1
    c1 c2 c3 c4 hvar u
  have e : (j + d) * p = j * p + d * p := Nat.add_mul j d p
  rw [hBp (j + d) (Or.inr (Or.inr rfl)), hBp j (Or.inl rfl), hBp d (Or.inr (Or.inl rfl)),
    hBm (j + d) (Or.inr (Or.inr rfl)), hBm j (Or.inl rfl), hBm d (Or.inr (Or.inl rfl)), e]
  exact hcom.trans hc

end SkewRestorationClock.Compensation
