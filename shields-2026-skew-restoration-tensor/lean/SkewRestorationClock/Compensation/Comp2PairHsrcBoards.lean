/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2PairHsrcBoards.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2PairHsrc
import SkewRestorationClock.Operators.HeadsPairSum

/-!
# `hsrc` and the entrance on the boards of a mate, from the source heads being references

Formalizes `shields-2026-skew-restoration-clock.tex`, «Transport of the last column» and «The entering
edge».

* `ref_congruence`: if two plus heads differ from the same initial block in the first row only, and the
  star duals (their adjoints) also differ from the same initial minus block in the first row only, then
  the two heads differ by a multiple of `E_0` (`firstRow_adj_E0`).  Applied to the source head and the
  mate head at the reference index, with equal initial blocks, it gives that the source reference equals
  the mate reference modulo `K E_0`.
* `enteringEdgeEntrance_on_boards_of_refs`: the entrance on the boards of a mate from the Schur equality
  (the paired sums at the entering edge agree, and `edge_pair_common`), the source heads being the
  references of the mate modulo `K E_0` at the three heads of the edge, `X_j = 0` at the predecessor and
  `X_d` vanishing on `R_0`.  The `hsrc` hypothesis of `enteringEdgeEntrance_on_boards` is proved from
  these (`hsrc_of_source_references`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem ref_congruence {K : Type*} [Field K] {w : ℕ} {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (Pf Ph Ap : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (rf rh rf' rh' : Fin (w + 1) → K)
    (Am : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hPf : Pf - Ap = Matrix.vecMulVec (e0 w) rf) (hPh : Ph - Ap = Matrix.vecMulVec (e0 w) rh)
    (hTf : adj (gram w W) Pf - Am = Matrix.vecMulVec (e0 w) rf')
    (hTh : adj (gram w W) Ph - Am = Matrix.vecMulVec (e0 w) rh') :
    ∃ c : K, Pf - Ph = c • E0 w W := by
  have hφ : Pf - Ph = Matrix.vecMulVec (e0 w) (rf - rh) := by
    have : Pf - Ph = (Pf - Ap) - (Ph - Ap) := by abel
    rw [this, hPf, hPh]; ext i j; simp [Matrix.vecMulVec_apply, mul_sub]
  have hψ : adj (gram w W) (Matrix.vecMulVec (e0 w) (rf - rh)) =
      Matrix.vecMulVec (e0 w) (rf' - rh') := by
    rw [← hφ, adj_sub]
    have : adj (gram w W) Pf - adj (gram w W) Ph =
        (adj (gram w W) Pf - Am) - (adj (gram w W) Ph - Am) := by abel
    rw [this, hTf, hTh]; ext i j; simp [Matrix.vecMulVec_apply, mul_sub]
  obtain ⟨c, hc⟩ := firstRow_adj_E0 hW _ _ hψ
  exact ⟨c, by rw [hφ, hc]⟩

theorem enteringEdgeEntrance_on_boards_of_refs {m w M p j d : ℕ}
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
    (hsum : ∀ i, i = j ∨ i = j + d →
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) +
          blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) =
        blk (projOp m LH jtSeries) (i * p) (i * p) (w + 1) +
          blk (projOp m (antiT LH) jtSeries) (i * p) (i * p) (w + 1))
    (hFp : ∀ i, i = j ∨ i = d ∨ i = j + d → ∃ ν : LambdaField,
      blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1) =
        S.A + ν • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hFm : ∀ i, i = j ∨ i = d ∨ i = j + d → ∃ ν : LambdaField,
      blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1) =
        S.B + ν • E0 w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hXj : S.X j = 0)
    (hXd : ∀ v : Fin (w + 1) → LambdaField,
      rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ v = 0 →
        S.X d *ᵥ v = 0) :
    EnteringEdgeEntrance S (j + d) := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have e : (j + d) * p = j * p + d * p := Nat.add_mul j d p
  refine enteringEdgeEntrance_on_boards hF hH h0F h0H hlastF hlastH hχ hws hs' hs1 c1 c2 c3 c4 hvar
    S hBp hBm ?_ hXj hXd
  intro u hu
  refine ⟨0, ?_⟩
  have key := hsrc_of_source_references hW S hu j d (j + d)
    (fun i => blk (projOp m LF jtSeries) (i * p) (i * p) (w + 1))
    (fun i => blk (projOp m (antiT LF) jtSeries) (i * p) (i * p) (w + 1))
    (fun i hi => hFp i (by tauto)) (fun i hi => hFm i (by tauto))
    (fun i hi => by
      rw [hsum i (by tauto), hBp i (by tauto), hBm i (by tauto)])
  simp only [e] at key
  rw [key, zero_smul, add_zero]

end SkewRestorationClock.Compensation
