/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryOneTailLiveOccurrence
import SkewRestorationBash.OrdinaryBalancedSecondPole
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSingleTensorZ

/-!
# A window with a connected full-span word list is a connected pole at its own root

`rs:terminal-high-blocks`, second pole.  An actual two-cut window whose corner is the pole
\(-1/(h_w-\alpha)\) of the selected root \(\alpha\), and whose closed words are those of a
connected board \(W\) of span \(w\), is a connected marked pole of \(W\) at \(\alpha\): the
observation at \(\alpha\) cannot be regular, because a regular head has a corner different from
that value.  The statement has no chart, no tails and no marked inner; it applies at any root,
in particular at the root of a spanning zero board.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section SecondPole

variable {w : ℕ}
local notation "Seat" => Fin (w + 1)
local notation "Low" => markedCapLowerField w
local notation "CMat" => Matrix Seat Seat CohField
local notation "inc" => positiveRawEmbedding

-- TODO-COPIED: `one_tail_regular_not_live_corner` (private in `OrdinaryOneTailOriginal`).
private theorem sp_regular_not_live_corner {α : Low} {Q : CMat} (hw : 0 < w)
    (h : HasClearedLiveMatrix (noTailTopEval w) α Q 0) :
    Q 0 (Fin.last w) ≠ -(noTailTopEval w (X - C α))⁻¹ := by
  intro hc
  let e := noTailTopEval w
  let δ : Low[X] := X - C α
  have he : Function.Injective e :=
    positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hδ : e δ ≠ 0 := (map_ne_zero_iff e he).mpr (Polynomial.X_sub_C_ne_zero α)
  obtain ⟨N, d, hd, hN, hρ⟩ := h
  have hP := congrArg (fun X : CMat => X 0 (Fin.last w)) hN
  change e (N 0 (Fin.last w)) = e d * (e δ * Q 0 (Fin.last w)) at hP
  change Q 0 (Fin.last w) = -(e δ)⁻¹ at hc
  have hn : N 0 (Fin.last w) = -d := by
    apply he
    rw [hP, hc, mul_neg, mul_inv_cancel₀ hδ, mul_neg, mul_one, map_neg]
  have hr := congrArg (fun X : Matrix Seat Seat Low => X 0 (Fin.last w)) hρ
  change (N 0 (Fin.last w)).eval α = d.eval α * 0 at hr
  rw [hn, eval_neg, mul_zero, neg_eq_zero] at hr
  exact hd hr

/-- **A window with the corner pole and the words of a connected full-span board is a connected
marked pole of that board.**  The root `α` is arbitrary: nothing ties it to a mark or to the
other reading. -/
theorem actual_window_second_pole {N M p : ℕ} (D : NoTailRead N)
    (hD : IsConnectedSkew D.diagram) (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p)
    (cuts : OrdinaryRibbonGridCuts D.diagram M p w) {j : ℕ} (hj : 0 < j) (hjM : j < M)
    (A : OneTailActualCap D.diagram w) (α : Low) (hJ : j * p + (w + 1) ≤ N + 1)
    (hTop : oneTailBand D p w j 0 (Fin.last w) = -(noTailTopEval w (X - C α))⁻¹)
    {W : Diagram} (hW : IsConnectedSkew W) (hWw : span W = w)
    (hWord : ∀ k : ℕ, k ≤ w → Xw D.diagram ((j * p + k : ℕ) : ℤ) = Xw W k ∧
      Yw D.diagram ((j * p + k : ℕ) : ℤ) = Yw W k) :
    ∃ P : Matrix Seat Seat PhysicalCoframeField, P.map inc = oneTailBand D p w j ∧
      Nonempty (ConnectedMarkedPole (w := w) (profileBetaDiagram (cellProfile W).2)
        (liveCapGaugeResidue α A.lowerInverse A.no_zero) α P) := by
  obtain ⟨P, hP, obs, hRange⟩ :=
    ordinary_second_pole_actual_window_with_incidence D hN hw hp cuts hj hjM A α hJ
  refine ⟨P, hP, ?_⟩
  cases obs with
  | regular hReg _ => exact (sp_regular_not_live_corner hw hReg hTop).elim
  | occupied r l _ hLive _ hOne hCorner border =>
    have hInc : OccupiedWindowIncidence D hJ border := fun x =>
      ⟨(Set.ext_iff.mp hRange.1 x).symm, (Set.ext_iff.mp hRange.2 x).symm⟩
    have hTop' : D.Q (strideWindow hJ 0) (strideWindow hJ (Fin.last w)) =
        -(noTailTopEval w (X - C α))⁻¹ := by
      have he : oneTailBand D p w j = D.Q.submatrix (strideWindow hJ) (strideWindow hJ) :=
        dite_eq_left hJ
      have := congrArg (fun M : CMat => M 0 (Fin.last w)) he
      simpa using this.symm.trans hTop
    exact ordinary_one_tail_source_pole_of_compiled_words D hD hw (Nat.mul_pos hj (by omega)) hJ
      (cuts.1 j hj hjM.le) (by simpa only [Nat.add_assoc] using cuts.2 j hjM) border hInc hTop'
      hW hWw hWord

end SecondPole

end SkewRestorationBash
