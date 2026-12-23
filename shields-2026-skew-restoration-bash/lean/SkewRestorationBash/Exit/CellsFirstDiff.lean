/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstHeadResidue

/-!
# The first-grid difference of the two source reads on the tangent is the zero-reference column

If the head windows `Q_F`, `Q_{rF}` of the two directed reads at a first grid that starts a cell are
calibrated to the native zero references `N.zeroModel`, `O.zeroModel`, then on every tangent
`t_d = e_d - ρ_d e_w` their difference equals `(N.zeroModel - O.zeroModel) t_d`, up to entries of
strictly decaying valuation: the common start and the rank-one gap annihilate `t_d`.

The paper states this as an equality ("the difference of the two first head response columns is
precisely \(D_0 t_d\) in each parent"); that equality is the statement on the residue field at
\(\chi=\infty\).  A first-start window carries a pole term, so the exact windows differ from the
reference by entries of valuation below one, and that weaker form is what is proved and consumed: in
`cells_entering_exact` the exact part of the entering equation lies in the field omitting the selected
raw, where valuation below one forces zero.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField)

theorem first_diff_zero_ref {w S : ℕ} (N O : H8NativeRead w) (T : PowerSeries CohField)
    (h0 : PowerSeries.coeff 0 T = 1)
    (hρ : ∀ d : Fin (w + 1), centralInfinity S (PowerSeries.coeff (w - d.val) T) ≤ 1)
    (QF QFr : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hF : FirstGridHeadCalibration S 1 QF N.zeroModel (h8CommonStart N O T) (h8CommonGap w T))
    (hFr : FirstGridHeadCalibration S 1 QFr O.zeroModel (h8CommonStart O N T) (h8CommonGap w T))
    (d : ℕ) (hd : d < w + 1) (i : Fin (w + 1)) :
    centralInfinity S ((((N.zeroModel - O.zeroModel) - (QF - QFr)) *ᵥ
      tdVec w d hd (gapRow w T)) i) < 1 := by
  have hmodel : ∀ (A B : H8NativeRead w),
      FirstGridHeadCalibration S 1 (A.zeroModel + h8CommonStart A B T) A.zeroModel
        (h8CommonStart A B T) (h8CommonGap w T) := by
    intro A B
    refine ⟨0, (centralOtherRaws S).zero_mem, fun i j => ?_⟩
    simp
  have := two_start_defect_lt_one (centralInfinity S) rfl N O T T h0 (fun _ _ => rfl) hρ
    (N.zeroModel + h8CommonStart N O T) (O.zeroModel + h8CommonStart O N T) QF QFr
    (hmodel N O) (hmodel O N) hF hFr d hd i
  have hswap : h8CommonStart O N T = h8CommonStart N O T := by
    unfold h8CommonStart
    rw [add_comm (O.zeroModel *ᵥ _) (N.zeroModel *ᵥ _)]
  rw [hswap] at this
  have e : ((N.zeroModel + h8CommonStart N O T) - (O.zeroModel + h8CommonStart N O T)) -
      (QF - QFr) = (N.zeroModel - O.zeroModel) - (QF - QFr) := by abel
  rw [e] at this
  exact this

end SkewRestorationBash
