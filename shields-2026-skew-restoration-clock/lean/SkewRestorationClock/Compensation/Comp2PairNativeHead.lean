/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairNativeE0
import SkewRestorationClock.Compensation.Comp2PairRunStart

/-!
# A head with a neutral list is the neutral projection in the actual gauge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair» ("These
literal flags determine its padded inverse and, with the given gauges, its projection").

* `pB_eq_twoSided_of_selection`: a head of a board with the two cuts whose window selection is `(C₀, I₀)` has
  the projection block `M_{1/U} Z₀ M_{H U}` for every padded inverse `Z₀` of `M_H` with the selection
  `(C₀, I₀)` (uniqueness of the padded inverse of the window, `isPaddedInverse_blk`).
* `refNativeRho_of_board_head`: if a board head `b` has the selection of the neutral list `(0,0)` (so that
  `P_b = N`, the local neutral projection in the actual gauge) and `b` and the reference head `s₀` have the
  stop forms, then `RefNativeRho` holds: `P_{s₀} v = N v` on `R_0`.

What remains of `RefNativeRho` is the existence of a board head `b` with the `(0,0)` selection that has the stop
forms (the heads of the board are native of one of the two neutral lists, `FreeHeadIsNative`; a board
whose every native head has the list `(1,1)` does not realize it).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows

theorem pB_eq_twoSided_of_selection {m w a : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (hw : a + (w + 1) ≤ m + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1)))
    {C₀ I₀ : Finset (Fin (w + 1))} {Z₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hZ : IsPaddedInverse (mulMat w jtSeries) Z₀ C₀ I₀)
    (hC : (Finset.univ.filter fun j => winEmb a w hw j ∈ C) = C₀)
    (hI : (Finset.univ.filter fun j => winEmb a w hw j ∈ I) = I₀) :
    pB m L a w = mulMat w (unitU m L jtSeries)⁻¹ * Z₀ * mulMat w (jtSeries * unitU m L jtSeries) := by
  have hb := isPaddedInverse_blk hL hw c1 c2
  rw [hC, hI] at hb
  have e : blk L a a (w + 1) = Z₀ := hb.unique hZ
  unfold pB projOp
  rw [blk_projOpOf L jtSeries (unitU m L jtSeries) hw c1 c2, e]

theorem refNativeRho_of_board_head {m w M p b s₀ : ℕ} (hmM : m = M * p + w) (hb1 : 1 ≤ b)
    (hbM : b < M) (hs1 : 1 ≤ s₀) (hs : s₀ < M)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    (cb : Cuts2 m M p w LH b) (cs : Cuts2 m M p w LH s₀)
    (fb : StopFormsB m M p w LH b) (fs : StopFormsB m M p w LH s₀)
    (N : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (hN : N = pB m LH (b * p) w) :
    RefNativeRho m w p s₀ LH N := by
  obtain ⟨c, hc⟩ := native_heads_differ_E0 hmM hs hbM hH h0H hlastH
    ⟨cs.1, cs.2.1,
      (cuts4_of_cuts2 hmM (show M - s₀ < M by omega) (cuts2_mirror hs.le cs)).2.2.1,
      (cuts4_of_cuts2 hmM (show M - s₀ < M by omega) (cuts2_mirror hs.le cs)).2.2.2⟩
    ⟨cb.1, cb.2.1,
      (cuts4_of_cuts2 hmM (show M - b < M by omega) (cuts2_mirror hbM.le cb)).2.2.1,
      (cuts4_of_cuts2 hmM (show M - b < M by omega) (cuts2_mirror hbM.le cb)).2.2.2⟩ fs fb
  intro v hv
  have hEv : E0 w (bW m LH) *ᵥ v = 0 := by rw [E0_mulVec, rhoLin_apply, hv, zero_smul]
  rw [hN, ← sub_eq_zero, ← Matrix.sub_mulVec, hc, Matrix.smul_mulVec, hEv, smul_zero]

end SkewRestorationClock.Compensation
