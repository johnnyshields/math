/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2PairHXd

/-!
# Two native heads of a board differ by a multiple of `E_0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`): "The two native choices have different corners and differ only in this matrix unit in
the two-sided normalization", and «The end inclusions for ribbon outers» (`eq:head-split`): "Any included
head whose reflection is included differs from its reference by a multiple of `E_0`".

* `native_heads_differ_E0`: two heads `a`, `b` of a board `LH` with the four cuts, each with the first-row
  stop forms (the plus block at the head and the minus block at the mirror first-row-only against the initial
  blocks), have `P_a - P_b = c E_0`.  It is `ref_congruence` with the star duality of the blocks
  (`star_blocks`).  The heads need not have the same corner: a spanning head (corner `1/chi`) and a
  nonspanning head differ by `c E_0` with `c` the difference of the corners divided by `W(0)`.
* `hXd_of_native_head`: if the head `1` has the stop forms (a head with a nonzero corner, by
  `stopFormsB_of_nprInd`), then `(P_1 - P_{s_0}) v = 0` on `R_0`, the `hXd` field of `RunStructural`.

The literal statement for the local padded inverses `Z_0`, `Z_1` of the two neutral flag sets is false: at the
base `(b, 1, 0, {2}, {0})`, `p = 3`, `w = 2`, the blocks `Z_0 M_H`, `Z_1 M_H` are idempotents of rank `2` and `1`
and differ by a rank-one matrix supported on rows `0, 1` and columns `1, 2`, not by a matrix unit
(`scripts/k_neutral_diff.py`).  What holds is the congruence for the heads of one board in its actual gauge.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon

theorem native_heads_differ_E0 {m w M p a b : ℕ} (hmM : m = M * p + w) (ha : a < M) (hb : b < M)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    (ca : IsCut LH (a * p) ∧ IsCut LH (a * p + (w + 1)) ∧ IsCut (antiT LH) ((M - a) * p) ∧
      IsCut (antiT LH) ((M - a) * p + (w + 1)))
    (cb : IsCut LH (b * p) ∧ IsCut LH (b * p + (w + 1)) ∧ IsCut (antiT LH) ((M - b) * p) ∧
      IsCut (antiT LH) ((M - b) * p + (w + 1)))
    (fa : StopFormsB m M p w LH a) (fb : StopFormsB m M p w LH b) :
    ∃ c : LambdaField, pB m LH (a * p) w - pB m LH (b * p) w = c • E0 w (bW m LH) := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (bW m LH) ≠ 0 := by
    rw [bW, map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hmwa : ∀ j, j < M → j * p + (w + 1) + (M - j) * p = m + 1 := fun j hj => by
    have : (M - j) * p + j * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
    omega
  have hcutsA : IsCut LH (a * p) ∧ IsCut LH (a * p + (w + 1)) := ⟨ca.1, ca.2.1⟩
  have sa := star_blocks (hmwa a ha) hH h0H hlastH ca.1 ca.2.1 ca.2.2.1 ca.2.2.2
  have sb := star_blocks (hmwa b hb) hH h0H hlastH cb.1 cb.2.1 cb.2.2.1 cb.2.2.2
  obtain ⟨⟨ra, hra⟩, ⟨ra', hra'⟩⟩ := fa
  obtain ⟨⟨rb, hrb⟩, ⟨rb', hrb'⟩⟩ := fb
  obtain ⟨c, hc⟩ := ref_congruence hW (pB m LH (a * p) w) (pB m LH (b * p) w) (pB m LH 0 w)
    ra rb ra' rb' (pB m (antiT LH) 0 w) hra hrb
    (by rw [← sa]; exact hra') (by rw [← sb]; exact hrb')
  exact ⟨c, hc⟩

theorem hXd_of_native_head {m w M p s₀ : ℕ} (hmM : m = M * p + w) (h1 : 1 < M) (hs1 : 1 ≤ s₀) (hs : s₀ < M)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    (c1 : Cuts2 m M p w LH 1) (cs : Cuts2 m M p w LH s₀)
    (f1 : StopFormsB m M p w LH 1) (fs : StopFormsB m M p w LH s₀) :
    ∀ v : Fin (w + 1) → LambdaField, rhoRow w (bW m LH) ⬝ᵥ v = 0 →
      (pB m LH (1 * p) w - pB m LH (s₀ * p) w) *ᵥ v = 0 := by
  obtain ⟨c, hc⟩ := native_heads_differ_E0 hmM h1 hs hH h0H hlastH
    ⟨c1.1, c1.2.1,
      (cuts4_of_cuts2 hmM (show M - 1 < M by omega) (cuts2_mirror (by omega) c1)).2.2.1,
      (cuts4_of_cuts2 hmM (show M - 1 < M by omega) (cuts2_mirror (by omega) c1)).2.2.2⟩
    ⟨cs.1, cs.2.1,
      (cuts4_of_cuts2 hmM (show M - s₀ < M by omega) (cuts2_mirror hs.le cs)).2.2.1,
      (cuts4_of_cuts2 hmM (show M - s₀ < M by omega) (cuts2_mirror hs.le cs)).2.2.2⟩ f1 fs
  intro v hv
  have hEv : E0 w (bW m LH) *ᵥ v = 0 := by rw [E0_mulVec, rhoLin_apply, hv, zero_smul]
  rw [hc, Matrix.smul_mulVec, hEv, smul_zero]

end SkewRestorationClock.Compensation
