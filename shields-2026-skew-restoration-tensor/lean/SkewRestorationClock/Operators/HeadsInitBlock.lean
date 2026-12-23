/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsInitBlock.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.TiedMiddleSource
import SkewRestorationClock.Operators.HeadsSwap
import SkewRestorationClock.Windows.BordersLocality

/-!
# The initial projection blocks of two boards with the same first window

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:transverse`): the mate has the ends of the strip.

Two padded inverses of the same heat with cuts at `w + 1` and the same selection in the first window
`[0, w]` have the same principal projection block at the window `0`: the block of `L` is the padded
inverse of the window (`isPaddedInverse_blk`), and the unit `U` of the whole board agrees with that
of the
window through degree `w` (`unitU_blk_agree`, `blk_projOpOf_local`).  Hence the initial block of the
mate
is that of the source when the two first windows have the same selection, which is what `LowEnds`
states.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix PowerSeries SkewRestorationClock.Ribbon

/-- **Equal first-window selections give equal initial projection blocks.** -/
theorem blk_projOp_zero_eq_of_winSel {m w : ℕ}
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (h₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (h₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (h0₁ : (0 : Fin (m + 1)) ∉ C₁) (h0₂ : (0 : Fin (m + 1)) ∉ C₂)
    (hw : 0 + (w + 1) ≤ m + 1) (hc₁ : IsCut L₁ (0 + (w + 1))) (hc₂ : IsCut L₂ (0 + (w + 1)))
    (hC : winSel 0 w hw C₁ = winSel 0 w hw C₂) (hI : winSel 0 w hw I₁ = winSel 0 w hw I₂) :
    blk (projOp m L₁ jtSeries) 0 0 (w + 1) = blk (projOp m L₂ jtSeries) 0 0 (w + 1) := by
  have c0 : ∀ L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField, IsCut L 0 :=
    fun _ _ _ hk _ => absurd hk (Nat.not_lt_zero _)
  have hb₁ := isPaddedInverse_blk h₁ hw (c0 L₁) hc₁
  have hb₂ := isPaddedInverse_blk h₂ hw (c0 L₂) hc₂
  have hb₂' : IsPaddedInverse (mulMat w jtSeries) (blk L₂ 0 0 (w + 1)) (winSel 0 w hw C₁)
      (winSel 0 w hw I₁) := by
    rw [hC, hI]; exact hb₂
  have hbl : blk L₁ 0 0 (w + 1) = blk L₂ 0 0 (w + 1) := hb₁.unique hb₂'
  have hU₁ : constantCoeff (unitU m L₁ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (h₁.row_eq_zero 0 h0₁)]; exact one_ne_zero
  have hU₂ : constantCoeff (unitU m L₂ jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (h₂.row_eq_zero 0 h0₂)]; exact one_ne_zero
  have a₁ := unitU_blk_agree (H := jtSeries) L₁ (w := w) (by omega) (by simpa using hc₁)
  have a₂ := unitU_blk_agree (H := jtSeries) L₂ (w := w) (by omega) (by simpa using hc₂)
  unfold projOp
  rw [blk_projOpOf_local L₁ jtSeries (unitU m L₁ jtSeries) hw (c0 L₁) hc₁ _ a₁ hU₁,
    blk_projOpOf_local L₂ jtSeries (unitU m L₂ jtSeries) hw (c0 L₂) hc₂ _ a₂ hU₂, hbl]

/-- **The first-window selection from agreement of the positions below `w + 1`.** -/
theorem winSel_zero_eq_of_posSet {m m' w : ℕ} (hw : 0 + (w + 1) ≤ m + 1)
    (hw' : 0 + (w + 1) ≤ m' + 1) (C : Finset (Fin (m + 1))) (C' : Finset (Fin (m' + 1)))
    (h : ∀ c < w + 1, c ∈ SkewRestorationClock.Windows.posSet C ↔
      c ∈ SkewRestorationClock.Windows.posSet C') :
    winSel 0 w hw C = winSel 0 w hw' C' := by
  ext j
  have := h j.1 j.2
  simp only [winSel, winEmb, SkewRestorationClock.Windows.posSet, Set.mem_ofPred_eq] at this ⊢
  constructor
  · intro hj
    obtain ⟨hh, hh'⟩ := this.1 ⟨by omega, by simpa using hj⟩
    simpa using hh'
  · intro hj
    obtain ⟨hh, hh'⟩ := this.2 ⟨by omega, by simpa using hj⟩
    simpa using hh'

/-- **Equal positions below `w + 1` in the two first windows give equal initial projection blocks.**
-/
theorem blk_projOp_zero_eq_of_posSet {m w : ℕ}
    {L₁ L₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C₁ I₁ C₂ I₂ : Finset (Fin (m + 1))}
    (h₁ : IsPaddedInverse (mulMat m jtSeries) L₁ C₁ I₁)
    (h₂ : IsPaddedInverse (mulMat m jtSeries) L₂ C₂ I₂)
    (h0₁ : (0 : Fin (m + 1)) ∉ C₁) (h0₂ : (0 : Fin (m + 1)) ∉ C₂)
    (hw : 0 + (w + 1) ≤ m + 1) (hc₁ : IsCut L₁ (0 + (w + 1))) (hc₂ : IsCut L₂ (0 + (w + 1)))
    (hC : ∀ c < w + 1, c ∈ SkewRestorationClock.Windows.posSet C₁ ↔
      c ∈ SkewRestorationClock.Windows.posSet C₂)
    (hI : ∀ c < w + 1, c ∈ SkewRestorationClock.Windows.posSet I₁ ↔
      c ∈ SkewRestorationClock.Windows.posSet I₂) :
    blk (projOp m L₁ jtSeries) 0 0 (w + 1) = blk (projOp m L₂ jtSeries) 0 0 (w + 1) :=
  blk_projOp_zero_eq_of_winSel h₁ h₂ h0₁ h0₂ hw hc₁ hc₂ (winSel_zero_eq_of_posSet hw hw _ _ hC)
    (winSel_zero_eq_of_posSet hw hw _ _ hI)

/-- **`E_0` depends on `W` through degree `w` only.** -/
theorem E0_congr {K : Type*} [Field K] {w : ℕ} {W W' : K⟦X⟧}
    (h : ∀ n ≤ w, coeff n W = coeff n W') : E0 w W = E0 w W' := by
  unfold E0 rhoRow
  congr 1
  funext j
  exact h _ (Nat.sub_le _ _)

/-- **`gram` depends on `W` through degree `w` only.** -/
theorem gram_congr {K : Type*} [Field K] {w : ℕ} {W W' : K⟦X⟧}
    (h : ∀ n ≤ w, coeff n W = coeff n W') : gram w W = gram w W' := by
  ext i j
  simp only [gram, Matrix.of_apply]
  split_ifs
  · exact h _ (by omega)
  · rfl

end SkewRestorationClock.Operators
