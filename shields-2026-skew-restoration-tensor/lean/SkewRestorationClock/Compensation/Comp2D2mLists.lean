/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2D2mLists.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.Comp2D2mEntry
import SkewRestorationClock.Compensation.Comp2PositionedQr
import SkewRestorationClock.Compensation.Comp2RiseSegments

/-!
# The sector of a rotated, rise-suppressed solve

`prop:private-period`, `d = 2m`: "Both are cut squares: the suppressed initial `01` has no selected
seat and the next rise is exactly `m` positions away.  The northeast rank tests of `sec:clock` give
both literal flag lists, since the lower triangular gauges do not change the ranks."

For the cyclic padded inverse `L` of the rotated, rise-suppressed selection starting at the rise `r`,
when the rises in `[r, r + μ)` number the height gained over it, the first `μ` sites are a cut square
(`cut_counts`).  Then (`sector_block`) the leading `μ × μ` block of `Q_r = M_{1/û'} L M_{𝓗 û'}` at
`t = 0` is `A' L' B'`, with `A'`, `B'` lower triangular units and `L'` a padded inverse of the leading
block of the Toeplitz matrix on the selections inside `[0, μ)`, with zero row `0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators SkewGluing PowerSeries Matrix Finset

open Classical

variable {m : ℕ} (d : ℕ) (A B : Finset ℕ)

theorem cut_counts {r μ : ℕ} (hr : IsRise (walkW d A B) r) (hμ : 1 ≤ μ) (hμm : μ ≤ m + 1)
    (hbal : (rcnt d A B r μ : ℤ) = walkW d A B (r + μ) - walkW d A B r) :
    ((qRows d B m r (m + 1)).filter fun i : Fin (m + 1) => (i : ℕ) ≤ μ - 1).card =
      ((qCols d A B m r (m + 1)).filter fun i : Fin (m + 1) => (i : ℕ) ≤ μ - 1).card := by
  unfold qRows qCols
  rw [card_filter_le (m := m) (N := m + 1) (x := μ - 1) le_rfl (fun k => (r + k) % d ∉ B),
    card_filter_le (m := m) (N := m + 1) (x := μ - 1) le_rfl
      (fun k => (r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k))]
  have hmin : min (m + 1) (μ - 1 + 1) = μ := by omega
  rw [hmin]
  have h1 := card_cols d A B hr μ
  have h2 := card_rows d B (r := r) μ
  have h3 := walkW_rot d A B r μ
  have : (((range μ).filter fun k => (r + k) % d ∉ B).card : ℤ) =
      (((range μ).filter fun k => (r + k) % d ∈ A ∧ ¬ IsRise (walkW d A B) (r + k)).card : ℤ) := by
    rw [h1, h2]
    omega
  exact_mod_cast this

theorem sector_block {μ r : ℕ} (hr : IsRise (walkW d A B) r) (hμ : 1 ≤ μ) (hμm : μ ≤ m + 1)
    (hbal : (rcnt d A B r μ : ℤ) = walkW d A B (r + μ) - walkW d A B r)
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField⟦X⟧)
    (hL : IsPaddedInverse (phaseMat (m + 1) jtSeries) L (qCols d A B m r (m + 1))
      (qRows d B m r (m + 1))) :
    ∃ L' A' B' : Matrix (Fin μ) (Fin μ) LambdaField,
      IsPaddedInverse (blk μ hμm (constM (phaseMat (m + 1) (jtSeries : LambdaField⟦X⟧)))) L'
        (sel μ hμm (qCols d A B m r (m + 1))) (sel μ hμm (qRows d B m r (m + 1))) ∧
      LowerUnit A' ∧ LowerUnit B' ∧
      (∀ a b : Fin μ, coeff (a : ℕ) (cycApply (cycProj L jtSeries
        (cycSig L jtSeries ⟨0, Nat.succ_pos m⟩)) (X ^ (b : ℕ))) = (A' * L' * B') a b) ∧
      (∀ b : Fin μ, (A' * L' * B') ⟨0, hμ⟩ b = 0) := by
  set s0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩ with hs0
  set û' := cycSig L jtSeries s0 with hû'
  have h0C : s0 ∉ qCols d A B m r (m + 1) := by
    intro h
    simp only [qCols, Finset.mem_filter, Finset.mem_univ, true_and] at h
    exact h.2.2 (by simpa [hs0] using hr)
  have hc1 : constantCoeff û' = 1 := by
    show constantCoeff (cycSig L jtSeries s0) = 1
    rw [← coeff_zero_eq_constantCoeff_apply]
    have := coeff_cycSig_unsel hL s0 h0C 0
    simpa [hs0] using this
  have hLc := SkewRestorationClock.Domino.IsPaddedInverse.constM hL
  have hMlow : ∀ i c : Fin (m + 1), i < c → constM (phaseMat (m + 1) (jtSeries : LambdaField⟦X⟧)) i c = 0 :=
    fun i c hic => isLower_constM_phaseMat _ i c hic
  have hcutC := cut_counts d A B (m := m) hr hμ hμm hbal
  have hcut : ∀ c b : Fin (m + 1), (c : ℕ) < μ → μ ≤ (b : ℕ) → constM L c b = 0 := by
    intro c b hc hb
    by_cases hcC : c ∈ qCols d A B m r (m + 1)
    · by_cases hbI : b ∈ qRows d B m r (m + 1)
      · exact padded_inverse_cut hLc hMlow hcutC hcC (by omega) hbI (by omega)
      · exact hLc.col_eq_zero _ _ hbI
    · exact hLc.row_eq_zero _ hcC _
  have hblk := padded_block hLc hMlow hμm hcut
  have hAu : LowerUnit (constM (phaseMat (m + 1) û'⁻¹)) := by
    refine lowerUnit_gauge ?_
    rw [PowerSeries.constantCoeff_inv, hc1]; simp
  have hBu : LowerUnit (constM (phaseMat (m + 1) ((jtSeries : LambdaField⟦X⟧) * û'))) := by
    refine lowerUnit_gauge ?_
    rw [map_mul, constantCoeff_jtSeries, hc1]; simp
  have hAlow := hAu.1
  refine ⟨blk μ hμm (constM L), blk μ hμm (constM (phaseMat (m + 1) û'⁻¹)),
    blk μ hμm (constM (phaseMat (m + 1) ((jtSeries : LambdaField⟦X⟧) * û'))), hblk, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun a c hac => hAu.1 _ _ (by rw [Fin.lt_def] at hac ⊢; simp only [Fin.val_castLE]; exact hac), fun a => hAu.2 _⟩
  · exact ⟨fun a c hac => hBu.1 _ _ (by rw [Fin.lt_def] at hac ⊢; simp only [Fin.val_castLE]; exact hac), fun a => hBu.2 _⟩
  · intro a b
    have h1 := entry_const L jtSeries û' (Fin.castLE hμm a) (Fin.castLE hμm b)
    simp only [Fin.val_castLE] at h1
    rw [h1, ← block_mul hAlow hμm hcut]
    rfl
  · intro b
    have hrow : ∀ d' : Fin μ, blk μ hμm (constM L) ⟨0, hμ⟩ d' = 0 := by
      intro d'
      exact hblk.row_eq_zero _ (by
        intro h
        rw [mem_sel] at h
        have e0 : Fin.castLE hμm (⟨0, hμ⟩ : Fin μ) = s0 := Fin.ext rfl
        rw [e0] at h
        exact h0C h) d'
    simp only [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d' _ => ?_
    rw [Finset.sum_eq_zero (fun c _ => ?_), zero_mul]
    by_cases hc : c = ⟨0, hμ⟩
    · subst hc
      rw [hrow d', mul_zero]
    · have hlt : (⟨0, hμ⟩ : Fin μ) < c := by
        rw [Fin.lt_def]
        have : (c : ℕ) ≠ 0 := fun h => hc (Fin.ext h)
        simp only
        omega
      have : blk μ hμm (constM (phaseMat (m + 1) û'⁻¹)) ⟨0, hμ⟩ c = 0 :=
        hAu.1 _ _ (by rw [Fin.lt_def] at hlt ⊢; simp only [Fin.val_castLE]; exact hlt)
      rw [this, zero_mul]

end SkewRestorationClock.Compensation
