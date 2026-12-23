/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitCapMap
import SkewRestorationBash.Exit.MixedPairRank

/-!
# The paired cap rank at a width below the width of the grid

The mate's two actual caps of width `B` have the same total number of columns as the source's:
the normalized caps are the leading corners of the first window of each reading, the paired
windows of the mate and the source agree, and the trace of the paired cap against the raw matrix
counts the columns.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewGluing.MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- The width-`B` window of a read is the leading corner of its width-`w` window. -/
theorem tts_band_corner {N : ℕ} (D : NoTailRead N) {p j B w : ℕ} (hB : B ≤ w)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p B j =
      (oneTailBand D p w j).submatrix (Fin.castLE (by omega : B + 1 ≤ w + 1))
        (Fin.castLE (by omega : B + 1 ≤ w + 1)) := by
  have h' : j * p + (B + 1) ≤ N + 1 := by omega
  rw [tts_band_eq D h', tts_band_eq D h]
  ext x y
  rfl

/-- **The mate's two caps of width `B` have the same total rank as the source's.** -/
theorem tts_cap_rank_sum {F H : Diagram} {N M p w B : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1) (hN : N + 1 = M * p + w) (hp : w < p)
    (hM : 2 ≤ M) (hB : B ≤ w)
    (cf : TtsPinCuts F p B 1) (cf' : TtsPinCuts (rotate F) p B 1)
    (ch : TtsPinCuts H p B 1) (ch' : TtsPinCuts (rotate H) p B 1)
    (F₁ : OneTailActualCap F B) (F₂ : OneTailActualCap (rotate F) B)
    (H₁ : OneTailActualCap H B) (H₂ : OneTailActualCap (rotate H) B) :
    H₁.cols.card + H₂.cols.card = F₁.cols.card + F₂.cols.card := by
  have hPair := ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp (j := 0)
    (by omega)
  let fwd := oneTailOriginalRead F hF hNF
  let mate := oneTailOriginalRead H hH hNH
  have hN' : M * p ≤ N + 1 := by omega
  have hp' : B < p := by omega
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  have h0 : 0 * p + (w + 1) ≤ N + 1 := by omega
  have hPairB : oneTailBand (mate false) p B 0 + oneTailBand (mate true) p B 0 =
      oneTailBand (fwd false) p B 0 + oneTailBand (fwd true) p B 0 := by
    rw [tts_band_corner (mate false) hB h0, tts_band_corner (mate true) hB h0,
      tts_band_corner (fwd false) hB h0, tts_band_corner (fwd true) hB h0]
    ext x y
    have h := congrFun (congrFun hPair (Fin.castLE (by omega : B + 1 ≤ w + 1) x))
      (Fin.castLE (by omega : B + 1 ≤ w + 1) y)
    simpa only [Matrix.add_apply, Matrix.submatrix_apply] using h
  have hm := tts_cap_window_map (mate false) hN' hp' hM ch H₁
  have hmo := tts_cap_window_map (mate true) hN' hp' hM ch' H₂
  have hf := tts_cap_window_map (fwd false) hN' hp' hM cf F₁
  have hfo := tts_cap_window_map (fwd true) hN' hp' hM cf' F₂
  have he : (liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
        liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero) =
      (liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
        liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero) := by
    apply Matrix.ext
    intro i j
    apply positiveRawEmbedding.injective
    have h := congrArg (fun Q : Matrix (Fin (B + 1)) (Fin (B + 1)) CohField => Q i j)
      ((congrArg₂ (· + ·) hm hmo).trans (hPairB.trans (congrArg₂ (· + ·) hf hfo).symm))
    simp only [Matrix.add_apply, Matrix.map_apply] at h
    simp only [Matrix.add_apply, map_add]
    exact h
  have tF := trace_paired_live_caps
    (rows := fun τ => if τ then F₂.rows else F₁.rows)
    (cols := fun τ => if τ then F₂.cols else F₁.cols)
    (fun τ => by
      cases τ
      · exact F₁.physicalBoard.inverse
      · exact F₂.physicalBoard.inverse)
    (fun τ => by
      cases τ
      · exact F₁.no_zero
      · exact F₂.no_zero)
    (fun τ => by
      cases τ
      · exact F₁.physicalBoard.inverse_mul_raw
      · exact F₂.physicalBoard.inverse_mul_raw)
  have tH := trace_paired_live_caps
    (rows := fun τ => if τ then H₂.rows else H₁.rows)
    (cols := fun τ => if τ then H₂.cols else H₁.cols)
    (fun τ => by
      cases τ
      · exact H₁.physicalBoard.inverse
      · exact H₂.physicalBoard.inverse)
    (fun τ => by
      cases τ
      · exact H₁.no_zero
      · exact H₂.no_zero)
    (fun τ => by
      cases τ
      · exact H₁.physicalBoard.inverse_mul_raw
      · exact H₂.physicalBoard.inverse_mul_raw)
  change -Matrix.trace ((liveCapNormalized F₁.physicalBoard.inverse F₁.no_zero +
      liveCapNormalized F₂.physicalBoard.inverse F₂.no_zero) * rawBeforePole B) =
    ((F₁.cols.card + F₂.cols.card : ℕ) : PhysicalCoframeField) at tF
  change -Matrix.trace ((liveCapNormalized H₁.physicalBoard.inverse H₁.no_zero +
      liveCapNormalized H₂.physicalBoard.inverse H₂.no_zero) * rawBeforePole B) =
    ((H₁.cols.card + H₂.cols.card : ℕ) : PhysicalCoframeField) at tH
  rw [he, tF] at tH
  exact_mod_cast tH.symm

end SkewRestorationBash
