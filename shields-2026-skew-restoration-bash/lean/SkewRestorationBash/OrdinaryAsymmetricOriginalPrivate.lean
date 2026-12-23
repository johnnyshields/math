/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryAsymmetricDriverBoards

/-!
# Private words of the original asymmetric mate

The source compiler supplies the asymmetric contrast, and the original
literal flag reflection supplies the opposed endpoint coefficients. Neither
requires a choice of marked board or a returned cap on the mate.
-/

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction

/-- Every actual private block of the unchanged asymmetric mate repeats the
first private block, including its genuine isolated flags. The source may
be represented by its exact composite because the whole comparison and all
physical coordinates are translation invariant. -/
theorem ordinary_asymmetric_private_blocks_of_original {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    {s t : ℤ} (hph : ω.IsPhases s t) {v : ℕ}
    (hv : 0 < v) (hvM : v < span D)
    (hAs : ordinarySourceLiveBit D v ≠ ordinarySourceLiveBit (rotate D) v) :
    ∀ j < span D, ∀ i : Fin (ω.period.toNat - ω.width - 1),
      Xw H ((ω.width + 1 + j * ω.period.toNat + i.val : ℕ) : ℤ) =
          Xw H ((ω.width + 1 + i.val : ℕ) : ℤ) ∧
      Yw H ((ω.width + 1 + j * ω.period.toNat + i.val : ℕ) : ℤ) =
          Yw H ((ω.width + 1 + i.val : ℕ) : ℤ) := by
  have hF := hω.1.isConnectedSkew_compose hD
  have hpZ := hω.1.period_toNat_cast
  have hpN : 0 < ω.period.toNat := by omega
  have hwp : ω.width < ω.period.toNat := by
    have h := hω.width_lt_period
    change (ω.width : ℤ) < ω.period at h
    omega
  have hM : 2 ≤ span D := by omega
  obtain ⟨hspan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hWhole hspan hwp cF cFr
  have hSpH : span H = span D * ω.period.toNat + ω.width :=
    (span_eq_of_cellSchur_eq hF hH hWhole).symm.trans hspan
  let n := span D * ω.period.toNat + ω.width - 1
  have hSize : n + 1 = span D * ω.period.toNat + ω.width := by
    have hpos := Nat.mul_pos (show 0 < span D by omega) hpN
    dsimp only [n]
    omega
  have hH0 : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH, hSpH, hSize]
  have hH1 : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero (isConnectedSkew_rotate hH), span_rotate, hSpH, hSize]
  have hTurn := ordinary_actual_endpoint_driver_turn hH hH0 hH1 hM hpN hSize cH cHr
  have hContrast := ordinary_original_asymmetric_driver_contrast hω ha hp hD hI hH hWhole
    hph hSize hv hvM hAs hH0 hH1
  exact ordinary_asymmetric_private_words_of_original_grid hω hp hph hD hI hH hWhole
    hSize hv hvM hH0 hH1 hTurn hContrast

/-- The exact private-word input to the ordinary two-tail chart decoder.
This proves the private part for an arbitrary original asymmetric inventory;
it does not return the marked heads or the end caps. -/
theorem ordinary_asymmetric_private_residue_words_of_original {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hWhole : cellSchur (ω.compose D) = cellSchur H)
    {s t : ℤ} (hph : ω.IsPhases s t) {v : ℕ}
    (hv : 0 < v) (hvM : v < span D)
    (hAs : ordinarySourceLiveBit D v ≠ ordinarySourceLiveBit (rotate D) v) :
    ∀ k : ℤ, 0 ≤ k → k ≤ (span H : ℤ) → (ω.width : ℤ) < k % ω.period →
      Xw H k = Xw H (k % ω.period) ∧ Yw H k = Yw H (k % ω.period) := by
  have hBlocks := ordinary_asymmetric_private_blocks_of_original hω ha hp hD hI hH hWhole
    hph hv hvM hAs
  have hF := hω.1.isConnectedSkew_compose hD
  have hspan : (span H : ℤ) = (span D : ℤ) * ω.period + ω.width := by
    calc
      (span H : ℤ) = (span (ω.compose D) : ℤ) :=
        congrArg (fun i : ℕ => (i : ℤ)) (span_eq_of_cellSchur_eq hF hH hWhole).symm
      _ = _ := span_compose_Z hω.1 hD
  intro k hk hkSpan hkW
  let j := k / ω.period
  let c := k % ω.period
  have hp₀ : 0 < ω.period := by omega
  have hDecomp : j * ω.period + c = k := by
    have he : ω.period * j + c = k := Int.mul_ediv_add_emod k ω.period
    rwa [mul_comm] at he
  have hj₀ : 0 ≤ j := Int.ediv_nonneg hk hp₀.le
  have hjM : j < (span D : ℤ) := by
    by_contra! hn
    have hmul := mul_le_mul_of_nonneg_right hn hp₀.le
    change (ω.width : ℤ) < c at hkW
    omega
  have hc₀ : 0 ≤ c := Int.emod_nonneg _ hp₀.ne'
  have hcP : c < ω.period := Int.emod_lt_of_pos _ hp₀
  let J := j.toNat
  let C := c.toNat
  have hJ : (J : ℤ) = j := Int.toNat_of_nonneg hj₀
  have hC : (C : ℤ) = c := Int.toNat_of_nonneg hc₀
  have hJN : J < span D := by omega
  have hCP := hω.1.period_toNat_cast
  have hCW : ω.width < C := by change (ω.width : ℤ) < c at hkW; omega
  have hCN : C < ω.period.toNat := by omega
  let i : Fin (ω.period.toNat - ω.width - 1) := ⟨C - (ω.width + 1), by omega⟩
  have hLocal : ω.width + 1 + i.val = C := by
    change ω.width + 1 + (C - (ω.width + 1)) = C
    omega
  have hGlobal : ω.width + 1 + J * ω.period.toNat + i.val = J * ω.period.toNat + C := by
    omega
  have hArg : ((ω.width + 1 + J * ω.period.toNat + i.val : ℕ) : ℤ) = k := by
    rw [hGlobal, Nat.cast_add, Nat.cast_mul, hCP, hJ, hC, hDecomp]
  have hRes : ((ω.width + 1 + i.val : ℕ) : ℤ) = c := by rw [hLocal, hC]
  change Xw H k = Xw H c ∧ Yw H k = Yw H c
  simpa only [hArg, hRes] using hBlocks J hJN i

end SkewRestorationBash
