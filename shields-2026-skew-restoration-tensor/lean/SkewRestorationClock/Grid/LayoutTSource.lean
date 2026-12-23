/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/LayoutTSource.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Probes.FreeBetween

/-!
# `NonribbonLayoutT` with the stationary blocks at the profile of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`, proof): "The paired principal sums agree and are stationary by the source
strip."

Conjunct 3 of `NonribbonLayoutT` requires the stationary source blocks for every profile `PF` with
the span and the Schur function of the mate, that is for every Schur mate, including the mate
itself.  The statement of the paper is that of the source strip: the profile `PF` of the parent `F`
of the chart.  The proof of `runChain_of_thin` instantiates the hypothesis once, at that profile.

* `NonribbonLayoutT'`: `NonribbonLayoutT` with the stationary blocks required for the `PF` with
  `F = translate u PF.cells` only;
* `runChain_of_thin'`, `nonribbonRuns_of_layoutT'`: the consumers with the weaker hypothesis (the
  proof of `runChain_of_thin` with the one instantiation `stp PF u hm hFeq hSch`);
* `nonribbonLayoutT'_of_layoutT`: `NonribbonLayoutT` implies `NonribbonLayoutT'`;
* `thmPitch_final'`: `thm:pitch` from `NonribbonLayoutT'` in place of `NonribbonLayoutT`;
  `thmPitch_final_of_final'` recovers `thmPitch_final`.

The old conjunct 3 is stronger than the stationarity of the source strip; whether it fails for a
mate that is not a composite is not decided here.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries
  SkewRestorationClock

/-- **`Grid.RunChain` along a run of thin diagonals, with the stationary blocks at the profile of
the source.**  The run of private windows `j₀, …, j₀ + M`
lies in the outer span `Mo`, the diagonals `k` and `Mo - k - 1` of `D` are single cells for
`j₀ ≤ k ≤ j₀ + M`, and the stationary source blocks and the end traces hold. -/
theorem runChain_of_thin' {F H : Diagram} {χ : Chart} {p : ℕ} (hχ : IsProperLegalOfPitch χ p)
    (hF : χ.IsChartOf F) {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hHeq : H = translate v PH.cells) (hH : IsConnectedSkew H) (hS : cellSchur H = cellSchur F)
    {Mo : ℕ} (hMo : span χ.D = Mo) {j₀ M i : ℕ} (hj0 : j₀ ≤ i) (hi : i < j₀ + M)
    (hrun : j₀ + M + 1 ≤ Mo) (hw2 : χ.ω.width + 2 ≤ p)
    (hthin : ∀ k, j₀ ≤ k → k ≤ j₀ + M →
      heightB χ.D k = 1 ∧ heightB χ.D (Mo - k - 1) = 1)
    (stp : ∀ (PF : Profile (r + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
      F = translate u PF.cells → PF.schur = PH.schur →
      ∀ i ≤ M, blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
        ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
        (p - χ.ω.width - 2 + 1) =
      blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
        ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p) (p - χ.ω.width - 2 + 1))
    (stm : ∀ (PF : Profile (r + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
      F = translate u PF.cells → PF.schur = PH.schur →
      ∀ i ≤ M, blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
        ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
        (p - χ.ω.width - 2 + 1) =
      blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
        ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p) (p - χ.ω.width - 2 + 1))
    (hΔ : ∀ v', v' < p - χ.ω.width - 2 + 1 →
      Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((χ.ω.width + 1) + j₀ * p + M * p) ((χ.ω.width + 1) + j₀ * p + M * p)
            (p - χ.ω.width - 2 + 1)) =
        Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
          blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
            ((χ.ω.width + 1) + j₀ * p + 0 * p) ((χ.ω.width + 1) + j₀ * p + 0 * p)
            (p - χ.ω.width - 2 + 1))) :
    Grid.RunChain PH H v p χ.ω.width i := by
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  rw [hMo] at hspanF hM
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  obtain ⟨m, PF, u, hFeq⟩ := hFc.exists_profile
  have hrows : numRows F = m + 1 := by rw [hFeq]; exact numRows_translate_cells PF u
  have hrowsH : numRows H = r + 1 + 1 := by rw [hHeq]; exact numRows_translate_cells PH v
  have hrowsEq : numRows H = numRows F := numRows_eq_of_cellSchur_eq hH hFc hS
  obtain rfl : m = r + 1 := by omega
  have hspanP : Prof.span PF = Mo * p + χ.ω.width := by
    rw [← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hSch : PF.schur = PH.schur := by
    have h1 : cellSchur F = PF.schur := by rw [hFeq, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur H = PH.schur := by rw [hHeq, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2, hS]
  have hsp : SkewGluing.span PF.cells = SkewGluing.span PH.cells :=
    span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hSch)
  have hm : Prof.span PF = Prof.span PH := by
    have h1 := Prof.span_cells (P := PF)
    have h2 := Prof.span_cells (P := PH)
    unfold Prof.span
    omega
  obtain ⟨-, -, -, -, hfacts⟩ := chart_facts hFc hχ.1 hF hχ.2 rfl hp hM hw hspanF
  have hhF : ∀ k, k ≤ Prof.span PF → heightB PF.cells k = heightB F k := by
    intro k hk
    rw [hFeq, heightB_translate PF.isConnectedSkew_cells u (by
      unfold Prof.span at hk; rw [Prof.span_cells]; exact hk)]
  have hD1 : IsConnectedSkew χ.D := hχ.1.1
  have hDfirst : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight, wordY_zero, wordX_zero]
  have hDlast : heightB χ.D (Mo - 1) = 1 := by
    have := heightB_pred hD1
    rw [hMo] at this
    exact this
  have hH1 : ∀ k, k < Mo → heightB F (k * p + χ.ω.width) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).1).symm
  have hH2 : ∀ k, k < Mo → heightB F ((k + 1) * p - 1) = heightB χ.D k := fun k hk =>
    ((hfacts k (by omega)).2.1.symm.trans ((hfacts k (by omega)).1.symm))
  have hpos : 0 < SkewGluing.span PF.cells := by
    have := PF.isConnectedSkew_cells
    have h := span_eq_of_isConnectedSkew this
    have h2 := minContent_le (maxContent_mem this.2.1)
    omega
  set L : ℕ+ := ⟨SkewGluing.span PF.cells, hpos⟩ with hLdef
  obtain ⟨CF, IF, hFpad, h0F, hlF, hχF⟩ := board_of_profile PF L rfl (Prof.span PH) hm
  obtain ⟨CH, IH, hHpad, h0H, hlH, hχH⟩ := board_of_profile PH L hsp (Prof.span PH) rfl
  have hχ' : coeff (Prof.span PH) (valueV (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF)
      jtSeries) = coeff (Prof.span PH) (valueV (Prof.span PH) (Prof.properPaddedInverse PH)
        jtSeries) := by
    rw [hχF, hχH, hSch]
  have hcut : ∀ d, 1 ≤ d → d ≤ Prof.span PF → heightB F (d - 1) = 1 →
      IsCut (hm ▸ Prof.properPaddedInverse PF) d := fun d hd1 hd2 hh =>
    (isCut_cast hm _).mpr (isCut_properPadded PF hd1 hd2 (by rw [hhF _ (by omega)]; exact hh))
  have hcutT : ∀ d, d ≤ Prof.span PH + 1 → 1 ≤ Prof.span PH + 1 - d →
      Prof.span PH + 1 - d ≤ Prof.span PF → heightB F (Prof.span PH + 1 - d - 1) = 1 →
      IsCut (antiT (hm ▸ Prof.properPaddedInverse PF)) d := fun d hd hd1 hd2 hh =>
    isCut_antiT_of _ hd (hcut _ hd1 hd2 hh)
  have hp1 : 1 ≤ p := by omega
  have hmH : Prof.span PH = Mo * p + χ.ω.width := by omega
  set LFt := (hm ▸ Prof.properPaddedInverse PF) with hLFt
  have hsum : ∀ k, k ≤ Mo → (Mo - k) * p + k * p = Mo * p := fun k hk => by
    rw [← Nat.add_mul]; congr 1; omega
  have hsucc : ∀ k, (k + 1) * p = k * p + p := fun k => by ring
  have hle : ∀ k, k < Mo → (k + 1) * p ≤ Mo * p := fun k hk => Nat.mul_le_mul_right p (by omega)
  have hbegG : ∀ k, k < Mo → heightB χ.D k = 1 →
      CutAt (projOp (Prof.span PH) LFt jtSeries) ((χ.ω.width + 1) + k * p) := by
    intro k hk hh
    have h1 := hle k hk
    have h2 := hsucc k
    refine cutAt_projOp_of_isCut _ _ (hcut _ (by omega) (by omega) ?_)
    rw [show (χ.ω.width + 1) + k * p - 1 = k * p + χ.ω.width by omega, hH1 k hk]
    exact hh
  have hendG : ∀ k, k < Mo → heightB χ.D k = 1 →
      CutAt (projOp (Prof.span PH) LFt jtSeries) ((k + 1) * p) := by
    intro k hk hh
    have h1 := hle k hk
    refine cutAt_projOp_of_isCut _ _ (hcut _ (Nat.mul_pos (by omega) hp1) (by omega) ?_)
    rw [hH2 k hk]
    exact hh
  have tbegG : ∀ k, k < Mo → heightB χ.D (Mo - k - 1) = 1 →
      CutAt (projOp (Prof.span PH) (antiT LFt) jtSeries) ((χ.ω.width + 1) + k * p) := by
    intro k hk hh
    have h1 := hle k hk
    have h2 := hsucc k
    have h3 := hsum k hk.le
    have e1 : Prof.span PH + 1 - ((χ.ω.width + 1) + k * p) = (Mo - k) * p := by omega
    refine cutAt_projOp_of_isCut _ _ (hcutT _ (by omega) (by
      have : 1 ≤ p := hp1
      omega) (by omega) ?_)
    rw [e1]
    have := hH2 (Mo - k - 1) (by omega)
    rw [show Mo - k - 1 + 1 = Mo - k by omega] at this
    rw [this]; exact hh
  have tendG : ∀ k, k < Mo → heightB χ.D (Mo - k - 1) = 1 →
      CutAt (projOp (Prof.span PH) (antiT LFt) jtSeries) ((k + 1) * p) := by
    intro k hk hh
    have h1 := hle k hk
    have h3 := hsum (k + 1) (by omega)
    have h4 := hsucc k
    have h5 : Mo - (k + 1) = Mo - k - 1 := by omega
    rw [h5] at h3
    have e1 : Prof.span PH + 1 - ((k + 1) * p) = (Mo - k - 1) * p + χ.ω.width + 1 := by omega
    refine cutAt_projOp_of_isCut _ _ (hcutT _ (by omega) (by omega) (by omega) ?_)
    rw [e1, show (Mo - k - 1) * p + χ.ω.width + 1 - 1 = (Mo - k - 1) * p + χ.ω.width by omega,
      hH1 _ (by omega)]
    exact hh
  have hp0 : CutAt (projOp (Prof.span PH) LFt jtSeries) p := by
    have := hendG 0 (by omega) hDfirst
    simpa using this
  have hp0' : CutAt (projOp (Prof.span PH) (antiT LFt) jtSeries) p := by
    have := tendG 0 (by omega) (by rw [Nat.sub_zero]; exact hDlast)
    simpa using this
  have e1 : ∀ i, (χ.ω.width + 1) + j₀ * p + i * p = (χ.ω.width + 1) + (j₀ + i) * p := fun i => by
    ring
  have e2 : ∀ i, (χ.ω.width + 1) + j₀ * p + i * p + (p - χ.ω.width - 2 + 1) =
      (j₀ + i + 1) * p := fun i => by
    have h1 : (j₀ + i + 1) * p = (j₀ + i) * p + p := by ring
    have h2 : (j₀ + i) * p = j₀ * p + i * p := by ring
    omega
  have cFp : ChainCuts (projOp (Prof.span PH) LFt jtSeries) p (p - χ.ω.width - 2 + 1)
      ((χ.ω.width + 1) + j₀ * p) M :=
    ⟨hp0, fun i hi => by rw [e1 i]; exact hbegG _ (by omega) (hthin _ (by omega) (by omega)).1,
      fun i hi => by rw [e2 i]; exact hendG _ (by omega) (hthin _ (by omega) (by omega)).1⟩
  have cFm : ChainCuts (projOp (Prof.span PH) (antiT LFt) jtSeries) p (p - χ.ω.width - 2 + 1)
      ((χ.ω.width + 1) + j₀ * p) M :=
    ⟨hp0', fun i hi => by rw [e1 i]; exact tbegG _ (by omega) (hthin _ (by omega) (by omega)).2,
      fun i hi => by rw [e2 i]; exact tendG _ (by omega) (hthin _ (by omega) (by omega)).2⟩
  refine ⟨hHeq, hw2, j₀, M, hj0, hi, LFt, CF, IF, hFpad, h0F, hlF, hχ', ?_, ?_, ?_, cFp, cFm,
    stp PF u hm hFeq hSch, stm PF u hm hFeq hSch, hΔ⟩
  · have := Nat.mul_le_mul_right p hM
    omega
  · have := Nat.mul_le_mul_right p (show j₀ + M + 1 ≤ Mo by omega)
    rw [Nat.add_mul, Nat.add_mul, one_mul] at this
    omega
  · have := Nat.mul_le_mul_right p (show j₀ + M + 1 ≤ Mo by omega)
    rw [Nat.add_mul, Nat.add_mul, one_mul] at this
    omega


/-- **The layout inputs with runs of thin diagonals, the stationary blocks at the profile of the
source.**  As `NonribbonLayoutT`, but the stationary source blocks are required only for the
profiles `PF` with `F = translate u PF.cells`, `F` the parent of the chart.  For two consecutive
free windows `i`, `i + 1` at positive private width there is a run `j₀ ≤ i < j₀ + M`,
`j₀ + M + 1 ≤ Mo`, of thin diagonals of `D` (`heightB D k = heightB D (Mo - k - 1) = 1`) with the
stationary source blocks (both readings) and the equal end traces of the mate. -/
def NonribbonLayoutT' : Prop :=
  ∀ n : ℕ, (∀ m < n, ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ) (_ : IsProperLegalOfPitch χ p) (_ : χ.IsChartOf F),
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H →
        cellSchur H = cellSchur F →
        ∃ (K : Diagram) (large : ℕ → ℕ → Prop),
          (∀ a l, large a l → ∀ i, a ≤ i → i < a + l →
            Grid.PrivateWindowWords H K p χ.ω.width i) ∧
          (∀ i < span χ.D, (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
            (i = 0 ∨ ¬ ∀ a l, large a l → ¬ (a ≤ i - 1 ∧ i - 1 < a + l)) →
            Grid.PrivateWindowWords H K p χ.ω.width i) ∧
          ∀ {m : ℕ} (PH : Profile (m + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
            ∀ i, i + 1 < span χ.D → (∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l)) →
              (∀ a l, large a l → ¬ (a ≤ i + 1 ∧ i + 1 < a + l)) →
              χ.ω.width + 2 ≤ p →
              ∃ j₀ M : ℕ, j₀ ≤ i ∧ i < j₀ + M ∧ j₀ + M + 1 ≤ span χ.D ∧
                (∀ k, j₀ ≤ k → k ≤ j₀ + M →
                  heightB χ.D k = 1 ∧ heightB χ.D (span χ.D - k - 1) = 1) ∧
                (∀ (PF : Profile (m + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
                  F = translate u PF.cells → PF.schur = PH.schur → ∀ i ≤ M,
                  blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
                    ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
                    (p - χ.ω.width - 2 + 1) =
                  blk (projOp (Prof.span PH) (hm ▸ Prof.properPaddedInverse PF) jtSeries)
                    ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p)
                    (p - χ.ω.width - 2 + 1)) ∧
                (∀ (PF : Profile (m + 1)) (u : ℤ × ℤ) (hm : Prof.span PF = Prof.span PH),
                  F = translate u PF.cells → PF.schur = PH.schur → ∀ i ≤ M,
                  blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
                    ((χ.ω.width + 1) + j₀ * p + i * p) ((χ.ω.width + 1) + j₀ * p + i * p)
                    (p - χ.ω.width - 2 + 1) =
                  blk (projOp (Prof.span PH) (antiT (hm ▸ Prof.properPaddedInverse PF)) jtSeries)
                    ((χ.ω.width + 1) + j₀ * p) ((χ.ω.width + 1) + j₀ * p)
                    (p - χ.ω.width - 2 + 1)) ∧
                (∀ v', v' < p - χ.ω.width - 2 + 1 →
                  Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
                      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                        ((χ.ω.width + 1) + j₀ * p + M * p) ((χ.ω.width + 1) + j₀ * p + M * p)
                        (p - χ.ω.width - 2 + 1)) =
                    Matrix.trace (shiftMat (p - χ.ω.width - 2 + 1) v' *
                      blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
                        ((χ.ω.width + 1) + j₀ * p + 0 * p) ((χ.ω.width + 1) + j₀ * p + 0 * p)
                        (p - χ.ω.width - 2 + 1)))

/-- **`NonribbonRuns` from `NonribbonLayoutT'`.** -/
theorem nonribbonRuns_of_layoutT' (h : NonribbonLayoutT') : NonribbonRuns := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, large, hcov, hstart, hrun⟩ := h n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hFc : IsConnectedSkew F := by
    obtain ⟨t, ht⟩ := hF
    rw [ht]; exact isConnectedSkew_translate t (parentConnected hχ.1)
  have hspH : span H = span χ.D * p + χ.ω.width := by
    rw [← hspanF]; exact span_eq_of_cellSchur_eq hH hFc hS
  refine ⟨K, fun i => ∀ a l, large a l → ¬ (a ≤ i ∧ i < a + l), ?_, hstart, ?_⟩
  · intro i hi hnf
    push Not at hnf
    obtain ⟨a, l, hl, h1, h2⟩ := hnf
    exact hcov a l hl i h1 h2
  · intro i hi hf1 hf2 r hr1 hr2
    obtain ⟨m, PH, v, hHeq⟩ := hH.exists_profile
    have hw2 : χ.ω.width + 2 ≤ p := by omega
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · -- a single row: the interior words vanish
      have hspan : span H = (PH.xi 0).toNat := by
        rw [hHeq, SkewGluing.span_translate]; exact Prof.span_cells (P := PH)
      have hwX : ∀ k, wordX H k = wordX PH.cells k := fun k => by
        rw [hHeq]; exact Operators.wordX_translate v PH.isConnectedSkew_cells k
      have hwY : ∀ k, wordY H k = wordY PH.cells k := fun k => by
        rw [hHeq]; exact Operators.wordY_translate v PH.isConnectedSkew_cells k
      have h1 : (i + 1) * p + r < (PH.xi 0).toNat := by
        have := Nat.mul_le_mul_right p (show i + 2 ≤ span χ.D by omega)
        have e : (i + 2) * p = (i + 1) * p + p := by ring
        omega
      have h2 : i * p + r < (PH.xi 0).toNat := by
        have e : (i + 1) * p = i * p + p := by ring
        omega
      obtain ⟨a1, b1⟩ := row_words_interior PH (by omega) h1
      obtain ⟨a2, b2⟩ := row_words_interior PH (by
        have : 0 < r := by omega
        omega) h2
      rw [hwX, hwX, hwY, hwY, a1, a2, b1, b2]
      exact ⟨rfl, rfl⟩
    · obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨j₀, M, hj0, hi', hrunb, hthin, stp, stm, hΔ⟩ := hrun PH v hHeq i hi hf1 hf2 hw2
      exact Grid.words_of_runChain (runChain_of_thin' hχ hF PH v hHeq hH hS rfl hj0 hi' hrunb hw2
        hthin stp stm hΔ) r hr1 hr2


/-- **`NonribbonLayoutT` implies `NonribbonLayoutT'`.** -/
theorem nonribbonLayoutT'_of_layoutT (h : NonribbonLayoutT) : NonribbonLayoutT' := by
  intro n ih F χ p hχ hF hn hD H hH hS
  obtain ⟨K, large, hcov, hstart, hrun⟩ := h n ih F χ p hχ hF hn hD H hH hS
  refine ⟨K, large, hcov, hstart, ?_⟩
  intro m PH v hHeq i hi hf1 hf2 hw2
  obtain ⟨j₀, M, hj0, hi', hrunb, hthin, stp, stm, hΔ⟩ := hrun PH v hHeq i hi hf1 hf2 hw2
  exact ⟨j₀, M, hj0, hi', hrunb, hthin, fun PF _ hm _ hS' i hi'' => stp PF hm hS' i hi'',
    fun PF _ hm _ hS' i hi'' => stm PF hm hS' i hi'', hΔ⟩

/-- **`thm:pitch` from its final inputs, with the stationary blocks at the profile of the
source.** -/
theorem thmPitch_final' (hsel : RibbonSelIncl) (hT : NonribbonLayoutT') (hlow : NonribbonThinLower)
    (hH : NonribbonHeadLayout) : ThmPitch :=
  thmPitch_of_heads hsel (nonribbonPrivate_of_runs (nonribbonRuns_of_layoutT' hT))
    (nonribbonHeads_of (nonribbonSandwich_of_nonThin (nonribbonThinIncl_of_lower hlow)
      (nonribbonNonThinHeads_of_between (nonThinHeadsBetween_of_layout hH))) nonribbonPopulations)

/-- `thmPitch_final` as a corollary of `thmPitch_final'`. -/
theorem thmPitch_final_of_final' (hsel : RibbonSelIncl) (hT : NonribbonLayoutT)
    (hlow : NonribbonThinLower) (hH : NonribbonHeadLayout) : ThmPitch :=
  thmPitch_final' hsel (nonribbonLayoutT'_of_layoutT hT) hlow hH

end SkewRestorationClock.Ribbon
