/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkPairInd.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Compensation.TwoMarkPairResidue
import SkewRestorationClock.Grid.CoveredTurnedStartK

/-!
# Two-mark `lem:native-pair` restricted to `j = 1` and spans of large components

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `lem:native-pair`) at the heads `j = 1` and `j` the span of a large component of
`PH`, using the mate's own legal mark \(\omega_K\).

Unlike the full-range `CoveredTurnedDevIndK`, restricting to `j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j`
has no residual `TurnedGreatestNativeK` hypothesis: a covered mirror is an interior head, an end
head, or a start at `M - j` whose span is strictly smaller than `j`
(`coveredTurnedDevIndStartK_of_span`).

* `coveredTurnedDevInd_atK`: unconditional proof of `CoveredTurnedDevIndK` at `j = 1` and spans
  of large components.
* `coveredOppositeDevAllIndLargeK`, `coveredOppositeDevIndLargeK`, `nativePairPlainIndLargeK`,
  `nativePairTurnedIndLargeK`: unconditional theorems.
* `nativePairResidueIndLargeK`, `nativePairResidueIndLargeK_fst`: unconditional (plain head) and
  two-mark `NativePairResidueIndLargeK` (turned head when the mirror window `M - j` also satisfies
  `M - j = 1 ∨ ∃ a₁, LargeComp PH.rotate p w a₁ (M - j)`).
* `FreeZeroCornerDevIndLargeK`, `FreeHeadDevFreeLargeK`: two-mark large-head counterparts of
  `Grid.FreeZeroCornerDevIndLarge` and `Grid.FreeHeadDevFreeLarge`.
* `freeHeadDevFreeLargeK_of_inputs`: `FreeZeroCornerDevIndLargeK → FreeHeadDevFreeLargeK` with NO
  other hypothesis (`MateMarkChoice` and `CoveredTurnedDevIndK` are both eliminated).

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction
  SkewRestorationClock.Ribbon SkewGluing SkewRestorationClock.Words SkewRestorationClock.Probes
  SkewRestorationClock.Windows SkewRestorationClock.Grid SkewRestorationClock.Strip

set_option maxHeartbeats 3200000

/-- **`CoveredTurnedDevIndK` at the heads `j = 1` and `j` the span of a large component** (the free
heads `a = 1`, `a = t` of `lem:free-action`): unconditional theorem under the two-mark `ωK`
interface. -/
theorem coveredTurnedDevInd_atK :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w j = 0 := by
  classical
  intro n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin r PH v hHv w hwid hwK M' hM' j
    hj1 hjM hjs c1 c2 hmir
  have hcov : ∃ a₀ l, LargeComp PH p w a₀ l ∧ a₀ ≤ M' + 1 - j ∧ M' + 1 - j ≤ a₀ + l := by
    subst hwK
    obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
    have hS' : PF.schur = PH.schur := by
      have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
      have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
      rw [← h1, ← h2]; exact hS.symm
    have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
    obtain rfl : m = r := by omega
    have hch0 := Cell.isChartOf_cells hF PF u hu
    have hwin' : WindowsAgree p ωK.E PH.cells := by
      have hne : H.Nonempty := hH.2.1
      have := Domino.windowsAgree_translate_right (Y := ωK.E) hne (-v) hwin
      rw [hHv, translate_translate_eq, neg_add_cancel, SkewGluing.translate_zero] at this
      exact this
    have hcard : PF.cells.card = n := by rw [← hcardn, hu, card_translate]
    obtain ⟨v', hv'⟩ := hch0
    have hIH' : ∀ (A B : ℕ) (h0 : IsPosComp (profRows PH, profCols PH) A B), p ≤ B - A →
        ∀ (S : Setting p ωK.width (B - A) (compProfile h0).schur PF PH) (k : ℕ), 1 ≤ k →
        k ≤ S.O₂.r → p + ωK.width < span (S.cellOf k) →
        ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = ωK.width ∧
          χ'.IsChartOf (S.cellOf k) :=
      fun A B h0 hl S k hk1 hk2 hsp => hIH_of_thmPitch hS' hχ hv' hwid h0 hl (hcard ▸ ih) S k hk1
        hk2 hsp
    have hch : χ.IsChartOf PF.cells := ⟨v', hv'⟩
    by_cases hex : ∃ a l, LargeComp PH p ωK.width a l
    · obtain ⟨a, l, A, B, h0, hl, -, -⟩ := hex
      exact mirror_coveredK hS' hχ.1 hch hχ.2 hwid hM' h0 hl hIH' hωK hperK rfl hwin' (by omega)
        hmir
    · exfalso
      exact hmir (cuts_of_no_largeK hS' hχ.1 hch hχ.2 hwid hM' hIH' hωK hperK rfl hwin' hex
        (M' + 1 - j) (by omega))
  obtain ⟨a₀, l, hc1, hlo, hhi⟩ := hcov
  have hp0 : 0 < p := by
    obtain ⟨-, -, -, hp2, -⟩ := IsProperLegalOfPitch.span_data hχ hF
    omega
  rcases Nat.lt_or_ge a₀ (M' + 1 - j) with h1 | h1
  · rcases Nat.lt_or_ge (M' + 1 - j) (a₀ + l) with h2 | h2
    · exact coveredTurnedDevIndK_interior n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH
        v hHv hwid hwK hM' j hj1 hjM c1 c2 hmir ⟨a₀, l, hc1, h1, h2⟩
    · exact coveredTurnedDevIndK_end n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK hwin PH v hHv
        hwid hwK hM' j hj1 hjM c1 c2 hmir ⟨a₀, l, hc1, by omega⟩
  · have ha₀ : a₀ = M' + 1 - j := by omega
    rcases hjs with rfl | hjs
    · exfalso
      have hsp : Prof.span PH = (M' + 1) * p + w := by
        subst hwid
        obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
        have hS' : PF.schur = PH.schur := by
          have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
          have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
          rw [← h1, ← h2]; exact hS.symm
        have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
        obtain rfl : m = r := by omega
        have hch0 := Cell.isChartOf_cells hF PF u hu
        obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hch0
        have hspP₁ : Prof.span PF = span χ.D * p + χ.ω.width :=
          (Prof.span_cells (P := PF)).symm.trans hspF
        rw [span_eq_of_schur_eq' PH PF hS'.symm, hspP₁, hM']
      have h3 := largeComp_end_lt hp0 hsp hc1
      obtain ⟨-, -, -, -, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
      have hl1 : 1 ≤ l := by
        obtain ⟨A', B', hc', hl', hA', hB'⟩ := hc1
        by_contra hcon
        have : l = 0 := by omega
        subst this
        have hB'' : B' = a₀ * p + w := by rw [hB']; simp
        omega
      omega
    · exact coveredTurnedDevIndStartK_of_span n ih F χ p hχ hF hcardn hD H hH hS ωK hωK hperK
        hwin PH v hHv hwid hwK hM' j hj1 hjM hjs ⟨a₀, l, hc1, ha₀⟩

def NativePairPlainIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

def NativePairTurnedIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (M' + 1 - j = 1 ∨ ∃ a₁, LargeComp PH.rotate p w a₁ (M' + 1 - j)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (antiT (Prof.properPaddedInverse PH)) p w (M' + 1 - j) = 0

def CoveredOppositeDevIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      blk (Prof.properPaddedInverse PH) (j * p) (j * p) (w + 1) 0 (Fin.last w) ≠ 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

def CoveredOppositeDevAllIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {w : ℕ}, χ.ω.width = w → ωK.width = w →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p w a₁ j) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (w + 1)) →
      ¬ (IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
        IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (w + 1))) →
      Cell.headDev (Prof.properPaddedInverse PH) p w j = 0

def FreeZeroCornerDevIndLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
  ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 → ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (∀ a l, Domino.LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      IsCut (Prof.properPaddedInverse PH) (j * p) →
      IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
      Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- Two-mark `Grid.FreeHeadDevFreeLarge`: `FreeHeadDevFreeK` restricted to `j = 1` and the spans
of large components of `PH`. -/
def FreeHeadDevFreeLargeK : Prop :=
  ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D → ∀ H : Diagram, IsConnectedSkew H → cellSchur H = cellSchur F →
      ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
        WindowsAgree p ωK.E H →
      ∀ j, 1 ≤ j → j < span χ.D →
        (∀ a l, Domino.LargeMateComp H p χ.ω.width a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
        ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
          (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
          Prof.span PH = span χ.D * p + χ.ω.width →
          ∀ (cs : AttachCase) (s t : ℕ) (R C : Finset ℕ), IsBase cs s t R C →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width 0 = slotHead cs s t R C 0 1 →
            headLists (wordX PH.cells) (wordY PH.cells) p χ.ω.width (span χ.D) =
              slotHead cs s t R C 1 0 →
            IsCut (Prof.properPaddedInverse PH) (j * p) →
            IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) →
            Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0

/-- **`CoveredOppositeDevAllIndLargeK` holds unconditionally.** -/
theorem coveredOppositeDevAllIndLargeK : CoveredOppositeDevAllIndLargeK := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1
    hjM hL c1 c2 hmir
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  have hch : χ.IsChartOf PF.cells := Cell.isChartOf_cells hF PF u hu
  have hspH := span_mate_of_chart hχ hF hD hS PH v hHv
  have hmm : Prof.span PH = Prof.span PF := by
    have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
      (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
    rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
    exact this.symm
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hw0 : 0 < Prof.span PF := by
    rw [← hmm, hspH, hM']
    have : 1 ≤ p := by omega
    nlinarith
  obtain ⟨hs, hs'⟩ := source_headDev_zero (P₁ := PF) hχ.1 hχ.2 hch hj1 (by omega)
  exact headDev_zero_of_pairedSum (pairedSumAt_of_profiles hS' hmm hw0 p _ 0)
    (pairedSumAt_of_profiles hS' hmm hw0 p _ j) hs hs'
    (coveredTurnedDevInd_atK n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK
      hM' j hj1 hjM hL c1 c2 hmir)

/-- **`CoveredOppositeDevIndLargeK` holds unconditionally.** -/
theorem coveredOppositeDevIndLargeK : CoveredOppositeDevIndLargeK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hw hwK M' hM' j hj1 hjM
    hL c1 c2 hmir _
  exact coveredOppositeDevAllIndLargeK n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv
    hw hwK hM' j hj1 hjM hL c1 c2 hmir

/-- **`NativePairPlainIndLargeK` holds unconditionally.** -/
theorem nativePairPlainIndLargeK : NativePairPlainIndLargeK := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1
    hjM hL c1 c2 hcorner
  subst hwid
  obtain ⟨m, PF, u, hu⟩ := exists_profile_succ_of_chart hχ hF hD
  have hS' : PF.schur = PH.schur := by
    have h1 : cellSchur H = PH.schur := by rw [hHv, cellSchur_translate, cellSchur_cells]
    have h2 : cellSchur F = PF.schur := by rw [hu, cellSchur_translate, cellSchur_cells]
    rw [← h1, ← h2]; exact hS.symm
  have hm : m + 1 = r + 1 := profile_index_eq PF PH hS'
  obtain rfl : m = r := by omega
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hwinH : WindowsAgree p ωK.E PH.cells := by
    have h2 := Domino.windowsAgree_translate_right hH.2.1 (-v) hwinK
    rwa [hHv, translate_translate_eq, neg_add_cancel, translate_zero] at h2
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    have hN : SkewGluing.span PF.cells = span χ.D * p + χ.ω.width := by
      rw [← SkewGluing.span_translate u, ← hu, hspF]
    have hsF : Prof.span PF = span χ.D * p + χ.ω.width := (Prof.span_cells (P := PF)).symm.trans hN
    have hmm : Prof.span PH = Prof.span PF := by
      have := span_eq_of_cellSchur_eq PF.isConnectedSkew_cells PH.isConnectedSkew_cells
        (by rw [cellSchur_cells, cellSchur_cells]; exact hS')
      rw [Prof.span_cells (P := PF), Prof.span_cells (P := PH)] at this
      exact this.symm
    rw [hmm, hsF, hM']
  by_cases hw0' : χ.ω.width = 0
  · rw [hw0']; exact headDev_width_zero _ p j
  by_cases hmir : IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p) ∧
      IsCut (Prof.properPaddedInverse PH) ((M' + 1 - j) * p + (χ.ω.width + 1))
  · obtain ⟨m1, m2⟩ := hmir
    have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
      rw [← Nat.add_mul]; congr 1; omega
    have cHa : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p) := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have : Prof.span PH + 1 - j * p = (M' + 1 - j) * p + (χ.ω.width + 1) := by omega
      rw [this]; exact m2
    have cHa' : IsCut (antiT (Prof.properPaddedInverse PH)) (j * p + (χ.ω.width + 1)) := by
      refine Ribbon.isCut_antiT_of _ (by omega) ?_
      have : Prof.span PH + 1 - (j * p + (χ.ω.width + 1)) = (M' + 1 - j) * p := by omega
      rw [this]; exact m1
    have hFeq : F = translate u PF.cells := hu
    have hw0 : 0 < χ.ω.width := Nat.pos_of_ne_zero hw0'
    by_cases hc2 : blk (antiT (Prof.properPaddedInverse PH)) (j * p) (j * p) (χ.ω.width + 1) 0
        (Fin.last χ.ω.width) = 0
    · exact native_pair_chart_free_one_twoMark hχ hF PF PH hS' u hFeq hωK (by exact_mod_cast hperK)
        hwinH rfl hwK rfl hj1 (by omega) hw0 c1 c2 cHa cHa' hcorner hc2
    · exact native_pair_chart_free_twoMark hχ hF PF PH hS' u hFeq hωK (by exact_mod_cast hperK)
        hwinH rfl hwK rfl hj1 (by omega) hw0 c1 c2 cHa cHa' hcorner
        (twoSpanningProdK F χ p hχ hF hD H hH hS ωK hωK hperK hwinK PH v hHv rfl hwK hM' j hj1
          hjM c1 c2 m1 m2 hcorner hc2)
  · exact coveredOppositeDevIndLargeK n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv
      rfl hwK hM' j hj1 hjM hL c1 c2 hmir hcorner

/-- **`NativePairTurnedIndLargeK` holds unconditionally.** -/
theorem nativePairTurnedIndLargeK : NativePairTurnedIndLargeK := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK r PH v hHv w hwid hwK M' hM' j hj1
    hjM hL c1 c2 hLc
  subst hwid
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hjp : (M' + 1 - j) * p + j * p = (M' + 1) * p := by
    rw [← Nat.add_mul]; congr 1; omega
  have t1 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - (M' + 1 - j) * p = j * p + (χ.ω.width + 1) := by omega
    rw [this]; exact c2
  have t2 : IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1)) := by
    refine Ribbon.isCut_antiT_of _ (by omega) ?_
    have : Prof.span PH + 1 - ((M' + 1 - j) * p + (χ.ω.width + 1)) = j * p := by omega
    rw [this]; exact c1
  have hχ' : IsProperLegalOfPitch χ.rotate p := ⟨hχ.1.rotate, hχ.2⟩
  have hF' : χ.rotate.IsChartOf (SkewGluing.rotate F) := TwoRoots.chart_rotate hχ.1 hF
  have hD' : ¬ Ribbon.IsRibbon χ.rotate.D := by
    intro h
    apply hD
    have := Operators.isRibbon_rotate h
    rwa [show (SkewGluing.rotate χ.rotate.D) = χ.D from SkewGluing.rotate_rotate] at this
  have hS' : cellSchur (SkewGluing.rotate H) = cellSchur (SkewGluing.rotate F) := by
    rw [cellSchur_rotate, cellSchur_rotate]; exact hS
  obtain ⟨v', hHv'⟩ := rotate_mate_cells PH hHv
  have hM'' : span χ.rotate.D = M' + 1 := by
    change span (SkewGluing.rotate χ.D) = M' + 1
    rw [span_rotate]; exact hM'
  have hcorT : blk (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ((M' + 1 - j) * p)
      (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 := by
    rw [corner_blk_antiT (a := j * p) (by omega)]; exact hLc
  have hn' : (SkewGluing.rotate F).card = n := by
    rw [← hn]; exact card_rotate_diagram F
  have hωK' : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hperK' : ωK.rotate.period = p := by
    have h1 : ωK.rotate.period = ωK.period := MarkedInner.period_rotate _
    omega
  have hwK' : ωK.rotate.width = χ.ω.width := by
    rw [← hwK]; exact MarkedInner.width_rotate _
  have key := nativePairPlainIndLargeK n ih (SkewGluing.rotate F) χ.rotate p hχ' hF' hn' hD'
    (SkewGluing.rotate H) (isConnectedSkew_rotate hH) hS' ωK.rotate hωK' hperK'
    (windowsAgree_rotate hωK.1.1 hH hwinK)
    PH.rotate v' hHv' (w := χ.ω.width) (MarkedInner.width_rotate _) hwK' hM'' (M' + 1 - j)
    (by omega) (by omega) hL ((isCut_rotate_iff PH _).mpr t1) ((isCut_rotate_iff PH _).mpr t2)
    (by rw [blk_rotate]; exact hcorT)
  rw [headDev_rotate] at key
  exact key

/-- **The plain conjunct of `NativePairResidueIndK` at `j = 1` or the span of a large component of
`PH`, unconditionally.** -/
theorem nativePairResidueIndLargeK_fst :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK r PH v hHv M' hM' j hj1 hjM hL
    hcuts hcor
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  exact nativePairPlainIndLargeK n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl
    hwK hM' j hj1 hjM hL c1 c2 hLc

/-- **Both conjuncts of `NativePairResidueIndK` unconditionally** when `j` is `1` or a large span
in `PH` and `M' + 1 - j` is `1` or a large span in `PH.rotate`. -/
theorem nativePairResidueIndLargeK :
    ∀ n : ℕ, (∀ m < n, Ribbon.ThmPitchAt m) →
    ∀ (F : Diagram) (χ : Chart) (p : ℕ), IsProperLegalOfPitch χ p → χ.IsChartOf F →
      F.card = n → ¬ IsRibbon χ.D →
    ∀ (H : Diagram), IsConnectedSkew H → cellSchur H = cellSchur F →
    ∀ (ωK : MarkedInner), ωK.IsLegal → ωK.period = p → ωK.width = χ.ω.width →
      WindowsAgree p ωK.E H →
    ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
    ∀ {M' : ℕ}, span χ.D = M' + 1 →
    ∀ j, 1 ≤ j → j < M' + 1 →
      (j = 1 ∨ ∃ a₁, LargeComp PH p χ.ω.width a₁ j) →
      (M' + 1 - j = 1 ∨ ∃ a₁, LargeComp PH.rotate p χ.ω.width a₁ (M' + 1 - j)) →
      (IsCut (Prof.properPaddedInverse PH) (j * p) ∧
        IsCut (Prof.properPaddedInverse PH) (j * p + (χ.ω.width + 1)) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p) ∧
        IsCut (antiT (Prof.properPaddedInverse PH)) ((M' + 1 - j) * p + (χ.ω.width + 1))) →
      (Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
          (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0 ∨
        Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
          ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) ≠ 0) →
      Cell.headDev (Prof.properPaddedInverse PH) p χ.ω.width j = 0 ∧
        Cell.headDev (antiT (Prof.properPaddedInverse PH)) p χ.ω.width (M' + 1 - j) = 0 := by
  classical
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK r PH v hHv M' hM' j hj1 hjM hL
    hL' hcuts hcor
  obtain ⟨c1, c2, t1, t2⟩ := hcuts
  have hsp : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [span_mate_of_chart hχ hF hD hS PH v hHv, hM']
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  have hLc := corner_of_npr_hyp PH hsp hjM hwp c1 c2 t1 t2 hcor
  exact ⟨nativePairPlainIndLargeK n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl
      hwK hM' j hj1 hjM hL c1 c2 hLc,
    nativePairTurnedIndLargeK n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwinK PH v hHv rfl
      hwK hM' j hj1 hjM hL' c1 c2 hLc⟩

/-- **`FreeHeadDevFreeLargeK` from `FreeZeroCornerDevIndLargeK` alone.** -/
theorem freeHeadDevFreeLargeK_of_inputs (hZ : FreeZeroCornerDevIndLargeK) :
    FreeHeadDevFreeLargeK := by
  intro n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK j hj1 hjM hfree r PH v hHv hL
    hspP cs s t R C hb hI hT c1 c2
  obtain ⟨-, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data hχ hF
  obtain ⟨M', hM'⟩ : ∃ M', span χ.D = M' + 1 := ⟨span χ.D - 1, by omega⟩
  by_cases hc : Operators.blk (projOp (Prof.span PH) (Prof.properPaddedInverse PH) jtSeries)
      (j * p) (j * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0 ∧
    Operators.blk (projOp (Prof.span PH) (antiT (Prof.properPaddedInverse PH)) jtSeries)
      ((M' + 1 - j) * p) ((M' + 1 - j) * p) (χ.ω.width + 1) 0 (Fin.last χ.ω.width) = 0
  · exact hZ n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK PH v hHv hM' j hj1
      (by omega) hL hfree c1 c2 hc.1 hc.2
  · have hsp' : Prof.span PH = (M' + 1) * p + χ.ω.width := by rw [hspP, hM']
    obtain ⟨t1, t2⟩ := antiT_cuts_of_free_cuts PH hsp' (by omega) c1 c2
    refine nativePairResidueIndLargeK_fst n ih F χ p hχ hF hn hD H hH hS ωK hωK hperK hwK hwinK
      PH v hHv hM' j hj1 (by omega) hL ⟨c1, c2, t1, t2⟩ ?_
    by_contra hcon
    exact hc (by simpa only [not_or, not_not] using hcon)

end SkewRestorationClock.Compensation
