/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsData
import SkewRestorationClock.CentralBandChart

/-!
# The pure-cell exit from the original band words

The pure-cell chart obligation reduces, at a given occupied area and under the joint package
below it, to one named statement: the specified mate reads the original closed words of a
legal mark carried by its actual child.  The decoder, the span arithmetic and the child are
proved; the words themselves are the hypothesis `CellsBandWords`.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- The mark data of the exit: a legal mark with the source's period and width whose inner is
an actual child of the mate, in the frame the mate reads. -/
def CellsMarkData (H : Diagram) (χ : Chart) (ω : MarkedInner) : Prop :=
  ω.IsLegal ∧ ω.period = χ.ω.period ∧ ω.width = χ.ω.width ∧
    ∃ Y ∈ edgeComponents (interior H), cellSchur Y = cellSchur χ.ω.E ∧ ω.E = Y

/-- Central words: the literal middle of the carried inner at every central position. -/
def CellsCentralWords (H : Diagram) (χ : Chart) (ω : MarkedInner) : Prop :=
  ∀ j r : ℤ, 0 ≤ j → j < (span χ.D : ℤ) → ω.widthZ < r → r < ω.period →
    Xw H (j * ω.period + r) = Xw ω.E r ∧ Yw H (j * ω.period + r) = Yw ω.E r

/-- Head words: the marked positions of each period, off the holes of the mark. -/
def CellsHeadWords (H : Diagram) (χ : Chart) (ω : MarkedInner) (s t : ℤ) : Prop :=
  ∀ j r : ℤ, 0 ≤ j → j < (span χ.D : ℤ) → 0 < r → r ≤ ω.widthZ →
    (r ∉ holesB ω.case s t → Xw H (j * ω.period + r) = Xw ω.E r) ∧
    (r ∉ holesA ω.case s t → Yw H (j * ω.period + r) = Yw ω.E r)

/-- Seam words at each positive multiple of the period. -/
def CellsSeamWords (H : Diagram) (χ : Chart) (ω : MarkedInner) (s t : ℤ) : Prop :=
  ∀ j : ℤ, 0 < j → j ≤ (span χ.D : ℤ) →
    (0 ∉ holesB ω.case s t → Xw H (j * ω.period) = Xw ω.E ω.period) ∧
    (0 ∉ holesA ω.case s t → Yw H (j * ω.period) = Yw ω.E ω.period)

/-- Words of the true terminal partial window. -/
def CellsTerminalWords (H : Diagram) (χ : Chart) (ω : MarkedInner) (s t : ℤ) : Prop :=
  ∀ r : ℤ, 0 < r → r ≤ ω.widthZ →
    (r ∉ holesB ω.case s t →
      Xw H ((span χ.D : ℤ) * ω.period + r) = Xw ω.E (ω.period + r)) ∧
    (r ∉ holesA ω.case s t →
      Yw H ((span χ.D : ℤ) * ω.period + r) = Yw ω.E (ω.period + r))

/-- The setting of one pure-cell exit at occupied area `n + 1`. -/
def CellsSetting (n : ℕ) (F H : Diagram) (χ : Chart) : Prop :=
  χ.IsSourceMinimal F ∧ IsConnectedSkew H ∧ cellSchur F = cellSchur H ∧ F.card = n + 1 ∧
    hasInteriorTopology χ.D .cells

/-- The central words select the frame: some admitted mark, in the frame the mate reads,
carries them.  The half-turn frame of the child reads a different word, so no statement
about the words quantifies over both frames. -/
def CellsCentral (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∃ ω, CellsMarkData H χ ω ∧ CellsCentralWords H χ ω

/-- The head words hold for the mark carrying the central words. -/
def CellsHeads (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω →
      ∀ s t, ω.HasPhases s t → CellsHeadWords H χ ω s t

/-- The seam words hold for the mark carrying the central words. -/
def CellsSeams (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω →
      ∀ s t, ω.HasPhases s t → CellsSeamWords H χ ω s t

/-- The terminal words hold for the mark carrying the central words. -/
def CellsTerminal (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω →
      ∀ s t, ω.HasPhases s t → CellsTerminalWords H χ ω s t

/-- The four families together. -/
def CellsBandWords (n : ℕ) : Prop :=
  CellsCentral n ∧ CellsHeads n ∧ CellsSeams n ∧ CellsTerminal n

/-- Under the joint package below the occupied area, the four families of original band words
give the pure-cell chart obligation. -/
theorem topologyChartExitAt_cells_of_words {n : ℕ} (hJ : JointPackage n)
    (hC : CellsCentral n) (hHd : CellsHeads n) (hS : CellsSeams n) (hT : CellsTerminal n) :
    TopologyChartExitAt (n + 1) .cells := by
  intro F H χ hχ hH hs hn hk
  have hset : CellsSetting n F H χ := ⟨hχ, hH, hs, hn, hk⟩
  obtain ⟨hm, hq, hN, -⟩ := cells_exit_data hJ hχ hH hs hn hk
  obtain ⟨ω, hdata, hcen⟩ := hC F H χ hset
  obtain ⟨hω, hper, hwid, -⟩ := id hdata
  obtain ⟨s, t, hph⟩ := MarkedInner.exists_hasPhases' hω
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ)
    rw [hwid]
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hN' : (span H : ℤ) = span χ.D * ω.period + ω.widthZ := by rw [hper, hwZ]; exact hN
  obtain ⟨ψ, -, -, hproper, hchart, -⟩ :=
    prescribed_fiber_of_original_band_words hJ hχ hs hn hH hω hq' hph hm hN' hcen
      (hHd F H χ hset ω hdata hcen s t hph)
      (hS F H χ hset ω hdata hcen s t hph) (hT F H χ hset ω hdata hcen s t hph)
  exact ⟨ψ, hproper, hchart⟩

/-- The combined form. -/
theorem topologyChartExitAt_cells_of_bandWords {n : ℕ} (hJ : JointPackage n)
    (hw : CellsBandWords n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_words hJ hw.1 hw.2.1 hw.2.2.1 hw.2.2.2

/-- With no gap between the head and the next period the central window is empty. -/
theorem cellsCentralWords_of_no_gap {H : Diagram} {χ : Chart} {ω : MarkedInner}
    (h : ω.period ≤ ω.widthZ + 1) : CellsCentralWords H χ ω := by
  intro j r _ _ h1 h2
  omega

/-- A mark of width zero has no head positions. -/
theorem cellsHeadWords_of_width_zero {H : Diagram} {χ : Chart} {ω : MarkedInner} {s t : ℤ}
    (h : ω.widthZ ≤ 0) : CellsHeadWords H χ ω s t := by
  intro j r _ _ h1 h2
  omega

/-- A mark of width zero has no terminal partial window. -/
theorem cellsTerminalWords_of_width_zero {H : Diagram} {χ : Chart} {ω : MarkedInner}
    {s t : ℤ} (h : ω.widthZ ≤ 0) : CellsTerminalWords H χ ω s t := by
  intro r h1 h2
  omega

/-- Central words are needed only where the central window `w < r < p` is nonempty. -/
def CellsCentralGap (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∃ ω, CellsMarkData H χ ω ∧ (ω.widthZ + 1 < ω.period → CellsCentralWords H χ ω)

/-- Head words are needed only at positive width. -/
def CellsHeadsPositive (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t → CellsHeadWords H χ ω s t

/-- Terminal words are needed only at positive width. -/
def CellsTerminalPositive (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t → CellsTerminalWords H χ ω s t

/-- The pure-cell exit from the residual statements. -/
theorem topologyChartExitAt_cells_of_residual {n : ℕ} (hJ : JointPackage n)
    (hC : CellsCentralGap n) (hHd : CellsHeadsPositive n) (hS : CellsSeams n)
    (hT : CellsTerminalPositive n) : TopologyChartExitAt (n + 1) .cells := by
  refine topologyChartExitAt_cells_of_words hJ ?_ ?_ hS ?_
  · intro F H χ hset
    obtain ⟨ω, hω, h⟩ := hC F H χ hset
    refine ⟨ω, hω, ?_⟩
    by_cases hg : ω.widthZ + 1 < ω.period
    · exact h hg
    · exact cellsCentralWords_of_no_gap (by omega)
  · intro F H χ hset ω hω hcen s t hph
    by_cases h : 0 < ω.widthZ
    · exact hHd F H χ hset ω hω hcen h s t hph
    · exact cellsHeadWords_of_width_zero (by omega)
  · intro F H χ hset ω hω hcen s t hph
    by_cases h : 0 < ω.widthZ
    · exact hT F H χ hset ω hω hcen h s t hph
    · exact cellsTerminalWords_of_width_zero (by omega)

end SkewRestorationClock
