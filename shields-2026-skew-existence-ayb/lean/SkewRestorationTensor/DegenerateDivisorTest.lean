/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/DegenerateDivisorTest.lean (cited tensor)
import SkewRestorationTensor.DegenerateEndWindows
import SkewRestorationTensor.ChartWordBounds
import SkewRestorationTensor.ActualRankDivisor
import SkewGluing.RowInner

/-!
# Divisor-pitch words with singleton factors

The divisor-word criterion extends to legal connected charts without assuming
that the original outer or inner is proper.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries

/-- Translation transports a chart presentation in either direction. -/
theorem chart_of_translate_iff (χ : Chart) (B : Diagram) (v : ℤ × ℤ) :
    χ.IsChartOf (translate v B) ↔ χ.IsChartOf B := by
  constructor
  · rintro ⟨u, hu⟩
    refine ⟨-v + u, ?_⟩
    have h := congrArg (SkewGluing.translate (-v)) hu
    rw [translate_neg_translate_cancel, SkewGluing.translate_translate] at h
    exact h
  · rintro ⟨u, hu⟩
    refine ⟨v + u, ?_⟩
    rw [hu, SkewGluing.translate_translate]

/-- Existence of a proper pitch is invariant under translating the diagram. -/
theorem hasProperPitch_translate_iff (B : Diagram) (v : ℤ × ℤ) (g : ℕ) :
    HasProperPitch (translate v B) g ↔ HasProperPitch B g := by
  constructor <;> rintro ⟨χ, hχ, hB, hp⟩
  · exact ⟨χ, hχ, (chart_of_translate_iff χ B v).mp hB, hp⟩
  · exact ⟨χ, hχ, (chart_of_translate_iff χ B v).mpr hB, hp⟩

/-- Translation preserves the two-reading divisor word criterion. -/
theorem divisorWindowTest_translate_iff {B : Diagram} (hB : IsConnectedSkew B)
    (v : ℤ × ℤ) (p g : ℕ) :
    DivisorWindowTest (translate v B) p g ↔ DivisorWindowTest B p g := by
  have hX : ∀ k, wordX (translate v B) k = wordX B k :=
    SkewRestorationClock.Operators.wordX_translate v hB
  have hY : ∀ k, wordY (translate v B) k = wordY B k :=
    SkewRestorationClock.Operators.wordY_translate v hB
  have hXR : ∀ k, wordX (rotate (translate v B)) k = wordX (rotate B) k := by
    intro k
    rw [rotate_translate_eq]
    exact SkewRestorationClock.Operators.wordX_translate (-v) (isConnectedSkew_rotate hB) k
  have hYR : ∀ k, wordY (rotate (translate v B)) k = wordY (rotate B) k := by
    intro k
    rw [rotate_translate_eq]
    exact SkewRestorationClock.Operators.wordY_translate (-v) (isConnectedSkew_rotate hB) k
  have hXf : wordX (translate v B) = wordX B := funext hX
  have hYf : wordY (translate v B) = wordY B := funext hY
  have hXRf : wordX (rotate (translate v B)) = wordX (rotate B) := funext hXR
  have hYRf : wordY (rotate (translate v B)) = wordY (rotate B) := funext hYR
  have hs : firstSeats (translate v B) g = firstSeats B g := by
    simp only [firstSeats, hXf, hYf]
  have hsr : firstSeats (rotate (translate v B)) g = firstSeats (rotate B) g := by
    simp only [firstSeats, hXRf, hYRf]
  have ht : FirstPeriodTest (translate v B) p g ↔ FirstPeriodTest B p g := by
    simp only [FirstPeriodTest, SkewGluing.span_translate, hXf, hYf]
  have htr : FirstPeriodTest (rotate (translate v B)) p g ↔
      FirstPeriodTest (rotate B) p g := by
    have hspan : span (rotate (translate v B)) = span (rotate B) := by
      rw [rotate_translate_eq, SkewGluing.span_translate]
    simp only [FirstPeriodTest, hspan, hXRf, hYRf]
  simp only [DivisorWindowTest, hs, hsr, ht, htr]

/-- A legal inner at a pitch with a proper nontrivial divisor has at least two cells. -/
theorem legal_inner_two_cells_of_divisor {B : Diagram} {χ : Chart} {p g : ℕ}
    (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) : 2 ≤ χ.ω.E.card := by
  have hspan := (legal_chart_numerics hD hω hch hper).2.2.2.1
  have hc : span χ.ω.E ≤ χ.ω.E.card := Finset.card_image_le
  omega

/-- A legal mark whose inner has at least two cells can be placed over a
connected two-cell outer, yielding a proper chart with the same inner and pitch. -/
theorem exists_proper_parent_of_legal_mark {χ : Chart} (hω : χ.ω.IsLegal)
    (hE : 2 ≤ χ.ω.E.card) :
    ∃ B : Diagram, ∃ η : Chart, IsConnectedSkew B ∧ η.IsProperLegal ∧ η.IsChartOf B ∧
      η.ω = χ.ω := by
  let D := rowCells 0 2
  have hD : IsConnectedSkew D := isConnectedSkew_rowCells (by norm_num)
  have hcard : D.card = 2 := by
    have hinj : Function.Injective (fun x : ℤ => ((0 : ℤ), x)) := by
      intro x y he
      exact congrArg Prod.snd he
    change ((Finset.Ico (0 : ℤ) 2).image (fun x => ((0 : ℤ), x))).card = 2
    rw [Finset.card_image_of_injective _ hinj, Int.card_Ico]
    norm_num
  let η : Chart := ⟨D, χ.ω⟩
  have hη : η.IsProperLegal := ⟨hD, by simp [η, hcard], hE, hω⟩
  refine ⟨η.parent, η, hω.isConnectedSkew_compose hD, hη, ?_, rfl⟩
  exact ⟨0, translate_zero.symm⟩

/-- The one-copy inner criterion holds for every legal connected chart at a
pitch with a nontrivial proper divisor. -/
theorem legal_inner_properPitch_iff_divisorWindowTest {B : Diagram} {χ : Chart} {p g : ℕ}
    (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    HasProperPitch χ.ω.E g ↔ DivisorWindowTest χ.ω.E p g := by
  obtain ⟨B', η, hB', hη, hηB, hmark⟩ :=
    exists_proper_parent_of_legal_mark hω (legal_inner_two_cells_of_divisor hD hω hch hper hg hgp)
  have hηp : η.period = p := by
    change η.ω.period = p
    rw [hmark]
    exact hper
  have h := inner_properPitch_iff_divisorWindowTest hB' hη hηB hηp hg hgp hdiv
  simpa only [hmark] using h

/-- The word and divisor-chart clauses hold for every legal connected chart,
including a singleton outer. -/
theorem legal_divisor_test_words {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = p)
    (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    (HasProperPitch B g ↔ DivisorWindowTest B p g) ∧
    (HasProperPitch B g ↔ HasProperPitch χ.ω.E g) ∧
    (∀ ψ ξ : Chart, ψ.IsProperLegal → ψ.IsChartOf B → ψ.period = g →
      ξ.IsProperLegal → ξ.IsChartOf χ.ω.E → ξ.period = g →
      ∃ v, ξ.ω.E = translate v ψ.ω.E) := by
  have hE : 2 ≤ χ.ω.E.card := legal_inner_two_cells_of_divisor hD hω hch hper hg hgp
  by_cases hDtwo : 2 ≤ χ.D.card
  · exact divisor_test_words hB ⟨hD, hDtwo, hE, hω⟩ hch hper hg hgp hdiv
  · have hDpos := Finset.card_pos.mpr hD.2.1
    have hDone : χ.D.card = 1 := by omega
    obtain ⟨v, hv⟩ := singleton_outer_parent_translate hch hDone
    have hpitch : HasProperPitch B g ↔ HasProperPitch χ.ω.E g := by
      rw [hv]
      exact hasProperPitch_translate_iff χ.ω.E v g
    have htest : DivisorWindowTest B p g ↔ DivisorWindowTest χ.ω.E p g := by
      rw [hv]
      exact divisorWindowTest_translate_iff hω.1.1 v p g
    have hinner := legal_inner_properPitch_iff_divisorWindowTest hD hω hch hper hg hgp hdiv
    refine ⟨hpitch.trans (hinner.trans htest.symm), hpitch, ?_⟩
    intro ψ ξ hψ hψB hψg hξ hξE hξg
    have hξB : ξ.IsChartOf B := by
      rw [hv]
      exact (chart_of_translate_iff ξ χ.ω.E v).mpr hξE
    apply (chart_windows_test hB hB hψ hξ hψB hξB hψg hξg rfl).mp
    intro i j hi hij
    rfl

/-- Every legal connected chart has the actual profile cut required by the
rank reading, even when its outer is one cell. -/
theorem legal_profile_chart_cut {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = k + 1) :
    k < Prof.span (cellProfile B).2 ∧
      heightB (cellProfile B).2.cells k = 1 ∧ k + 1 ≤ span (cellProfile B).2.cells := by
  have hbound := (legal_chart_window_bounds hB hD hω hch hper).1
  have hk : k < Prof.span (cellProfile B).2 := by simpa using hbound
  have hcut : heightB (cellProfile B).2.cells k = 1 := by
    rw [diagram_profile_height B hB]
    simpa using legal_chart_first_cut hD hω hch hper
  have hs : span (cellProfile B).2.cells = Prof.span (cellProfile B).2 := by
    simpa [Prof.span] using congrArg Int.toNat (cellProfile B).2.span_cells
  exact ⟨hk, hcut, by rw [hs]; omega⟩

/-- The complemented actual first-window projection of any legal connected chart. -/
noncomputable def legalChartRankMatrix {B : Diagram} {χ : Chart} {k : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = k + 1) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) LambdaField :=
  1 - diagramProjectionPrefix B k (legal_profile_chart_cut hB hD hω hch hper).1

/-- The actual positive block bounds supply the rank reading for any legal
connected chart, without a properness assumption. -/
noncomputable def legalChartRankReading {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = k + 1) (hg0 : 0 < g) (hg : g ≤ k + 1)
    (hblocks : ∀ l, PositiveBlockRows
      (complementaryRows (legalChartRankMatrix hB hD hω hch hper) l) g) :
    RankReading LambdaField B (k + 1) g hg := by
  let P := (cellProfile B).2
  have hcut := legal_profile_chart_cut hB hD hω hch hper
  have hblocks' : ∀ l, PositiveBlockRows
      (complementaryRows
        (1 - projOp k (prefixBoard (Nat.le_of_lt hcut.1) (Prof.properPaddedInverse P)) jtSeries) l)
      g := by
    intro l
    have hh := hblocks l
    unfold legalChartRankMatrix diagramProjectionPrefix at hh
    rw [proper_projection_prefix P hcut.1 hcut.2.1] at hh
    exact hh
  let R := actualCroppedRankReading P hcut.1 hcut.2.1 hg0 hg hblocks'
  let v := Classical.choose hB.exists_translate_cells
  have hv := Classical.choose_spec hB.exists_translate_cells
  let Rt := R.translateDiagram P.isConnectedSkew_cells hcut.2.2 v
  exact hv.symm ▸ Rt

/-- The actual positive-block rank test gives the divisor charts and common
smaller inner for any legal connected chart, including singleton outers. -/
theorem legal_divisor_charts_of_actual_block_test {B : Diagram} {χ : Chart} {k g : ℕ}
    (hB : IsConnectedSkew B) (hD : IsConnectedSkew χ.D) (hω : χ.ω.IsLegal)
    (hch : χ.IsChartOf B) (hper : χ.period = k + 1)
    (hg : 2 ≤ g) (hgp : g < k + 1) (hdiv : g ∣ k + 1)
    (hblocks : ∀ l, PositiveBlockRows
      (complementaryRows (legalChartRankMatrix hB hD hω hch hper) l) g)
    (hblocksR : ∀ l, PositiveBlockRows
      (complementaryRows (legalChartRankMatrix (isConnectedSkew_rotate hB)
        (isConnectedSkew_rotate hD) (MarkedInner.isLegal_rotate hω)
        (legal_chart_rotate hD hch) (chart_turn_period hper)) l) g) :
    HasProperPitch B g ∧ HasProperPitch χ.ω.E g ∧
      (∀ ψ ξ : Chart, ψ.IsProperLegal → ψ.IsChartOf B → ψ.period = g →
        ξ.IsProperLegal → ξ.IsChartOf χ.ω.E → ξ.period = g →
        ∃ v, ξ.ω.E = translate v ψ.ω.E) := by
  let R := legalChartRankReading hB hD hω hch hper (by omega) (by omega) hblocks
  let RR := legalChartRankReading (isConnectedSkew_rotate hB) (isConnectedSkew_rotate hD)
    (MarkedInner.isLegal_rotate hω) (legal_chart_rotate hD hch) (chart_turn_period hper)
    (by omega) (by omega) hblocksR
  have ht := divisorWindowTest_of_rankReadings hB (by omega : 0 < g) hdiv R RR
  have hw := legal_divisor_test_words hB hD hω hch hper hg hgp hdiv
  have hp := hw.1.mpr ht
  exact ⟨hp, hw.2.1.mp hp, hw.2.2⟩

end SkewRestorationTensor
