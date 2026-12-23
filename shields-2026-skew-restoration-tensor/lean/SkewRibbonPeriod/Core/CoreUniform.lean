-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreUniform.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreUniform.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreUniform.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreChartMixed
import SkewRibbonPeriod.Core.CoreCoinFull
import SkewRibbonPeriod.Core.CoreEmptyFull
import SkewRibbonPeriod.Aligned.MarkedCore
import SkewMarkedFactor.MarkAtlas

/-!
# One core mark for every outer

Formalizes `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), in the packaged form `MarkedCore ω`: a single legal mark `ω₀`
on `Core(E)`, of the period and width of `ω`, with `Core(D ∘_ω E)` a translate of
`D' ∘_{ω₀} Core(E)` for every connected outer `D` of span at least two, where `D'` is `D` or
`AT(D)` (the choice depending on `ω` alone) at distinct phases and `Core(D)` at coincident phases
and empty width.

* `CoreUniform ω f`: the core of `D ∘_ω E` is a translate of `f(D) ∘_{ω₀} Core(E)` for one `ω₀`;
* `coreUniform_of_charts`: core charts of one attachment case and outer `f(D)`, one for each `D`,
  give `CoreUniform ω f`, because a legal mark is determined by its inner, its period and its case
  (`SkewMarkedFactor.ordinary_mark_unique`);
* `gB_compose_eq`, `gA_compose_eq`: the generic bits at the residues read the first period, which is
  `E` itself, so the case of the core chart does not depend on `D`;
* `coreUniform_distinct`, `coreUniform_collapse`: the two clauses, every attachment case, with
  case (b) reduced to case (a) by antitransposition and case (c) to case (d) by rotation;
* `markedCore`: `MarkedCore ω` for every legal `ω` whose inner has at least two cells.

**Differs from the paper's route.**  The paper reads one core mark off the coding table; here a
core chart is built for each outer and the charts are identified by mark uniqueness.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

/-- One core mark `ω₀` with `Core(D ∘_ω E)` a translate of `f(D) ∘_{ω₀} Core(E)` for every
connected outer of span at least two. -/
def CoreUniform (ω : MarkedInner) (f : Diagram → Diagram) : Prop :=
  ∃ ω₀ : MarkedInner, ω₀.IsLegal ∧ ω₀.E = coreDiagram ω.E ∧ ω₀.period = ω.period ∧
    ω₀.width = ω.width ∧ ∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
      ∃ v : ℤ × ℤ, coreDiagram (ω.compose D) = translate v (ω₀.compose (f D))

/-- A connected diagram of span two. -/
theorem exists_span_two : ∃ D : Diagram, IsConnectedSkew D ∧ 2 ≤ span D :=
  ⟨rowCells 0 2, isConnectedSkew_rowCells (by norm_num), by rw [span_rowCells]; rfl⟩

/-- **Core charts of one case give one core mark.** -/
theorem coreUniform_of_charts {ω : MarkedInner} (cs : AttachCase) (f : Diagram → Diagram)
    (h : ∀ D : Diagram, IsConnectedSkew D → 2 ≤ span D →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (coreDiagram (ω.compose D)) ∧
        ψ.ω.period = ω.period ∧ ψ.ω.width = ω.width ∧ ψ.ω.case = cs ∧
        (∃ u : ℤ × ℤ, ψ.ω.E = translate u (coreDiagram ω.E)) ∧
        ∃ u : ℤ × ℤ, ψ.D = translate u (f D)) :
    CoreUniform ω f := by
  obtain ⟨D0, hD0, hD02⟩ := exists_span_two
  obtain ⟨ψ0, p1, -, p3, p4, p5, ⟨u0, hu0⟩, -⟩ := h D0 hD0 hD02
  refine ⟨ψ0.ω.translate (-u0), isLegal_translate _ p1.2.2.2, ?_, ?_, ?_, ?_⟩
  · rw [translate_E, hu0, SkewGluing.translate_translate, neg_add_cancel,
      SkewGluing.translate_zero]
  · rw [period_translate, p3]
  · rw [width_translate, p4]
  · intro D hD hD2
    obtain ⟨ψ, q1, ⟨t, ht⟩, q3, -, q5, ⟨u, hu⟩, ⟨u', hu'⟩⟩ := h D hD hD2
    have heq : ψ.ω.translate (-u) = ψ0.ω.translate (-u0) :=
      SkewMarkedFactor.ordinary_mark_unique (Or.inl (isLegal_translate _ p1.2.2.2))
        (Or.inl (isLegal_translate _ q1.2.2.2))
        (by rw [translate_E, translate_E, hu, hu0, SkewGluing.translate_translate,
          SkewGluing.translate_translate, neg_add_cancel, neg_add_cancel])
        (by rw [period_translate, period_translate, q3, p3])
        (by rw [translate_case, translate_case, q5, p5])
    have hψ : ψ.ω = (ψ0.ω.translate (-u0)).translate u := by
      rw [← heq, MarkedInner.translate_translate, add_neg_cancel, MarkedInner.translate_zero]
    have hne : (f D).Nonempty := by
      have := q1.1.2.1
      rw [hu'] at this
      obtain ⟨x, hx⟩ := this
      rw [mem_translate] at hx
      exact ⟨_, hx⟩
    refine ⟨t + u + (ψ0.ω.translate (-u0)).outerShift u', ?_⟩
    rw [ht]
    change translate t (ψ.ω.compose ψ.D) = _
    rw [hψ, hu', compose_translate, compose_translate_outer u' hne,
      SkewGluing.translate_translate, SkewGluing.translate_translate, add_assoc]

variable {ω : MarkedInner} {D : Diagram}

/-- The generic southeast bits at the residues do not depend on the outer. -/
theorem gB_compose_eq (hl : ω.IsLegalNonempty) {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') {a : ℕ} (ha : a < ω.period.toNat) :
    gB (ω.compose D) a = gB (ω.compose D') a := by
  unfold gB
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [h0, if_false]
    rw [← FoldSupplied.wordB_E_eq_compose hl hD (k := a) (by omega) ha,
      ← FoldSupplied.wordB_E_eq_compose hl hD' (k := a) (by omega) ha]

/-- The generic northwest bits at the residues do not depend on the outer. -/
theorem gA_compose_eq (hl : ω.IsLegalNonempty) {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') {a : ℕ} (ha : a < ω.period.toNat) :
    gA (ω.compose D) a = gA (ω.compose D') a := by
  unfold gA
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [h0, if_false]
    rw [← FoldSupplied.wordA_E_eq_compose hl hD (k := a) (by omega) ha,
      ← FoldSupplied.wordA_E_eq_compose hl hD' (k := a) (by omega) ha]

/-- A generic bit at a residue is a bit. -/
theorem gB_bit (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D) {a : ℕ}
    (ha : a < ω.period.toNat) : gB (ω.compose D) a = 0 ∨ gB (ω.compose D) a = 1 := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hwd := SkewGluing.ordFold_wordData_wA_wB hP
  have hN := hl.span_compose_nat hD
  have := Nat.mul_le_mul_right ω.period.toNat hD2
  unfold gB
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [h0, if_false]; exact (hwd.bits a (by omega) (by omega)).2

theorem gA_bit (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D) {a : ℕ}
    (ha : a < ω.period.toNat) : gA (ω.compose D) a = 0 ∨ gA (ω.compose D) a = 1 := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hwd := SkewGluing.ordFold_wordData_wA_wB hP
  have hN := hl.span_compose_nat hD
  have := Nat.mul_le_mul_right ω.period.toNat hD2
  unfold gA
  by_cases h0 : a = 0
  · simp [h0]
  · simp only [h0, if_false]; exact (hwd.bits a (by omega) (by omega)).1

/-- **Distinct phases, case (a).** -/
theorem coreUniform_a_distinct (hl : ω.IsLegalNonempty) (hca : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) (hst : s ≠ t) :
    ∃ γ : Bool, CoreUniform ω (fun D => if γ then antitranspose D else D) := by
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have htp : t.toNat < ω.period.toNat := by omega
  have hsp : s.toNat < ω.period.toNat := by omega
  obtain ⟨D0, hD0, hD02⟩ := exists_span_two
  have eB : ∀ D, IsConnectedSkew D → gB (ω.compose D) t.toNat = gB (ω.compose D0) t.toNat :=
    fun D hD => gB_compose_eq hl hD hD0 htp
  have eA : ∀ D, IsConnectedSkew D → gA (ω.compose D) s.toNat = gA (ω.compose D0) s.toNat :=
    fun D hD => gA_compose_eq hl hD hD0 hsp
  -- the mixed core cases carry `D` when `t < s` and `AT(D)` otherwise
  have hif : ∀ D : Diagram, (if t < s then D else antitranspose D) =
      (if decide ¬ t < s then antitranspose D else D) := by
    intro D; by_cases h : t < s <;> simp [h]
  rcases gB_bit hl hD0 hD02 htp with hb | hb <;> rcases gA_bit hl hD0 hD02 hsp with ha | ha
  · refine ⟨false, coreUniform_of_charts .a _ fun D hD hD2 => ?_⟩
    obtain ⟨ψ, a1, a2, a3, a4, -, a6, a7, a8⟩ := core_chart_a_full hl hD hD2 hca hph hst
      (by rw [eB D hD]; exact hb) (by rw [eA D hD]; exact ha)
    exact ⟨ψ, a1, a2, a3, a6, a4, a7, by simpa using a8⟩
  · refine ⟨decide ¬ t < s, coreUniform_of_charts .d _ fun D hD hD2 => ?_⟩
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6, ⟨u, hu⟩⟩ := core_chart_d_full hl hD hD2 hca hph hst
      (by rw [eB D hD]; exact hb) (by rw [eA D hD]; exact ha)
    exact ⟨ψ, a1, a2, a3, a5, a4, a6, u, by rw [hu, hif]⟩
  · refine ⟨decide ¬ t < s, coreUniform_of_charts .c _ fun D hD hD2 => ?_⟩
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6, ⟨u, hu⟩⟩ := core_chart_c_full hl hD hD2 hca hph hst
      (by rw [eB D hD]; exact hb) (by rw [eA D hD]; exact ha)
    exact ⟨ψ, a1, a2, a3, a5, a4, a6, u, by rw [hu, hif]⟩
  · refine ⟨false, coreUniform_of_charts .b _ fun D hD hD2 => ?_⟩
    obtain ⟨ψ, a1, a2, a3, a4, -, a6, a7, a8⟩ := core_chart_b_full hl hD hD2 hca hph hst
      (by rw [eB D hD]; exact hb) (by rw [eA D hD]; exact ha)
    exact ⟨ψ, a1, a2, a3, a6, a4, a7, by simpa using a8⟩

/-- **Case (d)**: the outer is retained. -/
theorem coreUniform_d (hl : ω.IsLegalNonempty) (hcd : ω.case = .d) : CoreUniform ω id := by
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have htp : t.toNat < ω.period.toNat := by omega
  have hsp : s.toNat < ω.period.toNat := by omega
  obtain ⟨D0, hD0, hD02⟩ := exists_span_two
  have eB : ∀ D, IsConnectedSkew D → ∀ a, a < ω.period.toNat →
      gB (ω.compose D) a = gB (ω.compose D0) a := fun D hD a ha => gB_compose_eq hl hD hD0 ha
  rcases gB_bit hl hD0 hD02 htp with hb | hb <;> rcases gB_bit hl hD0 hD02 hsp with hb' | hb'
  · refine coreUniform_of_charts .d _ fun D hD hD2 => ?_
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6, a7⟩ := core_chart_dd_full hl hD hD2 hcd hph
      (by rw [eB D hD _ htp]; exact hb) (by rw [eB D hD _ hsp]; exact hb')
    exact ⟨ψ, a1, a2, a3, a5, a4, a6, a7⟩
  · refine coreUniform_of_charts .a _ fun D hD hD2 => ?_
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6, a7⟩ := core_chart_d01_full hl hD hD2 hcd hph
      (by rw [eB D hD _ htp]; exact hb) (by rw [eB D hD _ hsp]; exact hb')
    exact ⟨ψ, a1, a2, a3, a5, a4, a6, a7⟩
  · refine coreUniform_of_charts .b _ fun D hD hD2 => ?_
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6, a7⟩ := core_chart_d10_full hl hD hD2 hcd hph
      (by rw [eB D hD _ htp]; exact hb) (by rw [eB D hD _ hsp]; exact hb')
    exact ⟨ψ, a1, a2, a3, a5, a4, a6, a7⟩
  · refine coreUniform_of_charts .c _ fun D hD hD2 => ?_
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6, a7⟩ := core_chart_d11_full hl hD hD2 hcd hph
      (by rw [eB D hD _ htp]; exact hb) (by rw [eB D hD _ hsp]; exact hb')
    exact ⟨ψ, a1, a2, a3, a5, a4, a6, a7⟩

/-- **Coincident phases or empty width, case (a)**: the outer is replaced by its core. -/
theorem coreUniform_a_collapse (hω : ω.IsLegal) (hca : ω.case = .a) (hE2 : 2 ≤ ω.E.card)
    (hk : ω.W = ∅ ∨ ∃ s t, ω.IsPhases s t ∧ s = t) : CoreUniform ω coreDiagram := by
  rcases hk with hW | ⟨s, t, hph, hst⟩
  · have hl : ω.IsLegalEmpty := ⟨hω, hW⟩
    refine coreUniform_of_charts .a _ fun D hD hD2 => ?_
    obtain ⟨ψ, a1, a2, a3, a4, a5, a6⟩ := core_chart_empty_full hl hE2 hD hD2
    have hψ : ψ.ω.IsLegalEmpty := ⟨a1.2.2.2, a4⟩
    refine ⟨ψ, a1, a2, a3, ?_, hψ.case_a, a5, a6⟩
    have x : ψ.ω.width = 0 := by simp [MarkedInner.width, span, contents, a4]
    have y : ω.width = 0 := by simp [MarkedInner.width, span, contents, hW]
    rw [x, y]
  · have hW : ω.W.Nonempty := by
      obtain ⟨hs1, hs2, -⟩ := hph
      by_contra hcon
      have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
      unfold MarkedInner.widthZ at hs2
      omega
    have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
    refine coreUniform_of_charts .a _ fun D hD hD2 => ?_
    obtain ⟨ψ, a1, a2, a3, a4, -, a6, a7, a8⟩ := core_chart_coin_full hl hD hD2 hca hph hst
    exact ⟨ψ, a1, a2, a3, a6, a4, a7, a8⟩

/-- Antitransposition of an ordinary mark leaves the core composites unchanged. -/
theorem CoreUniform.of_anti (hω : ω.IsLegal) (hW : ω.W.Nonempty) (hord : ¬ ω.case.IsMixed)
    {f : Diagram → Diagram} (h : CoreUniform ω.anti f) : CoreUniform ω f := by
  obtain ⟨ω₀, h1, h2, h3, h4, h5⟩ := h
  have hE : IsConnectedSkew ω.E := hω.1.1
  refine ⟨ω₀, h1, ?_, ?_, ?_, fun D hD hD2 => ?_⟩
  · rw [h2, anti_E, coreDiagram_antitranspose hE]
  · rw [h3, period_anti]
  · rw [h4, width_anti]
  · obtain ⟨v, hv⟩ := h5 D hD hD2
    refine ⟨v, ?_⟩
    rw [← coreDiagram_antitranspose (hω.isConnectedSkew_compose hD),
      antitranspose_compose hord hD.2.1, hv]

/-- Rotation of a mark carries one core mark to another, when the outer is retained. -/
theorem CoreUniform.of_rotate (hω : ω.IsLegal) (h : CoreUniform ω.rotate id) :
    CoreUniform ω id := by
  obtain ⟨ω₀, h1, h2, h3, h4, h5⟩ := h
  have hE : IsConnectedSkew ω.E := hω.1.1
  obtain ⟨u, hu⟩ := coreDiagram_rotate hE
  have hE0 : ω₀.rotate.E = translate (-u) (coreDiagram ω.E) := by
    change rotate ω₀.E = _
    rw [h2]
    change rotate (coreDiagram (rotate ω.E)) = _
    rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate]
  refine ⟨ω₀.rotate.translate u, isLegal_translate _ (isLegal_rotate h1), ?_, ?_, ?_,
    fun D hD hD2 => ?_⟩
  · rw [translate_E, hE0, SkewGluing.translate_translate, add_neg_cancel,
      SkewGluing.translate_zero]
  · rw [period_translate, period_rotate, h3, period_rotate]
  · rw [width_translate, width_rotate, h4, width_rotate]
  · have hDR : IsConnectedSkew (rotate D) := isConnectedSkew_rotate hD
    have hY : IsConnectedSkew (ω.rotate.compose (rotate D)) :=
      (isLegal_rotate hω).isConnectedSkew_compose hDR
    obtain ⟨v, hv⟩ := h5 (rotate D) hDR (by rw [span_rotate]; exact hD2)
    obtain ⟨u1, hu1⟩ := coreDiagram_rotate hY
    have hF : ω.compose D = rotate (ω.rotate.compose (rotate D)) := by
      rw [rotate_compose hD.2.1 ω, SkewGluing.rotate_rotate]
    have hR : rotate (ω₀.compose (rotate D)) = ω₀.rotate.compose D := by
      have := rotate_compose hDR.2.1 ω₀
      rw [SkewGluing.rotate_rotate] at this
      exact this.symm
    refine ⟨u1 + -v + -u, ?_⟩
    rw [hF, hu1, hv, id, rotate_translate_eq, hR, compose_translate,
      SkewGluing.translate_translate, SkewGluing.translate_translate, neg_add_cancel_right]
    rfl

/-- **Distinct phases, every case.** -/
theorem coreUniform_distinct (hl : ω.IsLegalNonempty) {s t : ℤ} (hph : ω.IsPhases s t)
    (hst : s ≠ t) : ∃ γ : Bool, CoreUniform ω (fun D => if γ then antitranspose D else D) := by
  have hid : (fun D : Diagram => if false = true then antitranspose D else D) = id := by
    funext D; simp
  cases hc : ω.case
  · exact coreUniform_a_distinct hl hc hph hst
  · have hord : ¬ ω.case.IsMixed := by simp [hc, AttachCase.IsMixed]
    have hla : ω.anti.IsLegalNonempty := ⟨isLegal_anti hl.1 hl.2, by
      change (antitranspose ω.W).Nonempty; exact antitranspose_nonempty_iff.mpr hl.2⟩
    have hca : ω.anti.case = .a := by rw [anti_case, hc]; rfl
    obtain ⟨γ, hγ⟩ := coreUniform_a_distinct hla hca (hl.isPhases_anti hph) hst
    exact ⟨γ, hγ.of_anti hl.1 hl.2 hord⟩
  · have hlr := hl.rotate
    have hcd : ω.rotate.case = .d := by
      change ω.case.rotate = .d; rw [hc]; rfl
    exact ⟨false, by rw [hid]; exact (coreUniform_d hlr hcd).of_rotate hl.1⟩
  · exact ⟨false, by rw [hid]; exact coreUniform_d hl hc⟩

/-- **Coincident phases or empty width, every case.** -/
theorem coreUniform_collapse (hω : ω.IsLegal) (hE2 : 2 ≤ ω.E.card)
    (hk : ω.W = ∅ ∨ ∃ s t, ω.IsPhases s t ∧ s = t) : CoreUniform ω coreDiagram := by
  rcases hk with hW | ⟨s, t, hph, hst⟩
  · exact coreUniform_a_collapse hω (IsLegalEmpty.case_a ⟨hω, hW⟩) hE2 (Or.inl hW)
  · have hW : ω.W.Nonempty := by
      obtain ⟨hs1, hs2, -⟩ := hph
      by_contra hcon
      have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
      unfold MarkedInner.widthZ at hs2
      omega
    have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
    have hord : ¬ ω.case.IsMixed := by
      intro hm
      have := hl.phases_lt hm hph
      omega
    cases hc : ω.case
    · exact coreUniform_a_collapse hω hc hE2 (Or.inr ⟨s, t, hph, hst⟩)
    · have hla : ω.anti.IsLegalNonempty := ⟨isLegal_anti hl.1 hl.2, by
        change (antitranspose ω.W).Nonempty; exact antitranspose_nonempty_iff.mpr hl.2⟩
      have hca : ω.anti.case = .a := by rw [anti_case, hc]; rfl
      have hE2' : 2 ≤ ω.anti.E.card := by
        rw [anti_E]
        rwa [card_antitranspose]
      exact (coreUniform_a_collapse hla.1 hca hE2'
        (Or.inr ⟨s, t, hl.isPhases_anti hph, hst⟩)).of_anti hω hl.2 hord
    · exact absurd (by simp [hc, AttachCase.IsMixed]) hord
    · exact absurd (by simp [hc, AttachCase.IsMixed]) hord

/-- Phases are unique. -/
theorem IsPhases.unique (hl : ω.IsLegalNonempty) {s t s' t' : ℤ} (h : ω.IsPhases s t)
    (h' : ω.IsPhases s' t') : s = s' ∧ t = t' := by
  obtain ⟨a1, a2⟩ := phase_eq hl h
  obtain ⟨b1, b2⟩ := phase_eq hl h'
  exact ⟨a1.symm.trans b1, a2.symm.trans b2⟩

/-- **`lem:marked-core`**, packaged: one core mark serves every outer. -/
theorem markedCore (hE2 : 2 ≤ ω.E.card) : MarkedCore ω := by
  intro hω
  by_cases hW : ω.W = ∅
  · obtain ⟨ω₀, h1, h2, h3, h4, h5⟩ := coreUniform_collapse hω hE2 (Or.inl hW)
    refine ⟨ω₀, h1, h2, h3, h4, fun s t hph _ => ?_, fun D hD hD2 _ => h5 D hD hD2⟩
    obtain ⟨hs1, hs2, -⟩ := hph
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    unfold MarkedInner.widthZ at hs2
    omega
  · have hl : ω.IsLegalNonempty := ⟨hω, Finset.nonempty_iff_ne_empty.mpr hW⟩
    obtain ⟨s, t, hph⟩ := hl.exists_phases
    by_cases hst : s = t
    · obtain ⟨ω₀, h1, h2, h3, h4, h5⟩ := coreUniform_collapse hω hE2 (Or.inr ⟨s, t, hph, hst⟩)
      refine ⟨ω₀, h1, h2, h3, h4, fun s' t' hph' hst' => ?_, fun D hD hD2 _ => h5 D hD hD2⟩
      obtain ⟨e1, e2⟩ := IsPhases.unique hl hph hph'
      exact absurd (e1.symm.trans (hst.trans e2)) hst'
    · obtain ⟨γ, ω₀, h1, h2, h3, h4, h5⟩ := coreUniform_distinct hl hph hst
      refine ⟨ω₀, h1, h2, h3, h4, fun _ _ _ _ => ⟨γ, h5⟩, fun D hD hD2 hk => ?_⟩
      rcases hk with hk | ⟨s', t', hph', hst'⟩
      · exact absurd hk hW
      · obtain ⟨e1, e2⟩ := IsPhases.unique hl hph hph'
        exact absurd (e1.trans (hst'.trans e2.symm)) hst

end SkewRibbonPeriod
