-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseMatchProof.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseMatchProof.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositivePhaseMatchProof.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositivePhaseUniqRecurse
import SkewRibbonPeriod.Aligned.LiftSection.PositivePhaseOfLiteral

/-!
# The phase of a transport of the fine mark is the residue phase of the source

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): `PositivePhaseMatch`,
unconditionally.

The core charts of the two parents satisfy the hypotheses of `prop:class-quotient`
(`positive_core_pair`).  The first window of the source `E` against the inner of a transport
`ν ∈ {η, η*}` passes to the cores (`firstWin_core`), and the residue quotient of `E` at the residue
phase `τ` passes to the residue quotient of its core by the core of the quotient diagram
(`residueQuotient_core`).  `posUniq` then gives `τ` equal to the phase of the core mark
`ψ'.ω` (for `ν = η`) or of its half-turn (for `ν = η*`), which is the phase of `ν`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor SkewGluing.MarkedInner

/-- **The first window passes to the cores.** -/
theorem firstWin_core {E U : Diagram} (hE : IsConnectedSkew E) (hU : IsConnectedSkew U) {q : ℤ}
    (h : FirstWin E U q) : FirstWin (coreDiagram E) (coreDiagram U) q := by
  rw [FirstWin, betaX_coreDiagram hE, betaX_coreDiagram hU, betaY_coreDiagram hE,
    betaY_coreDiagram hU]
  refine ⟨fun x hx h0 hlt => ?_, fun y hy hlt => ?_⟩
  · rw [Finset.mem_sdiff] at hx ⊢
    refine ⟨h.1 x hx.1 h0 hlt, fun hyU => hx.2 (h.2 x hyU hlt)⟩
  · rw [Finset.mem_sdiff] at hy ⊢
    refine ⟨h.2 y hy.1 hlt, fun hxE => hy.2 ?_⟩
    have := (betaX_bounds hE hxE).1
    exact h.1 y hxE this hlt

/-- The first window is invariant under translating either diagram. -/
theorem firstWin_translate {E U : Diagram} (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    (v w : ℤ × ℤ) {q : ℤ} : FirstWin (translate v E) (translate w U) q ↔ FirstWin E U q := by
  unfold FirstWin
  simp only [mem_betaX_translate hE, mem_betaX_translate hU, mem_betaY_translate hE,
    mem_betaY_translate hU]

/-- **The residue quotient passes to the cores.** -/
theorem residueQuotient_core {E J : Diagram} {q ρ : ℤ} (hq : q ≠ 0) (hE : IsConnectedSkew E)
    (hJ : IsConnectedSkew J) (h : ResidueQuotient E q ρ J) :
    ResidueQuotient (coreDiagram E) q ρ (coreDiagram J) := by
  rw [ResidueQuotient, betaX_coreDiagram hE, betaX_coreDiagram hJ, betaY_coreDiagram hE,
    betaY_coreDiagram hJ]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · constructor
    · rintro ⟨hx, hd⟩
      rw [Finset.mem_sdiff] at hx
      obtain ⟨x', hx', e⟩ := (h.1 x).1 ⟨hx.1, hd⟩
      refine ⟨x', Finset.mem_sdiff.2 ⟨hx', fun hy' => hx.2 ?_⟩, e⟩
      exact ((h.2 x).2 ⟨x', hy', e⟩).1
    · rintro ⟨x', hx', rfl⟩
      rw [Finset.mem_sdiff] at hx'
      have hxE := ((h.1 (q * x' + ρ)).2 ⟨x', hx'.1, rfl⟩).1
      refine ⟨Finset.mem_sdiff.2 ⟨hxE, fun hyE => hx'.2 ?_⟩, ⟨x', by ring⟩⟩
      obtain ⟨y', hy', e⟩ := (h.2 (q * x' + ρ)).1 ⟨hyE, ⟨x', by ring⟩⟩
      have : y' = x' := mul_left_cancel₀ hq (by linarith)
      exact this ▸ hy'
  · constructor
    · rintro ⟨hy, hd⟩
      rw [Finset.mem_sdiff] at hy
      obtain ⟨y', hy', e⟩ := (h.2 y).1 ⟨hy.1, hd⟩
      refine ⟨y', Finset.mem_sdiff.2 ⟨hy', fun hx' => hy.2 ?_⟩, e⟩
      exact ((h.1 y).2 ⟨y', hx', e⟩).1
    · rintro ⟨y', hy', rfl⟩
      rw [Finset.mem_sdiff] at hy'
      have hyE := ((h.2 (q * y' + ρ)).2 ⟨y', hy'.1, rfl⟩).1
      refine ⟨Finset.mem_sdiff.2 ⟨hyE, fun hxE => hy'.2 ?_⟩, ⟨y', by ring⟩⟩
      obtain ⟨x', hx', e⟩ := (h.1 (q * y' + ρ)).1 ⟨hxE, ⟨y', by ring⟩⟩
      have : x' = y' := mul_left_cancel₀ hq (by linarith)
      exact this ▸ hx'

/-- **The core charts of the two parents of a positive coincident comparison.** -/
theorem positive_core_pair {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    {k b u : ℕ} (hJB : JointBelow n) (hn : F.card = n) (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hk : 2 ≤ k) (hp : χ.period = k * χ'.period)
    (hw : χ.ω.width = b * χ'.period.toNat + u) (hu' : χ'.ω.width = u) (hbk : b < k)
    (hu : 0 < u) (hca : χ'.ω.case = .a) {s : ℤ}
    (hph : χ'.ω.IsPhases s s) :
    ∃ ψ ψ' : Chart, QuotientHyp n ψ ψ' k b ∧ ψ'.ω.IsLegalNonempty ∧ ψ'.ω.case = .a ∧
      ψ'.ω.IsPhases s s ∧
      ψ'.period = χ'.period ∧ ψ'.ω.width = u ∧
      (∃ uE, ψ.ω.E = translate uE (coreDiagram χ.ω.E)) ∧
      (∃ u', ψ'.ω.E = translate u' (coreDiagram χ'.ω.E)) := by
  have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
  have hHc : IsConnectedSkew H := connected_of_isChartOf hχ' hH
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  have hWne : χ'.ω.W.Nonempty := by
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    omega
  have hl : χ'.ω.IsLegalNonempty := ⟨hηl, hWne⟩
  have hCspan : 2 ≤ span χ'.D := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  obtain ⟨ψ', h1', h2', h3', h4', h5', h6', h7', h8', h9'⟩ :=
    core_chart_coin_phases hl hχ'.1 hCspan hca hph rfl
  have hcoreH : coreDiagram H = coreDiagram χ'.parent := by
    obtain ⟨tH, htH⟩ := hH
    rw [htH]; exact coreDiagram_translate (connected_of_chart_parent hχ') tH
  have hψ'H : ψ'.IsChartOf (coreDiagram H) := by
    obtain ⟨t, ht⟩ := h2'
    exact ⟨t, by rw [hcoreH]; exact ht⟩
  obtain ⟨ψ, hψ, hψF, hψp, hψw, -, ⟨uE, huE⟩⟩ := core_chart_of_any hχ
  have hcoreF : coreDiagram F = coreDiagram χ.parent := by
    obtain ⟨tF, htF⟩ := hF
    rw [htF]; exact coreDiagram_translate (connected_of_chart_parent hχ) tF
  rw [← hcoreF] at hψF
  have hsc : cellSchur (coreDiagram F) = cellSchur (coreDiagram H) :=
    cellSchur_coreDiagram_eq hFc hHc hs
  have hpar : ∀ {X : Diagram} {φ : Chart}, φ.IsChartOf X → cellSchur φ.parent = cellSchur X := by
    intro X φ hφ
    obtain ⟨t, rfl⟩ := hφ
    rw [cellSchur_translate]
  have hcardpar : ψ.parent.card = n := by
    obtain ⟨t, ht⟩ := hψF
    have h1 := congrArg Finset.card ht
    rw [card_coreDiagram hFc, SkewGluing.card_translate] at h1
    omega
  have hzF := zeroFreeDiagram_coreDiagram hFc
  have hcardF : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact hn
  have hfull : FullFibers (cellSchur ψ.parent) := by
    rw [hpar hψF]
    have hroot : HasProperChart (coreDiagram F) := ⟨ψ, hψ, hψF⟩
    rcases core_full (by rw [hcardF]; exact hJB) hzF with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd hroot hno
    · exact fullFibers_of_fullFiberClass (coreDiagram_isConnectedSkew hFc) h hroot
  have hq0 : 0 < χ'.period := hηl.period_pos
  have hψ'per : ψ'.period = χ'.period := h3'
  have hqZ : (χ'.period.toNat : ℤ) = χ'.period := hχ'.period_toNat
  have hQ : QuotientHyp n ψ ψ' k b := by
    refine ⟨hψ, h1', hcardpar.le, by rw [hpar hψF, hpar hψ'H]; exact hsc, hfull, hk,
      by rw [hψp, hψ'per]; exact hp, hbk, ?_⟩
    rw [hψw, hψ'per, hw, h6', hu']
    push_cast
    rw [hqZ]
  exact ⟨ψ, ψ', hQ, ⟨h1'.2.2.2, h5'⟩, h4', h9', hψ'per, by rw [h6', hu'], ⟨uE, huE⟩, h7'⟩

/-- **`PositivePhaseMatch`**: a transport of the fine mark whose first end window holds against the
source has the residue phase of the source as its phase. -/
theorem positivePhaseMatch : PositivePhaseMatch := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc hu hca τ J hph ν hν hνl hνp hX hY
  obtain ⟨hJL, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu', hbk, huq⟩ := hyp
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  obtain ⟨hl, s, hphη⟩ := coincident_of_not_distinct hηl (by rw [hu']; exact hu) hdist
  obtain ⟨ψ, ψ', hQ, hψ'l, hψ'c, hψ'ph, hψ'per, hψ'w, ⟨uE, huE⟩, ⟨u', hu'E⟩⟩ :=
    positive_core_pair hJL.toJointBelow hn hχ hχ' hF hH hs hk hp hw hu' hbk hu hca hphη
  have hqZ : (χ'.period.toNat : ℤ) = χ'.period := hχ'.period_toNat
  have hq0 : 0 < χ'.period.toNat := by
    have := hph.tau_pos; have := hph.tau_lt; have := hph.width_lt; omega
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  have hU : IsConnectedSkew χ'.ω.E := hηl.1.1
  have hJc : IsConnectedSkew J := hph.connJ
  have hcoreE : IsConnectedSkew (coreDiagram χ.ω.E) := coreDiagram_isConnectedSkew hE
  have hcoreU : IsConnectedSkew (coreDiagram χ'.ω.E) := coreDiagram_isConnectedSkew hU
  have hQcls : ResidueQuotient ψ.ω.E ψ'.period (τ : ℤ) (coreDiagram J) := by
    have h1 := residueQuotient_core (q := (χ'.period.toNat : ℤ)) (by exact_mod_cast hq0.ne') hE
      hJc hph.quot
    rw [huE, hψ'per, ← hqZ]
    exact ⟨fun x => by rw [mem_betaX_translate hcoreE]; exact h1.1 x,
      fun y => by rw [mem_betaY_translate hcoreE]; exact h1.2 y⟩
  have key : ∀ (ψ₂ : Chart) (σ₂ : ℤ), QuotientHyp n ψ ψ₂ k b → CoinA ψ₂.ω σ₂ →
      FirstWin ψ.ω.E ψ₂.ω.E ψ₂.period → ψ₂.ω.width = u → ψ₂.period = ψ'.period →
      (τ : ℤ) = σ₂ := by
    intro ψ₂ σ₂ hQ₂ hc₂ hfw hw₂ hper₂
    refine posUniq hJL.toJointBelow hQ₂ σ₂ hc₂ hfw (τ : ℤ) (coreDiagram J)
      (coreDiagram_isConnectedSkew hJc) ?_ (Nat.cast_nonneg _) ?_ ?_
    · rw [span_coreDiagram hJc, hph.spanJ]; exact hR
    · rw [hw₂]; exact_mod_cast hph.tau_lt.le
    · rw [hper₂]; exact hQcls
  have hwZ : ψ'.ω.widthZ = χ'.ω.widthZ := by
    change (ψ'.ω.width : ℤ) = χ'.ω.width
    rw [hψ'w, hu']
  rcases hν with rfl | rfl
  · -- the transport is the fine mark itself
    have hfw : FirstWin ψ.ω.E ψ'.ω.E ψ'.period := by
      rw [huE, hu'E, hψ'per]
      refine (firstWin_translate hcoreE hcoreU uE u').2 (firstWin_core hE hU ⟨?_, ?_⟩)
      · intro x hx h0 hlt
        exact hX x hx h0 (by rw [hqZ]; exact hlt)
      · intro y hy hlt
        exact hY y hy (by rw [hqZ]; exact hlt)
    have := key ψ' s hQ ⟨hψ'l.1, Or.inr ⟨hψ'l.2, hψ'c, hψ'ph⟩⟩ hfw hψ'w rfl
    rw [this]; exact hphη
  · -- the transport is the half-turn of the fine mark
    have hQrot : QuotientHyp n ψ ψ'.rotate k b := by
      obtain ⟨hp1, hp2, harea, hsch, hfull, hk', hper, hb', hwd⟩ := hQ
      refine ⟨hp1, hp2.rotate, harea, ?_, hfull, hk', hper, hb', ?_⟩
      · rw [Chart.parent_rotate hp2, cellSchur_rotate]; exact hsch
      · rw [Chart.rotate_ω, MarkedInner.width_rotate]; exact hwd
    have hcoin : CoinA ψ'.rotate.ω (ψ'.ω.widthZ - s) :=
      ⟨isLegal_rotate hψ'l.1, Or.inr ⟨rotate_W_nonempty hψ'l.2,
        by rw [Chart.rotate_ω, rotate_case, hψ'c]; rfl, isPhases_rotate hψ'l hψ'ph⟩⟩
    obtain ⟨w₀, hw₀⟩ := coreDiagram_rotate hU
    have hfw : FirstWin ψ.ω.E ψ'.rotate.ω.E ψ'.rotate.period := by
      have hrc : IsConnectedSkew (rotate (coreDiagram χ'.ω.E)) := isConnectedSkew_rotate hcoreU
      have h1 : FirstWin χ.ω.E (rotate χ'.ω.E) (χ'.period.toNat : ℤ) := ⟨hX, hY⟩
      have h2 := firstWin_core hE (isConnectedSkew_rotate hU) h1
      rw [hw₀] at h2
      have h2' : FirstWin (coreDiagram χ.ω.E) (rotate (coreDiagram χ'.ω.E))
          (χ'.period.toNat : ℤ) :=
        (firstWin_translate hcoreE hrc 0 w₀).1 (by rwa [SkewGluing.translate_zero])
      change FirstWin ψ.ω.E (rotate ψ'.ω.E) ψ'.period
      rw [huE, hu'E, rotate_translate_diagram, hψ'per, ← hqZ]
      exact (firstWin_translate hcoreE hrc uE (-u')).2 h2'
    have := key ψ'.rotate (ψ'.ω.widthZ - s) hQrot hcoin hfw
      (by rw [Chart.rotate_ω, MarkedInner.width_rotate]; exact hψ'w) rfl
    have hrph := isPhases_rotate hl hphη
    rw [← hwZ] at hrph
    rw [this]; exact hrph

/-- **The transported fine mark with its phase**, unconditionally. -/
theorem positiveTransportPhased : PositiveTransportPhased :=
  positiveTransportPhased_of_match positivePhaseMatch

/-- **The core lift**, from the calibration of the positive section on the transported mark.  The
phase match is proved; the calibration is the only remaining input. -/
theorem noncellCoreLift_of_calibrationT (hC : PositiveCalibrationStatementT) : NoncellCoreLift :=
  noncellCoreLift_finalT' positivePhaseMatch hC

end SkewRibbonPeriod
