/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymAllPinsExports
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerCount
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerProps
import SkewRestorationBash.Exit.TwoTailSpRibbonOrdinaryAsymCornerBits
import SkewRestorationBash.Exit.RibbonOrdinaryAsymAllPinsPlain
import SkewRestorationBash.Exit.RibbonOrdinaryAsymPinAssembly
import SkewRestorationBash.Exit.RibbonOrdinaryAsymWindowRecog
import SkewRestorationBash.Exit.RibbonOrdinaryAsymLiveWindow
import SkewRestorationBash.Exit.RibbonOrdinaryAsymCornerRefl

/-!
# The live windows of the spanning-zero sector carry the words of one diagram

In each reading, every window whose corner is the live pole carries, at its pin, the closed words
of one connected diagram `U` of the span of the mark (up to translation).  The reference is a live
pin among `j` and `span D - j`, where the exports of both pins share the cap gauge residue and the
source series.

Sorry-free.
-/

open scoped Matrix Polynomial

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction

/-- The window head data at a live pin, with the live corner as the occupancy condition. -/
theorem tts_live_window_words_of_exports {n : ℕ} {L : Type*} [Field L]
    [Algebra L PhysicalCoframeField] (D : NoTailRead n) (p w k : ℕ) (gres S : PowerSeries L)
    {mj : ℕ} (Uj : SkewCofactorIndependence.BetaDiagram (mj + 1))
    (hj : WindowExportData w gres S mj Uj) (P : Prop)
    (hex : P →
      ∃ (m : ℕ) (U : SkewCofactorIndependence.BetaDiagram (m + 1))
        (h : WindowExportData w gres S m U),
        ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw (betaRealize U h.connected) c ∧
          Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw (betaRealize U h.connected) c) :
    P → ∃ (V : Diagram) (u : ℤ × ℤ), IsConnectedSkew V ∧ V = translate u (betaRealize Uj hj.connected) ∧
      ∀ c : ℕ, c ≤ w → Xw D.diagram ((k * p + c : ℕ) : ℤ) = Xw V c ∧
        Yw D.diagram ((k * p + c : ℕ) : ℤ) = Yw V c := by
  intro hP
  obtain ⟨m, U, h, hwords⟩ := hex hP
  have hV := betaRealize_connected U h.connected
  have hspan := betaRealize_span_eq U h.connected h.span_eq
  have hwhole : cellSchur (betaRealize U h.connected) = cellSchur (betaRealize Uj hj.connected) :=
    realized_heads_schur_eq U h.connected Uj hj.connected h.Rs h.Ls hj.Rs hj.Ls S
      h.span_eq hj.span_eq h.hR h.hL hj.hR hj.hL h.hP hj.hP
  have hT : SkewRibbonPeriod.TruncEq (w + 1) (cellPhysicalCoframe (betaRealize U h.connected))
      (cellPhysicalCoframe (betaRealize Uj hj.connected)) := by
    intro t ht
    rw [betaRealize_coframe, betaRealize_coframe]
    have coef : ∀ Rs : PowerSeries L,
        PowerSeries.trunc (w + 1) gres = PowerSeries.trunc (w + 1) Rs →
        PowerSeries.coeff t gres = PowerSeries.coeff t Rs := fun Rs hh => by
      have := congrArg (fun q : Polynomial L => q.coeff t) hh
      simpa [PowerSeries.coeff_trunc, ht] using this
    rw [← h.hR t (by omega), ← hj.hR t (by omega), ← coef h.Rs h.hg, ← coef hj.Rs hj.hg]
  obtain ⟨u, hu⟩ := head_recognition hV (betaRealize_connected Uj hj.connected) hwhole (v := w)
    hspan.le (fun t ht => hT t (by omega))
  exact ⟨betaRealize U h.connected, u, hV, hu, hwords⟩

open Classical in
/-- **Every live window of the mate carries the words of one diagram.**  In each reading `σ` of the
mate there is a connected diagram `U` of the span of the mark such that, at every interior pin `k`
where the reading's live-pole corner bit is set, the closed words of the window at `k p` are those
of a translate of `U`. -/
theorem tts_live_window_words_all_pins {χ : Chart} {N : ℕ} {s t : ℤ} {H : Diagram}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hEq : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hSrc : ∀ (hF : IsConnectedSkew (χ.ω.compose χ.D)),
      TTSourceCornerBitsAreLive χ.ω.W (χ.ω.compose χ.D) χ.D hF hNF χ.ω.period.toNat χ.ω.width
        (span χ.D))
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hAs : ordinarySourceLiveBit χ.D j ≠ ordinarySourceLiveBit (rotate χ.D) j)
    (α : markedCapLowerField χ.ω.width)
    (hα : noTailTopEval χ.ω.width (X - C α) = noTailPanelMonic (cellProfile χ.ω.W).2) :
    ∀ σ : Bool, ∃ U : Diagram, IsConnectedSkew U ∧ span U = χ.ω.width ∧
      ∀ k, 0 < k → k < span χ.D →
        ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = true →
        ∃ (u : ℤ × ℤ), ∀ c : ℕ, c ≤ χ.ω.width →
          Xw (oneTailOriginalRead H hH hNH σ).diagram ((k * χ.ω.period.toNat + c : ℕ) : ℤ) =
            Xw (translate u U) c ∧
          Yw (oneTailOriginalRead H hH hNH σ).diagram ((k * χ.ω.period.toNat + c : ℕ) : ℤ) =
            Yw (translate u U) c := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hgrid := ordinary_one_tail_original_grid hχ hW hI hH hEq
  dsimp only at hgrid
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ := hgrid
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by omega
  have hM0 : 0 < span χ.D := by omega
  have hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cH.2 0 hM0
  have hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cHr.2 0 hM0
  obtain ⟨S₀, hS₀, hexp⟩ := tts_pin_exports_all_pins hχ hW hHH hI hH hEq hph hTT hNF hNH hSrc hj hjM
    hAs α hα hd₀ hd₁
  have hWc := hω.nonemptyMark.2.1
  have hαt : α = ttAlpha χ.ω.W χ.ω.width :=
    root_unique hw0 hα (ttAlpha_spec hWc hw0 rfl)
  have hbit : ∀ (σ : Bool) (k : ℕ),
      ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k = true ↔
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k 0
        (Fin.last χ.ω.width) = -(noTailTopEval χ.ω.width (X - C α))⁻¹ := by
    intro σ k
    unfold ttCornerBit
    rw [hαt]
    simp
  have hm := tts_ordinary_cornerBits_match χ.ω.W hF hH hEq hNF hNH hN hw0 hpw cF cFr cH cHr
  have hmj : 0 < span χ.D - j := by omega
  have hmjM : span χ.D - j < span χ.D := by omega
  have hrefl := tts_cornerBits_reflect_of_cornerReflection χ.ω.W
    (ordinaryCornerReflection_of_grid hH hNH hN hw0 hpw cH cHr)
  have hcard := tts_corner_card_eq χ.ω.W (oneTailOriginalRead H hH hNH)
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF) χ.ω.period.toNat χ.ω.width (span χ.D) j hj
    hjM hm
  have hb0 := hSrc hF false j hj hjM
  have hb1 := hSrc hF true j hj hjM
  have hne : ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
      χ.ω.period.toNat χ.ω.width j ≠ ttCornerBit χ.ω.W
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) χ.ω.period.toNat χ.ω.width j := by
    have h0 : ttReadingCornerBits χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width false j = sourceBits χ.D false j := hb0
    have h1 : ttReadingCornerBits χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF)
        χ.ω.period.toNat χ.ω.width true j = sourceBits χ.D true j := hb1
    intro h
    exact hAs (by simpa [sourceBits] using (h0.symm.trans (h.trans h1)))
  have hone : ∃ σ' : Bool, ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ') χ.ω.period.toNat
      χ.ω.width j = true := by
    have hpos : 0 < (Finset.univ.filter fun σ : Bool =>
        ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j =
          true).card := by
      rw [hcard]
      revert hne
      cases ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
          χ.ω.period.toNat χ.ω.width j <;>
      cases ttCornerBit χ.ω.W (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
          χ.ω.period.toNat χ.ω.width j <;> simp
    obtain ⟨σ', hσ'⟩ := Finset.card_pos.mp hpos
    exact ⟨σ', (Finset.mem_filter.mp hσ').2⟩
  have href : ∀ σ : Bool, ∃ r, (0 < r ∧ r < span χ.D) ∧
      ttCornerBit χ.ω.W (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width r = true := by
    intro σ
    obtain ⟨σ', hσ'⟩ := hone
    by_cases hσ : σ = σ'
    · subst hσ; exact ⟨j, ⟨hj, hjM⟩, hσ'⟩
    · refine ⟨span χ.D - j, ⟨hmj, hmjM⟩, ?_⟩
      have hσσ : σ = !σ' := by cases σ <;> cases σ' <;> simp_all
      have hr' : span χ.D - (span χ.D - j) = j := by omega
      cases σ' <;> subst hσσ
      · have h := hrefl (span χ.D - j) hmj hmjM
        rw [hr'] at h
        simpa [ttReadingCornerBits] using h.trans hσ'
      · have h := hrefl j hj hjM
        simpa [ttReadingCornerBits] using h.symm.trans hσ'
  intro σ
  obtain ⟨r, ⟨hr0, hrM⟩, hrb⟩ := href σ
  cases σ
  · obtain ⟨m, Uj, hj', hjw⟩ := (hexp r hr0 hrM).1 ((hbit false r).mp hrb)
    refine ⟨betaRealize Uj hj'.connected, betaRealize_connected Uj hj'.connected,
      betaRealize_span_eq Uj hj'.connected hj'.span_eq, fun k hk hkM hkb => ?_⟩
    obtain ⟨V, u, hV, hu, hw⟩ := tts_live_window_words_of_exports
      (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width k _ S₀ Uj hj' _
      (fun h => (hexp k hk hkM).1 h) ((hbit false k).mp hkb)
    refine ⟨u, fun c hc => ?_⟩
    have := hw c hc
    rw [hu] at this
    exact this
  · obtain ⟨m, Uj, hj', hjw⟩ := (hexp r hr0 hrM).2 ((hbit true r).mp hrb)
    refine ⟨betaRealize Uj hj'.connected, betaRealize_connected Uj hj'.connected,
      betaRealize_span_eq Uj hj'.connected hj'.span_eq, fun k hk hkM hkb => ?_⟩
    obtain ⟨V, u, hV, hu, hw⟩ := tts_live_window_words_of_exports
      (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width k _ S₀ Uj hj' _
      (fun h => (hexp k hk hkM).2 h) ((hbit true k).mp hkb)
    refine ⟨u, fun c hc => ?_⟩
    have := hw c hc
    rw [hu] at this
    exact this

end SkewRestorationBash
