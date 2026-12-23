-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBBaseline.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBBaseline.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBBaseline.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBLanding
import SkewRibbonRecognition.Completion.LineDeckWaveCur

/-!
# The baseline hypotheses and the wave support conditions of a case-(b) landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:effective-current`.  Source:
`EmptyBaselineHyp` of `Comparison/LandingEmptyHyp.lean` and `waveOK_of_input` of
`Completion/LineDeckWaveCur.lean`, with the case-(a) phase pair `(s, t)` read as `(t, s)` of the
case-(b) phases (see `CaseBWaves`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

theorem caseB_rt_mem_betaX {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .b) {s t : ℤ}
    (hph : μ.IsPhases s t) (hW : μ.W.Nonempty) : μ.period + t ∈ betaX μ.E := by
  obtain ⟨hr, hsp⟩ := period_span hl
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinaryB_phases hl hc hph hW
  obtain ⟨-, -, -, hX⟩ := ordinaryB_slots hl hc hph hW
  rw [mem_betaX_iff_Xw hl.1.1]
  exact ⟨by omega, by omega, hX⟩

/-- The hypotheses of the baseline of a case-(b) landing, at the data `(s, t, r, v, B₀, C₀, Q, β, τ)`. -/
structure EmptyBaselineHypB (L : LandingData) (t s r v : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ)
    (Q β τ : ℕ) where
  o : OriginalMark L
  hcurE : CurrentEq L
  hc : L.μ.case = .b
  hph : L.μ.IsPhases (s : ℤ) (t : ℤ)
  hW : L.μ.W.Nonempty
  hr : (r : ℤ) = L.μ.period
  hv : (v : ℤ) = L.μ.width
  hBinj : Function.Injective B₀
  hCinj : Function.Injective C₀
  hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y
  hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y
  hBset : ∀ x, x ∈ FoldSupplied.mixRowSet L.μ.E r ↔ ∃ b, B₀ b = x
  hCset : ∀ y, y ∈ (FoldSupplied.nativeColSet L.μ.E r).erase s ↔ ∃ c, C₀ c = y
  hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v
  hQ : (Q : ℤ) = L.Q
  hβ : β < r
  hQβ : Q + β = (L.M + τ) * r + t
  hsβ : t ≠ β

section OkB

variable {L : LandingData}

/-- **Every outside input carries its support conditions.** -/
theorem waveOK_of_inputB (o : OriginalMark L) {t s : ℕ} (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hW : L.μ.W.Nonempty)
    (hc : L.μ.case = .b) {r v : ℕ} (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (s : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (a : ℕ) (haM : a ≤ L.M) (i : OutIn L) :
    WaveOK L.M r v t s B₀ C₀ (inKind L i) ((L.M - a) * r + inPos L i) := by
  have hmix : ¬ L.μ.case.IsMixed := by rw [hc]; simp [AttachCase.IsMixed]
  obtain ⟨hs1', hsv', ht0', htv'⟩ := ordinaryB_phases L.legal hc hph hW
  have hs1 : (0 : ℤ) ≤ t := by omega
  have hsv : t ≤ L.μ.width := by omega
  have ht0 : (0 : ℤ) ≤ s := by omega
  have htv : s ≤ L.μ.width := by omega
  have hr1 := (period_span L.legal).1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hvr : v < r := by omega
  have hsvn : t ≤ v := by omega
  have hr0 : 0 < r := by omega
  obtain ⟨hB, hC, hCt, hsB, hBX, hBX1, hCY, hCY1, hrt⟩ :=
    ordinaryB_flags_of_lists L.legal hc hph hW hr hv B₀ C₀ hρ hκ
  have hrsX : ((r + t : ℕ) : ℤ) ∈ betaX L.μ.E := by
    push_cast; rw [hr]; exact caseB_rt_mem_betaX L.legal hc hph hW
  rcases i with p | g
  · refine ⟨fun _ => ⟨fun y q hq => ?_, fun d => ?_⟩, fun h => by simp [inKind] at h⟩
    · exact neutral_hoff (m := ℕ) r v L.M a hr hv hvr B₀ hB hBX hBX1 id y p q hq
    · exact wave_ne_returned L hr hv hsvn hvr hrsX p (L.M - a) d
  · have hk := outIn_kindInputB o hph hW hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inr g)
    simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false] at hk
    obtain ⟨hj0, hjv, hjc⟩ := hk
    refine ⟨fun h => by simp [inKind] at h, fun _ => ⟨fun y y' h1 => ?_, fun y hy hle => ?_⟩⟩
    · exact den_off_coarse L.M r v s a g.val.toNat C₀ hC (by omega) hCt hjc y y' h1
    · exact den_wave_column L.M r v a g.val.toNat B₀ C₀ hlo haM hjv hjc y hy hle

end OkB

end SkewRibbonRecognition.Comparison
