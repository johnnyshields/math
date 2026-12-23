-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedWaveOK.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedWaveOK.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedWaveOK.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.LineDeckWaveCur
import SkewRibbonRecognition.Comparison.LandingMixed4Currents
import SkewRibbonRecognition.Comparison.MixedActualChart

/-!
# The support conditions of an outside input at a mixed landing

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` (`ph:mixed-whole-gradient`):
the conditions under which a formal wave of an outside input of the mixed landing leaves the
chart's coarse columns, letter positions and fixed rows undisturbed.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Endpoints

variable {L : LandingData}

/-- **The support conditions of a wave at the mixed landing.**  A numerator wave misses the fixed
rows read against any record; a denominator wave misses the letter positions `d r + s`, the coarse
columns, and meets every source column of its cutoff. -/
def MixedWaveOK {k' : ℕ} (M r v s t : ℕ) (B₀ C₀ : Fin k' → ℕ) (κ : Bool) (e : ℕ) : Prop :=
  (κ = true → ∀ (y : ℕ) (q : FixIdx M v B₀), y * r ≤ q.1.1.val * r + B₀ q.1.2 →
      q.1.1.val * r + B₀ q.1.2 - y * r ≠ e) ∧
  (κ = false → (∀ d : ℕ, e ≠ d * r + s) ∧
    (∀ y y' : ℕ, y * r ≤ y' * r + t → y' * r + t - y * r ≠ e) ∧
    ∀ y : ℕ, y + 1 ≤ M → y * r + e ≤ M * r + v →
      ∃ q : FixIdx M v B₀, q.1.1.val * r + C₀ q.1.2 = y * r + e)

/-- **Every outside input carries its support conditions at a mixed landing.** -/
theorem mixedWaveOK_of_input (hM : Mates L.E L.w L.Q) {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hc : L.μ.case = .d) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (a : ℕ) (haM : a ≤ L.M) (i : OutIn L) :
    MixedWaveOK L.M r v s t B₀ C₀ (inKind L i) ((L.M - a) * r + inPos L i) := by
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hB, hC, hCt, hBX, hBX1, hCY, hCY1, hrt⟩ := mixed_flags_of_lists hc hph hr hv B₀ C₀ hρ hκ
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hvr : v < r := by omega
  rcases i with p | g
  · refine ⟨fun _ y q hq => ?_, fun h => by simp [inKind] at h⟩
    exact neutral_hoff (m := ℕ) r v L.M a hr hv hvr B₀ hB hBX hBX1 id y p q hq
  · have hk := mixed_outIn_kindInput hM hph hc L.M r v hr hv B₀ C₀ hρ hκ (Sum.inr g)
    simp only [KindInput, inKind, inPos, Sum.elim_inr, Bool.false_eq_true, ite_false] at hk
    obtain ⟨hj0, hjv, hjc⟩ := hk
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have hg0 : (0 : ℤ) ≤ g.val := by omega
    have hgn : ((g.val.toNat : ℕ) : ℤ) = g.val := Int.toNat_of_nonneg hg0
    refine ⟨fun h => by simp [inKind] at h, fun _ => ⟨fun d => ?_, fun y y' h1 => ?_,
      fun y hy hle => ?_⟩⟩
    · intro heq
      obtain ⟨c₀, hc₀⟩ := hjc
      rcases hc₀ with hcc | ⟨hcc, hcv⟩
      · have := (block_eq (hC c₀) (by omega) (show (L.M - a) * r + C₀ c₀ = d * r + s by
          rw [← hcc]; exact heq)).2
        omega
      · have h2 := (block_eq (hC c₀) (by omega) (show (L.M - a + 1) * r + C₀ c₀ = d * r + s by
          rw [add_mul, one_mul, add_assoc, ← hcc]; exact heq)).2
        have hY := hg.2
        rw [← hgn, hcc] at hY
        have hsl := (mixed_slots L.legal hc hph).2.2.1
        rw [mem_betaY_iff_Yw L.legal.1.1] at hY
        have hYr : (((r + C₀ c₀ : ℕ)) : ℤ) = L.μ.period + s := by
          rw [h2]; push_cast; rw [hr]
        rw [hYr] at hY
        omega
    · exact den_off_coarse L.M r v t a g.val.toNat C₀ hC (by omega) hCt hjc y y' h1
    · exact den_wave_column L.M r v a g.val.toNat B₀ C₀ hlo haM hjv hjc y hy hle

end SkewRibbonRecognition.Comparison
