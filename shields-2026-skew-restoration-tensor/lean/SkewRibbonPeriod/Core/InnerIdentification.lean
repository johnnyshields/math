-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/InnerIdentification.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/InnerIdentification.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/InnerIdentification.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.LastWindow
import SkewRibbonPeriod.Core.CoreMark
import SkewRibbonPeriod.Core.CoreSlotsA

/-!
# The inner of a core chart is the core of the inner

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`inner_core_eq`: let `ω` and `ω₀` be legal marks of one period and one width, `D`, `D₀`
connected outers of one span, and suppose the core of `D ∘_ω E` is a translate of `D₀ ∘_{ω₀} E₀`.
Then `E₀` is a translate of the core of `E`.  The first window and the last window of a composite
carry all the boundary words of the inner, and the core is computed word by word.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing MarkedInnerFacts SkewGluing.MarkedInner

theorem inner_core_eq {ω ω₀ : MarkedInner} {D D₀ : Diagram} (hω : ω.IsLegal) (hω₀ : ω₀.IsLegal)
    (hD : IsConnectedSkew D) (hD₀ : IsConnectedSkew D₀) (hper : ω₀.period = ω.period)
    (hwid : ω₀.width = ω.width) (hsp : span D₀ = span D)
    (hY : ∃ t, coreDiagram (ω.compose D) = translate t (ω₀.compose D₀)) :
    ∃ u : ℤ × ℤ, ω₀.E = translate u (coreDiagram ω.E) := by
  obtain ⟨t, ht⟩ := hY
  have hP : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hP₀ : IsConnectedSkew (ω₀.compose D₀) := hω₀.isConnectedSkew_compose hD₀
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hE₀ : IsConnectedSkew ω₀.E := hω₀.1.1
  have hq := hω.period_pos
  have hn := hω.2.2.1
  have hspN : (span (ω.compose D) : ℤ) = span D * ω.period + ω.width := SkewGluing.MarkedInner.span_compose hD hω
  have hspN₀ : (span (ω₀.compose D₀) : ℤ) = span D * ω.period + ω.width := by
    rw [SkewGluing.MarkedInner.span_compose hD₀ hω₀, hsp, hper, hwid]
  have hM1 : (1 : ℤ) ≤ span D := by have := span_pos hD; exact_mod_cast this
  have hMp : ω.period ≤ (span D : ℤ) * ω.period := by nlinarith
  have hspE : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
  have hspE₀ : (span ω₀.E : ℤ) = ω.period + ω.width := by rw [hω₀.1.span_eq, hper, hwid]
  have hspY : span (coreDiagram (ω.compose D)) = span (ω.compose D) := span_coreDiagram hP
  have hspY' : span (ω₀.compose D₀) = span (ω.compose D) := by
    have : (span (ω₀.compose D₀) : ℤ) = span (ω.compose D) := by rw [hspN₀, hspN]
    exact_mod_cast this
  -- the words of the core of `F` against those of the composite of `ω₀`
  have hWA : ∀ m : ℕ, 1 ≤ m → m < span (ω.compose D) →
      wordA (ω₀.compose D₀) (m : ℤ) = coreA (ω.compose D) m := by
    intro m h1 h2
    rw [← wordA_coreDiagram hP h1 h2, ht, wordA_translate hP₀ t (by exact_mod_cast h1)
      (by rw [hspY']; exact_mod_cast h2)]
  have hWB : ∀ m : ℕ, 1 ≤ m → m < span (ω.compose D) →
      wordB (ω₀.compose D₀) (m : ℤ) = coreB (ω.compose D) m := by
    intro m h1 h2
    rw [← wordB_coreDiagram hP h1 h2, ht, wordB_translate hP₀ t (by exact_mod_cast h1)
      (by rw [hspY']; exact_mod_cast h2)]
  have hwq : (ω.width : ℤ) < ω.period := hn.2
  -- the words of `E₀` against the core of those of `E`
  have hEA : ∀ k : ℕ, 1 ≤ k → k < span ω.E → wordA ω₀.E (k : ℤ) = coreA ω.E k := by
    intro k h1 h2
    show wordA ω₀.E (k : ℤ) = max (wordA ω.E (k : ℤ) - wordB ω.E (k : ℤ)) 0
    have hk : (k : ℤ) ≤ ω.period + ω.width - 1 := by omega
    by_cases hkp : (k : ℤ) ≤ ω.period - 1
    · have hF1 := hω.wordA_compose_first hD (k := k) (by exact_mod_cast h1) hkp
      have hF2 := hω.wordB_compose_first hD (k := k) (by exact_mod_cast h1) hkp
      have hG1 := hω₀.wordA_compose_first hD₀ (k := k) (by exact_mod_cast h1) (by rw [hper]; exact hkp)
      have := hWA k h1 (by omega)
      rw [← hG1, this]
      show max (wordA (ω.compose D) (k : ℤ) - wordB (ω.compose D) (k : ℤ)) 0 = _
      rw [hF1, hF2]
    · have hk1 : ω.width + 1 ≤ (k : ℤ) := by omega
      have hF1 := wordA_compose_last hω hD hk1 hk
      have hF2 := wordB_compose_last hω hD hk1 hk
      have hG1 := wordA_compose_last (D := D₀) hω₀ hD₀ (k := k) (by rw [hwid]; exact hk1)
        (by rw [hper, hwid]; exact hk)
      rw [hper, hsp] at hG1
      have hpos : ((span D : ℤ) - 1) * ω.period + k = (((span D - 1) * ω.period.toNat + k : ℕ) : ℤ) := by
        have hpc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hq.le
        have : 1 ≤ span D := by
          have := span_pos hD; omega
        push_cast [Nat.cast_sub this, hpc]; ring
      rw [hpos] at hF1 hF2 hG1
      have := hWA ((span D - 1) * ω.period.toNat + k) (by
        have : 1 ≤ k := h1
        omega) (by
        have hpc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hq.le
        have : 1 ≤ span D := by
          have := span_pos hD; omega
        zify [this]
        rw [hspN, hpc]
        push_cast [Nat.cast_sub this]
        nlinarith)
      rw [← hG1, this]
      show max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0 = _
      rw [hF1, hF2]
  have hEB : ∀ k : ℕ, 1 ≤ k → k < span ω.E → wordB ω₀.E (k : ℤ) = coreB ω.E k := by
    intro k h1 h2
    show wordB ω₀.E (k : ℤ) = max (wordB ω.E (k : ℤ) - wordA ω.E (k : ℤ)) 0
    have hk : (k : ℤ) ≤ ω.period + ω.width - 1 := by omega
    by_cases hkp : (k : ℤ) ≤ ω.period - 1
    · have hF1 := hω.wordB_compose_first hD (k := k) (by exact_mod_cast h1) hkp
      have hF2 := hω.wordA_compose_first hD (k := k) (by exact_mod_cast h1) hkp
      have hG1 := hω₀.wordB_compose_first hD₀ (k := k) (by exact_mod_cast h1) (by rw [hper]; exact hkp)
      have := hWB k h1 (by omega)
      rw [← hG1, this]
      show max (wordB (ω.compose D) (k : ℤ) - wordA (ω.compose D) (k : ℤ)) 0 = _
      rw [hF1, hF2]
    · have hk1 : ω.width + 1 ≤ (k : ℤ) := by omega
      have hF1 := wordB_compose_last hω hD hk1 hk
      have hF2 := wordA_compose_last hω hD hk1 hk
      have hG1 := wordB_compose_last (D := D₀) hω₀ hD₀ (k := k) (by rw [hwid]; exact hk1)
        (by rw [hper, hwid]; exact hk)
      rw [hper, hsp] at hG1
      have hpos : ((span D : ℤ) - 1) * ω.period + k = (((span D - 1) * ω.period.toNat + k : ℕ) : ℤ) := by
        have hpc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hq.le
        have : 1 ≤ span D := by
          have := span_pos hD; omega
        push_cast [Nat.cast_sub this, hpc]; ring
      rw [hpos] at hF1 hF2 hG1
      have := hWB ((span D - 1) * ω.period.toNat + k) (by
        have : 1 ≤ k := h1
        omega) (by
        have hpc : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hq.le
        have : 1 ≤ span D := by
          have := span_pos hD; omega
        zify [this]
        rw [hspN, hpc]
        push_cast [Nat.cast_sub this]
        nlinarith)
      rw [← hG1, this]
      show max (wordB (ω.compose D) _ - wordA (ω.compose D) _) 0 = _
      rw [hF1, hF2]
  have hsEE : span ω₀.E = span ω.E := by
    have : (span ω₀.E : ℤ) = span ω.E := by rw [hspE₀, hspE]
    exact_mod_cast this
  have hC : IsConnectedSkew (coreDiagram ω.E) := coreDiagram_isConnectedSkew hE
  obtain ⟨v, hv⟩ := eq_translate_of_bits hE₀ hC (by rw [span_coreDiagram hE, hsEE])
    (fun k hk1 hk2 => by
      have hk2' : k < span ω.E := by rw [hsEE] at hk2; exact hk2
      have e1 : bitA ω₀.E (minContent ω₀.E + k) = wordA ω₀.E (k : ℤ) := rfl
      have e2 : bitA (coreDiagram ω.E) (minContent (coreDiagram ω.E) + k) =
          wordA (coreDiagram ω.E) (k : ℤ) := rfl
      rw [e1, e2, hEA k hk1 hk2', wordA_coreDiagram hE hk1 hk2'])
    (fun k hk1 hk2 => by
      have hk2' : k < span ω.E := by rw [hsEE] at hk2; exact hk2
      have e1 : bitB ω₀.E (minContent ω₀.E + k) = wordB ω₀.E (k : ℤ) := rfl
      have e2 : bitB (coreDiagram ω.E) (minContent (coreDiagram ω.E) + k) =
          wordB (coreDiagram ω.E) (k : ℤ) := rfl
      rw [e1, e2, hEB k hk1 hk2', wordB_coreDiagram hE hk1 hk2'])
  exact ⟨-v, by rw [hv, SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]⟩

end SkewRibbonPeriod
