-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreEmptyFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreEmptyFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreEmptyFull.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreEmpty

/-!
# The core chart of an empty mark

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), width zero.

`core_chart_empty_full`: the core of `D ∘_ω E` has a proper legal chart of period `p` and width
zero, whose inner is the core of `E` and whose outer is the core of `D`, each up to translation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold MarkedInnerFacts SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem core_chart_empty_full (hl : ω.IsLegalEmpty) (hE2 : 2 ≤ ω.E.card)
    (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.W = ∅ ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u (coreDiagram D)) := by
  obtain ⟨A0, B0, hew⟩ := core_emptyWords hl hE2 hD hD2
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  obtain ⟨χ, h1, h2, h3, h4⟩ := hew.exists_root (F := coreDiagram (ω.compose D))
    (coreDiagram_isConnectedSkew hP) (span_coreDiagram hP)
    (fun k hk1 hk2 => wordA_coreDiagram hP hk1 hk2)
    (fun k hk1 hk2 => wordB_coreDiagram hP hk1 hk2)
  have hpc := hl.1.period_toNat_cast
  have hper : χ.ω.period = ω.period := by
    have : χ.period = (ω.period.toNat : ℤ) := by rw [h3]
    rw [← hpc]; exact this
  have hχE : χ.ω.IsLegalEmpty := ⟨h1.2.2.2, h4⟩
  have hDC : IsConnectedSkew (coreDiagram D) := coreDiagram_isConnectedSkew hD
  have hspC := span_coreDiagram hD
  have hχc : IsConnectedSkew χ.D := h1.1
  have hpP : IsConnectedSkew χ.parent := h1.2.2.2.isConnectedSkew_compose hχc
  obtain ⟨t0, ht0⟩ := h2
  have hspχ : span χ.D = span D := by
    have a1 := hχE.span_compose_eq hχc
    have a2 := hl.span_compose_eq hD
    have a3 : span (coreDiagram (ω.compose D)) = span χ.parent := by rw [ht0, span_translate]
    have a4 := span_coreDiagram hP
    have hq : 0 < ω.period := hl.period_pos
    rw [← span_eq_of_isConnectedSkew hχc] at a1
    rw [← span_eq_of_isConnectedSkew hD] at a2
    have a5 : (span χ.parent : ℤ) = span (ω.compose D) := by
      rw [← a3, a4]
    change (span (χ.ω.compose χ.D) : ℤ) = _ at a5
    rw [a1, hper, a2] at a5
    have := mul_right_cancel₀ hq.ne' a5
    exact_mod_cast this
  have hout : ∃ u : ℤ × ℤ, χ.D = translate u (coreDiagram D) := by
    have hpc' := hpc
    have hq' : 0 < ω.period := hl.period_pos
    have hp : 0 < ω.period.toNat := by omega
    obtain ⟨v, hv⟩ := eq_translate_of_bits hDC hχc (by rw [hspC, hspχ])
      (fun k hk1 hk2 => by
        have hk2' : k < span D := by rw [hspC] at hk2; exact hk2
        have hj := hχE.joining hχc (j := k) (by exact_mod_cast hk1)
          (by rw [hspχ]; exact_mod_cast hk2')
        have hj0 := hl.joining hD (j := k) (by exact_mod_cast hk1) (by exact_mod_cast hk2')
        have hpos : ((k : ℤ) * ω.period) = ((k * ω.period.toNat : ℕ) : ℤ) := by
          push_cast; rw [hpc]
        have hbnd : 1 ≤ k * ω.period.toNat ∧ k * ω.period.toNat < span (coreDiagram (ω.compose D)) := by
          have h1 : (1 : ℕ) * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ hk1
          have h2 : (k + 1) * ω.period.toNat ≤ span D * ω.period.toNat :=
            Nat.mul_le_mul_right _ hk2'
          have hN : span (ω.compose D) = span D * ω.period.toNat := by
            have := hl.span_compose_eq hD
            rw [← span_eq_of_isConnectedSkew hD] at this
            have : (span (ω.compose D) : ℤ) = ((span D * ω.period.toNat : ℕ) : ℤ) := by
              rw [this]; push_cast; rw [hpc]
            exact_mod_cast this
          rw [span_coreDiagram hP, hN]
          constructor <;> nlinarith
        have e1 : coreA (ω.compose D) (k * ω.period.toNat) =
            wordA χ.D (k : ℤ) := by
          rw [← wordA_coreDiagram hP hbnd.1 (by rw [← span_coreDiagram hP]; exact hbnd.2)]
          rw [ht0, wordA_translate hpP t0 (by exact_mod_cast hbnd.1)
            (by have := hbnd.2; rw [ht0, span_translate] at this; exact_mod_cast this)]
          rw [← hj.1, hper, hpos]
          rfl
        have e0 : coreA (ω.compose D) (k * ω.period.toNat) = coreA D k := by
          show max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0 = max (wordA D _ - wordB D _) 0
          rw [← hpos, hj0.1, hj0.2]
        have e2 : bitA (coreDiagram D) (minContent (coreDiagram D) + k) = coreA D k := by
          have : bitA (coreDiagram D) (minContent (coreDiagram D) + k) =
              wordA (coreDiagram D) (k : ℤ) := rfl
          rw [this, wordA_coreDiagram hD hk1 hk2']
        have e3 : bitA χ.D (minContent χ.D + k) = wordA χ.D (k : ℤ) := rfl
        rw [e2, e3, ← e1, e0])
      (fun k hk1 hk2 => by
        have hk2' : k < span D := by rw [hspC] at hk2; exact hk2
        have hj := hχE.joining hχc (j := k) (by exact_mod_cast hk1)
          (by rw [hspχ]; exact_mod_cast hk2')
        have hj0 := hl.joining hD (j := k) (by exact_mod_cast hk1) (by exact_mod_cast hk2')
        have hpos : ((k : ℤ) * ω.period) = ((k * ω.period.toNat : ℕ) : ℤ) := by
          push_cast; rw [hpc]
        have hbnd : 1 ≤ k * ω.period.toNat ∧ k * ω.period.toNat < span (coreDiagram (ω.compose D)) := by
          have h1 : (1 : ℕ) * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ hk1
          have h2 : (k + 1) * ω.period.toNat ≤ span D * ω.period.toNat :=
            Nat.mul_le_mul_right _ hk2'
          have hN : span (ω.compose D) = span D * ω.period.toNat := by
            have := hl.span_compose_eq hD
            rw [← span_eq_of_isConnectedSkew hD] at this
            have : (span (ω.compose D) : ℤ) = ((span D * ω.period.toNat : ℕ) : ℤ) := by
              rw [this]; push_cast; rw [hpc]
            exact_mod_cast this
          rw [span_coreDiagram hP, hN]
          constructor <;> nlinarith
        have e1 : coreB (ω.compose D) (k * ω.period.toNat) =
            wordB χ.D (k : ℤ) := by
          rw [← wordB_coreDiagram hP hbnd.1 (by rw [← span_coreDiagram hP]; exact hbnd.2)]
          rw [ht0, wordB_translate hpP t0 (by exact_mod_cast hbnd.1)
            (by have := hbnd.2; rw [ht0, span_translate] at this; exact_mod_cast this)]
          rw [← hj.2, hper, hpos]
          rfl
        have e0 : coreB (ω.compose D) (k * ω.period.toNat) = coreB D k := by
          show max (wordB (ω.compose D) _ - wordA (ω.compose D) _) 0 = max (wordB D _ - wordA D _) 0
          rw [← hpos, hj0.1, hj0.2]
        have e2 : bitB (coreDiagram D) (minContent (coreDiagram D) + k) = coreB D k := by
          have : bitB (coreDiagram D) (minContent (coreDiagram D) + k) =
              wordB (coreDiagram D) (k : ℤ) := rfl
          rw [this, wordB_coreDiagram hD hk1 hk2']
        have e3 : bitB χ.D (minContent χ.D + k) = wordB χ.D (k : ℤ) := rfl
        rw [e2, e3, ← e1, e0])
    exact ⟨v, hv⟩
  refine ⟨χ, h1, ⟨t0, ht0⟩, hper, h4, ?_, hout⟩
  exact inner_core_eq hl.1 h1.2.2.2 hD h1.1 hper (by
    have a : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, h4]
    have b : ω.width = 0 := by simp [MarkedInner.width, span, contents, hl.2]
    rw [a, b]) hspχ ⟨t0, ht0⟩

end SkewRibbonPeriod
