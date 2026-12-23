-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreOuterA.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreOuterA.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreOuterA.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.RootOuter
import SkewRibbonPeriod.Core.InnerIdentification
import SkewRibbonPeriod.Core.CoreSlotsA

/-!
# The core chart of case (a) with its inner and outer

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), case (a) with free slot bits `(0, 0)`.

`core_chart_a_full`: the core of `D ∘_ω E` has a proper legal chart of period `p`, width `w` and
case (a), whose inner is the core of `E` and whose outer is `D`, each up to translation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold MarkedInnerFacts SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem core_chart_a_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hAs : gA (ω.compose D) s.toNat = 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .a ∧ χ.ω.W.Nonempty ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u D) := by
  obtain ⟨A0, B0, hsw⟩ := core_slotWords_a hl hD hD2 hca hph hst hBt hAs
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, h7⟩ := hsw.exists_root_outer
    (F := coreDiagram (ω.compose D)) (coreDiagram_isConnectedSkew hP) (span_coreDiagram hP)
    (fun k hk1 hk2 => wordA_coreDiagram hP hk1 hk2)
    (fun k hk1 hk2 => wordB_coreDiagram hP hk1 hk2)
  have hpc := hl.1.period_toNat_cast
  have hper : χ.ω.period = ω.period := by
    have : χ.period = (ω.period.toNat : ℤ) := by rw [h3]
    rw [← hpc]; exact this
  have hFd : IsConnectedSkew D := hD
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have ht : ((t.toNat : ℕ) : ℤ) = t := by omega
  have hsd : ((s.toNat : ℕ) : ℤ) = s := by omega
  have hp : 0 < ω.period.toNat := by have := hl.1.period_pos; omega
  have hN := hl.span_compose_nat hD
  have hspD := span_eq_of_isConnectedSkew hD
  obtain ⟨hWlo, hWhi⟩ := hWlo_hWhi hl hca hph
  have hτσ : s.toNat ≠ t.toNat := by omega
  have hbnd : ∀ k : ℕ, 1 ≤ k → k < span D → 1 ≤ k * ω.period.toNat + t.toNat ∧
      1 ≤ k * ω.period.toNat + s.toNat ∧
      k * ω.period.toNat + t.toNat < span (ω.compose D) ∧
      k * ω.period.toNat + s.toNat < span (ω.compose D) ∧
      (k * ω.period.toNat + t.toNat) % ω.period.toNat = t.toNat ∧
      (k * ω.period.toNat + s.toNat) % ω.period.toNat = s.toNat := by
    intro k h1 h2
    have hkp : (k + 1) * ω.period.toNat ≤ span D * ω.period.toNat :=
      Nat.mul_le_mul_right _ h2
    have hwp := hl.width_lt_period
    have hcp := hl.1.period_toNat_cast
    have hk1 : 1 * ω.period.toNat ≤ k * ω.period.toNat := Nat.mul_le_mul_right _ h1
    have ht' : t.toNat < ω.period.toNat := by omega
    have hs' : s.toNat < ω.period.toNat := by omega
    refine ⟨by omega, by omega, by nlinarith, by nlinarith, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht']
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs']
  have hsA : ∀ k : ℕ, 1 ≤ k → k < span D →
      wordA (ω.compose D) ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) = wordA D (k : ℤ) := by
    intro k h1 h2
    have := hl.wordA_slot hD hca hph hWlo (J := minContent D + k) (by omega) (by omega)
    have e : ((minContent D + k - minContent D) * ω.period + t) =
        ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) := by
      push_cast; rw [hl.1.period_toNat_cast, ht]; ring
    rw [e] at this; exact this
  have hsB : ∀ k : ℕ, 1 ≤ k → k < span D →
      wordB (ω.compose D) ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) = wordB D (k : ℤ) := by
    intro k h1 h2
    have := hl.wordB_slot hD hca hph hWhi (J := minContent D + k) (by omega) (by omega)
    have e : ((minContent D + k - minContent D) * ω.period + s) =
        ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) := by
      push_cast; rw [hl.1.period_toNat_cast, hsd]; ring
    rw [e] at this; exact this
  have hout : ∃ u : ℤ × ℤ, χ.D = translate u D := by
    have hbd := hsw.isBitData_outer
    have hDc := isConnectedSkew_fromBits hbd
    have hspO := span_fromBits hbd
    obtain ⟨v, hv⟩ := eq_translate_of_bits hD hDc (by rw [hspO])
      (fun k hk1 hk2 => by
        have e1 : bitA D (minContent D + k) = wordA D (k : ℤ) := rfl
        rw [e1, bitA_fromBits hbd hk1 hk2]
        show wordA D (k : ℤ) = coreA (ω.compose D) (k * ω.period.toNat + t.toNat)
        obtain ⟨b1, -, b2, -, b4, -⟩ := hbnd k hk1 hk2
        have hB := wordB_gen hl hD hD2 hca hph (x := k * ω.period.toNat + t.toNat) b1 b2
          (by rw [b4]; simpa using hτσ.symm)
        rw [b4, hBt] at hB
        have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k hk1 hk2
        simp only at hDbit
        show wordA D (k : ℤ) = max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0
        have e0 : gB (ω.compose D) 0 = 0 := by simp [gB]
        have hBF : wordB (ω.compose D) ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) = 0 := by
          rw [hB]
        rw [hBF, hsA k hk1 hk2]
        have : wordA D (k : ℤ) = bitA D (minContent D + k) := rfl
        omega)
      (fun k hk1 hk2 => by
        have e1 : bitB D (minContent D + k) = wordB D (k : ℤ) := rfl
        rw [e1, bitB_fromBits hbd hk1 hk2]
        show wordB D (k : ℤ) = coreB (ω.compose D) (k * ω.period.toNat + s.toNat)
        obtain ⟨-, b1, -, b3, -, b5⟩ := hbnd k hk1 hk2
        have hA := wordA_gen hl hD hD2 hca hph (x := k * ω.period.toNat + s.toNat) b1 b3
          (by rw [b5]; simpa using hτσ)
        rw [b5, hAs] at hA
        have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k hk1 hk2
        simp only at hDbit
        show wordB D (k : ℤ) = max (wordB (ω.compose D) _ - wordA (ω.compose D) _) 0
        have hAF : wordA (ω.compose D) ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) = 0 := hA
        rw [hAF, hsB k hk1 hk2]
        have : wordB D (k : ℤ) = bitB D (minContent D + k) := rfl
        omega)
    rw [h7]
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  refine ⟨χ, h1, h2, hper, h4, h5, h6, ?_, ⟨u, hu⟩⟩
  obtain ⟨t', ht'⟩ := h2
  exact inner_core_eq hl.1 h1.2.2.2 hD h1.1 hper h6 (by rw [hu]; exact span_translate _) ⟨t', ht'⟩

end SkewRibbonPeriod
