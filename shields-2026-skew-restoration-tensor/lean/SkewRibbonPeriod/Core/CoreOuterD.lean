-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreOuterD.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreOuterD.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreOuterD.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.MixedRootOuter
import SkewRibbonPeriod.Core.CoreMixedD
import SkewRibbonPeriod.Core.CoreOuterA

/-!
# The core chart of case (a), free slot bits `(0, 1)`, with its inner and outer

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`core_chart_d_full`: the core of `D ∘_ω E` has a proper legal chart of period `p`, width `w` and
case (d), whose inner is the core of `E` and whose outer is `D` when `t < s` and `AT(D)` when
`s < t`, each up to translation.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.OrdinaryFold MarkedInnerFacts SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram}

theorem core_chart_d_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 0) (hAs : gA (ω.compose D) s.toNat = 1) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .d ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u (if t < s then D else antitranspose D)) := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hmf := core_mixFold_d hl hD hD2 hca hph hst hBt hAs
  obtain ⟨χ, h1, h2, h3, h4, h5, h6⟩ := hmf.exists_chart_outer (coreDiagram_isConnectedSkew hP)
  have hpc := hl.1.period_toNat_cast
  have hper : χ.ω.period = ω.period := by
    have : χ.ω.period.toNat = ω.period.toNat := h3
    have h0 : 0 < χ.ω.period := h1.2.2.2.period_pos
    omega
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
  have hXc : IsConnectedSkew (if t < s then D else antitranspose D) := by
    split_ifs
    · exact hD
    · exact isConnectedSkew_antitranspose hD
  have hcoreBd := isBitData_of_isConnectedSkew (coreDiagram_isConnectedSkew hP)
  have hbdO := hmf.isBitData_outer hcoreBd
  have hspO : span χ.D = span D := by rw [h6]; exact span_fromBits hbdO
  have hAτ : ∀ k : ℕ, 1 ≤ k → k < span D →
      wordA (coreDiagram (ω.compose D)) (((k : ℤ) * ω.period.toNat + t.toNat : ℤ)) =
        wordA D (k : ℤ) := by
    intro k h1 h2
    obtain ⟨b1, -, b2, -, b4, -⟩ := hbnd k h1 h2
    have hB := wordB_gen hl hD hD2 hca hph (x := k * ω.period.toNat + t.toNat) b1 b2
      (by rw [b4]; simpa using hτσ.symm)
    rw [b4, hBt] at hB
    have e : ((k : ℤ) * ω.period.toNat + t.toNat : ℤ) = ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, wordA_coreDiagram hP b1 (by omega)]
    have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k h1 h2
    simp only at hDbit
    show max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0 = _
    have hBF : wordB (ω.compose D) ((k * ω.period.toNat + t.toNat : ℕ) : ℤ) = 0 := by rw [hB]
    rw [hBF, hsA k h1 h2]
    have : wordA D (k : ℤ) = bitA D (minContent D + k) := rfl
    omega
  have hAσ : ∀ k : ℕ, 1 ≤ k → k < span D →
      wordA (coreDiagram (ω.compose D)) (((k : ℤ) * ω.period.toNat + s.toNat : ℤ)) =
        1 - wordB D (k : ℤ) := by
    intro k h1 h2
    obtain ⟨-, b1, -, b3, -, b5⟩ := hbnd k h1 h2
    have hA := wordA_gen hl hD hD2 hca hph (x := k * ω.period.toNat + s.toNat) b1 b3
      (by rw [b5]; simpa using hτσ)
    rw [b5, hAs] at hA
    have e : ((k : ℤ) * ω.period.toNat + s.toNat : ℤ) = ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) := by
      push_cast; ring
    rw [e, wordA_coreDiagram hP b1 (by omega)]
    have hDbit := (isBitData_of_isConnectedSkew hD).2.1 k h1 h2
    simp only at hDbit
    show max (wordA (ω.compose D) _ - wordB (ω.compose D) _) 0 = _
    have hAF : wordA (ω.compose D) ((k * ω.period.toNat + s.toNat : ℕ) : ℤ) = 1 := hA
    rw [hAF, hsB k h1 h2]
    have : wordB D (k : ℤ) = bitB D (minContent D + k) := rfl
    omega
  have hout : ∃ u : ℤ × ℤ, χ.D = translate u (if t < s then D else antitranspose D) := by
    have hwA : ∀ k : ℕ, 1 ≤ k → k < span D → wordA χ.D (k : ℤ) =
        wordA (coreDiagram (ω.compose D)) (((k : ℤ) * ω.period.toNat +
          ((min t.toNat s.toNat : ℕ) : ℤ) : ℤ)) := by
      intro k h1 h2
      show bitA χ.D (minContent χ.D + k) = _
      rw [h6]
      exact bitA_fromBits hbdO h1 (by omega : k < span D)
    have hwB : ∀ k : ℕ, 1 ≤ k → k < span D → wordB χ.D (k : ℤ) =
        1 - wordA (coreDiagram (ω.compose D)) (((k : ℤ) * ω.period.toNat +
          ((max t.toNat s.toNat : ℕ) : ℤ) : ℤ)) := by
      intro k h1 h2
      show bitB χ.D (minContent χ.D + k) = _
      rw [h6]
      exact bitB_fromBits hbdO h1 (by omega : k < span D)
    obtain ⟨v, hv⟩ := eq_translate_of_bits hXc h1.1 (by
        rw [hspO]; split_ifs
        · rfl
        · exact span_antitranspose)
      (fun k hk1 hk2 => by
        have hk2' : k < span D := by
          have : span (if t < s then D else antitranspose D) = span D := by
            split_ifs
            · rfl
            · exact span_antitranspose
          rw [this] at hk2; exact hk2
        have e3 : bitA χ.D (minContent χ.D + k) = wordA χ.D (k : ℤ) := rfl
        rw [e3, hwA k hk1 hk2']
        split_ifs with hts
        · have hmin : min t.toNat s.toNat = t.toNat := min_eq_left (by omega)
          rw [hmin, hAτ k hk1 hk2']; rfl
        · have hmin : min t.toNat s.toNat = s.toNat := min_eq_right (by omega)
          rw [hmin, hAσ k hk1 hk2']
          have := ordFold_wordA_antitranspose hD (k := (k : ℤ)) (by exact_mod_cast hk1)
            (by exact_mod_cast hk2')
          rw [← this]; rfl)
      (fun k hk1 hk2 => by
        have hk2' : k < span D := by
          have : span (if t < s then D else antitranspose D) = span D := by
            split_ifs
            · rfl
            · exact span_antitranspose
          rw [this] at hk2; exact hk2
        have e3 : bitB χ.D (minContent χ.D + k) = wordB χ.D (k : ℤ) := rfl
        rw [e3, hwB k hk1 hk2']
        split_ifs with hts
        · have hmax : max t.toNat s.toNat = s.toNat := max_eq_right (by omega)
          rw [hmax, hAσ k hk1 hk2']
          have : wordB D (k : ℤ) = bitB D (minContent D + k) := rfl
          omega
        · have hmax : max t.toNat s.toNat = t.toNat := max_eq_left (by omega)
          rw [hmax, hAτ k hk1 hk2']
          have := ordFold_wordB_antitranspose hD (k := (k : ℤ)) (by exact_mod_cast hk1)
            (by exact_mod_cast hk2')
          rw [← this]; rfl)
    exact ⟨v, hv⟩
  obtain ⟨u, hu⟩ := hout
  refine ⟨χ, h1, h2, hper, h4, h5, ?_, ⟨u, hu⟩⟩
  obtain ⟨t', ht'⟩ := h2
  exact inner_core_eq hl.1 h1.2.2.2 hD h1.1 hper h5 (by
    rw [hu]
    split_ifs
    · rw [span_translate]
    · rw [span_translate, span_antitranspose]) ⟨t', ht'⟩

end SkewRibbonPeriod
