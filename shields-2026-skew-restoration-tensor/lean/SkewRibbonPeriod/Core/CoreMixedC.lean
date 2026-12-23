-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreMixedC.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreMixedC.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreMixedC.lean (dependency closure of the cell admission)
import SkewGluing.MixedPairs
import SkewGluing.NecessityReduction.Statements
import SkewRibbonPeriod.Core.CoreMixedD

/-!
# The core of an ordinary composite, free slot bits `(1, 0)`: a case-(c) chart

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`), case (a) when the free slot bit at `t` moves to the southeast
boundary and the one at `s` stays there.  Rotation reverses the words and exchanges the
boundaries, so the rotated composite is in the `(0, 1)` combination, whose core has a case-(d)
chart; rotating back gives a case-(c) chart of the core.

**Differs from the paper's route.**  The paper reads the case-(c) coding table directly; here the
case is reduced to `core_chart_d` by rotation of the whole composite.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

/-- The core of a rotated connected diagram is the rotation of its core, up to translation. -/
theorem coreDiagram_rotate {S : Diagram} (hS : IsConnectedSkew S) :
    ∃ u : ℤ × ℤ, coreDiagram (rotate S) = translate u (rotate (coreDiagram S)) := by
  have hR : IsConnectedSkew (rotate S) := isConnectedSkew_rotate hS
  have hX : IsConnectedSkew (coreDiagram S) := coreDiagram_isConnectedSkew hS
  have hXR : IsConnectedSkew (rotate (coreDiagram S)) := isConnectedSkew_rotate hX
  have hC : IsConnectedSkew (coreDiagram (rotate S)) := coreDiagram_isConnectedSkew hR
  have hsp1 : span (coreDiagram (rotate S)) = span S := by rw [span_coreDiagram hR, span_rotate]
  have hsp2 : span (rotate (coreDiagram S)) = span S := by rw [span_rotate, span_coreDiagram hS]
  have hcast : ∀ k : ℕ, k < span S → (span S : ℤ) - (k : ℤ) = ((span S - k : ℕ) : ℤ) := by
    intro k hk; omega
  have hspX : span (coreDiagram S) = span S := span_coreDiagram hS
  have hLA : ∀ k : ℕ, 1 ≤ k → k < span S →
      wordA (rotate (coreDiagram S)) (k : ℤ) = coreB S (span S - k) ∧
      wordA (coreDiagram (rotate S)) (k : ℤ) = coreB S (span S - k) := by
    intro k h1 h2
    constructor
    · rw [wordA_rotate hX, hspX, hcast k h2, wordB_coreDiagram hS (by omega) (by omega)]
    · rw [wordA_coreDiagram hR h1 (by rw [span_rotate]; exact h2)]
      show max (wordA (rotate S) (k : ℤ) - wordB (rotate S) (k : ℤ)) 0 =
        max (wordB S ((span S - k : ℕ) : ℤ) - wordA S ((span S - k : ℕ) : ℤ)) 0
      rw [wordA_rotate hS, wordB_rotate hS, hcast k h2]
  have hLB : ∀ k : ℕ, 1 ≤ k → k < span S →
      wordB (rotate (coreDiagram S)) (k : ℤ) = coreA S (span S - k) ∧
      wordB (coreDiagram (rotate S)) (k : ℤ) = coreA S (span S - k) := by
    intro k h1 h2
    constructor
    · rw [wordB_rotate hX, hspX, hcast k h2, wordA_coreDiagram hS (by omega) (by omega)]
    · rw [wordB_coreDiagram hR h1 (by rw [span_rotate]; exact h2)]
      show max (wordB (rotate S) (k : ℤ) - wordA (rotate S) (k : ℤ)) 0 =
        max (wordA S ((span S - k : ℕ) : ℤ) - wordB S ((span S - k : ℕ) : ℤ)) 0
      rw [wordA_rotate hS, wordB_rotate hS, hcast k h2]
  obtain ⟨u, hu⟩ := eq_translate_of_bits hXR hC (hsp2.trans hsp1.symm)
    (fun k hk1 hk2 => by
      have hk2' : k < span S := by rw [hsp2] at hk2; exact hk2
      exact (hLA k hk1 hk2').1.trans (hLA k hk1 hk2').2.symm)
    (fun k hk1 hk2 => by
      have hk2' : k < span S := by rw [hsp2] at hk2; exact hk2
      exact (hLB k hk1 hk2').1.trans (hLB k hk1 hk2').2.symm)
  exact ⟨u, hu⟩

variable {ω : MarkedInner} {D : Diagram}

/-- **`lem:marked-core`, case (a), free slot bits `(1, 0)`.**  The zero-free core of `D ∘_ω E` has
a proper legal chart of period `p` and width `w` with attachment case (c). -/
theorem core_chart_c (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hAs : gA (ω.compose D) s.toNat = 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period.toNat = ω.period.toNat ∧ χ.ω.case = .c ∧ χ.ω.width = ω.width := by
  have hP : IsConnectedSkew (ω.compose D) := hl.1.isConnectedSkew_compose hD
  have hl' := hl.rotate
  have hca' : ω.rotate.case = .a := by
    change ω.case.rotate = .a; rw [hca]; rfl
  have hph' := hl.isPhases_rotate hph
  have hD' : IsConnectedSkew (rotate D) := isConnectedSkew_rotate hD
  have hD2' : 2 ≤ span (rotate D) := by rw [span_rotate]; exact hD2
  have hF' : ω.rotate.compose (rotate D) = rotate (ω.compose D) := rotate_compose hD.2.1 ω
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hw1 := hl.width_pos
  have hwp := hl.width_lt_period
  have hpc := hl.1.period_toNat_cast
  have hp : 0 < ω.period.toNat := by omega
  have hN := hl.span_compose_nat hD
  have hMw : span (ω.compose D) - ω.width = span D * ω.period.toNat := by
    rw [hN, Nat.add_sub_cancel]
  obtain ⟨τ, rfl⟩ : ∃ τ : ℕ, t = τ := ⟨t.toNat, by omega⟩
  obtain ⟨σ, rfl⟩ : ∃ σ : ℕ, s = σ := ⟨s.toNat, by omega⟩
  simp only [Int.toNat_natCast] at hBt hAs
  have hτσ : σ ≠ τ := fun h => hst (by rw [h])
  have hpltN : ω.period.toNat < span (ω.compose D) := by
    rw [hN]; have := Nat.mul_le_mul_right ω.period.toNat hD2; omega
  have hpos : ∀ a : ℕ, a < ω.width → 1 ≤ span (ω.compose D) - ω.width + a ∧
      span (ω.compose D) - ω.width + a < span (ω.compose D) ∧
      (span (ω.compose D) - ω.width + a) % ω.period.toNat = a := by
    intro a ha
    have := Nat.mul_le_mul_right ω.period.toNat hD2
    refine ⟨by omega, by omega, ?_⟩
    rw [hMw, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hcastN : ∀ a : ℕ, a ≤ ω.width →
      ((span (ω.compose D) : ℕ) : ℤ) - ((ω.width - a : ℕ) : ℤ) =
        ((span (ω.compose D) - ω.width + a : ℕ) : ℤ) := by
    intro a ha
    have : ω.width ≤ span (ω.compose D) := by omega
    omega
  have hst' : (ω.widthZ - (τ : ℤ)) ≠ (ω.widthZ - (σ : ℤ)) := by
    intro h; apply hst; omega
  have hBt' : gB (ω.rotate.compose (rotate D)) (ω.widthZ - (σ : ℤ)).toNat = 0 := by
    have e : (ω.widthZ - (σ : ℤ)).toNat = ω.width - σ := by omega
    rw [e, hF']
    by_cases h0 : ω.width - σ = 0
    · simp [gB, h0]
    · unfold gB
      simp only [h0, if_false]
      rw [wordB_rotate hP, hcastN σ (by omega)]
      obtain ⟨q1, q2, q3⟩ := hpos σ (by omega)
      have := wordA_gen hl hD hD2 hca hph (x := span (ω.compose D) - ω.width + σ) q1 q2
        (by rw [q3]; simpa using hτσ)
      rw [q3, hAs] at this
      exact this
  have hAs' : gA (ω.rotate.compose (rotate D)) (ω.widthZ - (τ : ℤ)).toNat = 1 := by
    have e : (ω.widthZ - (τ : ℤ)).toNat = ω.width - τ := by omega
    rw [e, hF']
    unfold gA
    simp only [show ω.width - τ ≠ 0 by omega, if_false]
    rw [wordA_rotate hP, hcastN τ (by omega)]
    obtain ⟨q1, q2, q3⟩ := hpos τ (by omega)
    have := wordB_gen hl hD hD2 hca hph (x := span (ω.compose D) - ω.width + τ) q1 q2
      (by rw [q3]; simpa using hτσ.symm)
    rw [q3, hBt] at this
    exact this
  obtain ⟨χ', h1, h2, h3, h4, h5⟩ := core_chart_d hl' hD' hD2' hca' hph' hst' hBt' hAs'
  rw [hF'] at h2
  refine ⟨χ'.rotate, h1.rotate, ?_, h3, ?_, ?_⟩
  · have h6 := TwoRoots.chart_rotate h1 h2
    obtain ⟨u, hu⟩ := coreDiagram_rotate hP
    rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate] at h6
    exact (Chart.isChartOf_translate_iff _ _ _).1 h6
  · change χ'.ω.case.rotate = .c
    rw [h4]; rfl
  · change χ'.ω.rotate.width = ω.width
    rw [MarkedInner.width_rotate]; exact h5.trans (MarkedInner.width_rotate ω)

end SkewRibbonPeriod
