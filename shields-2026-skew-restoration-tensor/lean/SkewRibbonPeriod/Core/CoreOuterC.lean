-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreOuterC.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreOuterC.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreOuterC.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.CoreMixedC
import SkewRibbonPeriod.Core.CoreOuterD

/-!
# The core chart of case (a), free slot bits `(1, 0)`, with its inner and outer

Supports `lem:marked-core` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`core_chart_c_full`: the core of `D ∘_ω E` has a proper legal chart of period `p`, width `w` and
case (c), whose inner is the core of `E` and whose outer is `D` when `t < s` and `AT(D)` when
`s < t`, each up to translation.  Rotation reduces it to `core_chart_d_full`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner MarkedInnerFacts

variable {ω : MarkedInner} {D : Diagram}

/-- **`lem:marked-core`, case (a), free slot bits `(1, 0)`.**  The zero-free core of `D ∘_ω E` has
a proper legal chart of period `p` and width `w` with attachment case (c). -/
theorem core_chart_c_full (hl : ω.IsLegalNonempty) (hD : IsConnectedSkew D) (hD2 : 2 ≤ span D)
    (hca : ω.case = .a) {s t : ℤ} (hph : ω.IsPhases s t) (hst : s ≠ t)
    (hBt : gB (ω.compose D) t.toNat = 1) (hAs : gA (ω.compose D) s.toNat = 0) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (coreDiagram (ω.compose D)) ∧
      χ.ω.period = ω.period ∧ χ.ω.case = .c ∧ χ.ω.width = ω.width ∧
      (∃ u : ℤ × ℤ, χ.ω.E = translate u (coreDiagram ω.E)) ∧
      (∃ u : ℤ × ℤ, χ.D = translate u (if t < s then D else antitranspose D)) := by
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
  obtain ⟨χ', h1, h2, h3, h4, h5, hE, ⟨u, hu⟩⟩ := core_chart_d_full hl' hD' hD2' hca' hph' hst' hBt' hAs'
  rw [hF'] at h2
  have hper : χ'.rotate.ω.period = ω.period := by
    have : χ'.ω.period = ω.rotate.period := h3
    change χ'.ω.rotate.period = _
    rw [MarkedInner.period_rotate]; exact h3
  refine ⟨χ'.rotate, h1.rotate, ?_, hper, ?_, ?_, ?_, ?_⟩
  · have h6 := TwoRoots.chart_rotate h1 h2
    obtain ⟨u, hu⟩ := coreDiagram_rotate hP
    rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate] at h6
    exact (Chart.isChartOf_translate_iff _ _ _).1 h6
  · change χ'.ω.case.rotate = .c
    rw [h4]; rfl
  · change χ'.ω.rotate.width = ω.width
    rw [MarkedInner.width_rotate]; exact h5.trans (MarkedInner.width_rotate ω)
  · obtain ⟨u0, hu0⟩ := hE
    obtain ⟨u1, hu1⟩ := coreDiagram_rotate hl.1.1.1
    refine ⟨-u0 - u1 + 0, ?_⟩
    change SkewGluing.rotate χ'.ω.E = _
    rw [hu0]
    change SkewGluing.rotate (translate u0 (coreDiagram (SkewGluing.rotate ω.E))) = _
    rw [hu1, rotate_translate_eq, rotate_translate_eq, SkewGluing.rotate_rotate,
      SkewGluing.translate_translate]
    congr 1
    abel
  · have hcond : (ω.widthZ - (σ : ℤ) < ω.widthZ - (τ : ℤ)) ↔ (τ : ℤ) < σ := by constructor <;> intro h <;> omega
    change ∃ u, SkewGluing.rotate χ'.D = _
    rw [hu, rotate_translate_eq]
    by_cases hts : (τ : ℤ) < σ
    · have h' : ω.widthZ - (σ : ℤ) < ω.widthZ - (τ : ℤ) := hcond.2 hts
      simp only [h', hts, if_true, SkewGluing.rotate_rotate]
      exact ⟨-u, rfl⟩
    · have h' : ¬ (ω.widthZ - (σ : ℤ) < ω.widthZ - (τ : ℤ)) := fun h => hts (hcond.1 h)
      simp only [h', hts, if_false]
      refine ⟨-u, ?_⟩
      rw [rotate_antitranspose_rotate]

end SkewRibbonPeriod
