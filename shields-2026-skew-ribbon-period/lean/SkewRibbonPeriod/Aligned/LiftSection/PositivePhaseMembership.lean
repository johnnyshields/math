/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosureAssemble

/-!
# Membership of the residue phase in `{s, u - s}`: the strengthened induction, partly

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

The claim is that the residue phase `ρ` produced by the induction `posQuotAB_aux` for a coincident
fine mark of phase `σ` and width `w` is `σ` or `w - σ`.  `PosQuotD` is `PosQuot` with that
disjunction added to the conclusion.  Proved here: the half-turn step (`PosQuotD.of_rotate`), the
width-zero case, the base case `posQuotD_direct` (where `ρ = σ`), and the arithmetic of the
recursive step in the cases where the induction hypothesis returns the unflipped phase
(`phase_comp_unflipped`).

**What blocks.**  In the recursive step of `posQuotAB_recurse` the phase is `ρ = d ρ' + σz` and the
mark phase is `σ = d τ' + σz` (period `d` and phase `σz` of the fresh minimum `ζ`).  When the
induction hypothesis returns the flipped phase `ρ' = wμ - τ'` the new phase is `w - σ` exactly
when `2 σz = wz` (`phase_comp_flipped_iff`), and the induction hypothesis carries no information
excluding the flipped phase at the quotient level while the phase of `ζ` is not its own
half-turn.  Strengthening the induction with the disjunction alone therefore does not close.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- **`PosQuot` with the residue phase `ρ` equal to `σ` or `w - σ`.** -/
def PosQuotD (χ₁ χ₂ : Chart) (k b : ℕ) : Prop :=
  ∀ σ : ℤ, CoinA χ₂.ω σ → ∃ (ρ : ℤ) (J : Diagram), IsConnectedSkew J ∧ span J = k + b ∧
    (χ₂.ω.width = 0 → ρ = 0) ∧ (0 < χ₂.ω.width → 0 < ρ ∧ ρ < χ₂.ω.width) ∧
    ResidueQuotient χ₁.ω.E χ₂.period ρ J ∧ (ρ = σ ∨ ρ = (χ₂.ω.width : ℤ) - σ)

/-- The strengthened statement implies the original. -/
theorem PosQuotD.posQuot {χ₁ χ₂ : Chart} {k b : ℕ} (h : PosQuotD χ₁ χ₂ k b) :
    PosQuot χ₁ χ₂ k b := fun σ hσ => by
  obtain ⟨ρ, J, h1, h2, h3, h4, h5, -⟩ := h σ hσ
  exact ⟨ρ, J, h1, h2, h3, h4, h5⟩

/-- **The half-turn step.**  Rotating the first chart sends `ρ` to `w - ρ`, which preserves the
disjunction. -/
theorem PosQuotD.of_rotate {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    (h : PosQuotD χ₁.rotate χ₂ k b) : PosQuotD χ₁ χ₂ k b := by
  intro σ hσ
  obtain ⟨ρ, J, hJ, hs, h0, hr, hq, hd⟩ := h σ hσ
  have hE : IsConnectedSkew χ₁.ω.E := H.proper₁.2.2.2.1.1
  rw [Chart.rotate_ω, MarkedInner.rotate_E] at hq
  refine ⟨(χ₂.ω.width : ℤ) - ρ, rotate J, isConnectedSkew_rotate hJ, by rw [span_rotate, hs],
    fun h' => ?_, fun h' => ?_, ?_, ?_⟩
  · have := h0 h'; rw [h', this]; simp
  · have := hr h'; constructor <;> linarith [this.1, this.2]
  · refine residueQuotient_of_rotate hE hJ ?_ hs hq
    rw [H.span_E']; push_cast; rfl
  · rcases hd with h' | h'
    · right; rw [h']
    · left; rw [h']; ring

/-- **The width-zero case**: the phase is zero, hence equal to `σ`. -/
theorem posQuotD_width_zero {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) (hw0 : χ₂.ω.width = 0) : PosQuotD χ₁ χ₂ k b := by
  intro σ hσ
  obtain ⟨J, hJc, hs, hL⟩ := class_quotient_lists hJ H
  have hσ0 := hσ.phase_zero hw0
  exact ⟨0, J, hJc, hs, fun _ => rfl, fun h => absurd hw0 h.ne',
    (residueQuotient_zero_iff _ _ _).2 (hL hw0), Or.inl (hσ0.symm)⟩

/-- **The base case**: a proper chart of the first parent carrying the mark of the second chart
gives the phase `σ` itself. -/
theorem posQuotD_direct {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ} (H : QuotientHyp n χ₁ χ₂ k b)
    {ψ : Chart} (hψ : ψ.IsProperLegal) (hc : ψ.IsChartOf χ₁.parent) (hω : ψ.ω = χ₂.ω) :
    PosQuotD χ₁ χ₂ k b := by
  intro σ hσ
  have hq : 0 < χ₂.period := H.proper₂.2.2.2.period_pos
  have hψp : ψ.period = χ₂.period := by
    unfold Chart.period; rw [hω]
  have hlt : ψ.period < χ₁.period := by
    rw [H.period, hψp]
    have := H.hk
    nlinarith
  have hdvd : ψ.period ∣ χ₁.period := by
    rw [H.period, hψp]; exact ⟨k, by ring⟩
  obtain ⟨V, t, hV, hV2, hE, -, -⟩ := gluing_divisible hψ H.proper₁ hc ⟨0, (SkewGluing.translate_zero).symm⟩
    hlt hdvd
  have hspE : (span χ₁.ω.E : ℤ) = χ₁.period + χ₁.ω.width := H.proper₁.2.2.2.1.span_eq
  have h1 : span χ₁.ω.E = span (χ₂.ω.compose V) := by
    rw [hE, span_translate, hω]
  have h2 := MarkedInner.span_compose hV H.proper₂.2.2.2
  have h3 : (span V : ℤ) * χ₂.period = (k + b) * χ₂.period := by
    have h4 : (span χ₁.ω.E : ℤ) = span (χ₂.ω.compose V) := by exact_mod_cast h1
    have h6 := H.period
    have h7 := H.width
    unfold Chart.period at *
    rw [h2] at h4
    nlinarith
  have h5 := mul_right_cancel₀ hq.ne' h3
  have hsp : span V = k + b := by exact_mod_cast h5
  have hηl : χ₂.ω.IsLegal := H.proper₂.2.2.2
  have hC : IsConnectedSkew (χ₂.ω.compose V) := hηl.isConnectedSkew_compose hV
  refine ⟨σ, V, hV, hsp, fun h0 => hσ.phase_zero h0, fun h0 => hσ.phase_range h0, ?_, Or.inl rfl⟩
  rw [hE, hω]
  have := residueQuotient_coinA hσ hV
  exact ⟨fun x => by rw [mem_betaX_translate hC]; exact this.1 x,
    fun y => by rw [mem_betaY_translate hC]; exact this.2 y⟩

/-- **Recursive arithmetic, unflipped.**  With `w = d wμ + wz`, `σ = d τ' + σz` and the quotient
phase `ρ' = τ'`, the composed phase is `σ`. -/
theorem phase_comp_unflipped {d σz τ' ρ' : ℤ} (h : ρ' = τ') :
    d * ρ' + σz = d * τ' + σz := by rw [h]

/-- **Recursive arithmetic, flipped.**  With the quotient phase `ρ' = wμ - τ'`, the composed phase
is `w - σ` exactly when `2 σz = wz`. -/
theorem phase_comp_flipped_iff {d wμ wz σz τ' : ℤ} :
    d * (wμ - τ') + σz = (d * wμ + wz) - (d * τ' + σz) ↔ 2 * σz = wz := by
  constructor <;> intro h <;> linarith

end SkewRibbonPeriod
