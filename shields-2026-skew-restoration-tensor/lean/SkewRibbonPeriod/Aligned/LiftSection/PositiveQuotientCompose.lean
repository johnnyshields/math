-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientCompose.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientCompose.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveQuotientCompose.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveResidueCompose
import SkewRibbonPeriod.Aligned.LiftSection.InductionStatement

/-!
# Residue quotients through a chain of marks

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): the residue class of the
source lists at the phase of a composite mark, read off the residue classes of its two factors.

`CoinA ω σ` says that `ω` is a legal mark that is empty (`σ = 0`) or ordinary-(a) coincident of
phase `σ`.  The residue quotient of a composite through such a mark (`residueQuotient_coinA`),
the composition of two residue quotients along the phase `d τ' + σ`
(`ResidueQuotient.compose`), and the effect of the half-turn on the phase and the quotient
(`residueQuotient_of_rotate`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **A legal mark that is empty or ordinary-(a) coincident, with its phase.** -/
def CoinA (ω : MarkedInner) (σ : ℤ) : Prop :=
  ω.IsLegal ∧ ((ω.W = ∅ ∧ σ = 0) ∨ (ω.W.Nonempty ∧ ω.case = .a ∧ ω.IsPhases σ σ))

theorem CoinA.legal {ω : MarkedInner} {σ : ℤ} (h : CoinA ω σ) : ω.IsLegal := h.1

/-- The phase of an empty-width coincident mark is zero. -/
theorem CoinA.phase_zero {ω : MarkedInner} {σ : ℤ} (h : CoinA ω σ) (hw : ω.width = 0) : σ = 0 := by
  rcases h.2 with ⟨-, h0⟩ | ⟨hW, -, hph⟩
  · exact h0
  · exfalso
    have := (MarkedInner.IsLegalNonempty.width_pos ⟨h.1, hW⟩)
    have h2 : ω.widthZ = 0 := by simp [MarkedInner.widthZ, hw]
    omega

/-- The phase of a positive coincident mark lies strictly inside the width. -/
theorem CoinA.phase_range {ω : MarkedInner} {σ : ℤ} (h : CoinA ω σ) (hw : 0 < ω.width) :
    0 < σ ∧ σ < ω.width := by
  rcases h.2 with ⟨hW, -⟩ | ⟨hW, -, hph⟩
  · exfalso
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    omega
  · obtain ⟨h1, h2, h3, h4, -, -⟩ := hph
    have e : ω.widthZ = (ω.width : ℤ) := rfl
    omega

/-- The phase of a positive coincident mark is below the period. -/
theorem CoinA.phase_lt_period {ω : MarkedInner} {σ : ℤ} (h : CoinA ω σ) (hw : 0 < ω.width) :
    σ < ω.period := by
  have hr := h.phase_range hw
  rcases h.2 with ⟨hW, -⟩ | ⟨hW, -, -⟩
  · exfalso
    have := MarkedInner.width_eq_zero_of_eq_empty hW
    omega
  · have := (MarkedInner.IsLegalNonempty.width_lt_period ⟨h.1, hW⟩)
    have e : ω.widthZ = (ω.width : ℤ) := rfl
    omega

/-- **The residue quotient of a composite through a coincident or empty mark.** -/
theorem residueQuotient_coinA {ω : MarkedInner} {σ : ℤ} {A : Diagram} (h : CoinA ω σ)
    (hA : IsConnectedSkew A) : ResidueQuotient (ω.compose A) ω.period σ A := by
  rcases h.2 with ⟨hW, rfl⟩ | ⟨hW, hca, hph⟩
  · have hemp : ω.IsLegalEmpty := ⟨h.1, hW⟩
    rw [← sub_zero ω.period, ← sub_zero (0 : ℤ)] at *
    refine ⟨fun x => ?_, fun y => ?_⟩
    · simpa using residue_betaX_compose hemp hA x
    · simpa using residue_betaY_compose hemp hA y
  · exact residueQuotient_compose_positive ⟨h.1, hW⟩ hA hca hph

/-- The same for a translate of the composite. -/
theorem residueQuotient_translate_coinA {ω : MarkedInner} {σ : ℤ} {A : Diagram} (h : CoinA ω σ)
    (hA : IsConnectedSkew A) (v : ℤ × ℤ) :
    ResidueQuotient (translate v (ω.compose A)) ω.period σ A := by
  have hC : IsConnectedSkew (ω.compose A) := h.1.isConnectedSkew_compose hA
  have := residueQuotient_coinA h hA
  exact ⟨fun x => by rw [mem_betaX_translate hC]; exact this.1 x,
    fun y => by rw [mem_betaY_translate hC]; exact this.2 y⟩

/-- **Two residue quotients compose along the phase `d τ' + σ`.** -/
theorem ResidueQuotient.compose {E V J : Diagram} {d q' σ τ' : ℤ} (hd : d ≠ 0)
    (h₁ : ResidueQuotient E d σ V) (h₂ : ResidueQuotient V q' τ' J) :
    ResidueQuotient E (d * q') (d * τ' + σ) J := by
  refine ⟨fun x => ?_, fun y => ?_⟩
  · constructor
    · rintro ⟨hx, c, hc⟩
      obtain ⟨v, hv, rfl⟩ := (h₁.1 x).1 ⟨hx, ⟨q' * c + τ', by linarith⟩⟩
      have h3 : q' ∣ v - τ' := ⟨c, mul_left_cancel₀ hd (by linarith)⟩
      obtain ⟨x', hx', rfl⟩ := (h₂.1 v).1 ⟨hv, h3⟩
      exact ⟨x', hx', by ring⟩
    · rintro ⟨x', hx', rfl⟩
      obtain ⟨hv, -⟩ := (h₂.1 (q' * x' + τ')).2 ⟨x', hx', rfl⟩
      obtain ⟨hx, -⟩ := (h₁.1 (d * (q' * x' + τ') + σ)).2 ⟨_, hv, rfl⟩
      exact ⟨by rwa [show d * q' * x' + (d * τ' + σ) = d * (q' * x' + τ') + σ by ring], x', by ring⟩
  · constructor
    · rintro ⟨hx, c, hc⟩
      obtain ⟨v, hv, rfl⟩ := (h₁.2 y).1 ⟨hx, ⟨q' * c + τ', by linarith⟩⟩
      have h3 : q' ∣ v - τ' := ⟨c, mul_left_cancel₀ hd (by linarith)⟩
      obtain ⟨y', hy', rfl⟩ := (h₂.2 v).1 ⟨hv, h3⟩
      exact ⟨y', hy', by ring⟩
    · rintro ⟨y', hy', rfl⟩
      obtain ⟨hv, -⟩ := (h₂.2 (q' * y' + τ')).2 ⟨y', hy', rfl⟩
      obtain ⟨hx, -⟩ := (h₁.2 (d * (q' * y' + τ') + σ)).2 ⟨_, hv, rfl⟩
      exact ⟨by rwa [show d * q' * y' + (d * τ' + σ) = d * (q' * y' + τ') + σ by ring], y', by ring⟩

/-- Residue quotients are insensitive to a diagram with the same lists. -/
theorem ResidueQuotient.congr_lists {E E' J : Diagram} {q ρ : ℤ}
    (hX : ∀ x, x ∈ betaX E ↔ x ∈ betaX E') (hY : ∀ y, y ∈ betaY E ↔ y ∈ betaY E')
    (h : ResidueQuotient E q ρ J) : ResidueQuotient E' q ρ J :=
  ⟨fun x => by rw [← hX]; exact h.1 x, fun y => by rw [← hY]; exact h.2 y⟩

/-- **The half-turn, in the other direction.**  If the half-turn of `E` has the residue quotient
`J` at phase `ρ`, then `E` has the half-turn of `J` at phase `u - ρ`, where `span E = R q + u`. -/
theorem residueQuotient_of_rotate {E J : Diagram} {q ρ u : ℤ} {R : ℕ} (hE : IsConnectedSkew E)
    (hJ : IsConnectedSkew J) (hsE : (span E : ℤ) = R * q + u) (hsJ : span J = R)
    (h : ResidueQuotient (rotate E) q ρ J) : ResidueQuotient E q (u - ρ) (rotate J) := by
  have hsJ' : (span J : ℤ) = R := by exact_mod_cast hsJ
  have hrE : IsConnectedSkew (rotate E) := isConnectedSkew_rotate hE
  have hsr : (span (rotate E) : ℤ) = span E := by rw [span_rotate]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · constructor
    · rintro ⟨hx, c, hc⟩
      have hy : (span E : ℤ) - x ∈ betaY (rotate E) := by
        rw [mem_betaY_rotate hE]; simpa using hx
      obtain ⟨y', hy', e⟩ := (h.2 _).1 ⟨hy, ⟨R - c, by rw [hsE]; linarith⟩⟩
      refine ⟨R - y', ?_, ?_⟩
      · rw [mem_betaX_rotate hJ, hsJ']; simpa using hy'
      · rw [hsE] at e; linarith
    · rintro ⟨x', hx', e⟩
      rw [mem_betaX_rotate hJ, hsJ'] at hx'
      obtain ⟨hy, d, hd⟩ := (h.2 ((span E : ℤ) - x)).2
        ⟨R - x', by simpa using hx', by rw [hsE, e]; ring⟩
      rw [mem_betaY_rotate hE] at hy
      exact ⟨by simpa using hy, ⟨x', by rw [e]; ring⟩⟩
  · constructor
    · rintro ⟨hy, c, hc⟩
      have hx : (span E : ℤ) - y ∈ betaX (rotate E) := by
        rw [mem_betaX_rotate hE]; simpa using hy
      obtain ⟨x', hx', e⟩ := (h.1 _).1 ⟨hx, ⟨R - c, by rw [hsE]; linarith⟩⟩
      refine ⟨R - x', ?_, ?_⟩
      · rw [mem_betaY_rotate hJ, hsJ']; simpa using hx'
      · rw [hsE] at e; linarith
    · rintro ⟨y', hy', e⟩
      rw [mem_betaY_rotate hJ, hsJ'] at hy'
      obtain ⟨hx, d, hd⟩ := (h.1 ((span E : ℤ) - y)).2
        ⟨R - y', by simpa using hy', by rw [hsE, e]; ring⟩
      rw [mem_betaX_rotate hE] at hx
      exact ⟨by simpa using hx, ⟨y', by rw [e]; ring⟩⟩

end SkewRibbonPeriod
