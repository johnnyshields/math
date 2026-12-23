-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureResidue.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureResidue.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PhaseClosureResidue.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PhaseClosure
import SkewRibbonPeriod.Aligned.LiftSection.PositiveQuotientAnti

/-!
# Residue quotients through an ordinary-(b) coincident mark, and at phase zero

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`): "A genuine ordinary gauge
carries its outer involution before these lists are read."

A positive ordinary-(b) coincident mark `ω` turns the antitransposition of its composite into the
composite of `ω^{AT}` (ordinary-(a) coincident), so the residue quotient of `ω ∘ A` at the phase
`σ` is the antitransposition `AT(A)` (`residueQuotient_coinB`).  The antitransposition also
carries a quotient at phase zero (`residueQuotient_antitranspose_zero`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The antitransposed mark of an ordinary-(b) coincident mark is ordinary-(a) coincident. -/
theorem CoinB.anti {ω : MarkedInner} {σ : ℤ} (h : CoinB ω σ) : CoinA ω.anti σ := by
  obtain ⟨hl, hW, hc, hp⟩ := h
  have hln : ω.IsLegalNonempty := ⟨hl, hW⟩
  refine ⟨MarkedInner.isLegal_anti hl hW, Or.inr ⟨?_, ?_, hln.isPhases_anti hp⟩⟩
  · rw [MarkedInner.anti_W]; exact (antitranspose_nonempty_iff).2 hW
  · rw [MarkedInner.anti_case, hc]; rfl

theorem CoinB.phase_range {ω : MarkedInner} {σ : ℤ} (h : CoinB ω σ) (hw : 0 < ω.width) :
    0 < σ ∧ σ < ω.width := by
  have := h.anti.phase_range (by rw [MarkedInner.width_anti]; exact hw)
  rwa [MarkedInner.width_anti] at this

/-- **The residue quotient of a composite through an ordinary-(b) coincident mark.**  The quotient
is the antitransposition of the outer. -/
theorem residueQuotient_coinB {ω : MarkedInner} {σ : ℤ} {A : Diagram} (h : CoinB ω σ)
    (hA : IsConnectedSkew A) : ResidueQuotient (ω.compose A) ω.period σ (antitranspose A) := by
  have ha := h.anti
  have hq := residueQuotient_coinA ha hA
  have hωl : ω.IsLegal := h.1
  have hω' : ω.anti.IsLegal := ha.1
  have hC : IsConnectedSkew (ω.anti.compose A) := hω'.isConnectedSkew_compose hA
  have hw : 0 < ω.width := by
    have := MarkedInner.IsLegalNonempty.width_pos ⟨hωl, h.2.1⟩
    have e : ω.widthZ = (ω.width : ℤ) := rfl
    omega
  have hrange := ha.phase_range (by rw [MarkedInner.width_anti]; exact hw)
  have hnar := hω'.2.2.1
  simp only [MarkedInner.IsNarrow, MarkedInner.widthZ] at hnar
  have hspan : (span (ω.anti.compose A) : ℤ) = (span A : ℤ) * ω.anti.period + ω.anti.width := by
    have := MarkedInner.span_compose hA hω'
    exact this
  have hper : ω.anti.period = ω.period := MarkedInner.period_anti ω
  have h2 := residueQuotient_antitranspose (V := ω.anti.compose A) (J := A)
    (q := ω.anti.period) (ρ := σ) (w := ω.anti.width) (R := span A) hC hA hspan rfl
    hω'.period_pos hrange.1 hrange.2 hnar.2 hq
  have e : antitranspose (ω.anti.compose A) = ω.compose A := by
    rw [MarkedInner.antitranspose_compose_of_isLegal hω' hA, MarkedInner.anti_anti]
  rw [e, hper] at h2
  exact h2

/-- **The quotient through antitransposition at phase zero.** -/
theorem residueQuotient_antitranspose_zero {V J : Diagram} {q : ℤ} {R : ℕ}
    (hV : IsConnectedSkew V) (hJ : IsConnectedSkew J) (hsV : (span V : ℤ) = R * q)
    (hsJ : span J = R) (hq : 0 < q) (h : ResidueQuotient V q 0 J) :
    ResidueQuotient (antitranspose V) q 0 (antitranspose J) := by
  have hsJ' : (span J : ℤ) = R := by exact_mod_cast hsJ
  have hq0 : q ≠ 0 := hq.ne'
  have hR0 : (0 : ℤ) ∈ betaY J := (betaY_iff_word hJ 0).2 (Or.inl rfl)
  have hRX : (R : ℤ) ∈ betaX J := by rw [betaX_iff_word hJ]; left; exact hsJ'.symm
  have hspV1 := span_pos hV
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [mem_betaX_antitranspose hV]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, c, hc⟩
      have hxc : x = q * c + 0 := by linarith
      have hc0 : 0 ≤ c := by
        by_contra hneg; replace hneg := not_le.1 hneg
        nlinarith
      have hcR : c ≤ R := by
        by_contra hneg; replace hneg := not_le.1 hneg
        have : (R + 1 : ℤ) ≤ c := by omega
        nlinarith
      have hxY : x ∉ betaY V ∨ x = span V := by
        rcases h3 with h3 | h3
        · exact Or.inr h3
        · exact Or.inl h3
      have hcY : c ∉ betaY J ∨ c = R := by
        rcases hxY with hxY | hxY
        · left; exact fun hcy => hxY (((h.2 x).2 ⟨c, hcy, hxc⟩).1)
        · right
          have : q * c = q * R := by rw [hsV] at hxY; linarith
          have := mul_left_cancel₀ hq0 this
          exact this
      refine ⟨c, ?_, by linarith⟩
      rw [mem_betaX_antitranspose hJ, hsJ']
      refine ⟨?_, hcR, ?_⟩
      · rcases hc0.lt_or_eq with h4 | h4
        · omega
        · exfalso
          rw [← h4] at hxc
          have : x = 0 := by linarith
          omega
      · rcases hcY with h5 | h5
        · exact Or.inr h5
        · exact Or.inl h5
    · rintro ⟨x', hx', rfl⟩
      rw [mem_betaX_antitranspose hJ, hsJ'] at hx'
      obtain ⟨a1, a2, a3⟩ := hx'
      refine ⟨⟨by nlinarith, by rw [hsV]; nlinarith, ?_⟩, x', by ring⟩
      rcases a3 with a3 | a3
      · left; rw [hsV, a3]; ring
      · right
        intro hy
        exact a3 (((h.2 _).1 ⟨hy, ⟨x', by ring⟩⟩).elim fun y' hy' => by
          have : y' = x' := mul_left_cancel₀ hq0 (by linarith [hy'.2])
          exact this ▸ hy'.1)
  · rw [mem_betaY_antitranspose hV]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, c, hc⟩
      have hyc : y = q * c + 0 := by linarith
      have hc0 : 0 ≤ c := by
        by_contra hneg; replace hneg := not_le.1 hneg
        nlinarith
      have hyX : y = 0 ∨ y ∉ betaX V := h3
      have hcX : c = 0 ∨ c ∉ betaX J := by
        rcases hyX with hy | hy
        · left
          have : q * c = 0 := by linarith
          rcases mul_eq_zero.1 this with h0 | h0
          · exact absurd h0 hq0
          · exact h0
        · right; exact fun hcx => hy (((h.1 y).2 ⟨c, hcx, hyc⟩).1)
      have hcR : c < R := by
        by_contra hneg; replace hneg := not_lt.1 hneg
        rcases hneg.lt_or_eq with h4 | h4
        · have : (R + 1 : ℤ) ≤ c := by omega
          nlinarith
        · rw [← h4] at hcX
          rcases hcX with h6 | h6
          · have h7 : (1 : ℤ) ≤ (R : ℤ) * q := by rw [← hsV]; exact hspV1
            rw [h6] at h7; simp at h7
          · exact h6 hRX
      refine ⟨c, ?_, by linarith⟩
      rw [mem_betaY_antitranspose hJ, hsJ']
      exact ⟨hc0, hcR, hcX⟩
    · rintro ⟨y', hy', rfl⟩
      rw [mem_betaY_antitranspose hJ, hsJ'] at hy'
      obtain ⟨a1, a2, a3⟩ := hy'
      refine ⟨⟨by nlinarith, by rw [hsV]; nlinarith, ?_⟩, y', by ring⟩
      rcases a3 with a3 | a3
      · left; rw [a3]; ring
      · right
        intro hx
        exact a3 (((h.1 _).1 ⟨hx, ⟨y', by ring⟩⟩).elim fun x' hx' => by
          have : x' = y' := mul_left_cancel₀ hq0 (by linarith [hx'.2])
          exact this ▸ hx'.1)

end SkewRibbonPeriod
