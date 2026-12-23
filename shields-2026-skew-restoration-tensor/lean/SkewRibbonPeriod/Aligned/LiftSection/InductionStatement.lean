-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/InductionStatement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/InductionStatement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/InductionStatement.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.InductionInjective
import SkewRibbonPeriod.Aligned.LiftSection.QuotientResidue

/-!
# The literal capped core quotient and the residue-class identities

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:capped-core-quotient`).

`ResidueQuotient E q ρ J` is the identity `X_E ∩ (ρ + qℤ) = q X_J + ρ`, `Y_E ∩ (ρ + qℤ) = q Y_J + ρ`.
At `ρ = 0` it is `ListQuot`.  For an empty legal mark `ω` of period `q`, the literal composition
`E = ω ∘ J` (up to translation) holds exactly when the zero residue class is `q` times the lists of
`J` and `E` reads as the mark `ω.E` off the multiples of `q` (`literal_iff_listQuot_agrees`): the
beta lists determine a connected diagram up to translation (`exists_translate_of_lists_eq`).  The
half-turn changes the phase `ρ` to `u - ρ` and rotates the quotient (`residueQuotient_rotate`).

`LiteralInduction` and `PositiveOffsetQuotient` are the statements of the strengthened induction at an
empty mark and at a positive coincident mark.  The empty statement is reduced to the agreement of `E`
with the mark off the multiples of `q` (`literalInduction_of_agrees`); the positive statement is
stated, with the coincident-phase hypothesis left as a parameter because the tree carries no notion
of the phase of a mark.

Sorry-free.

**Differs from the paper's route.** The paper carries the literal composition `E₀ = J₀ ∘_{η₀} U₀`
through the induction.  The tree carries only the list-level invariant (`class_quotient_lists`), and
the literal composition is recovered from it plus the off-residue agreement of `E` with `U`.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-! ### The residue-class identity at a general phase -/

/-- **The residue quotient at phase `ρ`.**  The entries of the lists of `E` congruent to `ρ` modulo
`q` are exactly `q` times the lists of `J`, plus `ρ`. -/
def ResidueQuotient (E : Diagram) (q ρ : ℤ) (J : Diagram) : Prop :=
  (∀ x : ℤ, (x ∈ betaX E ∧ q ∣ x - ρ) ↔ ∃ x' ∈ betaX J, x = q * x' + ρ) ∧
  (∀ y : ℤ, (y ∈ betaY E ∧ q ∣ y - ρ) ↔ ∃ y' ∈ betaY J, y = q * y' + ρ)

/-- At phase zero the residue quotient is the list-level quotient. -/
theorem residueQuotient_zero_iff (E : Diagram) (q : ℤ) (J : Diagram) :
    ResidueQuotient E q 0 J ↔ ListQuot E q J := by
  unfold ResidueQuotient ListQuot
  simp only [sub_zero, add_zero]

/-- **The half-turn changes the phase to `u - ρ` and rotates the quotient.**  If `E` has span
`R q + u` and `J` has span `R`, the half-turn of `E` has the half-turn of `J` as its quotient at
phase `u - ρ`. -/
theorem residueQuotient_rotate {E J : Diagram} {q ρ u : ℤ} {R : ℕ} (hE : IsConnectedSkew E)
    (hJ : IsConnectedSkew J) (hsE : (span E : ℤ) = R * q + u) (hsJ : span J = R)
    (h : ResidueQuotient E q ρ J) : ResidueQuotient (rotate E) q (u - ρ) (rotate J) := by
  have hsJ' : (span J : ℤ) = R := by exact_mod_cast hsJ
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [mem_betaX_rotate hE]
    constructor
    · rintro ⟨hx, c, hc⟩
      obtain ⟨y', hy', e⟩ := (h.2 _).1 ⟨hx, ⟨R - c, by rw [hsE]; linarith⟩⟩
      refine ⟨R - y', ?_, ?_⟩
      · rw [mem_betaX_rotate hJ, hsJ']; simpa using hy'
      · rw [hsE] at e; linarith
    · rintro ⟨x', hx', e⟩
      rw [mem_betaX_rotate hJ, hsJ'] at hx'
      obtain ⟨hy, d, hd⟩ := (h.2 ((span E : ℤ) - x)).2
        ⟨R - x', by simpa using hx', by rw [hsE, e]; ring⟩
      exact ⟨hy, ⟨x', by rw [e]; ring⟩⟩
  · rw [mem_betaY_rotate hE]
    constructor
    · rintro ⟨hy, c, hc⟩
      obtain ⟨x', hx', e⟩ := (h.1 _).1 ⟨hy, ⟨R - c, by rw [hsE]; linarith⟩⟩
      refine ⟨R - x', ?_, ?_⟩
      · rw [mem_betaY_rotate hJ, hsJ']; simpa using hx'
      · rw [hsE] at e; linarith
    · rintro ⟨y', hy', e⟩
      rw [mem_betaY_rotate hJ, hsJ'] at hy'
      obtain ⟨hx, d, hd⟩ := (h.1 ((span E : ℤ) - y)).2
        ⟨R - y', by simpa using hy', by rw [hsE, e]; ring⟩
      exact ⟨hx, ⟨y', by rw [e]; ring⟩⟩

/-! ### The literal composition at an empty mark -/

/-- **`E` reads as the mark off the multiples of `q`.**  Strictly inside the span, an entry of the
upper (lower) list of `E` that is not a multiple of the period lies in the list exactly when the
mark's own word does.  This is the content of the matched end windows that is not already in the
zero residue class. -/
def AgreesOffMark (E : Diagram) (ω : MarkedInner) : Prop :=
  ∀ x : ℕ, 1 ≤ x → x < span E → x % ω.period.toNat ≠ 0 →
    ((x : ℤ) ∈ betaX E ↔ wordB ω.E ((x % ω.period.toNat : ℕ) : ℤ) = 1) ∧
    ((x : ℤ) ∈ betaY E ↔ wordA ω.E ((x % ω.period.toNat : ℕ) : ℤ) = 1)

private theorem dvd_iff_mod {ω : MarkedInner} (h : ω.IsLegalEmpty) (x : ℕ) :
    ω.period ∣ (x : ℤ) ↔ x % ω.period.toNat = 0 := by
  conv_lhs => rw [← h.1.period_toNat_cast]
  rw [Int.natCast_dvd_natCast, Nat.dvd_iff_mod_eq_zero]

/-- **The literal composition at an empty mark.**  `E` is a translate of `J ∘_ω U`, `U = ω.E`,
exactly when its zero residue class is `q` times the lists of `J` and it agrees with the mark off the
multiples of `q`. -/
theorem literal_iff_listQuot_agrees {ω : MarkedInner} {E J : Diagram} (h : ω.IsLegalEmpty)
    (hE : IsConnectedSkew E) (hJ : IsConnectedSkew J)
    (hspan : (span E : ℤ) = span J * ω.period) :
    (∃ v, E = translate v (ω.compose J)) ↔ ListQuot E ω.period J ∧ AgreesOffMark E ω := by
  have hC : IsConnectedSkew (ω.compose J) := h.1.isConnectedSkew_compose hJ
  have hsC := span_compose_empty_int h hJ
  have hp := h.period_pos
  constructor
  · rintro ⟨v, rfl⟩
    have hT : IsConnectedSkew (translate v (ω.compose J)) := isConnectedSkew_translate v hC
    refine ⟨⟨fun x => ?_, fun y => ?_⟩, fun x h1 h2 h3 => ?_⟩
    · rw [mem_betaX_translate hC]; exact residue_betaX_compose h hJ x
    · rw [mem_betaY_translate hC]; exact residue_betaY_compose h hJ y
    · rw [span_translate] at h2
      rw [mem_betaX_translate hC, mem_betaY_translate hC]
      exact ⟨betaX_compose_off h hJ h1 h2 h3, betaY_compose_off h hJ h1 h2 h3⟩
  · rintro ⟨hL, hA⟩
    have hsC' : span E = span (ω.compose J) := by
      have : (span E : ℤ) = span (ω.compose J) := by rw [hspan, hsC]
      exact_mod_cast this
    have hX : betaX (ω.compose J) = betaX E := by
      ext x
      constructor
      · intro hx
        obtain ⟨hx0, hx1⟩ := betaX_bounds hC hx
        by_cases hd : ω.period ∣ x
        · obtain ⟨x', hx', rfl⟩ := (residue_betaX_compose h hJ x).1 ⟨hx, hd⟩
          exact ((hL.1 _).2 ⟨x', hx', rfl⟩).1
        · lift x to ℕ using hx0.le
          have hlt : x < span (ω.compose J) := by
            rcases lt_or_eq_of_le hx1 with h' | h'
            · exact_mod_cast h'
            · exfalso; apply hd; rw [hsC] at h'
              exact (by exact_mod_cast h' : (x : ℤ) = _) ▸ Dvd.intro_left _ rfl
          have h3 : x % ω.period.toNat ≠ 0 := fun h0 => hd ((dvd_iff_mod h x).2 h0)
          rw [betaX_compose_off h hJ (by omega) hlt h3] at hx
          exact (hA x (by omega) (by omega) h3).1.2 hx
      · intro hx
        obtain ⟨hx0, hx1⟩ := betaX_bounds hE hx
        by_cases hd : ω.period ∣ x
        · obtain ⟨x', hx', rfl⟩ := (hL.1 x).1 ⟨hx, hd⟩
          exact ((residue_betaX_compose h hJ _).2 ⟨x', hx', rfl⟩).1
        · lift x to ℕ using hx0.le
          have hlt : x < span E := by
            rcases lt_or_eq_of_le hx1 with h' | h'
            · exact_mod_cast h'
            · exfalso; apply hd; rw [hspan] at h'
              exact (by exact_mod_cast h' : (x : ℤ) = _) ▸ Dvd.intro_left _ rfl
          have h3 : x % ω.period.toNat ≠ 0 := fun h0 => hd ((dvd_iff_mod h x).2 h0)
          rw [betaX_compose_off h hJ (by omega) (hsC' ▸ hlt) h3]
          exact (hA x (by omega) hlt h3).1.1 hx
    have hY : betaY (ω.compose J) = betaY E := by
      ext y
      constructor
      · intro hy
        obtain ⟨hy0, hy1⟩ := betaY_bounds hC hy
        by_cases hd : ω.period ∣ y
        · obtain ⟨y', hy', rfl⟩ := (residue_betaY_compose h hJ y).1 ⟨hy, hd⟩
          exact ((hL.2 _).2 ⟨y', hy', rfl⟩).1
        · lift y to ℕ using hy0
          have hlt : y < span (ω.compose J) := by exact_mod_cast hy1
          have h3 : y % ω.period.toNat ≠ 0 := fun h0 => hd ((dvd_iff_mod h y).2 h0)
          have h1 : 1 ≤ y := by
            rcases Nat.eq_zero_or_pos y with h0 | h0
            · exact absurd (by simp [h0]) hd
            · exact h0
          rw [betaY_compose_off h hJ h1 hlt h3] at hy
          exact (hA y h1 (by omega) h3).2.2 hy
      · intro hy
        obtain ⟨hy0, hy1⟩ := betaY_bounds hE hy
        by_cases hd : ω.period ∣ y
        · obtain ⟨y', hy', rfl⟩ := (hL.2 y).1 ⟨hy, hd⟩
          exact ((residue_betaY_compose h hJ _).2 ⟨y', hy', rfl⟩).1
        · lift y to ℕ using hy0
          have hlt : y < span E := by exact_mod_cast hy1
          have h3 : y % ω.period.toNat ≠ 0 := fun h0 => hd ((dvd_iff_mod h y).2 h0)
          have h1 : 1 ≤ y := by
            rcases Nat.eq_zero_or_pos y with h0 | h0
            · exact absurd (by simp [h0]) hd
            · exact h0
          rw [betaY_compose_off h hJ h1 (hsC' ▸ hlt) h3]
          exact (hA y h1 hlt h3).2.1 hy
    exact exists_translate_of_lists_eq hC hE hX hY

/-! ### The strengthened induction, stated -/

/-- **A window comparison of `E` against `U` at the first end.**  The entries of the upper list of
`E` strictly between `0` and `q` lie in the upper list of `U`, and the lower list of `U` lies in
that of `E`. -/
def EndWindow (E U : Diagram) (q : ℕ) : Prop :=
  (∀ x ∈ betaX E, 0 < x → x < q → x ∈ betaX U) ∧ ∀ y ∈ betaY U, y ∈ betaY E

/-- **The matched complete end windows of `E` and `U`**: the window comparison at the first end of
the pair and at the first end of its half-turn, which is the last end of the pair. -/
def MatchedEndWindows (E U : Diagram) (q : ℕ) : Prop :=
  EndWindow E U q ∧ EndWindow (rotate E) (rotate U) q

/-- **The matched windows determine the off-residue content of `E`.**  This is the part of the
strengthened induction that the list-level invariant does not carry: `E` reads as the supplied
fine inner off the multiples of the period. -/
def WindowsGiveAgreement : Prop :=
  ∀ {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ}, JointBelow n → QuotientHyp n χ₁ χ₂ k b →
    χ₂.ω.width = 0 → MatchedEndWindows χ₁.ω.E χ₂.ω.E χ₂.period.toNat →
    AgreesOffMark χ₁.ω.E χ₂.ω

/-- **The strengthened induction at an empty fine mark** (`eq:capped-core-quotient`).  Under the
hypotheses of `prop:class-quotient`, an empty fine mark, and the matched end windows of the two
displayed inners, the coarse inner is literally a translate of the quotient parent composed through
the fine mark. -/
def LiteralInduction : Prop :=
  ∀ {n : ℕ} {χ₁ χ₂ : Chart} {k b : ℕ}, JointBelow n → QuotientHyp n χ₁ χ₂ k b →
    χ₂.ω.width = 0 → MatchedEndWindows χ₁.ω.E χ₂.ω.E χ₂.period.toNat →
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
      ∃ v, χ₁.ω.E = translate v (χ₂.ω.compose J)

/-- **The residue identities at a positive coincident mark** (`eq:capped-core-quotient` and the
residue identities after it).  `Coin ω τ` says that `ω` is an ordinary-(a) coincident mark of phase
`τ`, `0 < τ < w`; the composite `J ∘_ω U` has the quotient `J` at phase `τ`.  The tree carries no
notion of the phase of a mark, so the hypothesis is a parameter. -/
def PositiveOffsetQuotient (Coin : MarkedInner → ℤ → Prop) : Prop :=
  ∀ (ω : MarkedInner) (τ : ℤ) (J : Diagram), ω.IsLegal → 0 < τ → τ < ω.widthZ → Coin ω τ →
    IsConnectedSkew J → ResidueQuotient (ω.compose J) ω.period τ J

/-- **The empty-width literal composition, from the list-level class quotient.**  The list-level
invariant `class_quotient_lists` upgrades to the literal composition as soon as the coarse inner reads
as the fine mark off the multiples of the period. -/
theorem class_quotient_literal_of_agrees {n : ℕ} (hJ : JointBelow n) {χ₁ χ₂ : Chart} {k b : ℕ}
    (H : QuotientHyp n χ₁ χ₂ k b) (h0 : χ₂.ω.width = 0) (hA : AgreesOffMark χ₁.ω.E χ₂.ω) :
    ∃ J : Diagram, IsConnectedSkew J ∧ span J = k + b ∧
      ∃ v, χ₁.ω.E = translate v (χ₂.ω.compose J) := by
  obtain ⟨J, hJc, hs, hL⟩ := class_quotient_lists hJ H
  have hηl := H.proper₂.2.2.2
  have hemp : χ₂.ω.IsLegalEmpty := ⟨hηl, (isEmptyMark_of_width hηl.1 h0).1⟩
  refine ⟨J, hJc, hs, (literal_iff_listQuot_agrees hemp H.proper₁.2.2.2.1.1 hJc ?_).2 ⟨hL h0, hA⟩⟩
  rw [H.span_E h0, hs]; push_cast; rfl

/-- The strengthened induction at an empty mark follows from the class quotient and the agreement of
the matched windows with the off-residue content. -/
theorem literalInduction_of_windows (h : WindowsGiveAgreement) : LiteralInduction :=
  fun hJ H h0 hw => class_quotient_literal_of_agrees hJ H h0 (h hJ H h0 hw)

/-- The literal composition gives back the residue quotient at phase zero, and its half-turn
statement follows from `residueQuotient_rotate`. -/
theorem literal_residueQuotient {ω : MarkedInner} {E J : Diagram} (h : ω.IsLegalEmpty)
    (hJ : IsConnectedSkew J) (hL : ∃ v, E = translate v (ω.compose J)) :
    ResidueQuotient E ω.period 0 J := by
  obtain ⟨v, rfl⟩ := hL
  have hC : IsConnectedSkew (ω.compose J) := h.1.isConnectedSkew_compose hJ
  rw [residueQuotient_zero_iff]
  exact ⟨fun x => by rw [mem_betaX_translate hC]; exact residue_betaX_compose h hJ x,
    fun y => by rw [mem_betaY_translate hC]; exact residue_betaY_compose h hJ y⟩

end SkewRibbonPeriod
