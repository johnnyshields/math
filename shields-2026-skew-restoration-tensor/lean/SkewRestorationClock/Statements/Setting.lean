/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Statements/Setting.lean (setting of the headline statements: marked fiber, joint package, charts of a given pitch)
import SkewGluing.MainTheorems

/-!
# The setting of the headline statements

Formalizes `shields-2026-skew-restoration-clock.tex`, «Introduction» (`sec:intro`), with
«The prescribed marked fiber» (`sec:fiber`): the objects the headline statements speak about,
all against the skew Schur function `cellSchur` of the copied `SkewGluing` base.

The charts, source-minimal charts, keys, rooted diagrams, connected Schur classes, rotation mates
and composition presentations are the copied `SkewGluing` objects: `Chart`, `Chart.IsProperLegal`,
`Chart.IsChartOf`, `Chart.score`, `Chart.IsSourceMinimal`, `Chart.key`, `HasProperChart`,
`connectedClass`, `RotationMates`, `Presentation`.  This file adds:

* Charts of pitch `p`: `IsProperLegalOfPitch`, the proper pitches `properPitches F`.  The width
  `w`, the spans `N_D`, `N_E`, `N_F` are `χ.ω.width`, `span χ.D`, `span χ.ω.E`, `span F`; the
  pitch is `χ.period = N_E - w`.  `IsProperLegalOfPitch.span_data` is the span law
  `N_F = M p + w`, `N_E = p + w`, `p, M ≥ 2`, `w < p`, and `IsProperLegalOfPitch.score_eq` the
  score `(w, N_E) = (N mod p, p + N mod p)`.
* The prescribed marked fiber `𝓕(ω, s_D)`: `markedFiber`, with its relation to the copied
  `fiber` and `fiberClass` (`markedFiber_eq_translates_fiber`, `markedFiber_eq_fiberClass`).
* The lower joint package `J(n-1)`: `TerminalRigidityBelow`, `KeyInvarianceAt`,
  `KeyInvarianceBelow`, `LowerJointPackage`.
* The connected composition-and-reversal classification `ConnectedClassification`, and its
  equivalence with the copied `CommonPresentations` (`connectedClassification_iff`).

Sorry-free.
-/

namespace SkewRestorationClock

open SkewGluing

/-! ### Charts of a given pitch -/

/-- A proper legal chart `F = D ∘_ω E` of pitch `p`.  The pitch of a legal chart is
`p = N_E - w = c(v)` (`MarkedInner.IsWellFormed.span_eq`), the period of its mark. -/
def IsProperLegalOfPitch (χ : Chart) (p : ℕ) : Prop :=
  χ.IsProperLegal ∧ χ.period = p

/-- The proper pitches of a diagram: the pitches of its proper legal charts (the diagram being
read up to translation). -/
def properPitches (F : Diagram) : Set ℕ :=
  {p | ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧ χ.period = p}

/-- The pitch of a proper legal chart, as a natural number. -/
theorem isProperLegalOfPitch_toNat {χ : Chart} (h : χ.IsProperLegal) :
    IsProperLegalOfPitch χ χ.period.toNat :=
  ⟨h, (Int.toNat_of_nonneg h.2.2.2.period_pos.le).symm⟩

theorem hasProperChart_iff_nonempty_properPitches {F : Diagram} :
    HasProperChart F ↔ (properPitches F).Nonempty := by
  constructor
  · rintro ⟨χ, h1, h2⟩
    exact ⟨χ.period.toNat, χ, h1, h2, (isProperLegalOfPitch_toNat h1).2⟩
  · rintro ⟨p, χ, h1, h2, -⟩
    exact ⟨χ, h1, h2⟩

/-! ### Elementary facts on proper legal charts -/

/-- **The span law and its consequences** (`sec:intro`).  A proper legal chart of `F` of pitch
`p` and width `w`, with outer span `M = N_D`, satisfies
`N_F = M p + w`, `N_E = p + w`, `p, M ≥ 2`, `w < p`. -/
theorem IsProperLegalOfPitch.span_data {χ : Chart} {F : Diagram} {p : ℕ}
    (h : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) :
    span F = span χ.D * p + χ.ω.width ∧ span χ.ω.E = p + χ.ω.width ∧ 2 ≤ span χ.D ∧
      2 ≤ p ∧ χ.ω.width < p := by
  obtain ⟨⟨hD, hc, hcE, hω⟩, hp⟩ := h
  obtain ⟨t, rfl⟩ := hF
  have hpp : (χ.ω.period : ℤ) = p := hp
  have hq := hω.period_pos
  have hn : 0 ≤ (χ.ω.width : ℤ) ∧ (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1
  have hspan := MarkedInner.span_compose hD hω
  have hE := hω.1.span_eq
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hc
  have hEs : 2 ≤ span χ.ω.E := two_le_span_of_two_le_card hω.1.1 hcE
  have hNE : (span χ.ω.E : ℤ) = p + χ.ω.width := by rw [hE, hpp]
  refine ⟨?_, ?_, hM, ?_, ?_⟩
  · have : (span χ.parent : ℤ) = span χ.D * p + χ.ω.width := by
      rw [← hpp]; exact hspan
    rw [span_translate]
    exact_mod_cast this
  · exact_mod_cast hNE
  · omega
  · omega

/-- The score `(w, N_E)` of a proper legal chart of `F` and pitch `p` is
`(N mod p, p + N mod p)`: it depends only on the pitch and the span of `F`. -/
theorem IsProperLegalOfPitch.score_eq {χ : Chart} {F : Diagram} {p : ℕ}
    (h : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) :
    χ.score = SkewGluing.score (span F) p := by
  have := h.1.score_eq hF
  rw [h.2] at this
  simpa using this

/-! ### The prescribed marked fiber -/

/-- The prescribed marked fiber `𝓕(ω, Q)` for `Q = s_D`, read up to translation as the paper reads
diagrams:
`{B ∘_ω E, B ∘_{ω*} E* : B connected, |B| ≥ 2, s_B = Q}`, with `ω*` the half-turn
`MarkedInner.rotate` of the whole marked inner (the new lower copy is the half-turn of `W₊`). -/
def markedFiber (ω : MarkedInner) (Q : Lambda) : Set Diagram :=
  {F | ∃ B : Diagram, IsConnectedSkew B ∧ 2 ≤ B.card ∧ cellSchur B = Q ∧
    ((∃ t, F = translate t (ω.compose B)) ∨ ∃ t, F = translate t (ω.rotate.compose B))}

/-- Bridge to the copied `SkewGluing.fiber`: the copied fiber (as cell sets, the composition
formula's representatives) read up to translation is the marked fiber.  The fiber of the copied
base is `{ω.compose A, ω.rotate.compose A : A connected, |A| ≥ 2, s A = Q}`. -/
theorem markedFiber_eq_translates_fiber (ω : MarkedInner) (Q : Lambda) :
    markedFiber ω Q = {F | ∃ F' ∈ fiber cellSchur ω Q, ∃ t : ℤ × ℤ, F = translate t F'} := by
  ext F
  constructor
  · rintro ⟨B, hB, hc, hQ, ⟨t, ht⟩ | ⟨t, ht⟩⟩
    · exact ⟨ω.compose B, ⟨B, hB, hc, hQ, Or.inl rfl⟩, t, ht⟩
    · exact ⟨ω.rotate.compose B, ⟨B, hB, hc, hQ, Or.inr rfl⟩, t, ht⟩
  · rintro ⟨F', ⟨B, hB, hc, hQ, h | h⟩, t, rfl⟩
    · exact ⟨B, hB, hc, hQ, Or.inl ⟨t, by rw [h]⟩⟩
    · exact ⟨B, hB, hc, hQ, Or.inr ⟨t, by rw [h]⟩⟩

/-- The prescribed marked fiber is the copied `fiberClass` of the outer function `cellSchur`. -/
theorem markedFiber_eq_fiberClass (ω : MarkedInner) (Q : Lambda) :
    markedFiber ω Q = fiberClass cellSchur ω Q :=
  markedFiber_eq_translates_fiber ω Q

/-- The parent of a proper legal chart lies in its own prescribed marked fiber. -/
theorem parent_mem_markedFiber {χ : Chart} (h : χ.IsProperLegal) :
    χ.parent ∈ markedFiber χ.ω (cellSchur χ.D) :=
  ⟨χ.D, h.1, h.2.1, rfl, Or.inl ⟨0, translate_zero.symm⟩⟩

/-- A translate of the parent of a proper legal chart lies in its own prescribed marked fiber. -/
theorem translate_parent_mem_markedFiber {χ : Chart} (h : χ.IsProperLegal) (t : ℤ × ℤ) :
    translate t χ.parent ∈ markedFiber χ.ω (cellSchur χ.D) :=
  ⟨χ.D, h.1, h.2.1, rfl, Or.inl ⟨t, rfl⟩⟩

/-! ### The lower joint package `J(n-1)` -/

/-- Terminal rigidity strictly below area `n` (`TR`): a chartless connected diagram of fewer than
`n` cells has only itself and its half-turn as connected Schur mates. -/
def TerminalRigidityBelow (n : ℕ) : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G → F.card < n →
    cellSchur G = cellSchur F → ¬ HasProperChart F → RotationMates F G

/-- Rooted-key invariance of a given area: already rooted connected Schur mates `F`, `H` of `n`
cells have equal keys, at whatever source-minimal charts the key is read. -/
def KeyInvarianceAt (n : ℕ) : Prop :=
  ∀ F H : Diagram, IsConnectedSkew F → IsConnectedSkew H → F.card = n →
    cellSchur H = cellSchur F → HasProperChart F → HasProperChart H →
    ∀ χ χ' : Chart, χ.IsSourceMinimal F → χ'.IsSourceMinimal H → χ.key = χ'.key

/-- Rooted-key invariance strictly below area `n`. -/
def KeyInvarianceBelow (n : ℕ) : Prop := ∀ m < n, KeyInvarianceAt m

/-- **The lower joint package `J(n-1)`**: the two assertions at every occupied area strictly
less than `n`: terminal rigidity (a chartless connected diagram has only itself and its half-turn
as connected Schur mates) and rooted-key invariance (already rooted Schur mates have equal keys). -/
def LowerJointPackage (n : ℕ) : Prop :=
  TerminalRigidityBelow n ∧ KeyInvarianceBelow n

/-! ### The connected classification -/

/-- **The connected composition-and-reversal classification**: two connected skew diagrams are
Schur-equivalent if and only if they admit legal left-associated composition presentations with
connected factors agreeing up to independent half-turns, with the marks transported accordingly
(the connected case of the McNamara--van Willigenburg conjecture, without its class-size clause).
The diagrams are read up to translation. -/
def ConnectedClassification : Prop :=
  ∀ F G : Diagram, IsConnectedSkew F → IsConnectedSkew G →
    (cellSchur F = cellSchur G ↔
      ∃ π π' : Presentation, π.IsLegal ∧ π'.IsLegal ∧ π.Corresponds π' ∧
        (∃ t : ℤ × ℤ, F = translate t π.value) ∧ ∃ t : ℤ × ℤ, G = translate t π'.value)

/-- The classification is the copied necessity assertion `CommonPresentations` (every Schur-equal
pair has a common presentation), the converse being forward composition and reversal
(Olson-Harris, `olsonHarrisComposition`). -/
theorem connectedClassification_iff : ConnectedClassification ↔ CommonPresentations := by
  constructor
  · intro h F G hF hG hs
    exact ((h F G hF hG).mp hs)
  · intro h F G hF hG
    refine ⟨h F G hF hG, ?_⟩
    rintro ⟨π, π', hl, -, hc, ⟨a, ha⟩, ⟨b, hb⟩⟩
    rw [ha, hb, cellSchur_translate, cellSchur_translate]
    exact (Presentation.Corresponds.cellSchur_value olsonHarrisComposition hc hl).symm

end SkewRestorationClock
