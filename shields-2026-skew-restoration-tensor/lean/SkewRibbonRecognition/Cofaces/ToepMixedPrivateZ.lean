-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedPrivateZ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedPrivateZ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedPrivateZ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActiveInterface
import SkewRibbonRecognition.Cofaces.ToepMixedWords
import SkewRibbonRecognition.Boundary.TwoCopyAreaD

/-!
# The private children on `Z`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`.  `ZPacket` is the
conclusion of `children_Z_target` for the head `h`: the four cuts of `Z = Row₂ ∘_μ J` at `r + h`,
with the children's area below that of `Z`.  `MixedPrivateChildrenZ` asks for it at an active
private pair.  `zero_second_response` closes it once the area of the children is below the
induction bound.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- The cuts of `Z = Row₂ ∘_μ J` at head `r + h`, in the shape of `zero_second_response`, with the
children's area measured against `Z`. -/
def ZPacket (μ : MarkedInner) (h k b : ℕ) (S T : Diagram) : Prop :=
  μ.width < h ∧ h < μ.period.toNat ∧ μ.period.toNat + μ.width - h ≤ b ∧
    b < μ.period.toNat ∧ μ.width < k ∧ k ≤ h ∧
    IsConnectedSkew S ∧ IsConnectedSkew T ∧
    span S = μ.period.toNat + h ∧ span T = μ.period.toNat + h ∧
    (∀ x ≤ μ.period.toNat + h, closedX S x = closedX (μ.compose row2) x) ∧
    (∀ x ≤ μ.period.toNat + h, closedY S x =
      closedY (μ.compose row2) x - if x = μ.period.toNat + k then 1 else 0) ∧
    (∀ x ≤ μ.period.toNat + h, closedX T x =
      closedX (μ.compose row2) (x + (μ.period.toNat + μ.width - h))) ∧
    (∀ x ≤ μ.period.toNat + h, closedY T x =
      closedY (μ.compose row2) (x + (μ.period.toNat + μ.width - h)) +
        if x + (μ.period.toNat + μ.width - h) = b then 1 else 0) ∧
    cellSchur S = cellSchur T ∧ S.card < (μ.compose row2).card

/-- **`ph:two-copy-equation` at an active private pair, head unbounded.** -/
def MixedPrivateChildrenZ : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k →
    ∃ (h k' b : ℕ) (S T : Diagram), ZPacket L.μ h k' b S T

/-- **The children close the zero second response.**  With `|Z| ≤ n`, the children of the packet are below the induction
bound and `zero_second_response` applies. -/
theorem zero_of_ZPacket {μ : MarkedInner} (hl : μ.IsLegalNonempty) (hcd : μ.case = .d)
    {n : ℕ} (hJ : SkewRibbonPeriod.JointBelow n) (hZn : (μ.compose row2).card ≤ n)
    {h k b : ℕ} {S T : Diagram} (hp : ZPacket μ h k b S T) :
    ZeroSecondConclusion μ := by
  obtain ⟨hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT, hst, hSc⟩ := hp
  have hA2 : span row2 = 2 := by exact_mod_cast span_row2
  exact zero_second_response hl hcd row2_connected hA2 hvh hhr hbL hbr hvk hkh hS hT hNS hNT
    cXS cYS cXT cYT hst hJ (hSc.trans_le hZn)

/-- **The packet from the cleared equation**: `children_Z_target` states a `ZPacket` apart from
`b < r`, which is the private range of the supplied row. -/
theorem zPacket_of_children {μ : MarkedInner} (hr : 0 < μ.period) (r : ℕ)
    (hrp : (r : ℤ) = μ.period)
    (h k b : ℕ) (S T : Diagram)
    (hdat : μ.width < h ∧ h < r ∧ r + μ.width - h ≤ b ∧ b < r ∧ μ.width < k ∧ k ≤ h ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧ span S = r + h ∧ span T = r + h ∧
      (∀ x ≤ r + h, closedX S x = closedX (μ.compose row2) x) ∧
      (∀ x ≤ r + h, closedY S x =
        closedY (μ.compose row2) x - if x = r + k then 1 else 0) ∧
      (∀ x ≤ r + h, closedX T x = closedX (μ.compose row2) (x + (r + μ.width - h))) ∧
      (∀ x ≤ r + h, closedY T x = closedY (μ.compose row2) (x + (r + μ.width - h)) +
        if x + (r + μ.width - h) = b then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < (μ.compose row2).card) :
    ZPacket μ h k b S T := by
  have e : μ.period.toNat = r := by omega
  unfold ZPacket
  rw [e]
  exact hdat

/-- **`|Z| ≤ n` in the branch context.**  The outer `V` of the landing has a horizontal domino, so
`|Z| ≤ |E| < n`. -/
theorem twoCopy_card_le_branch {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) (hcd : L.μ.case = .d) : (twoCopy L.μ).card ≤ n := by
  have hdom : ∃ d ∈ L.V, d + (0, 1) ∈ L.V := by
    by_contra hno
    push Not at hno
    exact landing_outer_not_column L (column_of_no_domino L.connV hno)
  have := card_twoCopy_le_d hcd L.connV.1 L.connV.2.1 hdom
  have hE : L.E.card < n := hc.2.2.2.2.2
  change (twoCopy L.μ).card ≤ n
  exact this.trans (le_of_lt hE)

/-- **`MixedPrivateChildrenA` from the children on `Z`.** -/
theorem mixedPrivateChildrenA_of_Z (h : MixedPrivateChildrenZ) : MixedPrivateChildrenA := by
  intro n F H χ ψ L s t j k hc hcd hw hact hph hjk hA hpr
  obtain ⟨h', k', b, S, T, hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT,
    hst, hSc⟩ := h n F H χ ψ L s t j k hc hcd hw hact hph hjk hA hpr
  exact ⟨h', k', b, S, T, hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT,
    hst, hSc.trans_le (twoCopy_card_le_branch hc hcd)⟩

end SkewRibbonRecognition
