-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActiveInterface.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActiveInterface.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActiveInterface.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ActiveProducers
import SkewRibbonRecognition.Children.AmplifiedExit

/-!
# The active-pair interface of the first-response and amplified inputs

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `thm:recognition`, paragraphs
"Ordinary and empty finers" and "Mixed finers", with `ph:first-response`, `ph:vanishing`,
`ph:two-copy-equation` and `ge:ordinary-amplified`.

In the paper the amplified comparison and the private two-copy equation are statements about the
**active** pair produced by the first response: `ph:ordinary-two-copy` starts "Let an active
ordinary pair in `ph:ordinary-pair`", `ph:two-copy-equation` starts "At an active mixed pair
satisfying `ph:private-two`", and the two-copy proofs read the nonzero first-matrix entry of that
pair (`F_{2,P_i} = -σ α_{G_j}`, `F_{2,G_j} = -c α_{G_k} + b_{2,j}`).  The propositions
`OrdinaryAmplified`, `EmptyAmplified` and `MixedPrivateChildren` of the completion quantify over
pairs that merely satisfy the coface identities or the weight and the private gate; the entry is
not among their hypotheses, so the paper's argument does not reach them as stated.  The empty
amplified comparison moreover drops the weight `i + j = r - w`, which the paper uses to identify
the two target labels of `ph:ordinary-two-copy`.

This file states the paper's versions, with the activity of the pair (the nonzero entry of the
first matrix of the landing chart, as in `landingAct`) and the weight as hypotheses, and assembles
the three active exits from them:

* `ActivePGAt`, `ActiveGGAt`: the pair at the integer positions `i`, `j` (`j`, `k`) is a nonzero
  `PG` (`GG`) entry of the first matrix of the actual chart at some phases;
* `OrdinaryFirstResponseA`, `EmptyFirstResponseA`, `MixedFirstResponseA`: the first-response
  identities, with the activity of the pair they produce;
* `OrdinaryAmplifiedA`, `EmptyAmplifiedA`, `MixedPrivateChildrenA`: the amplified and private
  inputs, at an active pair;
* `ordinaryActiveExit_caseA_of`, `emptyActiveExit_of`, `mixedActiveExit_of_firstResponseA`: the
  exits from them.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **An active `PG` pair at positions `(i, j)`**: at the phases `(s, t)`, a nonzero `PG` entry of
the first matrix of the actual chart of the landing, between the outside numerator at the row `i`
and the outside denominator at the column `j`. -/
def ActivePGAt (L : LandingData) (s t i j : ℤ) : Prop :=
  ∃ (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width)
    (g : OutsideG L.μ.E L.μ.width), p.val = i ∧ g.val = j ∧
      ActivePG (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) p g

/-- **An active `GG` pair at positions `(j, k)`**: at the phases `(s, t)`, a nonzero `GG` entry of
the first matrix of the actual mixed chart, with `σ` the column of the contact `s` in the baseline
(as in `landingAct`). -/
def ActiveGGAt (L : LandingData) (s t j k : ℤ) : Prop :=
  ∃ σ : Fin (landingRows L).card,
    listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s ∧
    ∃ a b : OutsideG L.μ.E L.μ.width, a.val = j ∧ b.val = k ∧
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s.toNat t.toNat σ) (.inr a) (.inr b) ≠ 0

/-! ### The first-response identities with the activity of the pair -/

/-- `OrdinaryFirstResponse`, with the produced pair `(i, properCols jk)` active. -/
def OrdinaryFirstResponseA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
    ∃ (s t : ℤ) (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1)
      (i : ℤ), L.μ.IsPhases s t ∧ OrdinaryPairRat L.μ s t L.δ jk jk' i ∧
        ActivePGAt L s t i (properCols (cellProfile L.μ.E).2 jk) ∧
        (TerminalPair L.μ s t jk i → 0 < L.δ)

/-- `EmptyFirstResponse`, with the produced pair `(i, properCols jk)` active at some phases. -/
def EmptyFirstResponseA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W = ∅ → landingAct L →
    ∃ (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
      properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk ∧
      0 < i ∧ 0 < properCols (cellProfile L.μ.E).2 jk ∧
      (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) ∧ (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) ∧
      (∃ σ : ℚ,
        cofaceG (cellProfile L.μ.rotate.E).2 jk' =
          (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
        cofaceP (cellProfile L.μ.rotate.E).2 i =
          (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) ∧
      i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w ∧
      ∃ s t : ℤ, L.μ.HasPhases s t ∧ ActivePGAt L s t i (properCols (cellProfile L.μ.E).2 jk)

/-- `MixedFirstResponse`, with the produced pair `(j, k)` active. -/
def MixedFirstResponseA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → landingAct L →
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ActiveGGAt L s t j k ∧
      ((0 < L.δ ∧ MixedCF0 L.μ s t j k) ∨ (L.δ < 0 ∧ PrivateMixed L.μ L.δ j k))

theorem ordinaryFirstResponse_of_A (h : OrdinaryFirstResponseA) : OrdinaryFirstResponse := by
  intro n F H χ ψ L hc hW hca hact
  obtain ⟨s, t, jk, jk', i, hph, hp, -, hT⟩ := h n F H χ ψ L hc hW hca hact
  exact ⟨s, t, jk, jk', i, hph, hp, hT⟩

theorem emptyFirstResponse_of_A (h : EmptyFirstResponseA) : EmptyFirstResponse := by
  intro n F H χ ψ L hc hW hact
  obtain ⟨jk, jk', i, h1, h2, h3, h4, h5, h6, h7, -⟩ := h n F H χ ψ L hc hW hact
  exact ⟨jk, jk', i, h1, h2, h3, h4, h5, h6, h7⟩

theorem mixedFirstResponse_of_A (h : MixedFirstResponseA) : MixedFirstResponse := by
  intro n F H χ ψ L hc hcd hw hact
  obtain ⟨s, t, j, k, hph, hjk, -, hcase⟩ := h n F H χ ψ L hc hcd hw hact
  exact ⟨s, t, j, k, hph, hjk, hcase⟩

/-! ### The amplified and private inputs at an active pair -/

/-- **`ge:ordinary-amplified`**, positive finer, at an active wholly private pair. -/
def OrdinaryAmplifiedA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t : ℤ)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ)
    (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a) (hph : L.μ.IsPhases s t),
    BranchCtx n F H χ ψ L → type_of% (ordinary_twoCopy_coframes L.legal hW hca hph) →
    OrdinaryPair L.μ s t L.δ jk jk' i → PrivatePair L.μ s t L.δ jk i →
    ActivePGAt L s t i (properCols (cellProfile L.μ.E).2 jk) →
    Reflection L ∨ ImprovingChart L

/-- **`ge:ordinary-amplified`**, empty finer, at an active strictly private pair of weight
`i + j = r - w`. -/
def EmptyAmplifiedA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData)
    (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1) (i : ℤ),
    BranchCtx n F H χ ψ L → L.μ.W = ∅ →
    properCols (cellProfile L.μ.rotate.E).2 jk' = properCols (cellProfile L.μ.E).2 jk →
    (∀ x, (cellProfile L.μ.E).2.xi x ≠ i) → (∀ x, (cellProfile L.μ.rotate.E).2.xi x ≠ i) →
    (∃ σ : ℚ, (σ = 1 ∨ σ = -1) ∧
      cofaceG (cellProfile L.μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile L.μ.E).2 jk ∧
      cofaceP (cellProfile L.μ.rotate.E).2 i =
        (σ : FractionRing Lambda) * cofaceP (cellProfile L.μ.E).2 i) →
    0 < i → 0 < properCols (cellProfile L.μ.E).2 jk →
    i < L.μ.period → properCols (cellProfile L.μ.E).2 jk < L.μ.period →
    i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w →
    (∃ s t : ℤ, L.μ.HasPhases s t ∧ ActivePGAt L s t i (properCols (cellProfile L.μ.E).2 jk)) →
    Reflection L ∨ ImprovingChart L

/-- **`ph:vanishing`, `ph:two-copy-equation`** at an active private mixed pair: the supplied second
response vanishes and the two-copy identity gives equal connected children of `Z = Row₂ ∘_μ J`. -/
def MixedPrivateChildrenA : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → ActiveGGAt L s t j k → PrivateMixed L.μ L.δ j k →
    ∃ (h k' b : ℕ) (S T : Diagram),
      L.μ.width < h ∧ h < L.μ.period.toNat ∧ L.μ.period.toNat + L.μ.width - h ≤ b ∧
      b < L.μ.period.toNat ∧ L.μ.width < k' ∧ k' ≤ h ∧
      IsConnectedSkew S ∧ IsConnectedSkew T ∧
      span S = L.μ.period.toNat + h ∧ span T = L.μ.period.toNat + h ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX S x = closedX (L.μ.compose row2) x) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY S x =
        closedY (L.μ.compose row2) x - if x = L.μ.period.toNat + k' then 1 else 0) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedX T x =
        closedX (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h))) ∧
      (∀ x ≤ L.μ.period.toNat + h, closedY T x =
        closedY (L.μ.compose row2) (x + (L.μ.period.toNat + L.μ.width - h)) +
          if x + (L.μ.period.toNat + L.μ.width - h) = b then 1 else 0) ∧
      cellSchur S = cellSchur T ∧ S.card < n

/-! ### The exits -/

/-- **The ordinary active exit at a positive case-(a) finer**, from the first-response identities
and the amplified comparison at the active pair. -/
theorem ordinaryActiveExit_caseA_of (hP : OrdinaryFirstResponseA) (hT : TerminalSigned)
    (hO : OrdinaryAmplifiedA) {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W.Nonempty) (hca : L.μ.case = .a)
    (hact : landingAct L) : Reflection L ∨ ImprovingChart L := by
  obtain ⟨s, t, jk, jk', i, hph, hpr, hA, hδ⟩ := hP n F H χ ψ L hc hW hca hact
  have hpair := ordinaryPair_of_rat hpr
  obtain ⟨hl', hW', hca', s', t', hph'⟩ := rotate_caseA L.legal hW hca
  obtain ⟨hjk', hi0, hine, hiN, hine', hiN', ⟨σ, -, hG, hPe⟩, hiε, hjε, -, -, hw⟩ := id hpair
  rcases ordinary_active_dichotomy L.legal hW hca hph hl' hW' hca' hph'
      (MarkedInner.period_rotate L.μ) jk jk' hjk' hi0 hine hiN hine' hiN' hG hPe hiε hjε hw with
    hter | hter | hpriv
  · exact hT n F H χ ψ L s t jk jk' i hc hW hca hph hpair (Or.inl hter) (hδ (Or.inl hter))
  · exact hT n F H χ ψ L s t jk jk' i hc hW hca hph hpair (Or.inr hter) (hδ (Or.inr hter))
  · exact hO n F H χ ψ L s t jk jk' i hW hca hph hc
      (ordinary_twoCopy_coframes L.legal hW hca hph) hpair hpriv hA

/-- **The active exit at an empty finer**, from the first-response identities and the amplified
comparison at the active pair. -/
theorem emptyActiveExit_of (hP : EmptyFirstResponseA) (hE : EmptyAmplifiedA) {n : ℕ} {F H : Diagram}
    {χ ψ : Chart} {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hW : L.μ.W = ∅)
    (hact : landingAct L) : Reflection L ∨ ImprovingChart L := by
  obtain ⟨jk, jk', i, hjk', hi0, hj0, hine, hine', ⟨σ, hG, hPe⟩, hw, hA⟩ :=
    hP n F H χ ψ L hc hW hact
  obtain ⟨hi, hj⟩ := active_private_empty (Int.natCast_nonneg L.w) hi0 hj0 hw
  exact hE n F H χ ψ L jk jk' i hc hW hjk' hine hine'
    ⟨σ, sign_of_cofaceG _ _ _ _ hG, hG, hPe⟩ hi0 hj0 hi hj hw hA

/-- **The mixed active exit**, from the first-response identities and the private children at the
active pair. -/
theorem mixedActiveExit_of_firstResponseA (hF : MixedFirstResponseA) (hC : MixedPrivateChildrenA) :
    MixedActiveExit landingAct := by
  intro n F H χ ψ L hc hcd hw hact
  refine absurd ?_ (not_zeroSecondConclusion L)
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, nonempty_of_mixed L.legal (Or.inr hcd)⟩
  obtain ⟨s, t, j, k, hph, hjk, hA, hcase⟩ := hF n F H χ ψ L hc hcd hw hact
  have hpriv : ∀ hpr : PrivateMixed L.μ L.δ j k, ZeroSecondConclusion L.μ := by
    intro hpr
    obtain ⟨h, k', b, S, T, hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT,
      hst, hSn⟩ := hC n F H χ ψ L s t j k hc hcd hw hact hph hjk hA hpr
    have hA2 : span row2 = 2 := by exact_mod_cast span_row2
    exact zero_second_response hl hcd row2_connected hA2 hvh hhr hbL hbr hvk hkh hS hT hNS hNT
      cXS cYS cXT cYT hst hc.1.joint hSn
  rcases hcase with ⟨hδ, hcf⟩ | ⟨-, hpr⟩
  · have hph' : L.μ.HasPhases s t := Or.inr ⟨nonempty_of_mixed L.legal (Or.inr hcd), hph⟩
    have hn : L.μ.E.card < n := by
      have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
      exact this.trans hc.2.2.2.2.2
    obtain ⟨c, hjY, hkY, hvj, hvk, hvak, hakN, hbk, hvaj, hajN, hbj, hek, hej⟩ := hcf
    obtain ⟨Hk, hk1, hk2, Pk⟩ := mixed_head_packet L.legal hcd hph' hn hδ hjk hkY hvk hvak hakN
      hbk hek
    obtain ⟨Hj, hj1, hj2, Pj⟩ := mixed_head_packet L.legal hcd hph' hn hδ
      (by rw [add_comm]; exact hjk) hjY hvj hvaj hajN hbj hej
    -- the larger head carries the packet
    have key : ∀ (Hh Lc b kk : ℕ) (S T : Diagram), HighHeadPacket L.μ n Hh Lc b kk S T →
        (Hh < L.μ.period.toNat → PrivateMixed L.μ L.δ j k) → ZeroSecondConclusion L.μ := by
      intro Hh Lc b kk S T hpk hpr
      obtain ⟨hLH, hvH, hHN, hbL, hbH, hkL, hkH, hbr, hvk, hbk, hS, hT, hNS, hNT, cXS, cYS, cXT,
        cYT, hst, hSn⟩ := hpk
      rcases lt_trichotomy Hh L.μ.period.toNat with hlt | heq | hgt
      · exact hpriv (hpr hlt)
      · exact absurd heq (head_ne_period hl hcd hLH hvH hHN hS hNS cXS)
      · exact (high_head hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hvk hbk hS hT hNS hNT cXS cYS cXT
          cYT hst hc.1.joint hSn).1 hgt
    rcases le_total Hj Hk with hle | hle
    · obtain ⟨Lc, b, kk, S, T, hp, hpr⟩ := Pk Hj hj1 hj2 (by exact_mod_cast hle)
      exact key Hk Lc b kk S T hp hpr
    · obtain ⟨Lc, b, kk, S, T, hp, hpr⟩ := Pj Hk hk1 hk2 (by exact_mod_cast hle)
      exact key Hj Lc b kk S T hp (fun hr => privateMixed_swap (hpr hr))
  · exact hpriv hpr

end SkewRibbonRecognition
