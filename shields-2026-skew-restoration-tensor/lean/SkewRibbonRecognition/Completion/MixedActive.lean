-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/MixedActive.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/MixedActive.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/MixedActive.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.Branches
import SkewRibbonRecognition.Cofaces.ReturnedAlphabet
import SkewRibbonRecognition.Comparison.TwoCopyWords
import SkewRibbonRecognition.Boundary.HighHead
import SkewRibbonRecognition.Boundary.ZeroSecondResponse

/-!
# The mixed active exit from the active pair

Formalizes `shields-2026-skew-ribbon-recognition.tex`, proof of `thm:recognition`, paragraph
"Mixed finers", the nonzero `GG` matrix: "If `δ = v - w > 0`, take the larger genuine connected
head of an active pair.  A head cannot equal `r`, which is an absent native row.  Above `r`,
`ge:high-head` constructs an actual divisor factor with its full marked windows.  If both heads are
below `r`, their actual coface bounds earn `v < j, k, j - δ, k - δ < r`.  For `δ < 0`, the
zero-order and coherent-unit aliases in `ph:mixed-native` earn exactly the same private conditions.
[...] `ph:vanishing` [...] `ge:zero-second-response` [...] constructs the improving charts on the
held sources."

The inputs:

* `MixedActivePairs` (`ph:first-response`, `ph:CF0`, `ph:coface-data`, `ph:mixed-native`): a
  nonzero `GG` matrix supplies an active pair `j`, `k` of weight `j + k = r + s + t + δ`; at
  `δ > 0` its maximal-head child packet (`HighHeadPacket`, the four cuts and the compensated child
  equality of `ge:high-head`), private when the head is below `r`; at `δ < 0` private
  (`PrivateMixed`, `ph:private-two`).
* `MixedPrivateChildren` (`ph:vanishing`, `ph:two-copy-equation`): at a private active pair the
  supplied second response vanishes, and the whole two-copy identity gives equal connected
  children of `Z = Row₂ ∘_μ J` with the cuts `ge:eq:mixed-amplified-cuts`.

The head `H = r` is excluded by `head_ne_period`; `H > r` is `high_head`; a private pair goes
through `zero_second_response`.  Each conclusion `ZeroSecondConclusion` contradicts the minimum held
on `E` (`mixedActiveExit_of_pairs`).

The second response of `ph:vanishing` is not a definition of the tree, so `MixedPrivateChildren`
is stated by its output, the equal children, as `act` is for the first matrix.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-- **`ge:high-head`, the retained packet.**  At head `H`, with `L = N - H`, the four cuts of
`ge:high-head` (`X_S = X_J ∩ (0, H]`, `Y_S = (Y_J ∩ [0, H]) \ {k}`, `X_T = (X_J ∩ [L, N]) - L`,
`Y_T = ((Y_J ∩ [L, N)) ∪ {b}) - L`) with `v < H < N`, `L ≤ b < H`, `L < k ≤ H`, `b < r`, `k > v`,
`b ≠ k`, the compensated child equality `s_S = s_T`, and `|S| < n`. -/
def HighHeadPacket (μ : MarkedInner) (n H L b k : ℕ) (S T : Diagram) : Prop :=
  L + H = μ.period.toNat + μ.width ∧ μ.width < H ∧ H < μ.period.toNat + μ.width ∧
    L ≤ b ∧ b < H ∧ L < k ∧ k ≤ H ∧ b < μ.period.toNat ∧ μ.width < k ∧ b ≠ k ∧
    IsConnectedSkew S ∧ IsConnectedSkew T ∧ span S = H ∧ span T = H ∧
    (∀ x ≤ H, closedX S x = closedX μ.E x) ∧
    (∀ x ≤ H, closedY S x = closedY μ.E x - if x = k then 1 else 0) ∧
    (∀ x ≤ H, closedX T x = closedX μ.E (x + L)) ∧
    (∀ x ≤ H, closedY T x = closedY μ.E (x + L) + if x + L = b then 1 else 0) ∧
    cellSchur S = cellSchur T ∧ S.card < n

/-- **`ph:private-two`.**  The private gate `v < j, k, j - δ, k - δ < r`. -/
def PrivateMixed (μ : MarkedInner) (δ j k : ℤ) : Prop :=
  (μ.width : ℤ) < j ∧ (μ.width : ℤ) < k ∧ (μ.width : ℤ) < j - δ ∧ (μ.width : ℤ) < k - δ ∧
    j < μ.period ∧ k < μ.period ∧ j - δ < μ.period ∧ k - δ < μ.period

/-- **`ph:first-response`, `ph:CF0`, `ph:coface-data`, `ph:mixed-native`.**  At a case-(d) finer
with `0 < w < r` and a nonzero `GG` matrix there is an active pair `j`, `k` with phases `s`, `t` and
`j + k = r + s + t + δ`.  At `δ > 0` its larger connected head `H` retains the packet of
`ge:high-head`, and a head below `r` earns the private gate; at `δ < 0` the aliases earn the
private gate. -/
def MixedActivePairs : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → landingAct L →
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ((0 < L.δ ∧ ∃ (Hh Lc b kk : ℕ) (S T : Diagram), HighHeadPacket L.μ n Hh Lc b kk S T ∧
          (Hh < L.μ.period.toNat → PrivateMixed L.μ L.δ j k)) ∨
        (L.δ < 0 ∧ PrivateMixed L.μ L.δ j k))

/-- **`ph:vanishing`, `ph:two-copy-equation`.**  At a private active pair of a case-(d) finer with
`0 < w < r`, every supplied active second response is zero, and the full physical two-copy identity
gives connected equal whole children `S`, `T` of `Z = Row₂ ∘_μ J`, of span `H = r + h`, with the
cuts `ge:eq:mixed-amplified-cuts` at `v < h < r`, `L = r + v - h ≤ b < r`, `v < k' ≤ h`, and
`|S| < n`. -/
def MixedPrivateChildren : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData) (s t j k : ℤ),
    BranchCtx n F H χ ψ L → L.μ.case = .d → 0 < L.w → landingAct L → L.μ.IsPhases s t →
    j + k = L.μ.period + s + t + L.δ → PrivateMixed L.μ L.δ j k →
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

/-- The conclusion of `ge:zero-second-response` contradicts the minimum held on `E`. -/
theorem not_zeroSecondConclusion (L : LandingData) : ¬ ZeroSecondConclusion L.μ :=
  fun ⟨_, _, _, _, _, _, _, h⟩ => h L.V L.connV L.minimal

/-- **The private exit**: `ph:vanishing`, `ph:two-copy-equation` and `ge:zero-second-response`. -/
theorem zeroSecondConclusion_of_private (hC : MixedPrivateChildren) {n : ℕ} {F H : Diagram}
    {χ ψ : Chart} {L : LandingData} (hc : BranchCtx n F H χ ψ L) (hcd : L.μ.case = .d)
    (hw : 0 < L.w) (hact : landingAct L) {s t j k : ℤ} (hph : L.μ.IsPhases s t)
    (hjk : j + k = L.μ.period + s + t + L.δ) (hpr : PrivateMixed L.μ L.δ j k) :
    ZeroSecondConclusion L.μ := by
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, nonempty_of_mixed L.legal (Or.inr hcd)⟩
  obtain ⟨h, k', b, S, T, hvh, hhr, hbL, hbr, hvk, hkh, hS, hT, hNS, hNT, cXS, cYS, cXT, cYT,
    hst, hSn⟩ := hC n F H χ ψ L s t j k hc hcd hw hact hph hjk hpr
  have hA2 : span row2 = 2 := by exact_mod_cast span_row2
  exact zero_second_response hl hcd row2_connected hA2 hvh hhr hbL hbr hvk hkh hS hT hNS hNT
    cXS cYS cXT cYT hst hc.1.joint hSn

/-- **`MixedActiveExit landingAct`** from the active pairs and the private children. -/
theorem mixedActiveExit_of_pairs (hP : MixedActivePairs) (hC : MixedPrivateChildren) :
    MixedActiveExit landingAct := by
  intro n F H χ ψ L hc hcd hw hact
  refine absurd ?_ (not_zeroSecondConclusion L)
  have hl : L.μ.IsLegalNonempty := ⟨L.legal, nonempty_of_mixed L.legal (Or.inr hcd)⟩
  obtain ⟨s, t, j, k, hph, hjk, hcase⟩ := hP n F H χ ψ L hc hcd hw hact
  rcases hcase with ⟨-, Hh, Lc, b, kk, S, T, hpk, hpriv⟩ | ⟨-, hpr⟩
  · obtain ⟨hLH, hvH, hHN, hbL, hbH, hkL, hkH, hbr, hvk, hbk, hS, hT, hNS, hNT, cXS, cYS, cXT,
      cYT, hst, hSn⟩ := hpk
    rcases lt_trichotomy Hh L.μ.period.toNat with hlt | heq | hgt
    · exact zeroSecondConclusion_of_private hC hc hcd hw hact hph hjk (hpriv hlt)
    · exact absurd heq (head_ne_period hl hcd hLH hvH hHN hS hNS cXS)
    · exact (high_head hl hcd hLH hvH hHN hbL hbH hkL hkH hbr hvk hbk hS hT hNS hNT cXS cYS cXT
        cYT hst hc.1.joint hSn).1 hgt
  · exact zeroSecondConclusion_of_private hC hc hcd hw hact hph hjk hpr

end SkewRibbonRecognition
