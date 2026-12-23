-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActiveProducers.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActiveProducers.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActiveProducers.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdinaryActive
import SkewRibbonRecognition.Completion.MixedActive
import SkewRibbonRecognition.Cofaces.MixedChildren

/-!
# The active pairs from the first-response identities

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, `ph:ordinary-pair`, `ph:CF0`) and
`ph:first-response`'s final step, where the full denominator products are cleared and the connected
numerators are identified before the remaining products, together with the head analysis of
`ge:high-head` ("their heads satisfy
`H_k ≥ k, N - (j - δ)` and `H_j ≥ j, N - (k - δ)`, and `H = max(H_j, H_k)`").

The active-pair inputs of the completion (`OrdinaryActivePairs`, `EmptyActivePairs`,
`MixedActivePairs`) are produced here from the first-response identities of a nonzero first matrix,
which are the output of the finite comparison and are stated as named propositions:

* `OrdinaryFirstResponse`, `EmptyFirstResponse`: the identities `ph:ordinary-pair` with an initially
  rational constant (`OrdinaryPairRat`);
* `MixedFirstResponse`: at `δ > 0` the two equations `ph:CF0` of an active pair on the actual
  normalizers `η = mixedEta`, `g_t = mixedGt` (`MixedCF0`), at `δ < 0` the private gate.

The cofaces side supplies the rest:

* `sign_of_cofaceG`: a rational relation `G'_{k'} = c G_k` forces `c = ±1` (connected primality and
  the two sorting signs), so the ordinary and empty constants are signs
  (`ordinaryActivePairs_of_firstResponse`, `emptyActivePairs_of_firstResponse`);
* `mixed_head_packet`: one `ph:CF0` equation, through `mixed_children`, gives the child packet of
  `ge:high-head` at its head `H_k ≥ k, N - (j - δ)`, as soon as the other head
  `H_j ≥ j, N - (k - δ)` is at most `H_k`; a head below `r` earns the private gate `ph:private-two`;
* `mixedActivePairs_of_firstResponse`: the larger head of the two equations.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied SkewRibbonRecognition.Comparison

/-! ### The ordinary and empty pairs -/

/-- **A rational relation between two `G`-cofaces has a sign as constant.** -/
theorem sign_of_cofaceG {n n' : ℕ} (P : Profile n) (P' : Profile n') (k : Fin n) (k' : Fin n')
    {c : ℚ} (h : cofaceG P' k' = (c : FractionRing Lambda) * cofaceG P k) : c = 1 ∨ c = -1 := by
  obtain ⟨m, S, D, hS, -, hDs, hDk, hG⟩ := coface_G_actual P k
  obtain ⟨m', S', D', hS', -, hDs', hDk', hG'⟩ := coface_G_actual P' k'
  rw [hG, hG'] at h
  obtain ⟨-, -, hc⟩ := child_equality_signed hS' hS hDk' hDk hDs' hDs _ _ h
  rw [hc]
  exact neg_one_pow_eq_or ℚ _

/-- `ph:ordinary-pair` with an initially rational constant: `OrdinaryPair` with `σ ∈ ℚ`. -/
def OrdinaryPairRat (μ : MarkedInner) (s t δ : ℤ) (jk : Fin (cellProfile μ.E).1)
    (jk' : Fin (cellProfile μ.rotate.E).1) (i : ℤ) : Prop :=
  properCols (cellProfile μ.rotate.E).2 jk' =
      properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) ∧
    0 < i ∧ (∀ x, (cellProfile μ.E).2.xi x ≠ i) ∧ i < (cellProfile μ.E).2.xi 0 ∧
    (∀ x, (cellProfile μ.rotate.E).2.xi x ≠ i + ((μ.width : ℤ) - s - t)) ∧
    i + ((μ.width : ℤ) - s - t) < (cellProfile μ.rotate.E).2.xi 0 ∧
    (∃ σ : ℚ,
      cofaceG (cellProfile μ.rotate.E).2 jk' =
        (σ : FractionRing Lambda) * cofaceG (cellProfile μ.E).2 jk ∧
      cofaceP (cellProfile μ.rotate.E).2 (i + ((μ.width : ℤ) - s - t)) =
        (σ : FractionRing Lambda) * cofaceP (cellProfile μ.E).2 i) ∧
    (μ.width : ℤ) < i + ((μ.width : ℤ) - s - t) ∧
    (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk + ((μ.width : ℤ) - s - t) ∧
    (μ.width : ℤ) < i ∧ (μ.width : ℤ) < properCols (cellProfile μ.E).2 jk ∧
    i + properCols (cellProfile μ.E).2 jk = (μ.period + μ.width) + δ - ((μ.width : ℤ) - s - t)

theorem ordinaryPair_of_rat {μ : MarkedInner} {s t δ : ℤ} {jk : Fin (cellProfile μ.E).1}
    {jk' : Fin (cellProfile μ.rotate.E).1} {i : ℤ} (h : OrdinaryPairRat μ s t δ jk jk' i) :
    OrdinaryPair μ s t δ jk jk' i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨σ, hG, hP⟩, h7, h8, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, ⟨σ, sign_of_cofaceG _ _ _ _ hG, hG, hP⟩, h7, h8, h9⟩

/-- **`ph:finite-block`, `ph:first-response`**, the ordinary first-response identities: at a
positive ordinary case-(a) finer with a nonzero first matrix, an active `PG` entry gives the
identities `ph:ordinary-pair` with a rational constant, and a terminal pair occurs only at
`δ > 0`. -/
def OrdinaryFirstResponse : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.W.Nonempty → L.μ.case = .a → landingAct L →
    ∃ (s t : ℤ) (jk : Fin (cellProfile L.μ.E).1) (jk' : Fin (cellProfile L.μ.rotate.E).1)
      (i : ℤ), L.μ.IsPhases s t ∧ OrdinaryPairRat L.μ s t L.δ jk jk' i ∧
        (TerminalPair L.μ s t jk i → 0 < L.δ)

/-- **`OrdinaryActivePairs`** from the ordinary first-response identities. -/
theorem ordinaryActivePairs_of_firstResponse (h : OrdinaryFirstResponse) :
    OrdinaryActivePairs := by
  intro n F H χ ψ L hc hW hca hact
  obtain ⟨s, t, jk, jk', i, hph, hp, hT⟩ := h n F H χ ψ L hc hW hca hact
  exact ⟨s, t, jk, jk', i, hph, ordinaryPair_of_rat hp, hT⟩

/-- **`ph:finite-block`, `ph:first-response`**, empty finer: an active `PG` entry gives the
identities of `EmptyActivePairs` with a rational constant. -/
def EmptyFirstResponse : Prop :=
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
      i + properCols (cellProfile L.μ.E).2 jk = L.μ.period - L.w

/-- **`EmptyActivePairs`** from the empty first-response identities. -/
theorem emptyActivePairs_of_firstResponse (h : EmptyFirstResponse) : EmptyActivePairs := by
  intro n F H χ ψ L hc hW hact
  obtain ⟨jk, jk', i, h1, h2, h3, h4, h5, ⟨σ, hG, hP⟩, h6⟩ := h n F H χ ψ L hc hW hact
  exact ⟨jk, jk', i, h1, h2, h3, h4, h5, ⟨σ, sign_of_cofaceG _ _ _ _ hG, hG, hP⟩, h6⟩

/-! ### The mixed pair -/

/-- **`ph:CF0` on the actual normalizers.**  The two equations of an active mixed pair `j`, `k`
of a case-(d) finer with phases `s`, `t`, `ε = v - s - t`, `N = N_J`: both inputs are columns of
`J` above `v`, both numerator positions `k + ε`, `j + ε` lie in `(v, N)` and are available
(`N - (k + ε)`, `N - (j + ε)` are not columns), and
`η Q_{k+ε} = c G_k / g_t`, `η Q_{j+ε} = -c G_j / g_t` with `c ∈ ℚ`. -/
def MixedCF0 (μ : MarkedInner) (s t j k : ℤ) : Prop :=
  ∃ c : ℚ, j ∈ betaY μ.E ∧ k ∈ betaY μ.E ∧ (μ.width : ℤ) < j ∧ (μ.width : ℤ) < k ∧
    (μ.width : ℤ) < k + ((μ.width : ℤ) - s - t) ∧
    k + ((μ.width : ℤ) - s - t) < span μ.E ∧
    (span μ.E : ℤ) - (k + ((μ.width : ℤ) - s - t)) ∉ betaY μ.E ∧
    (μ.width : ℤ) < j + ((μ.width : ℤ) - s - t) ∧
    j + ((μ.width : ℤ) - s - t) < span μ.E ∧
    (span μ.E : ℤ) - (j + ((μ.width : ℤ) - s - t)) ∉ betaY μ.E ∧
    mixedEta μ s t * mixedQ μ.E (k + ((μ.width : ℤ) - s - t)) =
      (c : FractionRing Lambda) * mixedG μ.E k / mixedGt μ.E t ∧
    mixedEta μ s t * mixedQ μ.E (j + ((μ.width : ℤ) - s - t)) =
      ((-c : ℚ) : FractionRing Lambda) * mixedG μ.E j / mixedGt μ.E t

/-- **`ph:first-response`, `ph:CF0`, `ph:mixed-native`**, the mixed first-response identities: at a
case-(d) finer with `0 < w < r` and a nonzero `GG` matrix there is an active pair `j`, `k` of weight
`j + k = r + s + t + δ`; at `δ > 0` it satisfies the two equations `ph:CF0` on the actual
normalizers, at `δ < 0` the private gate. -/
def MixedFirstResponse : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ ψ : Chart) (L : LandingData), BranchCtx n F H χ ψ L →
    L.μ.case = .d → 0 < L.w → landingAct L →
    ∃ s t j k : ℤ, L.μ.IsPhases s t ∧ j + k = L.μ.period + s + t + L.δ ∧
      ((0 < L.δ ∧ MixedCF0 L.μ s t j k) ∨ (L.δ < 0 ∧ PrivateMixed L.μ L.δ j k))

theorem privateMixed_swap {μ : MarkedInner} {δ j k : ℤ} (h : PrivateMixed μ δ j k) :
    PrivateMixed μ δ k j := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨h2, h1, h4, h3, h6, h5, h8, h7⟩

section Packet

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **One `ph:CF0` equation gives the `ge:high-head` packet at its head.**  From
`η Q_{k+ε} = c G_k / g_t` with the weight `j + k = r + s + t + δ`, `δ > 0`: a head
`H_k ≥ k, N - (j - δ)`, and as soon as an integer `H_j ≥ j, N - (k - δ)` is at most `H_k`, the full
packet of `ge:high-head` at `H_k` with the edits `b = j - δ` and `k`, and the private gate at a head
below `r`. -/
theorem mixed_head_packet {n : ℕ} (hn : μ.E.card < n) {δ j k : ℤ} (hδ : 0 < δ)
    (hjk : j + k = μ.period + s + t + δ) (hkY : k ∈ betaY μ.E) (hvk : (μ.width : ℤ) < k)
    (hva : (μ.width : ℤ) < k + ((μ.width : ℤ) - s - t))
    (haN : k + ((μ.width : ℤ) - s - t) < span μ.E)
    (hb : (span μ.E : ℤ) - (k + ((μ.width : ℤ) - s - t)) ∉ betaY μ.E) {c : ℚ}
    (heq : mixedEta μ s t * mixedQ μ.E (k + ((μ.width : ℤ) - s - t)) =
      (c : FractionRing Lambda) * mixedG μ.E k / mixedGt μ.E t) :
    ∃ Hk : ℕ, k ≤ Hk ∧ (span μ.E : ℤ) - (j - δ) ≤ Hk ∧
      ∀ Hj : ℤ, j ≤ Hj → (span μ.E : ℤ) - (k - δ) ≤ Hj → Hj ≤ Hk →
        ∃ (Lc b kk : ℕ) (S T : Diagram), HighHeadPacket μ n Hk Lc b kk S T ∧
          (Hk < μ.period.toNat → PrivateMixed μ δ j k) := by
  obtain ⟨S, T, -, -, -, -, H, L, bN, kN, -, hbN, hkN, hLH, hvH, hHN, hLb, hkH, hbr, hS, hT, hNS,
    hNT, cXS, cYS, cXT, cYT, hST, hSc, -, -⟩ := mixed_children hl hc hph hkY hvk hva haN hb heq
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrN : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hbj : (bN : ℤ) = j - δ := by rw [hbN, hspan]; linarith
  refine ⟨H, by omega, by omega, fun Hj hj1 hj2 hjH => ⟨L, bN, kN, S, T, ?_, fun hHr => ?_⟩⟩
  · have hbk : bN ≠ kN := by
      intro he
      apply hb
      have : (span μ.E : ℤ) - (k + ((μ.width : ℤ) - s - t)) = k := by
        have : (bN : ℤ) = kN := by exact_mod_cast he
        omega
      rw [this]; exact hkY
    refine ⟨by omega, hvH, by omega, hLb, by omega, by omega, hkH, by omega, by omega, hbk,
      hS, hT, hNS, hNT, cXS, cYS, cXT, cYT, hST, by omega⟩
  · refine ⟨by omega, hvk, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Packet

/-- **`MixedActivePairs`** from the mixed first-response identities: at `δ > 0` the larger head of
the two equations `ph:CF0` carries the packet of `ge:high-head`, and a head below `r` earns the
private gate; at `δ < 0` the private gate is supplied. -/
theorem mixedActivePairs_of_firstResponse (h : MixedFirstResponse) : MixedActivePairs := by
  intro n F H χ ψ L hc hcd hw hact
  obtain ⟨s, t, j, k, hph, hjk, hcase⟩ := h n F H χ ψ L hc hcd hw hact
  refine ⟨s, t, j, k, hph, hjk, ?_⟩
  rcases hcase with ⟨hδ, hcf⟩ | hneg
  · left
    refine ⟨hδ, ?_⟩
    have hW := nonempty_of_mixed L.legal (Or.inr hcd)
    have hph' : L.μ.HasPhases s t := Or.inr ⟨hW, hph⟩
    have hn : L.μ.E.card < n := by
      have := L.minimal.1.inner_card_lt_of_chartOf L.minimal.2.1
      exact this.trans hc.2.2.2.2.2
    obtain ⟨c, hjY, hkY, hvj, hvk, hvak, hakN, hbk, hvaj, hajN, hbj, hek, hej⟩ := hcf
    obtain ⟨Hk, hk1, hk2, Pk⟩ := mixed_head_packet L.legal hcd hph' hn hδ hjk hkY hvk hvak hakN
      hbk hek
    obtain ⟨Hj, hj1, hj2, Pj⟩ := mixed_head_packet L.legal hcd hph' hn hδ
      (by rw [add_comm]; exact hjk) hjY hvj hvaj hajN hbj hej
    rcases le_total Hj Hk with hle | hle
    · obtain ⟨Lc, b, kk, S, T, hp, hpr⟩ := Pk Hj hj1 hj2 (by exact_mod_cast hle)
      exact ⟨Hk, Lc, b, kk, S, T, hp, hpr⟩
    · obtain ⟨Lc, b, kk, S, T, hp, hpr⟩ := Pj Hk hk1 hk2 (by exact_mod_cast hle)
      exact ⟨Hj, Lc, b, kk, S, T, hp, fun hr => privateMixed_swap (hpr hr)⟩
  · exact Or.inr hneg

end SkewRibbonRecognition
