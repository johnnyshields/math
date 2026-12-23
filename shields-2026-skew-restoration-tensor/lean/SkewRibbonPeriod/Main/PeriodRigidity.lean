-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/PeriodRigidity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/PeriodRigidity.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/PeriodRigidity.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.MixedRegroupWire
import SkewRibbonPeriod.Fold.FoldChart
import SkewRibbonPeriod.Response.Producers.CoreWindows

/-!
# Ribbon-outer period rigidity

Formalizes `shields-2026-skew-ribbon-period.tex`, `thm:main` and its proof in section "Finite
synchronization and the legal gcd chart" (`sec:fold`, "Completion of period rigidity").

`period_rigidity` is `thm:main`: under `JointBelow n`, for proper source-minimal charts
`F = D ∘_ω E`, `H = C ∘_η U` with `s_F = s_H`, `|F| = n`, in a connected Schur class with no
member carrying a proper line-inner chart, `p ≥ q` and `D^- = ∅` force `p = q`.

The proof is the paper's.  For `p > q` the data form a `Comparison`; `thm:reduction`
(`reduction_of_inputs`) leaves only `eq:hard-domain`.  There the original boundary words of `F`
are `p`-periodic on the open middle (`PhaseConfinementWords`, the word clause of
`lem:phase-confinement` on top of `prop:whole-structure`) and monotone in one direction under the
`q`-shift (`ScalarSynchronization`, `prop:clocks`, `thm:end-filter` and
`thm:scalar-synchronization`).  The span law gives the width `b g + c` and `L = M A + b`, and
`source_minimal_period_contradiction` (`lem:cycles`, `thm:fold` and the score comparison)
contradicts source-minimality.

The ribbon classification is the cited input `RibbonClassification`.  Every other binder of
`period_rigidity` is a statement proved in the paper and not yet discharged here; each is named by
the result it states.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

/-- The word clause of `lem:phase-confinement`, with `prop:whole-structure` supplying `𝒯(g, c)`:
in the hard domain `eq:hard-domain` both original boundary words of `F` are `p`-periodic on the
open middle `c < k < L g`. -/
def PhaseConfinementWords : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    (∀ k, r < k → k + A * g < L * g → wordA F ((k + A * g : ℕ) : ℤ) = wordA F (k : ℤ)) ∧
    (∀ k, r < k → k + A * g < L * g → wordB F ((k + A * g : ℕ) : ℤ) = wordB F (k : ℤ))

/-- `thm:scalar-synchronization` with `prop:clocks` and `thm:end-filter`, read on the original
boundary words: in the hard domain every private comparison `c < k < N - q - c` holds in one
direction for each word.  The ordinary case gives equality, the mixed case one of the unit-set
inclusions `eq:unit-inclusion`. -/
def ScalarSynchronization : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g →
    ((∀ k, r < k → k + B * g < L * g → wordA F ((k + B * g : ℕ) : ℤ) ≤ wordA F (k : ℤ)) ∨
      (∀ k, r < k → k + B * g < L * g → wordA F (k : ℤ) ≤ wordA F ((k + B * g : ℕ) : ℤ))) ∧
    ((∀ k, r < k → k + B * g < L * g → wordB F ((k + B * g : ℕ) : ℤ) ≤ wordB F (k : ℤ)) ∨
      (∀ k, r < k → k + B * g < L * g → wordB F (k : ℤ) ≤ wordB F ((k + B * g : ℕ) : ℤ)))

/-- **Completion of period rigidity** (`sec:fold`), on the words.  In the hard domain, if both
boundary words of `F` are `p`-periodic and `q`-monotone in one direction on the open middle, the
source minimum of `F` is contradicted. -/
theorem hard_domain_exit_of_words {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {A B g L r : ℕ} (hd1 : markKind χ.ω = .distinct)
    (hpA : c.p = A * g) (hBA : B < A) (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B)
    (hspan : span F = L * g + r) (hr0 : 0 < r) (hrg : r < g)
    (hper : (∀ k, r < k → k + A * g < L * g → wordA F ((k + A * g : ℕ) : ℤ) = wordA F (k : ℤ)) ∧
      (∀ k, r < k → k + A * g < L * g → wordB F ((k + A * g : ℕ) : ℤ) = wordB F (k : ℤ)))
    (hmon :
      ((∀ k, r < k → k + B * g < L * g → wordA F ((k + B * g : ℕ) : ℤ) ≤ wordA F (k : ℤ)) ∨
        (∀ k, r < k → k + B * g < L * g → wordA F (k : ℤ) ≤ wordA F ((k + B * g : ℕ) : ℤ))) ∧
      ((∀ k, r < k → k + B * g < L * g → wordB F ((k + B * g : ℕ) : ℤ) ≤ wordB F (k : ℤ)) ∨
        (∀ k, r < k → k + B * g < L * g → wordB F (k : ℤ) ≤ wordB F ((k + B * g : ℕ) : ℤ)))) :
    False := by
  have hχ := c.minF.1
  have hg : 0 < g := by omega
  have hA : 2 ≤ A := by omega
  -- the mark is nonempty
  have hW : χ.ω.W.Nonempty := by
    by_contra hne
    have hW0 : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : markKind χ.ω = .empty := by
      unfold markKind
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
      simp [this]
    rw [hd1] at this
    exact absurd this (by decide)
  have hl : MarkedInner.IsLegalNonempty χ.ω := ⟨hχ.2.2.2, hW⟩
  have hperpos := hχ.2.2.2.period_pos
  have hpχ : χ.ω.period = ((A * g : ℕ) : ℤ) := by
    have h1 : c.p = χ.period.toNat := rfl
    have h2 : χ.period = χ.ω.period := rfl
    omega
  -- the outer has span at least two
  set M := span χ.D with hM
  have hM2 : 2 ≤ M := by
    have := (interior_eq_empty_iff_card_eq_span hχ.1.1).mp c.ribbon
    have := hχ.2.1
    omega
  -- the span law `N = p M + w`
  have hN : L * g + r = M * (A * g) + χ.ω.width := by
    rw [← hspan, span_parent_eq_of_chartOf c.minF.2.1, Chart.parent, hl.span_compose_nat hχ.1,
      ← hM]
    have : χ.ω.period.toNat = A * g := by rw [hpχ]; exact Int.toNat_natCast _
    rw [this]
  have hMA : M * A ≤ L := by
    by_contra hlt
    have h1 : (L + 1) * g ≤ M * A * g := Nat.mul_le_mul_right _ (by omega)
    have h2 : M * (A * g) = M * A * g := by ring
    nlinarith
  set b := L - M * A with hb
  have hL : L = M * A + b := by omega
  have hwid : χ.ω.width = b * g + r := by
    have h1 : L * g = M * A * g + b * g := by rw [hL]; ring
    have h2 : M * (A * g) = M * A * g := by ring
    omega
  have hq : B * g < A * g := Nat.mul_lt_mul_of_pos_right hBA hg
  have hgcd : Nat.gcd (A * g) (B * g) = g := by
    rw [Nat.gcd_mul_right, hcop.gcd_eq_one, one_mul]
  exact source_minimal_period_contradiction (b := b) (M := M) (q := B * g) c.minF hpχ hwid hr0
    hrg hM.symm hM2 hL hq hgcd hA hper.1 hper.2 hmon.1 hmon.2

/-- **Completion of period rigidity** (`sec:fold`).  A comparison in the hard domain whose words
are `p`-periodic and `q`-monotone on the open middle contradicts the source minimum of `F`. -/
theorem hard_domain_exit (hPC : PhaseConfinementWords) (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (hd : HardDomain c) :
    False := by
  obtain ⟨hd1, hd2, hDl, hCl, A, B, g, L, r, hpA, hqB, hBA, hB2, hcop, hspan, hr0, hrg⟩ := hd
  exact hard_domain_exit_of_words c hd1 hpA hBA hB2 hcop hspan hr0 hrg
    (hPC c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg)
    (hSS c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg)

/-- `𝒯(g, c)` on the original larger-period parent is as strong as the completion: in the hard
domain it makes both words `g`-periodic outright, and the fold contradicts the source minimum.
So `prop:whole-structure` supplies `𝒯(g, c)` for the whole cores only, and the original parents
carry `𝒫(g, c)`; their boundary words are what `thm:scalar-synchronization` synchronizes.

This is the vacuity witness for any consumer taking `HasT χ.parent g r` as a hypothesis: it is
kept for that reason and is not dead code. -/
theorem false_of_hasT_parent {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {A B g L r : ℕ} (hd1 : markKind χ.ω = .distinct)
    (hpA : c.p = A * g) (hBA : B < A) (hB2 : 2 ≤ B) (hcop : Nat.Coprime A B)
    (hspan : span F = L * g + r) (hr0 : 0 < r) (hrg : r < g) (hT : HasT χ.parent g r) :
    False := by
  obtain ⟨t, hF⟩ := c.minF.2.1
  have hS : IsConnectedSkew χ.parent := hT.1
  have hsp : span χ.parent = L * g + r := by rw [← hspan, hF, span_translate]
  have hg : 0 < g := by omega
  have hdiv : span χ.parent / g = L := by
    rw [hsp, Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hrg, zero_add]
  have hshift : ∀ m k : ℕ, r < k → k + m * g < L * g →
      wordA F ((k + m * g : ℕ) : ℤ) = wordA F (k : ℤ) ∧
        wordB F ((k + m * g : ℕ) : ℤ) = wordB F (k : ℤ) := by
    intro m k hk hkm
    have h := Response.hasT_word_shift hT m hk (by rw [hdiv]; exact hkm)
    have hlt : ∀ j : ℕ, j ≤ k + m * g → (j : ℤ) < (span χ.parent : ℤ) := by
      intro j hj; rw [hsp]; push_cast; nlinarith
    have h1 : ∀ j : ℕ, r < j → j ≤ k + m * g →
        wordA F (j : ℤ) = wordA χ.parent j ∧ wordB F (j : ℤ) = wordB χ.parent j := by
      intro j hj hj'
      rw [hF]
      exact ⟨wordA_translate hS t (by omega) (hlt j hj'),
        wordB_translate hS t (by omega) (hlt j hj')⟩
    rw [(h1 _ (by omega) le_rfl).1, (h1 _ (by omega) le_rfl).2, (h1 k hk (by omega)).1,
      (h1 k hk (by omega)).2]
    exact h
  exact hard_domain_exit_of_words c hd1 hpA hBA hB2 hcop hspan hr0 hrg
    ⟨fun k hk h => (hshift A k hk h).1, fun k hk h => (hshift A k hk h).2⟩
    ⟨Or.inl fun k hk h => (hshift B k hk h).1.le, Or.inl fun k hk h => (hshift B k hk h).2.le⟩

/-- **`thm:main`, ribbon-outer period rigidity.**  Assume `JointBelow n`.  Let the connected Schur
class of `F` contain no member with a proper line-inner chart, and let `F = D ∘_ω E`,
`H = C ∘_η U` be proper source-minimal charts satisfying Hypotheses I--IV with `s_F = s_H` and
`|F| = n`.  If their periods satisfy `p ≥ q` and `D^- = ∅`, then `p = q`.

`RibbonClassification` is the cited classification of ribbon Schur equality.  The remaining
binders are the statements of `prop:aligned-reconstruction`, `prop:empty-exit`, both clauses of `prop:zero-remainder`, the two coincident entries
(`lem:coincident-width` with `lem:mark-pair`, and `lem:one-coincident-entry`), the clock
synchronization of `lem:coincident-reader`, and the two inputs of the completion. -/
theorem period_rigidity (hRC : RibbonClassification) (hAR : AlignedReconstruction)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hPC : PhaseConfinementWords) (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period := by
  rcases hpq.lt_or_eq with hlt | heq
  · exfalso
    have c : Comparison n F H χ χ' := ⟨hJ, hline, hs, hn, hF, hH, hlt, hD⟩
    exact hard_domain_exit hPC hSS c
      (reduction_of_inputs hAR hRC hEmp hZ1 hZ2 hTwo hOne hSync c)
  · exact heq.symm

/-- `thm:main` with the outer a ribbon in the sense of `SkewGluing.Plan.IsRibbon` (as many cells
as occupied diagonals), the form in which the recognition companion states its original charts. -/
theorem period_rigidity_of_isRibbon (hRC : RibbonClassification) (hAR : AlignedReconstruction)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hPC : PhaseConfinementWords) (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : Plan.IsRibbon χ.D) :
    χ.period = χ'.period :=
  period_rigidity hRC hAR hEmp hZ1 hZ2 hTwo hOne hSync hPC hSS hJ hline hs hn hF hH hpq
    ((interior_eq_empty_iff_card_eq_span hD.1.1).mpr hD.2)

end SkewRibbonPeriod
