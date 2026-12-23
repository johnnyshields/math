-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Main/PhaseConfinement.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Main/PhaseConfinement.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Main/PhaseConfinement.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Main.PeriodRigidity
import SkewRibbonPeriod.Response.Producers.Assemble

/-!
# Phase confinement on the original boundary words

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `lem:phase-confinement`), and its use in "Completion of period
rigidity" (`sec:fold`).

`WholeParentP` is the parent clause of `prop:whole-structure`: in the hard domain
`eq:hard-domain` the larger-period parent has the periodic-height property `𝒫(g, c)`.  From it,
`lem:phase-confinement` confines the two original exceptional phases within `c` of the ends and
makes both original boundary words `p`-periodic on the open middle (`words_periodic_of_chart`,
from `OrdBits`/`MixBits` and their `confine`).  Cases (b) and (c) are read on the antitransposed
parent, where they become (a) and (d).  So `PhaseConfinementWords` follows from `WholeParentP`
(`phaseConfinementWords_of_wholeParentP`), and `period_rigidity_of_wholeParentP` is `thm:main`
with the binder `PhaseConfinementWords` replaced by `WholeParentP`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner Response

/-- The parent clause of `prop:whole-structure`: in the hard domain `eq:hard-domain`, the
larger-period parent has `𝒫(g, c)`. -/
def WholeParentP : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') {A B g L r : ℕ},
    markKind χ.ω = .distinct → markKind χ'.ω = .distinct → IsLine χ.D → IsLine χ'.D →
    c.p = A * g → c.q = B * g → B < A → 2 ≤ B → Nat.Coprime A B →
    span F = L * g + r → 0 < r → r < g → HasP χ.parent g r

/-- **`lem:phase-confinement`, cases (a) and (d).**  For a proper legal chart with a nonempty mark
on a line outer, of period `p = A g`, whose parent has `𝒫(g, c)`, both boundary words of the
parent are `p`-periodic on the open middle `c < x`, `x + p < N - c`. -/
theorem words_periodic_of_chart {χ : Chart} {A g r : ℕ} (hχ : χ.IsProperLegal)
    (hW : χ.ω.W.Nonempty) (hcase : χ.ω.case = .a ∨ χ.ω.case = .d) (hline : IsLine χ.D)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hT : HasP χ.parent g r) (hr0 : 0 < r) :
    ∀ x : ℤ, (r : ℤ) < x → x + ((A * g : ℕ) : ℤ) < (span χ.parent : ℤ) - r →
      wordA χ.parent (x + ((A * g : ℕ) : ℤ)) = wordA χ.parent x ∧
        wordB χ.parent (x + ((A * g : ℕ) : ℤ)) = wordB χ.parent x := by
  obtain ⟨hDc, hcard, -, hleg⟩ := hχ
  have hnl : χ.ω.IsLegalNonempty := ⟨hleg, hW⟩
  obtain ⟨s, t, hph⟩ := hnl.exists_phases
  have hM : 2 ≤ span χ.D := two_le_span_of_two_le_card hDc hcard
  have hp' : ((A * g : ℕ) : ℤ) = (A : ℤ) * g := by push_cast; ring
  have hr1 : (1 : ℤ) ≤ r := by omega
  have hc0 : (0 : ℤ) ≤ r := by omega
  rcases hcase with hca | hcd
  · rcases hline with hrow | hcol
    · have hB := ordBits_of_chart hnl hDc hca hph hM (ea := 0) (eb := 0)
        (Or.inl ⟨hrow, rfl, rfl⟩)
      rw [hper] at hB
      obtain ⟨h1, h2⟩ := hB.confine_row hT hp' rfl rfl hr1
      exact hB.periodic_middle hc0 (Or.inl ⟨rfl, rfl, h1, h2⟩)
    · have hB := ordBits_of_chart hnl hDc hca hph hM (ea := 1) (eb := 1)
        (Or.inr ⟨hcol, rfl, rfl⟩)
      rw [hper] at hB
      obtain ⟨h1, h2⟩ := hB.confine_col hT hp' rfl rfl
      exact hB.periodic_middle hc0 (Or.inr ⟨rfl, rfl, h1, h2⟩)
  · rcases hline with hrow | hcol
    · have hB := mixBits_of_chart hnl hDc hcd hph hM (e := 0) (Or.inl ⟨hrow, rfl⟩)
      rw [hper] at hB
      obtain ⟨h0, -⟩ := hB.confine hT hp' hr1
      obtain ⟨h1, h2⟩ := h0 rfl
      exact hB.periodic_middle hc0 (Or.inl ⟨rfl, h1, h2⟩)
    · have hB := mixBits_of_chart hnl hDc hcd hph hM (e := 1) (Or.inr ⟨hcol, rfl⟩)
      rw [hper] at hB
      obtain ⟨-, h0⟩ := hB.confine hT hp' hr1
      obtain ⟨h1, h2⟩ := h0 rfl
      exact hB.periodic_middle hc0 (Or.inr ⟨rfl, h1, h2⟩)

/-- **`lem:phase-confinement`**, all four attachment cases. -/
theorem words_periodic_of_chart_all {χ : Chart} {A g r : ℕ} (hχ : χ.IsProperLegal)
    (hW : χ.ω.W.Nonempty) (hline : IsLine χ.D)
    (hper : χ.ω.period = ((A * g : ℕ) : ℤ)) (hT : HasP χ.parent g r) (hr0 : 0 < r) :
    ∀ x : ℤ, (r : ℤ) < x → x + ((A * g : ℕ) : ℤ) < (span χ.parent : ℤ) - r →
      wordA χ.parent (x + ((A * g : ℕ) : ℤ)) = wordA χ.parent x ∧
        wordB χ.parent (x + ((A * g : ℕ) : ℤ)) = wordB χ.parent x := by
  have hcase : (χ.ω.case = .a ∨ χ.ω.case = .d) ∨ (χ.ω.case = .b ∨ χ.ω.case = .c) := by
    rcases h : χ.ω.case <;> simp
  rcases hcase with had | hbc
  · exact words_periodic_of_chart hχ hW had hline hper hT hr0
  obtain ⟨hDc, hcard, hcardE, hleg⟩ := hχ
  let χ' : Chart := ⟨χ.D, χ.ω.anti⟩
  have hpar : χ'.parent = antitranspose χ.parent :=
    (antitranspose_compose_of_isLegal hleg hDc).symm
  have hχ' : χ'.IsProperLegal :=
    ⟨hDc, hcard, by
      show 2 ≤ (antitranspose χ.ω.E).card
      rw [card_antitranspose]; exact hcardE, isLegal_anti hleg hW⟩
  have hW' : χ'.ω.W.Nonempty := by
    show (antitranspose χ.ω.W).Nonempty
    exact hW.image _
  have hcase' : χ'.ω.case = .a ∨ χ'.ω.case = .d := by
    show χ.ω.case.anti = .a ∨ χ.ω.case.anti = .d
    rcases hbc with h | h <;> rw [h] <;> simp [AttachCase.anti]
  have hper' : χ'.ω.period = ((A * g : ℕ) : ℤ) := by
    show χ.ω.anti.period = _
    rw [period_anti]; exact hper
  have hT' : HasP χ'.parent g r := by
    rw [hpar]; exact hasP_antitranspose hT
  have key := words_periodic_of_chart hχ' hW' hcase' hline hper' hT' hr0
  rw [hpar, span_antitranspose] at key
  have hS : IsConnectedSkew χ.parent := hT.1
  intro x hx hxp
  obtain ⟨k1, k2⟩ := key x hx hxp
  have a1 : (1 : ℤ) ≤ x := by omega
  have a2 : x < (span χ.parent : ℤ) := by omega
  have b1 : (1 : ℤ) ≤ x + ((A * g : ℕ) : ℤ) := by omega
  have b2 : x + ((A * g : ℕ) : ℤ) < (span χ.parent : ℤ) := by omega
  rw [wordA_antitranspose hS b1 b2, wordA_antitranspose hS a1 a2] at k1
  rw [wordB_antitranspose hS b1 b2, wordB_antitranspose hS a1 a2] at k2
  exact ⟨by linarith, by linarith⟩

/-- **`PhaseConfinementWords` from the parent clause of `prop:whole-structure`.** -/
theorem phaseConfinementWords_of_wholeParentP (hWP : WholeParentP) : PhaseConfinementWords := by
  intro n F H χ χ' c A B g L r hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  have hT := hWP c hd1 hd2 hDl hCl hpA hqB hBA hB2 hcop hspan hr0 hrg
  obtain ⟨t0, hF⟩ := c.minF.2.1
  have hS : IsConnectedSkew χ.parent := hT.1
  have hspanS : span χ.parent = L * g + r := by rw [← hspan, hF, span_translate]
  have hW : χ.ω.W.Nonempty := by
    by_contra hne
    have hW0 : χ.ω.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have : markKind χ.ω = .empty := by
      unfold markKind
      have : χ.ω.width = 0 := by simp [MarkedInner.width, span, contents, hW0]
      simp [this]
    rw [hd1] at this
    exact absurd this (by decide)
  have hperpos := c.minF.1.2.2.2.period_pos
  have hper : χ.ω.period = ((A * g : ℕ) : ℤ) := by
    have h1 : c.p = χ.period.toNat := rfl
    have h2 : χ.period = χ.ω.period := rfl
    omega
  have key := words_periodic_of_chart_all c.minF.1 hW hDl hper hT hr0
  have hF' : ∀ j : ℕ, 1 ≤ j → j < span χ.parent →
      wordA F (j : ℤ) = wordA χ.parent j ∧ wordB F (j : ℤ) = wordB χ.parent j := by
    intro j h1 h2
    rw [hF]
    exact ⟨wordA_translate hS t0 (by exact_mod_cast h1) (by exact_mod_cast h2),
      wordB_translate hS t0 (by exact_mod_cast h1) (by exact_mod_cast h2)⟩
  have hres : ∀ k, r < k → k + A * g < L * g →
      wordA F ((k + A * g : ℕ) : ℤ) = wordA F (k : ℤ) ∧
        wordB F ((k + A * g : ℕ) : ℤ) = wordB F (k : ℤ) := by
    intro k hk hkL
    have e : ((k + A * g : ℕ) : ℤ) = (k : ℤ) + ((A * g : ℕ) : ℤ) := by push_cast; ring
    obtain ⟨k1, k2⟩ := key k (by exact_mod_cast hk) (by rw [hspanS]; push_cast at hkL ⊢; omega)
    rw [(hF' (k + A * g) (by omega) (by omega)).1, (hF' (k + A * g) (by omega) (by omega)).2,
      (hF' k (by omega) (by omega)).1, (hF' k (by omega) (by omega)).2, e]
    exact ⟨k1, k2⟩
  exact ⟨fun k hk h => (hres k hk h).1, fun k hk h => (hres k hk h).2⟩

/-- **`thm:main`**, with `lem:phase-confinement` discharged: the word clause is replaced by the
parent clause `WholeParentP` of `prop:whole-structure`. -/
theorem period_rigidity_of_wholeParentP (hRC : RibbonClassification)
    (hAR : AlignedReconstruction) (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty)
    (hZ2 : ZeroRemainderLines) (hTwo : TwoCoincidentEntryStatement)
    (hOne : CoincidentEntryOfRibbon) (hSync : ClockSynchronization)
    (hWP : WholeParentP) (hSS : ScalarSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (hJ : JointBelow n)
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hF : χ.IsSourceMinimal F) (hH : χ'.IsSourceMinimal H)
    (hpq : χ'.period ≤ χ.period) (hD : interior χ.D = ∅) :
    χ.period = χ'.period :=
  period_rigidity hRC hAR hEmp hZ1 hZ2 hTwo hOne hSync
    (phaseConfinementWords_of_wholeParentP hWP) hSS hJ hline hs hn hF hH hpq hD

end SkewRibbonPeriod
