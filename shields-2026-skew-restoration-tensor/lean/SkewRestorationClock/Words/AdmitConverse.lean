/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Words/AdmitConverse.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Words.AdmitTest

/-!
# The inner of a legal chart satisfies the hypotheses of `admit_test`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`) and «Compensated inputs and the last column» (`lem:native-pair`:
"These caps differ in exactly the two descending slots").

For the chart of `prop_two_slots`, the inner `K = χ.ω.E` has `H_K(w) = H_K(p - 1) = 1`, its
terminal head support is contained in its initial head support, and the labeled residues that
descend from the initial to the terminal head are exactly the two varying labeled residues of
`B` (`chart_inner_slots`).  This is the converse of `admit_test`.

Sorry-free.
-/

namespace SkewRestorationClock.Words

open SkewGluing

variable {p M w : ℕ}

/-- **The caps of the inner differ in exactly the two descending slots.** -/
theorem chart_inner_slots {B : Diagram} (hB : IsConnectedSkew B) (hp : 2 ≤ p) (hM : 2 ≤ M)
    (hw : w < p) (hN : span B = M * p + w) (hV : (diagramVariesSet B p).card ≤ 2) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = p ∧ χ.ω.width = w ∧
      heightB χ.ω.E w = 1 ∧ heightB χ.ω.E (p - 1) = 1 ∧
      (∀ ℓ r, r ≤ w → support (wordX χ.ω.E) (wordY χ.ω.E) ℓ (p + r) = 1 →
        support (wordX χ.ω.E) (wordY χ.ω.E) ℓ r = 1) ∧
      slotSet p w (wordX χ.ω.E) (wordY χ.ω.E) = diagramVariesSet B p := by
  have hcw := closedWord_wordX_wordY hB
  have hV' : (variesSet (span B) p (wordX B) (wordY B)).card ≤ 2 := hV
  obtain ⟨-, hdesc, hHw, hHMp, hHp, -, -⟩ := two_slots_count hcw hp hM hw hN hV'
  obtain ⟨-, χ, h1, h2, h3, h4, -, -, -, -, -, -, -, hwords, -⟩ :=
    prop_two_slots hB hp hM hw hN hV
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
  -- the supports of the inner
  have hs1 : ∀ ℓ r, r < p → support (wordX χ.ω.E) (wordY χ.ω.E) ℓ r =
      support (wordX B) (wordY B) ℓ r := by
    intro ℓ r hr
    have := hwords r (by omega)
    rw [innerSel_lt hr, innerSel_lt hr] at this
    cases ℓ <;> simp [support, this.1, this.2]
  have hs2 : ∀ ℓ r, r ≤ w → support (wordX χ.ω.E) (wordY χ.ω.E) ℓ (p + r) =
      support (wordX B) (wordY B) ℓ (M * p + r) := by
    intro ℓ r hr
    have := hwords (p + r) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rw [innerSel_ge (by omega), innerSel_ge (by omega)] at this
    have e : (m + 1 - 1) * p + (p + r) = (m + 1) * p + r := by
      simp only [Nat.add_sub_cancel]; ring
    rw [e] at this
    cases ℓ <;> simp [support, this.1, this.2]
  -- nonvarying residues have equal supports at the two ends
  have hconst : ∀ ℓ r, r ≤ w → (ℓ, r) ∉ diagramVariesSet B p →
      support (wordX B) (wordY B) ℓ r = support (wordX B) (wordY B) ℓ (M * p + r) := by
    intro ℓ r hr hnv
    have hnv' : ¬ Varies (span B) p (wordX B) (wordY B) ℓ r := fun hv =>
      hnv (mem_variesSet.mpr ⟨by omega, hv⟩)
    have := not_varies_iff.mp hnv' r (M * p + r) (by omega) (by omega)
      (Nat.mod_eq_of_lt (by omega))
      (by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
    rw [varies_iff_support] at *
    cases ℓ <;> simp only [word, support] at this ⊢ <;> omega
  have hdescv : ∀ ℓ r, (ℓ, r) ∈ diagramVariesSet B p →
      r ≤ w ∧ support (wordX B) (wordY B) ℓ r = 1 ∧
        support (wordX B) (wordY B) ℓ (M * p + r) = 0 := fun ℓ r hv => hdesc _ hv
  have hh : ∀ k, k < p → wordHeight (wordX χ.ω.E) (wordY χ.ω.E) k =
      wordHeight (wordX B) (wordY B) k := by
    intro k hk
    unfold wordHeight
    refine Finset.sum_congr rfl fun i hi => ?_
    have := hwords i (by have := Finset.mem_range.mp hi; omega)
    rw [innerSel_lt (by have := Finset.mem_range.mp hi; omega),
      innerSel_lt (by have := Finset.mem_range.mp hi; omega)] at this
    rw [this.1, this.2]
  refine ⟨χ, h1, h2, h3, h4, ?_, ?_, ?_, ?_⟩
  · rw [heightB, hh w hw]; exact hHw
  · rw [heightB, hh (p - 1) (by omega)]; exact hHp
  · intro ℓ r hr h
    rw [hs2 ℓ r hr] at h
    rw [hs1 ℓ r (by omega)]
    by_cases hv : (ℓ, r) ∈ diagramVariesSet B p
    · have := (hdescv ℓ r hv).2.2; omega
    · rw [hconst ℓ r hr hv]; exact h
  · ext ⟨ℓ, r⟩
    simp only [slotSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      Finset.mem_range, true_and]
    constructor
    · rintro ⟨hr, h1', h2'⟩
      rw [hs1 ℓ r (by omega)] at h1'
      rw [hs2 ℓ r (by omega)] at h2'
      by_contra hv
      have := hconst ℓ r (by omega) hv
      omega
    · intro hv
      obtain ⟨hr, h1', h2'⟩ := hdescv ℓ r hv
      exact ⟨by omega, by rw [hs1 ℓ r (by omega)]; exact h1',
        by rw [hs2 ℓ r hr]; exact h2'⟩

end SkewRestorationClock.Words
