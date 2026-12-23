/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Factors
import SkewRibbonTensor.FirstColumn.Shortening

/-!
# Recognition from three-part agreement

Construct the orientation and sample profile for `thm:pinned-test` and `thm:first-column`.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings

/-- If two distinct non-reversed ribbons agree through three parts, there is a pinned test
with at most `m - 2` selected entries, without assuming a profile or any choice of triples. -/
theorem exists_pinned_test {N : ℕ} (hN : 0 < N) {F G : Finset ℕ}
    (hF : IsCutSet N F) (hG : IsCutSet N G) (hGF : G ≠ F) (hGFrev : G ≠ revCuts N F)
    (h3 : EqThroughThree N F G) :
    ∃ (G' : Finset ℕ) (d m p : ℕ) (γ : ZMod d → ℤ),
      (G' = G ∨ G' = revCuts N G) ∧ ProfileData N d m p F G' γ ∧
      ∃ (oc : OrbitChoice d m F γ) (sel : PinnedSelection d m F γ oc),
        oc.IsExact ∧ sel.entries.card ≤ m - 2 ∧
        (ribbon N F = ribbon N G ↔
          AllGridEq N d F G ∧ ∀ e ∈ sel.entries, EntryEq N d e.u e.v e.r e.k e.j F G) := by
  obtain ⟨G', d, m, p, γ, hG', hprof, _⟩ := exists_profile hN hF hG hGF hGFrev h3
  obtain ⟨oc, hExact⟩ := exists_exact_orbitChoice hprof
  let sel := defaultPinnedSelection oc
  exact ⟨G', d, m, p, γ, hG', hprof, oc, sel, hExact, sel.card_le,
    thm_pinned_test hG hG' hprof oc sel⟩

/-- Construct the profile from the three-part agreement. If the all-grid test then holds,
every choice of targets gives a first-column test for ribbon Schur equality (`thm:first-column`). -/
theorem exists_first_column_test {N : ℕ} (hN : 0 < N) {F G : Finset ℕ}
    (hF : IsCutSet N F) (hG : IsCutSet N G) (hGF : G ≠ F) (hGFrev : G ≠ revCuts N F)
    (h3 : EqThroughThree N F G) :
    ∃ (G' : Finset ℕ) (d m p : ℕ) (γ : ZMod d → ℤ),
      (G' = G ∨ G' = revCuts N G) ∧ ProfileData N d m p F G' γ ∧
      (∃ oc : OrbitChoice d m F γ, oc.IsExact ∧
        (oc.triples ×ˢ Finset.Icc 1 (m - 1)).card = oc.orbitKeys.card * (m - 1)) ∧
      (AllGridEq N d F G → ∀ oc : OrbitChoice d m F γ,
        ribbon N F = ribbon N G ↔ FirstColumn.FirstColumnEq N oc G) := by
  obtain ⟨G', d, m, p, γ, hG', hprof, _⟩ := exists_profile hN hF hG hGF hGFrev h3
  obtain ⟨oc, hExact⟩ := exists_exact_orbitChoice hprof
  refine ⟨G', d, m, p, γ, hG', hprof, ⟨oc, hExact, ?_⟩,
    fun hall oc => FirstColumn.thm_first_column hG hG' hprof oc hall h3⟩
  simp [Finset.card_product, hExact.card_eq, Nat.card_Icc]

end SkewRibbonTensor
