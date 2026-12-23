-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ActivePairs.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ActivePairs.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ActivePairs.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.ShiftClasses

/-!
# The signature inputs of the mixed fold at a zero matrix

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:mixed-native`, `ph:zero-matrix`): the row word of the finer
inner is carried into itself by `b ↦ b + δ (mod r)`, the foreign columns by `c ↦ c - δ`, and
therefore, with `g = gcd(r, δ)`, `2 ≤ g < r`, `g ∤ v`, the row word is a union of complete
`g`-classes and every foreign column class is full or empty.  Those are exactly the class
conditions of the mixed residue fold, which then produces the period-`g` chart of the finer inner.

The two closure properties are the output of the first-response analysis (the vanishing of the
entire mixed `GG` matrix together with the support of the left coframe); they are the named
hypotheses `hrows` and `hcols` of `mixed_zero_matrix_fold`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied

/-- **The mixed fold at a zero matrix** (`ph:zero-matrix`, `shields-2026-skew-gluing.tex#ge:mixed-fold`).
For a legal
case-(d) mark whose row word is carried into itself by `+δ` and whose foreign columns (those
outside the classes of the two contacts `t`, `s` modulo `g = gcd(r, δ)`) are carried into
themselves by `-δ`, with the top phase `v` present and `r ∤ δ`, the inner has a proper legal
chart of period `g`. -/
theorem mixed_zero_matrix_fold {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hcd : ω.case = .d) {s t : ℤ} (hph : ω.IsPhases s t) {δ : ℤ}
    (hδ : ¬ (ω.period.toNat : ℤ) ∣ δ)
    (hv : ω.width ∈ mixRowSet ω.E ω.period.toNat)
    (hrows : ShiftClosedOn (mixRowSet ω.E ω.period.toNat) ω.period.toNat δ (fun _ => True))
    (hcols : ShiftClosedOn (mixColSet ω.E ω.period.toNat t.toNat) ω.period.toNat (-δ)
      (fun x => x % Int.gcd (ω.period.toNat : ℤ) δ ≠ t.toNat % Int.gcd (ω.period.toNat : ℤ) δ ∧
        x % Int.gcd (ω.period.toNat : ℤ) δ ≠ s.toNat % Int.gcd (ω.period.toNat : ℤ) δ)) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf ω.E ∧
      χ.period = Int.gcd (ω.period.toNat : ℤ) δ ∧ χ.ω.case = .d ∧
      χ.ω.width = ω.width % Int.gcd (ω.period.toNat : ℤ) δ ∧
      0 < ω.width % Int.gcd (ω.period.toNat : ℤ) δ ∧
      χ.ω.E.card < ω.E.card ∧ χ.D.card < ω.E.card := by
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hrpos : 0 < ω.period.toNat := by
    have := hω.period_pos; omega
  have hSr : ∀ x ∈ mixRowSet ω.E ω.period.toNat, x < ω.period.toNat := by
    intro x hx
    unfold mixRowSet at hx
    exact Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  have h0 : 0 ∉ mixRowSet ω.E ω.period.toNat := by
    unfold mixRowSet
    simp
  obtain ⟨hg2, hglt, -⟩ := gcd_facts hSr hrpos rfl hrows h0 hv hδ
  have hgr : Int.gcd (ω.period.toNat : ℤ) δ ∣ ω.period.toNat := by
    exact_mod_cast Int.gcd_dvd_left (ω.period.toNat : ℤ) δ
  have hB := fullOrEmptyAll_of_shiftClosed hSr hrpos rfl hrows
  have hSc : ∀ x ∈ mixColSet ω.E ω.period.toNat t.toNat, x < ω.period.toNat := by
    intro x hx
    unfold mixColSet nativeColSet at hx
    have := (Finset.mem_erase.mp hx).2
    rcases Finset.mem_insert.mp this with h | h
    · rw [h]; exact hrpos
    · exact Finset.mem_range.mp (Finset.mem_filter.mp h).1
  have hC := fullOrEmptyOff2_of_shiftClosed (e₁ := t.toNat) (e₂ := s.toNat) hSc hrpos
    (by rw [Int.gcd_neg]) hcols
  obtain ⟨χ, h1, h2, h3, h4, h5, h6, -, h7, h8⟩ := mixed_fold hω hW hcd hph hg2 hgr hglt hB hC
  exact ⟨χ, h1, h2, h3, h4, h5, h6, h7, h8⟩

end SkewRibbonRecognition
