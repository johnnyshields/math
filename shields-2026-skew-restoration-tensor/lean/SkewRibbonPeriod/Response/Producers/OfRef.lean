-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Response/Producers/OfRef.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Response/Producers/OfRef.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Response/Producers/OfRef.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Response.CapModel

/-!
# The cap template of a pair of reference lists

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`, `eq:vacancy-template`): deleting the common betas of a pair of
reference lists leaves a strict disjoint weak core `(I₀, C₀)`, and the common betas of each frame
are a set of vacancies.

`ofRef` builds the `CapTemplate` of an upper pair of reference lists `(refI, refC)` and a lower
pair `(lowI, lowC)` in `[0, c]` with the same core, the upper pair of equal cardinality: `I₀ =
refI ∖ refC = lowI ∖ lowC`, `C₀ = refC ∖ refI = lowC ∖ lowI`, `Z_R* = refI ∩ refC` and `Z_L* = lowI ∩
lowC`.  The reference rows and columns of the template are then exactly the given lists, so
`core_disjoint` and `core_card` are proved here rather than assumed.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

/-- The template of the upper reference lists `(refI, refC)` and the lower reference lists
`(lowI, lowC)`, which share their core, with active indices `σ`, `τ`. -/
def CapTemplate.ofRef (c : ℤ) (refI refC lowI lowC : Finset ℤ) (hI : ∀ x ∈ refI, 0 ≤ x ∧ x ≤ c)
    (hC : ∀ x ∈ refC, 0 ≤ x ∧ x ≤ c) (hlI : ∀ x ∈ lowI, 0 ≤ x ∧ x ≤ c)
    (hcard : refI.card = refC.card) (hcI : refI \ refC = lowI \ lowC)
    (hcC : refC \ refI = lowC \ lowI) (σ τ : ℤ) (kind : RefKind) : CapTemplate where
  c := c
  I₀ := refI \ refC
  C₀ := refC \ refI
  Zref := refI ∩ refC
  ZrefL := lowI ∩ lowC
  σ := σ
  τ := τ
  kind := kind
  core_range := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hI x (Finset.mem_sdiff.mp h).1
    · exact hC x (Finset.mem_sdiff.mp h).1
  core_disjoint := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_sdiff.mp h1).1
  core_card := by
    have h1 := Finset.card_sdiff_add_card_inter refI refC
    have h2 := Finset.card_sdiff_add_card_inter refC refI
    rw [Finset.inter_comm] at h2
    omega
  zref_vacant := by
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    exact ⟨(hI z h1).1, (hI z h1).2, fun h => (Finset.mem_sdiff.mp h).2 h2,
      fun h => (Finset.mem_sdiff.mp h).2 h1⟩
  zrefL_vacant := by
    intro z hz
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hz
    refine ⟨(hlI z h1).1, (hlI z h1).2, fun h => ?_, fun h => ?_⟩
    · rw [hcI] at h; exact (Finset.mem_sdiff.mp h).2 h2
    · rw [hcC] at h; exact (Finset.mem_sdiff.mp h).2 h1

section

variable {c : ℤ} {refI refC lowI lowC : Finset ℤ} {hI : ∀ x ∈ refI, 0 ≤ x ∧ x ≤ c}
  {hC : ∀ x ∈ refC, 0 ≤ x ∧ x ≤ c} {hlI : ∀ x ∈ lowI, 0 ≤ x ∧ x ≤ c}
  {hcard : refI.card = refC.card} {hcI : refI \ refC = lowI \ lowC}
  {hcC : refC \ refI = lowC \ lowI} {σ τ : ℤ} {kind : RefKind}

/-- The reference rows of `ofRef` are the given upper list. -/
theorem ofRef_refRows :
    (CapTemplate.ofRef c refI refC lowI lowC hI hC hlI hcard hcI hcC σ τ kind).refRows = refI := by
  unfold CapTemplate.refRows CapTemplate.ofRef
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- The reference columns of `ofRef` are the given upper list. -/
theorem ofRef_refCols :
    (CapTemplate.ofRef c refI refC lowI lowC hI hC hlI hcard hcI hcC σ τ kind).refCols = refC := by
  unfold CapTemplate.refCols CapTemplate.ofRef
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- The lower reference rows of `ofRef` are the given lower list. -/
theorem ofRef_lowRefRows :
    (CapTemplate.ofRef c refI refC lowI lowC hI hC hlI hcard hcI hcC σ τ kind).lowRefRows
      = lowI := by
  unfold CapTemplate.lowRefRows CapTemplate.ofRef
  simp only
  rw [hcI]
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- The lower reference columns of `ofRef` are the given lower list. -/
theorem ofRef_lowRefCols :
    (CapTemplate.ofRef c refI refC lowI lowC hI hC hlI hcard hcI hcC σ τ kind).lowRefCols
      = lowC := by
  unfold CapTemplate.lowRefCols CapTemplate.ofRef
  simp only
  rw [hcC]
  ext x; simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto

/-- The activity hypotheses of the template: `σ` against the upper reference lists, `τ` against
the lower ones. -/
theorem ofRef_active
    (hs1 : kind = .ordinaryRow → σ ∉ refI ∧ 0 ≤ σ ∧ σ ≤ c)
    (hs2 : kind ≠ .ordinaryRow → σ ∈ refC)
    (ht1 : kind ≠ .ordinaryColumn → τ ∉ lowC ∧ 0 ≤ τ ∧ τ ≤ c)
    (ht2 : kind = .ordinaryColumn → τ ∈ lowI) :
    (CapTemplate.ofRef c refI refC lowI lowC hI hC hlI hcard hcI hcC σ τ kind).Active := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ofRef_refRows]; exact hs1 h
  · rw [ofRef_refCols]; exact hs2 h
  · rw [ofRef_lowRefCols]; exact ht1 h
  · rw [ofRef_lowRefRows]; exact ht2 h

end

end SkewRibbonPeriod.Response
