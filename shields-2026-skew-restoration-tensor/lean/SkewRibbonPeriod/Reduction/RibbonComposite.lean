-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RibbonComposite.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RibbonComposite.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RibbonComposite.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RibbonPhases

/-!
# Composites that are ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `prop:coprime-exit`): "if the source mark is empty, or if it is positive and `D`
is a row, then `F` itself is a ribbon by the corner law".

`interior_eq_empty_of_classRows`: a diagram presented by diagonal classes whose first and last rows
coincide on every valid class has empty interior.  `ribbon_compose_empty`: the composite of a
ribbon with the empty mark on a ribbon is a ribbon.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

theorem interior_eq_empty_of_classRows {F : Diagram} {c₀ q w m M : ℤ} {fLo fHi : ℤ → ℤ → ℤ}
    (hc : ClassRows F c₀ q w m M fLo fHi)
    (hsing : ∀ J a, 0 ≤ a → a < q → ValidClass m M w J a → fLo J a = fHi J a) :
    interior F = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  unfold interior at hx
  simp only [Finset.mem_filter] at hx
  obtain ⟨hxF, hxe⟩ := hx
  obtain ⟨r, s⟩ := x
  have hq := hc.hq
  set k := s - r with hk
  set J := (k - c₀) / q with hJ
  set a := (k - c₀) % q with ha
  have ha0 : 0 ≤ a := Int.emod_nonneg _ hq.ne'
  have haq : a < q := Int.emod_lt_of_pos _ hq
  have hdecomp : k = c₀ + (J * q + a) := by
    have := Int.mul_ediv_add_emod (k - c₀) q
    rw [← hJ, ← ha] at this
    linarith
  have hr1 : (r, r + (c₀ + (J * q + a))) ∈ F := by
    have : (r, s) = (r, r + (c₀ + (J * q + a))) := by ext <;> simp <;> omega
    rw [← this]; exact hxF
  have hr2 : (r + 1, r + 1 + (c₀ + (J * q + a))) ∈ F := by
    have e : (r, s) + eCell = (r + 1, r + 1 + (c₀ + (J * q + a))) := by
      ext <;> simp [eCell] <;> omega
    rw [← e]; exact hxe
  have h1 := (hc.rows J a r ha0 haq).1 hr1
  have h2 := (hc.rows J a (r + 1) ha0 haq).1 hr2
  have := hsing J a ha0 haq h1.1
  omega

theorem diag_singleton_of_ribbon' {E : Diagram} (hE : IsConnectedSkew E) (hI : interior E = ∅)
    {k : ℤ} (hk : minContent E ≤ k) (hk' : k ≤ maxContent E) : diagLo E k = diagHi E k :=
  diag_singleton_of_ribbon hE hI (by
    rw [(isConnectedSkew_iff_diagonal.mp hE).mem_contents_iff]; exact ⟨hk, hk'⟩)

/-- **The composite of a ribbon with the empty mark on a ribbon is a ribbon.** -/
theorem ribbon_compose_empty {ω : MarkedInner} (h : ω.IsLegalEmpty) (hE : interior ω.E = ∅)
    {D : Diagram} (hD : IsConnectedSkew D) (hDi : interior D = ∅) :
    interior (ω.compose D) = ∅ := by
  have hq := h.period_pos
  have hw := h.width_zero
  have hEc := h.1.1.1
  have hspE := h.1.1.span_eq
  have hmE := hEc.2.1
  have hcE := h.1.1.contents_eq
  refine interior_eq_empty_of_classRows (h.classRows hD) ?_
  intro J a ha0 haq hv
  have hJ : minContent D ≤ J ∧ J ≤ maxContent D := by
    unfold ValidClass at hv; omega
  have hR : ω.oRowLo D J = J * ω.rowShift + diagLo D J ∧
      ω.oRowHi D J = J * ω.rowShift + diagHi D J := by
    simp [oRowLo, oRowHi, h.case_a]
  have e1 := diag_singleton_of_ribbon' hD hDi hJ.1 hJ.2
  have e2 : ω.lo a = ω.hi a := by
    unfold lo hi
    apply diag_singleton_of_ribbon hEc hE
    rw [hcE, Finset.mem_Icc]
    have : (ω.width : ℤ) = ω.widthZ := rfl
    omega
  show ω.oRowLo D J + ω.lo a = ω.oRowHi D J + ω.hi a
  omega

/-- **A ribbon composed with a positive ordinary mark on a ribbon, along a row, is a ribbon.** -/
theorem ribbon_compose_row_ord {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hmix : ¬ ω.case.IsMixed) (hE : interior ω.E = ∅) {D : Diagram} (hD : IsConnectedSkew D)
    (hrow : IsRowDiagram D) : interior (ω.compose D) = ∅ := by
  have hq := h.width_lt_period
  have hw := h.width_pos
  have hEc := h.1.1.1
  have hspE := h.1.1.span_eq
  have hcE := h.1.1.contents_eq
  obtain ⟨s, t, hph⟩ := h.exists_phases
  obtain ⟨hs, ht⟩ := phases_of_ribbon h hmix hE hph
  have hz := ordT_cases hmix
  obtain ⟨r0, hr0⟩ := hrow
  have hmM : minContent D ≤ maxContent D := minContent_le (maxContent_mem hD.2.1)
  have hwz : (ω.width : ℤ) = ω.widthZ := rfl
  have sing : ∀ a : ℤ, 0 ≤ a → a ≤ ω.period + ω.widthZ - 1 → ω.lo a = ω.hi a := by
    intro a h0 h1
    unfold lo hi
    apply diag_singleton_of_ribbon hEc hE
    rw [hcE, Finset.mem_Icc]; omega
  have hDrow : ∀ J, minContent D ≤ J → J ≤ maxContent D → diagLo D J = r0 ∧ diagHi D J = r0 := by
    intro J h1 h2
    have hm : J ∈ contents D := by
      rw [(isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff]; exact ⟨h1, h2⟩
    exact ⟨hr0 _ (diagLo_mem hm), hr0 _ (diagHi_mem hm)⟩
  have hshift : ∀ b : ℤ, 0 ≤ b → b ≤ ω.widthZ - 1 → ω.lo (b + ω.period) = ω.rowShift + ω.lo b := by
    intro b h0 h1
    have o := ord_offsets h hmix hph h0 h1
    have e := sing b h0 (by omega)
    have e' := sing (b + ω.period) (by omega) (by omega)
    rcases hz with hz | hz
    · have := (o.1 hz).2.1 (by omega)
      unfold dLo at this
      omega
    · have := (o.2 hz).2.1 (by omega)
      unfold dHi at this
      unfold hi at this e e'
      unfold lo at e e' ⊢
      omega
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ J, minContent D ≤ J → J ≤ maxContent D →
      ω.oRowLo D J = J * ω.rowShift + c ∧ ω.oRowHi D J = J * ω.rowShift + c := by
    rcases hz with hz | hz
    · have hca : ω.case = .a := (ordT_eq_zero_iff hmix).mp hz
      refine ⟨r0, fun J h1 h2 => ?_⟩
      have d := hDrow J h1 h2
      simp [oRowLo, oRowHi, hca, d.1, d.2]
    · have hcb : ω.case = .b := by
        unfold AttachCase.IsMixed at hmix
        unfold ordT at hz
        cases hh : ω.case <;> simp_all
      refine ⟨-r0, fun J h1 h2 => ?_⟩
      have d := hDrow J h1 h2
      simp [oRowLo, oRowHi, hcb, d.1, d.2]
      constructor <;> ring
  refine interior_eq_empty_of_classRows (ord_classRows h hD hmix) ?_
  intro J a ha0 haq hv
  have hsa : ω.lo a = ω.hi a := sing a ha0 (by omega)
  show ω.ordLo D J a = ω.ordHi D J a
  unfold ordLo ordHi
  by_cases hJ : minContent D ≤ J ∧ J ≤ maxContent D
  · simp only [hJ, and_self, if_true]
    have r1 := hc J hJ.1 hJ.2
    by_cases hov : a < ω.widthZ ∧ minContent D ≤ J - 1 ∧ J - 1 ≤ maxContent D
    · simp only [hov, and_self, if_true]
      have r2 := hc (J - 1) hov.2.1 hov.2.2
      have hs1 := hshift a ha0 (by omega)
      have hs2 : ω.hi (a + ω.period) = ω.lo (a + ω.period) :=
        (sing (a + ω.period) (by omega) (by omega)).symm
      have e : (J - 1) * ω.rowShift = J * ω.rowShift - ω.rowShift := by ring
      rw [e] at r2
      rw [min_eq_left, max_eq_left] <;> omega
    · simp only [hov, if_false]
      omega
  · simp only [hJ, if_false]
    have hv' : J = maxContent D + 1 ∧ a < ω.widthZ := by
      unfold ValidClass at hv; omega
    have r2 := hc (J - 1) (by omega) (by omega)
    have hs2 : ω.hi (a + ω.period) = ω.lo (a + ω.period) :=
      (sing (a + ω.period) (by omega) (by omega)).symm
    omega

/-- Case (a). -/
theorem ribbon_compose_row {ω : MarkedInner} (h : ω.IsLegalNonempty) (hca : ω.case = .a)
    (hE : interior ω.E = ∅) {D : Diagram} (hD : IsConnectedSkew D) (hrow : IsRowDiagram D) :
    interior (ω.compose D) = ∅ :=
  ribbon_compose_row_ord h (by simp [AttachCase.IsMixed, hca]) hE hD hrow

theorem interior_translate_eq_empty {X : Diagram} (t : ℤ × ℤ) :
    interior (translate t X) = ∅ ↔ interior X = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    unfold interior at hy
    simp only [Finset.mem_filter] at hy
    have : y + t ∈ interior (translate t X) := by
      unfold interior
      simp only [Finset.mem_filter]
      refine ⟨mem_translate.mpr (by simpa using hy.1), ?_⟩
      have e : y + t + eCell = (y + eCell) + t := by abel
      rw [e]; exact mem_translate.mpr (by simpa using hy.2)
    rw [h] at this; simp at this
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro y hy
    unfold interior at hy
    simp only [Finset.mem_filter] at hy
    have h1 := mem_translate.mp hy.1
    have h2 := mem_translate.mp hy.2
    have : y - t ∈ interior X := by
      unfold interior
      simp only [Finset.mem_filter]
      refine ⟨h1, ?_⟩
      have e : y - t + eCell = y + eCell - t := by abel
      rw [e]; exact h2
    rw [h] at this; simp at this

/-- The cited classification of ribbon Schur equality, with source-minimal domination: a ribbon's
connected Schur class has source-minimal charts of one period. -/
def RibbonPeriodAgreement : Prop :=
  ∀ F H : Diagram, interior F = ∅ → connectedClass (cellSchur F) H → ∀ χ χ' : Chart,
    χ.IsSourceMinimal F → χ'.IsSourceMinimal H → χ.period = χ'.period

/-- A comparison whose parent `F` is a ribbon cannot have strictly larger first period. -/
theorem comparison_false_of_ribbon (hR : RibbonPeriodAgreement) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') (hF : interior F = ∅) : False := by
  have hHc : IsConnectedSkew H := by
    obtain ⟨t, ht⟩ := c.minH.2.1
    rw [ht]
    exact isConnectedSkew_translate _ (c.minH.1.2.2.2.isConnectedSkew_compose c.minH.1.1)
  have := hR F H hF ⟨hHc, c.schur.symm⟩ χ χ' c.minF c.minH
  have h2 := c.larger
  omega

/-- **`prop:coprime-exit`, empty source mark.**  With a ribbon native and the empty source mark,
`F` is a ribbon (the outer is a ribbon by hypothesis), which is excluded. -/
theorem comparison_false_empty_mark (hR : RibbonPeriodAgreement) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') (hE : interior χ.ω.E = ∅)
    (hW : χ.ω.IsLegalEmpty) : False := by
  obtain ⟨t, ht⟩ := c.minF.2.1
  have hD := c.minF.1.1
  refine comparison_false_of_ribbon hR c ?_
  rw [ht]
  exact (interior_translate_eq_empty t).2 (ribbon_compose_empty hW hE hD c.ribbon)

/-- **`prop:coprime-exit`, positive ordinary mark with a row outer.** -/
theorem comparison_false_row_outer (hR : RibbonPeriodAgreement) {n : ℕ} {F H : Diagram}
    {χ χ' : Chart} (c : Comparison n F H χ χ') (hE : interior χ.ω.E = ∅)
    (hW : χ.ω.IsLegalNonempty) (hord : ¬ χ.ω.case.IsMixed) (hrow : IsRowDiagram χ.D) : False := by
  obtain ⟨t, ht⟩ := c.minF.2.1
  have hD := c.minF.1.1
  refine comparison_false_of_ribbon hR c ?_
  rw [ht]
  exact (interior_translate_eq_empty t).2 (ribbon_compose_row_ord hW hord hE hD hrow)

end SkewRibbonPeriod
