-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/FiberInflation.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/FiberInflation.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/FiberInflation.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.InflatedChart
import SkewGluing.Lines.Mates
import SkewGluing.MainTheorems

/-!
# Inflating a full fiber

Supports `prop:core-full` in `shields-2026-skew-ribbon-period.tex`, section "Strict descent and
actual realization" (`sec:descent`).

`CoreData T₀ μ C` is a rooted diagram `T₀ = C ∘_μ V` with nonrow outer whose whole connected class
is the fiber `𝓕(μ, s_C)` and all of whose class members have zero-free inflations.
`CoreData.rotChart` gives every connected diagram `G` that is a cell inflation of a class member
a proper legal chart whose mark is the inflated mark `inflMark μ`, or its rotation, and whose outer
has the single function `s_{inflOuter μ C}`.  Hence any two such diagrams that are not translates
of one another have a common final factor.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative

/-- A rooted diagram with a full fiber, a nonrow outer, and zero-free inflations of its class. -/
structure CoreData (T₀ : Diagram) (μ : MarkedInner) (C : Diagram) : Prop where
  legal : μ.IsLegal
  E2 : 2 ≤ μ.E.card
  C_conn : IsConnectedSkew C
  nonrow : ¬ SkewGluing.IsRowDiagram C
  full : ∀ T', connectedClass (cellSchur T₀) T' → T' ∈ fiberClass cellSchur μ (cellSchur C)
  chart : ∃ t, T₀ = translate t (μ.compose C)
  zf : ∀ T'', connectedClass (cellSchur T₀) T'' → ∀ (m : ℕ) (R : SkewClassInflation.Profile m)
    (u : ℤ × ℤ), T'' = translate u (profileCells R) → (Profile.inflate 1 R).ZeroFree

variable {T₀ : Diagram} {μ : MarkedInner} {C : Diagram}

theorem CoreData.nonrow_of_schur_eq (hd : CoreData T₀ μ C) {A : Diagram} (hA : IsConnectedSkew A)
    (hAs : cellSchur A = cellSchur C) : ¬ SkewClassInflation.IsRowDiagram A := by
  intro hrow
  apply hd.nonrow
  have h1 : numRows A = 1 := numRows_eq_one_of_isRow hA.2.1 hrow
  have h2 := numRows_eq_of_cellSchur_eq hA hd.C_conn hAs
  exact isRowDiagram_of_numRows_eq_one (by omega)

/-- The packaged chart of an untwisted member. -/
theorem CoreData.pack (hd : CoreData T₀ μ C) {T'' A : Diagram} {t : ℤ × ℤ}
    (hT'' : connectedClass (cellSchur T₀) T'') (hA : IsConnectedSkew A)
    (hAs : cellSchur A = cellSchur C) (hμA : μ.compose A = translate t T'') :
    (inflMark μ).IsLegal ∧ 2 ≤ (inflMark μ).E.card ∧ IsConnectedSkew (inflOuter μ A) ∧
      2 ≤ (inflOuter μ A).card ∧
      (inflMark μ).compose (inflOuter μ A) = inflateCells (μ.compose A) ∧
      ((0 < μ.widthZ ∧ μ.widthZ + 1 = μ.period) →
        ∀ (m : ℕ) (Q : SkewClassInflation.Profile m) (u : ℤ × ℤ),
          A = translate u (profileCells Q) → (Profile.inflate 1 Q).ZeroFree) := by
  obtain ⟨m, R, u, hR⟩ := exists_profile_cells hT''.1
  have hz := hd.zf T'' hT'' m R u hR
  refine inflate_chart_pack hd.legal hA (hd.nonrow_of_schur_eq hA hAs) hd.E2
    (v := t + u) (P := R) ?_ hz
  rw [hμA, hR, SkewGluing.translate_translate]

theorem CoreData.chart_untwisted (hd : CoreData T₀ μ C) {T'' A : Diagram} {t : ℤ × ℤ}
    (hT'' : connectedClass (cellSchur T₀) T'') (hA : IsConnectedSkew A)
    (hAs : cellSchur A = cellSchur C) (hμA : μ.compose A = translate t T'') :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.ω = inflMark μ ∧
      cellSchur χ.D = cellSchur (inflOuter μ C) ∧
      ∃ t', χ.parent = translate t' (inflateCells T'') := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := hd.pack hT'' hA hAs hμA
  refine ⟨⟨inflOuter μ A, inflMark μ⟩, ⟨l3, l4, l2, l1⟩, rfl, ?_, t, ?_⟩
  · by_cases ho : 0 < μ.widthZ ∧ μ.widthZ + 1 = μ.period
    · have eA : inflOuter μ A = inflateCells A := by unfold inflOuter; rw [if_pos ho]
      have eC : inflOuter μ C = inflateCells C := by unfold inflOuter; rw [if_pos ho]
      obtain ⟨t0, ht0⟩ := hd.chart
      have hCP : IsConnectedSkew (μ.compose C) := hd.legal.isConnectedSkew_compose hd.C_conn
      have hT0c : connectedClass (cellSchur T₀) T₀ := by
        refine ⟨?_, rfl⟩
        rw [ht0]; exact isConnectedSkew_translate t0 hCP
      have hC' : μ.compose C = translate (-t0) T₀ := by
        rw [ht0, SkewGluing.translate_translate, neg_add_cancel, translate_zero]
      have hzA := l6 ho
      have hzC := (hd.pack hT0c hd.C_conn rfl hC').2.2.2.2.2 ho
      rw [eA, eC]
      exact inflate_outer_function_eq hA hd.C_conn hAs hzA hzC
    · have eA : inflOuter μ A = A := by unfold inflOuter; rw [if_neg ho]
      have eC : inflOuter μ C = C := by unfold inflOuter; rw [if_neg ho]
      show cellSchur (inflOuter μ A) = _
      rw [eA, eC, hAs]
  · show (inflMark μ).compose (inflOuter μ A) = _
    rw [l5, hμA, inflateCells_translate]

/-- Every cell inflation of a class member carries a chart with the inflated mark, or its
rotation, and the one outer function. -/
theorem CoreData.member_chart (hd : CoreData T₀ μ C) {T' : Diagram}
    (hT' : connectedClass (cellSchur T₀) T') (u : ℤ × ℤ) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (translate u (inflateCells T')) ∧
      (χ.ω = inflMark μ ∨ χ.ω = (inflMark μ).rotate) ∧
      cellSchur χ.D = cellSchur (inflOuter μ C) := by
  obtain ⟨F', ⟨A, hAc, hA2, hAs, hF⟩, t, hT'F⟩ := hd.full T' hT'
  rcases hF with rfl | rfl
  · have hμA : μ.compose A = translate (-t) T' := by
      rw [hT'F, SkewGluing.translate_translate, neg_add_cancel, translate_zero]
    obtain ⟨χ, hpl, hω, hD, t', hpar⟩ := hd.chart_untwisted hT' hAc hAs hμA
    refine ⟨χ, hpl, ⟨u + -t', ?_⟩, Or.inl hω, hD⟩
    have : inflateCells T' = translate (-t') χ.parent := by
      rw [hpar, SkewGluing.translate_translate, neg_add_cancel, translate_zero]
    rw [this, SkewGluing.translate_translate]
  · have hA' : IsConnectedSkew (rotate A) := isConnectedSkew_rotate hAc
    have hAs' : cellSchur (rotate A) = cellSchur C := by rw [cellSchur_rotate]; exact hAs
    have hrot : μ.compose (rotate A) = rotate (μ.rotate.compose A) := by
      have := MarkedInner.rotate_compose (D := rotate A) (hAc.2.1.image _) μ
      rw [rotate_rotate] at this
      rw [this, rotate_rotate]
    have hT'r : connectedClass (cellSchur T₀) (rotate T') :=
      connectedClass_rotate hT'
    have hμA : μ.compose (rotate A) = translate t (rotate T') := by
      rw [hrot, hT'F, rotate_translate_eq, SkewGluing.translate_translate, add_neg_cancel,
        translate_zero]
    obtain ⟨χ, hpl, hω, hD, t', hpar⟩ := hd.chart_untwisted hT'r hA' hAs' hμA
    refine ⟨χ.rotate, hpl.rotate, ?_, Or.inr (by show χ.ω.rotate = (inflMark μ).rotate; rw [hω]), by
      rw [Chart.rotate]; simp only; rw [cellSchur_rotate]; exact hD⟩
    have h1 : χ.IsChartOf (rotate (inflateCells T')) := by
      refine ⟨-(t' + (0, 1)), ?_⟩
      rw [rotate_inflateCells, hpar, SkewGluing.translate_translate]
      congr 1
      ext <;> simp
    have h2 := TwoRoots.chart_rotate hpl h1
    rw [rotate_rotate] at h2
    exact (Chart.isChartOf_translate_iff _ _ _).2 h2

end SkewRibbonPeriod
