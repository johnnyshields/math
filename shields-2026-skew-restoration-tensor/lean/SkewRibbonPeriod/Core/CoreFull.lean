-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Core/CoreFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Core/CoreFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Core/CoreFull.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Core.FiberInflation
import SkewRibbonPeriod.LowerFull

/-!
# Zero-free classes from strict descent

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Strict descent and actual realization"
(`sec:descent`, `prop:core-full`).

Under `JointBelow S.card`, the connected Schur class of a connected zero-free diagram `S` is
either chartless with its whole class the rotation mates of `S`, or `S` is rooted and every
source-minimal chart `χ` of `S` has the entire class as its fiber `𝓕(χ.ω, s_{χ.D})`.

`JointBelow S.card` is a standing binder, as in `lower_full`.

**Differs from the paper's route.**  The paper shows that all mates of the zero-free class
share one common-factor component and applies source-minimal domination and the component key at
`S`.  Here the same chart data are kept explicit: every class member is a cell inflation of a
member of the class of the erosion, which has a chart with the inflated mark, or its rotation,
and one outer function.  Any two members that are not translates of each other therefore have a
common final factor, and `source_minimal_domination` gives the fiber.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewClassInflation SkewJacobiNegative

theorem hasCommonFinalFactor_of_charts {M : MarkedInner} {L : Lambda} {G H : Diagram}
    (hne : ¬ ∃ t, H = translate t G)
    (hG : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf G ∧ (χ.ω = M ∨ χ.ω = M.rotate) ∧
      cellSchur χ.D = L)
    (hH : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf H ∧ (χ.ω = M ∨ χ.ω = M.rotate) ∧
      cellSchur χ.D = L) :
    HasCommonFinalFactor cellSchur G H := by
  obtain ⟨χ₁, p₁, c₁, w₁, d₁⟩ := hG
  obtain ⟨χ₂, p₂, c₂, w₂, d₂⟩ := hH
  refine ⟨hne, χ₁, χ₂, p₁, p₂, c₁, c₂, ?_, by rw [d₁, d₂]⟩
  rcases w₁ with h1 | h1 <;> rcases w₂ with h2 | h2
  · exact Or.inl (by rw [h1, h2]; exact MarkedInner.EquivTranslate.refl _)
  · exact Or.inr (by rw [h1, h2]; exact MarkedInner.EquivTranslate.refl _)
  · refine Or.inr ?_
    rw [h1, h2, MarkedInner.rotate_rotate]
    exact MarkedInner.EquivTranslate.refl _
  · exact Or.inl (by rw [h1, h2]; exact MarkedInner.EquivTranslate.refl _)

/-- A class contained in the rotation mates of a rooted or chartless diagram. -/
theorem orbit_finish {S : Diagram} (hS : IsConnectedSkew S)
    (h : ∀ H, connectedClass (cellSchur S) H → RotationMates S H) :
    (¬ HasProperChart S ∧ ∀ H, connectedClass (cellSchur S) H → RotationMates S H) ∨
    (HasProperChart S ∧ ∀ χ : Chart, χ.IsSourceMinimal S → ∀ H,
      connectedClass (cellSchur S) H ↔ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) := by
  by_cases hr : HasProperChart S
  · right
    refine ⟨hr, fun χ hχ H => ⟨fun hH => ?_, fun hH => ?_⟩⟩
    · obtain ⟨hpl, ⟨t0, ht0⟩, -⟩ := hχ
      have hrm := h H hH
      have hconn : IsConnectedSkew χ.D := hpl.1
      have h2 : 2 ≤ χ.D.card := hpl.2.1
      rcases hrm with ⟨t, ht⟩ | ⟨t, ht⟩
      · refine ⟨χ.ω.compose χ.D, ⟨χ.D, hconn, h2, rfl, Or.inl rfl⟩, t + t0, ?_⟩
        rw [ht, ht0, SkewGluing.translate_translate]; rfl
      · refine ⟨χ.ω.rotate.compose (rotate χ.D),
          ⟨rotate χ.D, isConnectedSkew_rotate hconn, ?_, cellSchur_rotate _, Or.inr rfl⟩,
          t + -t0, ?_⟩
        · rw [Chart.card_rotate]; exact h2
        · rw [ht, ht0, rotate_translate_eq, SkewGluing.translate_translate,
            MarkedInner.rotate_compose hconn.2.1]
          rfl
    · exact hχ.fiberClass_subset_connectedClass olsonHarrisComposition hH
  · exact Or.inl ⟨hr, h⟩

theorem translate_eq_of {X : Diagram} {a w b : ℤ × ℤ} (h : a = w + b) :
    translate a X = translate w (translate b X) := by
  rw [SkewGluing.translate_translate, h]

theorem rotationMates_inflate {T₀ T' : Diagram} {v u : ℤ × ℤ} (h : RotationMates T₀ T') :
    RotationMates (translate v (inflateCells T₀)) (translate u (inflateCells T')) := by
  rcases h with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine Or.inl ⟨u + t - v, ?_⟩
    rw [ht, inflateCells_translate, SkewGluing.translate_translate]
    exact translate_eq_of (by abel)
  · refine Or.inr ⟨u + t - (-v + (0, -1)), ?_⟩
    rw [ht, inflateCells_translate, SkewGluing.translate_translate, rotate_translate_eq,
      rotate_inflateCells, SkewGluing.translate_translate]
    exact translate_eq_of (by abel)

theorem isRowDiagram_translate {D : Diagram} (v : ℤ × ℤ) (h : SkewGluing.IsRowDiagram D) :
    SkewGluing.IsRowDiagram (translate v D) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r + v.1, fun x hx => ?_⟩
  have := hr _ (mem_translate.1 hx)
  simp only [Prod.fst_sub] at this
  omega

theorem isColumnDiagram_translate {D : Diagram} (v : ℤ × ℤ) (h : SkewGluing.IsColumnDiagram D) :
    SkewGluing.IsColumnDiagram (translate v D) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨r + v.2, fun x hx => ?_⟩
  have := hr _ (mem_translate.1 hx)
  simp only [Prod.snd_sub] at this
  omega

/-- The cell diagram of a one-row or one-column profile is a row or a column. -/
theorem profileCells_line {n : ℕ} {Q : SkewClassInflation.Profile n} (h : Q.IsLine) :
    SkewGluing.IsRowDiagram (profileCells Q) ∨ SkewGluing.IsColumnDiagram (profileCells Q) := by
  rcases h with rfl | h
  · left
    refine ⟨0, fun x hx => ?_⟩
    obtain ⟨a, b⟩ := x
    obtain ⟨i, hi, -⟩ := (mem_profileCells Q a b).1 hx
    have := i.isLt
    simp only
    omega
  · right
    have hz : ∀ i : Fin (n + 1), Q.zeta i + i.val = Q.zeta 0 := by
      intro i
      induction i using Fin.induction with
      | zero => simp
      | succ j ih =>
        have h1 := Q.zeta_castSucc j
        have h2 := Q.g_lt_succ j
        have h3 := h j.succ
        simp only [Fin.coe_castSucc] at ih
        simp only [Fin.val_succ]
        have h4 : Q.g j = 0 := by omega
        rw [h3] at h1
        push_cast at h1 ⊢
        omega
    refine ⟨Q.zeta 0, fun x hx => ?_⟩
    obtain ⟨a, b⟩ := x
    obtain ⟨i, hi, h1, h2⟩ := (mem_profileCells Q a b).1 hx
    have h3 := Q.xi_sub_zeta i
    have h4 := h i
    have h5 := hz i
    simp only
    omega

/-- **`prop:core-full`.**  Under `JointBelow S.card`, a connected zero-free diagram `S` is either
chartless with its connected Schur class the rotation mates of `S`, or rooted with every
source-minimal chart having the entire class as its fiber. -/
theorem core_full {S : Diagram} (hJ : JointBelow S.card) (hz : ZeroFreeDiagram S) :
    (¬ HasProperChart S ∧ ∀ H, connectedClass (cellSchur S) H → RotationMates S H) ∨
    (HasProperChart S ∧ ∀ χ : Chart, χ.IsSourceMinimal S → ∀ H,
      connectedClass (cellSchur S) H ↔ H ∈ fiberClass cellSchur χ.ω (cellSchur χ.D)) := by
  obtain ⟨n, Q, v, hzQ, hSQ⟩ := hz
  have hSc : IsConnectedSkew S := by
    rw [hSQ]; exact isConnectedSkew_translate v (profileCells_connected Q)
  have hSs : cellSchur S = profileSchur Q := by rw [hSQ, cellSchur_profileCells]
  by_cases hl : Q.IsLine
  · refine orbit_finish hSc (fun H hH => Or.inl ?_)
    have hline : SkewGluing.IsRowDiagram S ∨ SkewGluing.IsColumnDiagram S := by
      rw [hSQ]
      rcases profileCells_line hl with h | h
      · exact Or.inl (isRowDiagram_translate v h)
      · exact Or.inr (isColumnDiagram_translate v h)
    exact eq_translate_of_cellSchur_eq_of_isLine hSc hline hH.1.1 hH.2
  · obtain ⟨hdef, hallD, hinfl⟩ := profile_class_transport Q hzQ hl
    set Qd := Profile.deflate 1 Q hdef with hQd
    set T₀ := profileCells Qd with hT₀
    have hT0c : IsConnectedSkew T₀ := profileCells_connected Qd
    have hSinf : S = translate v (inflateCells T₀) := by
      rw [hSQ, hT₀, inflateCells_profileCells, hQd, Profile.inflate_deflate]
    have hT0s : cellSchur T₀ = profileSchur Qd := by
      have := cellSchur_profileCells Qd 0
      rwa [translate_zero] at this
    have hlt : T₀.card < S.card := by
      rw [hSinf, SkewGluing.card_translate]
      exact card_lt_inflateCells hT0c.2.1
    -- the class of `S` consists of cell inflations of members of the class of `T₀`
    have hcls : ∀ H, connectedClass (cellSchur S) H →
        ∃ (T' : Diagram) (u : ℤ × ℤ), connectedClass (cellSchur T₀) T' ∧
          H = translate u (inflateCells T') := by
      intro H hH
      obtain ⟨m, R, u, hu, hRs⟩ := hallD H hH.1 (hH.2.trans hSs)
      refine ⟨profileCells R, u, ⟨profileCells_connected R, ?_⟩, ?_⟩
      · rw [hT0s, ← hRs]
        have := cellSchur_profileCells R 0
        rwa [translate_zero] at this
      · rw [hu, inflateCells_profileCells]
    rcases lower_full hJ hT0c hlt with ⟨hnr, hcl⟩ | ⟨hr, hfib⟩
    · refine orbit_finish hSc (fun H hH => ?_)
      obtain ⟨T', u, hT', rfl⟩ := hcls H hH
      rw [hSinf]
      exact rotationMates_inflate (hcl T' hT')
    · obtain ⟨χ, hχ⟩ := Chart.exists_isSourceMinimal (F := T₀) hr
      obtain ⟨hpl, ⟨t0, ht0⟩, -⟩ := id hχ
      have hCc : IsConnectedSkew χ.D := hpl.1
      have hμ : χ.ω.IsLegal := hpl.2.2.2
      have hP : IsConnectedSkew (χ.ω.compose χ.D) := hμ.isConnectedSkew_compose hCc
      by_cases hrow : SkewGluing.IsRowDiagram χ.D
      · -- a row outer: the class of `T₀` is a rotation pair
        have hrowR : SkewGluing.IsRowDiagram (rotate χ.D) := by
          obtain ⟨r, hr'⟩ := hrow
          refine ⟨-r, fun x hx => ?_⟩
          have := hr' _ (mem_rotate.1 hx)
          simp only [Prod.fst_neg] at this
          omega
        have hmates : ∀ T', connectedClass (cellSchur T₀) T' → RotationMates T₀ T' := by
          intro T' hT'
          obtain ⟨F', ⟨A, hAc, hA2, hAs, hF⟩, t, hT'F⟩ := (hfib χ hχ T').1 hT'
          obtain ⟨w, hw⟩ := eq_translate_of_cellSchur_eq_of_isLine hCc (Or.inl hrow) hAc.1 hAs
          rcases hF with rfl | rfl
          · refine Or.inl ⟨t + (χ.ω.outerShift w) - t0, ?_⟩
            rw [hT'F, hw, MarkedInner.compose_translate_outer w hCc.2.1, ht0,
              SkewGluing.translate_translate, SkewGluing.translate_translate]
            exact congrArg (fun z => translate z (χ.ω.compose χ.D)) (by abel)
          · obtain ⟨y, hy⟩ := eq_translate_of_row (isConnectedSkew_rotate hCc) hCc hrowR hrow
              (by rw [Chart.card_rotate])
            have e1 : χ.ω.rotate.compose χ.D =
                translate (χ.ω.rotate.outerShift y) (rotate (χ.ω.compose χ.D)) := by
              conv_lhs => rw [hy]
              rw [MarkedInner.compose_translate_outer y (show (rotate χ.D).Nonempty from hCc.2.1.image _) χ.ω.rotate,
                MarkedInner.rotate_compose hCc.2.1]
            refine Or.inr ⟨t + (χ.ω.rotate.outerShift w) + (χ.ω.rotate.outerShift y) + t0, ?_⟩
            rw [hT'F, hw, MarkedInner.compose_translate_outer w hCc.2.1, e1, ht0,
              rotate_translate_eq]
            simp only [SkewGluing.translate_translate]
            exact congrArg (fun z => translate z (rotate (χ.ω.compose χ.D))) (by abel)
        refine orbit_finish hSc (fun H hH => ?_)
        obtain ⟨T', u, hT', rfl⟩ := hcls H hH
        rw [hSinf]
        exact rotationMates_inflate (hmates T' hT')
      · have hcd : CoreData T₀ χ.ω χ.D := by
          refine ⟨hμ, hpl.2.2.1, hCc, hrow, fun T' hT' => (hfib χ hχ T').1 hT',
            ⟨t0, ht0⟩, fun T'' hT'' m R u hR => ?_⟩
          have hRs : profileSchur R = profileSchur Qd := by
            rw [← cellSchur_profileCells R u, ← hR, hT''.2, hT0s]
          exact (hinfl m R hRs).1
        have hSchart := hcd.member_chart ⟨hT0c, rfl⟩ v
        have hSc' : connectedClass (cellSchur S) S := ⟨hSc, rfl⟩
        refine Or.inr ⟨?_, fun χ' hχ' H => ⟨fun hH => ?_, fun hH => ?_⟩⟩
        · obtain ⟨χ₁, p₁, c₁, -, -⟩ := hSchart
          rw [hSinf]
          exact ⟨χ₁, p₁, c₁⟩
        · have hdom := (source_minimal_domination (cellSchur S) ⟨S, hSc'⟩ χ' hχ').2 ⟨H, hH⟩
          refine (hdom.1).1 ?_
          by_cases hne : ∃ t, H = translate t S
          · have : classOf (⟨S, hSc'⟩ : {F : Diagram // connectedClass (cellSchur S) F}) =
                classOf (⟨H, hH⟩ : {F : Diagram // connectedClass (cellSchur S) F}) :=
              classOf_eq_iff.2 hne
            rw [this]
          · obtain ⟨T', u, hT', hHu⟩ := hcls H hH
            have hG := hcd.member_chart ⟨hT0c, rfl⟩ v
            have hH' := hcd.member_chart hT' u
            rw [← hSinf] at hG
            rw [← hHu] at hH'
            have hcff := hasCommonFinalFactor_of_charts (M := inflMark χ.ω)
              (L := cellSchur (inflOuter χ.ω χ.D)) hne
              (by obtain ⟨a, b, c, d, e⟩ := hG; exact ⟨a, b, c, d, e⟩)
              (by obtain ⟨a, b, c, d, e⟩ := hH'; exact ⟨a, b, c, d, e⟩)
            exact ((classGraph_adj_iff).2 hcff).reachable
        · exact hχ'.fiberClass_subset_connectedClass olsonHarrisComposition hH

end SkewRibbonPeriod
