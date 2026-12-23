-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/PeriodBridge.lean (closure of the rooted-key invariance theorem the paper consumes)
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/PeriodBridge.lean (dependency closure of the cell admission)
import SkewPeriodComparison.ConditionalCoverage
import SkewAreaInduction.PeriodComparison

/-!
# Gluing charts in the period comparison

The supplied minimum and the lower package of the comparison use `GluingCore` charts.
The chart conversions preserve the literal parent and the score, and the forward conversion
respects the translation, rotation, and ordinary-gauge identifications of the component key.
-/

namespace SkewAreaInduction

open SkewGluing

private abbrev coreMark (ω : MarkedInner) : GluingCore.MarkedInner :=
  (SkewRibbonPeriod.toCornerMark ω).toGluing

private def nativeCase : GluingCore.AttachCase → AttachCase
  | .a => .a
  | .b => .b
  | .c => .c
  | .d => .d

private def nativeChart (χ : GluingCore.Chart) : Chart :=
  ⟨χ.D, ⟨χ.ω.E, χ.ω.W, χ.ω.v, nativeCase χ.ω.case⟩⟩

private abbrev coreChart (χ : Chart) : GluingCore.Chart := ⟨χ.D, coreMark χ.ω⟩

private theorem coreChart_nativeChart (χ : GluingCore.Chart) : coreChart (nativeChart χ) = χ := by
  rcases χ with ⟨D, ⟨E, W, v, ac⟩⟩
  cases ac <;> rfl

private theorem coreMark_legal_iff (ω : MarkedInner) : (coreMark ω).IsLegal ↔ ω.IsLegal := by
  refine ⟨?_, fun h => (SkewRibbonPeriod.toCornerMark_isLegal h).toGluing⟩
  rintro h
  rcases ω with ⟨E, W, v, ac⟩
  refine ⟨⟨h.1.1, ?_⟩, h.2⟩
  rcases h.1.2 with he | hn
  · left
    refine ⟨he.1, he.2.1, ?_⟩
    have hc := he.2.2
    cases ac <;> first | rfl | cases hc
  · right
    refine ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, ?_⟩
    have ha := hn.2.2.2.2.2.2
    cases ac <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;>
      first | exact ha.1 rfl | exact ha.2.1 rfl | exact ha.2.2.1 rfl | exact ha.2.2.2 rfl | cases e

private theorem coreChart_parent (χ : Chart) : (coreChart χ).parent = χ.parent :=
  ((SkewRibbonPeriod.toCornerMark χ.ω).toGluing_compose χ.D).trans
    (SkewRibbonPeriod.toCornerMark_compose χ.ω χ.D)

private theorem coreChart_proper_iff (χ : Chart) :
    (coreChart χ).IsProperLegal ↔ χ.IsProperLegal := by
  change (_ ∧ _ ∧ _ ∧ (coreMark χ.ω).IsLegal) ↔ (_ ∧ _ ∧ _ ∧ χ.ω.IsLegal)
  rw [coreMark_legal_iff]
  rfl

private theorem coreChart_chartOf_iff (χ : Chart) (F : Diagram) :
    (coreChart χ).IsChartOf F ↔ χ.IsChartOf F := by
  change (∃ t, F = translate t (coreChart χ).parent) ↔ (∃ t, F = translate t χ.parent)
  rw [coreChart_parent]

private theorem coreChart_minimal_iff (χ : Chart) (F : Diagram) :
    (coreChart χ).IsSourceMinimal F ↔ χ.IsSourceMinimal F := by
  constructor
  · rintro ⟨hl, hc, hm⟩
    refine ⟨(coreChart_proper_iff χ).mp hl, (coreChart_chartOf_iff χ F).mp hc, ?_⟩
    intro ψ hψ hψF
    exact hm (coreChart ψ) ((coreChart_proper_iff ψ).mpr hψ)
      ((coreChart_chartOf_iff ψ F).mpr hψF)
  · rintro ⟨hl, hc, hm⟩
    refine ⟨(coreChart_proper_iff χ).mpr hl, (coreChart_chartOf_iff χ F).mpr hc, ?_⟩
    intro ψ hψ hψF
    have hl' : (nativeChart ψ).IsProperLegal := (coreChart_proper_iff _).mp (by
      rwa [coreChart_nativeChart])
    have hc' : (nativeChart ψ).IsChartOf F := (coreChart_chartOf_iff _ F).mp (by
      rwa [coreChart_nativeChart])
    have hs : (coreChart χ).score ≤ (coreChart (nativeChart ψ)).score := hm _ hl' hc'
    rwa [coreChart_nativeChart] at hs

/-- A source-minimal chart gives a supplied minimum at its untranslated parent. -/
theorem suppliedMinimum_of_sourceMinimal {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) :
    SkewPeriodComparison.PositiveOrdinary.SuppliedMinimum χ.ω χ.D := by
  change (coreChart χ).IsSourceMinimal (coreChart χ).parent
  rw [coreChart_parent, coreChart_minimal_iff]
  obtain ⟨t, ht⟩ := hχ.2.1
  rw [ht] at hχ
  exact (Chart.isSourceMinimal_translate_iff χ χ.parent t).mp hχ

private theorem core_rooted_iff (F : Diagram) : GluingCore.HasProperChart F ↔ HasProperChart F := by
  constructor
  · rintro ⟨χ, hl, hc⟩
    refine ⟨nativeChart χ, (coreChart_proper_iff _).mp ?_, (coreChart_chartOf_iff _ F).mp ?_⟩
    · rwa [coreChart_nativeChart]
    · rwa [coreChart_nativeChart]
  · rintro ⟨χ, hl, hc⟩
    exact ⟨coreChart χ, (coreChart_proper_iff χ).mpr hl, (coreChart_chartOf_iff χ F).mpr hc⟩

private theorem core_schur {D : Diagram} (hD : IsConnectedSkew D) :
    cellSchur D = GluingCore.cellSchur D :=
  (SkewRibbonPeriod.cellSchur_eq_corner hD).trans (CornerGluing.cellSchur_eq_gluing D hD.1)

private theorem coreMark_rotate (ω : MarkedInner) :
    coreMark ω.rotate = (coreMark ω).rotate := by
  rcases ω with ⟨E, W, v, ac⟩
  cases ac <;> rfl

private theorem core_involution : GluingCore.schurInvolution = schurInvolution := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [GluingCore.schurInvolution_X, schurInvolution_X]
  suffices ∀ k : ℕ, GluingCore.elem k = elem k from this i
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp only [GluingCore.elem, elem]
    | succ k =>
      rw [GluingCore.elem, elem]
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j j.isLt]
      rfl

private theorem core_keyStep {x y : MarkedInner × Lambda} (h : KeyStep x y) :
    GluingCore.KeyStep (coreMark x.1, x.2) (coreMark y.1, y.2) := by
  cases h with
  | translate t ω Q => exact .translate t (coreMark ω) Q
  | rotate ω Q =>
    change GluingCore.KeyStep (coreMark ω, Q) (coreMark ω.rotate, Q)
    rw [coreMark_rotate]
    exact .rotate (coreMark ω) Q
  | @gauge ωa ωb Q hE ha hb hv hla hlb =>
    have ha' : (coreMark ωa).case = .a := by
      simp only [coreMark, SkewRibbonPeriod.toCornerMark, CornerGluing.MarkedInner.toGluing,
        ha, SkewRibbonPeriod.toCornerCase, CornerGluing.AttachCase.toGluing]
    have hb' : (coreMark ωb).case = .b := by
      simp only [coreMark, SkewRibbonPeriod.toCornerMark, CornerGluing.MarkedInner.toGluing,
        hb, SkewRibbonPeriod.toCornerCase, CornerGluing.AttachCase.toGluing]
    change GluingCore.KeyStep (coreMark ωa, Q) (coreMark ωb, schurInvolution Q)
    rw [← core_involution]
    exact .gauge Q hE ha' hb' hv ((coreMark_legal_iff ωa).mpr hla)
      ((coreMark_legal_iff ωb).mpr hlb)

private def coreKey : Key → GluingCore.Key :=
  Quot.lift (fun x : MarkedInner × Lambda => Quot.mk GluingCore.KeyStep (coreMark x.1, x.2))
    fun _ _ h => Quot.sound (core_keyStep h)

private theorem coreKey_chart (χ : Chart) (hχ : χ.IsProperLegal) :
    coreKey χ.key = (coreChart χ).key := by
  change Quot.mk GluingCore.KeyStep (coreMark χ.ω, cellSchur χ.D) =
    Quot.mk GluingCore.KeyStep (coreMark χ.ω, GluingCore.cellSchur χ.D)
  rw [core_schur hχ.1]

/-- The lower joint package supplies restoration and rooted-key invariance in `GluingCore`. -/
theorem lowerLanding_of_jointPackage {n : ℕ} (hJ : JointPackage n) :
    SkewPeriodComparison.EmptySourceMixed.LowerLanding (n + 1) := by
  intro E hE hArea
  have hEq {F : Diagram} (hF : GluingCore.connectedClass (GluingCore.cellSchur E) F) :
      cellSchur F = cellSchur E :=
    (core_schur hF.1).trans (hF.2.trans (core_schur hE).symm)
  have hSize {F : Diagram} (hF : GluingCore.connectedClass (GluingCore.cellSchur E) F) :
      F.card ≤ n := by
    rw [card_eq_of_cellSchur_eq hF.1 hE (hEq hF)]
    exact Nat.lt_succ_iff.mp hArea
  have hR := ((terminalRigidityLE_iff n).mp hJ.1).1
  constructor
  · rintro ⟨F, hF, hFr⟩ G hG
    exact (core_rooted_iff G).mpr
      (hR F G hF.1 hG.1 ((hEq hF).trans (hEq hG).symm) (hSize hF) ((core_rooted_iff F).mp hFr))
  · intro F G hF hG hFr hGr χ ψ hχ hψ
    have hχ' : (nativeChart χ).IsSourceMinimal F := (coreChart_minimal_iff _ F).mp (by
      rwa [coreChart_nativeChart])
    have hψ' : (nativeChart ψ).IsSourceMinimal G := (coreChart_minimal_iff _ G).mp (by
      rwa [coreChart_nativeChart])
    have hk := hJ.2 F G hF.1 hG.1 ((hEq hF).trans (hEq hG).symm) (hSize hF)
      ((core_rooted_iff F).mp hFr) ((core_rooted_iff G).mp hGr) _ _ hχ' hψ'
    simpa only [coreKey_chart _ hχ'.1, coreKey_chart _ hψ'.1, coreChart_nativeChart] using
      congrArg coreKey hk

/-- The conversion preserves the inner cells, so it preserves nonline inners. -/
theorem core_nonline {ω : MarkedInner} (h : ¬ LineInner ω) :
    ¬ GluingCore.LineInner (SkewRibbonPeriod.toCornerMark ω).toGluing := h

end SkewAreaInduction
