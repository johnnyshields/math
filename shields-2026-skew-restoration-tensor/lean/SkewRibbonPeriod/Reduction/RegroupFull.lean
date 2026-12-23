-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/RegroupFull.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/RegroupFull.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/RegroupFull.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.RegroupAssemble
import SkewRibbonPeriod.Reduction.RegroupMixed

/-!
# `lem:regroup` in all cases

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `lem:regroup`).

`regroupStatement` proves `RegroupStatement`: for a legal mark `ω`, a connected `D₁` and a
connected row or column `V` of `B ≥ 2` cells there is a legal mark `ω_B` on `V ∘_ω E` of period
`B p` and the width of `ω` with `ω ∘ (D₁ ∘_∅ V) = ω_B ∘ D₁`.  An ordinary mark with a nonempty
copy is `regroup_isLegal_line`; the empty mark regroups to the empty mark of the composite
(`regroupMark_empty`); a mixed mark is `regroupMixed_isLegal`, with the copy identity
`regroupMixed_compose` (the reassociation `reassoc_empty` of
`shields-2026-skew-gluing.tex#lem:gluing-aligned`, case (c) by rotation).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- **`lem:regroup`, legality of the regrouped mark, mixed cases.** -/
theorem regroupMixed_isLegal {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hmix : ω.case.IsMixed) {V : Diagram} (hV : IsConnectedSkew V) :
    (regroupMarkMixed ω V).IsLegal ∧ (regroupMarkMixed ω V).W.Nonempty := by
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  rcases hmix with hc | hd
  · have hrd : ω.rotate.case = .d := by simp [MarkedInner.rotate, hc, AttachCase.rotate]
    obtain ⟨h1, h2⟩ := regroupMixed_isLegal_d hl.rotate hrd (isConnectedSkew_rotate hV)
    have e := regroupMarkMixed_rotate (ω := ω) hV.2.1
    rw [← e] at h1 h2
    have h3 := isLegal_rotate h1
    have h4 := rotate_W_nonempty h2
    rw [MarkedInner.rotate_rotate] at h3 h4
    exact ⟨h3, h4⟩
  · exact regroupMixed_isLegal_d hl hd hV

theorem emptyMarkH_rotate {V : Diagram} (hV : IsConnectedSkew V) :
    (emptyMarkH V).rotate = emptyMarkH (SkewGluing.rotate V) := by
  refine mi_ext rfl ?_ ?_ rfl
  · change SkewGluing.rotate (SkewGluing.translate _ ∅) = ∅
    simp [SkewGluing.rotate, SkewGluing.translate]
  · change vH V = vH (SkewGluing.rotate V)
    unfold vH
    rw [sw_rotate hV, ne_rotate hV]
    ext <;> simp <;> ring

theorem regroupMixed_compose_d {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hd : ω.case = .d) {V D₁ : Diagram} (hV : IsConnectedSkew V) (hD₁ : IsConnectedSkew D₁) :
    ω.compose ((emptyMarkH V).compose D₁) = (regroupMarkMixed ω V).compose D₁ := by
  have hη := (regroupMixed_isLegal hω hW (Or.inr hd) hV).1
  have ha : content (regroupMarkMixed ω V).v = (span V : ℤ) * ω.period := by
    change content ((span V : ℤ) • ω.v) = _
    rw [content_smul]; rfl
  exact (reassoc_empty hω hd hV hη rfl ha rfl hD₁).symm

/-- **`eq:regroup`, mixed cases.**  `ω ∘ (D₁ ∘_∅ V) = (regroupMarkMixed ω V) ∘ D₁`. -/
theorem regroupMixed_compose {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W.Nonempty)
    (hmix : ω.case.IsMixed) {V D₁ : Diagram} (hV : IsConnectedSkew V)
    (hD₁ : IsConnectedSkew D₁) :
    ω.compose ((emptyMarkH V).compose D₁) = (regroupMarkMixed ω V).compose D₁ := by
  rcases hmix with hc | hd
  · have hrd : ω.rotate.case = .d := by simp [MarkedInner.rotate, hc, AttachCase.rotate]
    have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
    have hr := regroupMixed_compose_d hl.rotate.1 hl.rotate.2 hrd (isConnectedSkew_rotate hV)
      (isConnectedSkew_rotate hD₁)
    rw [← regroupMarkMixed_rotate hV.2.1, ← emptyMarkH_rotate hV,
      rotate_compose hD₁.2.1, rotate_compose hD₁.2.1] at hr
    have hX : ((emptyMarkH V).compose D₁).Nonempty :=
      ((emptyMarkH_isLegal hV).isConnectedSkew_compose hD₁).2.1
    rw [rotate_compose hX] at hr
    have := congrArg SkewGluing.rotate hr
    rw [SkewGluing.rotate_rotate, SkewGluing.rotate_rotate] at this
    exact this
  · exact regroupMixed_compose_d hω hW hd hV hD₁

/-- The empty mark regroups to the empty mark of the composite. -/
theorem regroupMark_empty {ω : MarkedInner} (hω : ω.IsLegal) (hW : ω.W = ∅) {V : Diagram}
    (hV : IsConnectedSkew V) : regroupMark ω V = emptyMarkH (ω.compose V) := by
  have hem : ω.IsEmptyMark := by
    rcases hω.1.2 with he | hn
    · exact he
    · exact absurd hW hn.1.ne_empty
  obtain ⟨-, hv, hca⟩ := hem
  have hG := hω.isConnectedSkew_compose hV
  have hlat : ω.lat (vH V) = vH (ω.compose V) := by
    have h1 := sw_compose hω hV
    have h2 := ne_compose hω hV
    conv_rhs => unfold vH
    rw [h1, h2]
    unfold MarkedInner.lat MarkedInner.origin MarkedInner.ordSign
    rw [hca, hv]
    unfold vH
    ext <;> simp [content, eCell] <;> ring
  refine mi_ext rfl ?_ hlat hca
  change (ω.compose V).filter (fun x => x + ω.lat (vH V) ∈ ω.compose V) = ∅
  rw [hlat, Finset.filter_eq_empty_iff]
  intro x hx hx'
  have h1 := le_maxContent (content_mem_contents hx')
  have h2 := minContent_le (content_mem_contents hx)
  rw [content_add, content_vH hG] at h1
  have := span_eq_of_isConnectedSkew hG
  omega

/-- **`lem:regroup`.** -/
theorem regroupStatement : RegroupStatement := by
  intro ω D₁ V B hω hD₁ hV hl hVB hB
  have hspan : span V = B := by rw [← hVB]; exact (card_eq_span_of_line hl).symm
  by_cases hmix : ω.case.IsMixed
  · have hW : ω.W.Nonempty := by
      rcases hω.1.2 with he | hn
      · exfalso
        rcases hmix with h | h <;> rw [he.2.2] at h <;> cases h
      · exact hn.1
    obtain ⟨hleg, -⟩ := regroupMixed_isLegal hω hW hmix hV
    refine ⟨regroupMarkMixed ω V, hleg, rfl, ?_, ?_, regroupMixed_compose hω hW hmix hV hD₁⟩
    · change content ((span V : ℤ) • ω.v) = _
      rw [content_smul, hspan]; rfl
    · have h1 := hleg.1.span_eq
      have h2 := span_compose hV hω
      have hE : (regroupMarkMixed ω V).E = ω.compose V := rfl
      have hp : (regroupMarkMixed ω V).period = (span V : ℤ) * ω.period := by
        change content ((span V : ℤ) • ω.v) = _
        rw [content_smul]; rfl
      rw [hE, hp] at h1
      have hw : ((regroupMarkMixed ω V).width : ℤ) = ω.width := by linarith
      exact_mod_cast hw
  · rcases ω.W.eq_empty_or_nonempty with hW | hW
    · refine regroupInst_of_legal hω hmix hD₁ hV hl hVB ?_
      rw [regroupMark_empty hω hW hV]
      exact emptyMarkH_isLegal (hω.isConnectedSkew_compose hV)
    · exact regroupInst_of_legal hω hmix hD₁ hV hl hVB
        (regroup_isLegal_line hω hW hmix hV hl hVB (by omega)).1

end SkewRibbonPeriod
