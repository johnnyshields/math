-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamOrient.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamOrient.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamOrient.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamRibbon
import SkewRibbonPeriod.Reduction.FreshDescent.Transfer
import SkewRibbonPeriod.Reduction.FreshDescent.FreshDivides
import SkewRibbonPeriod.Reduction.RibbonClassification
import SkewRibbonPeriod.Reduction.RibbonMixed

/-!
# The orientation of the seam natives

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`): "Choose a fresh minimum in the actual seam class …
Thus we have not assumed that a line minimum divides every period.  Opposite orientations cannot
occur."

`coprime_charts_axis`: two Schur-equal ribbons carrying proper charts of coprime periods have line
inners in one orientation.  Take a source-minimal chart `ψ` of the first.

* If `ψ` has a nonline inner, its period divides every proper period at its source
  (`shields-2026-skew-gluing.tex#cor:least-root-period`).  Its full transport by the ribbon
  classification has the same period and a nonline inner, so the period also divides every proper
  period at the second ribbon.  It cannot divide both displayed coprime periods.
* A line `ψ` either is coprime to the first period, and same-parent coprime gluing makes the first
  inner a line, or divides it; then it is coprime to the second period, and the unconditional line
  transport of `ψ` makes the second inner a line.
* A line inner on one side transports to the other, and coprime gluing there gives one
  orientation.

`seam_axis` applies it to the seam ribbons `D ∘_∅ A_0` and `C ∘_∅ B_0`.

**Differs from the paper's route.**  No prime-period line factor is taken: a line minimum is
compared with each displayed period directly, and the one it is coprime to is the side where
coprime gluing is applied.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- A source-minimal period divides, or is coprime to, every proper period at its source. -/
theorem fresh_dvd_or_coprime {F : Diagram} {ψ χ : Chart} (hψ : ψ.IsSourceMinimal F)
    (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F) :
    ψ.period.toNat ∣ χ.period.toNat ∨ Nat.Coprime ψ.period.toNat χ.period.toNat := by
  obtain ⟨hψp, hψF, hmin⟩ := hψ
  have hψ0 := period_toNat_pos hψp
  have sψ := Chart.IsProperLegal.score_eq hψp hψF
  have sχ := Chart.IsProperLegal.score_eq hχ hF
  have hle : SkewGluing.score (span F) ψ.period.toNat ≤
      SkewGluing.score (span F) χ.period.toNat := by
    rw [← sψ, ← sχ]; exact hmin χ hχ hF
  by_contra hc
  push Not at hc
  obtain ⟨hnd, hnc⟩ := hc
  by_cases hdiv : χ.period.toNat ∣ ψ.period.toNat
  · have hlt : χ.period.toNat < ψ.period.toNat := by
      refine lt_of_le_of_ne (Nat.le_of_dvd hψ0 hdiv) ?_
      intro h; exact hnd (h ▸ dvd_refl _)
    exact absurd (score_lt_of_dvd hdiv hlt) (not_lt.mpr hle)
  · have hg : 1 < Nat.gcd ψ.period.toNat χ.period.toNat := by
      have : 0 < Nat.gcd ψ.period.toNat χ.period.toNat := Nat.gcd_pos_of_pos_left _ hψ0
      omega
    obtain ⟨γ, hγp, hγF, hγper⟩ := (local_gluing hψp hχ hψF hF).2.2.1 hnd hdiv hg
    have hγ := hmin γ hγp hγF
    have sγ := Chart.IsProperLegal.score_eq hγp hγF
    have hγn : γ.period.toNat = Nat.gcd ψ.period.toNat χ.period.toNat := by
      rw [hγper]; simp
    rw [sψ, sγ, hγn] at hγ
    exact absurd (score_gcd_lt_left hψ0 hnd) (not_lt.mpr hγ)

theorem int_gcd_eq_one {χ₁ χ₂ : Chart} (h₁ : χ₁.IsProperLegal) (h₂ : χ₂.IsProperLegal)
    (h : Nat.Coprime χ₁.period.toNat χ₂.period.toNat) : Int.gcd χ₁.period χ₂.period = 1 := by
  have p1 : 0 < χ₁.period := h₁.2.2.2.period_pos
  have p2 : 0 < χ₂.period := h₂.2.2.2.period_pos
  have e1 : χ₁.period.natAbs = χ₁.period.toNat := by omega
  have e2 : χ₂.period.natAbs = χ₂.period.toNat := by omega
  unfold Int.gcd; rw [e1, e2]; exact h

/-- Two inners in one orientation. -/
def SameAxis (X Y : Diagram) : Prop :=
  (IsRowDiagram X ∧ IsRowDiagram Y) ∨ (IsColumnDiagram X ∧ IsColumnDiagram Y)

theorem SameAxis.symm {X Y : Diagram} (h : SameAxis X Y) : SameAxis Y X := by
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl ⟨b, a⟩
  · exact Or.inr ⟨b, a⟩

theorem SameAxis.lineInner_left {X Y : Diagram} (h : SameAxis X Y) :
    IsRowDiagram X ∨ IsColumnDiagram X := by
  rcases h with ⟨a, -⟩ | ⟨a, -⟩
  · exact Or.inl a
  · exact Or.inr a

/-- **Same-parent coprime gluing.** -/
theorem sameAxis_of_coprime {F : Diagram} {χ₁ χ₂ : Chart} (h₁ : χ₁.IsProperLegal)
    (h₂ : χ₂.IsProperLegal) (c₁ : χ₁.IsChartOf F) (c₂ : χ₂.IsChartOf F)
    (hcop : Nat.Coprime χ₁.period.toNat χ₂.period.toNat) : SameAxis χ₁.ω.E χ₂.ω.E :=
  ((local_gluing h₁ h₂ c₁ c₂).2.2.2 (int_gcd_eq_one h₁ h₂ hcop)).2.2

theorem cellSchur_eq_parent {χ : Chart} {F : Diagram} (c : χ.IsChartOf F) :
    cellSchur F = cellSchur χ.parent := by
  obtain ⟨t, rfl⟩ := c; exact cellSchur_translate _ _

/-- **A line inner transports and glues across.**  If `χ₁` has a line inner, `χ₂` is a chart of a
Schur mate, and the periods are coprime, the two inners have one orientation. -/
theorem sameAxis_of_line {F₁ F₂ : Diagram} (hF₂ : IsSkew F₂)
    (hs : cellSchur F₁ = cellSchur F₂) {χ₁ χ₂ : Chart} (h₁ : χ₁.IsProperLegal)
    (h₂ : χ₂.IsProperLegal) (c₁ : χ₁.IsChartOf F₁) (c₂ : χ₂.IsChartOf F₂)
    (hl : LineInner χ₁.ω) (hcop : Nat.Coprime χ₁.period.toNat χ₂.period.toNat) :
    SameAxis χ₁.ω.E χ₂.ω.E := by
  obtain ⟨χ', h', hω, -, c'⟩ := h₁.exists_chart_of_line hl hF₂
    (by rw [← hs, cellSchur_eq_parent c₁])
  have hp : χ'.period = χ₁.period := by unfold Chart.period; rw [hω]
  have := sameAxis_of_coprime h' h₂ c' c₂ (by rw [hp]; exact hcop)
  rwa [hω] at this

theorem lineInner_rotate_iff {ω : MarkedInner} : LineInner ω.rotate ↔ LineInner ω := by
  have key : ∀ ω : MarkedInner, LineInner ω → LineInner ω.rotate := by
    intro ω h
    rcases h with h | h
    · exact Or.inl (isRowDiagram_rotate h)
    · refine Or.inr ?_
      obtain ⟨c, hc⟩ := h
      refine ⟨-c, fun x hx => ?_⟩
      have := hc _ (mem_rotate.mp hx)
      simp only [Prod.snd_neg] at this
      omega
  refine ⟨fun h => ?_, key ω⟩
  have := key _ h
  rwa [MarkedInner.rotate_rotate] at this

/-- **Coprime charts on Schur-equal ribbons have line inners in one orientation.** -/
theorem coprime_charts_axis (hRC : RibbonClassification) {F₁ F₂ : Diagram}
    (hF₁ : IsConnectedSkew F₁) (hI₁ : interior F₁ = ∅) (hF₂ : IsConnectedSkew F₂)
    (hs : cellSchur F₁ = cellSchur F₂) {χ₁ χ₂ : Chart} (h₁ : χ₁.IsProperLegal)
    (h₂ : χ₂.IsProperLegal) (c₁ : χ₁.IsChartOf F₁) (c₂ : χ₂.IsChartOf F₂)
    (hcop : Nat.Coprime χ₁.period.toNat χ₂.period.toNat) : SameAxis χ₁.ω.E χ₂.ω.E := by
  obtain ⟨ψ, hψ⟩ := Chart.exists_isSourceMinimal (F := F₁) ⟨χ₁, h₁, c₁⟩
  have hψ2 : 2 ≤ ψ.period := period_ge_two hψ.1
  by_cases hL : LineInner ψ.ω
  · rcases fresh_dvd_or_coprime hψ h₁ c₁ with hd | hc
    · -- `ψ` divides the first period, so it is coprime to the second
      have hc2 : Nat.Coprime ψ.period.toNat χ₂.period.toNat :=
        Nat.Coprime.coprime_dvd_left hd hcop
      have hax := sameAxis_of_line hF₂.1 hs hψ.1 h₂ hψ.2.1 c₂ hL hc2
      exact (sameAxis_of_line hF₁.1 hs.symm h₂ h₁ c₂ c₁ hax.symm.lineInner_left
        hcop.symm).symm
    · have hax := sameAxis_of_coprime hψ.1 h₁ hψ.2.1 c₁ hc
      exact sameAxis_of_line hF₂.1 hs h₁ h₂ c₁ c₂ hax.symm.lineInner_left hcop
  · exfalso
    have hFF : FullFiberClass F₁ := by
      intro ρ hρ G
      refine ⟨fun hG => hRC F₁ hF₁ hI₁ ρ hρ G hG, fun hG => ?_⟩
      exact hρ.fiberClass_subset_connectedClass olsonHarrisComposition hG
    obtain ⟨ψ', -, hψ', hper, -, hω, -⟩ :=
      fresh_transport hFF hψ hF₂ hs.symm ⟨χ₂, h₂, c₂⟩
    have hL' : ¬ LineInner ψ'.ω := by
      rcases hω with h | h
      · rw [h]; exact hL
      · rw [h, lineInner_rotate_iff]; exact hL
    have d1 := hψ.period_dvd hL h₁ c₁
    have d2 := hψ'.period_dvd hL' h₂ c₂
    rw [hper] at d2
    have p1 : 0 < χ₁.period := h₁.2.2.2.period_pos
    have p2 : 0 < χ₂.period := h₂.2.2.2.period_pos
    have p0 : 0 < ψ.period := by omega
    have e1 : ψ.period.toNat ∣ χ₁.period.toNat := (dvd_iff_toNat p0 p1).1 d1
    have e2 : ψ.period.toNat ∣ χ₂.period.toNat := (dvd_iff_toNat p0 p2).1 d2
    have := Nat.eq_one_of_dvd_coprimes hcop e1 e2
    omega

end SkewRibbonPeriod
