-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/IntegerExit.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/IntegerExit.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/IntegerExit.lean (spanning ribbon head inclusions)
import SkewGluing.MainTheorems
import SkewGluing.FoldSupplied.Areas

/-!
# The divisible exit of the original comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`, `cor:integer-exit`), with `def:joint` and `lem:lower-full`.

`JLower n` is the smaller-area package of `def:joint`.  `lower_full_jlower` is `lem:lower-full` for a
rooted diagram: under the package, every member of the Schur class of a diagram of area below
`n` lies in the full fiber of each prescribed source-minimal chart.  `integer_exit` is
`cor:integer-exit`: the original source-minimal comparison cannot have `p = kq > q`.

The two inputs consumed from other sections are named binders on `integer_exit`:
`AlignedReconstruction` (`prop:aligned-reconstruction`, proved in the appendices) and
`OuterIndependentMinimality` (`lem:oim`).

Sorry-free.

**Differs from the paper's route.**  Rootedness transfer, root existence and rooted-key invariance
are consumed through the component-key and source-minimal-domination theorems of `SkewGluing`;
the reassociation of the period-`p` mark through the period-`q` chart of `E` is
`SkewGluing.MarkedInner.IsLegal.aligned`.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The smaller-area package of `def:joint`, at the connected Schur classes with a member of
area below `n`: rootedness transfer, root existence, and rooted-key invariance. -/
def JLower (n : ℕ) : Prop :=
  ∀ (P : Lambda) (F : Diagram), connectedClass P F → F.card < n →
    (HasProperChart F → ∀ G : Diagram, connectedClass P G → HasProperChart G) ∧
    ((∃ G : Diagram, connectedClass P G ∧ ¬ RotationMates F G) →
      ∃ G : Diagram, connectedClass P G ∧ HasProperChart G) ∧
    RootedKeyInvariance P

/-- A proper chart whose inner is a row or a column. -/
def HasProperLineInnerChart (F : Diagram) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf F ∧
    (IsRowDiagram χ.ω.E ∨ IsColumnDiagram χ.ω.E)

/-- **`lem:lower-full`, rooted case.**  Under `JLower n`, for a diagram `G` of area below `n`
with a prescribed source-minimal chart `χ`, every member of the Schur class of `G` lies in the
full fiber `𝓕(ω, s_A)` of `χ`. -/
theorem lower_full_jlower {n : ℕ} (hJ : JLower n) {G : Diagram} {χ : Chart} (hG : G.card < n)
    (hχ : χ.IsSourceMinimal G) {G' : Diagram} (hG' : connectedClass (cellSchur G) G') :
    G' ∈ fiberClass cellSchur χ.ω (cellSchur χ.D) := by
  have hpl := hχ.1
  have hch := hχ.2.1
  have hGc : IsConnectedSkew G := by
    obtain ⟨t, rfl⟩ := hch
    exact isConnectedSkew_translate _ (hpl.2.2.2.isConnectedSkew_compose hpl.1)
  have hcl : connectedClass (cellSchur G) G := ⟨hGc, rfl⟩
  have hroot : HasProperChart G := ⟨χ, hpl, hch⟩
  obtain ⟨htransfer, -, hRI⟩ := hJ _ G hcl hG
  have hroot' := htransfer hroot G' hG'
  obtain ⟨χ', hχ'⟩ := Chart.exists_isSourceMinimal (F := G') hroot'
  have hkey : χ.key = χ'.key := hRI G G' hcl hG' hroot hroot' χ χ' hχ hχ'
  have hreach := (component_key.2 (cellSchur G) ⟨G, hcl⟩ ⟨G', hG'⟩ hroot hroot').1
    ⟨χ, χ', hχ, hχ', hkey⟩
  exact ((source_minimal_domination (cellSchur G) ⟨G, hcl⟩ χ hχ).2 ⟨G', hG'⟩).1.mp hreach

/-- **`prop:aligned-reconstruction`** (statement; the chart on `F` is proper legal and need not be source-minimal; the construction is the appendix
`app:aligned`).  For the original comparison with `p = kq`, `k ≥ 2`, there is a connected `J₀` of
span `k + b`, `b = ⌊w/q⌋`, with `s_E = s_{J₀ ∘_η U}`. -/
def AlignedReconstruction : Prop :=
  ∀ (n : ℕ), JLower n → ∀ (F H : Diagram) (χ χ' : Chart),
    (∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G) →
    cellSchur F = cellSchur H → F.card = n → χ.IsProperLegal → χ.IsChartOf F →
    (χ.D.filter fun x => x + eCell ∈ χ.D) = ∅ → χ'.IsSourceMinimal H →
    ∀ k : ℕ, 2 ≤ k → χ.period = k * χ'.period →
    ∃ J₀ : Diagram, IsConnectedSkew J₀ ∧ span J₀ = k + χ.ω.width / χ'.period.toNat ∧
      cellSchur χ.ω.E = cellSchur (χ'.ω.compose J₀)

/-- **`lem:oim`, source-minimality clause** (changing a proper outer).  If `D ∘_ω E` is
source-minimal and `E` is not a line, then `A ∘_ω E` is source-minimal for every connected `A`
with at least two cells. -/
def OuterIndependentMinimality : Prop :=
  ∀ (χ : Chart) (F : Diagram), χ.IsSourceMinimal F → ¬ IsRowDiagram χ.ω.E →
    ¬ IsColumnDiagram χ.ω.E → ∀ A : Diagram, IsConnectedSkew A → 2 ≤ A.card →
      Chart.IsSourceMinimal ⟨A, χ.ω⟩ (χ.ω.compose A)

/-- **`cor:integer-exit`.**  In the original comparison, `p = kq` with `k ≥ 2` is impossible. -/
theorem integer_exit (hAR : AlignedReconstruction) (hOIM : OuterIndependentMinimality)
    {n : ℕ} (hJ : JLower n) {F H : Diagram} {χ χ' : Chart}
    (hline : ∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G)
    (hs : cellSchur F = cellSchur H) (hn : F.card = n)
    (hrib : (χ.D.filter fun x => x + eCell ∈ χ.D) = ∅) (hχ : χ.IsSourceMinimal F) (hχ' : χ'.IsSourceMinimal H)
    {k : ℕ} (hk : 2 ≤ k) (hp : χ.period = k * χ'.period) : False := by
  obtain ⟨J₀, hJc, hJspan, hsE⟩ := hAR n hJ F H χ χ' hline hs hn hχ.1 hχ.2.1 hrib hχ' k hk hp
  have hH : connectedClass (cellSchur F) H := by
    obtain ⟨hpl, ⟨t, ht⟩, -⟩ := hχ'
    exact ⟨ht ▸ isConnectedSkew_translate _ (hpl.2.2.2.isConnectedSkew_compose hpl.1), hs.symm⟩
  have hUnl : ¬ IsRowDiagram χ'.ω.E ∧ ¬ IsColumnDiagram χ'.ω.E := by
    constructor <;> intro h
    · exact hline H hH ⟨χ', hχ'.1, hχ'.2.1, Or.inl h⟩
    · exact hline H hH ⟨χ', hχ'.1, hχ'.2.1, Or.inr h⟩
  have hJ2 : 2 ≤ J₀.card := by
    have : 2 ≤ span J₀ := by rw [hJspan]; exact hk.trans (Nat.le_add_right _ _)
    exact this.trans (Finset.card_image_le)
  have hmin := hOIM χ' H hχ' hUnl.1 hUnl.2 J₀ hJc hJ2
  -- the class of `G = J₀ ∘_η U` contains `E`
  set η := χ'.ω with hη
  set G := η.compose J₀ with hG
  have hEc : IsConnectedSkew χ.ω.E := hχ.1.2.2.2.1.1
  have hGc : IsConnectedSkew G := hχ'.1.2.2.2.isConnectedSkew_compose hJc
  have hcardE : χ.ω.E.card < n := hn ▸ hχ.1.inner_card_lt_of_chartOf hχ.2.1
  have hcardG : G.card < n := by
    rw [card_eq_of_cellSchur_eq hEc hGc.1 hsE.symm]; exact hcardE
  have hcl : connectedClass (cellSchur G) χ.ω.E := ⟨hEc, hsE⟩
  have hfib := lower_full_jlower hJ hcardG hmin hcl
  obtain ⟨F', ⟨A, hAc, hA2, hsA, hF'⟩, t, hEt⟩ := hfib
  -- a legal period-`q` mark `η''` with `E = η''.compose A`
  obtain ⟨η'', hη''l, hη''per, hη''card, hEeq⟩ : ∃ η'' : MarkedInner, η''.IsLegal ∧
      η''.period = χ'.period ∧ 2 ≤ η''.E.card ∧ χ.ω.E = η''.compose A := by
    have hl := hχ'.1.2.2.2
    have hc2 := hχ'.1.2.2.1
    rcases hF' with rfl | rfl
    · refine ⟨η.translate t, isLegal_translate t hl, period_translate t _, ?_, ?_⟩
      · change 2 ≤ (SkewGluing.translate t η.E).card
        rw [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
        exact hc2
      · rw [hEt, compose_translate]
    · refine ⟨η.rotate.translate t, isLegal_translate t (isLegal_rotate hl), ?_, ?_, ?_⟩
      · rw [period_translate]; rfl
      · change 2 ≤ (SkewGluing.translate t (SkewGluing.rotate η.E)).card
        rw [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _),
          Chart.card_rotate]
        exact hc2
      · rw [hEt, compose_translate]
  have hqpos : 0 < χ'.period := hχ'.1.2.2.2.period_pos
  have ha : content χ.ω.v = (k : ℤ) * η''.period := by
    have : content χ.ω.v = χ.period := rfl
    rw [this, hp, hη''per]
  obtain ⟨μ, γ, hr⟩ := hη''l.aligned hAc hχ.1.2.2.2 hEeq ha
  have hDc := hχ.1.1
  have hγD := hr.connected_gamma hDc
  have hμl := hr.legal
  let χ'' : Chart := ⟨μ.compose (γ χ.D), η''⟩
  have hprop : χ''.IsProperLegal := by
    refine ⟨hμl.isConnectedSkew_compose hγD, ?_, hη''card, hη''l⟩
    refine le_trans ?_ (card_le_compose hγD.2.1)
    rw [hr.inner]; exact hA2
  have hchart : χ''.IsChartOf F := by
    obtain ⟨s, hsF⟩ := hχ.2.1
    refine ⟨s, ?_⟩
    rw [hsF]
    change SkewGluing.translate s (χ.ω.compose χ.D) = SkewGluing.translate s (η''.compose (μ.compose (γ χ.D)))
    rw [hr.compose_eq χ.D hDc]
  have hper'' : χ''.period = χ'.period := hη''per
  have hle := hχ.2.2 χ'' hprop hchart
  rw [Chart.IsProperLegal.score_eq hχ.1 hχ.2.1, Chart.IsProperLegal.score_eq hprop hchart] at hle
  have hq : 0 < χ'.period := hqpos
  have hpt : χ.period.toNat = k * χ'.period.toNat := by
    have : (χ.period.toNat : ℤ) = k * χ'.period.toNat := by
      rw [Int.toNat_of_nonneg (show 0 ≤ χ.period from hχ.1.2.2.2.period_pos.le), hp, Int.toNat_of_nonneg hq.le]
    exact_mod_cast this
  have hlt : SkewGluing.score (span F) χ''.period.toNat < SkewGluing.score (span F) χ.period.toNat := by
    rw [hper'', hpt]
    have hq1 : 1 ≤ χ'.period.toNat := by omega
    refine score_lt_of_dvd (dvd_mul_left _ _) ?_
    nlinarith
  exact absurd hle (not_le.mpr hlt)

end SkewRibbonPeriod
