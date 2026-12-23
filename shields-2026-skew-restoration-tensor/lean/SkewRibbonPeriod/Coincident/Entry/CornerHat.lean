-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/CornerHat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/CornerHat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/CornerHat.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.CornerBridge
import SkewRibbonPeriod.Coincident.Entry.Defs
import SkewRibbonPeriod.Coincident.Hat.Main
import SkewRibbonPeriod.Coincident.Entry.HatPhase
import CornerGluing.RowNormalization
import CornerGluing.SchurAssociates

/-!
# The hat prime occurs in the corner of a row composition

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "That connected prime occurs in a row-outer
corner, contradicting the low bound", through `eq:exact-corner-transport`.

For a legal mark with nonempty copy and a row outer of `m ≥ 2` cells, the corner `S^-` of
`S = Row_m ∘_ω E` has the function `Θ C^m B^{m-1}`, with `B = s_{Ŵ}` the function of the full hat.
If the full hat is connected with span at least `g`, `B` is irreducible and divides the product of
the functions of the components of `S^-`, so some component of `S^-` has the span of the hat
(`exists_corner_component_span`) and the corner is not low (`not_lowCorner_of_hat`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing

theorem corner_cellSchur_congr {D D' : Diagram} (e : D = D') (hD : IsSkew D) (hD' : IsSkew D') :
    CornerGluing.cellSchur D hD = CornerGluing.cellSchur D' hD' := by
  subst e; rfl

/-- On every skew diagram the two skew Schur functions agree. -/
theorem cellSchur_eq_corner_skew {D : Diagram} (hD : IsSkew D) :
    SkewGluing.cellSchur D = CornerGluing.cellSchur D hD := by
  unfold SkewGluing.cellSchur CornerGluing.cellSchur
  rw [← Finset.prod_attach (SkewGluing.edgeComponents D)]
  apply Finset.prod_congr rfl
  intro C _
  have hC : IsConnectedSkew C.1 := CornerGluing.isConnectedSkew_component hD C.2
  rw [SkewGluing.connectedSchur_of_isConnectedSkew hC,
    ← SkewGluing.cellSchur_of_isConnectedSkew hC, cellSchur_eq_corner hC,
    CornerGluing.cellSchur_eq_connected hC]

open SkewGluing.MarkedInner in
/-- The function `B` of the full hat divides the function of the corner of a row composition,
to the power `m - 1`. -/
theorem hat_pow_dvd_corner {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hf : Coincident.Hat.FullSpanHat ω) {m : ℕ} (hm : 1 ≤ m)
    (hS : IsSkew (interior (ω.compose (CornerGluing.horizontalRow m)))) :
    SkewGluing.cellSchur (hatMarkWindow ω) ^ (m - 1) ∣
      SkewGluing.cellSchur (interior (ω.compose (CornerGluing.horizontalRow m))) := by
  have hl := toCornerMark_isLegal h.1
  have key := hl.interiorSchur_compose_row_normalization hm
  have e : CornerGluing.diagramInterior ((toCornerMark ω).compose (CornerGluing.horizontalRow m)) =
      interior (ω.compose (CornerGluing.horizontalRow m)) := by
    rw [toCornerMark_compose]; rfl
  rw [cellSchur_eq_corner_skew hS, corner_cellSchur_congr e.symm hS
    (hl.isConnectedSkew_compose_horizontalRow_all hm).1.interior, key]
  have hB : (toCornerMark ω).normalB hl = SkewGluing.cellSchur (hatMarkWindow ω) := by
    unfold CornerGluing.MarkedInner.normalB
    have hn : Finset.Nonempty (toCornerMark ω).W := h.2
    simp only [hn, ↓reduceDIte]
    unfold CornerGluing.MarkedInner.hatMarkB
    rw [cellSchur_eq_corner_skew hf.1.1]
    rfl
  rw [hB]
  exact dvd_mul_left _ _

open SkewGluing.MarkedInner in
/-- **The hat prime occurs in the corner.**  Some component of the corner of a row composition
has the span of the full hat. -/
theorem exists_corner_component_span {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hf : Coincident.Hat.FullSpanHat ω) {m : ℕ} (hm : 2 ≤ m)
    (hS : IsSkew (interior (ω.compose (CornerGluing.horizontalRow m)))) :
    ∃ C ∈ edgeComponents (interior (ω.compose (CornerGluing.horizontalRow m))),
      span C = ω.width := by
  have hdvd := hat_pow_dvd_corner h hf (by omega : 1 ≤ m) hS
  set B := SkewGluing.cellSchur (hatMarkWindow ω) with hBdef
  have hBirr : Irreducible B := by
    rw [hBdef, cellSchur_eq_corner hf.1]
    exact CornerGluing.irreducible_cellSchur hf.1
  have hBp : Prime B := irreducible_iff_prime.mp hBirr
  have hB1 : B ∣ SkewGluing.cellSchur (interior (ω.compose (CornerGluing.horizontalRow m))) :=
    (dvd_pow_self B (by omega : m - 1 ≠ 0)).trans hdvd
  unfold SkewGluing.cellSchur at hB1
  obtain ⟨C, hC, hdC⟩ := (Prime.dvd_finsetProd_iff hBp _).mp hB1
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component hS hC
  refine ⟨C, hC, ?_⟩
  have hsC : SkewGluing.connectedSchur C = SkewGluing.cellSchur C := by
    rw [SkewGluing.connectedSchur_of_isConnectedSkew hCc,
      ← SkewGluing.cellSchur_of_isConnectedSkew hCc]
  rw [hsC] at hdC
  have hCirr : Irreducible (SkewGluing.cellSchur C) := by
    rw [cellSchur_eq_corner hCc]
    exact CornerGluing.irreducible_cellSchur hCc
  have hass := hBirr.associated_of_dvd hCirr hdC
  have heq : B = SkewGluing.cellSchur C := by
    rw [hBdef, cellSchur_eq_corner hf.1, cellSchur_eq_corner hCc]
    rw [hBdef, cellSchur_eq_corner hf.1, cellSchur_eq_corner hCc] at hass
    exact CornerGluing.cellSchur_eq_of_associated _ _ hass
  have := span_eq_of_cellSchur_eq hf.1 hCc heq
  rw [← this]
  exact hf.2

/-- A row composition whose full hat is connected with span at least `g` has no low corner. -/
theorem not_lowCorner_of_hat {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hf : Coincident.Hat.FullSpanHat ω) {m g : ℕ} (hm : 2 ≤ m)
    (hS : IsSkew (interior (ω.compose (CornerGluing.horizontalRow m)))) (hg : g ≤ ω.width) :
    ¬ LowCorner (ω.compose (CornerGluing.horizontalRow m)) g := by
  intro hlow
  obtain ⟨C, hC, hsp⟩ := exists_corner_component_span h hf hm hS
  have := hlow C hC
  omega

/-- **The wide-side phase order of `lem:one-coincident-entry`.**  A legal case-(a) mark of width
at least `g` on a row outer of `m ≥ 2` cells with a low corner has `t < s`: otherwise its full hat
is a connected prime of span at least `g` in the corner. -/
theorem phase_lt_of_lowCorner {ω : MarkedInner} {s t : ℤ} (h : ω.IsLegalNonempty)
    (hc : ω.case = .a) (hp : ω.IsPhases s t) {m g : ℕ} (hm : 2 ≤ m)
    (hS : IsSkew (interior (ω.compose (CornerGluing.horizontalRow m)))) (hg : g ≤ ω.width)
    (hlow : LowCorner (ω.compose (CornerGluing.horizontalRow m)) g) : t < s := by
  by_contra hcon
  exact not_lowCorner_of_hat h (Coincident.Hat.fullSpanHat_of_phase_le h hc hp (by omega)) hm hS
    hg hlow

end SkewRibbonPeriod
