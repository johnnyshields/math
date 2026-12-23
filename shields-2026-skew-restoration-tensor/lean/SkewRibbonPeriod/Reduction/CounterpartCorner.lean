-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/CounterpartCorner.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/CounterpartCorner.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/CounterpartCorner.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.BandComponents
import SkewRibbonPeriod.Coincident.Entry.CornerHat

/-!
# The wide side of the one-coincident comparison has a row outer

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:one-coincident-entry`): "A positive outer-interior component on the wide
side would give a prime of span at least `a g + w > g` in the whole corner.  Its outer is therefore
a ribbon.  If it had two rows, its mark prime of span `w > g` would occur in that corner.  Hence the
outer is the original `Row_M`.  The core phase balance gives `|s - t| = k g`.  For an ordinary mark,
`t > s` would make its full hat positive throughout width `w` ... That connected prime occurs in a
row-outer corner, contradicting the low bound."

* `lowCorner_of_cellSchur_eq`: a low corner passes between Schur-equal connected diagrams, since
  the corners are Schur-equal (`interiorSchur_eq_of_cellSchur_eq`) and a connected corner factor is
  the function of a corner component of its span (`exists_component_span_of_dvd`).
* `wide_outer_row`: a legal mark of width at least `g` over a proper outer with a low corner has a
  row outer.  An outer-interior component gives the child `ω ∘ C` in the corner, and a second row
  gives the mark function `s_W` there (`IsLegal.corner_transport`).
* `wide_phase_lt`: in case (a) it has `t < s` as well (`phase_lt_of_lowCorner`).
* `lineCharge_one`: the ordinary distinct counterpart of the one-coincident comparison carries
  `LineCharge`, the case-(b) counterpart read through whole antitransposition.
* `counterpart_lowCorners`, `counterpart_width_dvd`: the counterpart parent and its antitranspose
  have low corners (from `𝒫(g, u)` on the source), and `g ∣ w - u` (equal spans).
* `CounterpartLineOuterTwo`: with two coincident marks, the ordinary counterpart has a line outer
  (`lem:mark-pair`).  `coincidentCounterpartCharge_of_two` assembles `CoincidentCounterpartCharge`
  from it alone: the one-coincident counterpart is fully discharged.
* `outer_ribbon_of_lowCorner`, `counterpart_outer_ribbon`: the counterpart outer is a ribbon, its
  period being at least `g`.  `CounterpartRibbonLineTwo` is what remains: a two-coincident ribbon
  counterpart outer is a line.  `reduction_of_ribbon_line_two` is the reduction with it.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor

/-- **A connected factor of a skew function is the function of one of its components.** -/
theorem exists_component_span_of_dvd {X : Diagram} (hX : IsSkew X) {C : Diagram}
    (hC : IsConnectedSkew C) (hd : SkewGluing.cellSchur C ∣ SkewGluing.cellSchur X) :
    ∃ C' ∈ edgeComponents X, span C' = span C := by
  set B := SkewGluing.cellSchur C with hBdef
  have hBirr : Irreducible B := by
    rw [hBdef, cellSchur_eq_corner hC]
    exact CornerGluing.irreducible_cellSchur hC
  have hBp : Prime B := irreducible_iff_prime.mp hBirr
  unfold SkewGluing.cellSchur at hd
  obtain ⟨C', hC', hdC⟩ := (Prime.dvd_finsetProd_iff hBp _).mp hd
  have hCc : IsConnectedSkew C' := CornerGluing.isConnectedSkew_component hX hC'
  refine ⟨C', hC', ?_⟩
  have hsC : SkewGluing.connectedSchur C' = SkewGluing.cellSchur C' := by
    rw [SkewGluing.connectedSchur_of_isConnectedSkew hCc,
      ← SkewGluing.cellSchur_of_isConnectedSkew hCc]
  rw [hsC] at hdC
  have hCirr : Irreducible (SkewGluing.cellSchur C') := by
    rw [cellSchur_eq_corner hCc]
    exact CornerGluing.irreducible_cellSchur hCc
  have hass := hBirr.associated_of_dvd hCirr hdC
  have heq : B = SkewGluing.cellSchur C' := by
    rw [hBdef, cellSchur_eq_corner hC, cellSchur_eq_corner hCc]
    rw [hBdef, cellSchur_eq_corner hC, cellSchur_eq_corner hCc] at hass
    exact CornerGluing.cellSchur_eq_of_associated _ _ hass
  exact (span_eq_of_cellSchur_eq hC hCc heq).symm

/-- A connected factor of span at least `g` in the corner rules out a low corner. -/
theorem not_lowCorner_of_dvd {S : Diagram} (hS : IsSkew (interior S)) {C : Diagram}
    (hC : IsConnectedSkew C) {g : ℕ} (hg : g ≤ span C)
    (hd : SkewGluing.cellSchur C ∣ SkewGluing.cellSchur (interior S)) : ¬ LowCorner S g := by
  intro hlow
  obtain ⟨C', hC', hsp⟩ := exists_component_span_of_dvd hS hC hd
  have := hlow C' hC'
  omega

theorem component_dvd_cellSchur {X C : Diagram} (hX : IsSkew X) (hC : C ∈ edgeComponents X) :
    SkewGluing.cellSchur C ∣ SkewGluing.cellSchur X := by
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component hX hC
  have hsC : SkewGluing.connectedSchur C = SkewGluing.cellSchur C := by
    rw [SkewGluing.connectedSchur_of_isConnectedSkew hCc,
      ← SkewGluing.cellSchur_of_isConnectedSkew hCc]
  rw [← hsC]
  exact Finset.dvd_prod_of_mem _ hC

/-- **A low corner passes between Schur-equal connected diagrams.** -/
theorem lowCorner_of_cellSchur_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (h : SkewGluing.cellSchur F = SkewGluing.cellSchur H) {g : ℕ} (hL : LowCorner F g) :
    LowCorner H g := by
  have hsF : IsSkew (interior F) := CornerGluing.IsSkew.interior hF.1
  have hsH : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  have hI : SkewGluing.cellSchur (interior F) = SkewGluing.cellSchur (interior H) := by
    rw [cellSchur_eq_corner_skew hsF, cellSchur_eq_corner_skew hsH]
    exact interiorSchur_eq_of_cellSchur_eq hF hH h
  intro C hC
  by_contra hge
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component hsH hC
  have hd := component_dvd_cellSchur hsH hC
  rw [← hI] at hd
  exact not_lowCorner_of_dvd hsF hCc (by omega) hd hL

/-- The corner of a composite in the corner-transport form. -/
theorem corner_transport_skew {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    SkewGluing.cellSchur (interior (ω.compose D)) =
      (toCornerMark ω).transportScalar (toCornerMark_isLegal hω) D *
        (toCornerMark ω).childProduct (toCornerMark_isLegal hω) D hD.1 := by
  have hl := toCornerMark_isLegal hω
  have hF := hl.connected_compose hD
  have e : CornerGluing.diagramInterior ((toCornerMark ω).compose D) =
      interior (ω.compose D) := by
    rw [toCornerMark_compose]; rfl
  have hS : IsSkew (interior (ω.compose D)) := by rw [← e]; exact hF.1.interior
  rw [cellSchur_eq_corner_skew hS, corner_cellSchur_congr e.symm hS hF.1.interior,
    hl.corner_transport hD hcard]

/-- **The outer of a wide mark over a low corner is a row.** -/
theorem wide_outer_row {ω : MarkedInner} (h : ω.IsLegalNonempty) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) {g : ℕ} (hg : g ≤ ω.width)
    (hlow : LowCorner (ω.compose D) g) : interior D = ∅ ∧ IsRowDiagram D := by
  have hl := toCornerMark_isLegal h.1
  have hF : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  have hS : IsSkew (interior (ω.compose D)) := CornerGluing.IsSkew.interior hF.1
  have key := corner_transport_skew h.1 hD hcard
  have hwp : (ω.width : ℤ) < ω.period := h.width_lt_period
  -- no outer-interior component
  have hI : interior D = ∅ := by
    by_contra hne
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    have hsD : IsSkew (CornerGluing.diagramInterior D) := CornerGluing.IsSkew.interior hD.1
    obtain ⟨C, hC, -⟩ : ∃ C ∈ edgeComponents (CornerGluing.diagramInterior D), x ∈ C := by
      classical
      exact ⟨_, mem_edgeComponents.mpr ⟨x, hx, rfl⟩,
        Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩
    have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component hsD hC
    have hch := hl.child_dvd_cofactor hD hcard hC
    have hcc := hl.connected_compose hCc
    rw [toCornerMark_compose] at hcc
    have e1 : CornerGluing.cellSchur ((toCornerMark ω).compose C)
        (hl.connected_compose (CornerGluing.isConnectedSkew_component
          (CornerGluing.IsSkew.interior hD.1) hC)).1 =
        SkewGluing.cellSchur (ω.compose C) := by
      rw [cellSchur_eq_corner hcc]
      exact corner_cellSchur_congr (toCornerMark_compose ω C) _ _
    have e2 : CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark ω).compose D))
        (hl.connected_compose hD).1.interior = SkewGluing.cellSchur (interior (ω.compose D)) := by
      rw [cellSchur_eq_corner_skew hS]
      exact corner_cellSchur_congr (by rw [toCornerMark_compose]; rfl) _ _
    rw [e1, e2] at hch
    have hsp := span_compose hCc h.1
    have hC1 : 1 ≤ span C := by
      have := Finset.card_pos.mpr (hCc.2.1.image content); exact this
    refine not_lowCorner_of_dvd hS hcc ?_ hch hlow
    have : (g : ℤ) ≤ span (ω.compose C) := by
      rw [hsp]
      have : (1 : ℤ) ≤ span C := by exact_mod_cast hC1
      nlinarith
    exact_mod_cast this
  refine ⟨hI, ?_⟩
  -- a second row puts the mark function into the corner
  have hrows : (D.image Prod.fst).card ≤ 1 := by
    by_contra hr
    have hdI : CornerGluing.diagramInterior D = ∅ := hI
    have hexp : (D.image Prod.fst).card - 1 -
        ((CornerGluing.diagramInterior D).image Prod.fst).card ≠ 0 := by
      rw [hdI]; simp; omega
    have hA : (toCornerMark ω).normalA hl = SkewGluing.cellSchur ω.W := by
      unfold CornerGluing.MarkedInner.normalA
      have hn : Finset.Nonempty (toCornerMark ω).W := h.2
      simp only [hn, ↓reduceDIte]
      unfold CornerGluing.MarkedInner.markA
      exact (cellSchur_eq_corner_skew (hl.isSkew_mark hn)).symm
    have hdvd : SkewGluing.cellSchur ω.W ∣ SkewGluing.cellSchur (interior (ω.compose D)) := by
      rw [key, ← hA]
      unfold CornerGluing.MarkedInner.transportScalar
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self _ hexp) _) _) _) _
    have hWc : IsConnectedSkew ω.W := h.nonemptyMark.2.1
    exact not_lowCorner_of_dvd hS hWc hg hdvd hlow
  have hne : (D.image Prod.fst).Nonempty := hD.2.1.image _
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (le_antisymm hrows (Finset.card_pos.mpr hne))
  exact ⟨r, fun x hx => by
    have : x.1 ∈ D.image Prod.fst := Finset.mem_image_of_mem _ hx
    rw [hr] at this
    exact Finset.mem_singleton.mp this⟩

/-- **The phase order of a wide case-(a) mark over a low corner.** -/
theorem wide_phase_lt {ω : MarkedInner} (h : ω.IsLegalNonempty) (hc : ω.case = .a) {s t : ℤ}
    (hph : ω.IsPhases s t) {D : Diagram} (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) {g : ℕ}
    (hg : g ≤ ω.width) (hlow : LowCorner (ω.compose D) g) : t < s := by
  obtain ⟨-, hrow⟩ := wide_outer_row h hD hcard hg hlow
  obtain ⟨v, hv⟩ := exists_translate_rowCells_of_isRow hD hrow
  set m := D.card
  have hR : (CornerGluing.horizontalRow m : Diagram) = rowCells 0 (m : ℤ) := rfl
  have hRc : IsConnectedSkew (rowCells 0 (m : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hF0 : IsConnectedSkew (ω.compose (rowCells 0 (m : ℤ))) := h.1.isConnectedSkew_compose hRc
  have hF : IsConnectedSkew (ω.compose D) := h.1.isConnectedSkew_compose hD
  have e : ω.compose D = translate (ω.outerShift v) (ω.compose (rowCells 0 (m : ℤ))) := by
    rw [hv]; exact compose_translate_outer v (rowCells_nonempty (by omega)) ω
  have hlow0 : LowCorner (ω.compose (rowCells 0 (m : ℤ))) g :=
    lowCorner_of_cellSchur_eq hF hF0 (by rw [e, cellSchur_translate]) hlow
  rw [← hR] at hlow0 hF0
  exact phase_lt_of_lowCorner h hc hph hcard (CornerGluing.IsSkew.interior hF0.1) hg hlow0

theorem cellSchur_row {D : Diagram} (hD : IsConnectedSkew D) (hr : IsRowDiagram D) :
    SkewGluing.cellSchur D = hPos D.card := by
  obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hD hr
  rw [hu, cellSchur_translate, cellSchur_rowCells, SkewGluing.card_translate,
    SkewGluing.card_rowCells]
  simp [hh]

/-- **The charge of the wide counterpart.**  An ordinary distinct proper legal chart of period
`B g`, whose parent and its antitranspose have low corners, and whose absolute offset is the
excess of its width over `u`, carries `LineCharge` at `u`. -/
theorem lineCharge_one {ρ : Chart} (hρ : ρ.IsProperLegal) (ho : ρ.ω.IsOrdinary)
    (hW : ρ.ω.W.Nonempty) (hd : phaseS ρ.ω ≠ phaseT ρ.ω) {g u : ℕ}
    (hdvd : (g : ℤ) ∣ (ρ.ω.width : ℤ) - u)
    (habs : |readoutOffset ρ.ω| + (u : ℤ) = ρ.ω.width)
    (hL : LowCorner ρ.parent g) (hL' : LowCorner (antitranspose ρ.parent) g) :
    LineCharge ρ.ω ρ.D u := by
  have hl : ρ.ω.IsLegalNonempty := ⟨hρ.2.2.2, hW⟩
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  have hst : s ≠ t := by
    obtain ⟨e1, e2⟩ := phase_eq hl hph
    rw [← e1, ← e2]; exact hd
  have hcard := hρ.2.1
  -- the offset is nonzero, so the width is at least `g`
  have hθ : readoutOffset ρ.ω ≠ 0 := by
    by_cases hb : ρ.ω.case = .b
    · rw [readoutOffset_case_b hl hb (hl.isPhases_anti hph)]; omega
    · have ha : ρ.ω.case = .a := by
        unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
        cases hc : ρ.ω.case <;> simp_all
      rw [readoutOffset_case_a hl ha hph]; omega
  have hpos : 0 < |readoutOffset ρ.ω| := abs_pos.mpr hθ
  have hg : g ≤ ρ.ω.width := by
    have h1 : (g : ℤ) ∣ |readoutOffset ρ.ω| := by
      have : |readoutOffset ρ.ω| = (ρ.ω.width : ℤ) - u := by omega
      rw [this]; exact hdvd
    have h2 := Int.le_of_dvd hpos h1
    have : (g : ℤ) ≤ ρ.ω.width := by omega
    exact_mod_cast this
  by_cases hb : ρ.ω.case = .b
  · -- read through whole antitransposition
    have hla : ρ.ω.anti.IsLegalNonempty := hl.anti
    have hca : ρ.ω.anti.case = .a := by rw [anti_case, hb]; rfl
    have hpa := hl.isPhases_anti hph
    have hpar : ρ.ω.anti.compose ρ.D = antitranspose ρ.parent :=
      (antitranspose_compose ho hρ.1.2.1).symm
    rw [← hpar] at hL'
    have hga : g ≤ ρ.ω.anti.width := by rw [width_anti]; exact hg
    obtain ⟨-, hrow⟩ := wide_outer_row hla hρ.1 hcard hga hL'
    have hts := wide_phase_lt hla hca hpa hρ.1 hcard hga hL'
    have hθb := readoutOffset_case_b hl hb hpa
    refine ⟨Or.inl hrow, Or.inr ⟨?_, ?_⟩⟩
    · unfold readoutOuter; rw [if_pos hb, cellSchur_row hρ.1 hrow]
    · rw [abs_of_neg (by omega)] at habs; omega
  · have ha : ρ.ω.case = .a := by
      unfold MarkedInner.IsOrdinary AttachCase.IsMixed at ho
      cases hc : ρ.ω.case <;> simp_all
    obtain ⟨-, hrow⟩ := wide_outer_row hl hρ.1 hcard hg hL
    have hts := wide_phase_lt hl ha hph hρ.1 hcard hg hL
    have hθa := readoutOffset_case_a hl ha hph
    refine ⟨Or.inl hrow, Or.inl ⟨?_, ?_⟩⟩
    · unfold readoutOuter; rw [if_neg hb, cellSchur_row hρ.1 hrow]
    · rw [abs_of_pos (by omega)] at habs; omega

/-- **Both low corners of a counterpart.**  If `S` has `𝒫(g, u)` with `u < g` and is a transport
of `P`, Schur-equal to the parent of `ρ`, then the parent of `ρ` and its antitranspose have low
corners. -/
theorem counterpart_lowCorners {S P Q : Diagram} {ρ : Chart} {g u : ℕ} (hH : HasPHeights S g u)
    (hug : u < g) (hSP : IsTransportOf S P) (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal)
    (hρQ : ρ.IsChartOf Q) (hs : SkewGluing.cellSchur P = SkewGluing.cellSchur Q) :
    LowCorner ρ.parent g ∧ LowCorner (antitranspose ρ.parent) g := by
  have hS := hH.1
  have hSa := isConnectedSkew_antitranspose hS
  have hL1 := lowCorner_of_hasPHeights hH hug
  have hL2 := lowCorner_of_hasPHeights hH.antitranspose_of hug
  have hR := connected_of_chart_parent hρ
  have hRa := isConnectedSkew_antitranspose hR
  obtain ⟨t, hQ⟩ := hρQ
  have sQ : SkewGluing.cellSchur Q = SkewGluing.cellSchur ρ.parent := by
    rw [hQ, cellSchur_translate]
  rcases cellSchur_of_transport hSP with e | e
  · have e1 : SkewGluing.cellSchur S = SkewGluing.cellSchur ρ.parent := by rw [e, hs, sQ]
    have e2 : SkewGluing.cellSchur (antitranspose S) =
        SkewGluing.cellSchur (antitranspose ρ.parent) := by
      rw [cellSchur_antitranspose, cellSchur_antitranspose, e1]
    exact ⟨lowCorner_of_cellSchur_eq hS hR e1 hL1, lowCorner_of_cellSchur_eq hSa hRa e2 hL2⟩
  · have e1 : SkewGluing.cellSchur (antitranspose S) = SkewGluing.cellSchur ρ.parent := by
      rw [cellSchur_antitranspose, e, schurInvolution_involutive, hs, sQ]
    have e2 : SkewGluing.cellSchur S = SkewGluing.cellSchur (antitranspose ρ.parent) := by
      rw [cellSchur_antitranspose, e, hs, sQ]
    exact ⟨lowCorner_of_cellSchur_eq hSa hR e1 hL2, lowCorner_of_cellSchur_eq hS hRa e2 hL1⟩

/-- **`g` divides the width excess**: the two parents have one span, `L g + u` on the coincident
side and `|D| B g + w` on the counterpart side. -/
theorem counterpart_width_dvd {S P Q : Diagram} {χS ρ : Chart} {A B g u m j k L r : ℕ}
    (hfr : ReaderFrame S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : SkewGluing.cellSchur P = SkewGluing.cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ)) :
    (g : ℤ) ∣ (ρ.ω.width : ℤ) - u := by
  have hQc : IsConnectedSkew Q := connected_of_isChartOf hρ hρQ
  obtain ⟨t, hQ⟩ := hρQ
  have h1 : span ρ.parent = L * g + u := by
    rw [← hfr.span_eq, span_of_transport hSP, span_eq_of_cellSchur_eq hPc hQc hs, hQ,
      span_translate]
  have h2 := span_compose hρ.1 hρ.2.2.2
  change ((span ρ.parent : ℕ) : ℤ) = _ at h2
  rw [h1] at h2
  have hp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
  rw [hp] at h2
  push_cast at h2
  exact ⟨(L : ℤ) - span ρ.D * B, by linear_combination -h2⟩

/-- A distinct mark has a nonempty copy and distinct phases. -/
theorem distinct_data {η : MarkedInner} (hk : markKind η ≠ .empty) (hk' : markKind η ≠ .coincident) :
    η.W.Nonempty ∧ phaseS η ≠ phaseT η := by
  have hw : η.width ≠ 0 := by
    intro h; apply hk; unfold markKind; rw [if_pos h]
  refine ⟨?_, ?_⟩
  · rw [Finset.nonempty_iff_ne_empty]; intro h; apply hw; simp [width, span, contents, h]
  · intro h; apply hk'; unfold markKind; rw [if_neg hw, if_pos h]

/-- **The line outer of the two-coincident counterpart** (`lem:mark-pair`, "actual same-selector
line outers"; the paragraph before it, "the actual core source outer is a row and terminal
row-count comparison also makes `Core(C)` a line"): with two coincident marks, the ordinary
counterpart of the coincident source has a line outer. -/
def CounterpartLineOuterTwo : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → markKind χ.ω = .coincident →
    markKind χ'.ω = .coincident → CoincidentSource c S χS A B g u m j k L r →
      (IsTransportOf S F → χ'.period = ((B * g : ℕ) : ℤ) → χ'.ω.IsOrdinary → IsLine χ'.D) ∧
      (IsTransportOf S H → χ.period = ((B * g : ℕ) : ℤ) → χ.ω.IsOrdinary → IsLine χ.D)

/-- The charge of one counterpart, on either side. -/
theorem counterpartCharge_side {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ')
    {S P Q : Diagram} {χS ρ : Chart} {A B g u m j k L r : ℕ} (hCh : CoincidentCoreChain)
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hsrc : CoincidentSource c S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hPn : P.card = n) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : SkewGluing.cellSchur P = SkewGluing.cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ))
    (ho : ρ.ω.IsOrdinary)
    (hkind : (markKind ρ.ω ≠ .empty ∧ markKind ρ.ω ≠ .coincident) ∨
      (markKind ρ.ω = .coincident ∧ IsLine ρ.D)) :
    LineCharge ρ.ω ρ.D u := by
  have hfr := hsrc.frame
  have habs := counterpart_unsigned_charge c.joint hfr hSP hPc hPn hρ hρQ hs hper ho
  rcases hkind with ⟨k1, k2⟩ | ⟨k1, hl⟩
  · obtain ⟨hW, hd⟩ := distinct_data k1 k2
    have hH := coincident_heights hCh c hnd hcase hsrc
    obtain ⟨hL, hL'⟩ := counterpart_lowCorners hH hfr.width_lt hSP hPc hρ hρQ hs
    exact lineCharge_one hρ ho hW hd (counterpart_width_dvd hfr hSP hPc hρ hρQ hs hper) habs hL hL'
  · have h0 := readoutOffset_eq_zero_of_coincident hρ.2.2.2 ho k1
    exact lineCharge_of_unsigned hρ.1 hl habs (sign_of_offset_zero h0)

/-- **`CoincidentCounterpartCharge` from the two-coincident line outer.** -/
theorem coincidentCounterpartCharge_of_two (hL : CounterpartLineOuterTwo) :
    CoincidentCounterpartCharge := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hcase hsrc
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  have hHn : H.card = n := by
    rw [← c.area]; exact card_eq_of_cellSchur_eq hFc hHc.1 c.schur.symm
  refine ⟨fun hk hT hq ho => ?_, fun hk hT hp ho => ?_⟩
  · refine counterpartCharge_side c coincidentCoreChain hnd hcase hsrc hT hFc c.area c.minH.1
      c.minH.2.1 c.schur hq ho ?_
    rcases hcase with ⟨-, he', -, hnot, -⟩ | ⟨-, h2⟩
    · exact Or.inl ⟨he', fun h => hnot ⟨hk, h⟩⟩
    · exact Or.inr ⟨h2, (hL c S χS A B g u m j k L r hnd hk h2 hsrc).1 hT hq ho⟩
  · refine counterpartCharge_side c coincidentCoreChain hnd hcase hsrc hT hHc hHn c.minF.1
      c.minF.2.1 c.schur.symm hp ho ?_
    rcases hcase with ⟨he, -, -, hnot, -⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨he, fun h => hnot ⟨h, hk⟩⟩
    · exact Or.inr ⟨h1, (hL c S χS A B g u m j k L r hnd h1 h2 hsrc).2 hT hp ho⟩

/-- **`thm:reduction`**, with the clock reduced to the two-coincident line outer and the marked
class to its analytic half. -/
theorem reduction_of_line_outer_two (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hB : CoincidentBandClass)
    (hL : CounterpartLineOuterTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_coincident_parts_chain hAR hRC hEmp hZ1 hZ2 hF hT
    (coincidentMarkedClass_of_bandClass hB)
    (coincidentClock_of_charge (coincidentCounterpartCharge_of_two hL)) hSync c

/-- **The outer of a mark of period at least `g` over a low corner is a ribbon**: an
outer-interior component `C` puts the child `ω ∘ C`, of span at least the period, in the corner. -/
theorem outer_ribbon_of_lowCorner {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) {g : ℕ} (hg : (g : ℤ) ≤ ω.period)
    (hlow : LowCorner (ω.compose D) g) : interior D = ∅ := by
  have hl := toCornerMark_isLegal hω
  have hF : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  have hS : IsSkew (interior (ω.compose D)) := CornerGluing.IsSkew.interior hF.1
  by_contra hne
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hsD : IsSkew (CornerGluing.diagramInterior D) := CornerGluing.IsSkew.interior hD.1
  obtain ⟨C, hC, -⟩ : ∃ C ∈ edgeComponents (CornerGluing.diagramInterior D), x ∈ C := by
    classical
    exact ⟨_, mem_edgeComponents.mpr ⟨x, hx, rfl⟩,
      Finset.mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩⟩
  have hCc : IsConnectedSkew C := CornerGluing.isConnectedSkew_component hsD hC
  have hch := hl.child_dvd_cofactor hD hcard hC
  have hcc := hl.connected_compose hCc
  rw [toCornerMark_compose] at hcc
  have e1 : CornerGluing.cellSchur ((toCornerMark ω).compose C)
      (hl.connected_compose (CornerGluing.isConnectedSkew_component
        (CornerGluing.IsSkew.interior hD.1) hC)).1 =
      SkewGluing.cellSchur (ω.compose C) := by
    rw [cellSchur_eq_corner hcc]
    exact corner_cellSchur_congr (toCornerMark_compose ω C) _ _
  have e2 : CornerGluing.cellSchur (CornerGluing.diagramInterior ((toCornerMark ω).compose D))
      (hl.connected_compose hD).1.interior = SkewGluing.cellSchur (interior (ω.compose D)) := by
    rw [cellSchur_eq_corner_skew hS]
    exact corner_cellSchur_congr (by rw [toCornerMark_compose]; rfl) _ _
  rw [e1, e2] at hch
  have hsp := span_compose hCc hω
  have hC1 : (1 : ℤ) ≤ span C := by
    have := Finset.card_pos.mpr (hCc.2.1.image content); exact_mod_cast this
  refine not_lowCorner_of_dvd hS hcc ?_ hch hlow
  have : (g : ℤ) ≤ span (ω.compose C) := by
    rw [hsp]; have := Int.natCast_nonneg ω.width; nlinarith
  exact_mod_cast this

/-- **The two-coincident counterpart outer, ribbon to line** (`lem:mark-pair`, "actual
same-selector line outers"): with two coincident marks, an ordinary counterpart of the coincident
source whose outer is a ribbon has a line outer.  The ribbon clause is proved
(`outer_ribbon_of_lowCorner`); this is what remains of `CounterpartLineOuterTwo`. -/
def CounterpartRibbonLineTwo : Prop :=
  ∀ {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') (S : Diagram) (χS : Chart)
    (A B g u m j k L r : ℕ), ¬ c.q ∣ c.p → markKind χ.ω = .coincident →
    markKind χ'.ω = .coincident → CoincidentSource c S χS A B g u m j k L r →
      (IsTransportOf S F → χ'.period = ((B * g : ℕ) : ℤ) → χ'.ω.IsOrdinary →
        interior χ'.D = ∅ → IsLine χ'.D) ∧
      (IsTransportOf S H → χ.period = ((B * g : ℕ) : ℤ) → χ.ω.IsOrdinary →
        interior χ.D = ∅ → IsLine χ.D)

/-- The counterpart outer is a ribbon. -/
theorem counterpart_outer_ribbon {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') {S P Q : Diagram} {χS ρ : Chart} {A B g u m j k L r : ℕ}
    (hnd : ¬ c.q ∣ c.p) (hcase : CoincidentCase c)
    (hsrc : CoincidentSource c S χS A B g u m j k L r) (hSP : IsTransportOf S P)
    (hPc : IsConnectedSkew P) (hρ : ρ.IsProperLegal) (hρQ : ρ.IsChartOf Q)
    (hs : SkewGluing.cellSchur P = SkewGluing.cellSchur Q) (hper : ρ.period = ((B * g : ℕ) : ℤ)) :
    interior ρ.D = ∅ := by
  have hfr := hsrc.frame
  have hH := coincident_heights coincidentCoreChain c hnd hcase hsrc
  obtain ⟨hL, -⟩ := counterpart_lowCorners hH hfr.width_lt hSP hPc hρ hρQ hs
  refine outer_ribbon_of_lowCorner hρ.2.2.2 hρ.1 hρ.2.1 ?_ hL
  have hp : ρ.ω.period = ((B * g : ℕ) : ℤ) := hper
  rw [hp]; have := hfr.B_two; push_cast; nlinarith

/-- `CounterpartLineOuterTwo` from its ribbon-to-line half. -/
theorem counterpartLineOuterTwo_of (hR : CounterpartRibbonLineTwo) : CounterpartLineOuterTwo := by
  intro n F H χ χ' c S χS A B g u m j k L r hnd hk hk' hsrc
  have hcase : CoincidentCase c := Or.inr ⟨hk, hk'⟩
  have hFc : IsConnectedSkew F := connected_of_isChartOf c.minF.1 c.minF.2.1
  have hHc : IsConnectedSkew H := connected_of_isChartOf c.minH.1 c.minH.2.1
  obtain ⟨r1, r2⟩ := hR c S χS A B g u m j k L r hnd hk hk' hsrc
  exact ⟨fun hT hq ho => r1 hT hq ho
      (counterpart_outer_ribbon c hnd hcase hsrc hT hFc c.minH.1 c.minH.2.1 c.schur hq),
    fun hT hp ho => r2 hT hp ho
      (counterpart_outer_ribbon c hnd hcase hsrc hT hHc c.minF.1 c.minF.2.1 c.schur.symm hp)⟩

/-- **`thm:reduction`**, with the two-coincident counterpart reduced to its ribbon-to-line half. -/
theorem reduction_of_ribbon_line_two (hAR : AlignedReconstruction) (hRC : RibbonClassification)
    (hEmp : EmptyExit) (hZ1 : ZeroRemainderOneEmpty) (hZ2 : ZeroRemainderLines)
    (hF : OneCoincidentFrame) (hT : TwoCoincidentSplit) (hB : CoincidentBandClass)
    (hR : CounterpartRibbonLineTwo) (hSync : ClockSynchronization)
    {n : ℕ} {F H : Diagram} {χ χ' : Chart} (c : Comparison n F H χ χ') : HardDomain c :=
  reduction_of_line_outer_two hAR hRC hEmp hZ1 hZ2 hF hT hB (counterpartLineOuterTwo_of hR)
    hSync c

end SkewRibbonPeriod
