/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsPackedGrid
import SkewRestorationClock.CentralSourceVacancy
import SkewRestorationClock.Exit.CellsPlacedChild

/-!
# The number of high components of a mate

The number of interior components of span at least `p` of any connected diagram with the
source's whole equals the number of cells of the source's interior.
-/

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod

/-- Schur-equal connected diagrams have equal interior Schur functions. -/
theorem cells_interior_schur_eq {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (h : cellSchur F = cellSchur H) : cellSchur (interior F) = cellSchur (interior H) := by
  have hsF : IsSkew (interior F) := CornerGluing.IsSkew.interior hF.1
  have hsH : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  rw [SkewRibbonPeriod.cellSchur_eq_corner_skew hsF, SkewRibbonPeriod.cellSchur_eq_corner_skew hsH]
  exact SkewRibbonPeriod.interiorSchur_eq_of_cellSchur_eq hF hH h

/-- The number of high interior components of `X` is the multiplicity of the inner's Schur
function in the interior Schur function of `X`. -/
theorem cells_high_count_eq_emult {η : MarkedInner} (hη : η.IsLegal) {C X : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hX : IsConnectedSkew X) (hwX : cellSchur X = cellSchur (η.compose C)) :
    (((edgeComponents (interior X)).filter (fun Y => η.period.toNat ≤ span Y)).card : ℕ∞) =
      emultiplicity (cellSchur η.E) (cellSchur (interior X)) := by
  classical
  let f := cellSchur η.E
  let A := edgeComponents (interior X)
  let high := fun Y : Diagram => η.period.toNat ≤ span Y
  have hXI : IsSkew (interior X) := CornerGluing.IsSkew.interior hX.1
  have hf : Irreducible f := irreducible_cellSchur_connected hη.1.1
  have hprod : cellSchur (interior X) = ∏ Y ∈ A, cellSchur Y := by
    rw [SkewGluing.cellSchur_eq_prod hXI]
    apply Finset.prod_congr rfl
    intro Y hY
    exact (cellSchur_of_isConnectedSkew (isConnectedSkew_component hXI hY)).symm
  have hterm (Y : Diagram) (hY : Y ∈ A) :
      emultiplicity f (cellSchur Y) = if high Y then 1 else 0 := by
    have hYc := isConnectedSkew_component hXI hY
    have hiff : high Y ↔ cellSchur Y = f :=
      pure_cell_high_whole_iff hη hC hC₂ hd hX hwX hY
    by_cases h : high Y
    · rw [ite_eq_left h, hiff.mp h]
      simpa only [pow_one, Nat.cast_one] using emultiplicity_pow_self_of_prime hf.prime 1
    · rw [ite_eq_right h]
      apply emultiplicity_eq_zero.mpr
      intro hdiv
      have hass := hf.associated_of_dvd (irreducible_cellSchur_connected hYc) hdiv
      change Associated (cellSchur η.E) (cellSchur Y) at hass
      rw [cellSchur_eq_corner hη.1.1, cellSchur_eq_corner hYc] at hass
      have he := CornerGluing.cellSchur_eq_of_associated hη.1.1.1 hYc.1 hass
      apply h (hiff.mpr ?_)
      rw [cellSchur_eq_corner hYc, show f = _ from cellSchur_eq_corner hη.1.1]
      exact he.symm
  rw [hprod, Finset.emultiplicity_prod hf.prime]
  rw [show (∑ Y ∈ A, emultiplicity f (cellSchur Y)) =
      (∑ Y ∈ A, if high Y then (1 : ℕ∞) else 0) from Finset.sum_congr rfl hterm,
    Finset.sum_boole]

/-- Every connected diagram with the source's whole has as many high interior components as the
source interior has cells. -/
theorem cells_high_count {η : MarkedInner} (hη : η.IsLegal) {C X : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hd : HasDiscreteInterior C)
    (hX : IsConnectedSkew X) (hwX : cellSchur X = cellSchur (η.compose C)) :
    ((edgeComponents (interior X)).filter (fun Y => η.period.toNat ≤ span Y)).card =
      (interior C).card := by
  have hF := hη.isConnectedSkew_compose hC
  have hI := cells_interior_schur_eq hF hX hwX.symm
  have h1 := cells_high_count_eq_emult hη hC hC₂ hd hX hwX
  have h2 := cells_high_count_eq_emult hη hC hC₂ hd hF rfl
  rw [← hI] at h1
  have := pure_cell_source_high_component_count hη hC hC₂ hd
  have e : ((edgeComponents (interior X)).filter (fun Y => η.period.toNat ≤ span Y)).card =
      ((edgeComponents (interior (η.compose C))).filter
        (fun Y => η.period.toNat ≤ span Y)).card := by
    exact_mod_cast h1.trans h2.symm
  rw [e, this]

open scoped Classical in
/-- The placed starts of a connected diagram are at most as many as its high interior
components. -/
theorem cells_starts_le {D : Diagram} (hD : IsConnectedSkew D) {p S : ℕ} (hpS : p ≤ S) :
    ((Finset.range (span D)).filter
        (fun q => PlacedPositiveComponent (chartBeta D) q (q + S))).card ≤
      ((edgeComponents (interior D)).filter (fun Y => p ≤ span Y)).card := by
  classical
  let high := (edgeComponents (interior D)).filter (fun Y => p ≤ span Y)
  let g : Diagram → ℕ := fun Y => (minContent Y - minContent D).toNat
  have hsub : (Finset.range (span D)).filter
      (fun q => PlacedPositiveComponent (chartBeta D) q (q + S)) ⊆ high.image g := by
    intro q hq
    obtain ⟨hqr, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨Y, hY, hspan, hmin⟩ := cells_placed_component hD hqp
    refine Finset.mem_image.mpr ⟨Y, Finset.mem_filter.mpr ⟨hY, by omega⟩, ?_⟩
    change (minContent Y - minContent D).toNat = q
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

open scoped Classical in
/-- The number of placed starts of `D` as a sum of the start indicators. -/
theorem cells_starts_card_eq_sum (D : Diagram) (S : ℕ) :
    ((Finset.range (span D)).filter
        (fun q => PlacedPositiveComponent (chartBeta D) q (q + S))).card =
      ∑ q ∈ Finset.range (span D), cellStart (chartBeta D) S q := by
  rw [Finset.card_filter]
  rfl

open scoped Classical in
/-- If the source and its half-turn have all `r` high children placed, the mate and its
half-turn have exactly `r` placed starts each. -/
theorem cells_mate_starts_eq {η : MarkedInner} (hη : η.IsLegal) {C F H : Diagram}
    (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hsource : cellSchur F = cellSchur (η.compose C)) (hwhole : cellSchur F = cellSchur H)
    (hFlow : (interior C).card ≤ ((Finset.range (span F)).filter
        (fun q => PlacedPositiveComponent (chartBeta F) q (q + (η.period.toNat + η.width)))).card)
    (hFrlow : (interior C).card ≤ ((Finset.range (span (rotate F))).filter
        (fun q => PlacedPositiveComponent (chartBeta (rotate F)) q
          (q + (η.period.toNat + η.width)))).card) :
    ((Finset.range (span H)).filter
        (fun q => PlacedPositiveComponent (chartBeta H) q (q + (η.period.toNat + η.width)))).card
        = (interior C).card ∧
    ((Finset.range (span (rotate H))).filter
        (fun q => PlacedPositiveComponent (chartBeta (rotate H)) q
          (q + (η.period.toNat + η.width)))).card = (interior C).card := by
  set S := η.period.toNat + η.width with hS
  have hpS : η.period.toNat ≤ S := Nat.le_add_right _ _
  have hHr := isConnectedSkew_rotate hH
  have hFr := isConnectedSkew_rotate hF
  have hwH : cellSchur H = cellSchur (η.compose C) := hwhole.symm.trans hsource
  have hwHr : cellSchur (rotate H) = cellSchur (η.compose C) :=
    (cellSchur_rotate H).trans hwH
  have hwF := hsource
  have hwFr : cellSchur (rotate F) = cellSchur (η.compose C) :=
    (cellSchur_rotate F).trans hsource
  have uH := (cells_starts_le hH hpS (S := S)).trans (cells_high_count hη hC hC₂ hdis hH hwH).le
  have uHr := (cells_starts_le hHr hpS (S := S)).trans
    (cells_high_count hη hC hC₂ hdis hHr hwHr).le
  have hspH : span H = span F := (span_eq_of_cellSchur_eq hF hH hwhole).symm
  have hsumH := cells_starts_card_eq_sum H S
  have hsumHr := cells_starts_card_eq_sum (rotate H) S
  have hsumF := cells_starts_card_eq_sum F S
  have hsumFr := cells_starts_card_eq_sum (rotate F) S
  have hmir : ∀ q ∈ Finset.range (span F),
      cellStart (chartBeta H) S q + cellStart (chartBeta (rotate H)) S q =
        cellStart (chartBeta F) S q + cellStart (chartBeta (rotate F)) S q := by
    intro q hq
    exact original_pure_cell_mirror_count hη hC hC₂ hdis hF hH hsource hwhole
      (Finset.mem_range.mp hq)
  have hsum := Finset.sum_congr rfl hmir
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  have e1 : ∑ q ∈ Finset.range (span F), cellStart (chartBeta H) S q =
      ∑ q ∈ Finset.range (span H), cellStart (chartBeta H) S q := by rw [hspH]
  have e2 : ∑ q ∈ Finset.range (span F), cellStart (chartBeta (rotate H)) S q =
      ∑ q ∈ Finset.range (span (rotate H)), cellStart (chartBeta (rotate H)) S q := by
    rw [span_rotate, hspH]
  have e4 : ∑ q ∈ Finset.range (span F), cellStart (chartBeta (rotate F)) S q =
      ∑ q ∈ Finset.range (span (rotate F)), cellStart (chartBeta (rotate F)) S q := by
    rw [span_rotate]
  have uF := (cells_starts_le hF hpS (S := S)).trans (cells_high_count hη hC hC₂ hdis hF hwF).le
  have uFr := (cells_starts_le hFr hpS (S := S)).trans
    (cells_high_count hη hC hC₂ hdis hFr hwFr).le
  omega

end SkewRestorationClock
