-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/EndpointMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/EndpointMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/EndpointMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.EndpointFrame

/-!
# The exclusion of carried mixed roots at the endpoint seams

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint cap splices and the genuine
gcd-one exit" (`app:boundary`, `ge:endpoint-splice`): "First exclude carried mixed roots before
using any ordinary common-window bound.  Since `g ≤ H/2 < N`, a carried type-(d) row word and the
actual seam give `X_S(N - g) = X_S(N) = 0`.  The shared comparison then gives `X_T(H - g) = 0`,
contrary to its terminal private row.  For carried type (c), its genuine first private column gives
`Y_S(g) = 1`, whereas the shared comparison and `Y_T(δ) = 0` give `Y_T(g + δ) = 0`."

The closed row word of a parent through a type-(d) mark is `g`-periodic (`mixed_bridge_d`), and so
is the closed column word of a parent through a type-(c) mark, read through the rotated type-(d)
chart (`closedY_periodic_c`).  `endpoint_carried_mixed` is the carried exclusion.  The crossed
mixed pair, where `T` carries the rotated mark, is `EndpointCrossedMixedExclusion`, and
`endpointMixedExclusion_of_crossed` assembles `EndpointMixedExclusion`, and `endpoint_splice_frame`
is `ge:endpoint-splice` with the frame and the carried exclusion discharged.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison SkewRibbonRecognition.Endpoints

/-- A legal mixed mark is nonempty. -/
theorem nonempty_of_mixed' {μ : MarkedInner} (hμ : μ.IsLegal) (hm : μ.case.IsMixed) :
    μ.W.Nonempty := by
  by_contra h
  have hW : μ.W = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
  have := (MarkedInner.IsLegalEmpty.isEmptyMark ⟨hμ, hW⟩).2.2
  rw [this] at hm
  rcases hm with h | h <;> cases h

/-- The closed row word of a parent through a type-(d) mark is `g`-periodic. -/
theorem closedX_periodic_d {D : Diagram} {ω : MarkedInner} (hχ : (Chart.mk D ω).IsProperLegal)
    (hcd : ω.case = .d) {F : Diagram} (hF : (Chart.mk D ω).IsChartOf F) :
    span F = span D * ω.period.toNat + ω.width ∧
      ∀ x, x + ω.period.toNat ≤ span F → closedX F (x + ω.period.toNat) = closedX F x := by
  obtain ⟨hD, hD2, -, hω⟩ := hχ
  have hW := nonempty_of_mixed' hω (Or.inr hcd)
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  obtain ⟨hN, -, hper⟩ := mixed_bridge_d hl hD hcd (two_le_span_of_two_le_card hD hD2)
  obtain ⟨v, rfl⟩ := hF
  change IsConnectedSkew D at hD
  have hPc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  change span (SkewGluing.translate v (ω.compose D)) = _ ∧
    ∀ x, x + ω.period.toNat ≤ span (SkewGluing.translate v (ω.compose D)) →
      closedX (SkewGluing.translate v (ω.compose D)) (x + ω.period.toNat) =
        closedX (SkewGluing.translate v (ω.compose D)) x
  rw [span_translate]
  refine ⟨hN, fun x hx => ?_⟩
  change x + ω.period.toNat ≤ span (ω.compose D) at hx
  rw [closedX_translate hPc v hx, closedX_translate hPc v (by omega)]
  exact hper x hx

/-- The closed column word of a parent through a type-(c) mark is `g`-periodic. -/
theorem closedY_periodic_c {D : Diagram} {ω : MarkedInner} (hχ : (Chart.mk D ω).IsProperLegal)
    (hcc : ω.case = .c) {F : Diagram} (hF : (Chart.mk D ω).IsChartOf F) (hFc : IsConnectedSkew F) :
    span F = span D * ω.period.toNat + ω.width ∧
      ∀ y, y + ω.period.toNat ≤ span F → closedY F (y + ω.period.toNat) = closedY F y := by
  have hR := hχ.rotate
  have hRF : (Chart.mk D ω).rotate.IsChartOf (SkewGluing.rotate F) := by
    obtain ⟨t, rfl⟩ := hF
    exact ⟨-t, by rw [rotate_translate_eq, SkewGluing.Chart.parent_rotate hχ]⟩
  have hcd : (Chart.mk D ω).rotate.ω.case = .d := by
    change ω.rotate.case = .d; rw [MarkedInner.rotate_case, hcc]; rfl
  obtain ⟨hN, hper⟩ := closedX_periodic_d hR hcd hRF
  change span (SkewGluing.rotate F) = span (SkewGluing.rotate D) * ω.rotate.period.toNat +
    ω.rotate.width at hN
  change ∀ x, x + ω.rotate.period.toNat ≤ span (SkewGluing.rotate F) →
    closedX (SkewGluing.rotate F) (x + ω.rotate.period.toNat) =
      closedX (SkewGluing.rotate F) x at hper
  rw [MarkedInner.period_rotate, MarkedInner.width_rotate, span_rotate, span_rotate] at hN
  rw [MarkedInner.period_rotate, span_rotate] at hper
  have hpos : 0 < span F := by have := span_pos hFc; omega
  refine ⟨hN, fun y hy => ?_⟩
  have e1 := closedX_rotate hFc hpos (y := span F - y - ω.period.toNat) (by omega)
  have e2 := closedX_rotate hFc hpos (y := span F - y) (by omega)
  have e3 := hper (span F - y - ω.period.toNat) (by omega)
  rw [show span F - y - ω.period.toNat + ω.period.toNat = span F - y by omega, e2, e1] at e3
  rw [show span F - (span F - y) = y by omega,
    show span F - (span F - y - ω.period.toNat) = y + ω.period.toNat by omega] at e3
  exact e3.symm

/-- **`ge:endpoint-splice`, the exclusion of carried mixed roots.**  A mixed lower-FULL chart of `S`
whose mate chart of `T` carries the same mark is impossible. -/
theorem endpoint_carried_mixed {L : LandingData} {n : ℕ} {χ : Chart} (ctx : EndpointLowerChart L n χ)
    (hmix : χ.ω.case.IsMixed) {A' : Diagram} (hA' : IsConnectedSkew A') (hA'2 : 2 ≤ A'.card)
    (hT : (Chart.mk A' χ.ω).IsChartOf (childT L)) : False := by
  obtain ⟨hy, hph, -, -, hχ, -⟩ := ctx
  obtain ⟨hSc, hspS, hSJ, hA_N, hB_N⟩ := childS_words L n hy hph
  obtain ⟨hTc, hspT, hTJ, hA_δ, -⟩ := childT_words L n hy hph
  obtain ⟨-, hδ0, hδv, hvr⟩ := hy.shiftNat_eq
  have hJ : IsConnectedSkew L.μ.E := L.legal.1.1
  have hNJ := span_E_nat (⟨L.legal, hy.nonempty⟩ : L.μ.IsLegalNonempty)
  have hrc := L.legal.period_toNat_cast
  set N : ℕ := span L.μ.E with hNdef
  set δN : ℕ := L.δ.toNat with hδN
  have hδc : (δN : ℤ) = L.δ := Int.toNat_of_nonneg hδ0.le
  have hNδ : δN < N := by omega
  have hχp : χ.IsProperLegal := hχ.1
  have hχT : (Chart.mk A' χ.ω).IsProperLegal := ⟨hA', hA'2, hχp.2.2.1, hχp.2.2.2⟩
  have hχS : (Chart.mk χ.D χ.ω).IsChartOf (childS L) := hχ.2.1
  set g : ℕ := χ.ω.period.toNat with hg
  have hH : span (childS L) = δN + N := by have := hspS; omega
  have hHT : span (childT L) = δN + N := by have := hspT; omega
  rcases hmix with hcc | hcd
  · -- carried type (c): the column words are `g`-periodic
    obtain ⟨hNS, perS⟩ := closedY_periodic_c (D := χ.D) hχp hcc hχS hSc
    obtain ⟨-, perT⟩ := closedY_periodic_c hχT hcc hT hTc
    have hm := two_le_span_of_two_le_card hχp.1 hχp.2.1
    have hg2 : 2 * g ≤ δN + N := by
      have h1 := Nat.mul_le_mul_right χ.ω.period.toNat hm
      have h2 : span (childS L) = span χ.D * χ.ω.period.toNat + χ.ω.width := hNS
      rw [← hg] at h1 h2
      omega
    have hgN : g < N := by omega
    have hg0 : 0 < g := by have := hχp.2.2.2.period_pos; omega
    -- `Y_S(g) = Y_S(0) = 1`
    have e1 := perS 0 (by omega)
    rw [zero_add, closedY_zero] at e1
    -- `Y_T(g + δ) = Y_S(g)`
    have e2 := (hTJ (g : ℤ) (by omega) (by omega)).1
    have e3 := (hSJ (g : ℤ) (by omega) (by omega)).1
    rw [closedY_interior (by omega) (by omega)] at e1
    -- `Y_T(δ + g) = Y_T(δ) = 0`
    have e4 := perT δN (by omega)
    have e4a : closedY (childT L) (δN + g) = wordA (childT L) ((δN + g : ℕ) : ℤ) :=
      closedY_interior (by omega) (by omega)
    have e4b : closedY (childT L) δN = wordA (childT L) (δN : ℤ) :=
      closedY_interior (by omega) (by omega)
    have e5 : ((δN + g : ℕ) : ℤ) = (g : ℤ) + L.δ := by push_cast; omega
    have e6 : wordA (childT L) (δN : ℤ) = 0 := by rw [hδc]; exact hA_δ
    rw [e4a, e4b, e5, e2, e6] at e4
    have e1' := e1
    rw [e3] at e1'
    rw [e4] at e1'
    exact absurd e1' (by norm_num)
  · -- carried type (d): the row words are `g`-periodic
    obtain ⟨hNS, perS⟩ := closedX_periodic_d hχp hcd hχS
    obtain ⟨-, perT⟩ := closedX_periodic_d hχT hcd hT
    have hm := two_le_span_of_two_le_card hχp.1 hχp.2.1
    have hg2 : 2 * g ≤ δN + N := by
      have h1 := Nat.mul_le_mul_right χ.ω.period.toNat hm
      have h2 : span (childS L) = span χ.D * χ.ω.period.toNat + χ.ω.width := hNS
      rw [← hg] at h1 h2
      omega
    have hgN : g < N := by omega
    have hg0 : 0 < g := by have := hχp.2.2.2.period_pos; omega
    -- `X_S(N - g) = X_S(N) = 0`
    have e1 := perS (N - g) (by omega)
    rw [show N - g + g = N by omega, closedX_interior (by omega) (by omega)] at e1
    have hb : wordB (childS L) (N : ℤ) = 0 := hB_N
    rw [hb, closedX_interior (by omega) (by omega)] at e1
    -- `X_T(H - g) = X_S(N - g)`
    have e2 := (hTJ ((N - g : ℕ) : ℤ) (by omega) (by omega)).2
    have e3 := (hSJ ((N - g : ℕ) : ℤ) (by omega) (by omega)).2
    -- `X_T(H) = X_T(H - g) = 1`
    have e4 := perT (δN + N - g) (by omega)
    have e4a : δN + N - g + g = span (childT L) := by omega
    have e4b : closedX (childT L) (span (childT L)) = 1 := closedX_span (by omega)
    have e4c : closedX (childT L) (δN + N - g) = wordB (childT L) ((δN + N - g : ℕ) : ℤ) :=
      closedX_interior (by omega) (by omega)
    rw [e4a, e4b, e4c] at e4
    have e5 : ((δN + N - g : ℕ) : ℤ) = ((N - g : ℕ) : ℤ) + L.δ := by omega
    rw [e5, e2, ← e3, ← e1] at e4
    exact absurd e4 (by norm_num)

/-- **`ge:endpoint-splice`, the crossed mixed pair.**  "A crossed mixed pair has a fully periodic
word on one side and two distinct returned strings on the other.  Both whole proper strings are in
the displayed ranges; the clean comparison makes each equal its opposite native bit.  One constant
string already makes that outer a line, and the earned genuine equality gives the same line mate";
and with `g ≤ δ`, "if they were crossed mixed, they would give two incompatible mixed displacements
on that same inner, forbidden by the same full gluing theorem".  A mixed lower-FULL chart of `S`
at a nonline outer has no mate chart of `T` through the rotated mark. -/
def EndpointCrossedMixedExclusion (L : LandingData) (n : ℕ) : Prop :=
  ∀ χ : Chart, EndpointLowerChart L n χ → ¬ LineOuter χ.D → χ.ω.case.IsMixed →
    ∀ A' : Diagram, IsConnectedSkew A' → 2 ≤ A'.card → cellSchur A' = cellSchur χ.D →
      (Chart.mk A' χ.ω.rotate).IsChartOf (childT L) → False

/-- **`EndpointMixedExclusion`**, from the carried exclusion and the crossed one. -/
theorem endpointMixedExclusion_of_crossed (L : LandingData) (n : ℕ)
    (hX : EndpointCrossedMixedExclusion L n) : EndpointMixedExclusion L n := by
  intro χ ctx hnl hmix
  obtain ⟨-, -, -, -, -, hT⟩ := id ctx
  obtain ⟨F', ⟨A', hA', hA'2, hQ, hF⟩, u, hu⟩ := hT
  rcases hF with rfl | rfl
  · exact endpoint_carried_mixed ctx hmix hA' hA'2 ⟨u, hu⟩
  · exact hX χ ctx hnl hmix A' hA' hA'2 hQ ⟨u, hu⟩

/-- **`ge:endpoint-splice`**, with the `00`-seam frame proved (`endpointFrameOf`) and the mixed
exclusion reduced to the crossed mixed pair. -/
theorem endpoint_splice_frame (L : LandingData) (n : ℕ) (hy : EndpointHyp L)
    (hph : EndpointSpliceStatement L n) (hJ : SkewRibbonPeriod.JointBelow n)
    (hX : EndpointCrossedMixedExclusion L n) (hLe : EndpointPeriodLe L n)
    (hDvd : EndpointPeriodDvd L n) : EndpointSpliceConclusion L :=
  endpoint_splice_steps' L n hy hph hJ (endpointMixedExclusion_of_crossed L n hX) hLe hDvd
    (endpointFrameOf L n)

end SkewRibbonRecognition
