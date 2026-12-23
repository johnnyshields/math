/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCornerDescent.FullWindowProper
import SkewGluing.Decoder.Heights
import SkewRibbonPeriod.OuterIndependent
import SkewRibbonPeriod.Reduction.IntegerExit

/-!
# The square-cap full-window boundary

Supports `prop:discrete-strict` and `tab:discrete-strict` in the classification manuscript.
The complete end bands are the input from `prop:empty-parent-entry`. The private singleton
and the upper ordinary attachment are transported as cells in the last empty copy. The
resulting proper root of the candidate inner lifts through the candidate chart.
-/

namespace SkewAreaInduction

open SkewGluing SkewGluing.MarkedInner SkewCornerDescent
open CornerGluing (diagramInterior isConnectedSkew_horizontalRow)

private theorem singleton_of_translated_diagonal {D E : Diagram} {k : ℤ} {a : ℤ × ℤ}
    (hk : k ∈ contents D)
    (hs : diagLo E (k + content a) = diagHi E (k + content a))
    (hmem : ∀ x ∈ D, content x = k → x + a ∈ E) : diagLo D k = diagHi D k := by
  let x : ℤ × ℤ := (diagLo D k, diagLo D k + k)
  let y : ℤ × ℤ := (diagHi D k, diagHi D k + k)
  have hx : content x = k := content_mk_add _ _
  have hy : content y = k := content_mk_add _ _
  have he : x + a = y + a := eq_of_singleton_diag hs
    (hmem x (diagLo_mem hk) hx) (hmem y (diagHi_mem hk) hy)
    (by rw [content_add, hx]) (by rw [content_add, hy])
  exact congrArg Prod.fst (add_right_cancel he)

/-- The upper attachment of a complete ordinary mark crosses its private upper cut. -/
private theorem ordinary_upper_edge {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (hord : ω.case = .a ∨ ω.case = .b)
    (hWplus : ω.upper = ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x)) :
    ∃ x ∈ ω.E, ∃ y ∈ ω.upper, content x = minContent ω.E + ω.period - 1 ∧
      content y = minContent ω.E + ω.period ∧ CellAdj x y := by
  have ha := hω.nonemptyMark.2.2.2.2.2.2
  obtain ⟨x, hx, y, hy, hc, hj⟩ :
      ∃ x ∈ ω.middle, ∃ y ∈ ω.upper, content y = content x + 1 ∧ CellAdj x y := by
    rcases hord with h | h
    · obtain ⟨x, hx, -, hy⟩ := (ha.1 h).2
      refine ⟨x, hx, (x.1, x.2 + 1), hy, ?_, ?_⟩
      · simp only [content]; ring
      · rw [cellAdj_iff]
        exact Or.inl ⟨rfl, Or.inr rfl⟩
    · obtain ⟨x, hx, -, hy⟩ := (ha.2.1 h).2
      refine ⟨x, hx, (x.1 - 1, x.2), hy, ?_, ?_⟩
      · simp only [content]; ring
      · rw [cellAdj_iff]
        exact Or.inr ⟨rfl, Or.inl (by change x.1 = x.1 - 1 + 1; omega)⟩
  obtain ⟨hxE, -, hxU⟩ := MarkedInner.mem_middle.mp hx
  have hx' : content x < minContent ω.E + ω.period := by
    by_contra hn
    apply hxU
    rw [hWplus, Finset.mem_filter]
    exact ⟨hxE, by omega⟩
  have hy' : minContent ω.E + ω.period ≤ content y := by
    have h := hy
    rw [hWplus, Finset.mem_filter] at h
    exact h.2
  exact ⟨x, hxE, y, hy, by omega, by omega, hj⟩

/-- Pull the complete end marks back to the extreme empty copies of a normalized inner.
The displacement subtracts the difference of their actual origins; both private singletons
and the upper attachment are pulled back to the corresponding diagonals of that inner. -/
theorem landed_fullWindow_boundary {ω μ : MarkedInner} {R : Diagram} {t : ℤ × ℤ}
    (hω : ω.IsLegalNonempty) (hord : ω.case = .a ∨ ω.case = .b)
    (hμ : μ.IsLegalEmpty) (hR : IsConnectedSkew R)
    (hland : ω.E = translate t (μ.compose R)) (hzero : minContent μ.E = 0)
    {b : ℕ} (hb : 2 ≤ b) {d : ℤ} (hd : 0 < d)
    (hq : μ.period = (b : ℤ) * d) (hw : ω.widthZ = μ.period - d)
    (hW : ω.W = ω.E.filter (fun x => content x < minContent ω.E + ω.widthZ))
    (hWplus : ω.upper = ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x)) :
    let a := t + μ.origin R (sw R)
    let z := t + μ.origin R (ne R)
    let τ := ω.v + a - z
    content τ = d ∧
      upperFullWindow μ.E b d = translate τ (lowerFullWindow μ.E b d) ∧
      diagLo μ.E ω.widthZ = diagHi μ.E ω.widthZ ∧
      diagLo μ.E (d - 1) = diagHi μ.E (d - 1) ∧
      CellAdj (ne (firstContentBand μ.E d)) (sw (firstContentBand μ.E d) + τ) := by
  intro a z τ
  have hU := hμ.1.1.1
  have hEc := hμ.isConnectedSkew_compose hR
  have hbz : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hq2 : d + d ≤ μ.period := by
    rw [hq]
    simpa only [two_mul] using mul_le_mul_of_nonneg_right hbz hd.le
  have hmaxU : maxContent μ.E = μ.period - 1 := by
    have hs := (span_eq_of_isConnectedSkew hU).symm.trans hμ.span_eq
    omega
  have hUmem (k : ℤ) (hk₀ : 0 ≤ k) (hk₁ : k < μ.period) : k ∈ contents μ.E := by
    rw [(isConnectedSkew_iff_diagonal.mp hU).mem_contents_iff, hzero, hmaxU]
    exact ⟨hk₀, by omega⟩
  have ha : content a = content t + minContent R * μ.period := by
    dsimp only [a]
    rw [content_add, content_origin, content_sw hR.2.1]
  have hz : content z = content t + maxContent R * μ.period := by
    dsimp only [z]
    rw [content_add, content_origin, content_ne hR.2.1]
  have hmin : minContent ω.E = content a := by
    rw [hland, minContent_translate hEc.2.1, hμ.1.minContent_compose hR, hzero, ha]
    omega
  have hmax : maxContent ω.E = content z + μ.period - 1 := by
    have hwμ : (μ.width : ℤ) = 0 := hμ.width_zero
    rw [hland, maxContent_translate hEc.2.1, hμ.1.maxContent_compose hR, hzero, hwμ, hz]
    omega
  have hspan := (span_eq_of_isConnectedSkew hω.isConnectedSkew_E).symm.trans hω.span_eq
  have hzc : content z = content a + ω.period - d := by omega
  have hτ : content τ = d := by
    change content (ω.v + a - z) = d
    rw [content_sub, content_add, show content ω.v = ω.period from rfl]
    omega
  have hUlower : μ.E.filter (fun x => content x ≤ μ.period - 1) = μ.E := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have := le_maxContent (content_mem_contents hx)
    omega
  have hUupper : μ.E.filter (fun x => (0 : ℤ) ≤ content x) = μ.E := by
    apply Finset.filter_eq_self.mpr
    intro x hx
    have := minContent_le (content_mem_contents hx)
    omega
  have hFirstRaw :
      (μ.compose R).filter (fun x => content x ≤ minContent R * μ.period + μ.period - 1) =
        translate (μ.origin R (sw R)) μ.E := by
    simpa only [hzero, zero_add, hUlower] using hμ.1.compose_first_window hR
  have hLastRaw :
      (μ.compose R).filter (fun x => maxContent R * μ.period ≤ content x) =
        translate (μ.origin R (ne R)) μ.E := by
    have hwμ : (μ.width : ℤ) = 0 := hμ.width_zero
    simpa only [hzero, hwμ, zero_add, add_zero, hUupper] using hμ.1.compose_last_window hR
  have hFirst (x : ℤ × ℤ) : x - a ∈ μ.E ↔ x ∈ ω.E ∧ content x ≤ content a + μ.period - 1 := by
    have h₀ : (x - t ∈ (μ.compose R).filter
        (fun y => content y ≤ minContent R * μ.period + μ.period - 1)) ↔
        x - t ∈ translate (μ.origin R (sw R)) μ.E := by rw [hFirstRaw]
    rw [Finset.mem_filter, mem_translate, content_sub,
      show x - t - μ.origin R (sw R) = x - a by dsimp only [a]; abel] at h₀
    rw [hland, mem_translate]
    constructor
    · intro hx
      obtain ⟨hm, hc⟩ := h₀.mpr hx
      exact ⟨hm, by omega⟩
    · rintro ⟨hm, hc⟩
      exact h₀.mp ⟨hm, by omega⟩
  have hLast (x : ℤ × ℤ) : x - z ∈ μ.E ↔ x ∈ ω.E ∧ content z ≤ content x := by
    have h₀ : (x - t ∈ (μ.compose R).filter
        (fun y => maxContent R * μ.period ≤ content y)) ↔
        x - t ∈ translate (μ.origin R (ne R)) μ.E := by rw [hLastRaw]
    rw [Finset.mem_filter, mem_translate, content_sub,
      show x - t - μ.origin R (ne R) = x - z by dsimp only [z]; abel] at h₀
    rw [hland, mem_translate]
    constructor
    · intro hx
      obtain ⟨hm, hc⟩ := h₀.mpr hx
      exact ⟨hm, by omega⟩
    · rintro ⟨hm, hc⟩
      exact h₀.mp ⟨hm, by omega⟩
  have hwidth : ((b : ℤ) - 1) * d = ω.widthZ := by rw [sub_mul, one_mul, ← hq, hw]
  have hLower : ω.W = translate a (lowerFullWindow μ.E b d) := by
    ext x
    rw [hW, hmin, mem_translate, lowerFullWindow, Finset.mem_filter, Finset.mem_filter,
      content_sub, hwidth]
    constructor
    · rintro ⟨hx, hc⟩
      have hl := minContent_le (content_mem_contents hx)
      exact ⟨(hFirst x).mpr ⟨hx, by omega⟩, by omega, by omega⟩
    · rintro ⟨hx, -, hc⟩
      exact ⟨((hFirst x).mp hx).1, by omega⟩
  have hUpper : ω.upper = translate z (upperFullWindow μ.E b d) := by
    ext x
    rw [hWplus, hmin, mem_translate, upperFullWindow, Finset.mem_filter, Finset.mem_filter,
      content_sub, ← hq]
    constructor
    · rintro ⟨hx, hc⟩
      have hu := le_maxContent (content_mem_contents hx)
      exact ⟨(hLast x).mpr ⟨hx, by omega⟩, by omega, by omega⟩
    · rintro ⟨hx, hc, -⟩
      exact ⟨((hLast x).mp hx).1, by omega⟩
  have hwin : upperFullWindow μ.E b d = translate τ (lowerFullWindow μ.E b d) := by
    have hEq : translate z (upperFullWindow μ.E b d) =
        translate (ω.v + a) (lowerFullWindow μ.E b d) := by
      rw [← hUpper, MarkedInner.upper, hLower, SkewGluing.translate_translate]
    apply translate_injective z
    rw [hEq, SkewGluing.translate_translate]
    congr 1
    dsimp only [τ]
    abel
  obtain ⟨hthinL, hthinU⟩ := hω.1.private_singletons
  change diagLo ω.E (minContent ω.E + ω.widthZ) =
    diagHi ω.E (minContent ω.E + ω.widthZ) at hthinL
  change diagLo ω.E (minContent ω.E + (ω.period - 1)) =
    diagHi ω.E (minContent ω.E + (ω.period - 1)) at hthinU
  have hcutL : diagLo μ.E ω.widthZ = diagHi μ.E ω.widthZ := by
    apply singleton_of_translated_diagonal (a := a) (hUmem ω.widthZ (by omega) (by omega))
    · rw [show ω.widthZ + content a = minContent ω.E + ω.widthZ by omega]
      exact hthinL
    · intro x hx _
      exact ((hFirst (x + a)).mp (by simpa only [add_sub_cancel_right] using hx)).1
  have hcutU : diagLo μ.E (d - 1) = diagHi μ.E (d - 1) := by
    apply singleton_of_translated_diagonal (a := z) (hUmem (d - 1) (by omega) (by omega))
    · rw [show d - 1 + content z = minContent ω.E + (ω.period - 1) by omega]
      exact hthinU
    · intro x hx _
      exact ((hLast (x + z)).mp (by simpa only [add_sub_cancel_right] using hx)).1
  refine ⟨hτ, hwin, hcutL, hcutU, ?_⟩
  have hsmall (k : ℤ) (hk : 0 ≤ k) (hk' : k < d) : k ∈ contents μ.E :=
    hUmem k hk (by omega)
  let B := firstContentBand μ.E d
  have hB : IsConnectedSkew B := firstContentBand_isConnectedSkew hU d hd hsmall hzero hcutU
  obtain ⟨hBmin, hBmax⟩ := firstContentBand_extreme_contents d hd hsmall
  have hneB : ne B ∈ μ.E := (Finset.mem_filter.mp (ne_mem hB.2.1)).1
  have hswB : sw B ∈ μ.E := (Finset.mem_filter.mp (sw_mem hB.2.1)).1
  have hsB : sw B = sw μ.E := eq_sw_of_content hU hswB
    ((content_sw hB.2.1).trans (hBmin.trans hzero.symm))
  obtain ⟨x, hx, y, hy, hxc, hyc, hxy⟩ := ordinary_upper_edge hω hord hWplus
  have hxU : x - z ∈ μ.E := (hLast x).mpr ⟨hx, by omega⟩
  have hxB : x - z = ne B := eq_of_singleton_diag hcutU hxU hneB
    (by rw [content_sub]; omega) ((content_ne hB.2.1).trans hBmax)
  rw [hUpper] at hy
  have hyU := mem_translate.mp hy
  rw [hwin] at hyU
  have hyback := mem_translate.mp hyU
  have hyB : y - z - τ = sw μ.E := eq_sw_of_content hU (Finset.mem_filter.mp hyback).1
    (by rw [content_sub, content_sub, hzero]; omega)
  have hyB' : y - z = sw B + τ := by
    rw [hsB, ← hyB, sub_add_cancel]
  simpa only [hxB, hyB'] using cellAdj_sub z hxy

private theorem interior_translate_nonempty {D : Diagram} (a : ℤ × ℤ)
    (h : (diagramInterior D).Nonempty) : (diagramInterior (translate a D)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
  refine ⟨x + a, Finset.mem_filter.mpr
    ⟨mem_translate.mpr (by simpa only [add_sub_cancel_right] using hx), ?_⟩⟩
  apply mem_translate.mpr
  rwa [show x + a + CornerGluing.eCell - a = x + CornerGluing.eCell by abel]

private theorem interior_rotate_nonempty {D : Diagram} (h : (diagramInterior D).Nonempty) :
    (diagramInterior (SkewGluing.rotate D)).Nonempty := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨hx, he⟩ := Finset.mem_filter.mp hx
  refine ⟨-(x + CornerGluing.eCell), Finset.mem_filter.mpr
    ⟨mem_rotate.mpr (by simpa only [neg_neg] using he), ?_⟩⟩
  apply mem_rotate.mpr
  rwa [show - (-(x + CornerGluing.eCell) + CornerGluing.eCell) = x by abel]

private theorem empty_rotate {μ : MarkedInner} (hμ : μ.IsLegalEmpty) : μ.rotate.IsLegalEmpty := by
  refine ⟨MarkedInner.isLegal_rotate hμ.1, ?_⟩
  change SkewGluing.rotate μ.upper = ∅
  simp [MarkedInner.upper, hμ.2, SkewGluing.translate, SkewGluing.rotate]

/-- With a literal landing and complete end bands, the boundary yields a proper empty chart of
`μ.E` of period `d` with a nonline root inner. The proof normalizes only the inner's least content
and keeps the actual translation back to `μ.E`. -/
theorem landed_fullWindow_root {ω μ : MarkedInner} {R : Diagram} {t : ℤ × ℤ}
    (hω : ω.IsLegalNonempty) (hord : ω.case = .a ∨ ω.case = .b)
    (hμ : μ.IsLegalEmpty) (hR : IsConnectedSkew R)
    (hland : ω.E = translate t (μ.compose R))
    (hint : (diagramInterior μ.E).Nonempty)
    {b : ℕ} (hb : 2 ≤ b) {d : ℤ} (hd : 0 < d)
    (hq : μ.period = (b : ℤ) * d) (hw : ω.widthZ = μ.period - d)
    (hW : ω.W = ω.E.filter (fun x => content x < minContent ω.E + ω.widthZ))
    (hWplus : ω.upper = ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x)) :
    ∃ ξ : Chart, ξ.IsProperLegal ∧ ξ.IsChartOf μ.E ∧ ξ.period = d ∧ ξ.ω.W = ∅ ∧
      ∃ x ∈ ξ.ω.E, ∃ y ∈ ξ.ω.E, x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
  let a : ℤ × ℤ := (0, -minContent μ.E)
  let ν := μ.translate a
  have hν : ν.IsLegalEmpty := ⟨MarkedInner.isLegal_translate a hμ.1, by
    change translate a μ.W = ∅
    rw [hμ.2]
    simp [SkewGluing.translate]⟩
  have hzero : minContent ν.E = 0 := by
    change minContent (translate a μ.E) = 0
    rw [minContent_translate hμ.1.1.1.2.1]
    simp [a, content]
  have hnew : ω.E = translate (t - a) (ν.compose R) := by
    change ω.E = translate (t - a) ((μ.translate a).compose R)
    rw [MarkedInner.compose_translate, SkewGluing.translate_translate, sub_add_cancel, hland]
  have hq' : ν.period = (b : ℤ) * d := hq
  have hw' : ω.widthZ = ν.period - d := hw
  obtain ⟨hv, hwin, -, hcut, hj⟩ :=
    landed_fullWindow_boundary hω hord hν hR hnew hzero hb hd hq' hw' hW hWplus
  have hU := hν.1.1.1
  have hmax : maxContent ν.E = (b : ℤ) * d - 1 := by
    have hs := (span_eq_of_isConnectedSkew hU).symm.trans (hν.span_eq.trans hq')
    omega
  obtain ⟨B, -, hBspan, he, hBcard, hBnonline, hrow, hcol, hroot⟩ :=
    fullWindow_boundary_proper_root hU b hb d hd _ hv hzero hmax hwin hcut hj
      (interior_translate_nonempty a hint)
  have hper : (emptyMarkH B).period = d := by
    rw [← IsLegalEmpty.span_eq (ω := emptyMarkH B) ⟨he, rfl⟩]
    change (span B : ℤ) = d
    rw [hBspan, Int.toNat_of_nonneg hd.le]
  have hchart (D : Diagram) (hc : IsConnectedSkew D) (hcard : 2 ≤ D.card)
      (hcomp : ν.E = (emptyMarkH B).compose D) :
      ∃ ξ : Chart, ξ.IsProperLegal ∧ ξ.IsChartOf μ.E ∧ ξ.period = d ∧ ξ.ω.W = ∅ ∧
        ∃ x ∈ ξ.ω.E, ∃ y ∈ ξ.ω.E, x.1 ≠ y.1 ∧ x.2 ≠ y.2 := by
    refine ⟨⟨D, emptyMarkH B⟩, ⟨hc, hcard, hBcard, he⟩, ⟨-a, ?_⟩, hper, rfl, hBnonline⟩
    change μ.E = translate (-a) ((emptyMarkH B).compose D)
    rw [← hcomp]
    change μ.E = translate (-a) (translate a μ.E)
    rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
  rcases hroot with h | h
  · exact hchart _ (isConnectedSkew_horizontalRow (by omega)) hrow h
  · exact hchart _ (verticalColumn_isConnectedSkew (by omega)) hcol h

/-- The `v = b - 1` square-cap row of `tab:discrete-strict`, after lower landing. The landing
may carry the candidate empty mark or its transported rotation. The legal empty reading uses
case (a), with a column outer when the actual joining edges are vertical. -/
theorem discreteStrictFullWindowExcluded {H : Diagram} {ψ : Chart} (hψ : ψ.IsSourceMinimal H)
    (hη : ψ.ω.IsLegalEmpty) (hint : (diagramInterior ψ.ω.E).Nonempty)
    {ω μ : MarkedInner} (hω : ω.IsLegalNonempty) (hord : ω.case = .a ∨ ω.case = .b)
    (hreading : μ = ψ.ω ∨ μ = ψ.ω.rotate) {R : Diagram} (hR : IsConnectedSkew R)
    {t : ℤ × ℤ} (hland : ω.E = translate t (μ.compose R))
    {b : ℕ} (hb : 2 ≤ b) {d : ℤ} (hd : 0 < d)
    (hq : ψ.period = (b : ℤ) * d) (hw : ω.widthZ = ψ.period - d)
    (hW : ω.W = ω.E.filter (fun x => content x < minContent ω.E + ω.widthZ))
    (hWplus : ω.upper = ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x)) : False := by
  have hroot : ∃ ξ : Chart, ξ.IsProperLegal ∧ ξ.IsChartOf ψ.ω.E ∧ ξ.period = d := by
    rcases hreading with rfl | rfl
    · obtain ⟨ξ, hξ, hc, hp, -⟩ :=
        landed_fullWindow_root hω hord hη hR hland hint hb hd hq hw hW hWplus
      exact ⟨ξ, hξ, hc, hp⟩
    · obtain ⟨ξ, hξ, ⟨s, hs⟩, hp, -⟩ := landed_fullWindow_root hω hord (empty_rotate hη) hR hland
        (interior_rotate_nonempty hint) hb hd hq hw hW hWplus
      refine ⟨ξ.rotate, hξ.rotate, ⟨-s, ?_⟩, hp⟩
      change SkewGluing.rotate ψ.ω.E = translate s ξ.parent at hs
      rw [Chart.parent_rotate hξ, ← rotate_translate_diagram s ξ.parent, ← hs,
        SkewGluing.rotate_rotate]
  obtain ⟨ξ, hξ, ⟨a, ha⟩, hp⟩ := hroot
  have hdiv : ξ.ω.period ∣ ψ.period := ⟨(b : ℤ), by
    change ψ.period = ξ.period * (b : ℤ)
    rw [hp, hq, mul_comm]⟩
  obtain ⟨δ, hδ, ⟨r, hr⟩, hδp⟩ :=
    hψ.1.lift_inner_root hξ.2.2.2 hξ.2.2.1 hξ.1 hξ.2.1 ha hdiv
  obtain ⟨s, hs⟩ := hψ.2.1
  have cδ : δ.IsChartOf H := ⟨s + r, by rw [hs, hr, SkewGluing.translate_translate]⟩
  have hmin := hψ.2.2 δ hδ cδ
  rw [hψ.1.score_eq hψ.2.1, hδ.score_eq cδ] at hmin
  have hδd : δ.period = d := hδp.trans hp
  have hbz : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hdp : d < ψ.period := by
    have hge := mul_le_mul_of_nonneg_right hbz hd.le
    rw [hq]
    nlinarith
  have hqNat : ψ.period.toNat = b * d.toNat := by
    rw [hq, Int.toNat_mul (Int.natCast_nonneg b) hd.le, Int.toNat_natCast]
  have hlt : SkewGluing.score (span H) δ.period.toNat <
      SkewGluing.score (span H) ψ.period.toNat := by
    refine score_lt_of_dvd ?_ (by rw [hδd]; omega)
    rw [hδd, hqNat]
    exact ⟨b, mul_comm _ _⟩
  exact (not_le.mpr hlt) hmin

/-- An actual vertical empty landing is read in the core language by antitransposing the
landed outer, not by declaring the case-(b) empty datum core-legal. -/
theorem discreteStrictFullWindowExcluded_vertical {H : Diagram} {ψ : Chart}
    (hψ : ψ.IsSourceMinimal H) (hη : ψ.ω.IsLegalEmpty)
    (hint : (diagramInterior ψ.ω.E).Nonempty)
    {ω μ : MarkedInner} (hω : ω.IsLegalNonempty) (hord : ω.case = .a ∨ ω.case = .b)
    (hreading : μ = ψ.ω ∨ μ = ψ.ω.rotate)
    {R : Diagram} (hR : IsConnectedSkew R) {t : ℤ × ℤ}
    (hland : ω.E = translate t ((emptyMarkV μ.E).compose R))
    {b : ℕ} (hb : 2 ≤ b) {d : ℤ} (hd : 0 < d)
    (hq : ψ.period = (b : ℤ) * d) (hw : ω.widthZ = ψ.period - d)
    (hW : ω.W = ω.E.filter (fun x => content x < minContent ω.E + ω.widthZ))
    (hWplus : ω.upper = ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x)) : False := by
  have hμ : μ.IsLegalEmpty := by
    rcases hreading with rfl | rfl
    · exact hη
    · exact empty_rotate hη
  have hR' := isConnectedSkew_antitranspose hR
  have hg := compose_emptyMarks_antitranspose hR'.2.1 μ.E
  rw [antitranspose_antitranspose] at hg
  have he : μ = emptyMarkH μ.E := MarkedInner.eq_emptyMarkH hμ.isEmptyMark
  have hc : μ.compose (antitranspose R) = (emptyMarkV μ.E).compose R :=
    (congrArg (fun η : MarkedInner => η.compose (antitranspose R)) he).trans hg
  exact discreteStrictFullWindowExcluded hψ hη hint hω hord hreading hR'
    (by rw [hc]; exact hland) hb hd hq hw hW hWplus

/-- Lower restoration and keys give a literal landing, allowing transported rotation of the
marked inner. The transferred outer is ribbon and has exactly the child's outer Schur function. -/
theorem lower_ribbon_child_landing {n : ℕ} (hJ : SkewRibbonPeriod.JLower n)
    {E V : Diagram} {η : MarkedInner}
    (hchild : (⟨V, η⟩ : Chart).IsSourceMinimal (η.compose V)) (hV : Plan.IsRibbon V)
    (harea : (η.compose V).card < n) (hE : connectedClass (cellSchur (η.compose V)) E) :
    ∃ (μ : MarkedInner) (R : Diagram) (t : ℤ × ℤ),
      (μ = η ∨ μ = η.rotate) ∧ Plan.IsRibbon R ∧ cellSchur R = cellSchur V ∧
      E = translate t (μ.compose R) := by
  have hf := SkewRibbonPeriod.lower_full_jlower hJ harea hchild hE
  obtain ⟨χ, hχ, ⟨t, ht⟩, hinner, houter, -⟩ := exists_transfer_chart hchild.1 hf
  have hR : Plan.IsRibbon χ.D := ⟨hχ.1, by
    rw [SkewGluing.card_eq_of_cellSchur_eq hV.1 hχ.1.1 houter, hV.2,
      span_eq_of_cellSchur_eq hV.1 hχ.1 houter.symm]⟩
  exact ⟨χ.ω, χ.D, t, hinner, hR, houter, ht⟩

/-- The boundary exclusion starting with a proper source-minimal smaller child rather than a
landed expression. Only the two complete-band identities are taken from the square-cap entry. -/
theorem discreteStrictFullWindowExcluded_of_lower_child {n : ℕ} (hJ : SkewRibbonPeriod.JLower n)
    {H V : Diagram} {ψ : Chart} (hψ : ψ.IsSourceMinimal H) (hη : ψ.ω.IsLegalEmpty)
    (hint : (diagramInterior ψ.ω.E).Nonempty)
    {ω : MarkedInner} (hω : ω.IsLegalNonempty) (hord : ω.case = .a ∨ ω.case = .b)
    (hchild : (⟨V, ψ.ω⟩ : Chart).IsSourceMinimal (ψ.ω.compose V)) (hV : Plan.IsRibbon V)
    (harea : (ψ.ω.compose V).card < n) (hs : cellSchur ω.E = cellSchur (ψ.ω.compose V))
    {b : ℕ} (hb : 2 ≤ b) {d : ℤ} (hd : 0 < d)
    (hq : ψ.period = (b : ℤ) * d) (hw : ω.widthZ = ψ.period - d)
    (hW : ω.W = ω.E.filter (fun x => content x < minContent ω.E + ω.widthZ))
    (hWplus : ω.upper = ω.E.filter (fun x => minContent ω.E + ω.period ≤ content x)) : False := by
  obtain ⟨μ, R, t, hreading, hR, -, hland⟩ :=
    lower_ribbon_child_landing hJ hchild hV harea ⟨hω.isConnectedSkew_E, hs⟩
  exact discreteStrictFullWindowExcluded hψ hη hint hω hord hreading hR.1 hland hb hd hq hw
    hW hWplus

end SkewAreaInduction
