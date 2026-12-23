-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/ZeroOffsetDescent.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/ZeroOffsetDescent.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/ZeroOffsetDescent.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Reduction.CompositeOffset
import SkewRibbonPeriod.Reduction.FreshDescent.ChainDefs
import SkewRibbonPeriod.Reduction.HeightChain
import SkewRibbonPeriod.Reduction.RibbonNatives
import SkewRibbonPeriod.Empty.AreaLaw
import SkewRibbonPeriod.Aligned.RibbonImage.Composite
import SkewMarkedFactor.TwoRowFormulas

/-!
# Zero-offset descent along the chain of stripped factors

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-width`): "Continue stripping zero-offset lower factors until the
native line alternative.  The distinguished terminal line has width zero.  If `D₀` is the product
stripped, then `D₀ ∣ g` ... At the terminal empty-line native its whole parent is a ribbon."

* `width_eq_zero_of_line`: a legal ordinary mark whose inner is a line and whose read-outer offset
  vanishes has width zero (an actual marked line has absolute offset equal to its width).
* `interior_parent_empty_line`: the parent of a proper legal chart with a width-zero line inner
  and a ribbon outer is a ribbon (area equal to span).
* `zeroOffsetChain_of_descentChain`: along a `DescentChain` whose displayed native on the first
  parent is ordinary of offset zero and whose outer is a ribbon, the first parent is a
  `ZeroOffsetChain` of the native's width, of an index `D₀` dividing both displayed periods.  Each
  stripped factor has offset zero by the true covariance (`composite_offset_zero`); the walk stops
  at the first line native of the first parent, whose parent is a ribbon.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan MvPolynomial SkewMarkedFactor

theorem isRow_antitranspose {D : Diagram} (h : IsColumnDiagram D) :
    IsRowDiagram (antitranspose D) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨-c, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  simp [hc y hy]

theorem isColumn_antitranspose {D : Diagram} (h : IsRowDiagram D) :
    IsColumnDiagram (antitranspose D) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨-r, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  simp [hr y hy]

theorem IsLine.of_sameUpToAT {D D' : Diagram} (h : SameUpToAT D D') (hD : IsLine D) :
    IsLine D' := by
  rcases h with rfl | rfl
  · exact hD
  · rcases hD with h | h
    · exact Or.inr (isColumn_antitranspose h)
    · exact Or.inl (isRow_antitranspose h)

/-- `V_p h_N = 0` forces `N ≤ p`. -/
theorem le_of_wDeriv_hPos_eq_zero {p N : ℕ} (hN : 0 < N) (h : wDeriv p (hPos N) = 0) : N ≤ p := by
  by_contra hle
  have hlt : p < N := by omega
  simp only [wDeriv_hPos p hN, hlt, ite_true] at h
  have h1 : hPos (N - p) ≠ 0 := by
    unfold hPos
    split_ifs
    · exact MvPolynomial.X_ne_zero _
    · exact one_ne_zero
  have h2 : ((N : Lambda) - p) ≠ 0 := by
    have : ((N : Lambda) - (p : Lambda)) = C (((N - p : ℕ) : ℚ)) := by
      rw [Nat.cast_sub hlt.le]; simp
    rw [this]
    exact (MvPolynomial.C_ne_zero).mpr (by exact_mod_cast (by omega : N - p ≠ 0))
  exact (mul_ne_zero h2 h1) h

/-- A connected line has the function `h_N` or `ι h_N`, `N` its number of cells. -/
theorem cellSchur_line {E : Diagram} (hE : IsConnectedSkew E) (hl : IsLine E) :
    cellSchur E = hPos E.card ∨ cellSchur E = schurInvolution (hPos E.card) := by
  have hrow : ∀ {X : Diagram}, IsConnectedSkew X → IsRowDiagram X →
      cellSchur X = hPos X.card := by
    intro X hX hr
    obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hX hr
    rw [hu, cellSchur_translate, cellSchur_rowCells, SkewGluing.card_translate,
      SkewGluing.card_rowCells]
    simp [hh]
  rcases hl with h | h
  · exact Or.inl (hrow hE h)
  · right
    have hA : IsConnectedSkew (antitranspose E) := isConnectedSkew_antitranspose hE
    have e := hrow hA (isRow_antitranspose h)
    rw [card_antitranspose] at e
    rw [← e, ← cellSchur_antitranspose, antitranspose_antitranspose]

/-- **An actual marked line has absolute offset equal to its width**; at offset zero it has width
zero. -/
theorem width_eq_zero_of_line {η : MarkedInner} (hη : η.IsLegal) (ho : η.IsOrdinary)
    (hl : IsLine η.E) (h0 : readoutOffset η = 0) : η.width = 0 := by
  have hw := (ordinary_covariance hη ho).2.2.1
  rw [h0] at hw
  simp only [Int.cast_zero, map_zero, zero_mul] at hw
  have hsp := hη.1.span_eq
  have hcs := card_eq_span_of_line hl
  have hE := hη.1.1
  have hN : 0 < η.E.card := Finset.card_pos.mpr hE.2.1
  have hp := hη.period_pos
  have hpN : η.period.toNat ≥ η.E.card → η.width = 0 := by
    intro hge; omega
  apply hpN
  rcases cellSchur_line hE hl with e | e
  · rw [e] at hw
    exact le_of_wDeriv_hPos_eq_zero hN hw
  · rw [e, wDeriv_schurInvolution] at hw
    have h2 : schurInvolution (wDeriv η.period.toNat (hPos η.E.card)) = 0 :=
      (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    have h3 : wDeriv η.period.toNat (hPos η.E.card) = 0 := by
      have := congrArg schurInvolution h2
      rwa [schurInvolution_involutive, map_zero] at this
    exact le_of_wDeriv_hPos_eq_zero hN h3

theorem W_eq_empty_of_width_zero {η : MarkedInner} (h : η.width = 0) : η.W = ∅ := by
  unfold MarkedInner.width span at h
  exact Finset.image_eq_empty.mp (Finset.card_eq_zero.mp h)

/-- A ribbon stays a ribbon under antitransposition. -/
theorem interior_empty_of_sameUpToAT {D D' : Diagram} (hD : IsConnectedSkew D)
    (h : SameUpToAT D D') (hI : interior D = ∅) : interior D' = ∅ := by
  rcases h with rfl | rfl
  · exact hI
  · have hA := isConnectedSkew_antitranspose hD
    rw [interior_eq_empty_iff_card_eq_span hA.1, card_antitranspose, span_antitranspose]
    exact (interior_eq_empty_iff_card_eq_span hD.1).1 hI

/-- **The terminal parent is a ribbon.**  A proper legal chart with a width-zero line inner and a
ribbon outer has a parent of area equal to its span. -/
theorem interior_parent_empty_line {χ : Chart} (hχ : χ.IsProperLegal) (hl : IsLine χ.ω.E)
    (hw : χ.ω.width = 0) (hD : interior χ.D = ∅) : interior χ.parent = ∅ := by
  have hleg := hχ.2.2.2
  have hW := W_eq_empty_of_width_zero hw
  have hemp : χ.ω.IsEmptyMark := by
    rcases hleg.1.2 with h | h
    · exact h
    · exact absurd hW (Finset.nonempty_iff_ne_empty.mp h.1)
  have hDc := hχ.1
  have hcD := (interior_eq_empty_iff_card_eq_span hDc.1).1 hD
  have hrib : GaugeExample.IsRibbon χ.D := isRibbon_of_card_eq_span hDc hcD
  have hcard := card_compose_empty_ribbon hleg.1.1 hemp hrib
  have hsp := MarkedInner.span_compose hDc hleg
  have hspE := hleg.1.span_eq
  have hcE := card_eq_span_of_line hl
  have hPc := hleg.isConnectedSkew_compose hDc
  apply (interior_eq_empty_iff_card_eq_span hPc.1).2
  rw [hw] at hspE hsp
  have : ((χ.ω.compose χ.D).card : ℤ) = span (χ.ω.compose χ.D) := by
    rw [hcard, hsp]
    push_cast
    rw [hcD, hcE, hspE]
    ring
  exact_mod_cast this

theorem ZeroOffsetChain.translate {S : Diagram} {D v : ℕ} (h : ZeroOffsetChain S D v)
    (t : ℤ × ℤ) : ZeroOffsetChain (SkewGluing.translate t S) D v := by
  induction h generalizing t with
  | ribbon hS hI =>
    exact .ribbon (isConnectedSkew_translate t hS) ((interior_translate_eq_empty t).2 hI)
  | step ω t' hc h1 h2 h3 _ =>
    rw [SkewGluing.translate_translate]
    exact .step ω _ hc h1 h2 h3
  | @rotate S D v _ ih =>
    have e : SkewGluing.translate t (SkewGluing.rotate S) =
        SkewGluing.rotate (SkewGluing.translate (-t) S) := by
      rw [rotate_translate_eq, neg_neg]
    rw [e]
    exact .rotate (ih _)
  | @antitranspose S D v _ ih =>
    have e : SkewGluing.translate t (SkewGluing.antitranspose S) =
        SkewGluing.antitranspose (SkewGluing.translate (-t.2, -t.1) S) := by
      rw [antitranspose_translate_eq]
      simp
    rw [e]
    exact .antitranspose (ih _)

/-- The base of zero-offset descent: a line native of offset zero over a ribbon outer. -/
theorem zeroOffsetChain_base {F : Diagram} {χ : Chart} (hχ : χ.IsProperLegal)
    (hF : χ.IsChartOf F) (ho : χ.ω.IsOrdinary) (h0 : readoutOffset χ.ω = 0)
    (hD : interior χ.D = ∅) (hl : IsLine χ.ω.E) :
    χ.ω.width = 0 ∧ ZeroOffsetChain F 1 χ.ω.width := by
  have hw := width_eq_zero_of_line hχ.2.2.2 ho hl h0
  obtain ⟨s, rfl⟩ := hF
  refine ⟨hw, ?_⟩
  rw [hw]
  exact (ZeroOffsetChain.ribbon (connected_of_chart_parent hχ)
    (interior_parent_empty_line hχ hl hw hD)).translate s

/-- **Zero-offset descent.**  Along a descent chain whose displayed native on the first parent is
ordinary of read-outer offset zero and whose displayed outer is a ribbon, the first parent is a
`ZeroOffsetChain` of the native's width, with index `D₀` dividing both displayed periods. -/
theorem zeroOffsetChain_of_descentChain {F H : Diagram} {χ χ' : Chart} {g : ℕ}
    (h : DescentChain F H χ χ' g) (hχ : χ.IsProperLegal) (hF : χ.IsChartOf F)
    (ho : χ.ω.IsOrdinary) (h0 : readoutOffset χ.ω = 0) (hD : interior χ.D = ∅) :
    ∃ D₀ : ℕ, (D₀ : ℤ) ∣ χ.period ∧ (D₀ : ℤ) ∣ χ'.period ∧ ZeroOffsetChain F D₀ χ.ω.width := by
  induction h with
  | terminal _ _ _ _ _ hax =>
    refine ⟨1, by simp, by simp, (zeroOffsetChain_base hχ hF ho h0 hD ?_).2⟩
    rcases hax with ⟨a, -⟩ | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
  | @step F H χ χ' χ₁ χ₁' κ κ' d g hs _ ih =>
    obtain ⟨t, hpar⟩ := hs.parent
    obtain ⟨tn, hnat⟩ := hs.native
    have hp : χ.ω.period = χ₁.ω.period * κ.period := hs.per.symm
    obtain ⟨hκo, h1o, hκ0, h10⟩ := composite_offset_zero hs.legal hs.proper.2.2.2 hχ.2.2.2 ho
      hp hnat h0
    obtain ⟨D₁, d1, d1', hch⟩ := ih hs.proper ⟨0, SkewGluing.translate_zero.symm⟩ h1o h10
      (interior_empty_of_sameUpToAT hχ.1 hs.outer hD)
    have hκp : 0 < κ.period := hs.legal.period_pos
    have hκ2 : 2 ≤ κ.period := by rw [hs.period_eq]; exact_mod_cast hs.two_le
    have hz := zeroOffsetOrd_of_readoutOffset hs.legal hκo hκ0
    have hst := ZeroOffsetChain.step κ t hch hs.legal hκ2 hz
    rw [← hpar] at hst
    have hcast : ((κ.period.toNat : ℕ) : ℤ) = κ.period := Int.toNat_of_nonneg hκp.le
    have hwd : κ.period.toNat * χ₁.ω.width + κ.width = χ.ω.width := by
      have e := hs.width
      have e2 : ((κ.period.toNat * χ₁.ω.width + κ.width : ℕ) : ℤ) = χ.ω.width := by
        push_cast; rw [hcast, e]; ring
      exact_mod_cast e2
    rw [hwd] at hst
    refine ⟨κ.period.toNat * D₁, ?_, ?_, hst⟩
    · rw [← hs.per]; push_cast
      rw [hcast, mul_comm]
      exact mul_dvd_mul_right d1 _
    · rw [← hs.per']; push_cast
      rw [hcast, mul_comm]
      exact mul_dvd_mul_right d1' _
  | transport ht _ _ => exact ⟨1, by simp, by simp, (zeroOffsetChain_base hχ hF ho h0 hD ht.1).2⟩
  | @transport' F H χ χ' χ₂ g ht _ ih =>
    obtain ⟨D₀, d1, d2, hch⟩ := ih hχ hF ho h0 hD
    have : χ₂.period = χ'.period := by change χ₂.ω.period = χ'.ω.period; rw [ht.2.2.1]
    exact ⟨D₀, d1, this ▸ d2, hch⟩

end SkewRibbonPeriod
