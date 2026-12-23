-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/ExactHighIdentity.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/ExactHighIdentity.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/ExactHighIdentity.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OoCovariance
import SkewPeriodComparison.CornerData
import SkewRibbonPeriod.Aligned.DerivativeStock

/-!
# The exact marked high identity

Formalizes `shields-2026-skew-period-comparison.tex`, «Discrete-source entry and high
identities» (`sec:recovered-entry`, `prop:exact-high-identity`).

* `exact_high_identity`: from corner transport and the weighted law, the exact marked identity
  `χ_ω^b Φ_η(T) = ε 𝒩_V χ_η^a Φ_ω(R)` with `ε = ±1`.  `WeightedCov` packages the law
  `V_{kp} Φ = χ^k Φ(p V_k + ρ δ_k)` with `χ = ±ABC`, established for mixed marks
  (`weightedCov_mixed`) and ordinary marks (`weightedCov_ordinary`).
* `content_eq_of_identity`: equal common contents, from primitive triangularity and Gauss's lemma.
* `top_coeff_eq`: equal absolute top coefficients (up to a sign), from the inner relation
  `Φ_η(s_V) = 𝒩_V s_E`.

Not covered: the exponent clause of the narrow nonribbon heterogeneous case; the section
congruences, the integral polynomiality of the quotients and the full candidate partition, which
the proposition keeps as separate hypotheses.

Sorry-free.
-/

namespace SkewPeriodComparison

open SkewGluing SkewMarkedFactor MvPolynomial SkewRibbonPeriod

/-- The top pivot coefficient of the image of a connected outer: the derivative at the pivot
`h_{M p + w}` of `Φ_ω(s_D)` is, up to sign, `κ(s_E) (A B C)^{M-1} Φ_ω(κ(s_D))`. -/
theorem pderiv_top_image {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (M L : ℕ+) (hM : (M : ℕ) = span D)
    (hL : (L : ℤ) = (M : ℤ) * ω.period + ω.width) :
    ∃ s : Lambda, (s = 1 ∨ s = -1) ∧
      pderiv L (compositionMap ω (cellSchur D)) =
        s * cellSchur (CornerGluing.diagramInterior ω.E) *
          (normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω) ^ ((M : ℕ) - 1) *
          compositionMap ω (cellSchur (CornerGluing.diagramInterior D)) := by
  have hc := toCornerMark_isLegal hω
  have h := hc.coefficient_transport_substitution (D := D) hD M L hM hL
  have hE := hc.interiorSchur_single_normalization
  rw [← compositionMap_eq_modified hω, cornerCellSchur_eq, cornerCellSchur_eq] at h
  rw [cornerCellSchur_eq] at hE
  have hE' : cellSchur (CornerGluing.diagramInterior ω.E) =
      (toCornerMark ω).normalTheta hc * (toCornerMark ω).normalC hc := hE
  rw [toCornerMark_compose] at h
  refine ⟨(-1) ^ ((D.image Prod.fst).card - 1) *
    (-1) ^ (((ω.compose (CornerGluing.horizontalRow M)).image Prod.fst).card - 1), ?_, ?_⟩
  · rcases neg_one_pow_eq_or Lambda ((D.image Prod.fst).card - 1) with h1 | h1 <;>
    rcases neg_one_pow_eq_or Lambda
      (((ω.compose (CornerGluing.horizontalRow M)).image Prod.fst).card - 1) with h2 | h2 <;>
    simp [h1, h2]
  · rw [h, hE', normalizerRow_eq hω, normalizerColumn_eq hω, normalizerDiagonal_eq hω]
    obtain ⟨k, hk⟩ : ∃ k, (M : ℕ) = k + 1 := ⟨(M : ℕ) - 1, by have := M.pos; omega⟩
    rw [hk, Nat.add_sub_cancel]
    ring

/-! ### Signs -/

/-- A sign: `1` or `-1`. -/
def IsSign {R : Type*} [Ring R] (s : R) : Prop := s = 1 ∨ s = -1

theorem IsSign.mul {R : Type*} [Ring R] {s t : R} (hs : IsSign s) (ht : IsSign t) :
    IsSign (s * t) := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> simp [IsSign]

theorem IsSign.pow {R : Type*} [Ring R] {s : R} (hs : IsSign s) (n : ℕ) : IsSign (s ^ n) := by
  induction n with
  | zero => simp [IsSign]
  | succ n ih => rw [pow_succ]; exact ih.mul hs

theorem IsSign.mul_self {R : Type*} [Ring R] {s : R} (hs : IsSign s) : s * s = 1 := by
  rcases hs with rfl | rfl <;> simp

theorem IsSign.neg_one {R : Type*} [Ring R] : IsSign (-1 : R) := Or.inr rfl

/-- `numCols` is the number of occupied columns. -/
theorem numCols_eq_image_snd (D : Diagram) : numCols D = (D.image Prod.snd).card :=
  numCols_eq_card_image_snd D

/-- **The normalized transport scalar.**  For a legal mark `ω` and a connected outer `D` with
at least two cells, the complete normalizer `𝓝_ω(D)` times the transport scalar of `D` is
`±` the finite-cap factor `Θ` times the powers `A^{|D|-1-r'} B^{|D|-1-c'} Z^{|D|-N'}`, where
`r', c', N'` are the row, column and span counts of `D⁻`. -/
theorem normalizer_mul_transport {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hcard : 2 ≤ D.card) :
    ∃ s : Lambda, IsSign s ∧
      fullNormalizer ω D * (toCornerMark ω).transportScalar (toCornerMark_isLegal hω) D =
        s * (toCornerMark ω).normalTheta (toCornerMark_isLegal hω) *
          normalizerRow ω ^ (D.card - 1 - ((CornerGluing.diagramInterior D).image Prod.fst).card) *
          normalizerColumn ω ^
            (D.card - 1 - ((CornerGluing.diagramInterior D).image Prod.snd).card) *
          normalizerDiagonal ω ^
            (D.card - CornerGluing.span (CornerGluing.diagramInterior D)) := by
  have hc := toCornerMark_isLegal hω
  obtain ⟨h1, h2, h3⟩ := CornerGluing.MarkedInner.IsLegal.corner_transport_exponents hD hcard
  have hr : (D.image Prod.fst).card ≤ D.card := Finset.card_image_le
  have hcc : (D.image Prod.snd).card ≤ D.card := Finset.card_image_le
  have hsp : CornerGluing.span D ≤ D.card := by
    have := CornerGluing.card_eq_span_add_interior hD.1
    omega
  refine ⟨(-1) ^ signExponent ω D, IsSign.neg_one.pow _, ?_⟩
  unfold fullNormalizer normalizationFactor CornerGluing.MarkedInner.transportScalar
  have hnr : numRows D = (D.image Prod.fst).card := rfl
  rw [numCols_eq_image_snd, hnr, normalizerRow_eq hω, normalizerColumn_eq hω,
    normalizerDiagonal_eq hω]
  have e1 : (D.card - (D.image Prod.fst).card) +
      ((D.image Prod.fst).card - 1 - ((CornerGluing.diagramInterior D).image Prod.fst).card) =
      D.card - 1 - ((CornerGluing.diagramInterior D).image Prod.fst).card := by omega
  have e2 : (D.card - (D.image Prod.snd).card) +
      ((D.image Prod.snd).card - 1 - ((CornerGluing.diagramInterior D).image Prod.snd).card) =
      D.card - 1 - ((CornerGluing.diagramInterior D).image Prod.snd).card := by omega
  have e3 : (D.card - CornerGluing.span D) +
      (CornerGluing.span D - CornerGluing.span (CornerGluing.diagramInterior D)) =
      D.card - CornerGluing.span (CornerGluing.diagramInterior D) := by omega
  have hspan : span D = CornerGluing.span D := rfl
  rw [hspan, ← e1, ← e2, ← e3]
  simp only [pow_add]
  ring

/-- In a discrete interior every coordinate count equals the number of cells. -/
theorem discrete_interior_counts {D : Diagram} (hD : IsConnectedSkew D)
    (hd : CornerGluing.HasDiscreteInterior D) :
    ((CornerGluing.diagramInterior D).image Prod.fst).card =
        (CornerGluing.diagramInterior D).card ∧
      ((CornerGluing.diagramInterior D).image Prod.snd).card =
        (CornerGluing.diagramInterior D).card ∧
      CornerGluing.span (CornerGluing.diagramInterior D) =
        (CornerGluing.diagramInterior D).card := by
  have hs : CornerGluing.IsSkew (CornerGluing.diagramInterior D) :=
    CornerGluing.IsSkew.interior hD.1
  have hone : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D),
      ∀ f : ℤ × ℤ → ℤ, (C.image f).card = 1 := by
    intro C hC f
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (hd C hC)
    simp [hx]
  have hcard : (CornerGluing.diagramInterior D).card =
      (CornerGluing.edgeComponents (CornerGluing.diagramInterior D)).card := by
    rw [CornerGluing.card_eq_sum_edgeComponents]
    calc _ = ∑ _C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D), 1 :=
          Finset.sum_congr rfl fun C hC => hd C hC
      _ = _ := by simp
  refine ⟨?_, ?_, ?_⟩
  · rw [← CornerGluing.sum_component_rows hs, hcard]
    exact (Finset.sum_congr rfl fun C hC => hone C hC _).trans (by simp)
  · rw [← CornerGluing.sum_component_cols hs, hcard]
    exact (Finset.sum_congr rfl fun C hC => hone C hC _).trans (by simp)
  · have h := CornerGluing.sum_component_spans hs
    rw [← h, hcard]
    have hsp1 : ∀ C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior D),
        CornerGluing.span C = 1 := fun C hC => hone C hC CornerGluing.content
    exact (Finset.sum_congr rfl hsp1).trans (by simp)

/-- **Source side of the corner identity.**  For a connected outer `D` with discrete interior
of `t ≥ 1` cells, `N_ω(D) κ(s_{D ∘_ω E}) = ± κ(s_E) (A B C)^{N_D - 1} s_E^t`. -/
theorem source_corner_identity {ω : MarkedInner} (hω : ω.IsLegal) {D : Diagram}
    (hD : IsConnectedSkew D) (hd : CornerGluing.HasDiscreteInterior D) {t : ℕ}
    (ht : (CornerGluing.diagramInterior D).card = t) (ht1 : 1 ≤ t) :
    ∃ s : Lambda, IsSign s ∧
      fullNormalizer ω D * cellSchur (CornerGluing.diagramInterior (ω.compose D)) =
        s * cellSchur (CornerGluing.diagramInterior ω.E) *
          (normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω) ^ (span D - 1) *
          cellSchur ω.E ^ t := by
  have hc := toCornerMark_isLegal hω
  have hcs := CornerGluing.card_eq_span_add_interior hD.1
  have hsp1 : 1 ≤ CornerGluing.span D := Finset.card_pos.2 (hD.2.1.image CornerGluing.content)
  have hcard : 2 ≤ D.card := by omega
  obtain ⟨h1, h2, h3⟩ := discrete_interior_counts hD hd
  rw [ht] at h1 h2 h3
  have hF := hc.corner_transport hD hcard
  rw [cornerCellSchur_eq, toCornerMark_compose] at hF
  have hch := hc.discrete_child_product hD hd
  rw [cornerCellSchur_eq, ht] at hch
  obtain ⟨s, hs, hN⟩ := normalizer_mul_transport hω hD hcard
  have hE := hc.interiorSchur_single_normalization
  rw [cornerCellSchur_eq] at hE
  have hE' : cellSchur (CornerGluing.diagramInterior ω.E) =
      (toCornerMark ω).normalTheta hc * (toCornerMark ω).normalC hc := hE
  refine ⟨s, hs, ?_⟩
  have hpt : (toCornerMark ω).childProduct hc D hD.1 = cellSchur ω.E ^ t := hch
  have hspan : span D = CornerGluing.span D := rfl
  rw [← hspan] at hcs hsp1
  rw [hF, hpt, ← mul_assoc, hN, h1, h2, h3, hE', normalizerRow_eq hω, normalizerColumn_eq hω,
    normalizerDiagonal_eq hω]
  have e : D.card - 1 - t = span D - 1 := by
    have : D.card = span D + t := by rw [← ht]; exact hcs
    omega
  have e' : D.card - t = span D := by omega
  rw [e, e']
  obtain ⟨k, hk⟩ : ∃ k, span D = k + 1 := ⟨span D - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel]
  ring

/-! ### The algebra of the high identity -/

/-- The elimination step of `prop:exact-high-identity`: two corner relations, the top
coefficient of the inner, and the two differentiated parents give the exact marked identity. -/
theorem high_identity_algebra {R : Type*} [CommRing R] [IsDomain R]
    {ND NC NV G κE κU f Aω Aη χω χη ΦR ΦT X s1 s2 s3 s4 sω sη : R} {a b K' m1 t : ℕ}
    (h1s : IsSign s1) (h2s : IsSign s2) (h3s : IsSign s3) (h4s : IsSign s4)
    (hsω : IsSign sω) (hsη : IsSign sη)
    (hND0 : ND ≠ 0) (hNV0 : NV ≠ 0) (hχη0 : χη ≠ 0) (hκE0 : κE ≠ 0) (hf0 : f ≠ 0)
    (hS : ND * G = s1 * κE * Aω ^ (b * (K' + 1)) * f ^ t)
    (hC : NC * G = s2 * κU * Aη ^ (m1 + a * (K' + 1)) * (NV * f) ^ t)
    (hV : NV * (s4 * κE) = s3 * κU * Aη ^ m1)
    (hχω : χω = sω * Aω) (hχη : χη = sη * Aη)
    (hX1 : ND * X = χω ^ (b * K') * (f ^ t * ΦR))
    (hX2 : NC * X = χη ^ (a * K') * ((NV * f) ^ t * ΦT)) :
    ∃ ε, IsSign ε ∧ χω ^ b * ΦT = ε * NV * χη ^ a * ΦR := by
  have e1 := h1s.mul_self
  have e2 := h2s.mul_self
  have e3 := h3s.mul_self
  have e4 := h4s.mul_self
  have eω := hsω.mul_self
  have eη := hsη.mul_self
  have hAω : Aω = sω * χω := by rw [hχω, ← mul_assoc, eω, one_mul]
  have hAη : Aη = sη * χη := by rw [hχη, ← mul_assoc, eη, one_mul]
  set N := b * (K' + 1) with hN
  set N' := a * (K' + 1) with hN'
  have sa : (sω ^ N) * (sω ^ N) = 1 := by rw [← mul_pow, eω, one_pow]
  have sb : (sη ^ N') * (sη ^ N') = 1 := by rw [← mul_pow, eη, one_pow]
  -- the inner coefficient relation
  have hV' : κU * Aη ^ m1 = s3 * s4 * NV * κE := by
    linear_combination (-s3) * hV + (-(κU * Aη ^ m1)) * e3
  have hcross : NC * (ND * G) = ND * (NC * G) := by ring
  rw [hS, hC] at hcross
  have hcancel : (κE * f ^ t) * (NC * s1 * Aω ^ N) =
      (κE * f ^ t) * (ND * s2 * s3 * s4 * NV ^ (t + 1) * Aη ^ N') := by
    have h := hcross
    rw [pow_add, mul_pow] at h
    linear_combination h + (ND * s2 * Aη ^ N' * NV ^ t * f ^ t) * hV'
  have hκf : κE * f ^ t ≠ 0 := mul_ne_zero hκE0 (pow_ne_zero _ hf0)
  have E1 := mul_left_cancel₀ hκf hcancel
  have hωN : Aω ^ N = sω ^ N * χω ^ N := by rw [hAω, mul_pow]
  have hηN : Aη ^ N' = sη ^ N' * χη ^ N' := by rw [hAη, mul_pow]
  set u := s1 * sω ^ N * s2 * s3 * s4 * sη ^ N' with hu
  have E2 : NC * χω ^ N = u * ND * NV ^ (t + 1) * χη ^ N' := by
    rw [hωN, hηN] at E1
    have hs : (s1 * sω ^ N) * (s1 * sω ^ N) = 1 := by
      rw [show (s1 * sω ^ N) * (s1 * sω ^ N) = (s1 * s1) * (sω ^ N * sω ^ N) by ring, e1, sa,
        one_mul]
    linear_combination (s1 * sω ^ N) * E1 - (NC * χω ^ N) * hs
  have hfcancel : f ^ t * (NC * χω ^ (b * K') * ΦR) =
      f ^ t * (ND * χη ^ (a * K') * NV ^ t * ΦT) := by
    have h : NC * (ND * X) = ND * (NC * X) := by ring
    rw [hX1, hX2, mul_pow] at h
    linear_combination h
  have E3 := mul_left_cancel₀ (pow_ne_zero t hf0) hfcancel
  have E4 : NC * χω ^ N * ΦR = ND * χω ^ b * χη ^ (a * K') * NV ^ t * ΦT := by
    have : N = b * K' + b := by rw [hN]; ring
    rw [this, pow_add]
    linear_combination χω ^ b * E3
  rw [E2] at E4
  refine ⟨u, ?_, ?_⟩
  · exact ((((((h1s.mul (hsω.pow N)).mul h2s).mul h3s).mul h4s).mul (hsη.pow N')))
  · have hc : (ND * NV ^ t * χη ^ (a * K')) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hND0 (pow_ne_zero _ hNV0)) (pow_ne_zero _ hχη0)
    apply mul_left_cancel₀ hc
    have hN'' : N' = a * K' + a := by rw [hN']; ring
    rw [hN'', pow_add] at E4
    linear_combination (-1 : R) * E4

/-! ### The candidate corner identity -/

/-- **Candidate side of the corner identity.**  If the southeast interior of `C` consists of
`t` ribbons of the function `s_V`, then
`N_η(C) κ(s_{C ∘_η U}) = ± κ(s_U) (A B C)^{N_C - 1} (N_η(V) s_{V ∘_η U})^t`. -/
theorem candidate_corner_identity {η : MarkedInner} (hη : η.IsLegal) {C V : Diagram}
    (hC : IsConnectedSkew C) (hcard : 2 ≤ C.card) (hV : Plan.IsRibbon V) {t : ℕ}
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (ht : (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card = t) :
    ∃ s : Lambda, IsSign s ∧
      fullNormalizer η C * cellSchur (CornerGluing.diagramInterior (η.compose C)) =
        s * cellSchur (CornerGluing.diagramInterior η.E) *
          (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ (span C - 1) *
          (fullNormalizer η V * cellSchur (η.compose V)) ^ t := by
  have hc := toCornerMark_isLegal hη
  have hint : CornerGluing.IsSkew (CornerGluing.diagramInterior C) :=
    CornerGluing.IsSkew.interior hC.1
  have hcs := CornerGluing.card_eq_span_add_interior hC.1
  have hspC : 1 ≤ CornerGluing.span C := Finset.card_pos.2 (hC.2.1.image CornerGluing.content)
  have hF := hc.corner_transport hC hcard
  rw [cornerCellSchur_eq, toCornerMark_compose] at hF
  have hch : (toCornerMark η).childProduct hc C hC.1 =
      ∏ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
        cellSchur (η.compose Z) := childProduct_eq hc hC.1
  have hconn : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      IsConnectedSkew Z :=
    fun Z hZ => CornerGluing.isConnectedSkew_component hint hZ
  have hVc : IsConnectedSkew V := hV.1
  -- the data of the components
  have hrow : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      (Z.image Prod.fst).card = numRows V := fun Z hZ =>
    numRows_eq_of_cellSchur_eq (hconn Z hZ) hVc (hcomp Z hZ).2
  have hcol : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      (Z.image Prod.snd).card = numCols V := fun Z hZ => by
    rw [← numCols_eq_image_snd]
    exact numCols_eq_of_cellSchur_eq (hconn Z hZ) hVc (hcomp Z hZ).2
  have hspan : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      CornerGluing.span Z = span V :=
    fun Z hZ => span_eq_of_cellSchur_eq (hconn Z hZ) hVc (hcomp Z hZ).2
  have hcz : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C), Z.card = span V :=
    fun Z hZ => by rw [(hcomp Z hZ).1.2]; exact hspan Z hZ
  have hr' : ((CornerGluing.diagramInterior C).image Prod.fst).card = t * numRows V := by
    rw [← CornerGluing.sum_component_rows hint, Finset.sum_congr rfl hrow]
    simp [ht]
  have hc' : ((CornerGluing.diagramInterior C).image Prod.snd).card = t * numCols V := by
    rw [← CornerGluing.sum_component_cols hint, Finset.sum_congr rfl hcol]
    simp [ht]
  have hs' : CornerGluing.span (CornerGluing.diagramInterior C) = t * span V := by
    rw [← CornerGluing.sum_component_spans hint, Finset.sum_congr rfl hspan]
    simp [ht]
  have hk' : (CornerGluing.diagramInterior C).card = t * span V := by
    rw [CornerGluing.card_eq_sum_edgeComponents, Finset.sum_congr rfl hcz]
    simp [ht]
  -- the child product
  have hfun : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      cellSchur (η.compose Z) = cellSchur (η.compose V) := fun Z hZ =>
    SkewGluing.olsonHarrisComposition η hη Z V (hconn Z hZ) hVc (hcomp Z hZ).2
  have hchild : (toCornerMark η).childProduct hc C hC.1 = cellSchur (η.compose V) ^ t := by
    rw [hch, Finset.prod_congr rfl hfun]
    simp [ht]
  obtain ⟨s, hs, hN⟩ := normalizer_mul_transport hη hC hcard
  have hE := hc.interiorSchur_single_normalization
  rw [cornerCellSchur_eq] at hE
  have hE' : cellSchur (CornerGluing.diagramInterior η.E) =
      (toCornerMark η).normalTheta hc * (toCornerMark η).normalC hc := hE
  have hNV : fullNormalizer η V =
      (-1) ^ signExponent η V * (normalizerRow η ^ (span V - numRows V) *
        normalizerColumn η ^ (span V - numCols V)) := by
    unfold fullNormalizer normalizationFactor
    rw [hV.2, Nat.sub_self, pow_zero, mul_one]
  have hrV : numRows V ≤ span V := by
    rw [← hV.2]; exact Finset.card_image_le
  have hcV : numCols V ≤ span V := by
    rw [← hV.2, numCols_eq_image_snd]; exact Finset.card_image_le
  have hspan : span C = CornerGluing.span C := rfl
  refine ⟨s * ((-1) ^ signExponent η V) ^ t, ?_, ?_⟩
  · exact hs.mul ((IsSign.neg_one.pow _).pow _)
  · have hspan : span C = CornerGluing.span C := rfl
    have hr1 : t * numRows V ≤ t * span V := Nat.mul_le_mul_left _ hrV
    have hc1 : t * numCols V ≤ t * span V := Nat.mul_le_mul_left _ hcV
    have m1 : t * (span V - numRows V) = t * span V - t * numRows V := Nat.mul_sub _ _ _
    have m2 : t * (span V - numCols V) = t * span V - t * numCols V := Nat.mul_sub _ _ _
    have e1 : C.card - 1 - t * numRows V = (span C - 1) + t * (span V - numRows V) := by omega
    have e2 : C.card - 1 - t * numCols V = (span C - 1) + t * (span V - numCols V) := by omega
    have e3 : C.card - t * span V = span C := by omega
    rw [hF, hchild, ← mul_assoc, hN, hr', hc', hs', hE', normalizerRow_eq hη,
      normalizerColumn_eq hη, normalizerDiagonal_eq hη, hNV, e1, e2, e3]
    simp only [mul_pow, ← pow_mul, pow_add]
    obtain ⟨k, hk⟩ : ∃ k, span C = k + 1 := ⟨span C - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel, normalizerRow_eq hη, normalizerColumn_eq hη]
    have hsq : ((-1 : Lambda)) ^ (t * signExponent η V * 2) = 1 := by
      rw [pow_mul, sq]; exact (IsSign.neg_one.pow _).mul_self
    linear_combination (-1 : Lambda) * (s * (toCornerMark η).normalTheta hc *
      (toCornerMark η).normalA hc ^ k *
      (toCornerMark η).normalA hc ^ (t * (span V - numRows V)) *
      (toCornerMark η).normalB hc ^ k * (toCornerMark η).normalB hc ^ (t * (span V - numCols V)) *
      (toCornerMark η).normalC hc * (toCornerMark η).normalC hc ^ k *
      cellSchur (MarkedInner.compose V η) ^ t) * hsq

/-! ### Weighted covariance as a hypothesis on a mark -/

/-- A mark `η` obeys the weighted law with multiplier `χ` and phase `ρ`: `χ` is `±ABC`, and
`V_{kp} Φ_η = χ^k Φ_η (p V_k + ρ δ_k)` for every `k ≥ 1`. -/
def WeightedCov (η : MarkedInner) (χ : Lambda) (ρ : ℚ) : Prop :=
  (∃ s : Lambda, IsSign s ∧
      χ = s * (normalizerRow η * normalizerColumn η * normalizerDiagonal η)) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ f : Lambda,
      wDeriv (k * η.period.toNat) (compositionMap η f) =
        χ ^ k * compositionMap η (mixedOp (η.period : ℚ) ρ k f)

/-- A legal mixed mark obeys the weighted law with `χ = mixedChi` and `ρ = s - t`
(`lem:mixed-covariance`). -/
theorem weightedCov_mixed {η : MarkedInner} (h : η.IsLegal) (hm : η.case.IsMixed) {s t : ℤ}
    (hph : η.dForm.IsPhases s t) : WeightedCov η (mixedChi η) ((s - t : ℤ) : ℚ) := by
  obtain ⟨-, hχ, hcov, -⟩ := mixed_covariance_paper h hm hph
  exact ⟨⟨(-1) ^ (-η.v.1).toNat, IsSign.neg_one.pow _, hχ⟩, hcov⟩

/-- A legal ordinary mark obeys the weighted law with `χ = ooChi` and `ρ = P - N_O`
(`lem:oo-covariance`). -/
theorem weightedCov_ordinary {η : MarkedInner} (h : η.IsLegal) (ho : η.IsOrdinary) :
    WeightedCov η (ooChi η) ((ordTheta η : ℤ) : ℚ) :=
  ⟨⟨(-1) ^ η.v.1.natAbs, IsSign.neg_one.pow _, ooChi_eq h ho⟩,
    fun _ hk f => oo_weighted_covariance h ho hk f⟩

theorem WeightedCov.ne_zero {η : MarkedInner} (hη : η.IsLegal) {χ : Lambda} {ρ : ℚ}
    (h : WeightedCov η χ ρ) : χ ≠ 0 := by
  obtain ⟨⟨s, hs, hχ⟩, -⟩ := h
  obtain ⟨hA, hB, hC⟩ := normalizers_ne_zero hη.readoutLegal
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  rw [hχ]
  exact mul_ne_zero hs0 (mul_ne_zero (mul_ne_zero hA hB) hC)

/-! ### The inner relation -/

/-- A ribbon has empty southeast interior. -/
theorem interior_ribbon {V : Diagram} (hV : Plan.IsRibbon V) :
    CornerGluing.diagramInterior V = ∅ := by
  have h := CornerGluing.card_eq_span_add_interior hV.1.1
  have h2 := hV.2
  have : (CornerGluing.diagramInterior V).card = 0 := by
    have : V.card = CornerGluing.span V := h2
    omega
  exact Finset.card_eq_zero.mp this

/-- **Top coefficient of the inner relation** `Φ_η(s_V) = 𝒩_V s_E`: comparing the derivatives at
the pivot of `s_E` gives `𝒩_V κ(s_E) = ± κ(s_U) (A B C)^{N_V - 1}`. -/
theorem ribbon_top_relation {η : MarkedInner} (hη : η.IsLegal) {V E : Diagram}
    (hV : Plan.IsRibbon V) (hE : IsConnectedSkew E) (m L : ℕ+) (hm : (m : ℕ) = span V)
    (hL : (L : ℤ) = (m : ℤ) * η.period + η.width) (hEL : (L : ℕ) = span E)
    (h : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur E) :
    ∃ s s' : Lambda, IsSign s ∧ IsSign s' ∧
      fullNormalizer η V * (s' * cellSchur (CornerGluing.diagramInterior E)) =
        s * cellSchur (CornerGluing.diagramInterior η.E) *
          (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ ((m : ℕ) - 1) := by
  obtain ⟨s, hs, hd⟩ := pderiv_top_image hη hV.1 m L hm hL
  rw [h, interior_ribbon hV, cellSchur_empty, map_one, mul_one] at hd
  have hNlow := fullNormalizer_mem_supported hη V
  have hN0 : pderiv L (fullNormalizer η V) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    apply notMem_vars_of_mem_supported' hNlow
    have : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have hLg : η.period.toNat ≤ (L : ℕ) := by
      have hm1 : 1 ≤ (m : ℤ) := by exact_mod_cast m.pos
      have hw := hη.2.2.1.2
      have : (η.period : ℤ) ≤ L := by rw [hL]; nlinarith [Int.natCast_nonneg η.width]
      omega
    simp only [Set.mem_ofPred_eq, not_lt]
    exact hLg
  have hc := CornerGluing.pderiv_cellSchur_corner (D := E) hE L hEL
  rw [Derivation.leibniz, hN0] at hd
  simp only [smul_eq_mul, mul_zero, add_zero] at hd
  rw [← cellSchur_eq_corner hE, ← skewCellSchur_eq_corner
    (CornerGluing.IsSkew.interior hE.1)] at hc
  rw [hc] at hd
  refine ⟨s, (-1) ^ ((E.image Prod.fst).card - 1), hs, IsSign.neg_one.pow _, ?_⟩
  rw [← hd]

/-! ### `prop:exact-high-identity` -/

/-- The first generator is sent to the inner function. -/
theorem compositionMap_X_one (η : MarkedInner) :
    compositionMap η (X 1) = cellSchur η.E := by
  rw [compositionMap_X]
  unfold modifiedGen
  have : rowComposite η ((1 : ℕ+) : ℕ) = η.compose {(0, 0)} := by
    unfold rowComposite
    congr 1
  simp only [PNat.one_coe, Nat.sub_self, pow_zero, one_mul] at this ⊢
  rw [this, cellSchur_compose_single]

/-- **`prop:exact-high-identity`.**  Let `ω`, `η` be legal marks obeying the weighted law with
multipliers `χ_ω`, `χ_η`, and `F = D ∘_ω E`, `H = C ∘_η U` Schur-equal composites with
`b p = a q`.  Let `D` have a discrete interior of `t ≥ 1` cells and `|D| ... N_D = 1 + b K`,
let the interior of `C` consist of `t` ribbons of the function `s_V`, `N_C = m + a K`, and
`s_E = s_{V ∘_η U}`, `N_E = m q + u`.  If `R`, `T` are the high quotients,
`h_1^t R = (p V_{b(K-1)} + ρ_ω δ_{b(K-1)}) s_D` and
`s_V^t T = (q V_{a(K-1)} + ρ_η δ_{a(K-1)}) s_C`, then
`χ_ω^b Φ_η(T) = ε 𝒩_V χ_η^a Φ_ω(R)` with `ε = ±1`. -/
theorem exact_high_identity {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hcω : WeightedCov ω χω ρω) (hcη : WeightedCov η χη ρη)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hpar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    {a b K t : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hK : 2 ≤ K) (ht1 : 1 ≤ t)
    (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hDd : CornerGluing.HasDiscreteInterior D)
    (hDt : (CornerGluing.diagramInterior D).card = t) (hND : span D = 1 + b * K)
    (hV : Plan.IsRibbon V)
    (hcomp : ∀ Z ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C),
      Plan.IsRibbon Z ∧ cellSchur Z = cellSchur V)
    (hCt : (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).card = t)
    (hNC : span C = span V + a * K)
    (hE : cellSchur ω.E = cellSchur (η.compose V))
    (hL : span ω.E = span V * η.period.toNat + η.width)
    {R T : Lambda}
    (hR : X 1 ^ t * R = mixedOp (ω.period : ℚ) ρω (b * (K - 1)) (cellSchur D))
    (hT : cellSchur V ^ t * T = mixedOp (η.period : ℚ) ρη (a * (K - 1)) (cellSchur C)) :
    ∃ ε : Lambda, IsSign ε ∧
      χω ^ b * compositionMap η T =
        ε * fullNormalizer η V * χη ^ a * compositionMap ω R := by
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hK' : 1 ≤ K' := by omega
  simp only [Nat.add_sub_cancel] at hR hT
  have hCcard : 2 ≤ C.card := by
    have h1 := CornerGluing.card_eq_span_add_interior hC.1
    have h2 : 1 ≤ CornerGluing.span C := Finset.card_pos.2 (hC.2.1.image CornerGluing.content)
    have h3 : 1 ≤ (CornerGluing.diagramInterior C).card := by
      have : (CornerGluing.edgeComponents (CornerGluing.diagramInterior C)).Nonempty := by
        rw [← Finset.card_pos, hCt]; omega
      obtain ⟨Z, hZ⟩ := this
      obtain ⟨x, hx, -⟩ := CornerGluing.mem_edgeComponents.1 hZ
      exact Finset.card_pos.2 ⟨x, hx⟩
    omega
  -- the two corner identities
  obtain ⟨s1, h1s, hS⟩ := source_corner_identity hω hD hDd hDt ht1
  obtain ⟨s2, h2s, hCi⟩ := candidate_corner_identity hη hC hCcard hV hcomp hCt
  have hVc : IsConnectedSkew V := hV.1
  have hspV : 1 ≤ span V := Finset.card_pos.2 (hVc.2.1.image content)
  -- the inner relation
  have hΦV : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E := by
    rw [compositionMap_cellSchur hη hVc, hE]
  have hLpos : 0 < span ω.E := by
    rw [hL]
    have := hη.period_pos
    have : 1 ≤ η.period.toNat := by omega
    nlinarith
  obtain ⟨s3, s4, h3s, h4s, hVt⟩ := ribbon_top_relation hη hV (E := ω.E) hω.1.1
    ⟨span V, hspV⟩ ⟨span ω.E, hLpos⟩ rfl (by
      have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
      have : ((span ω.E : ℕ) : ℤ) = (span V : ℤ) * η.period.toNat + η.width := by
        exact_mod_cast hL
      rw [← hp]; exact_mod_cast this) rfl hΦV
  -- differentiate the parent
  have hkb : 1 ≤ b * K' := Nat.mul_pos hb hK'
  have hka : 1 ≤ a * K' := Nat.mul_pos ha hK'
  have hperiod : (a * K') * η.period.toNat = (b * K') * ω.period.toNat := by
    rw [mul_right_comm, ← hℓ]; ring
  have hmul : ∀ {n : ℕ} {N f : Lambda}, wDeriv n N = 0 → wDeriv n (N * f) = N * wDeriv n f :=
    fun {n N f} h => by rw [Derivation.leibniz, h]; simp
  have hf : cellSchur ω.E = cellSchur (η.compose V) := hE
  set X' := wDeriv ((b * K') * ω.period.toNat) (cellSchur (ω.compose D)) with hX'
  have hX1 : fullNormalizer ω D * X' =
      χω ^ (b * K') * (cellSchur ω.E ^ t * compositionMap ω R) := by
    have e1 := hcω.2 (b * K') hkb (cellSchur D)
    rw [compositionMap_cellSchur hω hD, hmul (vKilled_fullNormalizer hω D _ (by omega))] at e1
    rw [hX', e1, ← hR, map_mul, map_pow, compositionMap_X_one]
  have hX2 : fullNormalizer η C * X' =
      χη ^ (a * K') * ((fullNormalizer η V * cellSchur ω.E) ^ t * compositionMap η T) := by
    have e2 := hcη.2 (a * K') hka (cellSchur C)
    rw [compositionMap_cellSchur hη hC, hmul (vKilled_fullNormalizer hη C _ (by omega))] at e2
    rw [hX', ← hperiod, hpar, e2, ← hT, map_mul, map_pow, compositionMap_cellSchur hη hVc, hf]
  have hND : span D = 1 + b * (K' + 1) := hND
  rw [hND, Nat.add_sub_cancel_left] at hS
  have hspC : span C = span V + a * (K' + 1) := hNC
  have hspV' : span V = (span V - 1) + 1 := by omega
  have hCi' : span C - 1 = (span V - 1) + a * (K' + 1) := by omega
  rw [hCi'] at hCi
  have hint : cellSchur (CornerGluing.diagramInterior (ω.compose D)) =
      cellSchur (CornerGluing.diagramInterior (η.compose C)) := by
    have := interiorSchur_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
      (hη.isConnectedSkew_compose hC) hpar
    rwa [cornerCellSchur_eq, cornerCellSchur_eq] at this
  have hκE0 : cellSchur (CornerGluing.diagramInterior ω.E) ≠ 0 :=
    Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hω.1.1.1)
  have hf0 : cellSchur ω.E ≠ 0 := Plan.MarkFacts.cellSchur_ne_zero hω.1.1.1
  obtain ⟨sω, hsω, hχω⟩ := hcω.1
  obtain ⟨sη, hsη, hχη⟩ := hcη.1
  rw [← hf] at hCi
  have hVt' : fullNormalizer η V * (s4 * cellSchur (CornerGluing.diagramInterior ω.E)) =
      s3 * cellSchur (CornerGluing.diagramInterior η.E) *
        (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ (span V - 1) := hVt
  rw [← hint] at hCi
  obtain ⟨ε, hε, hres⟩ := high_identity_algebra (a := a) (b := b) (K' := K') (m1 := span V - 1)
    (t := t) (ND := fullNormalizer ω D) (NC := fullNormalizer η C) (NV := fullNormalizer η V)
    (G := cellSchur (CornerGluing.diagramInterior (ω.compose D)))
    (κE := cellSchur (CornerGluing.diagramInterior ω.E))
    (κU := cellSchur (CornerGluing.diagramInterior η.E)) (f := cellSchur ω.E)
    (Aω := normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω)
    (Aη := normalizerRow η * normalizerColumn η * normalizerDiagonal η)
    (ΦR := compositionMap ω R) (ΦT := compositionMap η T)
    (X := wDeriv ((b * K') * ω.period.toNat) (cellSchur (ω.compose D)))
    h1s h2s h3s h4s hsω hsη
    (SkewMarkedFactor.fullNormalizer_ne_zero hω D) (SkewMarkedFactor.fullNormalizer_ne_zero hη V)
    (hcη.ne_zero hη) hκE0 hf0 hS hCi hVt' hχω hχη hX1 hX2
  exact ⟨ε, hε, hres⟩

/-! ### Common content -/

theorem IsSign.isPrimitiveIntegral {s : Lambda} (hs : IsSign s) : IsPrimitiveIntegral s := by
  rcases hs with rfl | rfl
  · exact isPrimitiveIntegral_one
  · exact isPrimitiveIntegral_one.neg

/-- The three normalizers of a legal mark have primitive integral coefficients. -/
theorem isPrimitiveIntegral_normalizers {η : MarkedInner} (hη : η.IsLegal) :
    IsPrimitiveIntegral (normalizerRow η) ∧ IsPrimitiveIntegral (normalizerColumn η) ∧
      IsPrimitiveIntegral (normalizerDiagonal η) :=
  ⟨isPrimitiveIntegral_cellSchur hη.isSkew_W, isPrimitiveIntegral_cellSchur hη.isSkew_hatMarkFin,
    isPrimitiveIntegral_cellSchur hη.isSkew_hatMiddleFin⟩

/-- The multiplier of a weighted law is primitive. -/
theorem WeightedCov.isPrimitiveIntegral {η : MarkedInner} (hη : η.IsLegal) {χ : Lambda} {ρ : ℚ}
    (h : WeightedCov η χ ρ) : IsPrimitiveIntegral χ := by
  obtain ⟨⟨s, hs, hχ⟩, -⟩ := h
  obtain ⟨hA, hB, hC⟩ := isPrimitiveIntegral_normalizers hη
  rw [hχ]
  exact hs.isPrimitiveIntegral.mul ((hA.mul hB).mul hC)

/-- The complete normalizer of a legal mark is primitive. -/
theorem isPrimitiveIntegral_fullNormalizer {η : MarkedInner} (hη : η.IsLegal) (D : Diagram) :
    IsPrimitiveIntegral (fullNormalizer η D) := by
  obtain ⟨hA, hB, hC⟩ := isPrimitiveIntegral_normalizers hη
  unfold fullNormalizer normalizationFactor
  exact (isPrimitiveIntegral_neg_one_pow _).mul (((hA.pow _).mul (hB.pow _)).mul (hC.pow _))

/-- **Common content** (`prop:exact-high-identity`).  If `R = g' R₀`, `T = g T₀` with `R₀`, `T₀`
primitive integral and `g, g' > 0`, then the exact identity `χ_ω^b Φ_η(T) = ε 𝒩_V χ_η^a Φ_ω(R)`
forces `g = g'`: the contents of `R` and `T` agree.  Primitive triangularity of the maps
(`compositionMap_isPrimitiveIntegral`) and Gauss's lemma are the only inputs. -/
theorem content_eq_of_identity {ω η : MarkedInner} (hη : η.IsLegal) (hω : ω.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hcω : WeightedCov ω χω ρω) (hcη : WeightedCov η χη ρη)
    {V : Diagram} {a b : ℕ} {ε : Lambda} (hε : IsSign ε)
    {R₀ T₀ : Lambda} (hR₀ : IsPrimitiveIntegral R₀) (hT₀ : IsPrimitiveIntegral T₀) {g g' : ℚ}
    (hg : 0 < g) (hg' : 0 < g')
    (hid : χω ^ b * compositionMap η (g • T₀) =
      ε * fullNormalizer η V * χη ^ a * compositionMap ω (g' • R₀)) : g = g' := by
  have hP : IsPrimitiveIntegral (χω ^ b * compositionMap η T₀) :=
    ((hcω.isPrimitiveIntegral hω).pow b).mul (compositionMap_isPrimitiveIntegral hη hT₀)
  have hQ : IsPrimitiveIntegral (ε * fullNormalizer η V * χη ^ a * compositionMap ω R₀) :=
    ((hε.isPrimitiveIntegral.mul (isPrimitiveIntegral_fullNormalizer hη V)).mul
      ((hcη.isPrimitiveIntegral hη).pow a)).mul (compositionMap_isPrimitiveIntegral hω hR₀)
  have h2 : (g / g') • (χω ^ b * compositionMap η T₀) =
      ε * fullNormalizer η V * χη ^ a * compositionMap ω R₀ := by
    rw [map_smul, map_smul] at hid
    have hg0 : g' ≠ 0 := hg'.ne'
    have e : g' • (ε * fullNormalizer η V * χη ^ a * compositionMap ω R₀) =
        g • (χω ^ b * compositionMap η T₀) := by
      rw [mul_smul_comm, mul_smul_comm] at hid
      exact hid.symm
    have := congrArg (fun x => g'⁻¹ • x) e
    simp only [smul_smul, inv_mul_cancel₀ hg0, one_smul] at this
    rw [this, div_eq_inv_mul]
  rcases eq_one_or_neg_one_of_smul hQ hP h2 with h | h
  · field_simp at h; linarith
  · exfalso
    have : 0 < g / g' := div_pos hg hg'
    linarith

/-! ### Absolute top coefficients -/

/-- The top pivot coefficient of a generator image:
`∂_{h_{jp+w}} Φ_η(h_j) = ± κ(s_E) (A B C)^{j-1}`. -/
theorem pderiv_pivot_generator {η : MarkedInner} (hη : η.IsLegal) (j L : ℕ+)
    (hL : (L : ℤ) = (j : ℤ) * η.period + η.width) :
    ∃ s : Lambda, IsSign s ∧
      pderiv L (compositionMap η (X j)) =
        s * cellSchur (CornerGluing.diagramInterior η.E) *
          (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ ((j : ℕ) - 1) := by
  have hc := toCornerMark_isLegal hη
  have h := hc.pderiv_modifiedGenerator_top j L hL
  have hX : (toCornerMark η).modifiedCompositionMap hc (X j) =
      (toCornerMark η).modifiedGenerator hc j := bind₁_X_right _ _
  have hE := hc.interiorSchur_single_normalization
  rw [cornerCellSchur_eq] at hE
  have hE' : cellSchur (CornerGluing.diagramInterior η.E) =
      (toCornerMark η).normalTheta hc * (toCornerMark η).normalC hc := hE
  rw [compositionMap_eq_modified hη, hX, toCornerMark_compose] at *
  refine ⟨(-1) ^ (((η.compose (CornerGluing.horizontalRow j)).image Prod.fst).card - 1),
    IsSign.neg_one.pow _, ?_⟩
  rw [h, hE', normalizerRow_eq hη, normalizerColumn_eq hη, normalizerDiagonal_eq hη]
  obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by have := j.pos; omega⟩
  rw [hk, Nat.add_sub_cancel]
  ring

/-- A weighted homogeneous polynomial of weight `n` uses only generators of index at most `n`,
and its derivative in `h_n` is its coefficient at the monomial `h_n`. -/
theorem homogeneous_top {R : Lambda} {n : ℕ+} (hR : IsWeightedHomogeneous degWeight R (n : ℕ)) :
    R ∈ supported ℚ {k : ℕ+ | k ≤ n} ∧
      pderiv n R = C (R.coeff (Finsupp.single n 1)) := by
  have hw : ∀ m ∈ R.support, Finsupp.weight degWeight m = n := fun m hm =>
    hR (mem_support_iff.mp hm)
  refine ⟨?_, ?_⟩
  · rw [mem_supported]
    intro k hk
    obtain ⟨m, hm, hkm⟩ := (mem_vars_iff_mem_support _).mp hk
    have h1 := hw m hm
    have h2 : (k : ℕ) ≤ Finsupp.weight degWeight m := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      have : k ∈ m.support := hkm
      calc (k : ℕ) ≤ m k * (k : ℕ) := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero
            (Finsupp.mem_support_iff.mp this))
        _ = degWeight k * m k := by simp [degWeight, mul_comm]
        _ ≤ _ := Finset.single_le_sum (f := fun i => m i • degWeight i) (fun _ _ => Nat.zero_le _)
            this |>.trans' (by simp [smul_eq_mul, mul_comm])
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    have : (k : ℕ) ≤ n := h1 ▸ h2
    exact this
  · ext m
    rw [coeff_pderiv, coeff_C]
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hc : (R.coeff (m + Finsupp.single n 1)) = 0
      · rw [hc]; simp
        intro h; exact absurd h.symm hm
      · have hs : m + Finsupp.single n 1 ∈ R.support := mem_support_iff.mpr hc
        have h1 := hw _ hs
        rw [map_add] at h1
        have h2 : Finsupp.weight degWeight (Finsupp.single n 1) = (n : ℕ) := by
          simp [Finsupp.weight_apply, Finsupp.sum_single_index, degWeight]
        have h3 : Finsupp.weight degWeight m = 0 := by omega
        exfalso
        apply hm
        ext k
        by_contra hk
        have : k ∈ m.support := Finsupp.mem_support_iff.mpr hk
        have hpos : 0 < Finsupp.weight degWeight m := by
          rw [Finsupp.weight_apply, Finsupp.sum]
          exact Finset.sum_pos' (fun _ _ => Nat.zero_le _)
            ⟨k, this, by simp [degWeight, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)]⟩
        omega

/-! ### Equal absolute top coefficients -/

theorem WeightedCov.mem_supported {η : MarkedInner} (hη : η.IsLegal) {χ : Lambda} {ρ : ℚ}
    (h : WeightedCov η χ ρ) : χ ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η.period.toNat} := by
  obtain ⟨⟨s, hs, hχ⟩, -⟩ := h
  obtain ⟨h1, h2, h3⟩ := normalizers_mem_supported hη
  rw [hχ]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ h1 h2) h3)
  rcases hs with rfl | rfl
  · exact Subalgebra.one_mem _
  · exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)

theorem pderiv_eq_zero_of_supported_lt {f : Lambda} {d : ℕ}
    (hf : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < d})
    {L : ℕ+} (hL : d ≤ (L : ℕ)) : pderiv L f = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  apply notMem_vars_of_mem_supported' hf
  simp only [Set.mem_ofPred_eq, not_lt]
  exact hL

theorem pderiv_pow_eq_zero {L : ℕ+} {a : Lambda} (ha : pderiv L a = 0) (k : ℕ) :
    pderiv L (a ^ k) = 0 := by
  rw [Derivation.leibniz_pow, ha]; simp

/-- The derivative at the pivot `h_{Jq+u}` of the image of a homogeneous polynomial of weight
`J` is its coefficient at `h_J` times `± κ(s_U) (A B C)^{J-1}`. -/
theorem pderiv_image_homogeneous {η : MarkedInner} (hη : η.IsLegal) {T : Lambda} {J L : ℕ+}
    (hT : IsWeightedHomogeneous degWeight T (J : ℕ))
    (hL : (L : ℤ) = (J : ℤ) * η.period + η.width) :
    ∃ s : Lambda, IsSign s ∧
      pderiv L (compositionMap η T) =
        s * cellSchur (CornerGluing.diagramInterior η.E) *
          (normalizerRow η * normalizerColumn η * normalizerDiagonal η) ^ ((J : ℕ) - 1) *
          C (T.coeff (Finsupp.single J 1)) := by
  obtain ⟨c, d, -, hc, hd, -, -, hform⟩ := compositionMap_primitive_form hη
  obtain ⟨hTs, hTd⟩ := homogeneous_top hT
  have hLpv : L = pv (periodPNat η hη) η.width J := by
    apply PNat.eq
    have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have : ((L : ℕ) : ℤ) = (J : ℤ) * η.period.toNat + η.width := by rw [hp]; exact hL
    simp only [pv_coe, periodPNat_coe]
    exact_mod_cast this
  subst hLpv
  have h1 := pderiv_aeval_top hc hd J hTs
  rw [← hform, hTd, ← hform] at h1
  have hX : pderiv (pv (periodPNat η hη) η.width J) (compositionMap η (X J)) = c J := by
    rw [hform, aeval_X, map_add, Derivation.leibniz, pderiv_pv_low (hc J), pderiv_X_self,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported' (hd J) (by simp))]
    simp
  obtain ⟨s, hs, hp⟩ := pderiv_pivot_generator hη J _ hL
  refine ⟨s, hs, ?_⟩
  rw [h1, ← hX, hp]
  have hC : compositionMap η (C (T.coeff (Finsupp.single J 1))) =
      C (T.coeff (Finsupp.single J 1)) :=
    compositionMap_C η _
  rw [hC]
  ring

/-- The elimination step for the top coefficients. -/
theorem top_algebra {R : Type*} [CommRing R] [IsDomain R]
    {NV κE κU Aω Aη χω χη t r s3 s4 sT sR sω sη ε : R} {a b m1 : ℕ}
    (h3s : IsSign s3) (h4s : IsSign s4) (hsT : IsSign sT) (hsR : IsSign sR)
    (hsω : IsSign sω) (hsη : IsSign sη) (hε : IsSign ε)
    (hκU : κU ≠ 0) (hAω : Aω ≠ 0) (hAη : Aη ≠ 0)
    (hV : NV * (s4 * κE) = s3 * κU * Aη ^ m1)
    (hχω : χω = sω * Aω) (hχη : χη = sη * Aη)
    (h : χω ^ b * (sT * κU * Aη ^ (a + m1) * t) = ε * NV * χη ^ a * (sR * κE * Aω ^ b * r)) :
    ∃ e, IsSign e ∧ t = e * r := by
  have e3 := h3s.mul_self
  have e4 := h4s.mul_self
  have eT := hsT.mul_self
  have eω := hsω.mul_self
  have sω' : (sω ^ b) * (sω ^ b) = 1 := by rw [← mul_pow, eω, one_pow]
  have hc : (Aω ^ b * (κU * Aη ^ (a + m1))) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hAω) (mul_ne_zero hκU (pow_ne_zero _ hAη))
  refine ⟨sω ^ b * sT * (ε * sη ^ a * sR * s4 * s3), ?_, ?_⟩
  · exact ((hsω.pow b).mul hsT).mul ((((hε.mul (hsη.pow a)).mul hsR).mul h4s).mul h3s)
  · apply mul_left_cancel₀ hc
    rw [hχω, hχη, mul_pow, mul_pow] at h
    have hV' : NV * κE = s4 * s3 * κU * Aη ^ m1 := by
      linear_combination s4 * hV - (NV * κE) * e4 + 0 * e3
    have sq : (sω ^ b * sT) * (sω ^ b * sT) = 1 := by
      rw [show (sω ^ b * sT) * (sω ^ b * sT) = (sω ^ b * sω ^ b) * (sT * sT) by ring, sω', eT,
        one_mul]
    have key : (sω ^ b * sT) * (Aω ^ b * (κU * Aη ^ (a + m1)) * t) =
        (ε * sη ^ a * sR * s4 * s3) * (Aω ^ b * (κU * Aη ^ (a + m1)) * r) := by
      rw [pow_add]
      linear_combination h + (ε * sη ^ a * sR * Aη ^ a * Aω ^ b * r) * hV'
    linear_combination (sω ^ b * sT) * key - (Aω ^ b * (κU * Aη ^ (a + m1)) * t) * sq

/-- **Equal absolute top coefficients** (`prop:exact-high-identity`).  Let `R`, `T` be homogeneous
of weights `b + 1` and `a + N_V`, and let them satisfy the exact identity
`χ_ω^b Φ_η(T) = ε 𝒩_V χ_η^a Φ_ω(R)`.  The inner relation `Φ_η(s_V) = 𝒩_V s_E` and the pivot
count `N_E = p + w = N_V q + u`, `b p = a q` then give `[h_{a+N_V}] T = ± [h_{b+1}] R`. -/
theorem top_coeff_eq {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {χω χη : Lambda} {ρω ρη : ℚ} (hcω : WeightedCov ω χω ρω) (hcη : WeightedCov η χη ρη)
    {V : Diagram} (hV : Plan.IsRibbon V) {a b : ℕ} (hℓ : b * ω.period.toNat = a * η.period.toNat)
    (hL : span ω.E = span V * η.period.toNat + η.width)
    (hΦV : compositionMap η (cellSchur V) = fullNormalizer η V * cellSchur ω.E)
    {R T : Lambda} (JR JT : ℕ+) (hJR : (JR : ℕ) = b + 1) (hJT : (JT : ℕ) = a + span V)
    (hR : IsWeightedHomogeneous degWeight R (JR : ℕ))
    (hT : IsWeightedHomogeneous degWeight T (JT : ℕ)) {ε : Lambda} (hε : IsSign ε)
    (hid : χω ^ b * compositionMap η T = ε * fullNormalizer η V * χη ^ a * compositionMap ω R) :
    ∃ e : ℚ, (e = 1 ∨ e = -1) ∧
      T.coeff (Finsupp.single JT 1) = e * R.coeff (Finsupp.single JR 1) := by
  have hVc : IsConnectedSkew V := hV.1
  have hspV : 1 ≤ span V := Finset.card_pos.2 (hVc.2.1.image content)
  have hpω := hω.period_pos
  have hpη := hη.period_pos
  have hwω := hω.2.2.1.2
  have hwη := hη.2.2.1.2
  have hLω : span ω.E = ω.period.toNat + ω.width := by
    have := hω.1.span_eq
    omega
  have hLpos : 0 < span ω.E + b * ω.period.toNat := by omega
  set L : ℕ+ := ⟨span ω.E + b * ω.period.toNat, hLpos⟩ with hLdef
  have hLη : (L : ℤ) = (JT : ℤ) * η.period + η.width := by
    have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hpη.le
    have : (L : ℕ) = JT * η.period.toNat + η.width := by
      rw [hLdef]; simp only [PNat.mk_coe]
      rw [hJT, hL, hℓ]; ring
    rw [← hp]; exact_mod_cast this
  have hLω' : (L : ℤ) = (JR : ℤ) * ω.period + ω.width := by
    have hp : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hpω.le
    have : (L : ℕ) = JR * ω.period.toNat + ω.width := by
      rw [hLdef]; simp only [PNat.mk_coe]
      rw [hJR, hLω]; ring
    rw [← hp]; exact_mod_cast this
  have hLge1 : ω.period.toNat ≤ (L : ℕ) := by
    rw [hLdef]; simp only [PNat.mk_coe]; omega
  have hLge2 : η.period.toNat ≤ (L : ℕ) := by
    have : η.period.toNat ≤ span ω.E := by rw [hL]; nlinarith
    rw [hLdef]; simp only [PNat.mk_coe]; omega
  have hd := congrArg (pderiv L) hid
  have hmul : ∀ {u f : Lambda}, pderiv L u = 0 → pderiv L (u * f) = u * pderiv L f :=
    fun {u f} h => by rw [Derivation.leibniz, h]; simp
  have hχω0 : ∀ n : ℕ, pderiv L (χω ^ n) = 0 := fun n =>
    pderiv_pow_eq_zero (pderiv_eq_zero_of_supported_lt (hcω.mem_supported hω) hLge1) n
  have hχη0 : ∀ n : ℕ, pderiv L (χη ^ n) = 0 := fun n =>
    pderiv_pow_eq_zero (pderiv_eq_zero_of_supported_lt (hcη.mem_supported hη) hLge2) n
  have hN0 : pderiv L (fullNormalizer η V) = 0 :=
    pderiv_eq_zero_of_supported_lt (fullNormalizer_mem_supported hη V) hLge2
  have hε0 : pderiv L ε = 0 := by rcases hε with rfl | rfl <;> simp
  have hRHS : pderiv L (ε * fullNormalizer η V * χη ^ a * compositionMap ω R) =
      ε * fullNormalizer η V * χη ^ a * pderiv L (compositionMap ω R) := by
    apply hmul
    simp only [Derivation.leibniz, hε0, hN0, hχη0 a]
    simp
  rw [hmul (hχω0 b), hRHS] at hd
  obtain ⟨sT, hsT, hT'⟩ := pderiv_image_homogeneous hη (J := JT) (L := L) hT hLη
  obtain ⟨sR, hsR, hR'⟩ := pderiv_image_homogeneous hω (J := JR) (L := L) hR hLω'
  rw [hT', hR'] at hd
  obtain ⟨sω, hsω, hχω⟩ := hcω.1
  obtain ⟨sη, hsη, hχη⟩ := hcη.1
  have hspV' : span V = (span V - 1) + 1 := by omega
  obtain ⟨s3, s4, h3s, h4s, hVt⟩ := ribbon_top_relation hη hV (E := ω.E) hω.1.1
    ⟨span V, hspV⟩ ⟨span ω.E, by omega⟩ rfl (by
      have hp : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hpη.le
      have : ((span ω.E : ℕ) : ℤ) = (span V : ℤ) * η.period.toNat + η.width := by
        exact_mod_cast hL
      rw [← hp]; exact_mod_cast this) rfl hΦV
  obtain ⟨hAω0, hBω0, hCω0⟩ := normalizers_ne_zero hω.readoutLegal
  obtain ⟨hAη0, hBη0, hCη0⟩ := normalizers_ne_zero hη.readoutLegal
  have hκU : cellSchur (CornerGluing.diagramInterior η.E) ≠ 0 :=
    Plan.MarkFacts.cellSchur_ne_zero (CornerGluing.IsSkew.interior hη.1.1.1)
  have hJT1 : (JT : ℕ) - 1 = a + (span V - 1) := by omega
  have hJR1 : (JR : ℕ) - 1 = b := by omega
  rw [hJT1, hJR1] at hd
  obtain ⟨e, he, hte⟩ := top_algebra (NV := fullNormalizer η V)
    (κE := cellSchur (CornerGluing.diagramInterior ω.E))
    (κU := cellSchur (CornerGluing.diagramInterior η.E))
    (Aω := normalizerRow ω * normalizerColumn ω * normalizerDiagonal ω)
    (Aη := normalizerRow η * normalizerColumn η * normalizerDiagonal η)
    (χω := χω) (χη := χη) (t := C (T.coeff (Finsupp.single JT 1)))
    (r := C (R.coeff (Finsupp.single JR 1))) (s3 := s3) (s4 := s4) (sT := sT) (sR := sR)
    (sω := sω) (sη := sη) (ε := ε) (a := a) (b := b) (m1 := span V - 1) h3s h4s hsT hsR hsω hsη
    hε hκU (mul_ne_zero (mul_ne_zero hAω0 hBω0) hCω0) (mul_ne_zero (mul_ne_zero hAη0 hBη0) hCη0)
    (by simpa using hVt) hχω hχη (by rw [hχω] at hd ⊢; exact hd)
  rcases he with rfl | rfl
  · exact ⟨1, Or.inl rfl, by
      have := hte
      rw [one_mul] at this
      simpa using C_injective _ _ this⟩
  · exact ⟨-1, Or.inr rfl, by
      have := hte
      rw [neg_one_mul, ← C_neg] at this
      simpa using C_injective _ _ this⟩

end SkewPeriodComparison
