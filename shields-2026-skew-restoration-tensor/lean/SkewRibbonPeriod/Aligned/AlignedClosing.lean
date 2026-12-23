-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/AlignedClosing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/AlignedClosing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/AlignedClosing.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.FullImage
import SkewRibbonPeriod.Reduction.IntegerExit
import SkewMarkedFactor.MixedReadout

/-!
# Closing the aligned reconstruction

Formalizes `shields-2026-skew-ribbon-period.tex`, "Aligned reconstruction before minimality"
(`app:aligned`): the closing step of `prop:aligned-reconstruction`, and its assembly from
`prop:full-image` and the three realization branches.

`realization_closing`: if the polynomial `P` of `prop:full-image` is `± s_J` for a connected `J`,
then `s_E = s_{J ∘_η U}` and `J` has span `k + b`.  Composing `J` through the fine mark gives
`Φ_η(s_J) = N s_{J ∘_η U}` with `N` below `q`, so the connected primes `s_E` and `s_{J ∘_η U}` are
associates, and primitivity makes them equal; the span law gives the span.

The three branches of the realization are named propositions, one per paper result, each under its
own case condition: `DistinctRealization` (`prop:distinct-realization`, distinct fine phases),
`NoncellRealization` (`prop:noncell-realization`, coincident phases or an empty fine mark, with a
noncell component of the fine outer interior), and `CellOnlyRealization` (the cell-only branch,
through `thm:cell-cut`).  `aligned_reconstruction` derives `AlignedReconstruction` from them.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- `P` is the function of an actual connected diagram, up to sign. -/
def CanonicalRealization (P : Lambda) : Prop :=
  ∃ J : Diagram, IsConnectedSkew J ∧ (P = cellSchur J ∨ P = -cellSchur J)

/-- The hypotheses of `prop:aligned-reconstruction` at area `n`. -/
def AlignedSetting (n : ℕ) (F H : Diagram) (χ' : Chart) : Prop :=
  JLower n ∧ (∀ G : Diagram, connectedClass (cellSchur F) G → ¬ HasProperLineInnerChart G) ∧
    F.card = n ∧ χ'.IsSourceMinimal H

/-- The fine mark has distinct phases. -/
def DistinctPhases (η : MarkedInner) : Prop := ∃ s t, η.IsPhases s t ∧ s ≠ t

/-- The fine outer interior has a component of at least two cells. -/
def NoncellInterior (χ' : Chart) : Prop :=
  ∃ Z ∈ edgeComponents (χ'.D.filter fun x => x + eCell ∈ χ'.D), 2 ≤ Z.card

/-- **`prop:distinct-realization`** (statement).  If the fine mark has distinct phases, the
polynomial `P` of `prop:full-image` is the canonically phased function of an actual connected
diagram. -/
def DistinctRealization : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → DistinctPhases χ'.ω → CanonicalRealization P

/-- **`prop:noncell-realization`** (statement).  If the fine phases are not distinct and the fine
outer interior has a noncell component, `P` is the canonically phased function of an actual
connected diagram. -/
def NoncellRealization : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → NoncellInterior χ' →
    CanonicalRealization P

/-- **The cell-only branch** (statement, through `thm:cell-cut`).  If the fine phases are not
distinct and every component of the fine outer interior is a cell, `P` is the canonically phased
function of an actual connected diagram. -/
def CellOnlyRealization : Prop :=
  ∀ (n : ℕ) (F H : Diagram) (χ χ' : Chart) (k b u : ℕ) (P L : Lambda) (R : ℕ+),
    AlignedSetting n F H χ' → FullImageHyp F H χ χ' k b u → (R : ℕ) = k + b →
    FullImageData χ χ' u P L R → ¬ DistinctPhases χ'.ω → ¬ NoncellInterior χ' →
    CanonicalRealization P

/-- **The closing step.**  A realization of `P` composes through the fine mark to `E`. -/
theorem realization_closing {F H : Diagram} {χ χ' : Chart} {k b u : ℕ} {P L : Lambda} {R : ℕ+}
    (hyp : FullImageHyp F H χ χ' k b u) (hdata : FullImageData χ χ' u P L R)
    {J : Diagram} (hJ : IsConnectedSkew J) (hPJ : P = cellSchur J ∨ P = -cellSchur J) :
    cellSchur χ.ω.E = cellSchur (χ'.ω.compose J) ∧ span J = k + b := by
  obtain ⟨hχ, hχ', -, -, -, -, -, -, hp, hw, hu, -, huq⟩ := hyp
  obtain ⟨-, -, -, -, -, hL0, -, hLlow, hΦP⟩ := hdata
  have hωl : χ.ω.IsLegal := hχ.2.2.2
  have hηl : χ'.ω.IsLegal := hχ'.2.2.2
  set η := χ'.ω with hη
  have hE : IsConnectedSkew χ.ω.E := hωl.1.1
  have hG : IsConnectedSkew (η.compose J) := hηl.isConnectedSkew_compose hJ
  have he : Prime (cellSchur χ.ω.E) := (irreducible_cellSchur_connected hE).prime
  have hg : Irreducible (cellSchur (η.compose J)) := irreducible_cellSchur_connected hG
  have hN0 := fullNormalizer_ne_zero hηl J
  have hNlow := fullNormalizer_mem_supported hηl J
  -- `±N s_{J∘U} = L s_E`
  have hid : fullNormalizer η J * cellSchur (η.compose J) = L * cellSchur χ.ω.E ∨
      -(fullNormalizer η J * cellSchur (η.compose J)) = L * cellSchur χ.ω.E := by
    have hc := compositionMap_cellSchur hηl hJ
    rcases hPJ with h | h
    · left; rw [← hc, ← h, hΦP]
    · right; rw [← hc, ← map_neg, ← h, hΦP]
  have hq : 0 < η.period.toNat := by have := hηl.period_pos; omega
  have hspanE : η.period.toNat ≤ span χ.ω.E := by
    have h1 := hωl.1.span_eq
    have h2 := hωl.period_pos
    have hpe : χ.ω.period = (k : ℤ) * η.period := hp
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · rw [h0] at hpe; simp at hpe; omega
      · exact h0
    have hq0 := hηl.period_pos
    have : η.period ≤ χ.ω.period := by
      rw [hpe]; nlinarith
    have hw0 : (0 : ℤ) ≤ χ.ω.widthZ := Int.natCast_nonneg _
    have hz : ((span χ.ω.E : ℕ) : ℤ) ≥ η.period := by rw [h1]; linarith
    omega
  have hnot : ¬ cellSchur χ.ω.E ∣ fullNormalizer η J := by
    refine not_dvd_of_genSpan_lt hN0 ?_
    have hlt : genSpan (fullNormalizer η J) < η.period.toNat := by
      refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.pred_lt hq.ne')
      have := mem_supported.1 hNlow (Finset.mem_coe.2 hk)
      simp only [Set.mem_ofPred_eq] at this
      exact Nat.le_pred_of_lt this
    set M : ℕ+ := ⟨span χ.ω.E, by omega⟩
    have hM : M ∈ (cellSchur χ.ω.E).vars := by
      rw [mem_vars_iff_degreeOf_ne_zero, degreeOf_cellSchur_span hE M rfl]
      exact one_ne_zero
    have := le_genSpan hM
    simp only [M, PNat.mk_coe] at this
    omega
  have hdvd : cellSchur χ.ω.E ∣ cellSchur (η.compose J) := by
    have h1 : cellSchur χ.ω.E ∣ fullNormalizer η J * cellSchur (η.compose J) := by
      rcases hid with h | h
      · rw [h]; exact dvd_mul_left _ _
      · rw [← neg_neg (fullNormalizer η J * _), h]; exact (dvd_mul_left _ _).neg_right
    exact (he.dvd_or_dvd h1).resolve_left hnot
  -- associates, hence equal by primitivity
  have hass : Associated (cellSchur χ.ω.E) (cellSchur (η.compose J)) :=
    he.irreducible.associated_of_dvd hg hdvd
  obtain ⟨v, hv⟩ := hass
  obtain ⟨r, hr⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 v.isUnit
  have hr0 : r ≠ 0 := by
    intro h0
    have := v.isUnit
    rw [hr.2, h0, C_0] at this
    exact not_isUnit_zero this
  have hsE : cellSchur χ.ω.E = cellSchur (η.compose J) := by
    refine eq_of_scaled_cellSchur hE.1 hG.1 hr0 one_ne_zero ?_
    rw [one_smul, ← hv, hr.2, smul_eq_C_mul, mul_comm]
  refine ⟨hsE, ?_⟩
  -- span law
  have hsp := span_eq_of_cellSchur_eq hE hG hsE
  have h1 := MarkedInner.span_compose hJ hηl
  have h2 := hωl.1.span_eq
  have hper : χ.ω.period = (k : ℤ) * η.period := hp
  have hq' : (η.period : ℤ) = (η.period.toNat : ℤ) := (Int.toNat_of_nonneg hηl.period_pos.le).symm
  have hwn : χ.ω.width = b * χ'.period.toNat + u := hw
  rw [hsp, h1, hper, hq'] at h2
  have e1 : ((χ.ω.width : ℕ) : ℤ) = (b : ℤ) * η.period.toNat + u := by
    rw [hwn]; push_cast; rfl
  have e2 : ((η.width : ℕ) : ℤ) = (u : ℤ) := by rw [hu]
  change ((span J : ℕ) : ℤ) * _ + ((η.width : ℕ) : ℤ) = _ * _ + ((χ.ω.width : ℕ) : ℤ) at h2
  rw [e1, e2] at h2
  have hqz : (0 : ℤ) < η.period.toNat := by exact_mod_cast hq
  have : ((span J : ℕ) : ℤ) = k + b := by
    have h3 : ((span J : ℕ) : ℤ) * η.period.toNat = ((k : ℤ) + b) * η.period.toNat := by
      linarith
    exact mul_right_cancel₀ hqz.ne' h3
  exact_mod_cast this

/-- The fine width is the coarse width modulo the fine period: the span law. -/
theorem width_mod_of_span {F H : Diagram} {χ χ' : Chart} {k : ℕ} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hF : χ.IsChartOf F) (hH : χ'.IsChartOf H)
    (hs : cellSchur F = cellSchur H) (hp : χ.period = k * χ'.period) :
    χ'.ω.width = χ.ω.width % χ'.period.toNat := by
  obtain ⟨hD, -, -, hω⟩ := hχ
  obtain ⟨hC, -, -, hη⟩ := hχ'
  have hFc : IsConnectedSkew χ.parent := hω.isConnectedSkew_compose hD
  have hHc : IsConnectedSkew χ'.parent := hη.isConnectedSkew_compose hC
  obtain ⟨t, rfl⟩ := hF
  obtain ⟨t', rfl⟩ := hH
  rw [cellSchur_translate, cellSchur_translate] at hs
  have hspan := span_eq_of_cellSchur_eq hFc hHc hs
  have h1 := MarkedInner.span_compose hD hω
  have h2 := MarkedInner.span_compose hC hη
  have hw2 := hη.2.2.1
  have hq0 : 0 < χ'.ω.period := hη.period_pos
  have hq' : (χ'.ω.period : ℤ) = (χ'.period.toNat : ℤ) := (Int.toNat_of_nonneg hq0.le).symm
  have hpe : χ.ω.period = (k : ℤ) * χ'.ω.period := hp
  have e3 : ((span (χ.ω.compose χ.D) : ℕ) : ℤ) = ((span (χ'.ω.compose χ'.D) : ℕ) : ℤ) := by
    have : span χ.parent = span χ'.parent := hspan
    exact_mod_cast this
  rw [h1, h2, hpe, hq'] at e3
  change _ + ((χ.ω.width : ℕ) : ℤ) = _ + ((χ'.ω.width : ℕ) : ℤ) at e3
  have hlt : χ'.ω.width < χ'.period.toNat := by
    have := hw2.2
    change ((χ'.ω.width : ℕ) : ℤ) < χ'.ω.period at this
    omega
  have e4 : χ.ω.width + span χ.D * k * χ'.period.toNat =
      χ'.ω.width + span χ'.D * χ'.period.toNat := by
    have : ((χ.ω.width + span χ.D * k * χ'.period.toNat : ℕ) : ℤ) =
        ((χ'.ω.width + span χ'.D * χ'.period.toNat : ℕ) : ℤ) := by
      push_cast; linarith
    exact_mod_cast this
  have := congrArg (· % χ'.period.toNat) e4
  simp only [Nat.add_mul_mod_self_right] at this
  rw [this, Nat.mod_eq_of_lt hlt]

/-- **`prop:aligned-reconstruction`**, from `prop:full-image` and the three realization branches. -/
theorem aligned_reconstruction (hD : DistinctRealization) (hN : NoncellRealization)
    (hC : CellOnlyRealization) : AlignedReconstruction := by
  intro n hJ F H χ χ' hline hs hn hχ hF hrib hχ' k hk hp
  set q := χ'.period.toNat
  set u := χ'.ω.width
  set b := χ.ω.width / q
  have hq : 0 < q := by
    have : 0 < χ'.ω.period := hχ'.1.2.2.2.period_pos
    change 0 < χ'.ω.period.toNat
    omega
  have hwmod : u = χ.ω.width % q := width_mod_of_span hχ hχ'.1 hF hχ'.2.1 hs hp
  have hw : χ.ω.width = b * q + u := by rw [hwmod]; exact (Nat.div_add_mod' _ _).symm
  have hbk : b < k := by
    have hw1 := hχ.2.2.2.2.2.1.2
    change ((χ.ω.width : ℕ) : ℤ) < χ.ω.period at hw1
    have hpe : χ.ω.period = (k : ℤ) * χ'.period := hp
    have hq' : (χ'.period : ℤ) = (q : ℤ) := (Int.toNat_of_nonneg hχ'.1.2.2.2.period_pos.le).symm
    rw [hpe, hq'] at hw1
    have : χ.ω.width < k * q := by exact_mod_cast hw1
    exact Nat.div_lt_of_lt_mul (by linarith)
  have huq : u < q := by rw [hwmod]; exact Nat.mod_lt _ hq
  have hyp : FullImageHyp F H χ χ' k b u :=
    ⟨hχ, hχ'.1, hF, hχ'.2.1, hs, hrib, hχ.2.1, hk, hp, hw, rfl, hbk, huq⟩
  obtain ⟨P, L, R, hR, hdata⟩ := full_image_data hyp
  have hset : AlignedSetting n F H χ' := ⟨hJ, hline, hn, hχ'⟩
  have hreal : CanonicalRealization P := by
    by_cases hdist : DistinctPhases χ'.ω
    · exact hD n F H χ χ' k b u P L R hset hyp hR hdata hdist
    · by_cases hnc : NoncellInterior χ'
      · exact hN n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
      · exact hC n F H χ χ' k b u P L R hset hyp hR hdata hdist hnc
  obtain ⟨J, hJc, hPJ⟩ := hreal
  obtain ⟨hsE, hspan⟩ := realization_closing hyp hdata hJc hPJ
  exact ⟨J, hJc, hspan, hsE⟩

end SkewRibbonPeriod
