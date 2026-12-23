/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MatchingHeadResidue

/-!
# Live-pole cap recognition from one matching head (`lem:ordinary-live-cap`)

`live_cap_assembly` with its residue branch produced by `live_cap_branch_one_of_heads`: the head of
`σ` matches the selected root, the other head of the pair and the extra source heads have zero
residue, and the source is a matching head whose multiplier specializes to its anchor output.
-/

open scoped BigOperators Matrix Polynomial

namespace SkewRestorationBash

open Polynomial
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (span rowSet colSet)
open SkewAreaInduction (PhysicalCoframeField physicalCoframe)

local notation "Kphys" => PhysicalCoframeField
variable {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))
local notation "Low" => markedCapLowerField w
local notation "incl" => algebraMap Low Kphys

/-- **`lem:ordinary-live-cap` through the one-occurrence branch.**  `live_cap_assembly` with its
residue branch built directly from the four residue facts: the source tensor `hF`, the cleared
residue `hH` of the live head with the quotient coframe `R σ₀ / g σ₀` and an input series `q` of
constant coefficient one, and the zero residue `hZ` of the other head. -/
theorem live_cap_flags_of_one_branch {r : ℕ} (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hwidth : ∀ σ, span (D σ) = w)
    (α : Low) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (R : Bool → PowerSeries Low) (S : PowerSeries Low)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (w + 1)), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries Low) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) (R false * R true))
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : Kphys))
    (σ₀ : Bool) (q : PowerSeries Low)
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α F (-coframeTensor w 1 S))
    (hH : HasClearedLiveMatrix (markedCapRawEval w) α (H σ₀)
      (-coframeTensor w ((↑(liveCapGaugeResidue α (B σ₀) (hz σ₀))⁻¹ : PowerSeries Low) * R σ₀) q))
    (hZ : HasClearedLiveMatrix (markedCapRawEval w) α (H (!σ₀)) 0)
    (hq : PowerSeries.constantCoeff q = 1) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s := by
  refine live_cap_assembly hw D hD hwidth α rows cols B hz hAB hBA R S hS hcoframe hcap F H hpair
    ?_ htrace
  exact .one σ₀ q hF hH hZ hq

/-- **`lem:ordinary-live-cap` for one matching head.**  The conclusion of `live_cap_assembly`
(columns proper, all but one full row) from head data: the head of `σ₀` matches the selected root,
its multiplier is the true-cap polynomial gauge and its anchor output is the connected coframe
`R σ₀`; the other head and the extra source heads have zero residue; the source is a matching
head whose multiplier specializes to its anchor output. -/
theorem live_cap_flags_of_one_head {r : ℕ} {I Is : Type*} [Fintype I] [DecidableEq I]
    [Fintype Is] [DecidableEq Is] (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hwidth : ∀ σ, span (D σ) = w)
    (α : Low) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (R : Bool → PowerSeries Low) (S : PowerSeries Low)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (w + 1)), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries Low) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) (R false * R true))
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : Kphys))
    -- the matching head of `σ₀`
    (σ₀ : Bool) (a : ℕ → Low) (rows' cols' : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows' (Sum.inr ()) = Fin.last w) (hc : cols' (Sum.inr ()) = 0) (B' : Matrix I I Low)
    (hAB' : (Shields.toeplitzLower a (w + 1)).submatrix (rows' ∘ Sum.inl) (cols' ∘ Sum.inl) * B' = 1)
    (hroot : liveSchurRoot a rows' cols' B' = α)
    (hgp : PowerSeries.constantCoeff
      (liveCapPolynomialGauge (livePhysicalLowerLetters w) (B σ₀) (hz σ₀) : PowerSeries Low[X]) = 1)
    (hHσ : H σ₀ = normalizedInverse (liveGauge w (markedCapRawEval w)
        (liveCapPolynomialGauge (livePhysicalLowerLetters w) (B σ₀) (hz σ₀)))
      (embeddedNegativeInverse rows' cols' (((affineHeadRaw w a).submatrix rows' cols').map
        (markedCapRawEval w))⁻¹))
    (hrσ : R σ₀ = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput cols'
      (B'.map (C : Low →+* Low[X]))
      (fun i => affineHeadRaw w a (rows' (Sum.inl i)) (cols' (Sum.inr ()))))))
    (hZ : HasClearedLiveMatrix (markedCapRawEval w) α (H (!σ₀)) 0)
    -- the source
    (as : ℕ → Low) (rowss colss : (Is ⊕ Unit) ↪ Fin (w + 1))
    (hrs : rowss (Sum.inr ()) = Fin.last w) (hcs : colss (Sum.inr ()) = 0) (Bs : Matrix Is Is Low)
    (hABs : (Shields.toeplitzLower as (w + 1)).submatrix (rowss ∘ Sum.inl) (colss ∘ Sum.inl) * Bs = 1)
    (hroots : liveSchurRoot as rowss colss Bs = α)
    (gs : (PowerSeries Low[X])ˣ) (hgs : PowerSeries.constantCoeff (gs : PowerSeries Low[X]) = 1)
    (hgrs : PowerSeries.map (evalRingHom α) (gs : PowerSeries Low[X]) =
      PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput colss
        (Bs.map (C : Low →+* Low[X]))
        (fun i => affineHeadRaw w as (rowss (Sum.inl i)) (colss (Sum.inr ()))))))
    (Fz : Mat Kphys) (hFz : HasClearedLiveMatrix (markedCapRawEval w) α Fz 0)
    (hFeq : F = normalizedInverse (liveGauge w (markedCapRawEval w) gs)
      (embeddedNegativeInverse rowss colss
        (((affineHeadRaw w as).submatrix rowss colss).map (markedCapRawEval w))⁻¹) + Fz)
    (hSdef : S = PowerSeries.map (evalRingHom α) (windowSeries (placedAnchorOutput colss
        (Bs.map (C : Low →+* Low[X]))
        (fun i => affineHeadRaw w as (rowss (Sum.inl i)) (colss (Sum.inr ()))))) *
      PowerSeries.map (evalRingHom α) (windowSeries (fun j => placedAnchorInput rowss
        (Bs.map (C : Low →+* Low[X]))
        (fun i => affineHeadRaw w as (rowss (Sum.inr ())) (colss (Sum.inl i))) j.rev))) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s := by
  refine live_cap_assembly hw D hD hwidth α rows cols B hz hAB hBA R S hS hcoframe hcap F H hpair
    ?_ htrace
  exact live_cap_branch_one_of_heads (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α F H
    (fun σ => liveCapGaugeResidue α (B σ) (hz σ)) R S σ₀ a rows' cols' hr hc B' hAB' hroot
    _ hgp hHσ rfl hrσ hZ as rowss colss hrs hcs Bs hABs hroots gs hgs hgrs Fz hFz hFeq hSdef

/-- **`lem:ordinary-live-cap`, one live source occurrence.**  The cap flags (columns proper, all but
one full row) for both readings, from the residues of the two mate heads `H σ`:
the source `F = H false + H true` has cleared residue `−coframeTensor w 1 S` (one live occurrence,
which `NorthStep` of the ribbon outer provides), and each head has cleared residue either zero
or `−coframeTensor w (g σ⁻¹ R σ) (q σ)` with `constantCoeff (q σ) = 1`.  By `matching_head_count`
exactly one head is matching, and `live_cap_flags_of_one_branch` applies. -/
theorem live_cap_flags_of_one_live {r : ℕ} (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hwidth : ∀ σ, span (D σ) = w)
    (α : Low) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (R : Bool → PowerSeries Low) (S : PowerSeries Low)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (w + 1)), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries Low) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) (R false * R true))
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : Kphys))
    (V : Bool → Mat Low)
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α F (-coframeTensor w 1 S))
    (hH : ∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (H σ) (V σ))
    (hform : ∀ σ, V σ = 0 ∨ ∃ q : PowerSeries Low, PowerSeries.constantCoeff q = 1 ∧
      V σ = -coframeTensor w ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) q)
    (hu : ∀ σ, PowerSeries.constantCoeff
      ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) = 1) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s := by
  classical
  have hcount := matching_head_count (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α 1
    F H V S hS (by simpa using hF) hH
    (hpair.trans ((add_comm _ _).trans (Fintype.sum_bool H).symm))
    (fun σ => (hform σ).imp id fun ⟨q, hq, h⟩ => ⟨_, q, hu σ, hq, h⟩)
  obtain ⟨σ₀, hσ₀⟩ := Finset.card_eq_one.mp hcount
  have hmem : ∀ i, i ∈ ({σ₀} : Finset Bool) ↔ V i ≠ 0 := by
    intro i; rw [← hσ₀]; simp
  have hne : V σ₀ ≠ 0 := (hmem σ₀).mp (Finset.mem_singleton_self _)
  have hother : V (!σ₀) = 0 := by
    by_contra h
    have := (hmem (!σ₀)).mpr h
    cases σ₀ <;> simp at this
  obtain ⟨q, hq, hVq⟩ := (hform σ₀).resolve_left hne
  refine live_cap_flags_of_one_branch hw D hD hwidth α rows cols B hz hAB hBA R S hS hcoframe hcap
    F H hpair htrace σ₀ q hF ?_ ?_ hq
  · simpa [hVq] using hH σ₀
  · simpa [hother] using hH (!σ₀)

/-- **`lem:ordinary-live-cap`, two live source occurrences.**  The same conclusion when the source
has two live occurrences: `F` has cleared residue `−(T + T)` with `T = coframeTensor w 1 S`.  By
`matching_head_count` with `c = 2` both heads are matching, and `live_cap_assembly` applies with
the `.two` branch.  `hprod` is the paper's "product of each column series with its unreversed row
series is \(R_VL_V=B_0\) through \(w\)". -/
theorem live_cap_flags_of_two_live {r : ℕ} (hw : 0 < w)
    (D : Bool → BetaDiagram (r + 1)) (hD : ∀ σ, (D σ).Connected) (hwidth : ∀ σ, span (D σ) = w)
    (α : Low) (rows cols : Bool → Finset (Fin (w + 1)))
    (B : ∀ σ, Matrix (↥(cols σ)) (↥(rows σ)) Low) (hz : ∀ σ, 0 ∉ cols σ)
    (hAB : ∀ σ, (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) * B σ = 1)
    (hBA : ∀ σ, B σ * (Shields.toeplitzLower (livePhysicalLowerLetters w) (w + 1)).submatrix
      (capFlag (rows σ)) (capFlag (cols σ)) = 1)
    (R : Bool → PowerSeries Low) (S : PowerSeries Low)
    (hS : PowerSeries.constantCoeff S = 1)
    (hcoframe : ∀ σ (i : Fin (w + 1)), incl (PowerSeries.coeff i.val (R σ)) =
      (physicalCoframe (D σ)).coeff i.val)
    (hcap : PowerSeries.trunc (w + 1)
        ((liveCapGaugeResidue α (B false) (hz false) : PowerSeries Low) *
          (liveCapGaugeResidue α (B true) (hz true) : PowerSeries Low)) =
        PowerSeries.trunc (w + 1) (R false * R true))
    (F : Mat Kphys) (H : Bool → Mat Kphys) (hpair : F = H false + H true)
    (htrace : -Matrix.trace ((liveCapNormalized ((B false).map incl) (hz false) +
      liveCapNormalized ((B true).map incl) (hz true)) * rawBeforePole w) = ((r + r : ℕ) : Kphys))
    (V : Bool → Mat Low)
    (hF : HasClearedLiveMatrix (markedCapRawEval w) α F
      (-(coframeTensor w 1 S + coframeTensor w 1 S)))
    (hH : ∀ σ, HasClearedLiveMatrix (markedCapRawEval w) α (H σ) (V σ))
    (hform : ∀ σ, V σ = 0 ∨ ∃ q : PowerSeries Low, PowerSeries.constantCoeff q = 1 ∧
      V σ = -coframeTensor w ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) q)
    (hu : ∀ σ, PowerSeries.constantCoeff
      ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) = 1)
    (hprod : ∀ σ (q : PowerSeries Low),
      V σ = -coframeTensor w ((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) q →
      PowerSeries.trunc (w + 1)
        (((↑(liveCapGaugeResidue α (B σ) (hz σ))⁻¹ : PowerSeries Low) * R σ) * q) =
        PowerSeries.trunc (w + 1) S) :
    ∀ σ, (cols σ).map Fin.valEmbedding = colSet (D σ) ∧
      ∃ s ∈ insert w (rowSet (D σ)), s ∉ (rows σ).map Fin.valEmbedding ∧
        (rows σ).map Fin.valEmbedding = (insert w (rowSet (D σ))).erase s := by
  classical
  have hF' : HasClearedLiveMatrix (markedCapRawEval w) α F ((-((2 : ℕ) : Low)) • coframeTensor w 1 S) := by
    have : ((-((2 : ℕ) : Low)) • coframeTensor w 1 S) =
        -(coframeTensor w 1 S + coframeTensor w 1 S) := by
      rw [neg_smul, Nat.cast_ofNat, two_smul]
    rw [this]; exact hF
  have hcount := matching_head_count (markedCapRawEval w) (marked_cap_raw_eval_injective hw) α 2
    F H V S hS hF' hH (hpair.trans ((add_comm _ _).trans (Fintype.sum_bool H).symm))
    (fun σ => (hform σ).imp id fun ⟨q, hq, h⟩ => ⟨_, q, hu σ, hq, h⟩)
  have hall : ∀ σ, V σ ≠ 0 := by
    intro σ
    have hc2 : (Finset.univ.filter fun i => V i ≠ 0).card = 2 := by convert hcount
    have h2 : (Finset.univ.filter fun i => V i ≠ 0) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [hc2]; simp
    have : σ ∈ Finset.univ.filter fun i => V i ≠ 0 := by rw [h2]; exact Finset.mem_univ _
    simpa using this
  obtain ⟨q₀, hq₀, hV₀⟩ := (hform false).resolve_left (hall false)
  obtain ⟨q₁, hq₁, hV₁⟩ := (hform true).resolve_left (hall true)
  refine live_cap_assembly hw D hD hwidth α rows cols B hz hAB hBA R S hS hcoframe hcap F H hpair
    ?_ htrace
  refine .two q₀ q₁ ?_ ?_ ?_ hq₀ hq₁ (hprod false q₀ hV₀) (hprod true q₁ hV₁)
  · exact hF
  · simpa [hV₀] using hH false
  · simpa [hV₁] using hH true

end SkewRestorationBash
