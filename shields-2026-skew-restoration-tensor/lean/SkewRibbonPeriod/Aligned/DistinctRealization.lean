-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/DistinctRealization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/DistinctRealization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/DistinctRealization.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.DistinctClosing
import SkewRibbonPeriod.Aligned.CoreBridge
import SkewRibbonPeriod.ClassQuotient.ClassQuotient
import SkewRibbonPeriod.Core.CoreChartMixed
import SkewRibbonPeriod.Core.CoreUniform
import SkewRibbonPeriod.Reduction.FreshDescent.Step

/-!
# The distinct-phase realization

Formalizes `prop:distinct-realization` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`).

The marked-core reduction (`lem:marked-core`) puts the core mark `η₀` on the zero-free core of the
fine parent, with outer `C` or `AT(C)`, and some core chart on the core of the coarse parent.  The
two cores are Schur-equal of the original area, and `prop:core-full` gives their class full fibers,
so `prop:class-quotient` supplies a connected `J₀` with `s_{Core E} = s_{J₀ ∘_{η₀} Core U}`.  The
initial ordinary-degree form of `Φ_η(P) = L s_E` is, by `lem:distinct-leading`, `ε^d Φ_{η₀}(ι_γ P)`
on one side and `in(L) · (± s_{Core E})` on the other.  Composing `J₀` through `η₀` turns the
second into a low multiple of `Φ_{η₀}(s_{J₀})`, and `canonical_of_core_image` finishes.

* `fullFibers_of_fullFiberClass`: full fibers at one rooted member give full fibers at every member;
* `inOrd_mul`: initial forms multiply;
* `distinct_realization_of_leading`: `DistinctRealization`, from `DistinctLeading`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial

/-- **Full fibers at one rooted member give full fibers at every member.** -/
theorem fullFibers_of_fullFiberClass {S : Diagram} (hS : IsConnectedSkew S)
    (hF : FullFiberClass S) (hroot : HasProperChart S) : FullFibers (cellSchur S) := by
  intro G hG χ hχ H hH
  obtain ⟨ψ, hψ⟩ := Chart.exists_isSourceMinimal (F := S) hroot
  have hSc : connectedClass (cellSchur S) S := ⟨hS, rfl⟩
  have hreach := ((source_minimal_domination (cellSchur S) ⟨S, hSc⟩ ψ hψ).2 ⟨G, hG⟩).1.mpr
    ((hF ψ hψ G).1 hG)
  have hGroot : HasProperChart G := ⟨χ, hχ.1, hχ.2.1⟩
  obtain ⟨χa, χb, ha, hb, hk⟩ :=
    (component_key.2 (cellSchur S) ⟨S, hSc⟩ ⟨G, hG⟩ hroot hGroot).2 hreach
  have k1 := component_key.1 S hS χa ψ ha hψ
  have k2 := component_key.1 G hG.1 χb χ hb hχ
  have hkey : ψ.key = χ.key := by rw [← k1, hk, k2]
  rw [← fiberClass_eq_of_key_eq hkey]
  exact (hF ψ hψ H).1 hH

section InitialForm

theorem homogeneousComponent_ordLow_ne_zero {f : Lambda} (hf : f ≠ 0) :
    homogeneousComponent (ordLow f) f ≠ 0 := by
  have hne : {d | homogeneousComponent d f ≠ 0}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    apply hf
    rw [← sum_homogeneousComponent f]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra hi
    have : i ∈ ({d | homogeneousComponent d f ≠ 0} : Set ℕ) := hi
    rw [h] at this
    exact this
  exact Nat.sInf_mem hne

theorem coeff_eq_zero_of_degree_lt_ordLow {f : Lambda} {x : ℕ+ →₀ ℕ}
    (hx : x.degree < ordLow f) : f.coeff x = 0 := by
  have h0 : homogeneousComponent x.degree f = 0 := by
    by_contra h
    exact absurd (Nat.sInf_le h) (not_le.2 hx)
  have := coeff_homogeneousComponent x.degree f x
  rw [h0, if_pos rfl] at this
  simpa using this.symm

theorem inOrd_ne_zero {f : Lambda} (hf : f ≠ 0) : inOrd f ≠ 0 :=
  homogeneousComponent_ordLow_ne_zero hf

/-- The components of a product below the sum of the orders vanish, and at that sum the
component is the product of the initial forms. -/
theorem homogeneousComponent_mul_le {f g : Lambda} {n : ℕ} (hn : n ≤ ordLow f + ordLow g) :
    homogeneousComponent n (f * g) =
      if n = ordLow f + ordLow g then inOrd f * inOrd g else 0 := by
  ext m
  rw [coeff_homogeneousComponent]
  split_ifs with h1 h2 h2
  · rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hp, map_add]
    unfold inOrd
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    by_cases ha : p.1.degree = ordLow f
    · by_cases hb : p.2.degree = ordLow g
      · rw [if_pos ha, if_pos hb]
      · rw [if_neg hb, mul_zero]
        rcases lt_or_gt_of_ne hb with hb' | hb'
        · rw [coeff_eq_zero_of_degree_lt_ordLow hb', mul_zero]
        · rw [coeff_eq_zero_of_degree_lt_ordLow (f := f) (by omega), zero_mul]
    · rw [if_neg ha, zero_mul]
      rcases lt_or_gt_of_ne ha with ha' | ha'
      · rw [coeff_eq_zero_of_degree_lt_ordLow ha', zero_mul]
      · rw [coeff_eq_zero_of_degree_lt_ordLow (f := g) (by omega), mul_zero]
  · rw [coeff_mul]
    simp only [MvPolynomial.coeff_zero]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hp, map_add]
    by_cases ha : p.1.degree < ordLow f
    · rw [coeff_eq_zero_of_degree_lt_ordLow ha, zero_mul]
    · rw [coeff_eq_zero_of_degree_lt_ordLow (f := g) (by omega), mul_zero]
  · rw [coeff_mul]
    symm
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hdeg : p.1.degree + p.2.degree = m.degree := by rw [← hp, map_add]
    unfold inOrd
    rw [coeff_homogeneousComponent, coeff_homogeneousComponent]
    split_ifs with ha hb
    · omega
    · rw [mul_zero]
    · rw [zero_mul]
    · rw [zero_mul]
  · rfl

/-- **Initial forms multiply.** -/
theorem inOrd_mul {f g : Lambda} (hf : f ≠ 0) (hg : g ≠ 0) :
    inOrd (f * g) = inOrd f * inOrd g ∧ ordLow (f * g) = ordLow f + ordLow g := by
  have hne : inOrd f * inOrd g ≠ 0 := mul_ne_zero (inOrd_ne_zero hf) (inOrd_ne_zero hg)
  have hord : ordLow (f * g) = ordLow f + ordLow g := by
    refine ordLow_eq_of_components (fun d hd => ?_) ?_
    · rw [homogeneousComponent_mul_le hd.le, if_neg hd.ne]
    · rw [homogeneousComponent_mul_le le_rfl, if_pos rfl]; exact hne
  refine ⟨?_, hord⟩
  unfold inOrd
  rw [hord, homogeneousComponent_mul_le le_rfl, if_pos rfl]
  rfl

/-- A homogeneous component of a polynomial below `q` is below `q`. -/
theorem homogeneousComponent_mem_supported {s : Set ℕ+} {f : Lambda} (n : ℕ)
    (hf : f ∈ supported ℚ s) : homogeneousComponent n f ∈ supported ℚ s := by
  rw [mem_supported] at hf ⊢
  intro i hi
  apply hf
  rw [Finset.mem_coe, mem_vars_iff_mem_support] at hi ⊢
  obtain ⟨d, hd, hid⟩ := hi
  rw [support_homogeneousComponent, Finset.mem_filter] at hd
  exact ⟨d, hd.1, hid⟩

end InitialForm

theorem sign_mem_supported {s : Set ℕ+} {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    (ε : Lambda) ∈ supported ℚ s := by
  rcases hε with rfl | rfl
  · simp
  · simp

theorem sign_ne_zero {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : (ε : Lambda) ≠ 0 := by
  rcases hε with rfl | rfl <;> simp

/-- **`prop:distinct-realization`**, from `lem:distinct-leading`. -/
theorem distinct_realization_of_leading (hDL : DistinctLeading) : DistinctRealization := by
  intro n F H χ χ' k b u P L R hset hyp hR hdata hdist
  obtain ⟨hJ, -, hn, -⟩ := hset
  obtain ⟨hχ, hχ', hF, hH, hs, -, -, hk, hp, hw, hu, hbk, -⟩ := hyp
  obtain ⟨hPprim, -, -, -, ⟨d, hPhom⟩, hL0, -, hLlow, hΦP⟩ := hdata
  have hJB : JointBelow n := hJ.toJointBelow
  have hFc : IsConnectedSkew F := connected_of_isChartOf hχ hF
  have hHc : IsConnectedSkew H := connected_of_isChartOf hχ' hH
  set η := χ'.ω with hη
  have hηl : η.IsLegal := hχ'.2.2.2
  have hηE : IsConnectedSkew η.E := hηl.1.1
  -- the core mark of the fine mark
  obtain ⟨η₀, h0l, h0E, h0p, h0w, hdistinct, -⟩ := markedCore hχ'.2.2.1 hηl
  obtain ⟨s, t, hph, hst⟩ := hdist
  obtain ⟨γ, hγ⟩ := hdistinct s t hph hst
  have hCspan : 2 ≤ span χ'.D := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  obtain ⟨v, hv⟩ := hγ χ'.D hχ'.1 hCspan
  set C' : Diagram := if γ then antitranspose χ'.D else χ'.D with hC'
  let ψ' : Chart := ⟨C', η₀⟩
  have hψ' : ψ'.IsProperLegal := by
    refine ⟨?_, ?_, ?_, h0l⟩
    · change IsConnectedSkew C'
      rw [hC']; split_ifs
      · exact isConnectedSkew_antitranspose hχ'.1
      · exact hχ'.1
    · change 2 ≤ C'.card
      rw [hC']; split_ifs
      · rw [card_antitranspose]; exact hχ'.2.1
      · exact hχ'.2.1
    · change 2 ≤ η₀.E.card
      rw [h0E, card_coreDiagram hηE]; exact hχ'.2.2.1
  have hcoreH : coreDiagram H = coreDiagram χ'.parent := by
    obtain ⟨tH, htH⟩ := hH
    rw [htH]; exact coreDiagram_translate (connected_of_chart_parent hχ') tH
  have hψ'H : ψ'.IsChartOf (coreDiagram H) := ⟨v, by rw [hcoreH]; exact hv⟩
  -- a core chart of the coarse parent
  obtain ⟨ψ, hψ, hψF, hψp, hψw, -, ⟨uE, huE⟩⟩ := core_chart_of_any hχ
  have hcoreF : coreDiagram F = coreDiagram χ.parent := by
    obtain ⟨tF, htF⟩ := hF
    rw [htF]; exact coreDiagram_translate (connected_of_chart_parent hχ) tF
  rw [← hcoreF] at hψF
  -- the class quotient on the two cores
  have hsc : cellSchur (coreDiagram F) = cellSchur (coreDiagram H) :=
    cellSchur_coreDiagram_eq hFc hHc hs
  have hpar : ∀ {X : Diagram} {φ : Chart}, φ.IsChartOf X → cellSchur φ.parent = cellSchur X := by
    intro X φ hφ
    obtain ⟨t, rfl⟩ := hφ
    rw [cellSchur_translate]
  have hcardpar : ψ.parent.card = n := by
    obtain ⟨t, ht⟩ := hψF
    have h1 := congrArg Finset.card ht
    rw [card_coreDiagram hFc, SkewGluing.card_translate] at h1
    omega
  have hzF := zeroFreeDiagram_coreDiagram hFc
  have hcardF : (coreDiagram F).card = n := by rw [card_coreDiagram hFc]; exact hn
  have hfull : FullFibers (cellSchur ψ.parent) := by
    rw [hpar hψF]
    have hroot : HasProperChart (coreDiagram F) := ⟨ψ, hψ, hψF⟩
    rcases core_full (by rw [hcardF]; exact hJB) hzF with ⟨hno, -⟩ | ⟨-, h⟩
    · exact absurd hroot hno
    · exact fullFibers_of_fullFiberClass (coreDiagram_isConnectedSkew hFc) h hroot
  have hq0 : 0 < χ'.period := hηl.period_pos
  have hψ'per : ψ'.period = χ'.period := h0p
  obtain ⟨J₀, hJ₀c, -, hJ₀s⟩ := class_quotient hJB hψ hψ' hcardpar.le
    (by rw [hpar hψF, hpar hψ'H]; exact hsc) hfull hk (by rw [hψp, hψ'per]; exact hp) hbk
    (by
      rw [hψw, hψ'per, hw]
      change ((b * χ'.period.toNat + u : ℕ) : ℤ) = b * χ'.period + (η₀.width : ℤ)
      rw [h0w, ← hu]
      push_cast
      rw [Int.toNat_of_nonneg hq0.le])
  have hcoreE : cellSchur (coreDiagram χ.ω.E) = cellSchur (η₀.compose J₀) := by
    rw [← hJ₀s, huE, cellSchur_translate]
  -- the leading forms
  have hlne : η.IsLegalNonempty := by
    refine ⟨hηl, ?_⟩
    by_contra hcon
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hcon)
    obtain ⟨hs1, hs2, -⟩ := hph
    unfold MarkedInner.widthZ at hs2
    omega
  obtain ⟨ε, hε, hlead⟩ := hDL η η₀ γ hlne h0l h0E h0p h0w ⟨s, t, hph, hst⟩ hγ
  have h1 := (hlead d P hPprim.2.1 hPhom).1
  have hEc : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  obtain ⟨σ, hσ, hσE, -⟩ := inOrd_cellSchur_core hEc
  have hsE0 : cellSchur χ.ω.E ≠ 0 := (irreducible_cellSchur_connected hEc).ne_zero
  rw [hΦP, (inOrd_mul hL0 hsE0).1, hσE, hcoreE] at h1
  have hc := compositionMap_cellSchur h0l hJ₀c
  -- the core image
  have hper : χ'.period.toNat = η₀.period.toNat := by rw [← hψ'per]; rfl
  have hLlow' : L ∈ supported ℚ {k : ℕ+ | (k : ℕ) < η₀.period.toNat} := by
    rw [← hper]; exact hLlow
  refine canonical_of_core_image h0l γ hJ₀c hPprim
    (a := fullNormalizer η₀ J₀ * (ε : Lambda) ^ d) (b := (σ : Lambda) * inOrd L)
    (mul_ne_zero (fullNormalizer_ne_zero h0l J₀) (pow_ne_zero _ (sign_ne_zero hε)))
    (mul_ne_zero (sign_ne_zero hσ) (inOrd_ne_zero hL0))
    (Subalgebra.mul_mem _ (fullNormalizer_mem_supported h0l J₀)
      (Subalgebra.pow_mem _ (sign_mem_supported hε) _))
    (Subalgebra.mul_mem _ (sign_mem_supported hσ) (homogeneousComponent_mem_supported _ hLlow'))
    ?_
  rw [hc]
  linear_combination (fullNormalizer η₀ J₀) * h1.symm

end SkewRibbonPeriod
