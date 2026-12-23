-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamRibbon.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamRibbon.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamRibbon.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamSample
import SkewRibbonPeriod.Empty.SeamHeights
import SkewRibbonPeriod.Empty.ExitFactors
import SkewRibbonPeriod.Empty.AreaLaw
import SkewRibbonPeriod.Empty.ExitRows

/-!
# The seam ribbon equality `R_F ∼ R_H`

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`): "This gives an actual ribbon equality
`R_F = D ∘_∅ A_0 ∼ R_H = C ∘_∅ B_0`, `|A_0| = A`, `|B_0| = B`."

* `samples_compose`: if the inner of a legal empty mark has `𝒫(g, 0)` and `g` divides its
  period, the parent samples at the multiples of `g` to `D ∘_∅ A_0`, `A_0` the sample of the inner.
* `seam_schur_eq`: for an original comparison with two empty marks and nondividing periods
  `p = A g`, `q = B g`, the two seam ribbons `D ∘_∅ A_0` and `C ∘_∅ B_0` are Schur-equal, and
  `A_0`, `B_0` are ribbons of spans `A`, `B`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

variable {ω : MarkedInner} {D : Diagram} {g : ℕ}

theorem isLegalEmpty_emptyMarkH {X : Diagram} (hX : IsConnectedSkew X) :
    (emptyMarkH X).IsLegalEmpty :=
  ⟨emptyMarkH_isLegal hX, rfl⟩

theorem period_toNat_emptyMarkH {X : Diagram} (hX : IsConnectedSkew X) :
    (emptyMarkH X).period.toNat = span X := by
  rw [period_emptyMarkH hX]; simp

theorem span_E_of_isLegalEmpty (he : ω.IsLegalEmpty) : span ω.E = ω.period.toNat := by
  have := he.1.1.span_eq
  have hw := he.width_zero
  have hpc := he.1.period_toNat_cast
  unfold MarkedInner.widthZ at hw
  have : (span ω.E : ℤ) = ω.period.toNat := by rw [hpc]; omega
  exact_mod_cast this

/-- **The sample of an empty composite.**  `D ∘_∅ E` samples at the multiples of `g` to
`D ∘_∅ A_0`, where `A_0` samples `E`. -/
theorem samples_compose (he : ω.IsLegalEmpty) (hD : IsConnectedSkew D) (hg : 0 < g)
    (hP : HasPHeights ω.E g 0) :
    Samples (ω.compose D) ((emptyMarkH (sampleOf ω.E g)).compose D) g := by
  have hE : IsConnectedSkew ω.E := he.1.1.1
  have hF := GridFlat.of_hasPHeights hP hg
  have hs := samples_sampleOf hE hF
  set A₀ := sampleOf ω.E g with hA₀
  have hA₀c : IsConnectedSkew A₀ := hs.conn
  have hle := isLegalEmpty_emptyMarkH hA₀c
  have hpA := period_toNat_emptyMarkH hA₀c
  have hspE := span_E_of_isLegalEmpty he
  set p := ω.period.toNat with hp
  set A := span A₀ with hA
  have hpgA : p = g * A := by rw [← hspE]; exact hs.span_eq
  have hA0 : 0 < A := by
    have : 0 < p := period_toNat_pos_of_empty he
    rw [hpgA] at this; exact Nat.pos_of_mul_pos_left this
  have hN := span_compose_empty he hD
  have hN' := span_compose_empty hle hD
  rw [hpA] at hN'
  refine ⟨hle.1.isConnectedSkew_compose hD, ?_, fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
  · rw [hN, hN', ← hp, hpgA]; ring
  all_goals
    rw [hN'] at h2
    by_cases hk : k % A = 0
    · obtain ⟨j, rfl⟩ : A ∣ k := Nat.dvd_of_mod_eq_zero hk
      have hj1 : 1 ≤ j := by
        rcases Nat.eq_zero_or_pos j with rfl | h
        · simp at h1
        · exact h
      have hj2 : j < span D := by
        by_contra hc; push Not at hc
        have : span D * A ≤ A * j := by rw [Nat.mul_comm A j]; exact Nat.mul_le_mul_right _ hc
        omega
      have e1 : g * (A * j) = j * p := by rw [hpgA]; ring
      have e2 : A * j = j * (emptyMarkH A₀).period.toNat := by rw [hpA]; ring
      have j1 := word_compose_empty_join he hD hj1 hj2
      have j2 := word_compose_empty_join hle hD hj1 hj2
      rw [e1, e2]
      first
        | rw [j1.1, j2.1]
        | rw [j1.2, j2.2]
    · have hm : g * k % p = g * (k % A) := by rw [hpgA, Nat.mul_mod_mul_left]
      have hm0 : g * k % p ≠ 0 := by
        rw [hm]; exact Nat.mul_ne_zero (by omega) hk
      have hgk1 : 1 ≤ g * k := Nat.mul_pos hg (by omega)
      have hgk2 : g * k < span (ω.compose D) := by
        rw [hN, ← hp, hpgA]
        have : g * k < g * (span D * A) := Nat.mul_lt_mul_of_pos_left h2 hg
        linarith
      have hk2 : k < span ((emptyMarkH A₀).compose D) := by rw [hN']; exact h2
      have hEA : (emptyMarkH A₀).E = A₀ := rfl
      have hkA : k % (emptyMarkH A₀).period.toNat ≠ 0 := by rw [hpA]; exact hk
      have hr1 : 1 ≤ k % A := Nat.pos_of_ne_zero hk
      have hr2 : k % A < A := Nat.mod_lt _ hA0
      first
        | rw [wordA_compose_empty_off he hD hgk1 hgk2 hm0,
            wordA_compose_empty_off hle hD h1 hk2 hkA, hm, hpA, hEA, ← hs.wordA_eq _ hr1 hr2]
        | rw [wordB_compose_empty_off he hD hgk1 hgk2 hm0,
            wordB_compose_empty_off hle hD h1 hk2 hkA, hm, hpA, hEA, ← hs.wordB_eq _ hr1 hr2]

/-- An empty-kind mark of a proper legal chart is legal empty. -/
theorem isLegalEmpty_of_markKind {χ : Chart} (hχ : χ.IsProperLegal)
    (hk : markKind χ.ω = .empty) : χ.ω.IsLegalEmpty :=
  ⟨hχ.2.2.2, W_eq_empty_of_markKind_empty hk⟩

/-- The seam data of one side: the parent has flat bands and samples to `D ∘_∅ A_0`. -/
theorem seam_side {χ : Chart} (hχ : χ.IsProperLegal) (hk : markKind χ.ω = .empty) {g : ℕ}
    (hg : 0 < g) (hP : HasPHeights χ.ω.E g 0) (hgp : g ∣ χ.ω.period.toNat) :
    GridFlat χ.parent g ∧
      Samples χ.parent ((emptyMarkH (sampleOf χ.ω.E g)).compose χ.D) g :=
  ⟨gridFlat_compose (isLegalEmpty_of_markKind hχ hk) hχ.1 hg hP hgp,
    samples_compose (isLegalEmpty_of_markKind hχ hk) hχ.1 hg hP⟩

/-- **The seam ribbon equality.**  For an original comparison with two empty marks, periods
`p = A g`, `q = B g` and `gcd (A, B) = 1`, `q ∤ p`, the seam ribbons `R_F = D ∘_∅ A_0` and
`R_H = C ∘_∅ B_0` are Schur-equal, where `A_0`, `B_0` are the samples of the two natives: ribbons
of spans `A` and `B`. -/
theorem seam_schur_eq {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (h1 : markKind χ.ω = .empty)
    (h2 : markKind χ'.ω = .empty) {A B g : ℕ} (hg : 0 < g) (hpA : c.p = A * g)
    (hqB : c.q = B * g) (hAB : Nat.Coprime A B) :
    cellSchur ((emptyMarkH (sampleOf χ.ω.E g)).compose χ.D) =
        cellSchur ((emptyMarkH (sampleOf χ'.ω.E g)).compose χ'.D) ∧
      interior (sampleOf χ.ω.E g) = ∅ ∧ span (sampleOf χ.ω.E g) = A ∧
      interior (sampleOf χ'.ω.E g) = ∅ ∧ span (sampleOf χ'.ω.E g) = B := by
  obtain ⟨hPE, hPU⟩ := emptyNatives_hasPHeights c hnd h1 h2 hg hpA hqB hAB
  have hpp : χ.ω.period.toNat = A * g := hpA
  have hqq : χ'.ω.period.toNat = B * g := hqB
  obtain ⟨fF, sF⟩ := seam_side c.minF.1 h1 hg hPE (by rw [hpp]; exact dvd_mul_left _ _)
  obtain ⟨fH, sH⟩ := seam_side c.minH.1 h2 hg hPU (by rw [hqq]; exact dvd_mul_left _ _)
  have hsch : cellSchur χ.parent = cellSchur χ'.parent := by
    obtain ⟨t, ht⟩ := c.minF.2.1
    obtain ⟨t', ht'⟩ := c.minH.2.1
    have := c.schur
    rw [ht, ht', cellSchur_translate, cellSchur_translate] at this
    exact this
  obtain ⟨rE, sE⟩ := sample_ribbon hPE hg
  obtain ⟨rU, sU⟩ := sample_ribbon hPU hg
  have spE := span_E_of_isLegalEmpty (isLegalEmpty_of_markKind c.minF.1 h1)
  have spU := span_E_of_isLegalEmpty (isLegalEmpty_of_markKind c.minH.1 h2)
  refine ⟨samples_schur_eq (connected_of_chart_parent c.minF.1)
    (connected_of_chart_parent c.minH.1) hg fF fH sF sH hsch, rE, ?_, rU, ?_⟩
  · rw [sE, spE, hpp, Nat.mul_div_cancel _ hg]
  · rw [sU, spU, hqq, Nat.mul_div_cancel _ hg]

/-! ### Ribbon inners -/

/-- **The area law at a ribbon inner.**  Over a ribbon inner the copies are pairwise disjoint,
whatever the outer, so `|T ∘_∅ E| = |T| |E|`. -/
theorem card_compose_empty_ribbon_inner {ω : MarkedInner} (hER : GaugeExample.IsRibbon ω.E)
    (hω : ω.IsEmptyMark) {T : Diagram} (hTne : T.Nonempty) :
    (ω.compose T).card = T.card * ω.E.card := by
  have hE := hER.1
  have hcase : ω.case = .a := hω.2.2
  have hwf : ω.IsWellFormed := ⟨hE, Or.inl hω⟩
  have hcont := hwf.contents_eq
  have hspan := hwf.span_eq
  have hw : ω.width = 0 := by simp [width, hω.1, span, contents]
  have hEne : ω.E.Nonempty := hE.2.1
  have hspan_pos : 0 < span ω.E := by
    unfold span
    exact Finset.card_pos.mpr (hEne.image _)
  have hp : 0 < ω.period := by omega
  have hcomp : ω.compose T = T.biUnion (fun d => translate (ω.origin T d) ω.E) := by
    unfold MarkedInner.compose
    simp only [hTne.ne_empty, ↓reduceIte]
    have : T.filter (ω.SameRibbon T) = ∅ := by
      apply Finset.filter_false_of_mem
      intro d _ h
      have := h.2
      simp only [hcase] at this
    rw [this]; simp
  have hdisj : (T : Set (ℤ × ℤ)).PairwiseDisjoint (fun d => translate (ω.origin T d) ω.E) := by
    intro d hd d' hd' hne
    refine Finset.disjoint_left.mpr ?_
    intro x hx hx'
    have hmem : ∀ c ∈ T, ∀ y ∈ translate (ω.origin T c) ω.E,
        minContent ω.E + content c * ω.period ≤ content y ∧
          content y ≤ minContent ω.E + ω.period - 1 + content c * ω.period := by
      intro c _ y hy
      rw [mem_translate] at hy
      have h1 : content (y - ω.origin T c) ∈ contents ω.E := content_mem_contents hy
      rw [hcont, Finset.mem_Icc, content_sub, content_origin] at h1
      omega
    obtain ⟨a1, a2⟩ := hmem d hd x hx
    obtain ⟨b1, b2⟩ := hmem d' hd' x hx'
    have hc : content d = content d' := by
      by_contra hcne
      rcases lt_or_gt_of_ne hcne with hlt | hgt
      · have : (content d + 1) * (ω.period : ℤ) ≤ content d' * ω.period :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
      · have : (content d' + 1) * (ω.period : ℤ) ≤ content d * ω.period :=
          Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
        nlinarith
    rw [mem_translate] at hx hx'
    have hcc : content (x - ω.origin T d) = content (x - ω.origin T d') := by
      rw [content_sub, content_sub, content_origin, content_origin, hc]
    have heq := IsRibbon.content_injOn hER hx hx' hcc
    have ho : ω.origin T d = ω.origin T d' := by
      have := congrArg (fun y => x - y) heq
      simpa using this
    apply hne
    unfold MarkedInner.origin at ho
    rw [hcase] at ho
    simp only [hc] at ho
    have h1 : d.1 = d'.1 := by
      have := congrArg Prod.fst ho
      simpa [eCell] using this
    have h2 : d.2 = d'.2 := by
      unfold content at hc; omega
    exact Prod.ext h1 h2
  rw [hcomp, Finset.card_biUnion hdisj]
  have hc : ∀ d ∈ T, (translate (ω.origin T d) ω.E).card = ω.E.card := by
    intro d _
    rw [SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]

/-- **Over a ribbon inner, the composite is a ribbon exactly when the outer is.** -/
theorem interior_compose_ribbon_inner_iff {X C : Diagram} (hX : IsConnectedSkew X)
    (hXI : interior X = ∅) (hC : IsConnectedSkew C) :
    interior ((emptyMarkH X).compose C) = ∅ ↔ interior C = ∅ := by
  have hle := isLegalEmpty_emptyMarkH hX
  have hK : IsConnectedSkew ((emptyMarkH X).compose C) := hle.1.isConnectedSkew_compose hC
  have hcard := card_compose_empty_ribbon_inner (ω := emptyMarkH X) (isRibbon_of_interior hX hXI)
    ⟨rfl, rfl, rfl⟩ hC.2.1
  have hsp := span_compose_empty hle hC
  rw [period_toNat_emptyMarkH hX] at hsp
  have hXs : X.card = span X := (interior_eq_empty_iff_card_eq_span hX.1).1 hXI
  have hX0 : 0 < span X := by
    rw [← hXs]; exact Finset.card_pos.mpr hX.2.1
  change ((emptyMarkH X).compose C).card = C.card * X.card at hcard
  rw [interior_eq_empty_iff_card_eq_span hK.1, interior_eq_empty_iff_card_eq_span hC.1, hcard,
    hsp, hXs]
  constructor
  · intro h; exact Nat.eq_of_mul_eq_mul_right hX0 h
  · intro h; rw [h]

/-- **`C` is a ribbon** (`lem:empty-seams`, first assertion), read off the seam ribbon equality:
`R_F = D ∘_∅ A_0` is a ribbon, so its Schur mate `R_H = C ∘_∅ B_0` has as many cells as its span,
and over the ribbon `B_0` that forces `|C| = N_C`. -/
theorem competing_outer_ribbon {n : ℕ} {F H : Diagram} {χ χ' : Chart}
    (c : Comparison n F H χ χ') (hnd : ¬ c.q ∣ c.p) (h1 : markKind χ.ω = .empty)
    (h2 : markKind χ'.ω = .empty) {A B g : ℕ} (hg : 0 < g) (hpA : c.p = A * g)
    (hqB : c.q = B * g) (hAB : Nat.Coprime A B) : interior χ'.D = ∅ := by
  obtain ⟨hs, rA, -, rB, -⟩ := seam_schur_eq c hnd h1 h2 hg hpA hqB hAB
  obtain ⟨hPE, hPU⟩ := emptyNatives_hasPHeights c hnd h1 h2 hg hpA hqB hAB
  have hAc := (samples_sampleOf hPE.1 (GridFlat.of_hasPHeights hPE hg)).conn
  have hBc := (samples_sampleOf hPU.1 (GridFlat.of_hasPHeights hPU hg)).conn
  have hD := c.minF.1.1
  have hC := c.minH.1.1
  have hRF := (interior_compose_ribbon_inner_iff hAc rA hD).2 c.ribbon
  have hKF : IsConnectedSkew ((emptyMarkH (sampleOf χ.ω.E g)).compose χ.D) :=
    (isLegalEmpty_emptyMarkH hAc).1.isConnectedSkew_compose hD
  have hKH : IsConnectedSkew ((emptyMarkH (sampleOf χ'.ω.E g)).compose χ'.D) :=
    (isLegalEmpty_emptyMarkH hBc).1.isConnectedSkew_compose hC
  refine (interior_compose_ribbon_inner_iff hBc rB hC).1 ?_
  rw [interior_eq_empty_iff_card_eq_span hKH.1, card_eq_of_cellSchur_eq hKF hKH.1 hs.symm,
    ← span_eq_of_cellSchur_eq hKF hKH hs]
  exact (interior_eq_empty_iff_card_eq_span hKF.1).1 hRF

end SkewRibbonPeriod
