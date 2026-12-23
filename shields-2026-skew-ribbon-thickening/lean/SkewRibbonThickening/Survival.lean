/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonThickening.MarkedClass
import SkewRibbonThickening.RibbonFactors
import SkewRibbonThickening.ThresholdReduction
import Mathlib.Data.Set.Card

/-!
# Survival below the shorter end row

Formalizes the subthreshold part of `thm:threshold` and the canonical
zero-width case of `shields-2026-skew-ribbon-thickening.tex`.
-/

namespace SkewRibbonThickening

open SkewGluing SkewRibbonCoarsenings

/-- The endpoint bound on the original ribbon word. -/
def endpointWidth (α : RibbonWord) : ℕ := min (α.val.headD 0) (α.val.getLastD 0)

private theorem length_wordProfile (β : RibbonWord) : β.val.length = (wordProfile β).1 + 1 := by
  rw [← rowWord_wordProfile β]
  exact List.length_ofFn

private theorem endpointWidth_eq {n : ℕ} {β : RibbonWord} {P : Profile n}
    (h : wordProfile β = ⟨n, P⟩) : endpointWidth β = min (P.r 0) (P.r (Fin.last n)) := by
  have hw := rowWord_wordProfile β
  rw [h] at hw
  change rowWord P = β.val at hw
  rw [endpointWidth, ← hw]
  have hn : rowWord P ≠ [] := by simp [rowWord]
  rw [List.headD_eq_head?_getD, List.getLastD_eq_getLast?,
    List.head?_eq_some_head hn, List.getLast?_eq_some_getLast hn]
  simp only [Option.getD_some]
  simp only [rowWord, List.head_ofFn, List.getLast_ofFn, Nat.add_sub_cancel]
  rfl

/-- The first excluded width is positive for every positive word. -/
theorem endpointWidth_pos (α : RibbonWord) : 0 < endpointWidth α := by
  have h : wordProfile α = ⟨(wordProfile α).1, (wordProfile α).2⟩ := by cases wordProfile α; rfl
  rw [endpointWidth_eq h, lt_min_iff]
  exact ⟨(wordProfile α).2.r_pos _, (wordProfile α).2.r_pos _⟩

private theorem mem_survivingWords_zero {α β : RibbonWord} :
    β ∈ survivingWords 0 α ↔ ribbonParts β.val = ribbonParts α.val := by
  change wordSchur 0 β = wordSchur 0 α ↔ _
  rw [wordSchur_zero, wordSchur_zero, rationalRibbon_injective.eq_iff]

/-- Exactly the two whole orientations survive at every width in the small-factor case. -/
theorem survivingWords_eq_orbit_of_reduced {α : RibbonWord} {l : List (List ℕ)}
    (hr : Reduced l) (hp : compProd l = α.val) (hcnt : nonselfCount l ≤ 1) (w : ℕ) :
    survivingWords w α = {α, reverseWord α} := by
  apply survivingWords_eq_orbit_of_zero
  ext β
  rw [mem_survivingWords_zero, ← hp, eq_comm, ← mem_ribbonClass hr β.property.1 β.property.2,
    ribbonClass_eq_reflection_orbit hr hcnt, hp]
  simp only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  change (β.val = α.val ∨ β.val = (reverseWord α).val) ↔
    (β = α ∨ β = reverseWord α)
  exact or_congr Subtype.ext_iff.symm Subtype.ext_iff.symm

/-- Below the shorter end the complete zero-width class survives. -/
theorem survivingWords_eq_zero_of_lt_endpoint (α : RibbonWord) {w : ℕ}
    (hw : w < endpointWidth α) : survivingWords w α = survivingWords 0 α := by
  by_cases hw0 : w = 0
  · subst w; rfl
  obtain ⟨l, hl, hp⟩ := exists_reduced α.property.1 α.property.2
  by_cases ht : nonselfCount l ≤ 1
  · rw [survivingWords_eq_orbit_of_reduced hl hp ht, survivingWords_eq_orbit_of_reduced hl hp ht]
  have ht' : 2 ≤ nonselfCount l := by omega
  obtain ⟨L, a, R, _, _, _, hL, hR, hcomp, _, hlen, _, hhead, hlast, halign⟩ :=
    rightmost_aligned_split hl ht'
  let ρ : RibbonWord := ⟨compProd (a :: R), hR.product_parts, hR.product_ne_nil⟩
  let outer : RibbonWord := ⟨compProd L, hL.product_parts, hL.product_ne_nil⟩
  have hα : α = composeWord outer ρ := Subtype.ext (hp.symm.trans hcomp)
  have hend : endpointWidth α = endpointWidth ρ := by
    unfold endpointWidth
    rw [← hp, List.headD_eq_head?_getD, List.getLastD_eq_getLast?, hhead, hlast]
    simp only [ρ, List.headD_eq_head?_getD, List.getLastD_eq_getLast?]
  have hn : 0 < (wordProfile ρ).1 := by
    have h := length_wordProfile ρ
    change 2 ≤ ρ.val.length at hlen
    omega
  obtain ⟨n, hn'⟩ : ∃ n, (wordProfile ρ).1 = n + 1 := ⟨(wordProfile ρ).1 - 1, by omega⟩
  let P : Profile (n + 1) := hn' ▸ (wordProfile ρ).2
  have hP : wordProfile ρ = ⟨n + 1, P⟩ := Sigma.ext hn' (by simp [P])
  have hwidth : w < min (P.r 0) (P.r (Fin.last (n + 1))) := by
    rwa [hend, endpointWidth_eq hP] at hw
  apply survivingWords_eq_zero_of_lifts
  intro β hβ
  have hbr : ribbonParts β.val = ribbonParts (compProd l) := by
    rw [hp]
    exact mem_survivingWords_zero.mp hβ
  obtain ⟨μ, hμ, hμ0, hμr, hor | hor⟩ := (halign β.val β.property.1 β.property.2).mp hbr
  all_goals
    let mate : RibbonWord := ⟨μ, hμ, hμ0⟩
    have he : wordSchur 0 outer = wordSchur 0 mate := by
      rw [wordSchur_zero, wordSchur_zero]
      exact congrArg rationalRibbon hμr.symm
    have hlift := wordSchur_eq_of_marked_lift hP (Nat.pos_of_ne_zero hw0)
      (lt_min_iff.mp hwidth).2 (lt_min_iff.mp hwidth).1 he
    rw [hα]
  · rw [show β = composeWord mate ρ from Subtype.ext hor]
    exact hlift.1.symm
  · rw [show β = composeWord mate (reverseWord ρ) from Subtype.ext hor]
    exact hlift.2.symm

/-- The exact finite size of the original ribbon class. -/
theorem survivingWords_zero_ncard {α : RibbonWord} {l : List (List ℕ)}
    (hr : Reduced l) (hp : compProd l = α.val) :
    (survivingWords 0 α).ncard = 2 ^ nonselfCount l := by
  have h : Subtype.val '' survivingWords 0 α = (ribbonClass l : Set (List ℕ)) := by
    ext b
    constructor
    · rintro ⟨β, hβ, rfl⟩
      apply (mem_ribbonClass hr β.property.1 β.property.2).2
      rw [hp]
      exact (mem_survivingWords_zero.mp hβ).symm
    · intro hb
      obtain ⟨r, hor, her⟩ := Finset.mem_image.mp hb
      have hR := hr.oriented (mem_orientationLists.mp hor)
      let β : RibbonWord := ⟨compProd r, hR.product_parts, hR.product_ne_nil⟩
      refine ⟨β, ?_, her⟩
      apply mem_survivingWords_zero.mpr
      rw [← hp]
      have hb' : β.val ∈ ribbonClass l := Finset.mem_image.mpr ⟨r, hor, rfl⟩
      exact ((mem_ribbonClass hr β.property.1 β.property.2).mp hb').symm
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective, h, Set.ncard_coe_finset]
  exact card_ribbonClass hr

/-- The full lower-width class size is determined by the canonical reversal count. -/
theorem survivingWords_ncard_of_lt_endpoint {α : RibbonWord} {l : List (List ℕ)}
    (hr : Reduced l) (hp : compProd l = α.val) {w : ℕ} (hw : w < endpointWidth α) :
    (survivingWords w α).ncard = 2 ^ nonselfCount l := by
  rw [survivingWords_eq_zero_of_lt_endpoint α hw, survivingWords_zero_ncard hr hp]

/-- Canonical data used by the marked fiber and by the threshold inverse. -/
structure AlignedWords (α : RibbonWord) where
  outer : RibbonWord
  inner : RibbonWord
  product : α = composeWord outer inner
  ends : endpointWidth α = endpointWidth inner
  head : α.val.headD 0 = inner.val.headD 0
  last : α.val.getLastD 0 = inner.val.getLastD 0
  outer_nonrow : 2 ≤ outer.val.length
  inner_nonrow : 2 ≤ inner.val.length
  inner_asymmetric : reverseWord inner ≠ inner
  mates : ∀ β ∈ survivingWords 0 α, ∃ mate : RibbonWord,
    wordSchur 0 mate = wordSchur 0 outer ∧
      (β = composeWord mate inner ∨ β = composeWord mate (reverseWord inner))

/-- Cut just before the final nonselfreflecting factor, including every trailing
selfreflecting factor with the inner. -/
theorem exists_alignedWords {α : RibbonWord} {l : List (List ℕ)}
    (hl : Reduced l) (hp : compProd l = α.val) (ht : 2 ≤ nonselfCount l) :
    Nonempty (AlignedWords α) := by
  obtain ⟨L, a, R, _, _, _, hL, hR, hcomp, hol, hrl, hne, hhead, hlast, halign⟩ :=
    rightmost_aligned_split hl ht
  let inner : RibbonWord := ⟨compProd (a :: R), hR.product_parts, hR.product_ne_nil⟩
  let outer : RibbonWord := ⟨compProd L, hL.product_parts, hL.product_ne_nil⟩
  have hend : endpointWidth α = endpointWidth inner := by
    unfold endpointWidth
    rw [← hp, List.headD_eq_head?_getD, List.getLastD_eq_getLast?, hhead, hlast]
    simp only [inner, List.headD_eq_head?_getD, List.getLastD_eq_getLast?]
  have hf : α.val.headD 0 = inner.val.headD 0 := by
    simpa only [List.headD_eq_head?_getD, ← hp] using congrArg (·.getD 0) hhead
  have hg : α.val.getLastD 0 = inner.val.getLastD 0 := by
    simpa only [List.getLastD_eq_getLast?, ← hp] using congrArg (·.getD 0) hlast
  refine ⟨⟨outer, inner, Subtype.ext (hp.symm.trans hcomp), hend, hf, hg, hol, hrl,
    fun e => hne (congrArg Subtype.val e), ?_⟩⟩
  intro β hβ
  have hbr : ribbonParts β.val = ribbonParts (compProd l) := by
    rw [hp]
    exact mem_survivingWords_zero.mp hβ
  obtain ⟨b, hb, hb0, hbr, he | he⟩ := (halign β.val β.property.1 β.property.2).mp hbr
  all_goals
    let mate : RibbonWord := ⟨b, hb, hb0⟩
    refine ⟨mate, ?_, ?_⟩
    · rw [wordSchur_zero, wordSchur_zero]
      exact congrArg rationalRibbon hbr
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr (Subtype.ext he)

private theorem profile_card_gt_one {n : ℕ} (P : Profile n) (hn : 0 < n) :
    1 < P.cells.card := by
  rw [profile_cells_card]
  have h : (∑ _ : Fin (n + 1), (1 : ℕ)) ≤ ∑ i, P.r i :=
    Finset.sum_le_sum fun i _ => P.r_pos i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  change n + 1 ≤ ∑ i, P.r i at h
  omega

/-- The exact ambient marked-fiber description, with the legal mark derived from the
canonical factors and the shorter original end. -/
theorem canonical_marked_fiber {α : RibbonWord} {l : List (List ℕ)} (hl : Reduced l)
    (hp : compProd l = α.val) (ht : 2 ≤ nonselfCount l) {w : ℕ}
    (hw : 0 < w) (hw' : w < endpointWidth α) :
    ∃ (outer inner : RibbonWord) (ω : MarkedInner),
      α = composeWord outer inner ∧ ω.E = wordShape w inner ∧ ω.IsLegal ∧
      (∀ D : Diagram, IsSkew D → (cellSchur D = wordSchur w α ↔
        ∃ A : Diagram, IsConnectedSkew A ∧ cellSchur A = wordSchur 0 outer ∧
          ∃ u : ℤ × ℤ, D = SkewGluing.translate u (ω.compose A) ∨
            D = SkewGluing.translate u (ω.rotate.compose A))) ∧
      (∀ A : Diagram, IsConnectedSkew A → cellSchur A = wordSchur 0 outer →
        1 < A.card ∧ 1 < ω.E.card ∧ ω.rotate.E.card = ω.E.card ∧
        A.card < (wordShape w α).card ∧ ω.E.card < (wordShape w α).card) := by
  obtain ⟨S⟩ := exists_alignedWords hl hp ht
  have hn : 0 < (wordProfile S.inner).1 := by
    have h := length_wordProfile S.inner
    have hlen := S.inner_nonrow
    omega
  obtain ⟨n, hn'⟩ : ∃ n, (wordProfile S.inner).1 = n + 1 :=
    ⟨(wordProfile S.inner).1 - 1, by omega⟩
  let P : Profile (n + 1) := hn' ▸ (wordProfile S.inner).2
  have hP : wordProfile S.inner = ⟨n + 1, P⟩ := Sigma.ext hn' (by simp [P])
  have hg : ∀ j, P.g j = 0 := by
    have h : (fun Q : (k : ℕ) × Profile k => ∀ j, Q.2.g j = 0) (wordProfile S.inner) :=
      wordProfile_g S.inner
    rw [hP] at h
    exact h
  have hends : w < P.r 0 ∧ w < P.r (Fin.last (n + 1)) := by
    rw [S.ends, endpointWidth_eq hP] at hw'
    exact lt_min_iff.mp hw'
  have hE : (endMark P w).E = wordShape w S.inner := by
    unfold wordShape
    rw [hP]
    rfl
  refine ⟨S.outer, S.inner, endMark P w, S.product, hE,
    end_mark_legal P w hw hends.2 hends.1 hg, ?_, ?_⟩
  · intro D hD
    rw [congrArg (wordSchur w) S.product]
    have he := congrArg (survivingWords 0) S.product
    exact marked_fiber_of_aligned hP S.outer hw hends.2 hends.1
      (fun β hβ => S.mates β (he.symm ▸ hβ)) hD
  · intro A hA hSchur
    let Q := (wordProfile S.outer).2
    have hq : 0 < (wordProfile S.outer).1 := by
      have := length_wordProfile S.outer
      have := S.outer_nonrow
      omega
    have hA' : A.card = Q.cells.card := by
      apply Plan.card_eq_of_cellSchur_eq hA Q.isConnectedSkew_cells
      have hQ : Q.cells = wordShape 0 S.outer := by
        unfold wordShape
        rw [thickening_zero]
      rw [hQ, cellSchur_wordShape]
      exact hSchur
    have hm := profile_card_gt_one Q hq
    have hi := profile_card_gt_one P (Nat.succ_pos n)
    have hsmall := end_mark_factors_smaller P Q w (wordProfile_g S.outer) hm hi
    obtain ⟨u, hu⟩ := endMark_compose_word hP S.outer w
    change (endMark P w).compose (thickening 0 Q).cells = _ at hu
    rw [thickening_zero, ← S.product] at hu
    have hc := congrArg Finset.card hu
    rw [Plan.MarkFacts.card_translate] at hc
    have hE : 1 < (endMark P w).E.card := by
      change 1 < (thickening w P).cells.card
      rw [thickening_cells_card]
      omega
    have hr : (endMark P w).rotate.E.card = (endMark P w).E.card :=
      Finset.card_image_of_injective _ neg_injective
    exact ⟨hA'.symm ▸ hm, hE, hr, hA'.symm ▸ (hc ▸ hsmall.1), hc ▸ hsmall.2⟩

/-- The above-threshold reduction with the one remaining input exposed: literal
fixed-inner recovery at the shorter end for nonpalindromic inners. -/
theorem survivingWords_eq_orbit_of_boundary_coverage (α : RibbonWord) {w : ℕ}
    (hw : endpointWidth α ≤ w)
    (hinv : ∀ ρ : RibbonWord, reverseWord ρ ≠ ρ →
      Function.Injective (fun A : RibbonWord =>
        wordSchur (endpointWidth ρ) (composeWord A ρ))) :
    survivingWords w α = {α, reverseWord α} := by
  obtain ⟨l, hl, hp⟩ := exists_reduced α.property.1 α.property.2
  by_cases hsmall : nonselfCount l ≤ 1
  · exact survivingWords_eq_orbit_of_reduced hl hp hsmall w
  obtain ⟨S⟩ := exists_alignedWords hl hp (by omega)
  rw [S.ends] at hw
  have he := congrArg (survivingWords 0) S.product
  rw [S.product]
  exact survivingWords_eq_orbit_of_aligned_inverse hw
    (fun β hβ => by obtain ⟨mate, _, hm⟩ := S.mates β (he.symm ▸ hβ); exact ⟨mate, hm⟩)
    (hinv S.inner S.inner_asymmetric)

/-- The literal whole-reflection orbit is a singleton exactly when no canonical
factor is nonselfreflecting. -/
theorem reflection_orbit_ncard {α : RibbonWord} {l : List (List ℕ)}
    (hl : Reduced l) (hp : compProd l = α.val) :
    ({α, reverseWord α} : Set RibbonWord).ncard = 2 ^ min (nonselfCount l) 1 := by
  have hor : reverseWord α = α ↔ nonselfCount l = 0 := by
    rw [Subtype.ext_iff]
    change α.val.reverse = α.val ↔ _
    rw [← hp, product_reverse_eq_iff hl]
  by_cases h : nonselfCount l = 0
  · rw [hor.mpr h]
    simp [h]
  · rw [Set.ncard_pair (Ne.symm (mt hor.mp h)), min_eq_right (Nat.pos_of_ne_zero h)]
    rfl

end SkewRibbonThickening
