/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.FiniteResponseClosures
import SkewRibbonRecognition.Children.MixedActiveClock
import SkewRibbonRecognition.Completion.RotBaselineProducer
import SkewRibbonRecognition.Children.MateLanding

/-!
# The finite response blocks in their own fields

Formalizes `ph:finite-block` in `shields-2026-skew-ribbon-recognition.tex`.
The ordinary and mixed blocks retain the actual returned clocks and the
separately rebuilt opposite fields.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- Dependence on a single returned clock, with a denominator nonzero in this own field. -/
def FineClockRational {L : LandingData} (clock f : CoordField (FineCoords L)) : Prop :=
  ∃ P Q : Polynomial ℚ,
    Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) clock ≠ 0 ∧
    f * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) clock =
      P.eval₂ (Rat.castHom (CoordField (FineCoords L))) clock

/-- The complete affine ordinary or empty neutral block of `ph:finite-block` at the native lists. -/
def OrdinaryOwnFinite (L : LandingData) (s t : ℕ) : Prop :=
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsOrd L t) (landingRows L).card
  let f := fineF L t L.μ.period.toNat s L.δ B C
  let A := fineA t L.μ.period.toNat s L.δ B C
  let b := fineB t L.μ.period.toNat s L.δ B C
  (∀ m : ℕ, 2 ≤ m → m ≤ L.M → ∀ i, f m i = 0) ∧
    (∀ σ, OrdinaryShape L s t σ) ∧ (∀ i j, A i j = -A j i) ∧
    (∀ p g, ∃ q : ℚ, A (.inl p) (.inr g) = (q : CoordField (FineCoords L))) ∧
    (∀ i, f 1 i = (∑ j, A i j * coordElt (inFine L j)) + b i) ∧
    ∀ i, FineClockRational (coordElt (clockCoord L s)) (b i)

/-- The ordinary or empty block is read before substituting the moving clock, and retains its
actual intercept. -/
theorem ordinary_own_finite_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hp : L.μ.HasPhases (s : ℤ) (t : ℤ)) : OrdinaryOwnFinite L s t := by
  unfold OrdinaryOwnFinite
  intro B C f A b
  obtain ⟨hshape, htail⟩ := ordinary_response_closure_of_current hb hcur hc hp
  obtain ⟨d, hd, hfirst⟩ := exists_first_grade L
  have o := originalMark_of_branch hb
  have Hb := emptyBaselineHyp_of_current o hcur hc hp
  have bd := ordinary_landing_bundle o hc hp d hd hfirst (landingWaveCurrents_of_first Hb d hfirst)
  have h2 : ∀ i j, partialField (inFine L j) (f 2 i) = 0 := by
    intro i j
    have hM : 3 ≤ L.M := L.span_ge
    change partialField (inFine L j) (fineF L t L.μ.period.toNat s L.δ B C (2 : ℕ) i) = 0
    rw [htail 2 le_rfl (by omega) i, map_zero]
  refine ⟨htail, hshape, bd.skew, fun p g => fineA_PG_rat bd.hs bd.hD bd.hAvan p g, ?_, ?_⟩
  · intro i
    change f 1 i = (∑ j, A i j * coordElt (inFine L j)) +
      (f 1 i - ∑ j, A i j * coordElt (inFine L j))
    ring
  · intro i
    obtain ⟨P, Q, _, hQ, hPQ⟩ := exists_ratfun_of_partialField_eq_zero (b i) (clockCoord L s)
      (fun c hc' => partialField_fineB_of_ne_clock bd.lists bd.hD bd.hin bd.mates h2 bd.fb.hess bd.hb c hc' i)
    exact ⟨P, Q, hQ, hPQ⟩

/-- The two ordinary fields, for the actual whole rotation, are rebuilt independently. -/
theorem ordinary_paired_finite_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hp : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    OrdinaryOwnFinite L s t ∧ OrdinaryOwnFinite L.rotate (L.μ.width - t) (L.μ.width - s) := by
  refine ⟨ordinary_own_finite_of_current hb hcur hc hp, ?_⟩
  have hrot : L.rotate.μ.case = .a := by change L.μ.case.rotate = .a; rw [hc]; rfl
  have hp' : L.rotate.μ.HasPhases ((L.μ.width - t : ℕ) : ℤ) ((L.μ.width - s : ℕ) : ℤ) := by
    rcases hp with ⟨he, hs, ht⟩ | ⟨hW, hph⟩
    · have hv := emptyWidth he
      rw [hv, Nat.zero_sub, Nat.zero_sub]
      exact hasPhases_rotate L.legal (Or.inl ⟨he, rfl, rfl⟩) (by simp [hv])
    · exact (emptyBaselineHyp_rotate_of_current hb hcur hc hph hW).hph
  exact ordinary_own_finite_of_current (branchCtx_rotate hb) ((currentEq_rotate L).mpr hcur) hrot hp'

/-- The mixed neutral finite block, including its clock-dependent affine intercept and all
stationary denominator values. This does not zero the order-`M` substituted denominator tail. -/
def MixedOwnFinite (L : LandingData) (s t : ℕ) (σ : Fin (landingRows L).card) : Prop :=
  let B := listOf (landingRows L) (landingRows L).card
  let C := listOf (landingColsMix L s t) (landingRows L).card
  let f := fineMixedF L t L.μ.period.toNat L.δ B C σ
  let A := fun i j => partialField (inFine L j) (f 1 i)
  let θ : CoordField (FineCoords L) := -coordElt (clockG L s)
  (∀ i, f L.M i = 0) ∧
    (∀ m : ℕ, m ≤ L.M → ∀ p, f m (.inl p) = 0) ∧
    (∀ (m : ℤ), 2 ≤ m → m < L.M → ∀ g, FineClockRational θ (f m (.inr g))) ∧
    (∀ i j, A i j = -A j i) ∧
    ∀ g : OutsideG L.μ.E L.μ.width,
      ∃ q : OutsideG L.μ.E L.μ.width → ℚ, ∃ b : CoordField (FineCoords L),
        (∀ g', A (.inr g) (.inr g') = (q g' : CoordField (FineCoords L))) ∧
          f 1 (.inr g) = (∑ g', (q g' : CoordField (FineCoords L)) * coordElt (inFine L (.inr g'))) + b ∧
          FineClockRational θ b

/-- The mixed affine conclusion follows row by row: the nonzero row has its sole signed partner,
whereas a zero row is outside-constant and descends to the true clock. -/
theorem mixed_own_finite_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) : MixedOwnFinite L s t σ := by
  classical
  unfold MixedOwnFinite
  intro B C f A θ
  have hph := hasPhases_of_isPhases hc hp
  obtain ⟨hnum, hmid⟩ := mixed_finite_responses_of_current hb hcur hc hph σ hσ
  obtain ⟨hM, _, hsk, _, _⟩ := mixedFiniteBlock_of_current hb hcur hc hph σ hσ
  have nl := mixedListFacts hc hph
  rw [funext nl.hB, funext nl.hC] at hM hsk
  refine ⟨hM, hnum, hmid, hsk, ?_⟩
  intro g
  by_cases hrow : ∃ g' : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr g) (.inr g') ≠ 0
  · obtain ⟨g', hg'⟩ := hrow
    have hOL := mixed_row_on_line_of_current hb hcur hc hp σ hσ g
    have hline := (mixed_active_line_of_current hb hcur hc hp σ hσ g g' hg').1
    obtain ⟨q, _, hA, hF⟩ := mixed_active_fine_value hb hcur hc hph σ hσ g g' hline hOL hg'
      (mixed_clock_at_active_of_current hb hcur hc hp σ hσ g g' hg')
    refine ⟨fun j => if j = g' then q else 0, 0, ?_, ?_, ⟨0, 1, by simp, by simp⟩⟩
    · intro j
      change partialField (inFine L (.inr j))
        (fineMixedF L t L.μ.period.toNat L.δ B C σ 1 (.inr g)) =
          ((if j = g' then q else 0 : ℚ) : CoordField (FineCoords L))
      by_cases hj : j = g'
      · subst j; simpa using hA
      · rw [ite_eq_right hj, Rat.cast_zero]
        by_contra hne
        have hweight := hOL (.inr j) hne
        have hjpos := (Finset.mem_Ioo.mp (Finset.mem_filter.mp j.2).1).1
        have hgpos := (Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1).1
        have hrpos := L.legal.period_pos
        simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg (by omega : 0 ≤ j.val),
          Int.toNat_of_nonneg (by omega : 0 ≤ g.val), Int.toNat_of_nonneg hrpos.le] at hweight
        exact hj (Subtype.ext (by omega))
    · dsimp only [f, B, C]
      rw [hF, Finset.sum_eq_single g']
      · simp
      · intro j _ hj; simp [hj]
      · simp
  · have hz (j : OutIn L) : A (.inr g) j = 0 := by
      dsimp only [A, f, B, C]
      rcases j with p | g'
      · have hp0 := hnum 1 (by have h : 3 ≤ L.M := L.span_ge; omega) p
        simp only [Nat.cast_one] at hp0
        rw [hsk, hp0, map_zero, neg_zero]
      · apply (fineMap L).injective
        rw [map_zero, ← firstMatrix_mixed_fine hc hph σ hσ]
        exact not_ne_iff.mp fun h => hrow ⟨g', h⟩
    obtain ⟨_, _, hl, hD, _, _⟩ := mixed_private_hyps hc hph σ hσ
    have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o h => hin_landing o h
    have hF2 := fineMixed_outside_zero_of_block hb hcur hc hph σ hσ (m := 2) le_rfl
      (by have h : 3 ≤ L.M := L.span_ge; omega)
    -- Apply the low/high aliases to the current row only.
    have hclock (c : FineCoords L) (hcn : c ≠ clockG L s) : partialField c (f 1 (.inr g)) = 0 := by
      by_cases hE : c ∈ eulerSet L
      · unfold eulerSet at hE
        rcases Finset.mem_union.mp hE with hE | hE
        · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hE
          obtain ⟨p, hp'⟩ := partialField_lowP_fineMixedF hl hD hin (mixed_lowP_mate hc hph) ha σ 1 (.inr g)
          rw [hp', show (1 : ℤ) + 1 = 2 by norm_num, hF2]
        · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hE
          exact hz (.inl p)
      · by_cases hG : c ∈ gSet L t
        · unfold gSet at hG
          rcases Finset.mem_union.mp hG with hG | hG
          · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hG
            have has : a ≠ s := fun h => hcn (by rw [h]; rfl)
            obtain ⟨g', hg⟩ := partialField_lowG_fineMixedF hl hD hin ha (mixed_lowG_mate hc hph a ha has) σ 1 (.inr g)
            rw [hg, show (1 : ℤ) + 1 = 2 by norm_num, hF2]
          · obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hG
            exact hz (.inr g')
        · exact partialField_fineMixedF_of_nonmoving hl hD hin c hE hG σ 1 (.inr g)
    obtain ⟨P, Q, _, hQ, hPQ⟩ := exists_ratfun_of_partialField_eq_zero (f 1 (.inr g)) (clockG L s) hclock
    have hev (R : Polynomial ℚ) : (R.comp (-Polynomial.X)).eval₂
        (Rat.castHom (CoordField (FineCoords L))) θ =
          R.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) := by
      rw [Polynomial.eval₂_comp]; simp [θ]
    refine ⟨fun _ => 0, f 1 (.inr g), fun g' => by rw [hz, Rat.cast_zero], by simp,
      P.comp (-Polynomial.X), Q.comp (-Polynomial.X), by rwa [hev], by rwa [hev, hev]⟩

/-- The zero mixed numerator survives the complete moving return, including at order `M`. -/
theorem mixed_actual_numerator_zero_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (m : ℕ) (hm : m ≤ L.M) (p : OutsideP L.μ.E L.μ.width) :
    coeffZ (m : ℤ) (mixedKindF true (landingBaseAlphabet L s t) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ
      (inPos L (.inl p))) = 0 := by
  have hph := hasPhases_of_isPhases hc hp
  obtain ⟨hs, _, hl, hD, _, _⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨hnum, _⟩ := mixed_finite_responses_of_current hb hcur hc hph σ hσ
  have hr := (period_toNat_pos L).1
  rw [mixedF_eq_twist s t (Or.inr hc) hs hr.ne' L.δ _ _ hl hD σ true _
    (fun h => by contradiction) m]
  refine Finset.sum_eq_zero fun j hj => ?_
  have he : coeffZ (j : ℤ) (mixedKindF true (alphabet (fineH L t)) L.μ.period.toNat
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ L.δ (inPos L (.inl p))) = 0 :=
    hnum j (by have := Finset.mem_range.mp hj; omega) p
  rw [he, map_zero, map_zero]

/-- Both mixed fields of the original and the oppositely oriented landing, with the latter's
actual case `(c)` normalized by whole antitransposition. Each current is the current of its own
physical presentation; no pivot, inverse, or coefficient is moved between fields. -/
theorem mixed_paired_finite_of_currents {n : ℕ} {F H : Diagram} {χ ψ : Chart}
    {L : LandingData} {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (hw' : L.rotate.μ.W.Nonempty) (hcur' : CurrentEq (L.rotate.anti hw')) :
    MixedOwnFinite L s t σ ∧ ∃ σ' : Fin (landingRows (L.rotate.anti hw')).card,
      listOf (landingColsMix (L.rotate.anti hw') (L.μ.width - t) (L.μ.width - s))
        (landingRows (L.rotate.anti hw')).card σ' = (L.μ.width - t : ℕ) ∧
      MixedOwnFinite (L.rotate.anti hw') (L.μ.width - t) (L.μ.width - s) σ' := by
  have hcase : (L.rotate.anti hw').μ.case = .d := by
    change L.μ.rotate.anti.case = .d
    rw [MarkedInner.anti_case, MarkedInner.rotate_case, hc]
    rfl
  have hW := nonempty_of_mixed L.legal (Or.inr hc)
  have hR : L.rotate.μ.IsLegalNonempty := ⟨L.rotate.legal, hw'⟩
  have hpR := isPhases_rotate (show L.μ.IsLegalNonempty from ⟨L.legal,hW⟩) hp
  have hph := hasPhases_of_isPhases hc hp
  obtain ⟨ht, hts, hs, _⟩ := mixed_phases L.legal hc hph
  have hsn : (((L.μ.width - t : ℕ)) : ℤ) = L.μ.widthZ - t := by
    change (((L.μ.width - t : ℕ)) : ℤ) = (L.μ.width : ℤ) - t
    omega
  have htn : (((L.μ.width - s : ℕ)) : ℤ) = L.μ.widthZ - s := by
    change (((L.μ.width - s : ℕ)) : ℤ) = (L.μ.width : ℤ) - s
    omega
  have hp' : (L.rotate.anti hw').μ.IsPhases (((L.μ.width - t : ℕ)) : ℤ) (((L.μ.width - s : ℕ)) : ℤ) := by
    rw [hsn, htn]
    exact hR.isPhases_anti hpR
  obtain ⟨σ', hσ'⟩ := exists_contact_column hcase (hasPhases_of_isPhases hcase hp')
  simp only [Int.toNat_natCast] at hσ'
  exact ⟨mixed_own_finite_of_current hb hcur hc hp σ hσ, σ', hσ',
    mixed_own_finite_of_current (branchCtx_at (branchCtx_rotate hb) hw') hcur' hcase hp' σ' hσ'⟩

/-- Both original sources have the ordinary or empty finite block in their own fields. -/
theorem ordinary_finite_both_fields {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hp : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    OrdinaryOwnFinite L s t ∧ ∃ L' : LandingData, L'.μ = L.μ ∧ L'.E = L.U ∧ L'.U = L.E ∧
      CurrentEq L' ∧ OrdinaryOwnFinite L' s t := by
  obtain ⟨L', hμ, _, _, _, hE, hU, hcur', _, hb'⟩ := mate_landing_of_current hb hcur
  exact ⟨ordinary_own_finite_of_current hb hcur hc hp, L', hμ, hE, hU, hcur',
    ordinary_own_finite_of_current hb' hcur' (hμ ▸ hc) (hμ ▸ hp)⟩

/-- The original mixed mate uses its own contact column and independently rebuilt field. -/
theorem mixed_finite_both_fields {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    MixedOwnFinite L s t σ ∧ ∃ L' : LandingData, L'.μ = L.μ ∧ L'.E = L.U ∧ L'.U = L.E ∧
      CurrentEq L' ∧ ∃ σ' : Fin (landingRows L').card,
        listOf (landingColsMix L' s t) (landingRows L').card σ' = s ∧ MixedOwnFinite L' s t σ' := by
  obtain ⟨L', hμ, _, _, _, hE, hU, hcur', _, hb'⟩ := mate_landing_of_current hb hcur
  have hc' : L'.μ.case = .d := hμ ▸ hc
  have hp' : L'.μ.IsPhases (s : ℤ) (t : ℤ) := hμ ▸ hp
  obtain ⟨σ', hσ'⟩ := exists_contact_column hc' (hasPhases_of_isPhases hc' hp')
  simp only [Int.toNat_natCast] at hσ'
  exact ⟨mixed_own_finite_of_current hb hcur hc hp σ hσ, L', hμ, hE, hU, hcur', σ', hσ',
    mixed_own_finite_of_current hb' hcur' hc' hp' σ' hσ'⟩

end SkewRibbonRecognition
