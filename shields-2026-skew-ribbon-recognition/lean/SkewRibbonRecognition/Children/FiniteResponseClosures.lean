/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.OrdinaryOppositeShape
import SkewRibbonRecognition.Cofaces.OrdPinWire
import SkewRibbonRecognition.Cofaces.ToepMixedBlockHyps
import SkewRibbonRecognition.Cofaces.ToepMixedClockRat
import SkewRibbonRecognition.Cofaces.ToepMixedConv

/-! # Neutral finite response closures at an actual comparison

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:finite-block`, `ph:first-response`, and `ph:gradient`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

/-- The entire ordinary or empty neutral tail through `M` vanishes at the supplied current,
not only its outside derivatives (`ph:finite-block`). The first shape uses the opposite own
field to exclude the numerator block. -/
theorem ordinary_response_closure_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .a) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) :
    (∀ σ, OrdinaryShape L s t σ) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ L.M → ∀ o,
      fineF L t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) m o = 0) := by
  let o := originalMark_of_branch hb
  have hBase := emptyBaselineHyp_of_current o hcur hc hph
  obtain ⟨μ, hμ, hfirst⟩ := exists_first_grade L
  have hwave := landingWaveCurrents_of_first hBase μ hfirst
  have d := wholeData_ordinary_landing o hc hph μ hμ hfirst hwave
  have hk := finiteBlock_ordinary_landing o hc hph μ hμ hfirst hwave
  obtain ⟨hB, hC⟩ := landing_lists_eq hc hph
  rw [hB, hC] at hk
  refine ⟨fun σ => ordinaryShape_of_landing_current hb hcur hc hph σ
    (landingBranchIInput_of_opposite_columns n F H χ ψ L hb hcur s t hc hph σ), ?_⟩
  intro m hm hmM i
  rcases lt_or_eq_of_le hmM with hlt | rfl
  · have hpos : (inPos L i : ℤ) < (L.μ.period.toNat : ℤ) + L.μ.width := by
      obtain ⟨hr, hsp⟩ := period_span L.legal
      have hrz : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
      rw [hrz, ← hsp]
      rcases i with p | g
      · have hp := Finset.mem_Ioo.mp (Finset.mem_filter.mp p.2).1
        change (p.val.toNat : ℤ) < span L.μ.E
        omega
      · have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
        change (g.val.toNat : ℤ) < span L.μ.E
        omega
    have hwr : (L.w : ℤ) < L.μ.period.toNat := by
      have := L.w_lt; omega
    exact fineF_mid_eq_zero d.lists d.hD d.hin (fineMates_of_hasPhases hc hph) d.hs m
      (d.hmid m hm hmM)
      (by simpa only [Nat.cast_add, Nat.cast_one] using d.hmid (m + 1) (by omega) (by omega))
      i (mid_weight_hyps i m hm rfl hwr hpos)
  · exact hk.1 i

private theorem mixed_numerator_zero_of_outside {k : ℕ} {B C : Fin k → ℤ}
    (hl : MixedWholeLists L B C) (hD : IsUnit (fixedBlock (alphabet (fineH L t))
      L.μ.period.toNat B C).det) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin k) (m : ℤ)
    (hn : ∀ p q : OutsideP L.μ.E L.μ.width,
      partialField (inFine L (.inl q))
        (fineMixedF L t L.μ.period.toNat L.δ B C σ m (.inl p)) = 0)
    (hn1 : ∀ p q : OutsideP L.μ.E L.μ.width,
      partialField (inFine L (.inl q))
        (fineMixedF L t L.μ.period.toNat L.δ B C σ (m + 1) (.inl p)) = 0)
    (p : OutsideP L.μ.E L.μ.width) :
    fineMixedF L t L.μ.period.toNat L.δ B C σ m (.inl p) = 0 := by
  let f := fineMixedF L t L.μ.period.toNat L.δ B C σ m (.inl p)
  have hE : fineEuler L f = 0 := by
    rw [fineEuler_apply]
    refine Finset.sum_eq_zero fun c hmem => ?_
    have hz : partialField c f = 0 := by
      unfold eulerSet at hmem
      rcases Finset.mem_union.mp hmem with hlow | hout
      · obtain ⟨k₀, hk₀, rfl⟩ := Finset.mem_image.mp hlow
        obtain ⟨q, hq⟩ := partialField_lowP_fineMixedF hl hD (fun o h => hin_landing o h)
          (mixed_lowP_mate hc hph) hk₀ σ m (.inl p)
        exact hq.trans (hn1 p q)
      · obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hout
        exact hn p q
    rw [hz, mul_zero]
  have hw : fineEuler L f = -f := fineEuler_fineMixedF_P hD σ m p
  rw [hE] at hw
  exact neg_eq_zero.mp hw.symm

set_option maxHeartbeats 2400000 in
/-- The mixed neutral numerator vanishes from order zero through the original horizon;
all intermediate denominator responses are rational in the returned clock. -/
theorem mixed_finite_responses_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    let B := listOf (landingRows L) (landingRows L).card
    let C := listOf (landingColsMix L s t) (landingRows L).card
    let f := fineMixedF L t L.μ.period.toNat L.δ B C σ
    (∀ m : ℕ, m ≤ L.M → ∀ p, f m (.inl p) = 0) ∧
      (∀ (m : ℤ), 2 ≤ m → m < L.M → ∀ g : OutsideG L.μ.E L.μ.width,
        ∃ P Q : Polynomial ℚ,
          Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) ≠ 0 ∧
          f m (.inr g) * Q.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) =
            P.eval₂ (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s))) := by
  intro B C f
  obtain ⟨_, _, hl, hD, hlo, hσB⟩ := mixed_private_hyps hc hph σ hσ
  have nl := mixedListFacts hc hph
  obtain ⟨hM, _, _, hsec, _⟩ := mixedFiniteBlock_of_current hb hcur hc hph σ hσ
  rw [funext nl.hB, funext nl.hC] at hM hsec
  have hF (m : ℤ) (hm : 2 ≤ m) (hmM : m ≤ L.M) (o j : OutIn L) :
      partialField (inFine L j) (f m o) = 0 :=
    fineMixed_outside_zero_of_block hb hcur hc hph σ hσ hm hmM o j
  have hspan : 3 ≤ L.M := L.span_ge
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o h => hin_landing o h
  have hP1 : ∀ p, f 1 (.inl p) = 0 := fun p =>
    fineMixed_P_zero hl hD hin (mixed_lowP_mate hc hph) σ (hF 2 le_rfl (by omega)) hsec p
  refine ⟨?_, ?_⟩
  · intro m hm p
    rcases m with _ | m
    · apply mixed_numerator_zero_of_outside hl hD hc hph σ 0 _ _ p
      · intro p q
        exact fineMixedF_zero_outside t L.μ.period.toNat L.δ _ _ σ hlo hl.hC hD hσB hin
          (.inl p) (.inl q)
      · intro p q
        change partialField (inFine L (.inl q)) (f 1 (.inl p)) = 0
        rw [hP1, map_zero]
    rcases m with _ | m
    · exact hP1 p
    · by_cases hmM : m.succ.succ = L.M
      · have he : (m.succ.succ : ℤ) = (L.M : ℤ) := by exact_mod_cast hmM
        rw [he]
        exact hM (.inl p)
      · apply mixed_numerator_zero_of_outside hl hD hc hph σ (m.succ.succ : ℤ) _ _ p
        · intro p q; exact hF _ (by omega) (by omega) _ _
        · intro p q; exact hF _ (by omega) (by omega) _ _
  · intro m hm hmM g
    obtain ⟨P, Q, _, hQe, hPQ⟩ := exists_ratfun_of_partialField_eq_zero (f m (.inr g))
      (clockG L s) (fun c h => partialField_fineMixedF_clock_free hl hD hin
        (mixed_lowP_mate hc hph) (mixed_lowG_mate hc hph) σ m (hF m hm hmM.le)
        (hF (m + 1) (by omega) (by omega)) c h (.inr g))
    have hev (R : Polynomial ℚ) : (R.comp (-Polynomial.X)).eval₂
        (Rat.castHom (CoordField (FineCoords L))) (-coordElt (clockG L s)) =
        R.eval₂ (Rat.castHom (CoordField (FineCoords L))) (coordElt (clockG L s)) := by
      rw [Polynomial.eval₂_comp]; simp
    exact ⟨P.comp (-Polynomial.X), Q.comp (-Polynomial.X), by rw [hev]; exact hQe,
      by rw [hev, hev]; exact hPQ⟩

end SkewRibbonRecognition
