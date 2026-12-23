-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedMatrixPowerClosure.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedMatrixPowerClosure.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedMatrixPowerClosure.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedRowWeight
import SkewRibbonRecognition.Cofaces.ToepMixedUnique

/-! # Constant mixed first matrices at the actual current

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

attribute [local instance] Classical.propDecidable

variable {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData} {s t : ℕ}

set_option maxHeartbeats 12800000 in
/-- Read the weight line and the coarse half-turn directly from the actual current and mates. -/
theorem mixed_active_line_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width)
    (he : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    a.val + b.val = L.μ.period + s + t + L.δ ∧ HalfTurnPair L := by
  have hp := hasPhases_of_isPhases hc hph
  have nl := mixedListFacts hc hp
  have hσN : natColsMix L s t σ = s := by
    have e := nl.hC σ
    rw [hσ] at e
    exact_mod_cast e
  have hM := mates_of_ctx hb
  have hM3 : 3 ≤ L.M := L.span_ge
  have hpa := Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1
  have hpb := Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hfa := active_hent hc hp σ hσ a b he
  have hfb : partialField (inFine L (.inr a)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr b)) ≠ 0 := by
    rw [fine_skew_of_landing_skew hb hcur hc hph σ hσ b a]
    exact neg_ne_zero.mpr hfa
  have hau := lt_of_not_ge fun h => hfa (mixed_wrapped_first_entry_zero hc hp σ hσ a (.inr b) h)
  have hbu := lt_of_not_ge fun h => hfb (mixed_wrapped_first_entry_zero hc hp σ hσ b (.inr a) h)
  obtain ⟨hs, hr0, hl, hD, -, -⟩ := mixed_private_hyps hc hp σ hσ
  rw [← funext nl.hB, ← funext nl.hC] at hl hD
  have hper : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hvr : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hw := L.w_lt
  have hspE : (SkewGluing.span L.E : ℤ) = (SkewGluing.span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have hQM : L.Q = L.M * L.μ.period + L.δ := by
    change (SkewGluing.span L.E : ℤ) - L.w = _
    rw [hspE, ← show (L.M : ℤ) = SkewGluing.span L.V from rfl, hδ]
    ring
  have hQc : (L.Q.toNat : ℤ) = L.Q := Int.toNat_of_nonneg (by
    have : (3 : ℤ) ≤ L.M := by exact_mod_cast hM3
    nlinarith)
  obtain ⟨hBlt, -⟩ := mixed_flags_of_lists hc hp (r := L.μ.period.toNat) (v := L.μ.width)
    hper rfl (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  obtain ⟨-, -, hsv, -⟩ := mixed_phases L.legal hc hp
  set τ : ℕ := if (s : ℤ) < L.δ then 1 else 0 with hτdef
  have hτ : τ ≤ 1 := by simp only [hτdef]; split_ifs <;> omega
  have hβ0 : 0 ≤ (s : ℤ) - L.δ + τ * L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  have hβr : (s : ℤ) - L.δ + τ * L.μ.period < L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  set β : ℕ := ((s : ℤ) - L.δ + τ * L.μ.period).toNat
  have hβc : (β : ℤ) = (s : ℤ) - L.δ + τ * L.μ.period := Int.toNat_of_nonneg hβ0
  have hβ : β < L.μ.period.toNat := by omega
  have hQβ : L.Q.toNat + β = (L.M + τ) * L.μ.period.toNat + s := by
    have e : ((L.Q.toNat + β : ℕ) : ℤ) = (((L.M + τ) * L.μ.period.toNat + s : ℕ) : ℤ) := by
      push_cast
      rw [hQc, hβc, hper, hQM]
      ring
    exact_mod_cast e
  have hBβ : ∀ i, ((natRows L i : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ) := fun i => by
    have := hBlt i
    omega
  obtain ⟨u, hdet⟩ := exists_hN (L := L) s (cellProfile L.V).2
  rw [span_betaDiagramOf, span_profile_xi L] at hdet
  simp only [Int.toNat_natCast] at hdet
  exact activeOnLine_unwrapped hb hM hcur hc hM3 hp hph σ hσN hper rfl L.Q.toNat β τ hQc hβ hτ
    hQβ a b (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (Or.inr hc) hs hr0 hl hD hBβ hfa u hdet

set_option maxHeartbeats 1600000 in
/-- Every entry of the actual `GG` matrix is a rational constant; a nonzero entry forces the
coarse half-turn (`ph:matrix-powers`). The hypothesis is the current equality, not an
assumption that the pair is off the prescribed fiber. -/
theorem mixed_matrix_powers_of_current (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L)
    (hc : L.μ.case = .d) (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s) :
    (∀ a b : OutsideG L.μ.E L.μ.width, ∃ q : ℚ,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) =
        (q : CoordField (LandingCoords L))) ∧
    ((∃ a b : OutsideG L.μ.E L.μ.width,
      firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) → HalfTurnPair L) := by
  have hp := hasPhases_of_isPhases hc hph
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o h => hin_landing o h
  have nl := mixedListFacts hc hp
  obtain ⟨_, _, hl, hD, -, -⟩ := mixed_private_hyps hc hp σ hσ
  obtain ⟨_, _, hsk, hsec, _⟩ := mixedFiniteBlock_of_current hb hcur hc hp σ hσ
  rw [funext nl.hB, funext nl.hC] at hsk hsec
  have hM : 3 ≤ L.M := L.span_ge
  have hF2 := fineMixed_outside_zero_of_block hb hcur hc hp σ hσ (m := 2) le_rfl (by omega)
  have hP := fineMixed_P_zero hl hD hin (mixed_lowP_mate hc hp) σ hF2 hsec
  constructor
  · intro a b
    have hOL : MixedRowOnLine L s t σ (.inr a) := by
      intro j hj
      rcases j with p | g
      · exact (hj (fineMixed_GP_zero hsk hP a p)).elim
      · have he : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
            (.inr a) (.inr g) ≠ 0 := by
          rw [firstMatrix_mixed_fine hc hp σ hσ]
          exact fun hz => hj ((map_eq_zero_iff _ (fineMap L).injective).mp hz)
        have eq := (mixed_active_line_of_current hb hcur hc hph σ hσ a g he).1
        have ha := Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1
        have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
        have hr := L.legal.period_pos
        simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg (by omega : 0 ≤ a.val),
          Int.toNat_of_nonneg (by omega : 0 ≤ g.val), Int.toNat_of_nonneg hr.le]
        omega
    obtain ⟨q, hq, _⟩ := mixed_row_data hb hcur hc hp σ hσ hin (.inr a) hOL
    rw [firstMatrix_mixed_fine hc hp σ hσ]
    exact ⟨q (.inr b), hq (.inr b)⟩
  · rintro ⟨a, b, he⟩
    exact (mixed_active_line_of_current hb hcur hc hph σ hσ a b he).2

end SkewRibbonRecognition
