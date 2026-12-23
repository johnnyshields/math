-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedActiveClock.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedActiveClock.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedActiveClock.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedFirstExclusion
import SkewRibbonRecognition.Children.MixedPositiveCofaces
import SkewRibbonRecognition.Children.MixedRowWeight
import SkewRibbonRecognition.Cofaces.ToepMixedUnique
import SkewRibbonRecognition.Cofaces.ToepMixedHhom
import SkewRibbonRecognition.Cofaces.ToepMixedConv
import SkewRibbonRecognition.Children.SplStationaryHw
import SkewRibbonRecognition.Cofaces.MixedSecondCutoffs
import SkewRibbonRecognition.Children.SecondResponseZeroCtx
import SkewRibbonRecognition.Children.MixedMatrixPowerClosure

/-!
# The active mixed clock derivative

Formalizes `ph:intercept-exclusion` for an actual nonzero outside denominator pair.
The first response has a positive-power clock derivative unless it vanishes. The
first and terminal cutoff pieces then exclude that power at the neutral top.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison
attribute [local instance] Classical.propDecidable

/-- Every nonzero outside derivative of a mixed denominator row lies on its weight line. -/
theorem mixed_row_on_line_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a : OutsideG L.μ.E L.μ.width) : MixedRowOnLine L s t σ (.inr a) := by
  have hph := hasPhases_of_isPhases hc hp
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o h => hin_landing o h
  have nl := mixedListFacts hc hph
  obtain ⟨_, _, hl, hD, -, -⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨_, _, hsk, hsec, _⟩ := mixedFiniteBlock_of_current hb hcur hc hph σ hσ
  rw [funext nl.hB, funext nl.hC] at hsk hsec
  have hM : 3 ≤ L.M := L.span_ge
  have hF2 := fineMixed_outside_zero_of_block hb hcur hc hph σ hσ (m := 2) le_rfl (by omega)
  have hP := fineMixed_P_zero hl hD hin (mixed_lowP_mate hc hph) σ hF2 hsec
  intro j hj
  rcases j with p | g
  · exact (hj (fineMixed_GP_zero hsk hP a p)).elim
  · have he : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
        (.inr a) (.inr g) ≠ 0 := by
      rw [firstMatrix_mixed_fine hc hph σ hσ]
      exact fun hz => hj ((map_eq_zero_iff _ (fineMap L).injective).mp hz)
    have eq := (mixed_active_line_of_current hb hcur hc hp σ hσ a g he).1
    have ha := Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1
    have hg := Finset.mem_Ioo.mp (Finset.mem_filter.mp g.2).1
    have hr := L.legal.period_pos
    simp only [inPos, Sum.elim_inr, Int.toNat_of_nonneg (by omega : 0 ≤ a.val),
      Int.toNat_of_nonneg (by omega : 0 ≤ g.val), Int.toNat_of_nonneg hr.le]
    omega

/-- Above the width, an unwrapped active row on the weight line has positive clock-derivative
weight. The monomial assertion does not require its target to be above the width. -/
private theorem mixed_active_clock_monomial {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width) (hOL : MixedRowOnLine L s t σ (.inr a))
    (hline : a.val + b.val = L.μ.period + s + t + L.δ) :
    ∃ c : ℚ, ∃ m : ℕ, 0 < m ∧
      partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) =
        (c : CoordField (FineCoords L)) * coordElt (clockG L s) ^ m := by
  have hM : 3 ≤ L.M := L.span_ge
  have hin : ∀ o, inKind L o = false → 0 ≤ (inPos L o : ℤ) - L.δ := fun o ho => hin_landing o ho
  obtain ⟨_, _, hA⟩ := mixed_row_data hb hcur hc hph σ hσ hin (.inr a) hOL
  obtain ⟨hs, _, hl, hD, _, _⟩ := mixed_private_hyps hc hph σ hσ
  obtain ⟨ht0, hts, hsv, _⟩ := mixed_phases L.legal hc hph
  have hperiod := L.legal.period_pos
  have hbv := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
  have hr : (L.μ.period.toNat : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hpos := active_input_pos_eq a
  let W₂ : ℤ := s - ((inPos L (.inr a) : ℤ) - L.δ) + L.μ.period.toNat * 2
  let W₁ : ℤ := (L.μ.period.toNat : ℤ) + t - (inPos L (.inr a) : ℤ) + L.δ
  have hW₂ : 0 < W₂ := by dsimp [W₂]; rw [hpos, hr]; omega
  have hW₁ : 0 < W₁ := by dsimp [W₁]; rw [hpos, hr]; omega
  have f2 := fun o j => fineMixed_outside_zero_of_block hb hcur hc hph σ hσ
    (m := 2) (by omega) (by omega) o j
  have f3 := fun o j => fineMixed_outside_zero_of_block hb hcur hc hph σ hσ
    (m := 3) (by omega) (by omega) o j
  exact (mixed_b2_monomial hl hD hin (mixed_lowP_mate hc hph) (mixed_lowG_mate hc hph)
    σ hσ hs (by omega) f2 f3 (.inr a) hA (s-t) W₂.toNat W₁.toNat
    (by omega) (by omega) (by omega) (Int.toNat_of_nonneg hW₂.le)
    (Int.toNat_of_nonneg hW₁.le)).2

set_option maxHeartbeats 4500000 in
/-- The unwanted clock derivative of an actual nonzero mixed row vanishes. -/
theorem mixed_clock_at_active_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (go partner : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr go) (.inr partner) ≠ 0) :
    partialField (clockG L s) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go)) = 0 := by
  have hph := hasPhases_of_isPhases hc hp
  obtain ⟨hline, hHT⟩ := mixed_active_line_of_current hb hcurE hc hp σ hσ go partner hne
  have hrow := mixed_row_on_line_of_current hb hcurE hc hp σ hσ go
  have hf := active_hent hc hph σ hσ go partner hne
  have hpr2 : go.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hf (mixed_wrapped_first_entry_zero hc hph σ hσ go (.inr partner) h)
  have hg := (Finset.mem_Ioo.mp (Finset.mem_filter.mp go.2).1)
  have hg1 : (L.μ.width : ℤ) < go.val := hg.1
  have hsp := (period_span L.legal).2
  have hg2 : go.val < L.μ.period + L.μ.width := by omega
  have hpr1 : 0 ≤ (inPos L (.inr go) : ℤ) - L.δ := hin_landing (.inr go) rfl
  rw [active_input_pos_eq] at hpr1
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have nl := mixedListFacts hc hph
  have hσN : natColsMix L s t σ = s := by
    have := nl.hC σ
    rw [hσ] at this
    exact_mod_cast this
  obtain ⟨hs, hr0, hl', hD', -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [← hB, ← hC] at hl' hD'
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hwl : (L.μ.width : ℤ) < L.μ.period := by
    have := L.legal.2.2.1
    unfold MarkedInner.IsNarrow at this
    omega
  have hper : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hwlt := L.w_lt
  have hN' : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
    MarkedInner.span_compose L.connV L.legal
  have hLQ : L.Q = (span L.E : ℤ) - L.w := rfl
  have hMM : (L.M : ℤ) = span L.V := rfl
  have hQM : L.Q = L.M * L.μ.period + L.δ := by rw [hLQ, hN', ← hMM, hδ]; ring
  have hM3 : 3 ≤ L.M := L.span_ge
  have hQnn : 0 ≤ L.Q := by
    have : (3 : ℤ) ≤ L.M := by exact_mod_cast hM3
    nlinarith
  have hQc : (((L.Q).toNat : ℕ) : ℤ) = L.Q := Int.toNat_of_nonneg hQnn
  obtain ⟨hBlt, -⟩ := mixed_flags_of_lists hc hph (r := L.μ.period.toNat) (v := L.μ.width) hper rfl
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  set τ : ℕ := if (s : ℤ) < L.δ then 1 else 0 with hτdef
  have hτ : τ ≤ 1 := by simp only [hτdef]; split_ifs <;> omega
  have hβz : 0 ≤ (s : ℤ) - L.δ + τ * L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  have hβlt : (s : ℤ) - L.δ + τ * L.μ.period < L.μ.period := by
    simp only [hτdef]; split_ifs <;> push_cast <;> omega
  set β : ℕ := ((s : ℤ) - L.δ + τ * L.μ.period).toNat with hβdef
  have hβc : (β : ℤ) = (s : ℤ) - L.δ + τ * L.μ.period := Int.toNat_of_nonneg hβz
  have hβ : β < L.μ.period.toNat := by omega
  have hQβ : (L.Q).toNat + β = (L.M + τ) * L.μ.period.toNat + s := by
    have : (((L.Q).toNat + β : ℕ) : ℤ) = (((L.M + τ) * L.μ.period.toNat + s : ℕ) : ℤ) := by
      push_cast
      rw [hQc, hβc, hper, hQM]; ring
    exact_mod_cast this
  have hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ) := fun b => by
    have := hBlt b
    omega
  have hmix : L.μ.case.IsMixed := by rw [hc]; exact Or.inr rfl
  have hM := mates_of_ctx hb
  have hg0 : ((go.val.toNat : ℕ) : ℤ) = go.val := Int.toNat_of_nonneg (by omega)
  have hlo : ∀ b, natRows L b ≤ L.μ.width ↔ natColsMix L s t b ≤ L.μ.width := fun b => by
    have := nl.hlo b; omega
  have hBβ' : ∀ b', ((natRows L b' : ℕ) : ℤ) - (((go.val.toNat : ℤ) - L.δ).toNat : ℕ) <
      (L.μ.period.toNat : ℤ) := by
    intro b'
    have := hBlt b'
    have h0 : (0 : ℤ) ≤ ((((go.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) := by positivity
    omega
  have hok : ∀ a, 1 ≤ a → a ≤ L.M - 1 → MixedWaveOK L.M L.μ.period.toNat L.μ.width s t
      (natRows L) (natColsMix L s t) false ((L.M - a) * L.μ.period.toNat + go.val.toNat) := by
    intro a h1 h2
    have := mixedWaveOK_of_input hM hph hc hper rfl (natRows L) (natColsMix L s t) nl.hρ nl.hκ
      hlo a (by omega) (Sum.inr go)
    simpa [inKind, inPos] using this
  have hGi : ∀ e e' : ℕ, ∃ Ginv : PowerSeries (WaveRing (CoordField (LandingCoords L))),
      Ginv * waveGK ((landingBaseG L s t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) false false e e' = 1 :=
    fun e e' => exists_waveGK_inv _ (landingBaseGinv s t) (landingBaseGinv_mul s t) false false e e'
  choose Ginv hGinv using hGi
  let Ff := fun q => PowerSeries.coeff q (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
    (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
    ((((go.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ))
  let dT := fun q => partialField (inFine L (.inr go)) (PowerSeries.coeff q
    (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β : ℤ)))
  have hcut (a : ℕ) (ha : 1 ≤ a) (haM : a < L.M) :
      secondCutoffPiece L s a τ Ff dT (1 + τ) = 0 := by
    exact mixed_cutoff_piece_unwrapped hM hcurE hc hHT hph σ hσN hper rfl
      (L.Q).toNat β τ hQc hβ hτ hQβ a haM.le go (by omega) (by omega)
      (hok a ha (by omega)) (by omega) (by omega) (Ginv _ _) (hGinv _ _) hmix hs hr0 hl' hD' hBβ hBβ' (1 + τ) (by omega)
  have hterm : secondCutoffPiece L s L.M τ (fun _ => 0) dT (1 + τ) = 0 :=
    mixed_terminal_piece hM hcurE hc hHT hph σ hσN hper rfl
      (L.Q).toNat β τ hQc hβ hτ hQβ go hmix hs hr0 hl' hD' hBβ (1 + τ) (by omega)
  have hFf : fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr go) = -Ff 1 := by
    rw [fineMixedF_one_inr, active_input_pos_eq, ← hB, ← hC]
    have hz : ((((go.val.toNat : ℤ) - L.δ).toNat : ℕ) : ℤ) = go.val - L.δ := by omega
    dsimp only [Ff]
    rw [hz]
  obtain ⟨q, m, hm, hd⟩ := mixed_active_clock_monomial hb hcurE hc hph σ hσ go partner hrow hline
  rw [hFf, map_neg] at hd ⊢
  rw [neg_eq_zero]
  apply mixed_clock_zero_of_first_cutoffs s τ hτ hHT Ff dT hcut hterm (-q) m hm
  simpa [Rat.cast_neg, neg_mul] using congrArg Neg.neg hd

/-- The actual first response is its rational partner term, with no additive intercept. -/
theorem mixed_intercept_exclusion_of_current {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    {s t : ℕ} (hb : BranchCtx n F H χ ψ L) (hcur : CurrentEq L) (hc : L.μ.case = .d)
    (hp : L.μ.IsPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a b : OutsideG L.μ.E L.μ.width)
    (hne : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ) (.inr a) (.inr b) ≠ 0) :
    ∃ q : ℚ, q ≠ 0 ∧
      partialField (inFine L (.inr b)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a)) =
        (q : CoordField (FineCoords L)) ∧
      fineMixedF L t L.μ.period.toNat L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (.inr a) =
        (q : CoordField (FineCoords L)) * coordElt (inFine L (.inr b)) :=
  mixed_active_fine_value hb hcur hc (hasPhases_of_isPhases hc hp) σ hσ a b
    (mixed_active_line_of_current hb hcur hc hp σ hσ a b hne).1
    (mixed_row_on_line_of_current hb hcur hc hp σ hσ a) hne
    (mixed_clock_at_active_of_current hb hcur hc hp σ hσ a b hne)

/-- Off the prescribed fiber the actual comparison supplies the current. -/
theorem mixedClockAtActiveOff_proved : MixedClockAtActiveOff := by
  intro n F H χ ψ L hb hmf hc _ s t hph σ hσ go partner hne
  have hp : L.μ.IsPhases (s : ℤ) (t : ℤ) := by
    rcases hph with ⟨h0, _, _⟩ | ⟨_, h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp (nonempty_of_mixed L.legal (Or.inr hc)))
    · exact h
  exact mixed_clock_at_active_of_current hb (currentEq_of_branch hb hmf) hc hp σ hσ go partner hne

end SkewRibbonRecognition
