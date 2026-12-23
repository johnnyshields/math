-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedRowWeight.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedRowWeight.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedRowWeight.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.MixedNegativeGate
import SkewRibbonRecognition.Children.SplLineOfPrivate

/-!
# The mixed row weight at an actual landing

Formalizes `ph:matrix-powers`. An active pair cannot have a wrapped shifted target.
The full outside band then supplies the two-wave cutoffs, forcing the weight
line and the coarse half-turn in the current field.
-/

namespace SkewRibbonRecognition
open SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
attribute [local instance] Classical.propDecidable

set_option maxHeartbeats 12800000 in
theorem activeOnLine_unwrapped_off {L : LandingData}
    (n : ℕ) (F H : Diagram) (χ ψ : Chart) (s t j k : ℤ)
    (hb : BranchCtx n F H χ ψ L) (hc : L.μ.case = .d) (hmf : ¬ MainFiber H χ)
    (hph0 : L.μ.IsPhases s t)
    (hAct : ActiveGGAt L s t j k)
    : j + k = L.μ.period + s + t + L.δ ∧ HalfTurnPair L := by
  obtain ⟨hs1, hss, ht0, htv, -, -⟩ := id hph0
  lift s to ℕ using (by omega)
  lift t to ℕ using ht0
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have hph : L.μ.HasPhases (s : ℤ) (t : ℤ) := Or.inr ⟨hW, hph0⟩
  have nl := mixedListFacts hc hph
  obtain ⟨σ, hσ, a, b', ha, hb', hne0⟩ := hAct
  simp only [Int.toNat_natCast] at hσ hne0
  have hσN : natColsMix L s t σ = s := by
    have := nl.hC σ
    rw [hσ] at this
    exact_mod_cast this
  have hMa := mates_of_ctx hb
  have hCu := currentEq_of_branch hb hmf
  obtain ⟨_, hsp⟩ := period_span L.legal
  have haja := Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1
  have hbja := Finset.mem_Ioo.mp (Finset.mem_filter.mp b'.2).1
  have hf := active_hent hc hph σ hσ a b' hne0
  have hsk := fine_skew_of_landing_skew hb hCu hc hph0 σ hσ b' a
  have hf' : partialField (inFine L (Sum.inr a)) (fineMixedF L t L.μ.period.toNat L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr b')) ≠ 0 := by
    rw [hsk]; exact neg_ne_zero.mpr hf
  have hau : a.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hf (mixed_wrapped_first_entry_zero hc hph σ hσ a (.inr b') h)
  have hbu : b'.val - L.δ < L.μ.period := lt_of_not_ge fun h =>
    hf' (mixed_wrapped_first_entry_zero hc hph σ hσ b' (.inr a) h)
  subst ha hb'
  obtain ⟨hs, hr0, hl', hD', -, -⟩ := mixed_private_hyps hc hph σ hσ
  have hB : (fun b => ((natRows L b : ℕ) : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have hC : (fun c => ((natColsMix L s t c : ℕ) : ℤ)) =
      listOf (landingColsMix L s t) (landingRows L).card := funext nl.hC
  rw [← hB, ← hC] at hl' hD'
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
  have hQnn : 0 ≤ L.Q := by
    have : (3 : ℤ) ≤ L.M := by exact_mod_cast L.span_ge
    nlinarith
  have hQc : (((L.Q).toNat : ℕ) : ℤ) = L.Q := Int.toNat_of_nonneg hQnn
  obtain ⟨hBlt, -⟩ := mixed_flags_of_lists hc hph (r := L.μ.period.toNat) (v := L.μ.width) hper rfl
    (natRows L) (natColsMix L s t) nl.hρ nl.hκ
  obtain ⟨-, -, hsv', -⟩ := mixed_phases L.legal hc hph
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
  obtain ⟨t0, hdet⟩ := exists_hN (L := L) s (cellProfile L.V).2
  rw [span_betaDiagramOf, span_profile_xi L] at hdet
  simp only [Int.toNat_natCast] at hdet
  have hM3 : 3 ≤ L.M := L.span_ge
  exact activeOnLine_unwrapped hb hMa hCu hc hM3 hph hph0 σ
    hσN hper rfl (L.Q).toNat β τ hQc hβ hτ hQβ a b' (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) hmix hs hr0 hl' hD' hBβ hf
    t0 hdet

set_option maxHeartbeats 12800000 in
theorem mixedRowOnLine_off {n : ℕ} {F H : Diagram} {χ ψ : Chart} {L : LandingData}
    (hb : BranchCtx n F H χ ψ L) (hmf : ¬ MainFiber H χ) (hc : L.μ.case = .d)
    {s t : ℕ}
    (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (σ : Fin (landingRows L).card)
    (hσ : listOf (landingColsMix L s t) (landingRows L).card σ = s)
    (a : OutsideG L.μ.E L.μ.width) : MixedRowOnLine L s t σ (.inr a) := by
  have hcur := currentEq_of_branch hb hmf
  have hW := nonempty_of_mixed L.legal (Or.inr hc)
  have hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ) := by
    rcases hph with ⟨h0, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 (Finset.nonempty_iff_ne_empty.mp hW)
    · exact h
  intro j hj
  rcases j with p | b
  · exfalso
    apply hj
    obtain ⟨_, _, hl, hD, _, _⟩ := mixed_private_hyps hc hph σ hσ
    obtain ⟨_, _, hsk, hsec, _⟩ := mixedFiniteBlock_of_current hb hcur hc hph σ hσ
    have nl := mixedListFacts hc hph
    rw [funext nl.hB, funext nl.hC] at hsk hsec
    have hF2 := fun o j => fineMixed_outside_zero_of_block hb hcur hc hph σ hσ
      (m := 2) le_rfl (by have := L.span_ge; unfold LandingData.M; omega) o j
    exact fineMixed_GP_zero hsk
      (fineMixed_P_zero hl hD (fun o ho => hin_landing o ho) (mixed_lowP_mate hc hph) σ hF2 hsec)
      a p
  · have hm : firstMatrix (landingPC L) (landingGC L) (landingF₁ L s t σ)
        (.inr a) (.inr b) ≠ 0 := by
      rw [firstMatrix_mixed_fine hc hph σ hσ]
      exact fun h => hj ((map_eq_zero_iff _ (fineMap L).injective).mp h)
    have hact : ActiveGGAt L s t a.val b.val := ⟨σ, by simpa using hσ, a, b, rfl, rfl, by simpa⟩
    have hwgt := (activeOnLine_unwrapped_off n F H χ ψ s t a.val b.val hb hc hmf hph0 hact).1
    have ha := (Finset.mem_Ioo.mp (Finset.mem_filter.mp a.2).1).1
    have hbpos := (Finset.mem_Ioo.mp (Finset.mem_filter.mp b.2).1).1
    have hperiod := L.legal.period_pos
    simp only [inPos, Sum.elim_inr]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ a.val), Int.toNat_of_nonneg (by omega : 0 ≤ b.val),
      Int.toNat_of_nonneg (by omega : 0 ≤ L.μ.period)]
    omega

/-- Every active row is on the weight line off the prescribed fiber. -/
theorem mixedRowsOnLineOff : MixedRowsOnLineOff := by
  intro n F H χ ψ L s t σ a b hb hmf hc hph hσ _
  exact mixedRowOnLine_off hb hmf hc hph σ hσ a

end SkewRibbonRecognition
