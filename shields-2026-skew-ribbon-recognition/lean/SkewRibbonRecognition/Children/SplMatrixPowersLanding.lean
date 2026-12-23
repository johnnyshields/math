/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Children.SplHcurlFinal
import SkewRibbonRecognition.Children.SplMatrixPowersChart
import SkewRibbonRecognition.Children.SplHcurlAlg
import SkewRibbonRecognition.Cofaces.MixedQ1Instances
import SkewRibbonRecognition.Cofaces.MixedHkeyQ1
import SkewRibbonRecognition.Cofaces.MixedLMZero

/-!
# `ph:matrix-powers` at a half-turn landing

The crossed-assignment dichotomy at the landing: with `G`, `C` the coframes of the coarse profile
`P` and its half-turn, the pair `(G', C') = (C, G)` of the half-turn makes `hGC` a commutativity
and `hL`, `hR` the two boundaries of `adjDiff` (`boxArr_mixedArray_eq_adjDiff`).  `hA` is
`hA_of_raw` and `hcurl` is `hkey_of_q1` followed by `hcurl_of_adjDiff`, both fed by
`q1Raw_all_cutoffs_of_private` and the entry form `q1Entries_of_b1`.

**Vacuous at the landing letters.**  The hypothesis that the full Jacobi-Trudi determinant vanishes
at `hMix L s` cannot hold there (the evaluated determinant is nonzero), so this file's statements
hold only at letters where it does; the landing uses the neutral-letter versions
(`matrixPowers_landing_neutral`, `matrixPowers_final_neutral`, `hGC_neutral'`, `q1Raw_neutral`).

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition SkewCofactorIndependence
  SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCoframeRigidity.FixedCap Matrix Finset

variable {n : ℕ} {F₀ H₀ : Diagram} {χ ψ : Chart} {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable

-- the proof instantiates a theorem with about forty hypotheses; elaboration exceeds the default
set_option maxHeartbeats 12800000 in
theorem matrixPowers_final (hb : BranchCtx n F₀ H₀ χ ψ L) (hM : Mates L.E L.w L.Q)
    (hcurE : CurrentEq L) (hc : L.μ.case = .d) (hH : HalfTurnPair L) (hM3 : 3 ≤ L.M)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ)) (hph0 : L.μ.IsPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s)
    (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hpriv₀ : (v : ℤ) < (g₀.val.toNat : ℤ) - L.δ) (hprivr₀ : (g₀.val.toNat : ℤ) - L.δ < r)
    (hpriv₁ : (v : ℤ) < (g₁.val.toNat : ℤ) - L.δ) (hprivr₁ : (g₁.val.toNat : ℤ) - L.δ < r)
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ : ∀ b, ((natRows L b : ℕ) : ℤ) - β < (L.μ.period.toNat : ℤ))
    (hne : partialField (inFine L (Sum.inr g₁)) (fineMixedF L t L.μ.period.toNat L.δ
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s t) (landingRows L).card) σ 1 (Sum.inr g₀)) ≠ 0)
    (hT : IsUnit (properMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det)
    (hdet : (fullMatrixOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (hMx : (cellProfile L.V).2.xi 0 = L.M) :
    ∃ m : ℤ, ∃ rho : ℕ → F, rho 0 ≠ 0 ∧
      let G := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2)
      let C := coframeOf (hMix L s) (betaDiagramOf (cellProfile L.V).2.rotate)
      (G = C ∧ tprod L.M (fun k => rho k / rho 0) C = tprod L.M (fun k => rho k / rho 0) G) ∨
      (G = tprod L.M (fun k => rho k / rho 0) G ∧ tprod L.M (fun k => rho k / rho 0) C = C) := by
  have hW : L.μ.W.Nonempty := nonempty_of_mixed L.legal (Or.inr hc)
  have nl := mixedListFacts hc hph
  have hσ' : listOf (landingColsMix L s t) (landingRows L).card σ = s := by
    rw [← nl.hC σ, hσ]
  obtain ⟨a', m, ha', ha0, hmono⟩ := b1_entry_monomial hb hcurE hc hph hM3 σ hσ' g₀ g₁ hne
  obtain ⟨c, hc0, hE⟩ := q1Entries_of_b1 hb hcurE hc hph0 σ hσ g₀ g₁ (by omega) (by omega)
    a' m hmono ha' ha0
  set rho : ℕ → F := fun k => PowerSeries.coeff k (twistClockSeries L s m) with hrho
  have hρ0 : rho 0 ≠ 0 := by
    simpa [hrho, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
      twistClockSeries_zero_ne (L := L) s m
  refine ⟨m, rho, hρ0, ?_⟩
  intro G C
  set A : ℕ → ℕ → F := fun j k => mixedArray L s j k with hA
  have hQ1 := fun a b (ha : a ≤ L.M) (hb : b ≤ L.M) =>
    q1Raw_all_cutoffs_unwrapped hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ g₀ g₁ hgv₀
      (by omega) hgv₁ (by omega) (by omega) hprivr₀ (by omega) hprivr₁ hmix hs hr0 hl hD hBβ c rho
      two_ne_zero hE a b ha hb
  have hbox := boxArr_mixedArray_eq_adjDiff hH s L.M hMx hT hdet
  have hG : ∀ k, L.M ≤ k → G.coeff k = 0 :=
    fun k hk => coeff_coframeOf_eq_zero_of_top_le _ _ (by omega)
  have hC : ∀ k, L.M ≤ k → C.coeff k = 0 :=
    fun k hk => coeff_coframeOf_rotate_top s _ (by omega)
  have hG0 : G.coeff 0 = 1 := coeff_zero_coframeOf _ _
  have hC0 : C.coeff 0 = 1 := coeff_zero_coframeOf _ _
  have hκ := cornerOf_ne_zero_of_unit _ (hMix L s) hT
  set κ := cornerOf (hMix L s) (betaDiagramOf (cellProfile L.V).2) with hκdef
  have hAdj : ∀ j k : ℕ, 1 ≤ j → j ≤ L.M → k < L.M →
      A j k = κ * (G.coeff k * C.coeff (L.M - j) - C.coeff k * G.coeff (L.M - j)) := by
    intro j k hj1 hjM hk
    have := congrFun (congrFun hbox (j : ℤ)) (k : ℤ)
    unfold boxArr at this
    rw [if_pos ⟨by exact_mod_cast hj1, by exact_mod_cast hjM, by omega, by exact_mod_cast hk⟩]
      at this
    simp only [Int.toNat_natCast] at this
    rw [show A j k = mixedArray L s j k from rfl, this]
    unfold SkewRibbonRecognition.adjDiff
    rw [if_pos ⟨by omega, by exact_mod_cast hjM, by omega, by exact_mod_cast hk.le⟩]
    have e : (((L.M : ℤ) - (j : ℤ)).toNat) = L.M - j := by omega
    simp only [Int.toNat_natCast, e]
    first | rfl | skip
  have hLM : A L.M 0 = 0 := by
    rw [hAdj L.M 0 (by omega) le_rfl (by omega), Nat.sub_self, hG0, hC0]; ring
  have hM1 : 1 ≤ L.M := by omega
  have key := matrixPowers_of_chart L.M hM1 κ hκ rho hρ0 G C C G hG hC (by rw [hG0, hC0])
    (by rw [hC0, hG0]) (fun D => A D 0) (fun D => A L.M (L.M - D))
    (fun D hD0 hDM => by
      rw [hAdj D 0 hD0 hDM.le (by omega), hG0, hC0]; ring)
    (fun D hD0 hDM => by
      rw [hAdj L.M (L.M - D) (by omega) le_rfl (by omega), Nat.sub_self, hG0, hC0]; ring)
    (fun d hd1 hdM => by
      exact hA_of_raw L.M A _ _ c hc0 rho hE hLM d hd1 hdM (hQ1 _ _ (by omega) (by omega))
        (hQ1 _ _ (by omega) (by omega)))
    (fun t' _ => by rw [mul_comm])
    (fun a'' ha1 haM => by
      have hq := hQ1 a'' L.M (by omega) le_rfl
      have hk0 := hkey_of_q1 L.M A _ _ c hc0 rho hE hq
      rw [hbox] at hk0
      refine hcurl_of_adjDiff κ hκ L.M G C (fun k => rho k / rho 0) hG hC ha1 (by omega) ?_
      have hsc : ∀ D : ℤ, hshift a'' (fun k => rho k / rho 0) D = hshift a'' rho D / rho 0 := by
        intro D; unfold hshift; split_ifs <;> simp
      simp only [hsc]
      have h' := congrArg (· / rho 0) hk0
      simpa [Finset.sum_div, mul_div_assoc] using h')
  exact key

end SkewRibbonRecognition.Comparison
