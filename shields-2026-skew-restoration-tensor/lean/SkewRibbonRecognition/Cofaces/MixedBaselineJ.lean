-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedBaselineJ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedBaselineJ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedBaselineJ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedFullBaseline
import SkewRibbonRecognition.Cofaces.MixedOrientation
import SkewRibbonRecognition.Comparison.LandingGradient2Landing
import SkewRibbonRecognition.Comparison.LandingGradient2Rot
import SkewRibbonRecognition.Comparison.LandingStageC5Half
import SkewRibbonRecognition.Completion.LineDeckHalfBase
import SkewRibbonRecognition.Comparison.LandingGradient2Dup

/-!
# The mixed baseline relation `∑_n J_{M-n+1+τ} T_n = 0`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:stationary-packet` and
`ph:ordinary-baseline` at a mixed finer whose coarse pair is a half-turn pair `V' = V*`: the full
no-wave comparison of the whole chart (`mixed_full_baseline`) is the orientation sum of the
difference array, the half-turn orientation is its negative, and `baselineJ_of_rotation` gives the
Jacobi current form.

* `mixedArray`, `mixedThetaRecord`.
* `mixed_baselineJ`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints

variable {L : LandingData}

/-- The difference array of the two coarse factors at the actual mixed point. -/
noncomputable def mixedArray (L : LandingData) (s : ℕ) (j k : ℕ) : CoordField (LandingCoords L) :=
  evalOne (landingEvMix L s) (absAdj (cellProfile L.V).2 (j : ℤ) (k : ℤ) -
    absAdj (cellProfile L.V').2 (j : ℤ) (k : ℤ))

/-- The coefficients of the contact residual `Θ_β` of the whole alphabet. -/
noncomputable def mixedThetaRecord (L : LandingData) (s t r : ℕ) {k' : ℕ} (B₀ C₀ : Fin k' → ℕ) (σ : Fin k')
    (β : ℕ) (n : ℕ) : CoordField (LandingCoords L) :=
  coeff n (mixedTheta (alphabet (wholeH L s t)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))
    σ (β : ℤ))

theorem evalOne_coherentLetter_mix (L : LandingData) (s : ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    evalOne (landingEvMix L s) (coherentLetter (ℓ : ℤ)) = landingR L ℓ := by
  have hd0 : ¬ ((ℓ : ℤ) < 0) := by omega
  have hd1 : ¬ ((ℓ : ℤ) = 0) := by omega
  simp only [coherentLetter, hd0, hd1, dite_false, map_mul, evalOne_X, evalOne_C, one_mul]
  exact landingEvMix_x L s ⟨ℓ, hℓ⟩

set_option maxHeartbeats 3200000 in
set_option maxHeartbeats 3200000 in
/-- **The mixed whole baseline** `Σ_n B_n T_n = 0` in the orientation form, with no half-turn
assumption. -/
theorem mixed_orientation_zero (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) :
    mixedOrientationSum (mixedArray L s) (landingR L)
      (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β) L.M τ = 0 := by
  classical
  have hb := profile_flag_bounds (cellProfile L.V).2 L.M (span_profile_xi L)
  have hb' := profile_flag_bounds (cellProfile L.V').2 L.M (span_profile_xi' L)
  have h1 := mixed_full_baseline hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ
    (m := Fin L.M) (fun j => j.val + 1) (fun k => k.val)
    (fun a b h => Fin.ext (by simpa using h)) (fun j => by have := j.2; omega)
    (fun a b h => Fin.ext h) (fun k => by have := k.2; omega)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb.1 i
      exact ⟨⟨((cellProfile L.V).2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb.2 i
      exact ⟨⟨((cellProfile L.V).2.zeta i).toNat, by omega⟩, by simp; omega⟩)
    (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨h1, h2⟩ := hb'.1 i
      exact ⟨⟨((cellProfile L.V').2.xi i).toNat - 1, by omega⟩, by simp; omega⟩)
    (fun y hy => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨h1, h2⟩ := hb'.2 i
      exact ⟨⟨((cellProfile L.V').2.zeta i).toNat, by omega⟩, by simp; omega⟩)
  set T := mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β with hT
  have hconv : mixedOrientationSum (mixedArray L s) (landingR L) T L.M τ = 0 := by
    have e1 : ∀ G : ℕ → ℕ → CoordField (LandingCoords L),
        ∑ j : Fin L.M, ∑ k : Fin L.M, G (j.val + 1) k.val =
          ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, G j k := by
      intro G
      rw [show (∑ j : Fin L.M, ∑ k : Fin L.M, G (j.val + 1) k.val) =
          ∑ j : Fin L.M, ∑ k ∈ Finset.range L.M, G (j.val + 1) k from
        Finset.sum_congr rfl fun j _ => Fin.sum_univ_eq_sum_range (fun k => G (j.val + 1) k) L.M]
      rw [Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range L.M, G (j + 1) k) L.M]
      rw [show Finset.Icc 1 L.M = Finset.Ico 1 (L.M + 1) from rfl,
        Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm 1 j]
    unfold mixedOrientationSum
    rw [← e1 (fun j k => mixedArray L s j k *
      ∑ ℓ ∈ (Finset.Icc 1 L.M).filter (fun ℓ => L.M < ℓ + k), landingR L ℓ *
        (if ℓ + k ≤ j + L.M + τ then T (j + L.M + τ - (ℓ + k)) else 0))]
    refine Eq.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_) h1
    simp only [mixedArray, hT, mixedThetaRecord]
    congr 1
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    have e3 : k.val + ℓ = ℓ + k.val := add_comm _ _
    have e4 : j.val + 1 + L.M + τ = j.val + 1 + (L.M + τ) := by ring
    simp only [e3, e4]
  exact hconv

set_option maxHeartbeats 3200000 in
/-- **The mixed baseline relation.** -/
theorem mixed_baselineJ (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L) (hc : L.μ.case = .d)
    (hHT : HalfTurnPair L) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) :
    BaselineJ (mixedArray L s) (landingR L)
      (mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β) L.M τ := by
  classical
  have hconv0 := mixed_orientation_zero hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ
  set T := mixedThetaRecord L s t r (natRows L) (natColsMix L s t) σ β with hT
  have hconv : mixedOrientationSum (mixedArray L s) (landingR L) T L.M τ = 0 := hconv0
  have hs : (cellProfile L.V).2.schur = (cellProfile L.V').2.schur := by
    have := L.schur_eq
    rwa [cellSchur_of_isConnectedSkew L.connV, cellSchur_of_isConnectedSkew L.connV'] at this
  have hdup := (dup_relations_of_coequal (evalOne (landingEvMix L s)) (cellProfile L.V).2
    (cellProfile L.V').2 hs L.M (span_profile_xi L) (span_profile_xi' L) (landingR L)
    (fun ℓ hℓ => evalOne_coherentLetter_mix L s ℓ hℓ)).2
  have hrow : ∀ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      mixedArray L s j k * landingR L (L.M - k) = 0 := by
    intro j hj
    rw [← hdup j hj]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    have h1 : (1 : ℤ) ≤ (L.M : ℤ) - k := by omega
    have h2 : (((L.M : ℤ) - k).toNat : ℕ) = L.M - k := by omega
    simp only [mixedArray, h1, if_true, h2]
  have E1 : orientationSum (mixedArray L s) (landingR L) T L.M τ false = 0 := by
    rw [← mixedOrientationSum_eq _ _ _ _ _ hτ hrow]; exact hconv
  have E1r : orientationSum
      (fun j k : ℕ => evalOne (landingEvMix L s) (absAdj (cellProfile L.V).2.rotate (j : ℤ) k -
        absAdj (cellProfile L.V').2.rotate (j : ℤ) k))
      (landingR L) T L.M τ false = 0 := by
    have : (fun j k : ℕ => evalOne (landingEvMix L s) (absAdj (cellProfile L.V).2.rotate (j : ℤ) k -
        absAdj (cellProfile L.V').2.rotate (j : ℤ) k)) = fun j k => -mixedArray L s j k := by
      funext j k
      rw [absAdj_rotate_V hHT, absAdj_rotate_V' hHT]
      unfold mixedArray
      rw [← map_neg, neg_sub]
    rw [this]
    have h0 : orientationSum (fun j k => -mixedArray L s j k) (landingR L) T L.M τ false =
        -orientationSum (mixedArray L s) (landingR L) T L.M τ false := by
      unfold orientationSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [neg_mul]
    rw [h0, E1, neg_zero]
  exact baselineJ_of_rotation (cellProfile L.V).2 (cellProfile L.V').2 hs L.M τ hτ
    (span_profile_xi L) (span_profile_xi' L) (evalOne (landingEvMix L s)) (landingR L) T
    (fun ℓ hℓ => evalOne_coherentLetter_mix L s ℓ hℓ) E1 E1r

end SkewRibbonRecognition.Comparison
