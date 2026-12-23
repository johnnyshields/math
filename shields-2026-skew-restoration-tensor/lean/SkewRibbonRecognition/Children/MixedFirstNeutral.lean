-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Children/MixedFirstNeutral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Children/MixedFirstNeutral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Children/MixedFirstNeutral.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Children.HeqInst
import SkewRibbonRecognition.Children.SplHeqOfCutoffs
import SkewRibbonRecognition.Comparison.LandingStageC5Half
import SkewCoframeRigidity.Unshifted.Exclusion

/-!
# Neutral first-response and terminal equations

Formalizes `ph:intercept-exclusion`: project the first-response and terminal pieces
at the neutral top and assemble the clipped defect through order `2*M-1`.

Sorry-free.
-/

namespace SkewRibbonRecognition
open Matrix SkewGluing Comparison Polynomial Finset SkewCoframeRigidity SkewCoframeRigidity.Coframe
attribute [local instance] Classical.propDecidable

section Graded
variable {E : Type*} [Field E] [CharZero E]

set_option maxHeartbeats 12800000 in
theorem pieceG_one_eq (M a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ M)
    (A : ℤ → ℤ → E) (Hs f r : PowerSeries E) (R1 R2 : ℕ → ℕ → E)
    (hneg : ∀ j k, j < 0 → A j k = 0) (hAM : ∀ j k, (M : ℤ) < k → A j k = 0)
    (hrow0 : ∀ k, A 0 k = 0) (hcolM : ∀ j, A j M = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j))
    (hR1 : ∀ p, p + 1 ≤ M → R1 1 p = PowerSeries.coeff p f)
    (hR2 : ∀ p, p ≤ M → R2 (1 + τ) p = PowerSeries.coeff p r)
    (hJ1 : jPrefix A M (fun l => PowerSeries.coeff l Hs) 1 = 0) :
    pieceG M a τ (fun j k => A j k)
      (fun b => jacobiForm (fun j k : ℕ => A j k)
        (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b) R1 R2 (1 + τ)
    = 2 * (-(∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 1 then PowerSeries.coeff (D + a - 1).toNat f else 0))
      + ∑ b ∈ Icc 2 a, jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - b) r) := by
  classical
  unfold pieceG
  rw [ite_eq_left (by omega)]
  have e2 : 1 + τ - τ = 1 := by omega
  simp only [e2]
  -- the first sum
  set F : ℤ → E := fun n => if (1 : ℤ) ≤ n then R1 1 (n - 1).toNat else 0 with hF
  have hfirst : (∑ j ∈ Icc 1 M, ∑ k ∈ range M, A j k * (((if k < a then 1 else 0) -
        (if M < j + a then 1 else 0)) * (-(if ((1 : ℕ) : ℤ) ≤ (j : ℤ) + a - k then
          R1 1 (((j : ℤ) + a - k - (1 : ℕ)).toNat) else 0))))
      = -(2 * ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D * F (D + a)) := by
    rw [← cutoff_regroup A M a F hneg hAM hrow0 hcolM hanti, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hF]
    have : ((1 : ℕ) : ℤ) = 1 := rfl
    rw [this]
    have e : (j : ℤ) + a - k - 1 = (j : ℤ) + a - k - 1 := rfl
    split_ifs <;> ring
  have hD : ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D * F (D + a) =
      ∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
        (if 0 ≤ D + a - 1 then PowerSeries.coeff (D + a - 1).toNat f else 0) := by
    refine Finset.sum_congr rfl fun D _ => ?_
    by_cases hD : (M : ℤ) < D + a
    · rw [keyedPrefix_eq_zero_of_gt A M a D (by omega) hD]; simp
    · simp only [hF]
      by_cases h2 : (1 : ℤ) ≤ D + a
      · rw [ite_eq_left h2, ite_eq_left (by omega)]
        congr 1
        exact hR1 _ (by omega)
      · rw [ite_eq_right h2, ite_eq_right (by omega)]
  -- the second sum
  have hjac : ∀ b, 1 ≤ b → jacobiForm (fun j k : ℕ => A j k)
      (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b =
      2 * jPrefix A M (fun l => PowerSeries.coeff l Hs) b := fun b hb =>
    jacobiForm_eq_two_jPrefix A M b hb (fun l => PowerSeries.coeff l Hs) hneg hAM hrow0 hcolM hanti
  have hsecond : ∑ m ∈ range (a + 1), (if 1 + τ ≤ m then R2 (1 + τ) (m - (1 + τ)) else 0) *
        jacobiForm (fun j k : ℕ => A j k)
          (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M (a - m + 1 + τ)
      = 2 * ∑ b ∈ Icc 2 a, jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - b) r := by
    set S := (range (a + 1)).filter (fun m => 1 + τ ≤ m) with hS
    have h1 : ∑ m ∈ range (a + 1), (if 1 + τ ≤ m then R2 (1 + τ) (m - (1 + τ)) else 0) *
        jacobiForm (fun j k : ℕ => A j k)
          (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M (a - m + 1 + τ)
        = ∑ m ∈ S, (PowerSeries.coeff (m - (1 + τ)) r) *
            (2 * jPrefix A M (fun l => PowerSeries.coeff l Hs) (a - m + 1 + τ)) := by
      rw [hS, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.mp hm
      by_cases h : 1 + τ ≤ m
      · rw [ite_eq_left h, ite_eq_left h, hR2 _ (by omega), hjac _ (by omega)]
      · rw [ite_eq_right h, ite_eq_right h, zero_mul]
    have h2 : ∑ b ∈ Icc 2 a, jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
        PowerSeries.coeff (a - b) r =
        ∑ b ∈ Icc (1 + τ) a, jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
        PowerSeries.coeff (a - b) r := by
      refine Finset.sum_subset ?_ ?_
      · intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
      · intro b hb hb'
        simp only [Finset.mem_Icc] at hb hb'
        have : b = 1 := by omega
        subst this
        rw [hJ1, zero_mul]
    rw [h1, h2, Finset.mul_sum]
    refine Finset.sum_nbij' (fun m => a - m + 1 + τ) (fun b => a + 1 + τ - b) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hm ⊢
      omega
    · intro b hb
      simp only [hS, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hb ⊢
      omega
    · intro m hm
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hm
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      omega
    · intro m hm
      simp only [hS, Finset.mem_filter, Finset.mem_range] at hm
      have e1 : m - (1 + τ) = a - (a - m + 1 + τ) := by omega
      rw [e1]; ring
  rw [hfirst, hD, hsecond]
  ring

set_option maxHeartbeats 12800000 in
theorem first_prefix_of_piece_zero (M a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ M)
    (A : ℤ → ℤ → E) (Hs f r : PowerSeries E) (R1 R2 : ℕ → ℕ → E)
    (hneg : ∀ j k, j < 0 → A j k = 0) (hAM : ∀ j k, (M : ℤ) < k → A j k = 0)
    (hrow0 : ∀ k, A 0 k = 0) (hcolM : ∀ j, A j M = 0)
    (hanti : ∀ j k : ℤ, 0 ≤ j → j ≤ (M : ℤ) → 0 ≤ k → k ≤ (M : ℤ) →
      A j k = -A ((M : ℤ) - k) ((M : ℤ) - j))
    (hR1 : ∀ p, p + 1 ≤ M → R1 1 p = PowerSeries.coeff p f)
    (hR2 : ∀ p, p ≤ M → R2 (1 + τ) p = PowerSeries.coeff p r)
    (hJ1 : jPrefix A M (fun l => PowerSeries.coeff l Hs) 1 = 0) (arr : ℕ → ℕ → E) (jac : ℕ → E)
    (harr : arr = fun j k : ℕ => A j k)
    (hjac : jac = fun b => jacobiForm (fun j k : ℕ => A j k)
        (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b)
    (h0 : pieceG M a τ arr jac R1 R2 (1 + τ) = 0) :
    -(∑ D ∈ boxDist (M : ℤ), keyedPrefix A (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 1 then PowerSeries.coeff (D + a - 1).toNat f else 0))
      + ∑ b ∈ Icc 2 a, jPrefix A M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - b) r = 0 := by
  subst harr hjac
  rw [pieceG_one_eq M a τ hτ ha haM A Hs f r R1 R2 hneg hAM hrow0 hcolM hanti hR1 hR2 hJ1] at h0
  exact (mul_eq_zero.mp h0).resolve_left two_ne_zero

set_option maxHeartbeats 12800000 in
theorem first_prefix_of_piece_zero_adjDiff (M a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ M)
    (κ : E) (g c : ℕ → E) (hg : g M = 0) (hc : c M = 0)
    (Hs f r : PowerSeries E) (R1 R2 : ℕ → ℕ → E)
    (hR1 : ∀ p, p + 1 ≤ M → R1 1 p = PowerSeries.coeff p f)
    (hR2 : ∀ p, p ≤ M → R2 (1 + τ) p = PowerSeries.coeff p r)
    (hJ1 : jPrefix (adjDiff κ M g c) M (fun l => PowerSeries.coeff l Hs) 1 = 0)
    (arr : ℕ → ℕ → E) (jac : ℕ → E)
    (harr : arr = fun j k : ℕ => adjDiff κ M g c j k)
    (hjac : jac = fun b => jacobiForm (fun j k : ℕ => adjDiff κ M g c j k)
        (fun l : ℤ => if 1 ≤ l then PowerSeries.coeff l.toNat Hs else 0) M b)
    (h0 : pieceG M a τ arr jac R1 R2 (1 + τ) = 0) :
    -(∑ D ∈ boxDist (M : ℤ), keyedPrefix (adjDiff κ M g c) (M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 1 then PowerSeries.coeff (D + a - 1).toNat f else 0))
      + ∑ b ∈ Icc 2 a, jPrefix (adjDiff κ M g c) M (fun l => PowerSeries.coeff l Hs) b *
          PowerSeries.coeff (a - b) r = 0 :=
  first_prefix_of_piece_zero M a τ hτ ha haM (adjDiff κ M g c) Hs f r R1 R2
    (fun j k h1 => adjDiff_neg κ M g c j k h1) (fun j k h1 => adjDiff_big κ M g c j k h1)
    (fun k => adjDiff_row0 κ M g c hg hc k) (fun j => adjDiff_colM κ M g c hg hc j)
    (fun j k h1 h2 h3 h4 => adjDiff_anti κ M g c j k h1 h2 h3 h4) hR1 hR2 hJ1 arr jac harr hjac h0
end Graded

section AtNeutral
variable {L : LandingData} (s : ℕ)

set_option maxHeartbeats 12800000 in
theorem piece_one_neutral (hHT : HalfTurnPair L) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (a τ : ℕ) (hτ : τ ≤ 1) (ha : 1 ≤ a) (haM : a ≤ L.M)
    (Ff dT : ℕ → CoordField (FineCoords L))
    (h0 : secondCutoffPiece L s a τ Ff dT (1 + τ) = 0)
    (h : ℕ → CoordField (BigCoords L)) (hh : h = Function.update (hL L s) L.M t)
    (P : Profile (cellProfile L.V).1) (hP : P = (cellProfile L.V).2)
    (κ : CoordField (BigCoords L)) (g c : ℕ → CoordField (BigCoords L))
    (hκ : κ = cornerOf h (betaDiagramOf P))
    (hg : g = fun k => (coframeOf h (betaDiagramOf P)).coeff k)
    (hc : c = fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k) :
    -(∑ D ∈ boxDist (L.M : ℤ), keyedPrefix (adjDiff κ L.M g c) (L.M : ℤ) (a : ℤ) D *
          (if 0 ≤ D + a - 1 then PowerSeries.coeff (D + a - 1).toNat
            (PowerSeries.mk fun p => nuMap s t (repPoly L s (Ff 1) p)) else 0))
      + ∑ b ∈ Finset.Icc 2 a, jPrefix (adjDiff κ L.M g c) L.M
          (fun l => PowerSeries.coeff l (seriesOf h)) b *
          PowerSeries.coeff (a - b)
            (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (1 + τ)) p)) = 0 := by
  subst hP hh hκ hg hc
  have hT := properDet_unit_update L s (Endpoints.betaDiagramOf_connected (cellProfile L.V).2) t
  rw [span_betaDiagramOf, span_profile_xi L] at hT
  have hMcast := span_profile_xi L
  have hMr : (cellProfile L.V).2.rotate.xi 0 = L.M := by
    rw [Profile.xi_rotate, Fin.rev_zero, (cellProfile L.V).2.zeta_last]; omega
  have hspec := piece_specialize s a τ Ff dT (1 + τ) h0 (nuMap s t)
  have k1 := arr_nuMap s hHT hM t hdet
  have k2 := jac_nuMap s hHT hM t hdet
  have k3 := jPrefix_one_neutral (cellProfile L.V).2 _ hT hdet L.M hMcast hM
  have k4 := fun k (hk : L.M ≤ k) => coframeOf_coeff_ge (cellProfile L.V).2
    (Function.update (hL L s) L.M t) (k := k) (by omega)
  have k5 := fun k (hk : L.M ≤ k) => coframeOf_coeff_ge (cellProfile L.V).2.rotate
    (Function.update (hL L s) L.M t) (k := k) (by omega)
  refine first_prefix_of_piece_zero_adjDiff L.M a τ hτ ha haM (cornerOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2))
    (fun k => (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2)).coeff k)
    (fun k => (coframeOf (Function.update (hL L s) L.M t) (betaDiagramOf (cellProfile L.V).2.rotate)).coeff k)
    (k4 _ le_rfl) (k5 _ le_rfl) (seriesOf (Function.update (hL L s) L.M t))
    (PowerSeries.mk fun p => nuMap s t (repPoly L s (Ff 1) p))
    (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (1 + τ)) p))
    (fun q p => nuMap s t (repPoly L s (Ff q) p)) (fun q p => nuMap s t (repPoly L s (dT q) p))
    (fun p _ => (PowerSeries.coeff_mk p (fun p => nuMap s t (repPoly L s (Ff 1) p))).symm)
    (fun p _ => (PowerSeries.coeff_mk p (fun p => nuMap s t (repPoly L s (dT (1 + τ)) p))).symm)
    ?_ (fun j k => nuMap s t (arrPoly L s j k)) (fun b => nuMap s t (jacPoly L s b))
    ?_ ?_ ?_
  · exact k3
  · funext j k
    exact k1 j k
  · funext b
    exact k2 b
  · exact hspec

set_option maxHeartbeats 12800000 in
theorem first_terminal_neutral (hHT : HalfTurnPair L) (hM : 1 ≤ L.M) (t : CoordField (BigCoords L))
    (hdet : (fullMatrixOf (Function.update (hL L s) L.M t)
      (betaDiagramOf (cellProfile L.V).2)).det = 0)
    (τ : ℕ) (hτ : τ ≤ 1) (dT : ℕ → CoordField (FineCoords L))
    (h0 : secondCutoffPiece L s L.M τ (fun _ => 0) dT (1 + τ) = 0)
    (h : ℕ → CoordField (BigCoords L)) (hh : h = Function.update (hL L s) L.M t)
    (P : Profile (cellProfile L.V).1) (hP : P = (cellProfile L.V).2)
    (κ : CoordField (BigCoords L)) (g c : ℕ → CoordField (BigCoords L))
    (hκ : κ = cornerOf h (betaDiagramOf P))
    (hg : g = fun k => (coframeOf h (betaDiagramOf P)).coeff k)
    (hc : c = fun k => (coframeOf h (betaDiagramOf P.rotate)).coeff k) :
    ∑ b ∈ Finset.Icc 2 L.M, jPrefix (adjDiff κ L.M g c) L.M
        (fun l => PowerSeries.coeff l (seriesOf h)) b *
        PowerSeries.coeff (L.M - b)
          (PowerSeries.mk fun p => nuMap s t (repPoly L s (dT (1 + τ)) p)) = 0 := by
  have := piece_one_neutral s hHT hM t hdet L.M τ hτ hM le_rfl (fun _ => 0) dT h0 h hh P hP κ
    g c hκ hg hc
  have hf : (∑ D ∈ boxDist (L.M : ℤ), keyedPrefix (adjDiff κ L.M g c) (L.M : ℤ) (L.M : ℤ) D *
      (if 0 ≤ D + L.M - 1 then PowerSeries.coeff (D + L.M - 1).toNat
        (PowerSeries.mk fun p => nuMap s t (repPoly L s ((fun _ => (0 : CoordField (FineCoords L))) 1) p))
        else 0)) = 0 := by
    refine Finset.sum_eq_zero fun D _ => ?_
    simp only [repPoly_zero, map_zero, PowerSeries.coeff_mk, ite_self, mul_zero]
  rw [hf] at this
  simpa using this
end AtNeutral

section Clip
open PowerSeries
variable {E : Type*} [Field E]

theorem coeff_Dd_mul_r_first (Dd : E[X]) (r : E⟦X⟧) (M a : ℕ) (ha1 : 1 ≤ a) (haM : a ≤ M)
    (hD0 : ∀ i ≤ M, Dd.coeff i = 0) :
    PowerSeries.coeff (M + a - 1) ((Dd : E⟦X⟧) * r)
      = ∑ b ∈ Finset.Icc 2 a, Dd.coeff (M + b - 1) * PowerSeries.coeff (a - b) r := by
  classical
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : (M + a - 1).succ = M + a := by omega
  rw [e]
  set g : ℕ → E := fun i => Dd.coeff i * PowerSeries.coeff (M + a - 1 - i) r with hg
  have hcoe : ∀ i, PowerSeries.coeff i (Dd : E⟦X⟧) = Dd.coeff i := fun i => Polynomial.coeff_coe _ _
  simp only [hcoe]
  have himg : ∑ b ∈ Finset.Icc 2 a, Dd.coeff (M + b - 1) * PowerSeries.coeff (a - b) r
      = ∑ i ∈ (Finset.Icc 2 a).image (fun b => M + b - 1), g i := by
    rw [Finset.sum_image (fun x _ y _ h => by omega)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [Finset.mem_Icc] at hb
    have e2 : M + a - 1 - (M + b - 1) = a - b := by omega
    simp only [hg, e2]
  rw [himg]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro i hi
    simp only [Finset.mem_image, Finset.mem_Icc, Finset.mem_range] at hi ⊢
    obtain ⟨b, hb, rfl⟩ := hi
    obtain ⟨hb1, hb2⟩ := hb
    omega
  · intro i hi hni
    simp only [Finset.mem_range] at hi
    by_cases hle : i ≤ M
    · simp only [hg, hD0 i hle, zero_mul]
    · exfalso
      apply hni
      simp only [Finset.mem_image, Finset.mem_Icc]
      exact ⟨i - M + 1, ⟨by omega, by omega⟩, by omega⟩

theorem first_defect_of_cutoffs {E : Type*} [Field E] (M : ℕ) (hM : 1 ≤ M)
    (G C : E[X]) (hG : ∀ k, M ≤ k → G.coeff k = 0) (hC : ∀ k, M ≤ k → C.coeff k = 0)
    (κ : E) (hκ : κ ≠ 0) (H f r : PowerSeries E)
    (hD0 : ∀ k ≤ M, (clippedOp M G C H).coeff k = 0)
    (hcut : ∀ a, 1 ≤ a → a < M →
      jPrefix (adjDiff κ M G.coeff C.coeff) M (fun i => PowerSeries.coeff i f) a +
        ∑ b ∈ Icc 2 a, jPrefix (adjDiff κ M G.coeff C.coeff) M
          (fun i => PowerSeries.coeff i H) b * PowerSeries.coeff (a-b) r = 0)
    (ht : ∑ b ∈ Icc 2 M, jPrefix (adjDiff κ M G.coeff C.coeff) M
          (fun i => PowerSeries.coeff i H) b * PowerSeries.coeff (M-b) r = 0) :
    ∀ k < 2*M, (clippedOp M G C f).coeff k + PowerSeries.coeff k
      (((clippedOp M G C H : E[X]) : PowerSeries E) * r) = 0 := by
  intro k hk
  by_cases hlow : k < M
  · have h := clippedOp_coeff_low M G C f k hlow
    rw [Polynomial.coeff_coe] at h
    rw [h, coeff_Dd_mul_r_low _ _ _ _ hlow.le hD0, add_zero]
  let a := k - M + 1
  have ha : 1 ≤ a := by dsimp [a]; omega
  have haM : a ≤ M := by dsimp [a]; omega
  have hka : k = M+a-1 := by dsimp [a]; omega
  have hj := fun u b (hb : 1 ≤ b) (hbM : b ≤ M) => jPrefix_clippedOp κ M b hb hbM G C
    (fun i hi => hG i hi.le) (fun i hi => hC i hi.le) u
  have hs : ∑ b ∈ Icc 2 a, jPrefix (adjDiff κ M G.coeff C.coeff) M
      (fun i => PowerSeries.coeff i H) b * PowerSeries.coeff (a-b) r =
      -κ * PowerSeries.coeff k (((clippedOp M G C H : E[X]) : PowerSeries E) * r) := by
    rw [hka, coeff_Dd_mul_r_first _ _ _ _ ha haM hD0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
    rw [hj H b (by omega) (by omega), Polynomial.coeff_coe]; ring
  by_cases hp : a < M
  · have h := hcut a ha hp
    rw [hs, hj f a ha haM, Polynomial.coeff_coe, ← hka, ← mul_add] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hκ)
  · have haeq : a = M := by omega
    have htop : (clippedOp M G C f).coeff k = 0 := by
      rw [show k = 2*M-1 by omega, clippedOp_coeff_top M hM G C hG hC f]
    rw [htop, zero_add]
    rw [haeq, ht] at hs
    exact (mul_eq_zero.mp hs.symm).resolve_left (neg_ne_zero.mpr hκ)

end Clip

/-- Coefficient descent through the signed, injective coarse-letter embedding.
No injectivity is required of the specialization that neutralizes the top. -/
theorem first_power_excluded_at_landing {L : LandingData} (s : ℕ) (hHT : HalfTurnPair L)
    (p : ℕ) (hp : 2 ≤ p)
    (hcut :
      let A := betaDiagramOf (cellProfile L.V).2
      let B := betaDiagramOf (cellProfile L.V).2.rotate
      ∀ k < 2 * L.M,
        letterAlg L s ((clippedOp L.M (coframe A) (coframe B) (letterSeries ^ p)).coeff k) =
          letterAlg L s ((p : CohField) * PowerSeries.coeff k
            (letterSeries ^ (p-1) * (defect A B : PowerSeries CohField)))) : False := by
  let A := betaDiagramOf (cellProfile L.V).2
  let B := betaDiagramOf (cellProfile L.V).2.rotate
  have hrot : B = A.rotation := betaDiagramOf_rotate _
  have hsp : SkewCoframeRigidity.Coframe.span A = L.M := by
    rw [show SkewCoframeRigidity.Coframe.span A = _ from span_betaDiagramOf _,
      span_profile_xi L, Int.toNat_natCast]
  have h := SkewCoframeRigidity.Unshifted.unshifted_exclusion
    (V := A) (W := B) (Endpoints.betaDiagramOf_connected _)
    (SkewGluing.Profile.zeta_last _) (SkewGluing.Profile.zeta_last _)
    (hrot ▸ A.rotationEquivalent_rotation) (hsp ▸ L.span_ge) p hp
    (fun k hk => by
      rw [hsp]
      apply (letterAlg L s).toRingHom.injective
      change letterAlg L s ((clippedOp L.M (coframe A) (coframe B) (letterSeries ^ p)).coeff k) =
        letterAlg L s ((p : CohField) * PowerSeries.coeff k
          (letterSeries ^ (p-1) * (defect A B : PowerSeries CohField)))
      exact hcut k (by omega))
  exact rotation_ne_of_halfTurn hHT (hrot ▸ h.symm)

end SkewRibbonRecognition
