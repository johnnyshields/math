-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedE2Decomp.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedE2Decomp.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedE2Decomp.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedThetaDeriv2
import SkewRibbonRecognition.Cofaces.MixedSecondCutoffs
import SkewRibbonRecognition.Cofaces.MixedOrientationE2Top

/-!
# The decomposition of the second-derivative cutoff equation into its fine orders

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("the genuine second
derivative at cutoffs `a = M - d`, `b = 1`"): each response part of
`mixed_respOrientation2_den` is a sum over the fine order `e` of pieces built from coefficients of
the substituted fine variations, and the pieces of one order `e` have the common letter weight
`|V| + a + b - M + 1 - e`.

* `sum_e_shift`: the reindexing of a response sum by `e = m + 1 - τ`.
* `respPartE2`, `respPartE2_decomp`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

local notation "F" => CoordField (LandingCoords L)

attribute [local instance] Classical.propDecidable
noncomputable local instance (priority := 2000) oreAlgME2D {ι : Type*} : Algebra ℚ (CoordField ι) :=
  OreLocalization.instAlgebra

theorem sum_e_shift {B : Type*} [AddCommMonoid B] (E L' τ : ℕ) (hτ : τ ≤ 1) (hE : L' + 2 ≤ E)
    (f : ℕ → B) :
    ∑ e ∈ Finset.range E, (if 1 ≤ e + τ then (if e + τ - 1 ≤ L' then f (e + τ - 1) else 0) else 0)
      = ∑ m ∈ Finset.range (L' + 1), f m := by
  interval_cases τ
  · obtain ⟨E', rfl⟩ : ∃ E', E = E' + 1 := ⟨E - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [add_zero, Nat.le_add_left, Nat.succ_sub_one]
    rw [if_neg (by omega), add_zero]
    simp only [if_true]
    exact sum_range_ite_le E' L' f (by omega)
  · simp only [add_tsub_cancel_right, Nat.le_add_left]
    simp only [if_true]
    exact sum_range_ite_le E L' f (by omega)

/-- The order-`e` piece of one response part of the second-derivative cutoff equation: the
coefficient of the substituted fine variation `Ff (e + τ - 1)`, read at the row `j`, column `k`. -/
noncomputable def partE2 (L : LandingData) (s a c τ : ℕ)
    (Ff : ℕ → CoordField (FineCoords L)) (e j k : ℕ) : CoordField (LandingCoords L) :=
  if a ≤ k then
    (if 1 ≤ e + τ then
      (if 0 ≤ (j : ℤ) + a - k - c - e + 1 then
        PowerSeries.coeff (((j : ℤ) + a - k - c - e + 1).toNat)
          (mixedTwistMap L s (Ff (e + τ - 1))) else 0) else 0) else 0

theorem partE2_sum (s a c τ : ℕ) (hτ : τ ≤ 1) (Ff : ℕ → CoordField (FineCoords L))
    (j k E : ℕ) (hE : j + a + 3 ≤ E) (hak : a ≤ k)
    (Fv : ℤ → CoordField (LandingCoords L))
    (hFv : ∀ n : ℤ, Fv n = if (c : ℤ) ≤ n + τ then
      ∑ m ∈ Finset.range ((n + τ).toNat - c + 1),
        PowerSeries.coeff ((n + τ).toNat - c - m) (mixedTwistMap L s (Ff m)) else 0) :
    Fv ((j : ℤ) + a - k) = ∑ e ∈ Finset.range E, partE2 L s a c τ Ff e j k := by
  classical
  rw [hFv]
  unfold partE2
  simp only [if_pos hak]
  by_cases hc : (c : ℤ) ≤ (j : ℤ) + a - k + τ
  · rw [if_pos hc]
    set L' := (((j : ℤ) + a - k + τ).toNat - c) with hL'
    have := sum_e_shift E L' τ hτ (by omega)
      (fun m => PowerSeries.coeff (L' - m) (mixedTwistMap L s (Ff m)))
    rw [← this]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h1 : 1 ≤ e + τ
    · rw [if_pos h1, if_pos h1]
      by_cases h2 : e + τ - 1 ≤ L'
      · rw [if_pos h2, if_pos (by omega)]
        congr 2
        omega
      · rw [if_neg h2, if_neg (by omega)]
    · rw [if_neg h1, if_neg h1]
  · rw [if_neg hc]
    refine (Finset.sum_eq_zero fun e _ => ?_).symm
    by_cases h1 : 1 ≤ e + τ
    · rw [if_pos h1, if_neg (by omega)]
    · rw [if_neg h1]

theorem respPartE2_decomp (s a c τ : ℕ) (hτ : τ ≤ 1) (Ff : ℕ → CoordField (FineCoords L))
    (Fv : ℤ → CoordField (LandingCoords L))
    (hFv : ∀ n : ℤ, Fv n = if (c : ℤ) ≤ n + τ then
      ∑ m ∈ Finset.range ((n + τ).toNat - c + 1),
        PowerSeries.coeff ((n + τ).toNat - c - m) (mixedTwistMap L s (Ff m)) else 0)
    (E : ℕ) (hE : L.M + a + 3 ≤ E) :
    respPart (mixedArray L s) (fun n : ℤ => -Fv n) L.M a
      = -∑ e ∈ Finset.range E, ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
          mixedArray L s j k * partE2 L s a c τ Ff e j k := by
  classical
  unfold respPart
  have hcomm : ∑ e ∈ Finset.range E, ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      mixedArray L s j k * partE2 L s a c τ Ff e j k
      = ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, ∑ e ∈ Finset.range E,
      mixedArray L s j k * partE2 L s a c τ Ff e j k := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  rw [hcomm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  by_cases hak : a ≤ k
  · rw [if_pos hak, ← Finset.mul_sum, ← partE2_sum s a c τ hτ Ff j k E (by omega) hak Fv hFv]
    ring
  · rw [if_neg hak]
    have : ∀ e, partE2 L s a c τ Ff e j k = 0 := fun e => by
      unfold partE2; rw [if_neg hak]
    simp [this]

theorem partE2_weight (s a c τ : ℕ) (Ff : ℕ → CoordField (FineCoords L)) (e j k : ℕ) :
    (landingArea L + a - c + 1 - e < 0 →
      mixedArray L s j k * partE2 L s a c τ Ff e j k = 0) ∧
    (0 ≤ landingArea L + a - c + 1 - e →
      mixedArray L s j k * partE2 L s a c τ Ff e j k ∈
        Sq (fineMap L) retWt (returnedLetters L) (landingArea L + a - c + 1 - e).toNat) := by
  classical
  by_cases hneg : arrayWeight L ((j : ℤ) - k) < 0
  · rw [mixedArray_eq_zero_of_neg s j k hneg, zero_mul]
    exact ⟨fun _ => rfl, fun _ => Sq_zero _⟩
  by_cases hcond : a ≤ k ∧ 1 ≤ e + τ ∧ 0 ≤ (j : ℤ) + a - k - c - e + 1
  · obtain ⟨h1, h2, h3⟩ := hcond
    have hp : partE2 L s a c τ Ff e j k = PowerSeries.coeff (((j : ℤ) + a - k - c - e + 1).toNat)
        (mixedTwistMap L s (Ff (e + τ - 1))) := by
      unfold partE2; rw [if_pos h1, if_pos h2, if_pos h3]
    rw [hp]
    have hA := mixedArray_Sq (L := L) s j k
    have hc := graded_mixedTwistMap (L := L) s (Ff (e + τ - 1))
      (((j : ℤ) + a - k - c - e + 1).toNat)
    have hprod := Sq_mul hA hc
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exfalso; unfold arrayWeight at hneg h; omega
    · have e1 : (arrayWeight L ((j : ℤ) - k)).toNat + ((j : ℤ) + a - k - c - e + 1).toNat
          = (landingArea L + a - c + 1 - e).toNat := by
        unfold arrayWeight at hneg ⊢; omega
      rwa [e1] at hprod
  · have hz : partE2 L s a c τ Ff e j k = 0 := by
      unfold partE2
      by_cases h1 : a ≤ k
      · rw [if_pos h1]
        by_cases h2 : 1 ≤ e + τ
        · rw [if_pos h2, if_neg (fun h3 => hcond ⟨h1, h2, h3⟩)]
        · rw [if_neg h2]
      · rw [if_neg h1]
    rw [hz, mul_zero]
    exact ⟨fun _ => rfl, fun _ => Sq_zero _⟩

/-- **Every fine order of the second-derivative cutoff equation vanishes separately.** -/
theorem e2_pieces_zero (s a b τ₀ τ₁ : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M) (hτ₀ : τ₀ ≤ 1)
    (hτ₁ : τ₁ ≤ 1) (Ff0 Ff1 : ℕ → CoordField (FineCoords L))
    (Fv0 Fv1 : ℤ → CoordField (LandingCoords L))
    (hFv0 : ∀ n : ℤ, Fv0 n = if ((L.M - b : ℕ) : ℤ) ≤ n + τ₀ then
      ∑ m ∈ Finset.range ((n + τ₀).toNat - (L.M - b) + 1),
        PowerSeries.coeff ((n + τ₀).toNat - (L.M - b) - m) (mixedTwistMap L s (Ff0 m)) else 0)
    (hFv1 : ∀ n : ℤ, Fv1 n = if ((L.M - a : ℕ) : ℤ) ≤ n + τ₁ then
      ∑ m ∈ Finset.range ((n + τ₁).toNat - (L.M - a) + 1),
        PowerSeries.coeff ((n + τ₁).toNat - (L.M - a) - m) (mixedTwistMap L s (Ff1 m)) else 0)
    (hsum : respPart (mixedArray L s) (fun n : ℤ => -Fv0 n) L.M a +
      respPart (mixedArray L s) (fun n : ℤ => -Fv1 n) L.M b = 0) :
    ∀ e ∈ Finset.range (2 * L.M + 3), ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
      mixedArray L s j k * (partE2 L s a (L.M - b) τ₀ Ff0 e j k
        + partE2 L s b (L.M - a) τ₁ Ff1 e j k) = 0 := by
  classical
  have h0 := respPartE2_decomp s a (L.M - b) τ₀ hτ₀ Ff0 Fv0 hFv0 (2 * L.M + 3) (by omega)
  have h1 := respPartE2_decomp s b (L.M - a) τ₁ hτ₁ Ff1 Fv1 hFv1 (2 * L.M + 3) (by omega)
  rw [h0, h1] at hsum
  set y : ℕ → CoordField (LandingCoords L) := fun e => ∑ j ∈ Finset.Icc 1 L.M,
    ∑ k ∈ Finset.range L.M, mixedArray L s j k * (partE2 L s a (L.M - b) τ₀ Ff0 e j k
      + partE2 L s b (L.M - a) τ₁ Ff1 e j k) with hy
  have hysum : ∑ e ∈ Finset.range (2 * L.M + 3), y e = 0 := by
    have : ∑ e ∈ Finset.range (2 * L.M + 3), y e =
        (∑ e ∈ Finset.range (2 * L.M + 3), ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
          mixedArray L s j k * partE2 L s a (L.M - b) τ₀ Ff0 e j k)
        + ∑ e ∈ Finset.range (2 * L.M + 3), ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
          mixedArray L s j k * partE2 L s b (L.M - a) τ₁ Ff1 e j k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      simp only [hy, ← Finset.sum_add_distrib, mul_add]
    rw [this]
    linear_combination -hsum
  have hK : ∀ e, landingArea L + a - ((L.M - b : ℕ) : ℤ) + 1 - e
      = landingArea L + b - ((L.M - a : ℕ) : ℤ) + 1 - e := fun e => by omega
  refine Sq_family_eq_zero (wt := retWt) returnedLetters_independent (landingArea L + a + b + 1 - L.M).toNat
    (2 * L.M + 3) y ?_ ?_ hysum
  · intro q _ hq
    by_cases hK0 : 0 ≤ landingArea L + a - ((L.M - b : ℕ) : ℤ) + 1 - q
    · have e1 : (landingArea L + a - ((L.M - b : ℕ) : ℤ) + 1 - q).toNat
          = (landingArea L + a + b + 1 - L.M).toNat - q := by omega
      rw [← e1]
      refine Sq_sum _ _ fun j _ => Sq_sum _ _ fun k _ => ?_
      rw [mul_add]
      refine Sq_add ((partE2_weight s a (L.M - b) τ₀ Ff0 q j k).2 hK0) ?_
      have := (partE2_weight s b (L.M - a) τ₁ Ff1 q j k).2 (by rw [← hK]; exact hK0)
      rwa [← hK] at this
    · have : y q = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        rw [mul_add, (partE2_weight s a (L.M - b) τ₀ Ff0 q j k).1 (by omega),
          (partE2_weight s b (L.M - a) τ₁ Ff1 q j k).1 (by rw [← hK]; omega), add_zero]
      rw [this]; exact Sq_zero _
  · intro q _ hq
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [mul_add, (partE2_weight s a (L.M - b) τ₀ Ff0 q j k).1 (by omega),
      (partE2_weight s b (L.M - a) τ₁ Ff1 q j k).1 (by rw [← hK]; omega), add_zero]

/-- **The `q = 1` component of the second-derivative cutoff equation.**  With
`I = j + a + b - k - M - 1`, the pieces of order `e = 2` read
`∑ ΔA(j,k)([a ≤ k][0 ≤ I][u^I]ψ(F₀) + [b ≤ k][0 ≤ I][u^I]ψ(F₁)) = 0`, the fine orders
`τ₀ + 1` and `τ₁ + 1` of the two wave responses. -/
theorem e2_q1_identity (s a b τ₀ τ₁ : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M) (hτ₀ : τ₀ ≤ 1)
    (hτ₁ : τ₁ ≤ 1) (Ff0 Ff1 : ℕ → CoordField (FineCoords L))
    (Fv0 Fv1 : ℤ → CoordField (LandingCoords L))
    (hFv0 : ∀ n : ℤ, Fv0 n = if ((L.M - b : ℕ) : ℤ) ≤ n + τ₀ then
      ∑ m ∈ Finset.range ((n + τ₀).toNat - (L.M - b) + 1),
        PowerSeries.coeff ((n + τ₀).toNat - (L.M - b) - m) (mixedTwistMap L s (Ff0 m)) else 0)
    (hFv1 : ∀ n : ℤ, Fv1 n = if ((L.M - a : ℕ) : ℤ) ≤ n + τ₁ then
      ∑ m ∈ Finset.range ((n + τ₁).toNat - (L.M - a) + 1),
        PowerSeries.coeff ((n + τ₁).toNat - (L.M - a) - m) (mixedTwistMap L s (Ff1 m)) else 0)
    (hsum : respPart (mixedArray L s) (fun n : ℤ => -Fv0 n) L.M a +
      respPart (mixedArray L s) (fun n : ℤ => -Fv1 n) L.M b = 0) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (Ff0 (τ₀ + 1))) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (Ff1 (τ₁ + 1))) else 0)) = 0 := by
  have h := e2_pieces_zero s a b τ₀ τ₁ haM hbM hτ₀ hτ₁ Ff0 Ff1 Fv0 Fv1 hFv0 hFv1 hsum 2
    (Finset.mem_range.mpr (by omega))
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold partE2
  have e0 : 2 + τ₀ - 1 = τ₀ + 1 := by omega
  have e1 : 2 + τ₁ - 1 = τ₁ + 1 := by omega
  rw [e0, e1]
  by_cases h0 : a ≤ k <;> by_cases h1 : b ≤ k <;>
    by_cases h2 : 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 <;>
    by_cases h3 : 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 <;>
    simp [h0, h1, h2, h3, (by omega : 1 ≤ 2 + τ₀), (by omega : 1 ≤ 2 + τ₁)]


theorem mixedRespDer_form (hmix : L.μ.case.IsMixed) {s t : ℕ} (hs : s ∈ lowGPositions L t)
    (hr0 : L.μ.period.toNat ≠ 0) {k : ℕ} {B₀ C₀ : Fin k → ℕ} {σ : Fin k}
    (hl : MixedWholeLists L (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat (fun b => (B₀ b : ℤ))
      (fun c => (C₀ c : ℤ))).det)
    (g : OutsideG L.μ.E L.μ.width) (β' τ' c : ℕ)
    (hB : ∀ b, (B₀ b : ℤ) - β' < (L.μ.period.toNat : ℤ)) (n : ℤ) :
    mixedRespDer L s t L.μ.period.toNat B₀ C₀ σ (partialField (landingGC L g)) β' τ' c n
      = if (c : ℤ) ≤ n + τ' then
        ∑ m ∈ Finset.range ((n + τ').toNat - c + 1),
          PowerSeries.coeff ((n + τ').toNat - c - m) (mixedTwistMap L s
            (partialField (inFine L (.inr g)) (PowerSeries.coeff m
              (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
                (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) σ (β' : ℤ))))) else 0 := by
  by_cases hn : (c : ℤ) ≤ n + τ'
  · rw [if_pos hn]
    exact mixedRespDer_eq_twist s t hmix hs hr0 B₀ C₀ σ β' τ' c hl hD hB (.inr g) n hn
  · rw [if_neg hn]
    unfold mixedRespDer
    rw [if_neg hn]

set_option maxHeartbeats 12800000 in
/-- **The `q = 1` component of the second-derivative cutoff equation at two denominator inputs.**
-/
theorem mixed_q1_identity_den (hM : Mates L.E L.w L.Q) (hcurE : CurrentEq L)
    (hc : L.μ.case = .d) {s t : ℕ} (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    (σ : Fin (landingRows L).card) (hσ : natColsMix L s t σ = s) {r v : ℕ}
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (Q β τ : ℕ) (hQ : (Q : ℤ) = L.Q)
    (hβ : β < r) (hτ : τ ≤ 1) (hQβ : Q + β = (L.M + τ) * r + s) (a b : ℕ) (haM : a ≤ L.M)
    (hbM : b ≤ L.M) (g₀ g₁ : OutsideG L.μ.E L.μ.width)
    (hgv₀ : v < g₀.val.toNat) (hgr₀ : g₀.val.toNat < r)
    (hgv₁ : v < g₁.val.toNat) (hgr₁ : g₁.val.toNat < r)
    (hok₀ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - a) * r + g₀.val.toNat))
    (hok₁ : MixedWaveOK L.M r v s t (natRows L) (natColsMix L s t) false
      ((L.M - b) * r + g₁.val.toNat))
    (β₀ τ₀ β₁ τ₁ : ℕ) (hβ₀ : β₀ < r) (hτ₀ : τ₀ ≤ 1) (hβ₁ : β₁ < r) (hτ₁ : τ₁ ≤ 1)
    (hQβ₀ : Q + β₀ = (L.M + τ₀) * r + g₀.val.toNat)
    (hQβ₁ : Q + β₁ = (L.M + τ₁) * r + g₁.val.toNat)
    (hwave₀ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - a) * r + g₀.val.toNat) →
      L.M + τ₀ ≤ (L.M - a) + k.val)
    (hwave₁ : ∀ k : Fin L.M, L.M * r + v < k.val * r + ((L.M - b) * r + g₁.val.toNat) →
      L.M + τ₁ ≤ (L.M - b) + k.val)
    (Ginv : PowerSeries (WaveRing F))
    (hGinv : Ginv * waveGK ((landingBaseG L s t : Polynomial F) : F⟦X⟧) false false
      ((L.M - a) * r + g₀.val.toNat) ((L.M - b) * r + g₁.val.toNat) = 1)
    (hcut : L.M ≤ (L.M - a) + (L.M - b))
    (hmix : L.μ.case.IsMixed) (hs : s ∈ lowGPositions L t) (hr0 : L.μ.period.toNat ≠ 0)
    (hl : MixedWholeLists L (fun b => ((natRows L b : ℕ) : ℤ))
      (fun c => ((natColsMix L s t c : ℕ) : ℤ)))
    (hD : IsUnit (fixedBlock (alphabet (fineH L t)) L.μ.period.toNat
      (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ))).det)
    (hBβ₀ : ∀ b, ((natRows L b : ℕ) : ℤ) - β₀ < (L.μ.period.toNat : ℤ))
    (hBβ₁ : ∀ b, ((natRows L b : ℕ) : ℤ) - β₁ < (L.μ.period.toNat : ℤ))
    (hcut : L.M ≤ (L.M - a) + (L.M - b)) :
    ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (partialField (inFine L (.inr g₁)) (PowerSeries.coeff (τ₀ + 1)
            (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
              (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
              (β₀ : ℤ))))) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (partialField (inFine L (.inr g₀)) (PowerSeries.coeff (τ₁ + 1)
            (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
              (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ
              (β₁ : ℤ))))) else 0)) = 0 := by
  have hz := mixed_respParts_zero_den_all hM hcurE hc hph σ hσ hr hv Q β τ hQ hβ hτ hQβ a b haM hbM
    g₀ g₁ hgv₀ hgr₀ hgv₁ hgr₁ hok₀ hok₁ β₀ τ₀ β₁ τ₁ hβ₀ hτ₀ hβ₁ hτ₁ hQβ₀ hQβ₁ hwave₀ hwave₁
    Ginv hGinv hcut
  have hrt : L.μ.period.toNat = r := by omega
  subst hrt
  exact e2_q1_identity s a b τ₀ τ₁ haM hbM hτ₀ hτ₁
    (fun m => partialField (inFine L (.inr g₁)) (PowerSeries.coeff m
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β₀ : ℤ))))
    (fun m => partialField (inFine L (.inr g₀)) (PowerSeries.coeff m
      (mixedTheta (alphabet (fineH L t)) L.μ.period.toNat
        (fun b => ((natRows L b : ℕ) : ℤ)) (fun c => ((natColsMix L s t c : ℕ) : ℤ)) σ (β₁ : ℤ))))
    (fun n => mixedRespDer L s t L.μ.period.toNat (natRows L) (natColsMix L s t) σ
      (partialField (landingGC L g₁)) β₀ τ₀ (L.M - b) n)
    (fun n => mixedRespDer L s t L.μ.period.toNat (natRows L) (natColsMix L s t) σ
      (partialField (landingGC L g₀)) β₁ τ₁ (L.M - a) n)
    (mixedRespDer_form hmix hs hr0 hl hD g₁ β₀ τ₀ (L.M - b) hBβ₀)
    (mixedRespDer_form hmix hs hr0 hl hD g₀ β₁ τ₁ (L.M - a) hBβ₁) hz

end SkewRibbonRecognition.Comparison
