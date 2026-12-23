-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedE2T2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedE2T2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedE2T2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.MixedE2Decomp
import SkewRibbonRecognition.Cofaces.MixedQ1Raw

/-!
# The baseline term of the second-derivative cutoff equation, by fine order

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` at cutoffs with
`(M - a) + (M - b) < M`, where the second-derivative baseline `T₂` does not die by order: its
pieces of fine order `q = e + τ - 1` have the same letter weight `|V| + a + b - M + 1 - e` as the
order-`e` response pieces.

* `t2Piece`, `t2E`, `t2E_weight`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewRibbonRecognition

variable {L : LandingData}

/-- The order-`q` piece of the baseline sum: the coefficient `[u^{n - c - q}]ψ(x_q)` of the
substituted second variation, `n = j + M + τ - (ℓ + k)`, `c = (M - a) + (M - b)`. -/
noncomputable def t2Piece (L : LandingData) (s c τ : ℕ) (x : ℕ → CoordField (FineCoords L))
    (q : ℕ) : CoordField (LandingCoords L) :=
  ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
    ∑ ℓ ∈ Finset.Icc 1 L.M, landingR L ℓ *
      (if ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k then
        (if c ≤ j + L.M + τ - (ℓ + k) ∧ q ≤ j + L.M + τ - (ℓ + k) - c then
          PowerSeries.coeff (j + L.M + τ - (ℓ + k) - c - q) (mixedTwistMap L s (x q)) else 0)
       else 0)

/-- The baseline piece attached to the response order `e`: fine order `e + τ - 1`. -/
noncomputable def t2E (L : LandingData) (s c τ : ℕ) (x : ℕ → CoordField (FineCoords L))
    (e : ℕ) : CoordField (LandingCoords L) :=
  if 1 ≤ e + τ then t2Piece L s c τ x (e + τ - 1) else 0

theorem t2Piece_weight (s a b τ : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M)
    (x : ℕ → CoordField (FineCoords L)) (q : ℕ) :
    (landingArea L + a + b - L.M + τ - q < 0 →
      t2Piece L s ((L.M - a) + (L.M - b)) τ x q = 0) ∧
    (0 ≤ landingArea L + a + b - L.M + τ - q →
      t2Piece L s ((L.M - a) + (L.M - b)) τ x q ∈
        Sq (fineMap L) retWt (returnedLetters L) (landingArea L + a + b - L.M + τ - q).toNat) := by
  classical
  have hterm : ∀ j k ℓ, ℓ ∈ Finset.Icc 1 L.M →
      (landingArea L + a + b - L.M + τ - q < 0 →
        mixedArray L s j k * (landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k then
            (if (L.M - a) + (L.M - b) ≤ j + L.M + τ - (ℓ + k) ∧
                q ≤ j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) then
              PowerSeries.coeff (j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) - q)
                (mixedTwistMap L s (x q)) else 0) else 0)) = 0) ∧
      (0 ≤ landingArea L + a + b - L.M + τ - q →
        mixedArray L s j k * (landingR L ℓ *
          (if ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k then
            (if (L.M - a) + (L.M - b) ≤ j + L.M + τ - (ℓ + k) ∧
                q ≤ j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) then
              PowerSeries.coeff (j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) - q)
                (mixedTwistMap L s (x q)) else 0) else 0)) ∈
          Sq (fineMap L) retWt (returnedLetters L)
            (landingArea L + a + b - L.M + τ - q).toNat) := by
    intro j k ℓ hℓ
    have hℓ' := Finset.mem_Icc.mp hℓ
    by_cases hneg : arrayWeight L ((j : ℤ) - k) < 0
    · rw [mixedArray_eq_zero_of_neg s j k hneg, zero_mul]
      exact ⟨fun _ => rfl, fun _ => Sq_zero _⟩
    by_cases hcond : (ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k) ∧
        ((L.M - a) + (L.M - b) ≤ j + L.M + τ - (ℓ + k) ∧
          q ≤ j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)))
    · obtain ⟨h1, h2⟩ := hcond
      rw [if_pos h1, if_pos h2]
      have hA := mixedArray_Sq (L := L) s j k
      have hR : landingR L ℓ ∈ Sq (fineMap L) retWt (returnedLetters L) ℓ := by
        have := Sq_letter (f := fineMap L) (wt := retWt) (R := returnedLetters L)
          (⟨ℓ, by omega⟩ : ℕ+)
        simpa [returnedLetters, retWt] using this
      have hc := graded_mixedTwistMap (L := L) s (x q)
        (j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) - q)
      have hprod := Sq_mul hA (Sq_mul hR hc)
      refine ⟨fun h => ?_, fun h => ?_⟩
      · exfalso; unfold arrayWeight at hneg; omega
      · have e1 : (arrayWeight L ((j : ℤ) - k)).toNat + (ℓ + (j + L.M + τ - (ℓ + k) -
            ((L.M - a) + (L.M - b)) - q)) = (landingArea L + a + b - L.M + τ - q).toNat := by
          unfold arrayWeight at hneg ⊢; omega
        rwa [e1] at hprod
    · have hz : (if ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k then
          (if (L.M - a) + (L.M - b) ≤ j + L.M + τ - (ℓ + k) ∧
              q ≤ j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) then
            PowerSeries.coeff (j + L.M + τ - (ℓ + k) - ((L.M - a) + (L.M - b)) - q)
              (mixedTwistMap L s (x q)) else 0) else 0) = 0 := by
        by_cases h1 : ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k
        · rw [if_pos h1, if_neg (fun h2 => hcond ⟨h1, h2⟩)]
        · rw [if_neg h1]
      rw [hz, mul_zero, mul_zero]
      exact ⟨fun _ => rfl, fun _ => Sq_zero _⟩
  unfold t2Piece
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun ℓ hℓ => by
      rw [← mul_assoc, mul_assoc]; exact (hterm j k ℓ hℓ).1 h
  · refine Sq_sum _ _ fun j _ => Sq_sum _ _ fun k _ => ?_
    rw [Finset.mul_sum]
    exact Sq_sum _ _ fun ℓ hℓ => (hterm j k ℓ hℓ).2 h

theorem t2_decomp (s c τ : ℕ) (x : ℕ → CoordField (FineCoords L)) (N : ℕ)
    (hN : 2 * L.M + τ + 1 ≤ N) (Tv : ℕ → CoordField (LandingCoords L))
    (hT : ∀ n, Tv n = if c ≤ n then ∑ m ∈ Finset.range (n - c + 1),
      PowerSeries.coeff (n - c - m) (mixedTwistMap L s (x m)) else 0) :
    orientationSum (mixedArray L s) (landingR L) Tv L.M τ false
      = ∑ q ∈ Finset.range N, t2Piece L s c τ x q := by
  classical
  unfold orientationSum t2Piece
  refine Eq.trans ?_ (Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ =>
    Finset.sum_comm)).symm
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  have hk' := Finset.mem_range.mp hk
  rw [← Finset.mul_sum]
  congr 1
  refine Eq.trans ?_ Finset.sum_comm.symm
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ' := Finset.mem_Icc.mp hℓ
  rw [← Finset.mul_sum]
  congr 1
  by_cases h1 : ℓ + k ≤ j + L.M + τ ∧ L.M + τ ≤ ℓ + k
  · rw [if_pos ⟨h1.1, fun _ => h1.2, fun h => by simp at h⟩]
    simp only [if_pos h1]
    rw [hT]
    by_cases h2 : c ≤ j + L.M + τ - (ℓ + k)
    · simp only [h2, true_and, if_true]
      exact (sum_range_ite_le N (j + L.M + τ - (ℓ + k) - c) (fun q => PowerSeries.coeff
        (j + L.M + τ - (ℓ + k) - c - q) (mixedTwistMap L s (x q))) (by omega)).symm
    · simp only [h2, false_and, if_false, Finset.sum_const_zero]
  · rw [if_neg (fun h => h1 ⟨h.1, h.2.1 rfl⟩)]
    simp only [if_neg h1, Finset.sum_const_zero]

theorem sum_t2E_shift {B : Type*} [AddCommMonoid B] (N τ : ℕ) (hτ : τ ≤ 1) (hN : 1 ≤ N)
    (P : ℕ → B) :
    ∑ e ∈ Finset.range (N + 1 - τ), (if 1 ≤ e + τ then P (e + τ - 1) else 0)
      = ∑ q ∈ Finset.range N, P q := by
  interval_cases τ
  · simp only [Nat.sub_zero, add_zero]
    rw [Finset.sum_range_succ']
    simp
  · simp

set_option maxHeartbeats 6400000 in
/-- **The `q = 1` component of the second-derivative cutoff equation with the baseline kept.**
For any cutoffs `a, b ≤ M`, with `T₂` given through the substituted second variation `x`. -/
theorem e2_q1_identity_T2 (s a b τ τ₀ τ₁ : ℕ) (haM : a ≤ L.M) (hbM : b ≤ L.M) (hτ : τ ≤ 1)
    (hτ₀ : τ₀ ≤ 1) (hτ₁ : τ₁ ≤ 1) (Ff0 Ff1 x : ℕ → CoordField (FineCoords L))
    (Fv0 Fv1 : ℤ → CoordField (LandingCoords L)) (Tv : ℕ → CoordField (LandingCoords L))
    (hFv0 : ∀ n : ℤ, Fv0 n = if ((L.M - b : ℕ) : ℤ) ≤ n + τ₀ then
      ∑ m ∈ Finset.range ((n + τ₀).toNat - (L.M - b) + 1),
        PowerSeries.coeff ((n + τ₀).toNat - (L.M - b) - m) (mixedTwistMap L s (Ff0 m)) else 0)
    (hFv1 : ∀ n : ℤ, Fv1 n = if ((L.M - a : ℕ) : ℤ) ≤ n + τ₁ then
      ∑ m ∈ Finset.range ((n + τ₁).toNat - (L.M - a) + 1),
        PowerSeries.coeff ((n + τ₁).toNat - (L.M - a) - m) (mixedTwistMap L s (Ff1 m)) else 0)
    (hT : ∀ n, Tv n = if (L.M - a) + (L.M - b) ≤ n then
      ∑ m ∈ Finset.range (n - ((L.M - a) + (L.M - b)) + 1),
        PowerSeries.coeff (n - ((L.M - a) + (L.M - b)) - m) (mixedTwistMap L s (x m)) else 0)
    (hsum : respPart (mixedArray L s) (fun n : ℤ => -Fv0 n) L.M a +
      respPart (mixedArray L s) (fun n : ℤ => -Fv1 n) L.M b +
      orientationSum (mixedArray L s) (landingR L) Tv L.M τ false = 0) :
    (∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (Ff0 (τ₀ + 1))) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (Ff1 (τ₁ + 1))) else 0)))
      = t2Piece L s ((L.M - a) + (L.M - b)) τ x (τ + 1) := by
  classical
  set E := 2 * L.M + 3 with hE
  set c := (L.M - a) + (L.M - b) with hc
  have h0 := respPartE2_decomp s a (L.M - b) τ₀ hτ₀ Ff0 Fv0 hFv0 E (by omega)
  have h1 := respPartE2_decomp s b (L.M - a) τ₁ hτ₁ Ff1 Fv1 hFv1 E (by omega)
  have h2 := t2_decomp s c τ x (2 * L.M + 2 + τ) (by omega) Tv hT
  have h3 := sum_t2E_shift (2 * L.M + 2 + τ) τ hτ (by omega) (t2Piece L s c τ x)
  have e3 : 2 * L.M + 2 + τ + 1 - τ = E := by omega
  rw [e3] at h3
  rw [h0, h1, h2, ← h3] at hsum
  set X : ℕ → CoordField (LandingCoords L) := fun e => ∑ j ∈ Finset.Icc 1 L.M,
    ∑ k ∈ Finset.range L.M, mixedArray L s j k * (partE2 L s a (L.M - b) τ₀ Ff0 e j k
      + partE2 L s b (L.M - a) τ₁ Ff1 e j k) with hX
  set y : ℕ → CoordField (LandingCoords L) := fun e => -X e + (if 1 ≤ e + τ then
        t2Piece L s c τ x (e + τ - 1) else 0) with hy
  have hXs : ∑ e ∈ Finset.range E, X e =
      (∑ e ∈ Finset.range E, ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
          mixedArray L s j k * partE2 L s a (L.M - b) τ₀ Ff0 e j k)
      + ∑ e ∈ Finset.range E, ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
          mixedArray L s j k * partE2 L s b (L.M - a) τ₁ Ff1 e j k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hX, mul_add, Finset.sum_add_distrib]
  have hysum : ∑ e ∈ Finset.range E, y e = 0 := by
    have : ∑ e ∈ Finset.range E, y e = -∑ e ∈ Finset.range E, X e +
        ∑ e ∈ Finset.range E, (if 1 ≤ e + τ then t2Piece L s c τ x (e + τ - 1) else 0) := by
      simp only [hy, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    rw [this, hXs]
    linear_combination hsum
  have hK : ∀ e, landingArea L + a - ((L.M - b : ℕ) : ℤ) + 1 - e
      = landingArea L + b - ((L.M - a : ℕ) : ℤ) + 1 - e := fun e => by omega
  have hyz := Sq_family_eq_zero (wt := retWt) returnedLetters_independent
    (landingArea L + a + b + 1 - L.M).toNat E y ?_ ?_ hysum 2
    (Finset.mem_range.mpr (by omega))
  · simp only [hy] at hyz
    have e4 : 2 + τ - 1 = τ + 1 := by omega
    rw [if_pos (by omega), e4] at hyz
    have hXeq : X 2 = ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M, mixedArray L s j k *
      ((if a ≤ k ∧ 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (Ff0 (τ₀ + 1))) else 0)
      + (if b ≤ k ∧ 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 then
        PowerSeries.coeff (((j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1).toNat)
          (mixedTwistMap L s (Ff1 (τ₁ + 1))) else 0)) := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      congr 1
      unfold partE2
      have e0 : 2 + τ₀ - 1 = τ₀ + 1 := by omega
      have e1 : 2 + τ₁ - 1 = τ₁ + 1 := by omega
      rw [e0, e1]
      by_cases h0' : a ≤ k <;> by_cases h1' : b ≤ k <;>
        by_cases h2' : 0 ≤ (j : ℤ) + a - k - ((L.M - b : ℕ) : ℤ) - 2 + 1 <;>
        by_cases h3' : 0 ≤ (j : ℤ) + b - k - ((L.M - a : ℕ) : ℤ) - 2 + 1 <;>
        simp [h0', h1', h2', h3', (by omega : 1 ≤ 2 + τ₀), (by omega : 1 ≤ 2 + τ₁)]
    rw [← hXeq]
    linear_combination -hyz
  · intro q hqN hq
    by_cases hK0 : 0 ≤ landingArea L + a - ((L.M - b : ℕ) : ℤ) + 1 - q
    · have e1 : (landingArea L + a - ((L.M - b : ℕ) : ℤ) + 1 - q).toNat
          = (landingArea L + a + b + 1 - L.M).toNat - q := by omega
      have hXq : X q ∈ Sq (fineMap L) retWt (returnedLetters L)
          ((landingArea L + a + b + 1 - L.M).toNat - q) := by
        rw [← e1]
        refine Sq_sum _ _ fun j _ => Sq_sum _ _ fun k _ => ?_
        rw [mul_add]
        refine Sq_add ((partE2_weight s a (L.M - b) τ₀ Ff0 q j k).2 hK0) ?_
        have := (partE2_weight s b (L.M - a) τ₁ Ff1 q j k).2 (by rw [← hK]; exact hK0)
        rwa [← hK] at this
      have htq : (if 1 ≤ q + τ then t2Piece L s c τ x (q + τ - 1) else 0) ∈
          Sq (fineMap L) retWt (returnedLetters L)
            ((landingArea L + a + b + 1 - L.M).toNat - q) := by
        by_cases h1 : 1 ≤ q + τ
        · rw [if_pos h1]
          have := (t2Piece_weight s a b τ haM hbM x (q + τ - 1)).2 (by omega)
          have e2 : (landingArea L + a + b - L.M + τ - (q + τ - 1 : ℕ)).toNat
              = (landingArea L + a + b + 1 - L.M).toNat - q := by omega
          rwa [e2] at this
        · rw [if_neg h1]; exact Sq_zero _
      exact Sq_add (Sq_neg hXq) htq
    · have hXz : X q = 0 := by
        refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
        rw [mul_add, (partE2_weight s a (L.M - b) τ₀ Ff0 q j k).1 (by omega),
          (partE2_weight s b (L.M - a) τ₁ Ff1 q j k).1 (by rw [← hK]; omega), add_zero]
      have htz : (if 1 ≤ q + τ then t2Piece L s c τ x (q + τ - 1) else 0) = 0 := by
        by_cases h1 : 1 ≤ q + τ
        · rw [if_pos h1]
          exact (t2Piece_weight s a b τ haM hbM x (q + τ - 1)).1 (by omega)
        · rw [if_neg h1]
      simp only [hy, hXz, htz, neg_zero, add_zero]
      exact Sq_zero _
  · intro q hqN hq
    have hXz : X q = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_
      rw [mul_add, (partE2_weight s a (L.M - b) τ₀ Ff0 q j k).1 (by omega),
        (partE2_weight s b (L.M - a) τ₁ Ff1 q j k).1 (by rw [← hK]; omega), add_zero]
    have htz : (if 1 ≤ q + τ then t2Piece L s c τ x (q + τ - 1) else 0) = 0 := by
      by_cases h1 : 1 ≤ q + τ
      · rw [if_pos h1]
        exact (t2Piece_weight s a b τ haM hbM x (q + τ - 1)).1 (by omega)
      · rw [if_neg h1]
    simp only [hy, hXz, htz, neg_zero, add_zero]

end SkewRibbonRecognition.Comparison
