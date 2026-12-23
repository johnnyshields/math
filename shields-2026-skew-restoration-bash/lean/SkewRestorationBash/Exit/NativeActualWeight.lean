/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeActualNative

/-!
# The actual native coefficients are weighted homogeneous polynomials in `Γ`

For the actual coefficients `v_j` of `V = (1 - C^M) U` of a parent with native labels, there is an
integral polynomial `P_j` in `Γ_1, …, Γ_j`, weighted homogeneous of weight `j` when `Γ_i` has weight
`i`, with `v_j = P_j(Γ_1, …, Γ_j)` where `Γ = (1 - C^M)⁻¹ (C^Φ - C^M)` is the series of the end
(`actual_native_weight`).

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response SkewAreaInduction PeriodBand BandUnion PowerSeries MvPolynomial

/-- The generic native polynomials `P_0 = 1`, `P_j = ε_j ∑_{i<j} Γ_{j-i} P_i`. -/
noncomputable def genV (ε : ℕ → ℤ) : ℕ → MvPolynomial ℕ+ ℤ
  | 0 => 1
  | (j + 1) => MvPolynomial.C (ε (j + 1)) * ∑ i : Fin (j + 1), gen (j + 1 - i) * genV ε i
decreasing_by exact i.isLt

theorem genV_succ (ε : ℕ → ℤ) (j : ℕ) :
    genV ε (j + 1) = MvPolynomial.C (ε (j + 1)) *
      ∑ i ∈ Finset.range (j + 1), gen (j + 1 - i) * genV ε i := by
  rw [genV]
  congr 1
  exact (Finset.sum_range (fun i => gen (j + 1 - i) * genV ε i)).symm

theorem genV_weight (ε : ℕ → ℤ) (j : ℕ) :
    IsWeightedHomogeneous (fun i : ℕ+ => (i : ℕ)) (genV ε j) j :=
  native_weight ε (genV ε) (by simp [genV]) (fun j hj => by
    obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact genV_succ ε j') j

theorem aeval_gen (G : PowerSeries LamK) {m : ℕ} (hm : 0 < m) :
    MvPolynomial.aeval (fun n : ℕ+ => coeff (n : ℕ) G) (gen m) = coeff m G := by
  unfold gen
  rw [dif_pos hm]
  exact MvPolynomial.aeval_X (fun n : ℕ+ => coeff (n : ℕ) G) (⟨m, hm⟩ : ℕ+)

/-- A sequence obeying the recurrence below `k` is the value of the generic polynomials. -/
theorem eval_genV (G : PowerSeries LamK) (ε : ℕ → ℤ) (v : ℕ → LamK) (k : ℕ) (h0 : v 0 = 1)
    (hrec : ∀ j, 1 ≤ j → j < k →
      v j = (ε j : LamK) * ∑ i ∈ Finset.range j, coeff (j - i) G * v i) :
    ∀ j, j < k → v j = MvPolynomial.aeval (fun n : ℕ+ => coeff (n : ℕ) G) (genV ε j) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp [genV, h0]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      rw [hrec (j' + 1) (by omega) hj, genV_succ, map_mul, map_sum]
      congr 1
      · simp
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := Finset.mem_range.mp hi
        rw [map_mul, aeval_gen G (by omega), ih i (by omega) (by omega)]

/-- **The actual native coefficients are the values of the weighted homogeneous polynomials**
`P_j(Γ_1, …, Γ_j)` (`a7kernels:recurrence`, weight clause). -/
theorem actual_native_weight {p k : ℕ} (hp : 0 < p) {H : Diagram} (hD : IsConnectedSkew H)
    (hadm : BandsAdmitted p H k) (hk : 0 < k) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1)
    (labΦ labM : Band) (w : ℕ → Bool)
    (hnat : ∀ j, 1 ≤ j → j < k → labelOf p H j = if w j then labΦ else labM) :
    ∀ j, j < k →
      coeff j ((1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) * actualGrid p H) =
        MvPolynomial.aeval
          (fun n : ℕ+ => coeff (n : ℕ) (PowerSeries.inv
            (1 - kernSeries p iotaLetters (actualBase hp hadm hk) labM) *
            (kernSeries p iotaLetters (actualBase hp hadm hk) labΦ -
              kernSeries p iotaLetters (actualBase hp hadm hk) labM)))
          (genV (fun j => if w j then 1 else 0) j) := by
  obtain ⟨h0, hrec⟩ := actual_native_recurrence hp hD hadm hk hN hkN labΦ labM w hnat
  refine eval_genV _ _ _ k h0 (fun j hj1 hjk => ?_)
  rw [hrec j hj1 hjk]
  congr 1
  split_ifs <;> simp

end Recurrence

end SkewRestorationBash
