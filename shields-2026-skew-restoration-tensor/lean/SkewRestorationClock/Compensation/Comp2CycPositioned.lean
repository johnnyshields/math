/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2CycPositioned.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CyclicMotionJ

/-!
# `eq:positioned`: the positioned strip agrees with the strip on the private rows

Let `P = cycProj L H û` and `Q = cycProj L' H û'` be two cyclic strip projections for the same
series `H`, with `û' = G û`, `G` a unit series with no coefficient at a private degree `n ≤ b`
(`g ∤ n`).  For a derivation `D` of the letters with `D H = H f` through degree `J p - 1`, the two
logarithmic-derivative formulas give `G⁻¹ ∂G = (P - Q) f` modulo `t^J`; the left side has no private
coefficient through `b` (`D 0 = 0`, products and inverses of such series keep the property), so
`P f` and `Q f` have the same coefficients at the private degrees `n ≤ b`, `n < J p`
(`positioned_identification`).  This is `eq:positioned` once `Q_r` is the strip of the positioned
union.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewRestorationClock.Domino SkewRestorationClock.Operators PowerSeries Matrix

section Private

variable {K : Type*} [Field K]

/-- No coefficient at a private degree `n ≤ b`. -/
def PrivFree (g b : ℕ) (F : K⟦X⟧) : Prop := ∀ n, n ≤ b → ¬ g ∣ n → coeff n F = 0

theorem PrivFree.mul {g b : ℕ} {F G : K⟦X⟧} (hF : PrivFree g b F) (hG : PrivFree g b G) :
    PrivFree g b (F * G) := by
  intro n hn hng
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  by_cases h1 : g ∣ x.1
  · have h2 : ¬ g ∣ x.2 := fun h2 => hng (by rw [← hx']; exact dvd_add h1 h2)
    rw [hG x.2 (by omega) h2, mul_zero]
  · rw [hF x.1 (by omega) h1, zero_mul]

theorem PrivFree.serD {g b : ℕ} {F : K⟦X⟧} (D : Derivation ℤ K K) (hF : PrivFree g b F) :
    PrivFree g b (serD D F) := by
  intro n hn hng
  rw [coeff_serD, hF n hn hng, map_zero]

theorem PrivFree.inv {g b : ℕ} {G : K⟦X⟧} (hG0 : constantCoeff G ≠ 0) (hG : PrivFree g b G) :
    PrivFree g b G⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hng
    have hn0 : n ≠ 0 := fun h => hng (h ▸ dvd_zero g)
    have h1 : coeff n (G⁻¹ * G) = 0 := by
      rw [PowerSeries.inv_mul_cancel G hG0, coeff_one, if_neg hn0]
    rw [coeff_mul, ← Finset.add_sum_erase _ _ (show (n, 0) ∈ Finset.HasAntidiagonal.antidiagonal n by simp)] at h1
    have h2 : ∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (n, 0), coeff x.1 G⁻¹ * coeff x.2 G = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      simp only [Finset.mem_erase, Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases h3 : g ∣ x.2
      · have h4 : ¬ g ∣ x.1 := fun h4 => hng (by rw [← hx.2]; exact dvd_add h4 h3)
        rw [ih x.1 (by
          have : x.2 ≠ 0 := fun h => hx.1 (Prod.ext (by omega) h)
          omega) (by omega) h4, zero_mul]
      · rw [hG x.2 (by omega) h3, mul_zero]
    rw [h2, add_zero] at h1
    rw [coeff_zero_eq_constantCoeff_apply] at h1
    exact (mul_eq_zero.mp h1).resolve_right hG0

end Private

section Positioned

variable {K : Type*} [Field K] {p : ℕ}

/-- **`eq:positioned`.**  See the module header. -/
theorem positioned_identification (hp : 0 < p) (J : ℕ) (D : Derivation ℤ K K)
    {L L' : Matrix (Fin p) (Fin p) K⟦X⟧} {H û û' f G : K⟦X⟧}
    (hsig : IsCycSignal L H û) (hsig' : IsCycSignal L' H û')
    (hvar : ∀ n, n < J * p → coeff n (serD D H) = coeff n (H * f))
    (hû : constantCoeff û ≠ 0) (hG0 : constantCoeff G ≠ 0) (hG : û' = G * û) (g b : ℕ) (hGp : PrivFree g b G)
    (n : ℕ) (hn : n ≤ b) (hnJ : n < J * p) (hng : ¬ g ∣ n) :
    coeff n (cycApply (cycProj L H û) f) = coeff n (cycApply (cycProj L' H û') f) := by
  obtain ⟨ρ, hρ, h1⟩ := cyc_partial_log_mod D J hvar hsig
  obtain ⟨ρ', hρ', h2⟩ := cyc_partial_log_mod D J hvar hsig'
  have hûinv : û * û⁻¹ = 1 := PowerSeries.mul_inv_cancel û hû
  have hGinv : G * G⁻¹ = 1 := PowerSeries.mul_inv_cancel G hG0
  have hid : serD D û' * û'⁻¹ = serD D G * G⁻¹ + serD D û * û⁻¹ := by
    rw [hG, serD_mul, PowerSeries.mul_inv_rev]
    linear_combination (serD D G * G⁻¹) * hûinv + (serD D û * û⁻¹) * hGinv
  have h3 : phaseVec p (serD D G * G⁻¹) =
      phaseVec p (serD D û' * û'⁻¹) - phaseVec p (serD D û * û⁻¹) := by
    rw [hid, phaseVec_add]; abel
  have hpf : PrivFree g b (serD D G * G⁻¹) :=
    (hGp.serD D).mul (hGp.inv hG0)
  set k : Fin p := ⟨n % p, Nat.mod_lt _ hp⟩ with hk
  have hm : n / p < J := by
    rw [Nat.div_lt_iff_lt_mul hp]; exact hnJ
  have e0 := congrFun h3 k
  have e1 := congrFun h1 k
  have e2 := congrFun h2 k
  rw [Pi.sub_apply, e2, e1] at e0
  have hcoef : ∀ F : K⟦X⟧, coeff n F = coeff (n / p) (phase p F (n % p)) := fun F => by
    rw [coeff_phase, Nat.div_add_mod' n p]
  have hL : coeff (n / p) (phaseVec p (serD D G * G⁻¹) k) = 0 := by
    show coeff (n / p) (phase p (serD D G * G⁻¹) (n % p)) = 0
    rw [← hcoef]; exact hpf n hn hng
  have hr : ∀ r : Fin p → K⟦X⟧, (∀ i, (X : K⟦X⟧) ^ J ∣ r i) → coeff (n / p) (r k) = 0 := by
    intro r hr'
    exact (PowerSeries.X_pow_dvd_iff.mp (hr' k)) _ hm
  have key := congrArg (coeff (n / p)) e0
  rw [hL] at key
  simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, map_sub, map_add, map_neg,
    hr ρ hρ, hr ρ' hρ', add_zero] at key
  have ePf : coeff n (cycApply (cycProj L H û) f) =
      coeff (n / p) ((cycProj L H û *ᵥ phaseVec p f) k) := by
    rw [hcoef, ← congrFun (phaseVec_cycApply (cycProj L H û) f) k]
    rfl
  have eQf : coeff n (cycApply (cycProj L' H û') f) =
      coeff (n / p) ((cycProj L' H û' *ᵥ phaseVec p f) k) := by
    rw [hcoef, ← congrFun (phaseVec_cycApply (cycProj L' H û') f) k]
    rfl
  rw [ePf, eQf]
  linear_combination -key

end Positioned

end SkewRestorationClock.Compensation
