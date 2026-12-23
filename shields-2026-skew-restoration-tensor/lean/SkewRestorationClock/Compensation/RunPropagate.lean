/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/RunPropagate.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Compensation.RunRowTest
import SkewRestorationClock.Operators.HeadsStrictLower

/-!
# The last column propagates along a run

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`sec:compensation`, `lem:last-column`): "Put `y = X e_w ≠ 0`, `k = ord y`.  The missing corner
gives `1 ≤ k ≤ w`.  ... The coefficients of `a^l b^k` for `l < k` give `ord (D e_w) ≥ k`.  Take
`u = e_{w-k} - ρ(e_{w-k}) e_w`.  Then `u y = y_k e_w` and `U_u e_w = 0`.  Subtract `eq:real-self`
from `eq:outgoing` and apply to `e_w`.  This gives `2 y_k π (X_{i+1} - X_i) e_w = 0`."

With `y = X e_w` of order `k` and the kernel identity for `y`, `D e_w` has order at least `k`
(`D_last_order`), the driver `u = z^{w-k} - κ z^w` satisfies `U_u e_w = 0` (`U_last_zero`) and
`M_u y = y_k e_w` (`mulMat_driver_apply`).  The difference of the outgoing and the self identity
at an unreturned index then transports the last column to the receiver modulo constants
(`run_step`), and the zero corner at an unreturned receiver, or the vanishing of a stop, closes the
induction along the run (`run_propagate`).

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- `v` is a constant, i.e. `π v = 0` for the projection `π : R → R / K e`. -/
def ModConst (w : ℕ) (v : Fin (w + 1) → K) : Prop := ∃ c : K, v = c • e0 w

theorem mulMat_ofVec_low {y : Fin (w + 1) → K} {k : ℕ}
    (hy : ∀ t : Fin (w + 1), (t : ℕ) < k → y t = 0) (b : Fin (w + 1) → K) (j : Fin (w + 1))
    (hj : (j : ℕ) < k) : (mulMat w (ofVec w y) *ᵥ b) j = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [mulMat_ofVec_entry]
  by_cases h : (t : ℕ) ≤ j
  · rw [dif_pos h, hy _ (by show (j : ℕ) - t < k; omega), zero_mul]
  · rw [dif_neg h, zero_mul]

/-- **`ord (D e_w) ≥ k`.**  If `y = X e_w` has order `k` and the kernel identity holds for `y`, the
first `k` coordinates of `D e_w` vanish. -/
theorem D_last_order [CharZero K] {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (y : Fin (w + 1) → K) (hyX : X *ᵥ lastVec w = y)
    (k : ℕ) (hkw : k ≤ w) (hyk : y ⟨k, by omega⟩ ≠ 0)
    (hy : ∀ j : Fin (w + 1), (j : ℕ) < k → y j = 0)
    (hker : ∀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w y) *ᵥ v) - mulMat w (ofVec w y) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (X *ᵥ (mulMat w (ofVec w y) *ᵥ v)))) :
    ∀ j : Fin (w + 1), (j : ℕ) < k → (S.D *ᵥ lastVec w) j = 0 := by
  intro j hj
  have hv := hker (Pi.single (⟨w - k, by omega⟩ : Fin (w + 1)) 1)
  rw [mulMat_ofVec_single_eq hkw hy, Matrix.mulVec_smul, Matrix.mulVec_smul, hyX] at hv
  have h1 := congrFun hv j
  have h2 : (mulMat w (ofVec w y) *ᵥ (S.D *ᵥ Pi.single (⟨w - k, by omega⟩ : Fin (w + 1)) 1)) j
      = 0 := mulMat_ofVec_low hy _ j hj
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, h2, hy j hj, mul_zero,
    neg_zero, sub_zero] at h1
  exact (mul_eq_zero.mp h1).resolve_left hyk

/-- `M_{z^v}` shifts a vector down by `v`. -/
theorem mulMat_X_pow_mulVec (v : ℕ) (b : Fin (w + 1) → K) (i : Fin (w + 1)) :
    (mulMat w ((X : K⟦X⟧) ^ v) *ᵥ b) i = if h : v ≤ (i : ℕ) then b ⟨(i : ℕ) - v, by omega⟩ else 0 := by
  simp only [Matrix.mulVec, dotProduct]
  by_cases h : v ≤ (i : ℕ)
  · rw [dif_pos h, Finset.sum_eq_single (⟨(i : ℕ) - v, by omega⟩ : Fin (w + 1))]
    · simp [mulMat_apply, coeff_X_pow]
      intro h2
      omega
    · intro c _ hc
      rw [mulMat_apply]
      by_cases hca : (c : ℕ) ≤ i
      · have : (i : ℕ) - c ≠ v := fun e => hc (Fin.ext (by simp; omega))
        simp [hca, coeff_X_pow, this]
      · simp [hca]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mulMat_apply]
    by_cases hca : (c : ℕ) ≤ i
    · have : (i : ℕ) - c ≠ v := fun e => h (by omega)
      simp [hca, coeff_X_pow, this]
    · simp [hca]

/-- A vector supported at the last coordinate with `ρ v = 0` is zero. -/
theorem eq_zero_of_single_of_rho {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (v : Fin (w + 1) → K)
    (hv : ∀ i : Fin (w + 1), i ≠ Fin.last w → v i = 0) (hρ : rhoRow w W ⬝ᵥ v = 0) : v = 0 := by
  have h1 : rhoRow w W ⬝ᵥ v = coeff 0 W * v (Fin.last w) := by
    simp only [dotProduct]
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp [rhoRow]
    · intro b _ hb; rw [hv b hb, mul_zero]
    · simp
  rw [h1] at hρ
  have hW' : coeff 0 W ≠ 0 := by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hl : v (Fin.last w) = 0 := (mul_eq_zero.mp hρ).resolve_left hW'
  funext i
  by_cases hi : i = Fin.last w
  · rw [hi]; exact hl
  · exact hv i hi

/-- **`U_u e_w = 0`** for the driver `u = z^{w-k} - κ z^w` when `ord (D e_w) ≥ k ≥ 1`. -/
theorem U_last_zero {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (k : ℕ) (hD : ∀ j : Fin (w + 1), (j : ℕ) < k → (S.D *ᵥ lastVec w) j = 0) (κ : K) :
    S.U (driverU (w := w) (w - k) κ) *ᵥ lastVec w = 0 := by
  have hρ := rho_U_zero hW S (driverU (w := w) (w - k) κ) (lastVec w)
  refine eq_zero_of_single_of_rho hW _ (fun i hi => ?_) hρ
  have hiw : (i : ℕ) < w := by
    have h1 : (i : ℕ) ≠ w := fun e => hi (Fin.ext (by simpa using e))
    have h2 := i.2
    omega
  rw [HeadSplit.U, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply]
  have t1 : (mulMat w (driverU (w := w) (w - k) κ) *ᵥ (S.D *ᵥ lastVec w)) i = 0 := by
    unfold driverU
    rw [mulMat_sub, mulMat_smul, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
      Pi.smul_apply, mulMat_X_pow_mulVec, mulMat_X_pow_mulVec,
      dif_neg (by omega : ¬ (w ≤ (i : ℕ)))]
    by_cases hc : w - k ≤ (i : ℕ)
    · rw [dif_pos hc, hD _ (by show (i : ℕ) - (w - k) < k; omega)]
      simp
    · rw [dif_neg hc]; simp
  have t2 : (mulMat w (act S.D (driverU (w := w) (w - k) κ)) *ᵥ lastVec w) i = 0 := by
    rw [lastVec, mulVec_single_apply, mulMat_apply, if_neg (by rw [Fin.val_last]; omega)]
  rw [t1, t2, add_zero]

/-- **`M_u y = y_k e_w`** for the driver `u = z^{w-k} - κ z^w` and `y` of order `k ≥ 1`. -/
theorem mulMat_driver_apply (k : ℕ) (hk1 : 1 ≤ k) (hkw : k ≤ w) (y : Fin (w + 1) → K)
    (hy0 : y 0 = 0) (hy : ∀ j : Fin (w + 1), (j : ℕ) < k → y j = 0) (κ : K) :
    mulMat w (driverU (w := w) (w - k) κ) *ᵥ y = y ⟨k, by omega⟩ • lastVec w := by
  funext i
  unfold driverU
  rw [mulMat_sub, mulMat_smul, Matrix.sub_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulMat_X_pow_mulVec, lastVec]
  by_cases hiw : (i : ℕ) = w
  · have hik : i = Fin.last w := Fin.ext hiw
    have hc1 : w - k ≤ (i : ℕ) := by omega
    have hc2 : w ≤ (i : ℕ) := by omega
    have e1 : (⟨(i : ℕ) - (w - k), by omega⟩ : Fin (w + 1)) = ⟨k, by omega⟩ :=
      Fin.ext (by show (i : ℕ) - (w - k) = k; omega)
    have e2 : (⟨(i : ℕ) - w, by omega⟩ : Fin (w + 1)) = 0 :=
      Fin.ext (by show (i : ℕ) - w = 0; omega)
    have hs : (Pi.single (Fin.last w) (1 : K) : Fin (w + 1) → K) i = 1 := by
      rw [hik, Pi.single_eq_same]
    rw [dif_pos hc1, dif_pos hc2, e1, e2, hy0, hs]
    ring
  · have hne : i ≠ Fin.last w := fun e => hiw (by simpa using congrArg Fin.val e)
    have hlt : (i : ℕ) < w := by have := i.2; omega
    rw [Pi.single_eq_of_ne hne, dif_neg (by omega : ¬ (w ≤ (i : ℕ)))]
    by_cases hc : w - k ≤ (i : ℕ)
    · rw [dif_pos hc, hy _ (by show (i : ℕ) - (w - k) < k; omega)]
      ring
    · rw [dif_neg hc]
      ring

/-- The hypotheses on a run of `m` unreturned pairs at the indices `i, …, i + m - 1`, followed by
a native or covered stop at the index `i + m`: each deviation has zero corner, satisfies the exact
self identity `eq:real-self`, and the outgoing identity `eq:outgoing` holds on the retained input
column `e_w` for the inputs `f_{1,u}`, `u ∈ R_0`, modulo constants in the receiver's output; the
deviation of the stop is zero on the tested rows. -/
structure RunData {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M)
    (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i m : ℕ) : Prop where
  corner_zero : ∀ l, i ≤ l → l < i + m → corner (Xs l) = 0
  self_id : ∀ l, i ≤ l → l < i + m → ∀ u : K⟦X⟧,
    Xs l * S.U u + S.V u * Xs l + (2 : K) • (Xs l * mulMat w u * Xs l) = 0
  outgoing : ∀ l, i ≤ l → l < i + m → ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
    ModConst w ((Xs (l + 1) * S.U u + S.V u * Xs l +
      (2 : K) • (Xs (l + 1) * mulMat w u * Xs l)) *ᵥ lastVec w)
  stop : Xs (i + m) = 0

/-- **One step of the run.**  With `X e_w = y` of order `k`, `ord (D e_w) ≥ k`, the self identity at
`X` and the outgoing identity to `X'`, the receiver has the same last column modulo constants. -/
theorem run_step [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (X X' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (y : Fin (w + 1) → K)
    (k : ℕ) (hk1 : 1 ≤ k) (hkw : k ≤ w) (hyk : y ⟨k, by omega⟩ ≠ 0)
    (hy : ∀ j : Fin (w + 1), (j : ℕ) < k → y j = 0) (hy0 : y 0 = 0)
    (hD : ∀ j : Fin (w + 1), (j : ℕ) < k → (S.D *ᵥ lastVec w) j = 0)
    (hXe : X *ᵥ lastVec w = y)
    (hself : ∀ u : K⟦X⟧, X * S.U u + S.V u * X + (2 : K) • (X * mulMat w u * X) = 0)
    (hout : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      ModConst w ((X' * S.U u + S.V u * X + (2 : K) • (X' * mulMat w u * X)) *ᵥ lastVec w)) :
    ModConst w (X' *ᵥ lastVec w - y) := by
  have hu0 := rho_driverU hW (w - k) (by omega : w - k ≤ w)
  obtain ⟨c, hc⟩ := hout _ hu0
  have hU := U_last_zero hW S k hD (coeff (w - (w - k)) W / constantCoeff W)
  have hMy := mulMat_driver_apply k hk1 hkw y hy0 hy (coeff (w - (w - k)) W / constantCoeff W)
  have h1 := congrArg (fun N => N *ᵥ lastVec w)
    (hself (driverU (w := w) (w - k) (coeff (w - (w - k)) W / constantCoeff W)))
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hU, Matrix.mulVec_zero,
    hXe, hMy, Matrix.mulVec_smul, Matrix.zero_mulVec, zero_add] at h1 hc
  have h2 : (2 : K) * y ⟨k, by omega⟩ ≠ 0 := mul_ne_zero two_ne_zero hyk
  have key : ((2 : K) * y ⟨k, by omega⟩) • (X' *ᵥ lastVec w - y) = c • e0 w := by
    rw [smul_sub, mul_smul, mul_smul]
    calc (2 : K) • y ⟨k, by omega⟩ • (X' *ᵥ lastVec w) - (2 : K) • y ⟨k, by omega⟩ • y
        = (S.V (driverU (w := w) (w - k) (coeff (w - (w - k)) W / constantCoeff W)) *ᵥ y +
            (2 : K) • y ⟨k, by omega⟩ • (X' *ᵥ lastVec w)) -
          (S.V (driverU (w := w) (w - k) (coeff (w - (w - k)) W / constantCoeff W)) *ᵥ y +
            (2 : K) • y ⟨k, by omega⟩ • y) := by abel
      _ = c • e0 w := by rw [hc, h1, sub_zero]
  refine ⟨c / ((2 : K) * y ⟨k, by omega⟩), ?_⟩
  calc X' *ᵥ lastVec w - y
      = ((2 : K) * y ⟨k, by omega⟩)⁻¹ • (((2 : K) * y ⟨k, by omega⟩) • (X' *ᵥ lastVec w - y)) := by
        rw [smul_smul, inv_mul_cancel₀ h2, one_smul]
    _ = ((2 : K) * y ⟨k, by omega⟩)⁻¹ • (c • e0 w) := by rw [key]
    _ = (c / ((2 : K) * y ⟨k, by omega⟩)) • e0 w := by rw [smul_smul, div_eq_inv_mul]

/-- **The last column cannot reach the stop.**  A run of `m ≥ 1` unreturned pairs with
`X_i e_w ≠ 0` and the kernel identity for `y = X_i e_w` is impossible. -/
theorem run_propagate [CharZero K] {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0)
    (S : HeadSplit w W M) (Xs : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K) (i m : ℕ) (hm : 1 ≤ m)
    (R : RunData S Xs i m)
    (hker : ∀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w (Xs i *ᵥ lastVec w)) *ᵥ v) -
          mulMat w (ofVec w (Xs i *ᵥ lastVec w)) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (Xs i *ᵥ (mulMat w (ofVec w (Xs i *ᵥ lastVec w)) *ᵥ v))))
    (hlast : Xs i *ᵥ lastVec w ≠ 0) : False := by
  obtain ⟨y, hyX⟩ : ∃ y : Fin (w + 1) → K, y = Xs i *ᵥ lastVec w := ⟨_, rfl⟩
  have hcorner : ∀ l, i ≤ l → l < i + m → (Xs l *ᵥ lastVec w) 0 = 0 := by
    intro l h1 h2
    rw [lastVec, mulVec_single_apply]
    exact R.corner_zero l h1 h2
  have hy0 : y 0 = 0 := by
    rw [hyX]; exact hcorner i le_rfl (by omega)
  obtain ⟨k, hyk, hmin⟩ := exists_first_nonzero y (by rw [hyX]; exact hlast)
  have hk1 : 1 ≤ (k : ℕ) := by
    by_contra hk
    have hk0 : k = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
    exact hyk (by rw [hk0]; exact hy0)
  have hkw : (k : ℕ) ≤ w := Nat.lt_succ_iff.mp k.2
  have hkk : (⟨(k : ℕ), by omega⟩ : Fin (w + 1)) = k := Fin.ext rfl
  have hyk' : y ⟨(k : ℕ), by omega⟩ ≠ 0 := by rw [hkk]; exact hyk
  have hker' : ∀ v : Fin (w + 1) → K,
      S.D *ᵥ (mulMat w (ofVec w y) *ᵥ v) - mulMat w (ofVec w y) *ᵥ (S.D *ᵥ v) =
        -((2 : K) • (Xs i *ᵥ (mulMat w (ofVec w y) *ᵥ v))) := by
    intro v; rw [hyX]; exact hker v
  have hD := D_last_order S (Xs i) y hyX.symm (k : ℕ) hkw hyk' hmin hker'
  have hstep : ∀ n, n < m → Xs (i + n) *ᵥ lastVec w = y →
      ModConst w (Xs (i + n + 1) *ᵥ lastVec w - y) := fun n hn hXe =>
    run_step hW S (Xs (i + n)) (Xs (i + n + 1)) y (k : ℕ) hk1 hkw hyk' hmin hy0 hD hXe
      (R.self_id (i + n) (by omega) (by omega)) (R.outgoing (i + n) (by omega) (by omega))
  have hall : ∀ n, n < m → Xs (i + n) *ᵥ lastVec w = y := by
    intro n
    induction n with
    | zero => intro _; simpa using hyX.symm
    | succ n ih =>
      intro hn
      obtain ⟨c, hc⟩ := hstep n (by omega) (ih (by omega))
      have h0 := congrFun hc 0
      have hz : (Xs (i + n + 1) *ᵥ lastVec w) 0 = 0 := hcorner _ (by omega) (by omega)
      simp only [Pi.sub_apply, Pi.smul_apply, hz, hy0, e0, smul_eq_mul, Pi.single_eq_same,
        mul_one, sub_zero] at h0
      have hc0 : c = 0 := h0.symm
      rw [hc0, zero_smul] at hc
      rw [show i + (n + 1) = i + n + 1 by omega]
      exact sub_eq_zero.mp hc
  obtain ⟨c, hc⟩ := hstep (m - 1) (by omega) (hall (m - 1) (by omega))
  rw [show i + (m - 1) + 1 = i + m by omega, R.stop] at hc
  have h0 := congrFun hc 0
  simp only [Matrix.zero_mulVec, Pi.sub_apply, Pi.zero_apply, Pi.smul_apply, hy0, e0, smul_eq_mul,
    Pi.single_eq_same, mul_one, sub_zero] at h0
  have hc0 : c = 0 := h0.symm
  rw [hc0, zero_smul] at hc
  have hy : y = 0 := by simpa using hc
  exact hlast (by rw [← hyX]; exact hy)

end SkewRestorationClock.Compensation
