/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/HeadsStrictLower.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.HeadsAssemble
import SkewRestorationClock.Operators.HeadsNeighborsAssemble

/-!
# The deviations are strictly lower triangular

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `prop:spanning`): "If any deviation has a nonnegative upper displacement, take the
largest `v`, necessarily `< w`, and choose `u = e_v - ρ(e_v) e_w`.  The matrices `T ΔX` are lower
triangular with the disputed diagonal unchanged.  Their total quadratic trace is a sum of squares
with two zero end values.  Hence the diagonal is zero throughout, a contradiction."

`spanning_strict_lower` takes the identities of `prop_spanning_assembled` for every `u ∈ R_0`
(`eq:self`, `eq:transverse`, the vanishing of the signed terms of `lem:neighbors`, the first edge and
the reflection) and concludes that every `X_i`, `i ≤ M`, has no entry on or above the diagonal.  The
input is `W(0) ≠ 0`; the driver is `u = z^v - (ρ(z^v) / W(0)) z^w`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

/-- `M_{z^v} Y` shifts the rows down by `v`. -/
theorem shift_mul_apply (v : ℕ) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (a b : Fin (w + 1)) :
    (mulMat w ((X : K⟦X⟧) ^ v) * Y) a b = if h : v ≤ (a : ℕ) then Y ⟨(a : ℕ) - v, by omega⟩ b else 0 := by
  rw [Matrix.mul_apply]
  by_cases h : v ≤ (a : ℕ)
  · rw [dif_pos h, Finset.sum_eq_single (⟨(a : ℕ) - v, by omega⟩ : Fin (w + 1))]
    · simp [mulMat_apply, coeff_X_pow]
      intro h2
      omega
    · intro c _ hc
      rw [mulMat_apply]
      by_cases hca : (c : ℕ) ≤ a
      · have : (a : ℕ) - c ≠ v := fun e => hc (Fin.ext (by simp; omega))
        simp [hca, coeff_X_pow, this]
      · simp [hca]
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [mulMat_apply]
    by_cases hca : (c : ℕ) ≤ a
    · have : (a : ℕ) - c ≠ v := fun e => h (by omega)
      simp [hca, coeff_X_pow, this]
    · simp [hca]

/-- The driver `u = z^v - κ z^w`. -/
noncomputable def driverU (v : ℕ) (κ : K) : K⟦X⟧ := (X : K⟦X⟧) ^ v - κ • (X : K⟦X⟧) ^ w

theorem driverU_mul_apply (v : ℕ) (κ : K) (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (a b : Fin (w + 1)) :
    (mulMat w (driverU (w := w) v κ) * Y) a b =
      (if h : v ≤ (a : ℕ) then Y ⟨(a : ℕ) - v, by omega⟩ b else 0) -
        κ * (if h : w ≤ (a : ℕ) then Y ⟨(a : ℕ) - w, by omega⟩ b else 0) := by
  unfold driverU
  rw [mulMat_sub, mulMat_smul, Matrix.sub_mul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, shift_mul_apply, shift_mul_apply, smul_eq_mul]

theorem rho_driverU {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (v : ℕ) (hv : v ≤ w) :
    rhoRow w W ⬝ᵥ coeffVec w (driverU (w := w) v (coeff (w - v) W / constantCoeff W)) = 0 := by
  unfold driverU
  simp only [rhoRow, coeffVec, dotProduct, map_sub, map_smul, coeff_X_pow, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib]
  have e1 : ∑ x : Fin (w + 1), coeff (w - (x : ℕ)) W * (if (x : ℕ) = v then (1 : K) else 0) =
      coeff (w - v) W := by
    rw [Finset.sum_eq_single (⟨v, by omega⟩ : Fin (w + 1))]
    · simp
    · intro b _ hb
      have : (b : ℕ) ≠ v := fun e => hb (Fin.ext (by simpa using e))
      simp [this]
    · simp
  have e2 : ∑ x : Fin (w + 1), coeff (w - (x : ℕ)) W *
      (coeff (w - v) W / constantCoeff W * (if (x : ℕ) = w then (1 : K) else 0)) =
      coeff (w - v) W / constantCoeff W * constantCoeff W := by
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp [mul_comm]
    · intro b _ hb
      have : (b : ℕ) ≠ w := fun e => hb (Fin.ext (by simpa using e))
      simp [this]
    · simp
  rw [e1, e2, div_mul_cancel₀ _ hW, sub_self]

/-- The conclusion of `eq:self` at the index `i`. -/
def SelfId {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (u : K⟦X⟧) (i : ℕ) : Prop :=
  ∃ c : K, S.X i * S.U u + S.V u * S.X i + (2 : K) • (S.X i * mulMat w u * S.X i) = c • E0 w W

/-- **`prop:spanning`: no deviation has an entry on or above the diagonal.** -/
theorem spanning_strict_lower [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (h0 : S.X 0 = 0) (hM : S.X M = 0)
    (hrefl : 1 ≤ M → S.X (M - 1) = -adj (gram w W) (S.X 1))
    (hselfAll : ∀ x : K⟦X⟧, SelfId S x 1)
    (hself : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ i, 1 ≤ i → i < M → SelfId S u i)
    (htrans : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
      Transverse S u j 1 (j + 1))
    (hnb : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
      S.delta (j + 1) * (bVal S u j + bVal S u 1) +
        S.delta j * (bVal S u (j + 1) - bVal S u 1) = 0) :
    ∀ i, i ≤ M → ∀ a b : Fin (w + 1), a ≤ b → S.X i a b = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨i0, hi0, a0, b0, hab0, hne0⟩ := hcon
  -- the entry of largest displacement
  let T : Finset (Fin (M + 1) × Fin (w + 1) × Fin (w + 1)) :=
    Finset.univ.filter fun p => p.2.1 ≤ p.2.2 ∧ S.X p.1 p.2.1 p.2.2 ≠ 0
  have hT : T.Nonempty := ⟨(⟨i0, by omega⟩, a0, b0), by simp [T, hab0, hne0]⟩
  obtain ⟨p, hpT, hpmax⟩ := Finset.exists_max_image T (fun p => (p.2.2 : ℕ) - p.2.1) hT
  simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hpT
  obtain ⟨i1, a1, b1⟩ := p
  obtain ⟨hab1, hne1⟩ := hpT
  simp only at hab1 hne1
  set v : ℕ := (b1 : ℕ) - a1 with hv
  have hmax : ∀ i ≤ M, ∀ a b : Fin (w + 1), a ≤ b → S.X i a b ≠ 0 → (b : ℕ) - a ≤ v := by
    intro i hi a b hab hne
    have := hpmax (⟨i, by omega⟩, a, b) (by simp [T, hab, hne])
    simpa using this
  have hvw : v < w := by
    by_contra hge
    have hv1 : v ≤ w := by have := b1.2; omega
    have hbw : (b1 : ℕ) = w := by have := b1.2; omega
    have ha0 : (a1 : ℕ) = 0 := by omega
    have : S.X i1 a1 b1 = 0 := by
      have e := S.corner_X i1
      have ha : a1 = 0 := Fin.ext ha0
      have hb : b1 = Fin.last w := Fin.ext (by simpa using hbw)
      rw [ha, hb]; exact e
    exact hne1 this
  -- the driver
  set u : K⟦X⟧ := driverU (w := w) v (coeff (w - v) W / constantCoeff W) with hu
  have hρ : rhoRow w W ⬝ᵥ coeffVec w u = 0 := rho_driverU hW v hvw.le
  have hdiag := prop_spanning_assembled hW S u hρ h0 hM hrefl hselfAll (hself u hρ) (htrans u hρ)
    (hnb u hρ) (by
      intro j hj a b hab
      rw [hu, driverU_mul_apply]
      have hb : (b : ℕ) ≤ w := Nat.lt_succ_iff.mp b.2
      have hw' : ¬ w ≤ (a : ℕ) := by have := Fin.lt_def.mp hab; omega
      rw [dif_neg hw', mul_zero, sub_zero]
      by_cases hva : v ≤ (a : ℕ)
      · rw [dif_pos hva]
        have hle : (⟨(a : ℕ) - v, by omega⟩ : Fin (w + 1)) ≤ b := by
          rw [Fin.le_def]; have := Fin.lt_def.mp hab; simp only; omega
        have hz : ∀ i ≤ M, S.X i ⟨(a : ℕ) - v, by omega⟩ b = 0 := by
          intro i hi
          by_contra hne
          have := hmax i hi _ b hle hne
          have := Fin.lt_def.mp hab
          simp only at *
          omega
        rw [Matrix.sub_apply, hz (j + 1) (by omega), hz j (by omega), sub_zero]
      · rw [dif_neg hva])
  -- the `v`-th diagonal of every `X_i` vanishes
  have hstep : ∀ j < M, ∀ a : Fin (w + 1), v ≤ (a : ℕ) →
      S.X (j + 1) ⟨(a : ℕ) - v, by omega⟩ a = S.X j ⟨(a : ℕ) - v, by omega⟩ a := by
    intro j hj a hva
    have := hdiag j hj a
    rw [hu, driverU_mul_apply, dif_pos hva] at this
    have hwa : (w ≤ (a : ℕ)) → a = Fin.last w := fun h => Fin.ext (by have := a.2; simp; omega)
    by_cases hw' : w ≤ (a : ℕ)
    · rw [dif_pos hw'] at this
      have ha : a = Fin.last w := hwa hw'
      have h00 : (⟨(a : ℕ) - w, by omega⟩ : Fin (w + 1)) = 0 := Fin.ext (by simp [ha])
      have hc : (S.X (j + 1)) 0 a - S.X j 0 a = 0 := by
        rw [ha]; have := S.corner_X (j + 1); have := S.corner_X j
        simp only [corner] at *; simp_all
      rw [Matrix.sub_apply] at this
      rw [h00, Matrix.sub_apply, hc, mul_zero, sub_zero] at this
      exact sub_eq_zero.mp this
    · rw [dif_neg hw', mul_zero, sub_zero, Matrix.sub_apply] at this
      exact sub_eq_zero.mp this
  have hall : ∀ i ≤ M, ∀ a : Fin (w + 1), (hva : v ≤ (a : ℕ)) →
      S.X i ⟨(a : ℕ) - v, by omega⟩ a = 0 := by
    intro i
    induction i with
    | zero => intro _ a _; rw [h0]; rfl
    | succ n ih =>
      intro hi a hva
      rw [hstep n (by omega) a hva]
      exact ih (by omega) a hva
  have hb1v : v ≤ (b1 : ℕ) := by omega
  have := hall i1 (by omega) b1 hb1v
  have ha1 : (⟨(b1 : ℕ) - v, by omega⟩ : Fin (w + 1)) = a1 := Fin.ext (by simp [hv]; omega)
  rw [ha1] at this
  exact hne1 this

/-- **`prop:spanning` at the level of the deviations.**  The identities `eq:self` and
`eq:transverse` for every driver in `R_0`, the centralizer statement `hcent`, the case of two
nonzero deviations of `lem:neighbors` (`hboth`, supplied by `neighbors_both`), the vanishing of the
deviations at nonzero corners, and the reflection `X_{M-i} = -X_i^*`, `δ_{M-i} = -δ_i` give that
every `X_i` is strictly lower triangular. -/
theorem prop_spanning_lower [CharZero K] [IsFormallyReal K] {W : K⟦X⟧} {M : ℕ}
    (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M) (h0 : S.X 0 = 0) (hM : S.X M = 0)
    (hXc : ∀ i, (S.lamP i ≠ 0 ∨ S.lamM i ≠ 0) → S.X i = 0)
    (hcent : ∀ f : Fin (w + 1) → K,
      mulMat w (ofVec w f) * S.D - S.D * mulMat w (ofVec w f) = 0 → ∃ c : K, f = c • e0 w)
    (hrefl : ∀ i, i ≤ M → S.X (M - i) = -adj (gram w W) (S.X i))
    (hδrefl : ∀ i, i ≤ M → S.delta (M - i) = -S.delta i)
    (hselfAll : ∀ x : K⟦X⟧, SelfId S x 1)
    (hself : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ i, 1 ≤ i → i < M → SelfId S u i)
    (htrans : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → ∀ j, 1 ≤ j → j + 1 < M →
      Transverse S u j 1 (j + 1))
    (hboth : ∀ j, 1 ≤ j → j + 1 < M → S.X 1 ≠ 0 → S.X (j + 1) ≠ 0 → S.X (j + 1) = S.X 1) :
    ∀ i, i ≤ M → ∀ a b : Fin (w + 1), a ≤ b → S.X i a b = 0 :=
  spanning_strict_lower hW S h0 hM (fun h => by simpa using hrefl 1 h) hselfAll hself htrans
    (fun u hu => hnb_of_neighbors hW S hXc hcent hrefl hδrefl
      (fun j hj1 hjM u' hu' => htrans u' hu' j hj1 hjM) hboth u hu)

end SkewRestorationClock.Operators
