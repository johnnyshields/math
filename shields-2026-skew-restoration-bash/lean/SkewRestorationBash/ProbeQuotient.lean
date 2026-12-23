/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PeriodicModule

/-!
# Solutions of the periodic module as multiples of an arbitrary unit solution

Every solution of the directional equations over `M` complete periods is `g₀ · U(z^p)` below
`M p` for any solution `g₀` with constant term one, with `U` the grid series of `g` divided by the
grid series of `g₀`.  The functionals of a contact (a coefficient at `j p + r`, or the product with
the raw series at `j p + r`) of `g` are then the convolutions of `U` with the same functionals of
`g₀`.  A grid unknown whose column slot is absent and whose probe has no column at a positive grid
is zero.

Only the directional equations are used; no statement about the flags of either series.

Sorry-free.
-/

open Finset

namespace SkewRestorationBash

namespace PeriodicModule

variable {K : Type*} [Field K]

/-- A solution agrees with its unit-grid multiple of `γ` modulo `X ^ (M p)`. -/
theorem dvd_conv_trunc {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    {γ : ℕ → K} (hγ : IsSolution p I C raw M γ) (hγ0 : γ 0 = 1)
    (hγg : ∀ j, 0 < j → j < M → γ (j * p) = 0) {G : ℕ → K} (hG : IsSolution p I C raw M G) :
    PowerSeries.X ^ (M * p) ∣ PowerSeries.mk G -
      PowerSeries.mk γ * PowerSeries.expand p hp.ne' (PowerSeries.mk fun k => G (k * p)) := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub, PowerSeries.coeff_mk, coeff_conv hp γ _ m hm]
  have := solution_conv hp hI hC hA hγ hγ0 hγg hG m hm
  simp only [PowerSeries.coeff_mk]
  rw [sub_eq_zero]; exact this

/-- Every solution is a multiple of any solution with constant term one by a series in `z^p`. -/
theorem solution_eq_probe_conv {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    (hM : 0 < M) {g g₀ : ℕ → K} (hg : IsSolution p I C raw M g)
    (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1) :
    ∃ U : ℕ → K, U 0 = g 0 ∧ ∀ n, n < M * p →
      g n = ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n := by
  obtain ⟨γ, hγ, hgr⟩ := solution_exists hp hI hC hA M (fun j => if j = 0 then 1 else 0)
  have hγ0 : γ 0 = 1 := by simpa using hgr 0 hM
  have hγg : ∀ j, 0 < j → j < M → γ (j * p) = 0 := fun j hj hjM => by
    rw [hgr j hjM]; simp [Nat.pos_iff_ne_zero.mp hj]
  have hp' : p ≠ 0 := hp.ne'
  set u : PowerSeries K := PowerSeries.mk fun k => g (k * p) with hu
  set a : PowerSeries K := PowerSeries.mk fun k => g₀ (k * p) with ha
  have hca : PowerSeries.constantCoeff a = 1 := by simpa [ha] using h0
  have hcaz : PowerSeries.constantCoeff a ≠ 0 := by rw [hca]; exact one_ne_zero
  set Γ := PowerSeries.mk γ
  set U : PowerSeries K := a⁻¹ * u with hU
  have hd1 := dvd_conv_trunc hp hI hC hA hγ hγ0 hγg hg
  have hd2 := dvd_conv_trunc hp hI hC hA hγ hγ0 hγg hg₀
  have hEau : PowerSeries.expand p hp' a * PowerSeries.expand p hp' U =
      PowerSeries.expand p hp' u := by
    rw [← map_mul, hU, ← mul_assoc, PowerSeries.mul_inv_cancel _ hcaz, one_mul]
  have hid : PowerSeries.mk g₀ * PowerSeries.expand p hp' U - Γ * PowerSeries.expand p hp' u =
      (PowerSeries.mk g₀ - Γ * PowerSeries.expand p hp' a) * PowerSeries.expand p hp' U := by
    rw [← hEau]; ring
  have hd3 : PowerSeries.X ^ (M * p) ∣
      PowerSeries.mk g - PowerSeries.mk g₀ * PowerSeries.expand p hp' U := by
    have e : PowerSeries.mk g - PowerSeries.mk g₀ * PowerSeries.expand p hp' U =
        (PowerSeries.mk g - Γ * PowerSeries.expand p hp' u) -
          (PowerSeries.mk g₀ * PowerSeries.expand p hp' U - Γ * PowerSeries.expand p hp' u) := by
      ring
    rw [e, hid]
    exact hd1.sub (hd2.mul_right _)
  refine ⟨fun k => PowerSeries.coeff k U, ?_, fun n hn => ?_⟩
  · have hinv : PowerSeries.constantCoeff (a⁻¹) = 1 := by
      rw [PowerSeries.constantCoeff_inv, hca]; simp
    have hc : PowerSeries.constantCoeff U = g 0 := by
      rw [hU, map_mul, hinv, one_mul]; simp [hu]
    exact (PowerSeries.coeff_zero_eq_constantCoeff_apply U).trans hc
  · have h1 := (PowerSeries.X_pow_dvd_iff.mp hd3) n hn
    rw [map_sub, sub_eq_zero, PowerSeries.coeff_mk] at h1
    rw [h1, coeff_conv hp g₀ U n hn]

/-- A functional at `j p + r` of the convolution of two sequences. -/
theorem conv_at (U f : ℕ → K) {p M j r : ℕ} (hj : j < M) (hr : r < p) :
    ∑ k ∈ range M, U k * shiftSeq (k * p) f (j * p + r) =
      ∑ k ∈ range (j + 1), U k * f ((j - k) * p + r) := by
  symm
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : j + 1 ≤ M))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have hkj : k ≤ j := by simp only [mem_range] at hk; omega
    have hle : k * p ≤ j * p + r := by nlinarith
    have : j * p + r - k * p = (j - k) * p + r := by
      rw [Nat.sub_mul]; have : k * p ≤ j * p := Nat.mul_le_mul_right p hkj
      omega
    simp [shiftSeq, hle, this]
  · intro k _ hk
    have hkj : j < k := by simp only [mem_range] at hk; omega
    have : ¬ k * p ≤ j * p + r := by
      have : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p hkj
      nlinarith
    simp [shiftSeq, this]

/-- **Contact equations on the grid unknowns.**  The coefficient and the product-with-raw
functional at a contact `j p + r` of `g` are the convolutions of `U` with those of the probe `g₀`. -/
theorem probe_contact_equations {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K} (hp : 0 < p)
    (hI : ∀ i ∈ I, i < p) (hC : ∀ c ∈ C, 1 ≤ c ∧ c < p) (hA : Invertible' I C raw) {M : ℕ}
    (hM : 0 < M) {g g₀ : ℕ → K} (hg : IsSolution p I C raw M g)
    (hg₀ : IsSolution p I C raw M g₀) (h0 : g₀ 0 = 1) :
    ∃ U : ℕ → K, U 0 = g 0 ∧ ∀ j r, j < M → r < p →
      g (j * p + r) = ∑ k ∈ range (j + 1), U k * g₀ ((j - k) * p + r) ∧
      rawProdCoeff raw g (j * p + r) =
        ∑ k ∈ range (j + 1), U k * rawProdCoeff raw g₀ ((j - k) * p + r) := by
  obtain ⟨U, hU0, hU⟩ := solution_eq_probe_conv hp hI hC hA hM hg hg₀ h0
  refine ⟨U, hU0, fun j r hj hr => ⟨?_, ?_⟩⟩
  · have hlt : j * p + r < M * p := by nlinarith
    rw [hU _ hlt, conv_at U g₀ hj hr]
  · have hlt : j * p + r < M * p := by nlinarith
    have hcongr : rawProdCoeff raw g (j * p + r) = rawProdCoeff raw
        (fun n => ∑ k ∈ range M, U k * shiftSeq (k * p) g₀ n) (j * p + r) :=
      rawProdCoeff_congr raw _ _ _ fun n hn => hU n (by omega)
    rw [hcongr, rawProdCoeff_lincomb]
    symm
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : j + 1 ≤ M))]
    · refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≤ j := by simp only [mem_range] at hk; omega
      have : j * p + r = k * p + ((j - k) * p + r) := by
        rw [Nat.sub_mul]; have : k * p ≤ j * p := Nat.mul_le_mul_right p hkj
        omega
      rw [this, rawProdCoeff_shift]
    · intro k _ hk
      have hkj : j < k := by simp only [mem_range] at hk; omega
      have : j * p + r < k * p := by
        have : (j + 1) * p ≤ k * p := Nat.mul_le_mul_right p hkj
        nlinarith
      rw [rawProdCoeff_shift_lt raw g₀ _ _ this, mul_zero]

/-- A grid unknown whose column slot is absent in `g`, when the probe has a nonzero coefficient at
the slot of the zeroth period and none at later grids, is zero. -/
theorem grid_unknown_zero {p : ℕ} {U g₀ g : ℕ → K} {M r : ℕ} (hr : r < p)
    (hconv : ∀ j, j < M → g (j * p + r) = ∑ k ∈ range (j + 1), U k * g₀ ((j - k) * p + r))
    (hc : g₀ r ≠ 0) (hlater : ∀ m, 0 < m → m < M → g₀ (m * p + r) = 0) {j : ℕ} (hj : j < M)
    (habsent : g (j * p + r) = 0) : U j = 0 := by
  have h := hconv j hj
  rw [habsent, Finset.sum_range_succ] at h
  have hrest : ∑ k ∈ range j, U k * g₀ ((j - k) * p + r) = 0 :=
    Finset.sum_eq_zero fun k hk => by
      have hkj : k < j := mem_range.mp hk
      rw [hlater (j - k) (by omega) (by omega), mul_zero]
  rw [hrest, zero_add] at h
  simp only [Nat.sub_self, zero_mul, zero_add] at h
  exact (mul_eq_zero.mp h.symm).resolve_right hc

end PeriodicModule

end SkewRestorationBash
