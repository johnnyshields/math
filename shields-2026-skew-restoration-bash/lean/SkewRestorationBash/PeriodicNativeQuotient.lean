/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PeriodicNativeFlags
import SkewRestorationBash.PeriodicPhysicalRead
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Grid quotients of actual native charts

The common first-period square comes from an actual cut of a native chart.
The two directions can be used separately. Every nongrid flag inclusion and
raw row equation is in the original physical fraction field.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open scoped Polynomial Matrix

private theorem periodic_composed_span_bound {ω : MarkedInner} (hω : ω.IsLegal)
    {A : Diagram} (hA : IsConnectedSkew A) {n : ℕ} (hn : n ≤ span A) :
    n * ω.period.toNat ≤ span (ω.compose A) := by
  have hpz := Int.toNat_of_nonneg hω.period_pos.le
  have hN := MarkedInner.span_compose_Z hω hA
  have hna : (n : ℤ) ≤ (span A : ℤ) := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hna hω.period_pos.le
  have hw : 0 ≤ ω.widthZ := Int.natCast_nonneg _
  have he : ((n * ω.period.toNat : ℕ) : ℤ) ≤ (span (ω.compose A) : ℤ) := by
    rw [Nat.cast_mul, hpz]
    omega
  exact_mod_cast he

private theorem periodic_composed_first_cut {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {A : Diagram} (hA : IsConnectedSkew A) :
    HasPhysicalSquareCutBefore (ω.compose A) ω.period.toNat := by
  have hpz := Int.toNat_of_nonneg hω.period_pos.le
  have hq : 0 < ω.period.toNat := by omega
  have hA₀ := span_pos hA
  have hA₁ : 1 ≤ span A := by exact_mod_cast hA₀
  have hle : ω.period.toNat ≤ span (ω.compose A) := by
    simpa only [one_mul] using periodic_composed_span_bound hω hA hA₁
  apply nativeCut_of_hwd_pred (hω.isConnectedSkew_compose hA) hq hle
  rw [hpz]
  have h := (hω.hwd_compose_private hp hA (j := 0) le_rfl (by omega)).2
  simpa only [zero_mul, zero_add, hwd_zero] using h

private theorem periodic_native_chart_equations {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hphase : ω.HasPhases s t)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {n d : ℕ} (hn : n ≤ span A)
    (r : Fin d → Fin ω.period.toNat) (c : Fin d ↪ Fin ω.period.toNat)
    (hr₀ : ∀ i, 0 < (r i).val)
    (hr : ∀ k < ω.period.toNat, (∃ i, (r i).val = k) ↔ Xw (ω.compose B) (k : ℤ) = 1)
    (hc : ∀ k < ω.period.toNat, 0 < k →
      ((∃ i, (c i).val = k) ↔ Yw (ω.compose B) (k : ℤ) = 1)) :
    PeriodicCoframeEquations r c (n * ω.period.toNat) periodicPhysicalRaw
      (cellPhysicalCoframe (ω.compose A) : PowerSeries PhysicalCoframeField) := by
  let p := ω.period.toNat
  have hpz : (p : ℤ) = ω.period := Int.toNat_of_nonneg hω.period_pos.le
  have hp₀ : 0 < p := by omega
  have hN := periodic_composed_span_bound hω hA hn
  have hFixed (k : ℕ) (hk : k < n * p) (hk₀ : 0 < k % p) :
      (Xw (ω.compose B) (↑(k % p) : ℤ) = 1 → Xw (ω.compose A) (k : ℤ) = 1) ∧
      (Yw (ω.compose A) (k : ℤ) = 1 → Yw (ω.compose B) (↑(k % p) : ℤ) = 1) := by
    have hnk : (n : ℤ) ≤ span A := by exact_mod_cast hn
    have hks : (k : ℤ) < ((n * p : ℕ) : ℤ) := by exact_mod_cast hk
    rw [Nat.cast_mul, hpz] at hks
    have hK : (k : ℤ) < (span A : ℤ) * ω.period :=
      hks.trans_le (mul_le_mul_of_nonneg_right hnk hω.period_pos.le)
    have hmod : (↑(k % p) : ℤ) = (k : ℤ) % ω.period := by rw [Int.natCast_mod, hpz]
    have hmod₀ : 0 < (k : ℤ) % ω.period := by
      rw [← hmod]
      exact_mod_cast hk₀
    rw [hmod]
    exact periodic_native_fixed_flags hω hphase hp hA hB (Int.natCast_nonneg _) hK hmod₀
  refine periodic_physical_equations_of_flags (hω.isConnectedSkew_compose hA) hN r c ?_ ?_
  · intro k hk hm
    obtain ⟨i, hi⟩ := hm
    have hpos : 0 < k % p := hi.symm ▸ hr₀ i
    exact (hFixed k hk hpos).1 ((hr _ (Nat.mod_lt _ hp₀)).mp ⟨i, hi.symm⟩)
  · intro k hk hk₀ hY
    have hpos : 0 < k % p := Nat.pos_of_ne_zero hk₀
    obtain ⟨j, hj⟩ := (hc _ (Nat.mod_lt _ hp₀) hpos).mpr ((hFixed k hk hpos).2 hY)
    exact ⟨j, hj.symm⟩

/-- Any two actual native charts in the same full mark have their relative
physical coframe quotient on the period grid. The entrance is complete
periods strictly before each final partial band; any smaller inclusive
observation is valid by restriction. -/
theorem periodic_native_chart_quotient {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hphase : ω.HasPhases s t)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {n : ℕ} (hnA : n ≤ span A) (hnB : n ≤ span B) :
    ∃ Q : PhysicalCoframeField[X], NativeGridSupported ω.period.toNat Q.coeff ∧
      ∀ k < n * ω.period.toNat, (cellPhysicalCoframe (ω.compose A)).coeff k =
        (cellPhysicalCoframe (ω.compose B) * Q).coeff k := by
  have hA₁ : 1 ≤ span A := by exact_mod_cast span_pos hA
  have hpA : ω.period.toNat ≤ span (ω.compose A) := by
    simpa only [one_mul] using periodic_composed_span_bound hω hA hA₁
  obtain ⟨_, r, c, hr₀, hr, hc, U, hU⟩ := periodic_original_first_square
    (hω.isConnectedSkew_compose hA) hpA (periodic_composed_first_cut hω hp hA)
  have hEqA := periodic_native_chart_equations hω hp hphase hA hA hnA r c hr₀ hr hc
  have hEqB := periodic_native_chart_equations hω hp hphase hB hA hnB r c hr₀ hr hc
  have h0 : PowerSeries.coeff 0 (cellPhysicalCoframe (ω.compose B) :
      PowerSeries PhysicalCoframeField) = 1 := by
    rw [Polynomial.coeff_coe, cellPhysicalCoframe_coeff_zero]
  obtain ⟨Q, hQ, hRead⟩ := periodic_coframe_grid_quotient hEqA hEqB h0 U hU
  exact ⟨Q, hQ, by simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using hRead⟩

/-- Translation only changes the content origin; it does not alter either
physical coframe in the native quotient. -/
theorem periodic_quotient_of_native_charts {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : 2 ≤ ω.period) {s t : ℤ} (hphase : ω.HasPhases s t)
    {A B F G : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (hF : (⟨A, ω⟩ : Chart).IsChartOf F) (hG : (⟨B, ω⟩ : Chart).IsChartOf G)
    {n : ℕ} (hnA : n ≤ span A) (hnB : n ≤ span B) :
    ∃ Q : PhysicalCoframeField[X], NativeGridSupported ω.period.toNat Q.coeff ∧
      ∀ k < n * ω.period.toNat,
        (cellPhysicalCoframe F).coeff k = (cellPhysicalCoframe G * Q).coeff k := by
  obtain ⟨v, rfl⟩ := hF
  obtain ⟨w, rfl⟩ := hG
  change ∃ Q : PhysicalCoframeField[X], NativeGridSupported ω.period.toNat Q.coeff ∧
    ∀ k < n * ω.period.toNat, (cellPhysicalCoframe (translate v (ω.compose A))).coeff k =
      (cellPhysicalCoframe (translate w (ω.compose B)) * Q).coeff k
  rw [cellPhysicalCoframe_translate (hω.isConnectedSkew_compose hA),
    cellPhysicalCoframe_translate (hω.isConnectedSkew_compose hB)]
  exact periodic_native_chart_quotient hω hp hphase hA hB hnA hnB

end SkewRestorationBash
