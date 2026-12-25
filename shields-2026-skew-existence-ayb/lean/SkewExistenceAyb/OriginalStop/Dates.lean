/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Counted
import SkewExistenceAyb.Clocks.Attainment

/-!
# The stop date and its counted divisor

In `subsec:original-stop`, the visible divisor `K` is attained at the first cost `U₀`. The
next cutoff is `U₀ + K`; the first stop counts the later exponents strictly before its date.
The gcd of the actual exponents is the generator of `countedShifts`.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset

variable {K : Type*} [Field K]

open Classical in
/-- The second exponents at cost `z` in the true fitted box. For a skew table, reversing the
ordered pair counts its first exponent as well. -/
noncomputable def costExponents (Y : ℕ → ℕ → K) (n e z : ℕ) : Finset ℕ :=
  (range (n + e + 1)).filter fun j => j ≤ n + z ∧ n + z - j ≤ n + e ∧ Y (n + z - j) j ≠ 0

theorem mem_costExponents {Y : ℕ → ℕ → K} {n e z j : ℕ} : j ∈ costExponents Y n e z ↔
    ∃ i, i ≤ n + e ∧ j ≤ n + e ∧ i + j = n + z ∧ Y i j ≠ 0 := by
  classical
  simp only [costExponents, mem_filter, mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hj, js, hi, ne⟩
    exact ⟨n + z - j, hi, hj, Nat.sub_add_cancel js, ne⟩
  · rintro ⟨i, hi, hj, total, ne⟩
    have eq : n + z - j = i := by omega
    exact ⟨hj, by omega, by rwa [eq], by rwa [eq]⟩

/-- The gcd of the leading divisor and all counted positive-cost exponents. -/
noncomputable def countedDivisor (Y : ℕ → ℕ → K) (n e B J : ℕ) : ℕ :=
  stopDivisor B 0 (costExponents Y n e) J

/-- The counted gcd is the generator of the subgroup of fitted shifts. -/
theorem countedDivisor_generates (Y : ℕ → ℕ → K) (n e B J : ℕ) :
    AddSubgroup.closure (countedShifts Y n e B J) =
      AddSubgroup.zmultiples (countedDivisor Y n e B J : ℤ) := by
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic (AddSubgroup.closure (countedShifts Y n e B J))
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hg
  have mem : ∀ x : ℕ, (x : ℤ) ∈ countedShifts Y n e B J → g.natAbs ∣ x := fun x hx =>
    Int.natCast_dvd_natCast.1 (Int.mem_zmultiples_iff.1 (hg ▸ AddSubgroup.subset_closure hx))
  have gE : g.natAbs ∣ countedDivisor Y n e B J := by
    unfold countedDivisor stopDivisor
    refine Nat.dvd_gcd (mem B (Or.inl rfl)) (Finset.dvd_gcd fun j hj => ?_)
    obtain ⟨z, hz, hit⟩ := mem_biUnion.1 hj
    obtain ⟨i, hi, hj, total, ne⟩ := mem_costExponents.1 hit
    exact mem j (Or.inr ⟨i, j, z, hi, hj, (mem_Ioo.1 hz).1, (mem_Ioo.1 hz).2, total, ne, rfl⟩)
  apply le_antisymm
  · rw [AddSubgroup.closure_le]
    intro x hx
    apply Int.mem_zmultiples_iff.2
    rcases hx with hx | ⟨i, j, z, hi, hj, hz, hJ, total, ne, rfl⟩
    · obtain rfl : x = (B : ℤ) := Set.mem_singleton_iff.1 hx
      exact Int.natCast_dvd_natCast.2 (stopDivisor_dvd ..)
    · exact Int.natCast_dvd_natCast.2
        (stopDivisor_dvd_exponent hz hJ (mem_costExponents.2 ⟨i, hi, hj, total, ne⟩))
  · rw [hg]
    intro x hx
    exact Int.mem_zmultiples_iff.2
      ((Int.natCast_dvd_natCast.2 gE).trans (Int.mem_zmultiples_iff.1 hx))

private theorem dvd_countedDivisor_iff {Y : ℕ → ℕ → K} {n e B J k : ℕ} :
    k ∣ countedDivisor Y n e B J ↔
      k ∣ B ∧ ∀ z, 0 < z → z < J → ∀ j ∈ costExponents Y n e z, k ∣ j := by
  constructor
  · intro h
    exact ⟨h.trans (stopDivisor_dvd ..), fun _ hz hJ _ hj =>
      h.trans (stopDivisor_dvd_exponent hz hJ hj)⟩
  · rintro ⟨hB, h⟩
    unfold countedDivisor stopDivisor
    refine Nat.dvd_gcd hB (Finset.dvd_gcd fun j hj => ?_)
    obtain ⟨z, hz, hit⟩ := mem_biUnion.1 hj
    exact h z (mem_Ioo.1 hz).1 (mem_Ioo.1 hz).2 j hit

/-- A stop strictly past the first attaining date counts the whole set of exponents before
the stop, whether it lies inside or beyond the visible span. -/
theorem countedDivisor_at_stop {Y : ℕ → ℕ → K} {n e B K U₀ J : ℕ}
    (reached : countedDivisor Y n e B (U₀ + 1) = K)
    (visible : countedDivisor Y n e B (e + 1) = K) (UJ : U₀ < J) :
    countedDivisor Y n e B J = stopDivisor K e (costExponents Y n e) J := by
  apply Nat.dvd_antisymm
  · have h := dvd_countedDivisor_iff.1
      (dvd_rfl : countedDivisor Y n e B J ∣ countedDivisor Y n e B J)
    have hK : countedDivisor Y n e B J ∣ K := by
      rw [← reached, dvd_countedDivisor_iff]
      exact ⟨h.1, fun z hz hU j hj => h.2 z hz (by omega) j hj⟩
    unfold stopDivisor
    refine Nat.dvd_gcd hK (Finset.dvd_gcd fun j hj => ?_)
    obtain ⟨z, hz, hit⟩ := mem_biUnion.1 hj
    exact h.2 z (by have := (mem_Ioo.1 hz).1; omega) (mem_Ioo.1 hz).2 j hit
  · have hK : stopDivisor K e (costExponents Y n e) J ∣ K := stopDivisor_dvd ..
    have h := dvd_countedDivisor_iff.1
      (show stopDivisor K e (costExponents Y n e) J ∣ countedDivisor Y n e B (e + 1) by
        rwa [visible])
    apply dvd_countedDivisor_iff.2
    refine ⟨h.1, fun z hz hJ j hj => ?_⟩
    by_cases ze : z ≤ e
    · exact h.2 z hz (by omega) j hj
    · exact stopDivisor_dvd_exponent (by omega) hJ hj

/-- If the lag is the visible divisor `K`, its actual pivot attains `K` by the pivot's own
cost. The positive-cost case counts the pivot's reversed exponent, and at cost zero
the leading divisor already divides that exponent. -/
theorem first_attainment_le_pivot {Y : ℕ → ℕ → K} {n e B K U₀ w : ℕ}
    (visible : countedDivisor Y n e B (e + 1) = K)
    (first : ∀ u < U₀, countedDivisor Y n e B (u + 1) ≠ K)
    (leadGrid : ∀ i j, Y i j ≠ 0 → i + j = n → B ∣ i ∧ B ∣ j)
    (skew : ∀ i j, Y i j = -Y j i) (we : w ≤ e) (fit : K + w ≤ n + e)
    (pivot : Y K (n + e - (K + w)) ≠ 0) : U₀ ≤ e - w := by
  let z := e - w
  have total : (n + e - (K + w)) + K = n + z := by dsimp [z]; omega
  have K_vis : K ∣ B ∧ ∀ u, 0 < u → u < e + 1 → ∀ j ∈ costExponents Y n e u, K ∣ j := by
    rw [← visible]
    exact dvd_countedDivisor_iff.1 dvd_rfl
  have lower : K ∣ countedDivisor Y n e B (z + 1) := by
    refine dvd_countedDivisor_iff.2 ⟨K_vis.1, fun u u0 uz j hj => ?_⟩
    exact K_vis.2 u u0 (by dsimp [z] at uz; omega) j hj
  have upper : countedDivisor Y n e B (z + 1) ∣ K := by
    by_cases z0 : z = 0
    · have ht : K + (n + e - (K + w)) = n := by omega
      exact (stopDivisor_dvd ..).trans (leadGrid _ _ pivot ht).1
    · have reverse : Y (n + e - (K + w)) K ≠ 0 := by
        rw [skew]
        exact neg_ne_zero.2 pivot
      have hK : K ∈ costExponents Y n e z :=
        mem_costExponents.2 ⟨_, by omega, by omega, total, reverse⟩
      exact stopDivisor_dvd_exponent (by omega) (by omega : z < z + 1) hK
  exact le_of_not_gt fun h => first z h (Nat.dvd_antisymm upper lower)

/-- The exact first attaining date and the short/long stop choice, on one table. -/
def ExactStopDates {K : Type*} [Field K] (Y : ℕ → ℕ → K)
    (n e B K₀ U₀ J : ℕ) : Prop :=
  countedDivisor Y n e B (U₀ + 1) = K₀ ∧
  (∀ u < U₀, countedDivisor Y n e B (u + 1) ≠ K₀) ∧
  (∀ j, e < j → j < J → ¬stopDivisor K₀ e (costExponents Y n e) j ∣ j) ∧
  (U₀ + K₀ ≤ e + 1 → J = U₀ + K₀ ∧ stopDivisor K₀ e (costExponents Y n e) J = K₀)

/-- The exact stopping cutoff of `lem:original-stop` once `K` has been attained at `U₀`.
If the cutoff is at most `e+1`, no cost above the span is counted. Otherwise the first
attaining date precedes the first later stop. -/
theorem exists_counted_stop (Y : ℕ → ℕ → K) (n e K U₀ : ℕ)
    (Ue : U₀ ≤ e) (K0 : 0 < K) (KU : K ∣ U₀) :
    ∃ J, U₀ < J ∧ J ≤ U₀ + K ∧ stopDivisor K e (costExponents Y n e) J ∣ K ∧
      stopDivisor K e (costExponents Y n e) J ∣ J ∧
      (∀ j, e < j → j < J → ¬stopDivisor K e (costExponents Y n e) j ∣ j) ∧
      (U₀ + K ≤ e + 1 → J = U₀ + K ∧ stopDivisor K e (costExponents Y n e) J = K) := by
  have kM : K ∣ U₀ + K := dvd_add KU dvd_rfl
  by_cases short : U₀ + K ≤ e + 1
  · have eq : stopDivisor K e (costExponents Y n e) (U₀ + K) = K := by
      have empty : Ioo e (U₀ + K) = ∅ := eq_empty_of_forall_notMem fun x hx => by
        rw [mem_Ioo] at hx
        omega
      rw [stopDivisor, empty, biUnion_empty, gcd_empty, Nat.gcd_zero_right]
    refine ⟨U₀ + K, by omega, le_rfl, stopDivisor_dvd .., eq.symm ▸ kM, ?_,
      fun _ => ⟨rfl, eq⟩⟩
    intro j ej jM _
    omega
  · obtain ⟨J, ej, jM, div, first⟩ :=
      exists_first_stop (costExponents Y n e) (show e < U₀ + K by omega) kM
    exact ⟨J, by omega, jM, stopDivisor_dvd .., div, first, fun h => (short h).elim⟩

/-- The grid through the counted costs forces divisibility by the trial modulus. -/
theorem dvd_countedDivisor_of_grid {Y : ℕ → ℕ → K} {n e B J d : ℕ} (dB : d ∣ B)
    (grid : ∀ r < J, ∀ i j, Y i j ≠ 0 → i + j ≤ n + r → d ∣ i ∧ d ∣ j) :
    d ∣ countedDivisor Y n e B J := by
  refine dvd_countedDivisor_iff.2 ⟨dB, fun z _ hz j hj => ?_⟩
  obtain ⟨i, _, _, eq, ne⟩ := mem_costExponents.1 hj
  exact (grid z hz i j ne eq.le).2

/-- The computed stop divisor supplies the period once the grid has been proved through
the last counted grade. The stop date makes every partner grade below `E` fit. -/
theorem StopData.period_of_stop_date [CharZero K] {X Y : ℕ → ℕ → K}
    {n e a H Q R E ℓ P h j₀ : ℕ} {c : ZMod ℓ → K} [NeZero ℓ] [NeZero P]
    (D : StopData X Y n e a H Q R E ℓ P h j₀ c) {B J v : ℕ}
    (E_count : countedDivisor Y n e B J = E) (EJ : E ∣ J) (J0 : 0 < J)
    (bound : J ≤ R + 1) (vE : v < E)
    (leading : AddSubgroup.closure (leadingShifts Y n (E * ℓ) (E * (ℓ * P))) =
      AddSubgroup.zmultiples (B : ℤ))
    {y : ℤ} (pair : ¬((E : ℤ) ∣ y ∧ (E : ℤ) ∣ y + a + v))
    (y0 : -(e : ℤ) ≤ y) (y1 : y + E + a + v ≤ n + e) (yn : y ≠ n) (zn : y + E ≠ n)
    (ym : y + a + v ≠ 0) (zm : y + E + a + v ≠ 0) :
    SkewExistenceAyb.tabZ X n a v (y + E) = SkewExistenceAyb.tabZ X n a v y := by
  have := Nat.le_of_dvd J0 EJ
  have gen := countedDivisor_generates Y n e B J
  rw [E_count] at gen
  exact D.period_of_count (by omega) vE bound EJ leading gen pair y0 y1 yn zn ym zm

end SkewExistenceAyb.OriginalStop
