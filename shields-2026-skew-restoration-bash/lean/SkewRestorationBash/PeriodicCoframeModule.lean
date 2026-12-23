/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildGauge
import SkewCoframeRigidity.Stationary.NeitherCase

/-!
# The periodic coframe module

The finite solve uses only the genuine first-window proper matrix and the
fixed row equations and column support. It allows a nonzero fixed grid
column: the grid records are coefficients of the quotient, not necessarily
variable flags of an actual comparison diagram.
-/

namespace SkewRestorationBash

open scoped Matrix Polynomial

section Module

variable {K : Type*} [Field K]

/-- The physical equations of one directional window. `r` and `c` are the
proper row and column positions of its true first period. -/
def PeriodicCoframeEquations {p s : ℕ} (r : Fin s → Fin p) (c : Fin s ↪ Fin p)
    (L : ℕ) (raw g : PowerSeries K) : Prop :=
  (∀ k < L, k % p ≠ 0 → (∀ j, k % p ≠ (c j).val) → PowerSeries.coeff k g = 0) ∧
  ∀ k < L, (∃ i, k % p = (r i).val) → PowerSeries.coeff k (raw * g) = 0

/-- The actual first-period proper matrix, with the physical zero above the
creation diagonal retained. -/
noncomputable def periodicCoframeMatrix {p s : ℕ} (r : Fin s → Fin p) (c : Fin s ↪ Fin p)
    (raw : PowerSeries K) : Matrix (Fin s) (Fin s) K :=
  fun i j => if (c j).val ≤ (r i).val then PowerSeries.coeff ((r i).val - (c j).val) raw else 0

private theorem periodic_mod_add_stride (p m x : ℕ) : (m * p + x) % p = x % p := by
  have hd : p ∣ m * p := ⟨m, Nat.mul_comm m p⟩
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod]

private theorem periodic_mul_zero_at_residue {p k : ℕ} {f g : PowerSeries K}
    (hg : NativeGridSupported p (fun j => PowerSeries.coeff j g))
    (hf : ∀ j ≤ k, j % p = k % p → PowerSeries.coeff j f = 0) :
    PowerSeries.coeff k (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  by_cases hd : p ∣ j.2
  · have hres : j.1 % p = k % p := by
      rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
    rw [hf j.1 (by omega) hres, zero_mul]
  · have he := hg j.2 hd
    change PowerSeries.coeff j.2 g = 0 at he
    rw [he, mul_zero]

private theorem periodic_mul_zero_prefix {f g : PowerSeries K} {k : ℕ}
    (hg : ∀ j ≤ k, PowerSeries.coeff j g = 0) : PowerSeries.coeff k (f * g) = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun j hj => ?_
  have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
  rw [hg j.2 (by omega), mul_zero]

private theorem periodic_residual_equations {p s L : ℕ} {r : Fin s → Fin p}
    {c : Fin s ↪ Fin p} {raw f g q : PowerSeries K}
    (hf : PeriodicCoframeEquations r c L raw f) (hg : PeriodicCoframeEquations r c L raw g)
    (hq : NativeGridSupported p (fun j => PowerSeries.coeff j q)) :
    PeriodicCoframeEquations r c L raw (f - g * q) := by
  constructor
  · intro k hk hgrid hc
    rw [map_sub, hf.1 k hk hgrid hc, periodic_mul_zero_at_residue hq, sub_zero]
    · intro j hj he
      exact hg.1 j (hj.trans_lt hk) (fun e => hgrid (he.symm.trans e))
        (fun i e => hc i (he.symm.trans e))
  · intro k hk hr
    rw [mul_sub, ← mul_assoc, map_sub, hf.2 k hk hr,
      periodic_mul_zero_at_residue hq, sub_zero]
    · intro j hj he
      obtain ⟨i, hi⟩ := hr
      exact hg.2 j (hj.trans_lt hk) ⟨i, he.trans hi⟩

private theorem periodic_block_residual {p s L m : ℕ} {r : Fin s → Fin p}
    {c : Fin s ↪ Fin p} {raw g : PowerSeries K}
    (hL : m * p + p ≤ L) (hg : PeriodicCoframeEquations r c L raw g)
    (hPast : ∀ k < m * p, PowerSeries.coeff k g = 0)
    (hGrid : PowerSeries.coeff (m * p) g = 0) (i : Fin s) :
    (periodicCoframeMatrix r c raw *ᵥ fun j => PowerSeries.coeff (m * p + (c j).val) g) i = 0 := by
  let u := m * p
  let z := (r i).val
  have hz : z < p := (r i).isLt
  have hrow : PowerSeries.coeff (u + z) (raw * g) = 0 :=
    hg.2 _ (by omega) ⟨i, (periodic_mod_add_stride p m z).trans (Nat.mod_eq_of_lt hz)⟩
  rw [mul_comm raw g, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at hrow
  let f : Fin s ↪ ℕ := ⟨fun j => u + (c j).val, fun a b h => by
    change u + (c a).val = u + (c b).val at h
    exact c.injective (Fin.ext (Nat.add_left_cancel h))⟩
  let J := Finset.univ.filter fun j : Fin s => (c j).val ≤ z
  have hJ : J.map f ⊆ Finset.range (u + z + 1) := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hk
    have hj' := (Finset.mem_filter.mp hj).2
    apply Finset.mem_range.mpr
    change u + (c j).val < u + z + 1
    omega
  have hzero (k : ℕ) (hk : k ∈ Finset.range (u + z + 1)) (hn : k ∉ J.map f) :
      PowerSeries.coeff ((k, u + z - k).1) g *
        PowerSeries.coeff ((k, u + z - k).2) raw = 0 := by
    change PowerSeries.coeff k g * PowerSeries.coeff (u + z - k) raw = 0
    have hk' := Finset.mem_range.mp hk
    by_cases hku : k < u
    · rw [hPast k hku, zero_mul]
    · have hd : u + (k - u) = k := Nat.add_sub_of_le (by omega)
      have hkp : k - u < p := by omega
      have hkm : k % p = k - u :=
        (congrArg (· % p) hd.symm).trans
          ((periodic_mod_add_stride p m (k - u)).trans (Nat.mod_eq_of_lt hkp))
      by_cases hke : k = u
      · rw [hke, hGrid, zero_mul]
      · have hk0 : k % p ≠ 0 := by omega
        have hkn : ∀ j, k % p ≠ (c j).val := by
          intro j hj
          have hjz : (c j).val ≤ z := by omega
          apply hn
          apply Finset.mem_map.mpr
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjz⟩, ?_⟩
          change u + (c j).val = k
          omega
        rw [hg.1 k (by omega) hk0 hkn, zero_mul]
  rw [← Finset.sum_subset hJ hzero, Finset.sum_map] at hrow
  simp only [Matrix.mulVec, dotProduct]
  have hsum : ∑ j : Fin s, periodicCoframeMatrix r c raw i j *
      PowerSeries.coeff (u + (c j).val) g =
      ∑ j ∈ J, PowerSeries.coeff (f j) g * PowerSeries.coeff (u + z - f j) raw := by
    calc
      _ = ∑ j ∈ J, periodicCoframeMatrix r c raw i j *
          PowerSeries.coeff (u + (c j).val) g := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
        have h : ¬ (c j).val ≤ z := by simpa only [J, Finset.mem_filter, Finset.mem_univ,
          true_and] using hj
        change (if (c j).val ≤ z then _ else 0) * _ = 0
        rw [ite_eq_right h, zero_mul]
      _ = _ := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have h := (Finset.mem_filter.mp hj).2
        change (if (c j).val ≤ z then _ else 0) * _ = _
        simp only [ite_eq_left h]
        change PowerSeries.coeff (z - (c j).val) raw * PowerSeries.coeff (u + (c j).val) g =
          PowerSeries.coeff (u + (c j).val) g * PowerSeries.coeff (u + z - (u + (c j).val)) raw
        rw [Nat.add_sub_add_left, mul_comm]
  rw [hsum]
  exact hrow

private theorem periodic_block_zero {p s L m : ℕ} {r : Fin s → Fin p}
    {c : Fin s ↪ Fin p} {raw g : PowerSeries K}
    (hL : m * p + p ≤ L) (hg : PeriodicCoframeEquations r c L raw g)
    (B : Matrix (Fin s) (Fin s) K) (hB : B * periodicCoframeMatrix r c raw = 1)
    (hPast : ∀ k < m * p, PowerSeries.coeff k g = 0)
    (hGrid : PowerSeries.coeff (m * p) g = 0) :
    ∀ k < m * p + p, PowerSeries.coeff k g = 0 := by
  let v : Fin s → K := fun j => PowerSeries.coeff (m * p + (c j).val) g
  have hv : periodicCoframeMatrix r c raw *ᵥ v = 0 := by
    funext i
    exact periodic_block_residual hL hg hPast hGrid i
  have hv0 : v = 0 := by
    have he := congrArg (fun e => B *ᵥ e) hv
    rwa [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  intro k hk
  by_cases hku : k < m * p
  · exact hPast k hku
  have hd : m * p + (k - m * p) = k := Nat.add_sub_of_le (by omega)
  have hkp : k - m * p < p := by omega
  have hkm : k % p = k - m * p :=
    (congrArg (· % p) hd.symm).trans
      ((periodic_mod_add_stride p m (k - m * p)).trans (Nat.mod_eq_of_lt hkp))
  by_cases hke : k = m * p
  · rwa [hke]
  by_cases he : ∃ j, k % p = (c j).val
  · obtain ⟨j, hj⟩ := he
    have hJ : m * p + (c j).val = k := by omega
    have h := congrFun hv0 j
    change PowerSeries.coeff (m * p + (c j).val) g = 0 at h
    rwa [hJ] at h
  · exact hg.1 k (hk.trans_le hL) (by omega) (fun j hj => he ⟨j, hj⟩)

set_option maxHeartbeats 550000 in
-- The block argument reads the first-window matrix at each translated physical row.
/-- The finite directional module from `hi:periodic-module`. For two solutions
of the physical fixed equations through `n` periods, their relative unit has
grid support through all those periods. The returned polynomial may be used
at any shorter precision, including a cutoff inside the last period. -/
theorem periodic_coframe_grid_quotient {p s n : ℕ} {r : Fin s → Fin p}
    {c : Fin s ↪ Fin p} {raw f g : PowerSeries K}
    (hf : PeriodicCoframeEquations r c (n * p) raw f)
    (hg : PeriodicCoframeEquations r c (n * p) raw g)
    (hUnit : PowerSeries.coeff 0 g = 1)
    (B : Matrix (Fin s) (Fin s) K) (hB : B * periodicCoframeMatrix r c raw = 1) :
    ∃ Q : K[X], NativeGridSupported p Q.coeff ∧
      ∀ k < n * p, PowerSeries.coeff k f = PowerSeries.coeff k (g * (Q : PowerSeries K)) := by
  let q₀ := g⁻¹ * f
  let q := PowerSeries.mk fun k => if p ∣ k then PowerSeries.coeff k q₀ else 0
  have hq0 : PowerSeries.constantCoeff g ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hUnit]
    exact one_ne_zero
  have hgq₀ : g * q₀ = f := by
    dsimp only [q₀]
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hq0, one_mul]
  have hq : NativeGridSupported p (fun j => PowerSeries.coeff j q) := by
    intro k hk
    simp only [q, PowerSeries.coeff_mk, ite_eq_right hk]
  let e := f - g * q
  have he := periodic_residual_equations hf hg hq
  have heq : e = g * (q₀ - q) := by rw [mul_sub, hgq₀]
  have hBack : q₀ - q = g⁻¹ * e := by
    rw [heq, ← mul_assoc, mul_comm g⁻¹ g, PowerSeries.mul_inv_cancel _ hq0, one_mul]
  have hPrefixes (m : ℕ) : m ≤ n → ∀ k < m * p, PowerSeries.coeff k (q₀ - q) = 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
        intro hm
        have hm₀ : m ≤ n := (Nat.le_succ m).trans hm
        have hqBelow := ih hm₀
        have hqAt : PowerSeries.coeff (m * p) (q₀ - q) = 0 := by
          have hd : p ∣ m * p := ⟨m, Nat.mul_comm m p⟩
          simp only [map_sub, q, PowerSeries.coeff_mk, ite_eq_left hd, sub_self]
        have heBelow (k : ℕ) (hk : k < m * p) : PowerSeries.coeff k e = 0 := by
          rw [heq]
          exact periodic_mul_zero_prefix (fun j hj => hqBelow j (hj.trans_lt hk))
        have heAt : PowerSeries.coeff (m * p) e = 0 := by
          rw [heq]
          exact periodic_mul_zero_prefix (fun j hj => by
            rcases lt_or_eq_of_le hj with h | rfl
            · exact hqBelow _ h
            · exact hqAt)
        have hL : m * p + p ≤ n * p := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right p hm
        have hE := periodic_block_zero hL (show PeriodicCoframeEquations r c (n * p) raw e from he)
          B hB heBelow heAt
        intro k hk
        rw [hBack]
        exact periodic_mul_zero_prefix (fun j hj => hE j (hj.trans_lt (by rwa [Nat.succ_mul] at hk)))
  let Q := PowerSeries.trunc (n * p) q
  refine ⟨Q, ?_, ?_⟩
  · intro k hk
    by_cases hk' : k < n * p
    · simpa only [Q, PowerSeries.coeff_trunc, ite_eq_left hk'] using hq k hk
    · simp only [Q, PowerSeries.coeff_trunc, ite_eq_right hk']
  · intro k hk
    rw [← hgq₀, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.HasAntidiagonal.mem_antidiagonal.mp hj
    have hlt : j.2 < n * p := by omega
    have h := sub_eq_zero.mp (by simpa only [map_sub] using hPrefixes n le_rfl j.2 hlt)
    rw [h, Polynomial.coeff_coe, show Q.coeff j.2 = PowerSeries.coeff j.2 q by
      simp only [Q, PowerSeries.coeff_trunc, ite_eq_left hlt]]

end Module

end SkewRestorationBash
