/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Mixed.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Profile
import SkewRibbonClock.Core.Mcoef

/-!
# The mixed recurrence

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:boundary` (`eq:mixed`) and the
linear terms of `eq:recurrence`.

`Consistent N F H` gives `f + r = g + t` below `N` (`linear_rel`) and the recurrence `eq:mixed` for
the product `XY` (`mixed_eq`).  Reversing the second ribbon exchanges `X` and `Y`
(`consistent_rev`).
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset MvPolynomial

theorem mem_revCuts_iff {N : ℕ} {S : Finset ℕ} {k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    k ∈ revCuts N S ↔ N - k ∈ S := by
  unfold revCuts
  rw [Finset.mem_image]
  constructor
  · rintro ⟨s, hs, h⟩
    have : s = N - k := by omega
    rwa [← this]
  · intro h
    exact ⟨N - k, h, by omega⟩

/-- The step of `F*` at a proper position `k` is the step of `F` at `N - k`. -/
theorem sgn_rev (N : ℕ) (S : Finset ℕ) {k : ℕ} (hk : 0 < k) (hkN : k ≤ N) :
    sgn (revCuts N S) k = sgn S (N - k) := by
  unfold sgn
  simp only [mem_revCuts_iff hk hkN]

theorem sgn_cases (S : Finset ℕ) (k : ℕ) : sgn S k = 1 ∨ sgn S k = -1 := by
  unfold sgn
  split_ifs <;> simp

theorem revCuts_revCuts {N : ℕ} {S : Finset ℕ} (hS : IsCutSet N S) :
    revCuts N (revCuts N S) = S := by
  ext x
  rw [revCuts, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [revCuts, Finset.mem_image] at hy
    obtain ⟨z, hz, rfl⟩ := hy
    have := Finset.mem_Ioo.mp (hS hz)
    have e : N - (N - z) = z := by omega
    rwa [e]
  · intro hx
    have := Finset.mem_Ioo.mp (hS hx)
    refine ⟨N - x, ?_, by omega⟩
    rw [revCuts, Finset.mem_image]
    exact ⟨x, hx, rfl⟩

/-- The product `(XY)_k = ∑_{0<i<k} X_i Y_{k-i}` with `X = zp F H`, `Y = zp F H*`. -/
noncomputable def zxy (N : ℕ) (F H : Finset ℕ) (k : ℕ) : VRing :=
  ∑ i ∈ Finset.Ioo 0 k, zp F H i * zp F (revCuts N H) (k - i)

/-- A positive-weight coordinate polynomial has no constant term. -/
theorem mcoef_zp_empty (F W : Finset ℕ) {i : ℕ} (hi : 0 < i) : mcoef (zp F W i) ∅ = 0 := by
  by_contra h
  have := zp_weight F W i h
  simp [sqf] at this
  omega

/-- The linear coefficient of a product of two positive-weight polynomials vanishes. -/
theorem mcoef_mul_single {P Q : VRing} (hP : mcoef P ∅ = 0) (hQ : mcoef Q ∅ = 0) (k : ℕ) :
    mcoef (P * Q) {k} = 0 := by
  rw [mcoef_mul]
  apply Finset.sum_eq_zero
  intro J hJ
  rw [Finset.mem_powerset, Finset.subset_singleton_iff] at hJ
  rcases hJ with rfl | rfl
  · simp [hP]
  · simp [hQ]

theorem mcoef_zxy_single (N : ℕ) (F H : Finset ℕ) (k : ℕ) : mcoef (zxy N F H k) {k} = 0 := by
  unfold zxy
  rw [mcoef_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have := Finset.mem_Ioo.mp hi
  exact mcoef_mul_single (mcoef_zp_empty F H this.1) (mcoef_zp_empty F _ (by omega)) k

theorem mcoef_zp_single (F W : Finset ℕ) {k : ℕ} (hk : 0 < k) :
    mcoef (zp F W k) {k} = if sgn F k ≠ sgn W k then 1 else 0 := by
  have := adm_singleton F W hk
  unfold adm at this
  have hs : sig {k} = k := by simp [sig]
  rwa [hs] at this

/-- The linear terms of `eq:recurrence` for `X`, `Y` and `X + Y + XY`, as indicators. -/
theorem ind_rel {N : ℕ} {F H : Finset ℕ} (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) :
    (if sgn F k ≠ sgn (revCuts N F) k then (1 : ℤ) else 0) =
      (if sgn F k ≠ sgn H k then 1 else 0) + (if sgn F k ≠ sgn (revCuts N H) k then 1 else 0) := by
  have h := congrArg (fun P => mcoef P {k}) (hc k hk hkN)
  simp only [mcoef_add] at h
  have hz : mcoef (∑ i ∈ Finset.Ioo 0 k, zp F H i * zp F (revCuts N H) (k - i)) {k} = 0 :=
    mcoef_zxy_single N F H k
  rw [hz, mcoef_zp_single F _ hk, mcoef_zp_single F _ hk, mcoef_zp_single F _ hk] at h
  simpa using h

/-- The linear terms of `eq:recurrence` for `X`, `Y` and `X + Y + XY` give `f + r = g + t`. -/
theorem linear_rel {N : ℕ} {F H : Finset ℕ} (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) :
    sgn F k + sgn (revCuts N F) k = sgn H k + sgn (revCuts N H) k := by
  have h := ind_rel hc hk hkN
  have h1 := sgn_cases F k
  have h2 := sgn_cases (revCuts N F) k
  have h3 := sgn_cases H k
  have h4 := sgn_cases (revCuts N H) k
  split_ifs at h <;> omega

/-- The difference of two indicators against `f_j`. -/
theorem ind_sub {x y z : ℤ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) (hz : z = 1 ∨ z = -1) :
    (if x ≠ y then (1 : ℤ) else 0) - (if x ≠ z then 1 else 0) = x * ((z - y) / 2) := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num

/-- `eq:mixed`: for `0 < k < N`,
`(XY)_k = ∑_{0<j<k} v_j ([f_j ≠ r_k] (XY)_{k-j} + f_j β_k X_{k-j} + f_j α_k Y_{k-j})`. -/
theorem mixed_eq {N : ℕ} {F H : Finset ℕ} (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) :
    zxy N F H k =
      ∑ j ∈ Finset.Ioo 0 k, X j *
        ((if sgn F j ≠ sgn (revCuts N F) k then zxy N F H (k - j) else 0)
          + C (sgn F j * beta N F H k) * zp F H (k - j)
          + C (sgn F j * alpha F H k) * zp F (revCuts N H) (k - j)) := by
  have hlin := linear_rel hc hk hkN
  have hβ : beta N F H k = (sgn H k - sgn (revCuts N F) k) / 2 := by
    unfold beta; congr 1; omega
  have hα : alpha F H k = (sgn (revCuts N H) k - sgn (revCuts N F) k) / 2 := by
    unfold alpha; congr 1; omega
  have hW : zp F (revCuts N F) k =
      zp F H k + zp F (revCuts N H) k + zxy N F H k := hc k hk hkN
  have e1 : zxy N F H k = zp F (revCuts N F) k - zp F H k - zp F (revCuts N H) k := by
    rw [hW]; ring
  have hind := ind_rel hc hk hkN
  have hlead : (if sgn F k ≠ sgn (revCuts N F) k then (X k : VRing) else 0)
      - (if sgn F k ≠ sgn H k then X k else 0) - (if sgn F k ≠ sgn (revCuts N H) k then X k else 0)
      = 0 := by
    have : (if sgn F k ≠ sgn (revCuts N F) k then (X k : VRing) else 0)
        = (if sgn F k ≠ sgn H k then X k else 0)
          + (if sgn F k ≠ sgn (revCuts N H) k then X k else 0) := by
      by_cases a : sgn F k ≠ sgn (revCuts N F) k <;> by_cases b : sgn F k ≠ sgn H k <;>
        by_cases c : sgn F k ≠ sgn (revCuts N H) k <;> simp [a, b, c] at hind ⊢
    rw [this]; ring
  have hsum : ∀ j ∈ Finset.Ioo 0 k,
      (if sgn F j ≠ sgn (revCuts N F) k then X j * zp F (revCuts N F) (k - j) else 0)
        - (if sgn F j ≠ sgn H k then X j * zp F H (k - j) else 0)
        - (if sgn F j ≠ sgn (revCuts N H) k then X j * zp F (revCuts N H) (k - j) else 0)
      = X j * ((if sgn F j ≠ sgn (revCuts N F) k then zxy N F H (k - j) else 0)
          + C (sgn F j * beta N F H k) * zp F H (k - j)
          + C (sgn F j * alpha F H k) * zp F (revCuts N H) (k - j)) := by
    intro j hj
    have hj' := Finset.mem_Ioo.mp hj
    have hWj : zp F (revCuts N F) (k - j) =
        zp F H (k - j) + zp F (revCuts N H) (k - j) + zxy N F H (k - j) :=
      hc (k - j) (by omega) (by omega)
    have hb : sgn F j * beta N F H k
        = (if sgn F j ≠ sgn (revCuts N F) k then (1 : ℤ) else 0)
          - (if sgn F j ≠ sgn H k then 1 else 0) := by
      rw [hβ, ind_sub (sgn_cases F j) (sgn_cases _ k) (sgn_cases H k)]
    have ha : sgn F j * alpha F H k
        = (if sgn F j ≠ sgn (revCuts N F) k then (1 : ℤ) else 0)
          - (if sgn F j ≠ sgn (revCuts N H) k then 1 else 0) := by
      rw [hα, ind_sub (sgn_cases F j) (sgn_cases _ k) (sgn_cases (revCuts N H) k)]
    rw [hb, ha, hWj]
    by_cases a : sgn F j ≠ sgn (revCuts N F) k <;> by_cases b : sgn F j ≠ sgn H k <;>
      by_cases c : sgn F j ≠ sgn (revCuts N H) k <;> simp [a, b, c] <;> ring
  have : zp F (revCuts N F) k - zp F H k - zp F (revCuts N H) k =
      ((if sgn F k ≠ sgn (revCuts N F) k then (X k : VRing) else 0)
        - (if sgn F k ≠ sgn H k then X k else 0)
        - (if sgn F k ≠ sgn (revCuts N H) k then X k else 0))
      + ∑ j ∈ Finset.Ioo 0 k,
        ((if sgn F j ≠ sgn (revCuts N F) k then X j * zp F (revCuts N F) (k - j) else 0)
          - (if sgn F j ≠ sgn H k then X j * zp F H (k - j) else 0)
          - (if sgn F j ≠ sgn (revCuts N H) k then X j * zp F (revCuts N H) (k - j) else 0)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
    rw [zp_rec F _ hk, zp_rec F H hk, zp_rec F _ hk]
    ring
  rw [e1, this, hlead, zero_add]
  exact Finset.sum_congr rfl hsum

theorem consistent_rev {N : ℕ} {F H : Finset ℕ} (hH : IsCutSet N H) (hc : Consistent N F H) :
    Consistent N F (revCuts N H) := by
  intro k hk hkN
  rw [revCuts_revCuts hH, hc k hk hkN, add_comm (zp F H k)]
  congr 1
  refine Finset.sum_nbij' (fun i => k - i) (fun i => k - i) ?_ ?_ ?_ ?_ ?_
  · intro i hi; have := Finset.mem_Ioo.mp hi; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro i hi; have := Finset.mem_Ioo.mp hi; exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩
  · intro i hi; have := Finset.mem_Ioo.mp hi; omega
  · intro i hi; have := Finset.mem_Ioo.mp hi; omega
  · intro i hi
    have := Finset.mem_Ioo.mp hi
    have e : k - (k - i) = i := by omega
    rw [e, mul_comm]

end SkewRibbonClock
