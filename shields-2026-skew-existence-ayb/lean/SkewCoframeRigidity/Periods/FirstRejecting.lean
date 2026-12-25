/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/FirstRejecting.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.PeriodicGcd

/-!
# The first rejecting row

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`sc:first-rejecting-row`).

For a positive integer `d` not dividing `g = gcd Σ`, let `t_*` be the least `j ∈ Σ` with `d ∤ j` and
`v = t_* mod d`.  Then `t_* < M`; modulo `T^d - 1` the ordinary row polynomials `D_t` vanish for
`t < t_*`, and the first nonzero remainder is `c_d (T^v - 1)` at `t = t_*`, where `c_d` is a nonzero
polynomial in `ℚ[h₁, …, h_M]` restricting on the graph to `κ [β]_{t_*}`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  Polynomial

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- `t_* = min {j ∈ Σ : d ∤ j}` (zero when no such `j` exists). -/
noncomputable def tStar (d : ℕ) : ℕ :=
  open Classical in
  if h : (p.sigma.filter fun j : ℕ => ¬ d ∣ j).Nonempty then
    (p.sigma.filter fun j : ℕ => ¬ d ∣ j).min' h else 0

/-- A product with a series: if the coefficients of `Δ` below `q` are divisible by `Φ`, so are those
of `P Δ`, and `(P Δ)_q ≡ Δ_q` when `P` has constant coefficient one. -/
theorem dvd_coeff_mul_of_lt {R : Type*} [CommRing R] (Φ : R) (P Δ : PowerSeries R)
    (hP : PowerSeries.constantCoeff P = 1) {q : ℕ} (hΔ : ∀ j < q, Φ ∣ PowerSeries.coeff j Δ) :
    (∀ t < q, Φ ∣ PowerSeries.coeff t (P * Δ)) ∧
      Φ ∣ PowerSeries.coeff q (P * Δ) - PowerSeries.coeff q Δ := by
  have hP0 : PowerSeries.coeff 0 P = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hP
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    refine Finset.dvd_sum fun x hx => ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    exact dvd_mul_of_dvd_right (hΔ x.2 (by omega)) _
  · rw [PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
      (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp) : ((0, q) : ℕ × ℕ) ∈
        Finset.HasAntidiagonal.antidiagonal q)]
    simp only [hP0, one_mul, add_sub_cancel_left]
    refine Finset.dvd_sum fun x hx => ?_
    have hxs := Finset.HasAntidiagonal.mem_antidiagonal.1 (Finset.mem_erase.1 hx).2
    have hne := (Finset.mem_erase.1 hx).1
    have : x.2 < q := by
      rcases Nat.eq_zero_or_pos x.1 with h0 | h0
      · exfalso; apply hne; ext <;> simp <;> omega
      · omega
    exact dvd_mul_of_dvd_right (hΔ x.2 this) _

theorem X_pow_sub_one_dvd_sub_mod {K : Type*} [CommRing K] (m d : ℕ) :
    (X ^ d - 1 : K[X]) ∣ (X ^ m - 1) - (X ^ (m % d) - 1) := by
  have h1 : (X ^ m - 1 : K[X]) - (X ^ (m % d) - 1) =
      X ^ (m % d) * (X ^ (d * (m / d)) - 1) := by
    have hm : X ^ m = (X : K[X]) ^ (m % d) * X ^ (d * (m / d)) := by
      rw [← pow_add, Nat.mod_add_div]
    rw [hm]; ring
  rw [h1]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_of_dvd (Dvd.intro _ rfl)) _

section Remainder

/-- The remainder of `D_t` modulo `T^d - 1`, `t < M`: its restriction is the remainder of the
restriction. -/
theorem map_remainder_eq {d : ℕ} {t : ℕ} (hdpos : 0 < d) :
    (rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X])).map
        (restrictAt p : OrdRing S.M →+* E) =
      (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) %ₘ (X ^ d - 1 : E[X]) := by
  have hm : (X ^ d - 1 : (OrdRing S.M)[X]).Monic := by
    rw [show (X ^ d - 1 : (OrdRing S.M)[X]) = X ^ d - C 1 by simp]
    exact Polynomial.monic_X_pow_sub_C 1 hdpos.ne'
  rw [Polynomial.map_modByMonic _ hm]
  simp

theorem X_pow_sub_one_map_rat {R : Type*} [CommRing R] [Algebra ℚ R] (d : ℕ) :
    (X ^ d - 1 : ℚ[X]).map (algebraMap ℚ R) = (X ^ d - 1 : R[X]) := by simp

theorem monic_X_pow_sub_one' {R : Type*} [CommRing R] [Nontrivial R] {d : ℕ} (hd : 0 < d) :
    (X ^ d - 1 : R[X]).Monic := by
  rw [show (X ^ d - 1 : R[X]) = X ^ d - C 1 by simp]
  exact Polynomial.monic_X_pow_sub_C 1 hd.ne'

theorem hs_weight (S : Setting n) : (schurOf (ordLetters S.M) S.A).IsWeightedHomogeneous (ordWeight S.M)
    (occupiedWeight S.A).toNat :=
  isWeightedHomogeneous_det_jtMatrix S.M S.A.row S.A.col

/-- A coefficient of the remainder of `D_t` modulo `T^d - 1` vanishes iff its restriction does. -/
theorem coeff_remainder_eq_zero_iff {d : ℕ} {t : ℕ} (ht : t < S.M) (hdpos : 0 < d) (j : ℕ) :
    (rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X])).coeff j = 0 ↔
      ((rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) %ₘ
        (X ^ d - 1 : E[X])).coeff j = 0 := by
  have hAw := occupiedWeight_pos S.A
  have := coeff_modByMonic_eq_zero_iff (ordWeight S.M) (occupiedWeight S.A + t - S.M).toNat
    (restrictAt p : OrdRing S.M →+* E) (fun x hx => schur_dvd_of_restrictAt_eq_zero p hx)
    (hs_weight S) (by omega) (monic_X_pow_sub_one' (R := ℚ) hdpos)
    (D := rowPoly S.M S.A S.B t) (fun i => coeff_rowPoly_mem S.M (occupiedWeight_eq S) t i) j
  rw [X_pow_sub_one_map_rat] at this
  rw [this, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]

end Remainder

section Spec

variable (hne : p.sigma.Nonempty) {d : ℕ} (hd : 0 < d) (hdg : ¬ d ∣ p.sigma.gcd id)

include hdg

theorem filter_nonempty : (p.sigma.filter fun j : ℕ => ¬ d ∣ j).Nonempty := by
  classical
  by_contra hempty
  apply hdg
  rw [Finset.dvd_gcd_iff]
  intro j hj
  by_contra hjd
  exact hempty ⟨j, Finset.mem_filter.2 ⟨hj, hjd⟩⟩

theorem tStar_mem : tStar p d ∈ p.sigma := by
  classical
  unfold tStar
  rw [dif_pos (filter_nonempty p hdg)]
  exact (Finset.mem_filter.1 (Finset.min'_mem (p.sigma.filter fun j : ℕ => ¬ d ∣ j)
    (filter_nonempty p hdg))).1

theorem tStar_not_dvd : ¬ d ∣ tStar p d := by
  classical
  unfold tStar
  rw [dif_pos (filter_nonempty p hdg)]
  exact (Finset.mem_filter.1 (Finset.min'_mem (p.sigma.filter fun j : ℕ => ¬ d ∣ j)
    (filter_nonempty p hdg))).2

theorem tStar_le {j : ℕ} (hj : j ∈ p.sigma) (hjd : ¬ d ∣ j) : tStar p d ≤ j := by
  classical
  unfold tStar
  rw [dif_pos (filter_nonempty p hdg)]
  exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hj, hjd⟩)

theorem tStar_le_M : tStar p d ≤ S.M := by
  classical
  have := Finset.mem_Icc.1 (Finset.mem_filter.1 (tStar_mem p hdg)).1
  exact this.2

theorem coeff_beta_tStar_ne_zero : PowerSeries.coeff (tStar p d) p.beta ≠ 0 := by
  classical
  exact (Finset.mem_filter.1 (tStar_mem p hdg)).2

include hd

theorem tStar_mod_pos : 0 < tStar p d % d := by
  have := tStar_not_dvd p hdg
  rcases Nat.eq_zero_or_pos (tStar p d % d) with h | h
  · exact absurd (Nat.dvd_of_mod_eq_zero h) this
  · exact h

theorem tStar_mod_lt : tStar p d % d < d := Nat.mod_lt _ hd

/-- The coefficients of `β(Tz) - β(z)` below `t_*` are divisible by `T^d - 1`. -/
theorem dvd_twist_sub_coeff_of_lt {j : ℕ} (hj : j < tStar p d) :
    (X ^ d - 1 : E[X]) ∣ PowerSeries.coeff j (twist p.beta - liftSeries p.beta) := by
  classical
  rw [coeff_twist_sub]
  by_cases hb : PowerSeries.coeff j p.beta = 0
  · rw [hb]; simp
  · rcases Nat.eq_zero_or_pos j with rfl | hj1
    · simp
    · have hjM : j ≤ S.M := by have := tStar_le_M p hdg; omega
      have hjs : j ∈ p.sigma := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, hjM⟩, hb⟩
      have hdj : d ∣ j := by
        by_contra h
        have := tStar_le p hdg hjs h
        omega
      exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_of_dvd hdj) _

/-- At `t_*` the coefficient of `β(Tz) - β(z)` is `[β]_{t_*} (T^v - 1)` modulo `T^d - 1`. -/
theorem dvd_twist_sub_coeff_tStar :
    (X ^ d - 1 : E[X]) ∣ PowerSeries.coeff (tStar p d) (twist p.beta - liftSeries p.beta) -
      Polynomial.C (PowerSeries.coeff (tStar p d) p.beta) * (X ^ (tStar p d % d) - 1) := by
  rw [coeff_twist_sub, ← mul_sub]
  exact dvd_mul_of_dvd_right (X_pow_sub_one_dvd_sub_mod _ _) _

/-- `t_*`-level divisibility for the strict exchange series. -/
theorem dvd_strictW_coeff :
    (∀ t < tStar p d, (X ^ d - 1 : E[X]) ∣ PowerSeries.coeff t (strictW p)) ∧
      (X ^ d - 1 : E[X]) ∣ PowerSeries.coeff (tStar p d) (strictW p) -
        Polynomial.C (PowerSeries.coeff (tStar p d) p.beta) * (X ^ (tStar p d % d) - 1) := by
  obtain ⟨h1, h2⟩ := dvd_coeff_mul_of_lt (X ^ d - 1 : E[X]) (strictP p) _ (constantCoeff_strictP p)
    (fun j hj => dvd_twist_sub_coeff_of_lt p hd hdg hj)
  refine ⟨h1, ?_⟩
  have := dvd_add h2 (dvd_twist_sub_coeff_tStar p hd hdg)
  rwa [sub_add_sub_cancel] at this

/-- `t_* < M`: the coefficient of `z^M` of the strict exchange series vanishes. -/
theorem tStar_lt : tStar p d < S.M := by
  rcases lt_or_eq_of_le (tStar_le_M p hdg) with h | h
  · exact h
  · exfalso
    have hM0 : PowerSeries.coeff (tStar p d) (strictW p) = 0 := by
      rw [h]; exact coeff_strictW_top p
    have h1 := (dvd_strictW_coeff p hd hdg).2
    rw [hM0, zero_sub, dvd_neg] at h1
    have hb := coeff_beta_tStar_ne_zero p hdg
    have hu : IsUnit (Polynomial.C (PowerSeries.coeff (tStar p d) p.beta)) :=
      Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hb)
    have h2 := (hu.dvd_mul_left).1 h1
    have hv0 := tStar_mod_pos p hd hdg
    have hvd := tStar_mod_lt p hd hdg
    have hne0 : (X ^ (tStar p d % d) - 1 : E[X]) ≠ 0 := by
      have := Polynomial.X_pow_sub_C_ne_zero hv0 (1 : E)
      simpa using this
    have := Polynomial.natDegree_le_of_dvd h2 hne0
    rw [show (X ^ d - 1 : E[X]) = X ^ d - C 1 by simp, Polynomial.natDegree_X_pow_sub_C,
      show (X ^ (tStar p d % d) - 1 : E[X]) = X ^ (tStar p d % d) - C 1 by simp,
      Polynomial.natDegree_X_pow_sub_C] at this
    omega

end Spec

/-- `sc:first-rejecting-row`, below `t_*`: the ordinary row polynomials vanish modulo `T^d - 1`. -/
theorem rowPoly_remainder_eq_zero {d : ℕ} (hd : 0 < d) (hdg : ¬ d ∣ p.sigma.gcd id) {t : ℕ}
    (ht : t < tStar p d) :
    rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) = 0 := by
  have htM : t < S.M := lt_trans ht (tStar_lt p hd hdg)
  refine Polynomial.ext fun j => ?_
  rw [Polynomial.coeff_zero, coeff_remainder_eq_zero_iff p htM hd j]
  have hdvd : (X ^ d - 1 : E[X]) ∣ (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) := by
    rw [rowPoly_map_eq_strictW p t htM]
    exact dvd_mul_of_dvd_right ((dvd_strictW_coeff p hd hdg).1 t ht) _
  rw [(Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one' hd)).2 hdvd]
  simp

/-- `sc:first-rejecting-row`, at `t_*`: the remainder of `D_{t_*}` modulo `T^d - 1` is
`c_d (T^v - 1)`, `v = t_* mod d`, with `c_d ≠ 0` restricting to `κ [β]_{t_*}`. -/
theorem rowPoly_tStar_remainder {d : ℕ} (hd : 0 < d) (hdg : ¬ d ∣ p.sigma.gcd id) :
    ∃ c : OrdRing S.M, c ≠ 0 ∧ restrictAt p c = cornerOf p.h S.A * PowerSeries.coeff (tStar p d) p.beta ∧
      rowPoly S.M S.A S.B (tStar p d) %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) =
        Polynomial.C c * (X ^ (tStar p d % d) - 1) := by
  have htM := tStar_lt p hd hdg
  have hv0 := tStar_mod_pos p hd hdg
  have hvd := tStar_mod_lt p hd hdg
  have hk : cornerOf p.h S.A ≠ 0 := p.corner_ne_zero (Or.inl rfl)
  have hb := coeff_beta_tStar_ne_zero p hdg
  have hAw := occupiedWeight_pos S.A
  set t := tStar p d with ht
  set v := t % d with hv
  set r := rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) with hr
  -- the restriction of the remainder
  have hrmap : r.map (restrictAt p : OrdRing S.M →+* E) =
      Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff t p.beta) * (X ^ v - 1 : E[X]) := by
    rw [hr, map_remainder_eq p hd, rowPoly_map_eq_strictW p t htM]
    have hdiff := (dvd_strictW_coeff p hd hdg).2
    have hmod : (Polynomial.C (cornerOf p.h S.A) * PowerSeries.coeff t (strictW p)) %ₘ
        (X ^ d - 1 : E[X]) =
        (Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff t p.beta) *
          (X ^ v - 1 : E[X])) %ₘ (X ^ d - 1 : E[X]) := by
      have hdvd : (X ^ d - 1 : E[X]) ∣
          Polynomial.C (cornerOf p.h S.A) * PowerSeries.coeff t (strictW p) -
            Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff t p.beta) * (X ^ v - 1 : E[X]) := by
        have := dvd_mul_of_dvd_right hdiff (Polynomial.C (cornerOf p.h S.A))
        rw [mul_sub, ← mul_assoc, ← Polynomial.C_mul] at this
        exact this
      have h0 := (Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one' hd)).2 hdvd
      have := (modByMonicHom (X ^ d - 1 : E[X])).map_sub
        (Polynomial.C (cornerOf p.h S.A) * PowerSeries.coeff t (strictW p))
        (Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff t p.beta) * (X ^ v - 1 : E[X]))
      simp only [modByMonicHom_apply] at this
      rw [h0] at this
      exact sub_eq_zero.1 this.symm
    rw [hmod, (Polynomial.modByMonic_eq_self_iff (monic_X_pow_sub_one' hd)).2]
    have hdeg : (Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff t p.beta) *
        (X ^ v - 1 : E[X])).degree < (X ^ d - 1 : E[X]).degree := by
      rw [Polynomial.degree_C_mul (mul_ne_zero hk hb),
        show (X ^ v - 1 : E[X]) = X ^ v - C 1 by simp,
        show (X ^ d - 1 : E[X]) = X ^ d - C 1 by simp,
        Polynomial.degree_X_pow_sub_C hv0, Polynomial.degree_X_pow_sub_C hd]
      exact_mod_cast hvd
    exact hdeg
  have hmap : ∀ a, restrictAt p (r.coeff a) =
      (Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff t p.beta) * (X ^ v - 1 : E[X])).coeff a := by
    intro a
    have := congrArg (fun f => Polynomial.coeff f a) hrmap
    simp only [Polynomial.coeff_map] at this
    exact this
  have hrw : ∀ a, r.coeff a ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ (ordWeight S.M)
      (occupiedWeight S.A + t - S.M).toNat := by
    intro a
    have := coeff_modByMonic_mem (ordWeight S.M) (occupiedWeight S.A + t - S.M).toNat
      (monic_X_pow_sub_one' (R := ℚ) hd) (D := rowPoly S.M S.A S.B t)
      (fun i => coeff_rowPoly_mem S.M (occupiedWeight_eq S) t i) a
    rw [X_pow_sub_one_map_rat] at this
    exact this
  have hinj : ∀ x : OrdRing S.M, x ∈ MvPolynomial.weightedHomogeneousSubmodule ℚ (ordWeight S.M)
      (occupiedWeight S.A + t - S.M).toNat → restrictAt p x = 0 → x = 0 := by
    intro x hx h0
    exact eq_zero_of_map_eq_zero_of_weight_lt (ordWeight S.M) (restrictAt p : OrdRing S.M →+* E)
      (fun x hx => schur_dvd_of_restrictAt_eq_zero p hx) (hs_weight S)
      ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hx) (by omega) h0
  set c := r.coeff v with hc
  have hcv : restrictAt p c = cornerOf p.h S.A * PowerSeries.coeff t p.beta := by
    rw [hc, hmap, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    simp [show v ≠ 0 by omega]
  have hc0 : r.coeff 0 = -c := by
    have hsum : r.coeff 0 + c = 0 := by
      apply hinj _ ((Submodule.add_mem _ (hrw 0) (hrw v)))
      rw [map_add, hmap 0, hcv, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_X_pow, Polynomial.coeff_one]
      simp [show v ≠ 0 by omega, show (0 : ℕ) ≠ v by omega]
    exact eq_neg_of_add_eq_zero_left hsum
  refine ⟨c, ?_, hcv, ?_⟩
  · intro hc'
    rw [hc', map_zero] at hcv
    exact mul_ne_zero hk hb hcv.symm
  · refine Polynomial.ext fun a => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases ha0 : a = 0
    · rw [ha0]
      simp [hc0, show (0 : ℕ) ≠ v by omega]
    · by_cases hav : a = v
      · rw [hav]; simp [hc, show v ≠ 0 by omega]
      · have h0 := hinj _ (hrw a) (by
          rw [hmap a, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_one]
          simp [ha0, hav, Ne.symm ha0])
        rw [h0]
        simp [ha0, hav]

/-- `sc:first-rejecting-row`: for a positive integer `d ∤ g`, with `t_* = min {j ∈ Σ : d ∤ j}` and
`v = t_* mod d`: `t_* < M`, `1 ≤ v < d`, the ordinary row polynomials `D_t` vanish modulo
`T^d - 1` for `t < t_*`, and `D_{t_*} ≡ c_d (T^v - 1)` with `c_d ∈ ℚ[h₁, …, h_M]` nonzero
restricting to `κ [β]_{t_*}` on the graph. -/
theorem first_rejecting_row {d : ℕ} (hd : 0 < d) (hdg : ¬ d ∣ p.sigma.gcd id) :
    tStar p d ∈ p.sigma ∧ ¬ d ∣ tStar p d ∧ tStar p d < S.M ∧
      1 ≤ tStar p d % d ∧ tStar p d % d < d ∧
      (∀ t < tStar p d, rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) = 0) ∧
      ∃ c : OrdRing S.M, c ≠ 0 ∧
        restrictAt p c = cornerOf p.h S.A * PowerSeries.coeff (tStar p d) p.beta ∧
        rowPoly S.M S.A S.B (tStar p d) %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) =
          Polynomial.C c * (X ^ (tStar p d % d) - 1) :=
  ⟨tStar_mem p hdg, tStar_not_dvd p hdg, tStar_lt p hd hdg, tStar_mod_pos p hd hdg,
    tStar_mod_lt p hd hdg, fun _ ht => rowPoly_remainder_eq_zero p hd hdg ht,
    rowPoly_tStar_remainder p hd hdg⟩

/-- The exact gcd refinement of the remark after `sc:first-rejecting-row`: all remainders of the
ordinary row polynomials modulo `T^d - 1` vanish exactly when `d ∣ g`. -/
theorem remainders_zero_iff {d : ℕ} (hd : 0 < d) :
    (∀ t < S.M, rowPoly S.M S.A S.B t %ₘ (X ^ d - 1 : (OrdRing S.M)[X]) = 0) ↔
      d ∣ p.sigma.gcd id := by
  constructor
  · intro H
    by_contra hdg
    obtain ⟨-, -, htM, hv0, hvd, -, c, hc, -, hrem⟩ := first_rejecting_row p hd hdg
    have := H _ htM
    rw [hrem] at this
    have hx : (X ^ (tStar p d % d) - 1 : (OrdRing S.M)[X]) ≠ 0 := by
      have := Polynomial.X_pow_sub_C_ne_zero (show 0 < tStar p d % d by omega) (1 : OrdRing S.M)
      simpa using this
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hc) hx this
  · intro hdg t ht
    rw [Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one' hd)]
    apply X_pow_sub_one_dvd_of_cyclotomic hd
    intro e he hed
    have : e ∣ p.sigma.gcd id := hed.trans hdg
    exact (cyclotomic_dvd_all_rowPoly_iff p he).2 this t ht

end SkewCoframeRigidity.Periods
