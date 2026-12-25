/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Periods/PeriodicGcd.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Periods.Series
import SkewCoframeRigidity.Periods.CyclotomicDvd
import SkewCoframeRigidity.Periods.GcdAssembly

/-!
# The periods measured by strict row replacements

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The periods measured by strict row
replacements» (`thm:periodic-gcd`).

For a point `p` of the graph, a polynomial `P` over `E` divides every restricted row polynomial
`D_t(T)|_{s=0}`, `0 ≤ t < M`, exactly when it divides `T^j - 1` for every `j ∈ Σ`.  The weight
argument transfers divisibility by a monic polynomial with rational coefficients between `D_t`
over `ℚ[h₁, …, h_M]` and its restriction.  Consequently the first nonzero row polynomial is
`D_q = c (T^q - 1)` with `c ≠ 0`, and the monic gcd of the `D_t` over `ℚ(h₁, …, h_M)` is
`T^g - 1`, where `g = gcd Σ`.

Sorry-free.
-/

namespace SkewCoframeRigidity.Periods

open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.Exchange
  Polynomial

variable {n : ℕ} {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- A polynomial over `E` divides every restricted row polynomial exactly when it divides
`T^j - 1` for each `j ∈ Σ`. -/
theorem dvd_rowPoly_map_iff (P : E[X]) :
    (∀ t < S.M, P ∣ (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E)) ↔
      ∀ j ∈ p.sigma, P ∣ (X ^ j - 1 : E[X]) := by
  classical
  have hk : cornerOf p.h S.A ≠ 0 := p.corner_ne_zero (Or.inl rfl)
  have hu : IsUnit (Polynomial.C (cornerOf p.h S.A)) := Polynomial.isUnit_C.2 (isUnit_iff_ne_zero.2 hk)
  have key := dvd_coeff_mul_twist_sub_iff p.beta (strictP p) (constantCoeff_strictP p) P S.M
  change (∀ t ≤ S.M, P ∣ PowerSeries.coeff t (strictW p)) ↔ _ at key
  have hrow : (∀ t < S.M, P ∣ (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E)) ↔
      ∀ t ≤ S.M, P ∣ PowerSeries.coeff t (strictW p) := by
    constructor
    · intro H t ht
      rcases Nat.lt_or_ge t S.M with hlt | hge
      · have := H t hlt
        rwa [rowPoly_map_eq_strictW p t hlt, hu.dvd_mul_left] at this
      · have : t = S.M := le_antisymm ht hge
        subst this
        rw [coeff_strictW_top p]; exact dvd_zero _
    · intro H t ht
      rw [rowPoly_map_eq_strictW p t ht]
      exact dvd_mul_of_dvd_right (H t ht.le) _
  rw [hrow, key]
  constructor
  · intro H j hj
    obtain ⟨hj1, hjne⟩ := Finset.mem_filter.1 hj
    exact H j (Finset.mem_Icc.1 hj1).2 hjne
  · intro H j hjM hne
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · exact H j (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hjpos, hjM⟩, hne⟩)

/-- Divisibility of `D_t` by `Φ_e` in `ℚ[h₁, …, h_M][T]` is detected on the graph: the weight of
`D_t` is `n + t - M < n` for `t < M`, where restriction is injective. -/
theorem cyclotomic_dvd_rowPoly_iff {e : ℕ} (he : 0 < e) {t : ℕ} (ht : t < S.M) :
    cyclotomic e (OrdRing S.M) ∣ rowPoly S.M S.A S.B t ↔
      cyclotomic e E ∣ (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) := by
  have hmonic : (cyclotomic e ℚ).Monic := cyclotomic.monic e ℚ
  have hAw := occupiedWeight_pos S.A
  have hs : (schurOf (ordLetters S.M) S.A).IsWeightedHomogeneous (ordWeight S.M)
      (occupiedWeight S.A).toNat :=
    isWeightedHomogeneous_det_jtMatrix S.M S.A.row S.A.col
  have hmain := dvd_iff_dvd_map_of_weight (ordWeight S.M) (occupiedWeight S.A + t - S.M).toNat
    (restrictAt p : OrdRing S.M →+* E)
    (fun x hx => schur_dvd_of_restrictAt_eq_zero p hx) hs (by omega) hmonic
    (D := rowPoly S.M S.A S.B t)
    (fun i => coeff_rowPoly_mem S.M (occupiedWeight_eq S) t i)
  have e1 : (cyclotomic e ℚ).map (algebraMap ℚ (OrdRing S.M)) = cyclotomic e (OrdRing S.M) :=
    map_cyclotomic e _
  rw [e1, map_cyclotomic] at hmain
  exact hmain

/-- The common cyclotomic divisors of the row polynomials `D_t`, `0 ≤ t < M`, are the `Φ_e` with
`e ∣ g = gcd Σ`. -/
theorem cyclotomic_dvd_all_rowPoly_iff {e : ℕ} (he : 0 < e) :
    (∀ t < S.M, cyclotomic e (OrdRing S.M) ∣ rowPoly S.M S.A S.B t) ↔ e ∣ p.sigma.gcd id := by
  have h1 : (∀ t < S.M, cyclotomic e (OrdRing S.M) ∣ rowPoly S.M S.A S.B t) ↔
      ∀ t < S.M, cyclotomic e E ∣
        (rowPoly S.M S.A S.B t).map (restrictAt p : OrdRing S.M →+* E) :=
    forall₂_congr fun t ht => cyclotomic_dvd_rowPoly_iff p he ht
  rw [h1, dvd_rowPoly_map_iff, Finset.dvd_gcd_iff]
  exact forall₂_congr fun j _ => cyclotomic_dvd_X_pow_sub_one_iff he

section FirstRow

/-- A product with a series of constant coefficient one has the same first nonzero coefficient. -/
theorem coeff_mul_of_lt {R : Type*} [CommRing R] (P Δ : PowerSeries R)
    (hP : PowerSeries.constantCoeff P = 1) {q : ℕ} (hΔ : ∀ j < q, PowerSeries.coeff j Δ = 0) :
    (∀ t < q, PowerSeries.coeff t (P * Δ) = 0) ∧
      PowerSeries.coeff q (P * Δ) = PowerSeries.coeff q Δ := by
  have hP0 : PowerSeries.coeff 0 P = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hP
  refine ⟨fun t ht => ?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    rw [hΔ x.2 (by omega), mul_zero]
  · rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, q)]
    · simp [hP0]
    · intro x hx hne
      have hxs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      have : x.2 < q := by
        rcases Nat.eq_zero_or_pos x.1 with h0 | h0
        · exfalso; apply hne; ext <;> simp <;> omega
        · omega
      rw [hΔ x.2 this, mul_zero]
    · intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)) h

variable (hne : p.sigma.Nonempty)

include hne

theorem q_mem_sigma : p.q ∈ p.sigma := by
  unfold Point.q
  rw [dif_pos hne]; exact Finset.min'_mem _ _

theorem coeff_beta_eq_zero_of_lt {j : ℕ} (hj : j < p.q) (hj1 : 1 ≤ j) :
    PowerSeries.coeff j p.beta = 0 := by
  classical
  by_contra hne'
  have hqmem := q_mem_sigma p hne
  have hjM : j ≤ S.M := by
    have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hqmem).1).2; omega
  have hjmem : j ∈ p.sigma := Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hj1, hjM⟩, hne'⟩
  have : p.q ≤ j := by
    unfold Point.q; rw [dif_pos hne]; exact Finset.min'_le _ _ hjmem
  omega

theorem q_pos : 1 ≤ p.q := by
  classical
  have := Finset.mem_Icc.1 (Finset.mem_filter.1 (q_mem_sigma p hne)).1
  exact this.1

theorem q_le : p.q ≤ S.M := by
  classical
  have := Finset.mem_Icc.1 (Finset.mem_filter.1 (q_mem_sigma p hne)).1
  exact this.2

theorem coeff_beta_q_ne_zero : PowerSeries.coeff p.q p.beta ≠ 0 := by
  classical
  exact (Finset.mem_filter.1 (q_mem_sigma p hne)).2

theorem twist_sub_coeff_eq_zero_of_lt {j : ℕ} (hj : j < p.q) :
    PowerSeries.coeff j (twist p.beta - liftSeries p.beta) = 0 := by
  rw [coeff_twist_sub]
  rcases Nat.eq_zero_or_pos j with rfl | hj1
  · simp
  · rw [coeff_beta_eq_zero_of_lt p hne hj hj1]; simp

/-- The strict exchange series has first nonzero coefficient `[β]_q (T^q - 1)` at `z^q`. -/
theorem strictW_coeff_lt_q : ∀ t < p.q, PowerSeries.coeff t (strictW p) = 0 :=
  (coeff_mul_of_lt (strictP p) _ (constantCoeff_strictP p)
    (fun j hj => twist_sub_coeff_eq_zero_of_lt p hne hj)).1

theorem strictW_coeff_q :
    PowerSeries.coeff p.q (strictW p) =
      Polynomial.C (PowerSeries.coeff p.q p.beta) * (Polynomial.X ^ p.q - 1) := by
  have := (coeff_mul_of_lt (strictP p) _ (constantCoeff_strictP p)
    (fun j hj => twist_sub_coeff_eq_zero_of_lt p hne hj)).2
  change PowerSeries.coeff p.q (strictP p * _) = _ at *
  rw [this, coeff_twist_sub]

/-- `q = min Σ < M`: a difference only at the terminal cannot occur.

**Differs from the paper's route.**  The paper reads this from equal proper coframes recovering
both flags.  Here it follows from the vanishing of the `z^M` coefficient of the strict exchange
series: if `q = M` that coefficient would be `[β]_M (T^M - 1) ≠ 0`. -/
theorem q_lt : p.q < S.M := by
  rcases lt_or_eq_of_le (q_le p hne) with h | h
  · exact h
  · exfalso
    have h1 := strictW_coeff_q p hne
    rw [h, coeff_strictW_top p] at h1
    have h2 := coeff_beta_q_ne_zero p hne
    rw [h] at h2
    have hM : 1 ≤ S.M := by have := q_pos p hne; omega
    have hx : (Polynomial.X ^ S.M - 1 : E[X]) ≠ 0 := by
      intro h0
      have := congrArg (fun f => Polynomial.coeff f S.M) h0
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, show S.M ≠ 0 by omega] at this
    have := mul_eq_zero.1 h1.symm
    rcases this with h3 | h3
    · exact h2 (Polynomial.C_eq_zero.1 h3)
    · exact hx h3

end FirstRow

/-- A coefficient of `D_t` (`t < M`) that vanishes on the graph vanishes: its weight is below that
of `s`. -/
theorem coeff_rowPoly_eq_zero_of_restrict {t : ℕ} (ht : t < S.M) (a : ℕ)
    (h0 : restrictAt p ((rowPoly S.M S.A S.B t).coeff a) = 0) :
    (rowPoly S.M S.A S.B t).coeff a = 0 := by
  have hAw := occupiedWeight_pos S.A
  have hs : (schurOf (ordLetters S.M) S.A).IsWeightedHomogeneous (ordWeight S.M)
      (occupiedWeight S.A).toNat :=
    isWeightedHomogeneous_det_jtMatrix S.M S.A.row S.A.col
  exact eq_zero_of_map_eq_zero_of_weight_lt (ordWeight S.M) (restrictAt p : OrdRing S.M →+* E)
    (fun x hx => schur_dvd_of_restrictAt_eq_zero p hx) hs
    ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1
      (coeff_rowPoly_mem S.M (occupiedWeight_eq S) t a)) (by omega) h0

/-- If `Σ` is empty, every row polynomial `D_t`, `0 ≤ t < M`, vanishes: every polynomial divides
its restriction, in particular `0`, and restriction is injective at weight `n + t - M < n`. -/
theorem rowPoly_eq_zero_of_sigma_eq_empty (h : p.sigma = ∅) {t : ℕ} (ht : t < S.M) :
    rowPoly S.M S.A S.B t = 0 := by
  have h0 := (dvd_rowPoly_map_iff p 0).2 (by simp [h]) t ht
  have hz := zero_dvd_iff.1 h0
  refine Polynomial.ext fun a => ?_
  rw [Polynomial.coeff_zero]
  apply coeff_rowPoly_eq_zero_of_restrict p ht
  have := congrArg (fun f => Polynomial.coeff f a) hz
  simpa [Polynomial.coeff_map] using this

section FirstRow2

variable (hne : p.sigma.Nonempty)

include hne

/-- The row polynomials `D_t` vanish below `q`. -/
theorem rowPoly_eq_zero_of_lt {t : ℕ} (ht : t < p.q) : rowPoly S.M S.A S.B t = 0 := by
  have htM : t < S.M := lt_trans ht (q_lt p hne)
  refine Polynomial.ext fun a => ?_
  rw [Polynomial.coeff_zero]
  apply coeff_rowPoly_eq_zero_of_restrict p htM
  have := congrArg (fun f => Polynomial.coeff f a)
    (rowPoly_map_eq_strictW p t htM)
  simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul] at this
  change (restrictAt p : OrdRing S.M →+* E) _ = 0
  rw [this, strictW_coeff_lt_q p hne t ht]
  simp

/-- The first nonzero row polynomial is `D_q = c (T^q - 1)` with `c ≠ 0`; `c` restricts on the
graph to `κ [β]_q`. -/
theorem rowPoly_q_eq :
    ∃ c : OrdRing S.M, c ≠ 0 ∧ restrictAt p c = cornerOf p.h S.A * PowerSeries.coeff p.q p.beta ∧
      rowPoly S.M S.A S.B p.q = Polynomial.C c * (Polynomial.X ^ p.q - 1) := by
  have hqM := q_lt p hne
  have hqpos := q_pos p hne
  have hk : cornerOf p.h S.A ≠ 0 := p.corner_ne_zero (Or.inl rfl)
  have hmap : ∀ a, restrictAt p ((rowPoly S.M S.A S.B p.q).coeff a) =
      (Polynomial.C (cornerOf p.h S.A * PowerSeries.coeff p.q p.beta) *
        (Polynomial.X ^ p.q - 1 : E[X])).coeff a := by
    intro a
    have := congrArg (fun f => Polynomial.coeff f a) (rowPoly_map_eq_strictW p p.q hqM)
    simp only [Polynomial.coeff_map] at this
    refine this.trans ?_
    rw [Polynomial.coeff_C_mul, strictW_coeff_q p hne, ← Polynomial.coeff_C_mul, ← mul_assoc,
      ← Polynomial.C_mul]
  have hs : (schurOf (ordLetters S.M) S.A).IsWeightedHomogeneous (ordWeight S.M)
      (occupiedWeight S.A).toNat :=
    isWeightedHomogeneous_det_jtMatrix S.M S.A.row S.A.col
  have hAw := occupiedWeight_pos S.A
  set c := (rowPoly S.M S.A S.B p.q).coeff p.q with hc
  have hcq : restrictAt p c = cornerOf p.h S.A * PowerSeries.coeff p.q p.beta := by
    rw [hc, hmap, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_one]
    simp [show p.q ≠ 0 by omega]
  have hc0 : (rowPoly S.M S.A S.B p.q).coeff 0 = -c := by
    have hsum : (rowPoly S.M S.A S.B p.q).coeff 0 + c = 0 := by
      apply eq_zero_of_map_eq_zero_of_weight_lt (ordWeight S.M)
        (restrictAt p : OrdRing S.M →+* E)
        (fun x hx => schur_dvd_of_restrictAt_eq_zero p hx)
        hs (m := (occupiedWeight S.A + p.q - S.M).toNat)
      · have h1 := (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1
          (coeff_rowPoly_mem S.M (occupiedWeight_eq S) p.q 0)
        have h2 := (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1
          (coeff_rowPoly_mem S.M (occupiedWeight_eq S) p.q p.q)
        exact h1.add h2
      · omega
      · have hz : restrictAt p ((rowPoly S.M S.A S.B p.q).coeff 0 + c) = 0 := by
          rw [map_add, hmap 0, hcq, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
            Polynomial.coeff_X_pow, Polynomial.coeff_one]
          simp [show p.q ≠ 0 by omega, show (0 : ℕ) ≠ p.q by omega]
        exact hz
    exact eq_neg_of_add_eq_zero_left hsum
  refine ⟨c, ?_, hcq, ?_⟩
  · intro hc'
    rw [hc', map_zero] at hcq
    exact mul_ne_zero hk (coeff_beta_q_ne_zero p hne) hcq.symm
  · refine Polynomial.ext fun a => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
    by_cases ha0 : a = 0
    · rw [ha0]
      simp [hc0, show (0 : ℕ) ≠ p.q by omega]
    · by_cases haq : a = p.q
      · rw [haq]; simp [hc, show p.q ≠ 0 by omega]
      · have h0 := coeff_rowPoly_eq_zero_of_restrict p hqM a (by
          rw [hmap a, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
            Polynomial.coeff_one]
          simp [ha0, haq, Ne.symm ha0])
        rw [h0]
        simp [ha0, haq, Ne.symm ha0]

theorem gcd_pos : 0 < p.sigma.gcd id := by
  have h1 : p.sigma.gcd id ∣ p.q := Finset.gcd_dvd (f := id) (q_mem_sigma p hne)
  exact Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at h1
    have := zero_dvd_iff.1 h1
    have := q_pos p hne
    omega

theorem gcd_dvd_q : p.sigma.gcd id ∣ p.q := Finset.gcd_dvd (f := id) (q_mem_sigma p hne)

/-- The first nonzero row polynomial for a nonempty `Σ`: `D_t = 0` for `t < q` and
`D_q = c (T^q - 1)` with `c ≠ 0`, so `D_q ≠ 0`. -/
theorem first_nonzero_rowPoly_of_nonempty :
    (∀ t < p.q, rowPoly S.M S.A S.B t = 0) ∧ rowPoly S.M S.A S.B p.q ≠ 0 := by
  refine ⟨fun t ht => rowPoly_eq_zero_of_lt p hne ht, ?_⟩
  obtain ⟨c, hc, -, hD⟩ := rowPoly_q_eq p hne
  rw [hD]
  intro h0
  have := congrArg (fun f => Polynomial.coeff f p.q) h0
  simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_one,
    show p.q ≠ 0 by have := q_pos p hne; omega, hc] at this

/-- The gcd formula for a nonempty `Σ`: over the fraction field of `ℚ[h₁, …, h_M]`, `T^g - 1`
divides every `D_t` and every common divisor of the `D_t` divides `T^g - 1`. -/
theorem periodic_gcd_of_nonempty {F : Type*} [Field F] [Algebra (OrdRing S.M) F]
    [IsFractionRing (OrdRing S.M) F] :
    (∀ t < S.M, (X ^ p.sigma.gcd id - 1 : F[X]) ∣
        (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F)) ∧
      ∀ P : F[X], (∀ t < S.M, P ∣ (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F)) →
        P ∣ X ^ p.sigma.gcd id - 1 := by
  obtain ⟨c, hc, -, hD⟩ := rowPoly_q_eq p hne
  exact gcd_cyclotomic_family (fun t => rowPoly S.M S.A S.B t) S.M p.q (p.sigma.gcd id) c hc
    (gcd_pos p hne) (gcd_dvd_q p hne) (q_pos p hne) (q_lt p hne) hD
    (fun e he => cyclotomic_dvd_all_rowPoly_iff p he)

/-- The normalized-gcd form of the gcd formula for a nonempty `Σ`: the monic gcd of the
`D_t`, `0 ≤ t < M`, over `ℚ(h₁, …, h_M)` is `T^g - 1`. -/
theorem periodic_gcd_eq_of_nonempty {F : Type*} [Field F] [DecidableEq F] [Algebra (OrdRing S.M) F]
    [IsFractionRing (OrdRing S.M) F] :
    (Finset.range S.M).gcd (fun t => (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F)) =
      (X ^ p.sigma.gcd id - 1 : F[X]) := by
  obtain ⟨h1, h2⟩ := periodic_gcd_of_nonempty p hne (F := F)
  have hg := gcd_pos p hne
  have hmon : (X ^ p.sigma.gcd id - 1 : F[X]).Monic := by
    rw [show (X ^ p.sigma.gcd id - 1 : F[X]) = X ^ p.sigma.gcd id - C 1 by simp]
    exact Polynomial.monic_X_pow_sub_C 1 hg.ne'
  apply dvd_antisymm_of_normalize_eq (Finset.normalize_gcd) (hmon.normalize_eq_self)
  · exact h2 _ (fun t ht => Finset.gcd_dvd (Finset.mem_range.2 ht))
  · exact Finset.dvd_gcd fun t ht => h1 t (Finset.mem_range.1 ht)

end FirstRow2

/-- `p.sigma = ∅` exactly when every row polynomial `D_t`, `0 ≤ t < M`, vanishes. -/
theorem sigma_eq_empty_iff_rowPoly_eq_zero :
    p.sigma = ∅ ↔ ∀ t < S.M, rowPoly S.M S.A S.B t = 0 := by
  constructor
  · intro h t ht; exact rowPoly_eq_zero_of_sigma_eq_empty p h ht
  · intro H
    by_contra hs
    have hne : p.sigma.Nonempty := Finset.nonempty_iff_ne_empty.2 hs
    exact (first_nonzero_rowPoly_of_nonempty p hne).2 (H _ (q_lt p hne))

/-- `thm:periodic-gcd`, the first nonzero row polynomial: `D_t = 0` for `t < q`; if `Σ` is nonempty
then `D_q = c (T^q - 1)` with `c ≠ 0`, so `D_q ≠ 0`; and `Σ = ∅` exactly when all `D_t` vanish
(`A = B` included). -/
theorem first_nonzero_rowPoly :
    (∀ t < p.q, rowPoly S.M S.A S.B t = 0) ∧
      (p.sigma.Nonempty → rowPoly S.M S.A S.B p.q ≠ 0) ∧
      (p.sigma = ∅ ↔ ∀ t < S.M, rowPoly S.M S.A S.B t = 0) := by
  refine ⟨fun t ht => ?_, fun hne => (first_nonzero_rowPoly_of_nonempty p hne).2,
    sigma_eq_empty_iff_rowPoly_eq_zero p⟩
  by_cases hs : p.sigma = ∅
  · have : p.q = 0 := by unfold Point.q; simp [hs]
    omega
  · exact rowPoly_eq_zero_of_lt p (Finset.nonempty_iff_ne_empty.2 hs) ht

/-- `thm:periodic-gcd`, the gcd formula: over the fraction field of `ℚ[h₁, …, h_M]`, `T^g - 1`
divides every `D_t`, `0 ≤ t < M`, and every common divisor of the `D_t` divides `T^g - 1`, where
`g = gcd Σ` (`g = 0` for `Σ = ∅`, where all `D_t` vanish).

For each cyclotomic factor `Φ_e` of `T^q - 1`, apply weight injectivity to the
rational remainder of `D_t` modulo `Φ_e`.  No constant extension is needed. -/
theorem periodic_gcd {F : Type*} [Field F] [Algebra (OrdRing S.M) F]
    [IsFractionRing (OrdRing S.M) F] :
    (∀ t < S.M, (X ^ p.sigma.gcd id - 1 : F[X]) ∣
        (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F)) ∧
      ∀ P : F[X], (∀ t < S.M, P ∣ (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F)) →
        P ∣ X ^ p.sigma.gcd id - 1 := by
  by_cases hs : p.sigma = ∅
  · have hz : ∀ t < S.M, (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F) = 0 :=
      fun t ht => by rw [rowPoly_eq_zero_of_sigma_eq_empty p hs ht, Polynomial.map_zero]
    simp only [hs, Finset.gcd_empty, pow_zero, sub_self]
    exact ⟨fun t ht => by rw [hz t ht], fun P _ => dvd_zero P⟩
  · exact periodic_gcd_of_nonempty p (Finset.nonempty_iff_ne_empty.2 hs)

/-- `thm:periodic-gcd`, the gcd formula in the form of the normalized gcd: the monic gcd of the
`D_t`, `0 ≤ t < M`, over `ℚ(h₁, …, h_M)` is `T^g - 1` (both sides are `0` for `Σ = ∅`). -/
theorem periodic_gcd_eq {F : Type*} [Field F] [DecidableEq F] [Algebra (OrdRing S.M) F]
    [IsFractionRing (OrdRing S.M) F] :
    (Finset.range S.M).gcd (fun t => (rowPoly S.M S.A S.B t).map (algebraMap (OrdRing S.M) F)) =
      (X ^ p.sigma.gcd id - 1 : F[X]) := by
  by_cases hs : p.sigma = ∅
  · simp only [hs, Finset.gcd_empty, pow_zero, sub_self]
    rw [Finset.gcd_eq_zero_iff]
    intro t ht
    rw [rowPoly_eq_zero_of_sigma_eq_empty p hs (Finset.mem_range.1 ht), Polynomial.map_zero]
  · exact periodic_gcd_eq_of_nonempty p (Finset.nonempty_iff_ne_empty.2 hs)

end SkewCoframeRigidity.Periods
