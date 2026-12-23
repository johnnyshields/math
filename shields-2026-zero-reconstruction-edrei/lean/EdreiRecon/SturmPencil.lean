/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.TSystem
import EdreiRecon.DualJacobiTrudi
import EdreiRecon.MobiusPositivity
import EdreiRecon.ReversedPolynomial
import Shields.Analysis.Polynomial.Sturm

/-!
# Real-rootedness of the rank-one pencil, from the T-system

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §3 (`thm:power-sums`): that every zero
of `Q_n` is real and lies in `(0,1)`.

The paper quotes this from Brändén and Leite, and `ReversedPolynomial` carries it as the
hypothesis `hroot`.  It does not have to be quoted.  What produces it here is the T-system
`eq:app-T-system` together with `Shields.IsSturmFamily`, and the route needs neither the
Brändén--Leite machinery nor a three-term recurrence -- which matters, because
`prop:Jacobi-no-go` in this very paper rules a three-term recurrence *out*.

## The sign relation

`Shields.IsSturmFamily` asks for one interior condition: at a zero of one member, the two
neighbors take values of opposite sign.  Desnanot--Jacobi supplies exactly that.  At size `n`
and shift `1`, `TSystem.t_system` reads

  `𝒟_{n,1}² = 𝒟_{n,0} · 𝒟_{n,2} + 𝒟_{n-1,1} · 𝒟_{n+1,1}`,

so at a zero of `𝒟_{n,1}` the two neighbors multiply to `-𝒟_{n,0} · 𝒟_{n,2}`.  Two facts make
that negative:

* `candMinor_shift_zero` -- the shift-zero minor is **exactly `1`**, the matrix being upper
  triangular with `c_0 = 1` on the diagonal.  No hypothesis at all.
* `candMinor_shift_two_pos` -- the shift-two minor is positive on `(0,1)` whenever
  `Δ_{n,2} > 0`, because `𝒟_{n,2}(p) = pⁿ · (det(T_{n,2} + qS_n²))|_{q = (1-p)/p}` and
  `MobiusPositivity.coeff_mixedStaircasePoly_nonneg` makes every coefficient of that polynomial
  nonnegative for a totally nonnegative symbol, so its value at `q > 0` is at least its constant
  term `Δ_{n,2}`.

So the interior sign relation is Desnanot--Jacobi plus rank-two survival, and nothing else.

## Main statements

* `Shields.IsSturmFamily`-facing: `toda_candMinor` is the sign relation on the minors and
  `toda_normQPoly` transports it to the normalized `Q_n`, the factor `p d₁ⁿ` of `eq:Qn` being
  positive on `(0,1)`.

Sorry-free.
-/

open Polynomial

namespace EdreiRecon

/-! ## The two shift-neighbors -/

section ShiftZero

variable {R : Type*} [CommRing R]

/-- **The shift-zero minor is `1`.**  `candMatrix p d 0 n` is upper triangular -- the guard
`0 + j < i` kills everything below the diagonal -- and its diagonal entries are all
`c_0 = 1`. -/
theorem candMinor_shift_zero (p : R) (d : ℕ → R) (n : ℕ) : candMinor p d 0 n = 1 := by
  classical
  rw [candMinor]
  have hblock : ∀ i j : Fin n, j < i → candMatrix p d 0 n i j = 0 := by
    intro i j hij
    simp only [candMatrix, Matrix.of_apply, zero_add]
    exact ite_eq_left (by exact_mod_cast hij)
  rw [Matrix.det_of_isUpperTriangular hblock]
  have hdiag : ∀ i : Fin n, candMatrix p d 0 n i i = 1 := by
    intro i
    simp only [candMatrix, Matrix.of_apply, zero_add]
    rw [ite_eq_right (by omega), Nat.sub_self, candCoeff_zero]
  rw [Finset.prod_congr rfl fun i _ => hdiag i, Finset.prod_const_one]

end ShiftZero

/-! ## The shift-two neighbor is positive -/

section ShiftTwo

/-- A polynomial with nonnegative coefficients is at least its constant term at any `q ≥ 0`. -/
private theorem coeff_zero_le_eval {P : Polynomial ℝ} (hc : ∀ i, 0 ≤ P.coeff i) {q : ℝ}
    (hq : 0 ≤ q) : P.coeff 0 ≤ P.eval q := by
  rw [Polynomial.eval_eq_sum_range]
  have h0 : P.coeff 0 = P.coeff 0 * q ^ 0 := by simp
  rw [h0]
  refine Finset.single_le_sum (f := fun i => P.coeff i * q ^ i) (fun i _ => ?_) ?_
  · exact mul_nonneg (hc i) (pow_nonneg hq i)
  · exact Finset.mem_range.2 (Nat.succ_pos _)

/-- **The shift-two pencil minor is positive on `(0,1)`.**

`𝒟_{n,2}(p) = pⁿ · det(T_{n,2} + qS_n²)` at `q = (1-p)/p > 0`, and for a totally nonnegative
symbol every coefficient of that polynomial in `q` is nonnegative
(`coeff_mixedStaircasePoly_nonneg`), so its value is at least its constant term `Δ_{n,2}`.
Rank-two survival at degree `n` is therefore all that is needed. -/
theorem candMinor_shift_two_pos {d : ℕ → ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d))) {n : ℕ}
    (hΔ : 0 < toeplitzMinor (extendZ d) n 2) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    0 < candMinor p d 2 n := by
  set q : ℝ := (1 - p) / p with hq
  have hqpos : 0 < q := div_pos (by linarith) hp0
  -- the pencil in the paper's orientation, with `p` factored out
  have hsplit : pencil (extendZ d) n 2 p = p • mixedStaircase (extendZ d) q n := by
    rw [pencil, mixedStaircase, smul_add, smul_smul, hq, mul_div_cancel₀ _ hp0.ne']
  have hdet : candMinor p d 2 n = p ^ n * (mixedStaircasePoly (extendZ d) n).eval q := by
    rw [candMinor, candMatrix_eq_transpose p d hd0, Matrix.det_transpose,
      pencilWindowTr_eq_transpose, Matrix.det_transpose, hsplit, Matrix.det_smul,
      mixedStaircasePoly_eval, Fintype.card_fin]
  rw [hdet]
  have hge : toeplitzMinor (extendZ d) n 2 ≤ (mixedStaircasePoly (extendZ d) n).eval q := by
    have h := coeff_zero_le_eval (P := mixedStaircasePoly (extendZ d) n)
      (fun i => coeff_mixedStaircasePoly_nonneg hTN n i) hqpos.le
    rwa [coeff_zero_mixedStaircasePoly] at h
  have : 0 < (mixedStaircasePoly (extendZ d) n).eval q := lt_of_lt_of_le hΔ hge
  positivity

end ShiftTwo

/-! ## The interior sign relation -/

section Toda

/-- **The T-system as a sign relation on the pencil minors.**  At a zero of `𝒟_{n,1}` the two
size-neighbors take values of opposite sign, provided the shift-two minor is positive.

This is `eq:app-T-system` read at shift `1`, with the shift-zero minor evaluated to `1`. -/
theorem toda_candMinor {d : ℕ → ℝ} {p : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hz : candMinor p d 1 n = 0) (hpos : 0 < candMinor p d 2 n) :
    candMinor p d 1 (n - 1) * candMinor p d 1 (n + 1) < 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ht := t_system (candCoeffZ p d) m (1 : ℤ)
  -- translate every minor into `candMinor`
  have e0 : toeplitzMinor (candCoeffZ p d) (m + 1) ((1 : ℤ) - 1) = candMinor p d 0 (m + 1) := by
    rw [show (1 : ℤ) - 1 = ((0 : ℕ) : ℤ) by norm_num, toeplitzMinor_candCoeffZ]
  have e1 : toeplitzMinor (candCoeffZ p d) (m + 1) (1 : ℤ) = candMinor p d 1 (m + 1) := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, toeplitzMinor_candCoeffZ]
  have e2 : toeplitzMinor (candCoeffZ p d) (m + 1) ((1 : ℤ) + 1) = candMinor p d 2 (m + 1) := by
    rw [show (1 : ℤ) + 1 = ((2 : ℕ) : ℤ) by norm_num, toeplitzMinor_candCoeffZ]
  have e3 : toeplitzMinor (candCoeffZ p d) m (1 : ℤ) = candMinor p d 1 m := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, toeplitzMinor_candCoeffZ]
  have e4 : toeplitzMinor (candCoeffZ p d) (m + 2) (1 : ℤ) = candMinor p d 1 (m + 2) := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, toeplitzMinor_candCoeffZ]
  rw [e0, e1, e2, e3, e4, candMinor_shift_zero, one_mul] at ht
  simp only [Nat.add_sub_cancel]
  -- `0 = 𝒟_{n,2} + 𝒟_{n-1,1} 𝒟_{n+1,1}`
  rw [hz] at ht
  nlinarith [ht, hpos]

end Toda


/-! ## The Sturm family, and real-rootedness -/

section Family

/-- **The rank-one pencil is a Sturm family on `(0,1)`.**

Everything interior is the T-system: `toda` is `toda_candMinor`, whose two inputs are
`candMinor_shift_zero` (free) and `candMinor_shift_two_pos` (rank-two survival plus total
nonnegativity).  Nothing about a three-term recurrence enters, which is what makes this
compatible with `prop:Jacobi-no-go`.

`hbridge` is `eq:Qn`, `B_n(p) = p d₁ⁿ Q_n(p)`, in the only form the argument consumes: at an
interior point the minor and the normalized polynomial differ by a **positive** factor, so they
vanish together and their signs agree.  `hleft` and `hright` are the endpoint signs, which for
the paper's family are `Q_n(0) = (-1)^{n-1} d_n/d₁ⁿ` and `Q_n(1) = Δ_{n,1}/d₁ⁿ`. -/
theorem isSturmFamily_of_candMinor {d : ℕ → ℝ} {Q : ℕ → Polynomial ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hΔ : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2)
    (hdeg : ∀ m, (Q m).natDegree = m)
    (hbridge : ∀ (m : ℕ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ w : ℝ, 0 < w ∧ candMinor x d 1 (m + 1) = w * (Q m).eval x)
    (hleft : ∀ m, 0 < (-1 : ℝ) ^ m * (Q m).eval 0)
    (hright : ∀ m, 0 < (Q m).eval 1) :
    Shields.IsSturmFamily Q 0 1 where
  lt := zero_lt_one
  degree := hdeg
  toda := by
    intro m hm x hx hzero
    obtain ⟨w, hw, hwe⟩ := hbridge m x hx
    obtain ⟨w1, hw1, hwe1⟩ := hbridge (m + 1) x hx
    obtain ⟨w0, hw0, hwe0⟩ := hbridge (m - 1) x hx
    rw [show m - 1 + 1 = m from by omega] at hwe0
    have hz : candMinor x d 1 (m + 1) = 0 := by rw [hwe, hzero, mul_zero]
    have hpos := candMinor_shift_two_pos hd0 hTN (hΔ (m + 1) (by omega)) hx.1 hx.2
    have ht := toda_candMinor (n := m + 1) (by omega) hz hpos
    simp only [Nat.add_sub_cancel] at ht
    rw [hwe0, hwe1] at ht
    -- `w0 · Q_{m-1}(x) · w1 · Q_{m+1}(x) < 0` with both weights positive
    nlinarith [ht, hw0, hw1, mul_pos hw0 hw1]
  left := hleft
  right := hright

/-- **`thm:power-sums`' real-rootedness, proved rather than quoted.**  Under total nonnegativity
and rank-two survival, `Q m` has exactly `m` roots -- so it splits over `ℝ` -- and they are
simple and lie in the open interval `(0,1)`.

This is what `ReversedPolynomial` carries as `hroot`, and what the paper takes from Brändén and
Leite.  The route here is `eq:app-T-system` and nothing else. -/
theorem exists_sturmRoots_of_candMinor {d : ℕ → ℝ} {Q : ℕ → Polynomial ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hΔ : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2)
    (hdeg : ∀ m, (Q m).natDegree = m)
    (hbridge : ∀ (m : ℕ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ w : ℝ, 0 < w ∧ candMinor x d 1 (m + 1) = w * (Q m).eval x)
    (hleft : ∀ m, 0 < (-1 : ℝ) ^ m * (Q m).eval 0)
    (hright : ∀ m, 0 < (Q m).eval 1) (m : ℕ) :
    ∃ x : Fin m → ℝ, Shields.IsSturmRoots Q 0 1 m x :=
  Shields.exists_isSturmRoots
    (isSturmFamily_of_candMinor hd0 hTN hΔ hdeg hbridge hleft hright) m

/-- The root count, which is real-rootedness in the form a factorization consumes. -/
theorem card_roots_of_candMinor {d : ℕ → ℝ} {Q : ℕ → Polynomial ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hΔ : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2)
    (hdeg : ∀ m, (Q m).natDegree = m)
    (hbridge : ∀ (m : ℕ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ w : ℝ, 0 < w ∧ candMinor x d 1 (m + 1) = w * (Q m).eval x)
    (hleft : ∀ m, 0 < (-1 : ℝ) ^ m * (Q m).eval 0)
    (hright : ∀ m, 0 < (Q m).eval 1) (m : ℕ) :
    Multiset.card (Q m).roots = m :=
  Shields.IsSturmFamily.card_roots
    (isSturmFamily_of_candMinor hd0 hTN hΔ hdeg hbridge hleft hright) m

/-- **Consecutive members strictly interlace**, which the Sturm family delivers for free and
which no route through Brändén--Leite supplies. -/
theorem exists_strict_interlacing_of_candMinor {d : ℕ → ℝ} {Q : ℕ → Polynomial ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hΔ : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2)
    (hdeg : ∀ m, (Q m).natDegree = m)
    (hbridge : ∀ (m : ℕ) (x : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ w : ℝ, 0 < w ∧ candMinor x d 1 (m + 1) = w * (Q m).eval x)
    (hleft : ∀ m, 0 < (-1 : ℝ) ^ m * (Q m).eval 0)
    (hright : ∀ m, 0 < (Q m).eval 1) (m : ℕ) :
    ∃ (x : Fin m → ℝ) (z : Fin (m + 1) → ℝ),
      Shields.IsSturmRoots Q 0 1 m x ∧ Shields.IsSturmRoots Q 0 1 (m + 1) z ∧
        ∀ i : Fin m, z i.castSucc < x i ∧ x i < z i.succ :=
  Shields.exists_strict_interlacing
    (isSturmFamily_of_candMinor hd0 hTN hΔ hdeg hbridge hleft hright) m

end Family

/-! ## `eq:Qn` at a real spectral parameter, and the endpoint signs -/

section Bridge

/-- `[t^n](h^n) = ([t^1]h)^n` for a series of order at least one.  Writing `h = X g`, the
coefficient of `t^n` in `X^n g^n` is `g(0)^n`, and `g(0) = [t^1]h`.  This is what makes the
normalized `Q_n` **monic**. -/
theorem coeff_self_pow {R : Type*} [CommRing R] {h : PowerSeries R}
    (hh : PowerSeries.constantCoeff h = 0) (n : ℕ) :
    PowerSeries.coeff n (h ^ n) = PowerSeries.coeff 1 h ^ n := by
  obtain ⟨g, hg⟩ : (PowerSeries.X : PowerSeries R) ∣ h := PowerSeries.X_dvd_iff.mpr hh
  have hg1 : PowerSeries.coeff 1 h = PowerSeries.constantCoeff g := by
    have hx := PowerSeries.coeff_X_pow_mul' g 1 1
    rw [ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hx
    rw [hg, ← pow_one (PowerSeries.X : PowerSeries R), hx]
  have hpow : PowerSeries.coeff n (h ^ n) = PowerSeries.constantCoeff (g ^ n) := by
    have hx := PowerSeries.coeff_X_pow_mul' (g ^ n) n n
    rw [ite_eq_left le_rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at hx
    rw [hg, mul_pow, hx]
  rw [hpow, hg1, map_pow]

/-- `Q_n` evaluated at a point of the coefficient ring. -/
theorem eval_normQPoly {A : Type*} [CommRing A] (h : PowerSeries A) (e : A) (n : ℕ) (p : A) :
    (normQPoly h e n).eval p
      = ∑ i ∈ Finset.range n, e ^ n * PowerSeries.coeff n (h ^ (i + 1)) * p ^ i := by
  rw [normQPoly, Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_monomial]

/-- **`eq:Qn` at a real spectral parameter**, `𝒟_{n,1}(p) = p d₁ⁿ Q_n(p)`.

`ReversedPolynomial.pencilCoeff_eq_normQPoly` is the same identity over the parameter ring
`A[p]`; specializing a polynomial identity is not what is wanted here, because the Sturm
argument reads the minor at a *real* `p`.  So the chain is walked directly:
`candMinor_one` puts the `n × n` minor on the pencil coefficient `B_n`,
`Reflection.pencilCoeff_eq_mul` divides out `p`, and `Reflection.redB_eq_sum` expands what is
left as `∑_{i<n} p^i [t^n]h^{i+1}`, which is `coeff_normQPoly` scaled by `d₁ⁿ`. -/
theorem candMinor_one_eq_normQPoly {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) {n : ℕ} (hn : n ≠ 0) (p : ℝ) :
    candMinor p d 1 n = p * d 1 ^ n * (normQPoly (hSeries d) (d 1)⁻¹ n).eval p := by
  have hinv : d 1 ^ n * (d 1)⁻¹ ^ n = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hd1, one_pow]
  have hsum : d 1 ^ n * (normQPoly (hSeries d) (d 1)⁻¹ n).eval p
      = ∑ i ∈ Finset.range n, p ^ i * PowerSeries.coeff n (hSeries d ^ (i + 1)) := by
    rw [eval_normQPoly, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hterm : d 1 ^ n * ((d 1)⁻¹ ^ n * PowerSeries.coeff n (hSeries d ^ (i + 1)) * p ^ i)
        = d 1 ^ n * (d 1)⁻¹ ^ n * (p ^ i * PowerSeries.coeff n (hSeries d ^ (i + 1))) := by
      ring
    rw [hterm, hinv, one_mul]
  rw [candMinor_one, pencilCoeff_eq_mul (constantCoeff_hSeries d) p hn,
    redB_eq_sum (constantCoeff_hSeries d) p n, ← hsum]
  ring

/-- The top coefficient of `Q_{m+1}` is `1`: `[t^{m+1}](h^{m+1}) = d₁^{m+1}` by
`coeff_self_pow`, which the normalizer `d₁^{-(m+1)}` cancels exactly. -/
private theorem coeff_normQPoly_top {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) (m : ℕ) :
    (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).coeff m = 1 := by
  have hc1 : PowerSeries.coeff 1 (hSeries d) = d 1 := by
    rw [coeff_hSeries, ite_eq_right (one_ne_zero : ¬ (1 : ℕ) = 0)]
    norm_num
  rw [coeff_normQPoly, ite_eq_left (by omega), coeff_self_pow (constantCoeff_hSeries d) (m + 1),
    hc1, ← mul_pow, inv_mul_cancel₀ hd1, one_pow]

/-- `Q_{m+1}` has degree exactly `m`, the degree condition of a Sturm family. -/
private theorem natDegree_normQPoly {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) (m : ℕ) :
    (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).natDegree = m := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rw [coeff_normQPoly, ite_eq_right (by omega)]
  · rw [coeff_normQPoly_top hd1]
    exact one_ne_zero

/-- **`Q_n(0) = (-1)^{n-1} d_n/d₁ⁿ`.**  The constant term reads `[t^n]h^1 = (-1)^{n+1}d_n`. -/
private theorem eval_zero_normQPoly {d : ℕ → ℝ} (m : ℕ) :
    (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 0
      = (d 1)⁻¹ ^ (m + 1) * ((-1 : ℝ) ^ (m + 1 + 1) * d (m + 1)) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_normQPoly, ite_eq_left (by omega), zero_add,
    pow_one, coeff_hSeries, ite_eq_right (by omega : ¬ m + 1 = 0)]

/-- At `p = 1` the deformed coefficients `c_m(1)` are the symbol's own, so the rank-one pencil
minor is the staircase block `Δ_{n,1}` of `eq:pencil-matrix`. -/
theorem candCoeffZ_one {R : Type*} [CommRing R] {d : ℕ → R} (hd0 : d 0 = 1) :
    candCoeffZ (1 : R) d = extendZ d := by
  funext m
  simp only [candCoeffZ, extendZ]
  by_cases h : m < 0
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    rcases eq_or_ne m.toNat 0 with h0 | h0
    · rw [h0, candCoeff_zero, hd0]
    · rw [candCoeff_of_pos _ _ (by omega), one_mul]

theorem candMinor_one_one {R : Type*} [CommRing R] {d : ℕ → R} (hd0 : d 0 = 1) (n : ℕ) :
    candMinor (1 : R) d 1 n = toeplitzMinor (extendZ d) n 1 := by
  rw [← toeplitzMinor_candCoeffZ (1 : R) d 1 n, candCoeffZ_one hd0, Nat.cast_one]

/-- **`Q_n(1) = Δ_{n,1}/d₁ⁿ`.**  `eq:Qn` at `p = 1`, where the minor is the staircase block. -/
private theorem eval_one_normQPoly {d : ℕ → ℝ} (hd0 : d 0 = 1) (hd1 : d 1 ≠ 0) (m : ℕ) :
    (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 1
      = (d 1)⁻¹ ^ (m + 1) * toeplitzMinor (extendZ d) (m + 1) 1 := by
  have h := candMinor_one_eq_normQPoly hd1 (n := m + 1) (by omega) 1
  rw [candMinor_one_one hd0] at h
  have hinv : (d 1)⁻¹ ^ (m + 1) * d 1 ^ (m + 1) = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hd1, one_pow]
  calc (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 1
      = (d 1)⁻¹ ^ (m + 1) * d 1 ^ (m + 1)
          * (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 1 := by rw [hinv, one_mul]
    _ = (d 1)⁻¹ ^ (m + 1)
          * (1 * d 1 ^ (m + 1) * (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 1) := by ring
    _ = (d 1)⁻¹ ^ (m + 1) * toeplitzMinor (extendZ d) (m + 1) 1 := by rw [← h]

end Bridge

/-! ## `thm:power-sums`' real-rootedness, unconditionally -/

section RootLocalization

/-- The family `eq:Qn` normalizes, indexed by its own degree: `sturmQ d m = Q_{m+1}`. -/
noncomputable def sturmQ (d : ℕ → ℝ) (m : ℕ) : Polynomial ℝ :=
  normQPoly (hSeries d) (d 1)⁻¹ (m + 1)

theorem natDegree_sturmQ {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) (m : ℕ) : (sturmQ d m).natDegree = m :=
  natDegree_normQPoly hd1 m

/-- `Q_{m+1}` is **monic**: `coeff_self_pow` puts `d₁^{m+1}` in the top slot and the normalizer
cancels it. -/
theorem monic_sturmQ {d : ℕ → ℝ} (hd1 : d 1 ≠ 0) (m : ℕ) : (sturmQ d m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_sturmQ hd1]
  exact coeff_normQPoly_top hd1 m

/-- **The normalized pencil polynomials are a Sturm family on `(0,1)`.**

Every hypothesis is a positivity statement about minors of the symbol's Toeplitz matrix, and
none of them is a statement about where the zeros are:

* `hTN` -- total nonnegativity, `thm:transfer`'s standing hypothesis;
* `hd` -- `d_n > 0`, which is `toeplitzMinor (extendZ d) 1 n > 0`, rank-one survival at every
  shift.  It is what makes the left endpoint sign *strict*, and it cannot be dropped: at
  `f(t) = 1 - t` one has `Δ_{n,1} > 0` while `d_2 = 0`, and `Q_1` acquires a zero at the
  endpoint `0`;
* `hΔ1` -- `Δ_{n,1} > 0`, giving the right endpoint sign;
* `hΔ2` -- `Δ_{n,2} > 0`, rank-two survival, which is what `toda_candMinor` consumes.

`hΔ1` at `n = 1` is `d₁ > 0`, so the normalizer is legitimate without a separate hypothesis. -/
theorem isSturmFamily_sturmQ {d : ℕ → ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hd : ∀ n, 1 ≤ n → 0 < d n)
    (hΔ1 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 1)
    (hΔ2 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2) :
    Shields.IsSturmFamily (sturmQ d) 0 1 := by
  have hd1 : (0 : ℝ) < d 1 := hd 1 le_rfl
  refine isSturmFamily_of_candMinor (Q := sturmQ d) hd0 hTN hΔ2
    (fun m => natDegree_normQPoly hd1.ne' m) ?_ ?_ ?_
  · intro m x hx
    exact ⟨x * d 1 ^ (m + 1), mul_pos hx.1 (pow_pos hd1 _),
      candMinor_one_eq_normQPoly hd1.ne' (by omega) x⟩
  · intro m
    change 0 < (-1 : ℝ) ^ m * (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 0
    rw [eval_zero_normQPoly]
    have hsign : (-1 : ℝ) ^ m * (-1 : ℝ) ^ (m + 1 + 1) = 1 := by
      rw [← pow_add, show m + (m + 1 + 1) = 2 * (m + 1) by ring, pow_mul]
      norm_num
    have key : (-1 : ℝ) ^ m * ((d 1)⁻¹ ^ (m + 1) * ((-1 : ℝ) ^ (m + 1 + 1) * d (m + 1)))
        = (d 1)⁻¹ ^ (m + 1) * d (m + 1) := by
      linear_combination ((d 1)⁻¹ ^ (m + 1) * d (m + 1)) * hsign
    rw [key]
    exact mul_pos (pow_pos (inv_pos.2 hd1) _) (hd (m + 1) (by omega))
  · intro m
    change 0 < (normQPoly (hSeries d) (d 1)⁻¹ (m + 1)).eval 1
    rw [eval_one_normQPoly hd0 hd1.ne']
    exact mul_pos (pow_pos (inv_pos.2 hd1) _) (hΔ1 (m + 1) (by omega))

/-- **`thm:power-sums`' root localization, proved rather than quoted.**  Every real zero of
`Q_{m+1}` lies in the open interval `(0,1)`.

This is the hypothesis `hroot` that `ReversedPolynomial` carries and that the paper takes from
Brändén and Leite.  Nothing here uses their machinery, and nothing uses a three-term
recurrence, which `prop:Jacobi-no-go` forbids. -/
theorem root_mem_Ioo_sturmQ {d : ℕ → ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hd : ∀ n, 1 ≤ n → 0 < d n)
    (hΔ1 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 1)
    (hΔ2 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2)
    (m : ℕ) {t : ℝ} (ht : (sturmQ d m).eval t = 0) : t ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨x, hx⟩ := Shields.exists_isSturmRoots (isSturmFamily_sturmQ hd0 hTN hd hΔ1 hΔ2) m
  obtain ⟨i, rfl⟩ := hx.exhaust t ht
  exact hx.mem i

/-- The same conclusion in the form a factorization consumes: `Q_{m+1}` splits over `ℝ` with
`m` simple zeros, all interior. -/
theorem exists_sturmRoots_sturmQ {d : ℕ → ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hd : ∀ n, 1 ≤ n → 0 < d n)
    (hΔ1 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 1)
    (hΔ2 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2) (m : ℕ) :
    ∃ x : Fin m → ℝ, Shields.IsSturmRoots (sturmQ d) 0 1 m x :=
  Shields.exists_isSturmRoots (isSturmFamily_sturmQ hd0 hTN hd hΔ1 hΔ2) m

/-- `Q_{m+1}` has exactly `m` roots counted with multiplicity. -/
theorem card_roots_sturmQ {d : ℕ → ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hd : ∀ n, 1 ≤ n → 0 < d n)
    (hΔ1 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 1)
    (hΔ2 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2) (m : ℕ) :
    Multiset.card (sturmQ d m).roots = m :=
  Shields.IsSturmFamily.card_roots (isSturmFamily_sturmQ hd0 hTN hd hΔ1 hΔ2) m

/-- Consecutive members strictly interlace. -/
theorem exists_strict_interlacing_sturmQ {d : ℕ → ℝ} (hd0 : d 0 = 1)
    (hTN : IsTN (toeplitzMat (extendZ d)))
    (hd : ∀ n, 1 ≤ n → 0 < d n)
    (hΔ1 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 1)
    (hΔ2 : ∀ n, 1 ≤ n → 0 < toeplitzMinor (extendZ d) n 2) (m : ℕ) :
    ∃ (x : Fin m → ℝ) (z : Fin (m + 1) → ℝ),
      Shields.IsSturmRoots (sturmQ d) 0 1 m x ∧
        Shields.IsSturmRoots (sturmQ d) 0 1 (m + 1) z ∧
          ∀ i : Fin m, z i.castSucc < x i ∧ x i < z i.succ :=
  Shields.exists_strict_interlacing (isSturmFamily_sturmQ hd0 hTN hd hΔ1 hΔ2) m

end RootLocalization

end EdreiRecon
