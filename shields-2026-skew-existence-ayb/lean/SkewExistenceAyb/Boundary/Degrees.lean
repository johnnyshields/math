/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewGluing.TransposeSchur
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# The largest complete index is bounded by the two ordinary degrees

Formalizes the degree bound `m(f) + 1 ≤ r(f) + c(f)` used in the proof of
`lem:first-coefficient` of `shields-2026-skew-existence-ayb.tex`: `m` the largest complete index
of `f`, `r` its degree in the complete generators and `c` its degree in the elementary ones.

**Differs from the paper's route.**  Instead of Pieri's rule on the Schur support, the letters
are specialized by `H(t) ↦ H(t) (1 + y t) / (1 - x t)`, which is the identity at `y = -x`.
-/

namespace SkewExistenceAyb

open SkewGluing MvPolynomial

private abbrev R2 : Type := MvPolynomial (Fin 2) Lambda

private noncomputable abbrev xx : R2 := X 0

private noncomputable abbrev yy : R2 := X 1

/-- The coefficients of `(1 + q t) / (1 - p t)`. -/
private noncomputable def fac (p q : R2) (k : ℕ) : R2 :=
  if k = 0 then 1 else p ^ (k - 1) * (p + q)

private noncomputable def phi (n : ℕ) : R2 :=
  ∑ k ∈ Finset.range (n + 1), fac xx yy k * C (hPos (n - k))

private noncomputable def psi (n : ℕ) : R2 :=
  ∑ k ∈ Finset.range (n + 1), fac yy xx k * C (elem (n - k))

private noncomputable def spec : Lambda →ₐ[ℚ] R2 := aeval fun n : ℕ+ => phi n

private theorem spec_hPos (n : ℕ) : spec (hPos n) = phi n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [hPos_zero, map_one]
    simp [phi, fac]
  · have e : hPos n = X ⟨n, hn⟩ := hPos_pnat ⟨n, hn⟩
    rw [e]
    exact aeval_X _ _

private theorem mk_fac_mul (p q : R2) :
    PowerSeries.mk (fac p q) * (1 - PowerSeries.C p * PowerSeries.X)
      = 1 + PowerSeries.C q * PowerSeries.X := by
  refine PowerSeries.ext fun n => ?_
  rw [mul_sub, mul_one, map_sub, map_add, mul_comm (PowerSeries.C p), ← mul_assoc]
  cases n with
  | zero => simp [fac]
  | succ n =>
    rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk, PowerSeries.coeff_one, ite_eq_right n.succ_ne_zero, zero_add,
      PowerSeries.coeff_C_mul]
    cases n with
    | zero => simp [fac]
    | succ n =>
      rw [PowerSeries.coeff_X, ite_eq_right (by omega), mul_zero]
      simp only [fac, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, pow_succ]
      ring

private theorem mk_conv (a b : ℕ → R2) :
    PowerSeries.mk (fun n => ∑ k ∈ Finset.range (n + 1), a k * b (n - k))
      = PowerSeries.mk a * PowerSeries.mk b := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp

private theorem map_rescale_neg (g : Lambda →+* R2) (f : PowerSeries Lambda) :
    PowerSeries.map g (PowerSeries.rescale (-1) f)
      = PowerSeries.rescale (-1) (PowerSeries.map g f) := by
  refine PowerSeries.ext fun n => ?_
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_rescale, map_mul, map_pow, map_neg, map_one]

/-- `E(-t) H(t) = 1`. -/
private theorem elem_inv :
    PowerSeries.rescale (-1 : Lambda) (PowerSeries.mk elem) * PowerSeries.mk hPos = 1 := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  split_ifs with h
  · subst h
    simp [elem, hPos_zero]
  · exact altConv_elem_hPos n (Nat.pos_of_ne_zero h)

private theorem spec_elem (n : ℕ) : spec (elem n) = psi n := by
  set H := PowerSeries.mk fun n => (C (hPos n) : R2) with hH
  set E := PowerSeries.mk fun n => (C (elem n) : R2) with hE
  set c := PowerSeries.mk (fac xx yy) with hc
  set d := PowerSeries.mk (fac yy xx) with hd
  set r := PowerSeries.rescale (-1 : R2) with hr
  have hEH : r E * H = 1 := by
    have := congrArg (PowerSeries.map (C : Lambda →+* R2)) elem_inv
    rw [map_mul, map_one, map_rescale_neg] at this
    exact this
  have hΦ : (PowerSeries.mk fun n => spec (hPos n)) = c * H := by
    rw [hc, hH, ← mk_conv]
    refine PowerSeries.ext fun n => ?_
    simp only [PowerSeries.coeff_mk, spec_hPos, phi]
  have hΨ : (PowerSeries.mk psi) = d * E := by
    rw [hd, hE, ← mk_conv]
    rfl
  have hcd : r d * c = 1 := by
    have h1 := mk_fac_mul xx yy
    have h2 := congrArg r (mk_fac_mul yy xx)
    have rX : r (PowerSeries.X : PowerSeries R2) = -PowerSeries.X := by
      rw [hr, PowerSeries.rescale_X, map_neg, map_one]
      ring
    have rC : ∀ a : R2, r (PowerSeries.C a) = PowerSeries.C a := fun a => by
      refine PowerSeries.ext fun n => ?_
      rw [hr, PowerSeries.coeff_rescale, PowerSeries.coeff_C]
      split_ifs with h
      · rw [h, pow_zero, one_mul]
      · rw [mul_zero]
    rw [← hc] at h1
    rw [← hd, map_mul, map_sub, map_add, map_one, map_mul, map_mul, rX, rC, rC] at h2
    have u1 : PowerSeries.constantCoeff
        (1 - PowerSeries.C xx * PowerSeries.X : PowerSeries R2) = 1 := by simp
    have u2 : PowerSeries.constantCoeff
        (1 + PowerSeries.C yy * PowerSeries.X : PowerSeries R2) = 1 := by simp
    have unit : IsUnit ((1 - PowerSeries.C xx * PowerSeries.X)
        * (1 + PowerSeries.C yy * PowerSeries.X) : PowerSeries R2) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, map_mul, u1, u2, one_mul]
      exact isUnit_one
    refine unit.mul_left_inj.mp ?_
    rw [one_mul]
    linear_combination (r d * (1 - PowerSeries.C yy * -PowerSeries.X)) * h1
      + (1 + PowerSeries.C yy * PowerSeries.X) * h2
  have main : r (PowerSeries.mk fun n => spec (elem n))
      * (PowerSeries.mk fun n => spec (hPos n)) = 1 := by
    have := congrArg (PowerSeries.map (spec : Lambda →+* R2)) elem_inv
    rw [map_mul, map_one, map_rescale_neg] at this
    exact this
  have other : r (PowerSeries.mk psi) * (PowerSeries.mk fun n => spec (hPos n)) = 1 := by
    rw [hΨ, hΦ, map_mul, mul_mul_mul_comm, hcd, hEH, one_mul]
  have e := left_inv_eq_right_inv main (by rw [mul_comm]; exact other)
  have hrr : ∀ a, r (r a) = a := fun a => by
    rw [hr, PowerSeries.rescale_rescale, show ((-1 : R2) * -1) = 1 by ring, PowerSeries.rescale_one]
    rfl
  have inj : Function.Injective r := Function.LeftInverse.injective hrr
  have := congrArg (PowerSeries.coeff n) (inj e)
  simpa only [PowerSeries.coeff_mk] using this

/-! ## Degrees of a substitution -/

private theorem degreeOf_aeval_le (i : Fin 2) (v : ℕ+ → R2) (hv : ∀ n, degreeOf i (v n) ≤ 1)
    (g : Lambda) : degreeOf i (aeval v g) ≤ g.totalDegree := by
  rw [aeval_def, eval₂_eq]
  refine (degreeOf_sum_le i g.support _).trans (Finset.sup_le fun d hd => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  have h0 : degreeOf i (algebraMap ℚ R2 (g.coeff d)) = 0 := by
    rw [IsScalarTower.algebraMap_apply ℚ Lambda R2, algebraMap_eq]
    exact degreeOf_C _ _
  rw [h0, zero_add]
  refine (degreeOf_prod_le _ _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun n _ => ?_) (le_totalDegree hd)
  exact (degreeOf_pow_le _ _ _).trans (by
    have := Nat.mul_le_mul_left (d n) (hv n)
    rwa [mul_one] at this)

private theorem degreeOf_fac_le (i : Fin 2) (p q : R2) (hp : degreeOf i p = 0)
    (hq : degreeOf i q ≤ 1) (k : ℕ) : degreeOf i (fac p q k) ≤ 1 := by
  unfold fac
  split_ifs
  · exact (degreeOf_one (σ := Fin 2) (R := Lambda) i).le.trans zero_le_one
  · refine (degreeOf_mul_le _ _ _).trans ?_
    have h1 : degreeOf i (p ^ (k - 1)) = 0 := by
      refine Nat.le_zero.mp ((degreeOf_pow_le _ _ _).trans ?_)
      rw [hp, mul_zero]
    have h2 := degreeOf_add_le i p q
    rw [hp] at h2
    omega

private theorem degreeOf_phi (n : ℕ) : degreeOf 1 (phi n) ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, add_zero]
  refine degreeOf_fac_le 1 _ _ ?_ ?_ k
  · exact degreeOf_X_of_ne (R := Lambda) (by decide : (1 : Fin 2) ≠ 0)
  · exact (degreeOf_X_self (R := Lambda) (1 : Fin 2)).le

private theorem degreeOf_psi (n : ℕ) : degreeOf 0 (psi n) ≤ 1 := by
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C, add_zero]
  refine degreeOf_fac_le 0 _ _ ?_ ?_ k
  · exact degreeOf_X_of_ne (R := Lambda) (by decide : (0 : Fin 2) ≠ 1)
  · exact (degreeOf_X_self (R := Lambda) (0 : Fin 2)).le

/-! ## The specialization at `y = -x` -/

private noncomputable def ev : R2 →ₐ[Lambda] Polynomial Lambda :=
  aeval ![Polynomial.X, -Polynomial.X]

private theorem ev_x : ev xx = Polynomial.X := by rw [ev, xx, aeval_X]; rfl

private theorem ev_y : ev yy = -Polynomial.X := by rw [ev, yy, aeval_X]; rfl

private theorem ev_C (a : Lambda) : ev (C a) = Polynomial.C a := by
  rw [ev, aeval_C]; rfl

private theorem ev_phi (n : ℕ) : ev (phi n) = Polynomial.C (hPos n) := by
  rw [phi, map_sum, Finset.sum_eq_single 0]
  · rw [map_mul, ev_C]; simp [fac]
  · intro k _ hk
    rw [map_mul, fac, ite_eq_right hk, map_mul, map_add, ev_x, ev_y, add_neg_cancel, mul_zero,
      zero_mul]
  · simp

private theorem ev_spec (f : Lambda) : ev (spec f) = Polynomial.C f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [spec, aeval_C, IsScalarTower.algebraMap_apply ℚ Lambda R2, algebraMap_eq, ev_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp =>
    rw [map_mul, map_mul, hp, spec, aeval_X, ev_phi, map_mul]
    exact congrArg _ (congrArg _ (hPos_pnat n))

private noncomputable def dy (f : Lambda) : Polynomial Lambda := ev (pderiv 1 (spec f))

private theorem dy_mul (f g : Lambda) :
    dy (f * g) = dy f * Polynomial.C g + Polynomial.C f * dy g := by
  rw [dy, map_mul, pderiv_mul, map_add, map_mul, map_mul, ev_spec, ev_spec]
  rfl

private theorem dy_X (n : ℕ+) :
    dy (X n) = ∑ k ∈ Finset.Icc 1 (n : ℕ),
      Polynomial.X ^ (k - 1) * Polynomial.C (hPos (n - k)) := by
  have hx : pderiv 1 (xx : R2) = 0 := pderiv_X_of_ne (by decide)
  have hy : pderiv 1 (yy : R2) = 1 := pderiv_X_self _
  have hfac : ∀ k, ev (pderiv 1 (fac xx yy k)) = if k = 0 then 0 else Polynomial.X ^ (k - 1) := by
    intro k
    unfold fac
    split_ifs
    · rw [pderiv_one, map_zero]
    · have h1 : pderiv 1 (xx ^ (k - 1) * (xx + yy) : R2) = xx ^ (k - 1) := by
        rw [pderiv_mul, pderiv_pow, map_add, hx, hy, mul_zero, zero_mul, zero_add, zero_add,
          mul_one]
      rw [h1, map_pow, ev_x]
  have e : spec (X n) = phi n := aeval_X _ _
  rw [dy, e, phi, map_sum, map_sum, Finset.sum_range_succ', ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  have h0 : ev (pderiv 1 (fac xx yy 0 * C (hPos (n - 0)))) = 0 := by
    rw [pderiv_mul, pderiv_C, mul_zero, add_zero, map_mul, hfac, ite_eq_left rfl, zero_mul]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_mul, pderiv_C, mul_zero, add_zero, map_mul, hfac, ite_eq_right (Nat.succ_ne_zero k),
    ev_C, add_comm 1 k]

private theorem dy_eq_sum (M : ℕ) (f : Lambda) (hf : f ∈ supported ℚ {n : ℕ+ | (n : ℕ) ≤ M}) :
    dy f = ∑ j ∈ Finset.range M,
      Polynomial.C (pderiv (j + 1).toPNat' f) * dy (X (j + 1).toPNat') := by
  have val : ∀ j : ℕ, ((j + 1).toPNat' : ℕ) = j + 1 := fun j => by simp
  rw [supported_eq_adjoin_X] at hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨n, hn, rfl⟩ := hx
    have hn' : (n : ℕ) ≤ M := hn
    have hpos := n.pos
    have e : ((n : ℕ) - 1 + 1).toPNat' = n := PNat.coe_injective (by rw [val]; omega)
    rw [Finset.sum_eq_single ((n : ℕ) - 1), e, pderiv_X_self, map_one, one_mul]
    · intro j _ hj
      rw [pderiv_X_of_ne, map_zero, zero_mul]
      intro c
      apply hj
      have := congrArg PNat.val c
      rw [show ((j + 1).toPNat').val = j + 1 from val j] at this
      change (n : ℕ) = j + 1 at this
      omega
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  | algebraMap a =>
    have e : dy (algebraMap ℚ Lambda a) = 0 := by
      rw [dy, AlgHom.commutes, IsScalarTower.algebraMap_apply ℚ Lambda R2, algebraMap_eq,
        pderiv_C, map_zero]
    rw [e]
    refine (Finset.sum_eq_zero fun j _ => ?_).symm
    rw [algebraMap_eq, pderiv_C, map_zero, zero_mul]
  | add x y _ _ hx hy =>
    have e : dy (x + y) = dy x + dy y := by rw [dy, dy, dy, map_add, map_add, map_add]
    rw [e, hx, hy, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add, add_mul]
  | mul x y _ _ hx hy =>
    rw [dy_mul, hx, hy, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [pderiv_mul, map_add, map_mul, map_mul]; ring

/-- **`m(f) + 1 ≤ r(f) + c(f)`.**  A letter `h_m` occurring in `f` has `m + 1` at most the sum of
the degrees of `f` in the complete and in the elementary generators. -/
theorem letter_le_degrees (f : Lambda) (m : ℕ+) (hm : pderiv m f ≠ 0) :
    (m : ℕ) + 1 ≤ f.totalDegree + (schurInvolution f).totalDegree := by
  -- pass to the largest letter
  have hmem : m ∈ f.vars := by
    by_contra h
    exact hm (pderiv_eq_zero_of_notMem_vars h)
  set M : ℕ+ := f.vars.max' ⟨m, hmem⟩ with hM
  have hmM : (m : ℕ) ≤ M := f.vars.le_max' m hmem
  have hMmem : M ∈ f.vars := f.vars.max'_mem _
  have hMne : pderiv M f ≠ 0 := by
    intro h
    obtain ⟨d, hd, hdM⟩ := (mem_vars_iff_mem_support M).mp hMmem
    have h1 : 1 ≤ d M := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hdM)
    have := congrArg (fun p : Lambda => p.coeff (d - Finsupp.single M 1)) h
    rw [coeff_pderiv] at this
    change _ = (0 : ℚ) at this
    have e : d - Finsupp.single M 1 + Finsupp.single M 1 = d :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)
    rw [e] at this
    rcases mul_eq_zero.mp this with h2 | h2
    · exact (mem_support_iff.mp hd) h2
    · exact Nat.cast_add_one_ne_zero _ h2
  refine (Nat.add_le_add_right hmM 1).trans ?_
  set r := f.totalDegree with hr
  set c := (schurInvolution f).totalDegree with hc
  set F := spec f with hF
  have hy : degreeOf 1 F ≤ r := degreeOf_aeval_le 1 _ (fun n => degreeOf_phi n) f
  have hx : degreeOf 0 F ≤ c := by
    have e : F = aeval (fun n : ℕ+ => psi n) (schurInvolution f) := by
      have h : spec.comp schurInvolution = aeval fun n : ℕ+ => psi n := by
        refine MvPolynomial.algHom_ext fun n => ?_
        rw [AlgHom.comp_apply, schurInvolution_X, spec_elem, aeval_X]
      rw [← h, AlgHom.comp_apply, schurInvolution_involutive]
    rw [e]
    exact degreeOf_aeval_le 0 _ (fun n => degreeOf_psi n) _
  -- the expansion of `F` at `y = -x`
  have hbound : ∀ d ∈ F.support, d 0 ≤ c ∧ d 1 ≤ r := fun d hd =>
    ⟨(monomial_le_degreeOf 0 hd).trans hx, (monomial_le_degreeOf 1 hd).trans hy⟩
  have evF : ev F = ∑ d ∈ F.support,
      Polynomial.C (F.coeff d) * (Polynomial.X ^ d 0 * (-Polynomial.X) ^ d 1) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [ev, aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    rfl
  have mono : ∀ (a : Lambda) (i j : ℕ),
      Polynomial.C a * (Polynomial.X ^ i * (-Polynomial.X) ^ j)
        = Polynomial.C (a * (-1) ^ j) * Polynomial.X ^ (i + j) := by
    intro a i j
    simp only [neg_pow (Polynomial.X : Polynomial Lambda), map_mul, map_pow, map_neg, map_one,
      pow_add]
    ring
  -- the top coefficient vanishes
  have hMpos := M.pos
  have htop : ∀ d ∈ F.support, ¬ (d 0 = c ∧ d 1 = r) := by
    rintro d hd ⟨h0, h1⟩
    by_cases hcr : c + r = 0
    · have hr0 : r = 0 := by omega
      have : f = C (f.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (hr ▸ hr0)
      apply hMne
      rw [this, pderiv_C]
    have e := congrArg (fun p => Polynomial.coeff p (c + r)) (ev_spec f)
    rw [← hF, evF] at e
    simp only [mono, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C, ite_eq_right hcr] at e
    rw [Finset.sum_eq_single d, ite_eq_left (by omega)] at e
    · exact (mem_support_iff.mp hd) ((IsUnit.pow _ isUnit_one.neg).mul_left_eq_zero.mp e)
    · intro d' hd' hne
      rw [ite_eq_right]
      intro heq
      have := hbound d' hd'
      apply hne
      refine Finsupp.ext fun i => ?_
      fin_cases i
      · change d' 0 = d 0; omega
      · change d' 1 = d 1; omega
    · exact fun h => absurd hd h
  -- the coefficient of `x^{M-1}` in the `y`-derivative
  have hcoeff : Polynomial.coeff (dy f) ((M : ℕ) - 1) = pderiv M f := by
    have hsupp : f ∈ supported ℚ {n : ℕ+ | (n : ℕ) ≤ M} :=
      mem_supported.mpr fun n hn => f.vars.le_max' n hn
    have val : ∀ j : ℕ, ((j + 1).toPNat' : ℕ) = j + 1 := fun j => by simp
    have inner : ∀ n : ℕ+, (n : ℕ) ≤ M →
        Polynomial.coeff (dy (X n)) ((M : ℕ) - 1) = if n = M then 1 else 0 := by
      intro n hn
      rw [dy_X, Polynomial.finsetSum_coeff]
      simp only [Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
      split_ifs with h
      · subst h
        rw [Finset.sum_eq_single (M : ℕ)]
        · rw [ite_eq_left le_rfl, ite_eq_left (by omega), Nat.sub_self, hPos_zero]
        · intro k hk hne
          have := Finset.mem_Icc.mp hk
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
        · exact fun h => absurd (Finset.mem_Icc.mpr ⟨hMpos, le_rfl⟩) h
      · have hlt : (n : ℕ) < M := lt_of_le_of_ne hn fun e => h (PNat.coe_injective e)
        refine Finset.sum_eq_zero fun k hk => ?_
        have := Finset.mem_Icc.mp hk
        rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    rw [dy_eq_sum M f hsupp, Polynomial.finsetSum_coeff, Finset.sum_eq_single ((M : ℕ) - 1)]
    · have e : ((M : ℕ) - 1 + 1).toPNat' = M := PNat.coe_injective (by rw [val]; omega)
      rw [e, Polynomial.coeff_C_mul, inner M le_rfl, ite_eq_left rfl, mul_one]
    · intro j hj hne
      have := Finset.mem_range.mp hj
      rw [Polynomial.coeff_C_mul, inner _ (by rw [val]; omega), ite_eq_right, mul_zero]
      intro c'
      have := congrArg PNat.val c'
      rw [show ((j + 1).toPNat').val = j + 1 from val j] at this
      change j + 1 = (M : ℕ) at this
      omega
    · exact fun h => absurd (Finset.mem_range.mpr (by omega)) h
  -- and as a sum over the monomials of `F`
  have dyF : dy f = ∑ d ∈ F.support, Polynomial.C (F.coeff d * (d 1 : Lambda))
      * (Polynomial.X ^ d 0 * (-Polynomial.X) ^ (d 1 - 1)) := by
    change ev (pderiv 1 F) = _
    conv_lhs => rw [F.as_sum]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [pderiv_monomial, ev, aeval_monomial,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _), Fin.prod_univ_two]
    have e0 : (d - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 0 = d 0 := by simp
    have e1 : (d - Finsupp.single (1 : Fin 2) 1 : Fin 2 →₀ ℕ) 1 = d 1 - 1 := by simp
    rw [e0, e1]
    rfl
  have hne : Polynomial.coeff (dy f) ((M : ℕ) - 1) ≠ 0 := by rw [hcoeff]; exact hMne
  rw [dyF, Polynomial.finsetSum_coeff] at hne
  obtain ⟨d, hd, hdne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [mono, Polynomial.coeff_C_mul_X_pow] at hdne
  split_ifs at hdne with h
  swap
  · exact absurd rfl hdne
  have h1 : d 1 ≠ 0 := by
    intro h1
    rw [h1] at hdne
    simp at hdne
  have := hbound d hd
  have := htop d hd
  omega

end SkewExistenceAyb
