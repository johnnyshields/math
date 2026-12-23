/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import Shields.LinearAlgebra.Matrix.PerronFrobenius
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Perron--Frobenius for a primitive matrix

`Shields.PerronFrobenius` builds the Perron root of an entrywise **positive** matrix: it is an
eigenvalue with a positive eigenvector, it is the spectral radius, its real eigenspace is a line,
and it is the only eigenvalue of its modulus.  An oscillatory matrix is not positive -- a Jacobi
matrix has zeros off the three central diagonals -- and neither are the compounds
`EdreiRecon.OscillationSpectrum` needs.  What they are is **primitive**: nonnegative with some
power entrywise positive.

This file carries the positive theory across that gap, using only the shared statements:

* `eigenvalue_eq_of_pos_eigenvectors`: a nonnegative matrix cannot carry two different eigenvalues
  on strictly positive eigenvectors.  The largest multiple `s` of one that dominates the other has
  a coordinate where the difference vanishes, and a nonnegative matrix sends a nonnegative vector
  to a nonnegative one.
* `exists_smul_norm_of_eigenvector`: a *complex* eigenvector for the Perron root of a positive
  matrix is a scalar multiple of its own modulus vector, which is a strictly positive real
  eigenvector.  This is the alignment step inside `Shields.eq_perronRoot_of_norm_eq`, stated
  rather than consumed.
* `exists_pos_eigenvector_of_pow_pos`: a primitive matrix has a strictly positive eigenvector, for
  the eigenvalue `ρ = (perronRoot (M^p))^{1/p}`.  The witness is the telescoping sum
  `Σ_{k<p} ρ^{-k} M^k w` over the Perron vector `w` of `M^p`.
* `eq_of_norm_eq_of_pow_pos`: **strict dominance for a primitive matrix**.  A complex eigenvalue of
  modulus `ρ` equals `ρ`.  The `p`-th power lands on the Perron root of `M^p`, the alignment step
  makes the eigenvector a multiple of a positive real vector, and then the eigenvalue is forced to
  be real and to agree with `ρ`.

Only `eq_of_norm_eq_of_pow_pos` is new mathematics; the rest is the machinery it needs.  The file
is paper-independent and is a candidate for `_lean_shared`, kept here because this is the only
development that consumes it.

Sorry-free.
-/

open Matrix Shields

namespace EdreiRecon

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Two positive eigenvectors -/

section PosEigenvectors

variable {M : Matrix ι ι ℝ}

omit [DecidableEq ι] in
private theorem mulVec_nonneg {y : ι → ℝ} (hM : ∀ i j, 0 ≤ M i j) (hy : ∀ i, 0 ≤ y i) (i : ι) :
    0 ≤ (M *ᵥ y) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hM i j) (hy j)

omit [DecidableEq ι] in
private theorem le_of_pos_eigenvectors [Nonempty ι] (hM : ∀ i j, 0 ≤ M i j) {a b : ℝ}
    {y v : ι → ℝ} (hy : ∀ i, 0 < y i) (hv : ∀ i, 0 < v i)
    (hya : M *ᵥ y = a • y) (hvb : M *ᵥ v = b • v) : a ≤ b := by
  classical
  have hUne : (Finset.univ : Finset ι).Nonempty := ⟨Classical.arbitrary ι, Finset.mem_univ _⟩
  set s : ℝ := Finset.sup' Finset.univ hUne (fun i => y i / v i) with hs
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_mem_eq_sup' hUne (fun i => y i / v i)
  have hspos : 0 < s := by
    have := Finset.le_sup' (fun i => y i / v i) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (div_pos (hy i₀) (hv i₀)) this
  -- `s·v - y` is nonnegative and vanishes at `i₀`.
  set w : ι → ℝ := fun i => s * v i - y i with hw
  have hwnn : ∀ i, 0 ≤ w i := by
    intro i
    have hle : y i / v i ≤ s := Finset.le_sup' (fun i => y i / v i) (Finset.mem_univ i)
    have := (div_le_iff₀ (hv i)).mp hle
    simp only [hw]
    linarith
  have h2 : y i₀ = s * v i₀ := by
    rw [hs, hi₀, div_mul_cancel₀ _ (hv i₀).ne']
  have hw0 : w i₀ = 0 := by
    simp only [hw, h2]
    ring
  -- Applying `M` keeps it nonnegative, and the value at `i₀` is `s·v_{i₀}·(b - a)`.
  have hMw : M *ᵥ w = (s * b) • v - a • y := by
    have hlin : w = s • v - y := by funext i; simp [hw, sub_eq_add_neg]
    rw [hlin, Matrix.mulVec_sub, Matrix.mulVec_smul, hvb, hya]
    funext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hval : (M *ᵥ w) i₀ = s * v i₀ * (b - a) := by
    rw [hMw]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h2]
    ring
  have hnn := mulVec_nonneg hM hwnn i₀
  rw [hval] at hnn
  have hpos : 0 < s * v i₀ := mul_pos hspos (hv i₀)
  nlinarith [hnn, hpos]

omit [DecidableEq ι] in
/-- **A nonnegative matrix carries one eigenvalue on its positive eigenvectors.**  If
`M y = a y` and `M v = b v` with `y` and `v` strictly positive, then `a = b`. -/
theorem eigenvalue_eq_of_pos_eigenvectors [Nonempty ι] (hM : ∀ i j, 0 ≤ M i j) {a b : ℝ}
    {y v : ι → ℝ} (hy : ∀ i, 0 < y i) (hv : ∀ i, 0 < v i)
    (hya : M *ᵥ y = a • y) (hvb : M *ᵥ v = b • v) : a = b :=
  le_antisymm (le_of_pos_eigenvectors hM hy hv hya hvb)
    (le_of_pos_eigenvectors hM hv hy hvb hya)

omit [DecidableEq ι] in
/-- The eigenvalue of a strictly positive eigenvector of a positive matrix is its Perron root. -/
theorem eq_perronRoot_of_pos_eigenvector [Nonempty ι] {N : Matrix ι ι ℝ}
    (hN : ∀ i j, 0 < N i j) {a : ℝ} {y : ι → ℝ} (hy : ∀ i, 0 < y i)
    (hya : N *ᵥ y = a • y) : a = perronRoot N := by
  obtain ⟨-, x, hxpos, -, hxeig⟩ := exists_perron_eigenvector N hN
  exact eigenvalue_eq_of_pos_eigenvectors (fun i j => (hN i j).le) hy hxpos hya hxeig

end PosEigenvectors

/-! ## A complex eigenvector for the Perron root aligns with its modulus -/

section ComplexAlignment

variable [Nonempty ι] {N : Matrix ι ι ℝ}

omit [DecidableEq ι] in
/-- **A complex Perron eigenvector is a scalar multiple of its own modulus vector**, and that
modulus vector is a strictly positive real eigenvector for the same eigenvalue.  This is the
alignment step inside `Shields.eq_perronRoot_of_norm_eq`, stated on its own. -/
theorem exists_smul_norm_of_eigenvector (hN : ∀ i j, 0 < N i j) {z : ι → ℂ} (hz : z ≠ 0)
    (heig : (N.map (fun a : ℝ => (a : ℂ))) *ᵥ z = ((perronRoot N : ℝ) : ℂ) • z) :
    ∃ c : ℂ, c ≠ 0 ∧ (∀ i, z i = c * ((‖z i‖ : ℝ) : ℂ)) ∧ (∀ i, 0 < ‖z i‖) ∧
      N *ᵥ (fun i => ‖z i‖) = perronRoot N • fun i => ‖z i‖ := by
  classical
  set r := perronRoot N with hr
  have hrpos : 0 < r := (exists_perron_eigenvector N hN).1
  set y : ι → ℝ := fun i => ‖z i‖ with hy
  have hyval : ∀ i, y i = ‖z i‖ := fun i => rfl
  have hynn : ∀ i, 0 ≤ y i := fun i => norm_nonneg _
  have hyne : y ≠ 0 := by
    intro hc
    refine hz (funext fun i => ?_)
    have := congrFun hc i
    rw [hyval i] at this
    exact norm_eq_zero.mp this
  have hcoord : ∀ i, (r : ℂ) * z i = ∑ j, (N i j : ℂ) * z j := by
    intro i
    have h := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hsumnorm : ∀ i, ∑ j, ‖(N i j : ℂ) * z j‖ = (N *ᵥ y) i := by
    intro i
    simp only [Matrix.mulVec, dotProduct, norm_mul, Complex.norm_real, Real.norm_eq_abs, hyval]
    exact Finset.sum_congr rfl fun j _ => by rw [abs_of_pos (hN i j)]
  have hle : ∀ i, r * y i ≤ (N *ᵥ y) i := by
    intro i
    calc r * y i = ‖(r : ℂ) * z i‖ := by
          rw [hyval i, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
      _ = ‖∑ j, (N i j : ℂ) * z j‖ := by rw [hcoord i]
      _ ≤ ∑ j, ‖(N i j : ℂ) * z j‖ := norm_sum_le _ _
      _ = (N *ᵥ y) i := hsumnorm i
  have hyeig : N *ᵥ y = r • y := mulVec_eq_perronRoot_smul hN hynn hyne hle
  have hypos : ∀ i, 0 < y i := by
    intro i
    have h1 := mulVec_pos_of_nonneg_ne_zero hN hynn hyne i
    rw [hyeig] at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    nlinarith [hynn i]
  set i₀ : ι := Classical.arbitrary ι with hi₀
  have hEq : ‖∑ j, (N i₀ j : ℂ) * z j‖ = ∑ j, ‖(N i₀ j : ℂ) * z j‖ := by
    rw [hsumnorm i₀, ← hcoord i₀, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hrpos]
    have h := congrFun hyeig i₀
    simp only [Pi.smul_apply, smul_eq_mul] at h
    rw [← hyval i₀]
    exact h.symm
  set S : ℂ := ∑ j, (N i₀ j : ℂ) * z j with hSdef
  have halign : ∀ j, (‖S‖ : ℂ) * ((N i₀ j : ℂ) * z j) = (‖(N i₀ j : ℂ) * z j‖ : ℂ) * S :=
    fun j => norm_smul_eq_of_norm_sum_eq hEq (Finset.mem_univ j)
  have hSne : S ≠ 0 := by
    rw [hSdef, ← hcoord i₀]
    refine mul_ne_zero (by simpa using hrpos.ne') ?_
    rw [← norm_ne_zero_iff, ← hyval i₀]
    exact (hypos i₀).ne'
  have hSn : (0 : ℝ) < ‖S‖ := norm_pos_iff.mpr hSne
  have hzform : ∀ j, (‖S‖ : ℂ) * z j = (y j : ℂ) * S := by
    intro j
    have h := halign j
    have haj : ((N i₀ j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN i₀ j).ne'
    have hnormsplit : ‖(N i₀ j : ℂ) * z j‖ = N i₀ j * y j := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hN i₀ j), hyval j]
    rw [hnormsplit] at h
    refine mul_left_cancel₀ haj ?_
    push_cast at h ⊢
    linear_combination h
  have hSc : ((‖S‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hSn.ne'
  refine ⟨S / ((‖S‖ : ℝ) : ℂ), div_ne_zero hSne hSc, fun i => ?_, hypos, hyeig⟩
  have h := hzform i
  rw [← hyval i]
  field_simp
  linear_combination h

end ComplexAlignment

/-! ## The primitive case -/

section Primitive

variable [Nonempty ι] {M : Matrix ι ι ℝ}

omit [Nonempty ι] in
private theorem mulVec_pow_smul {R : Type*} [CommRing R] {A : Matrix ι ι R} {mu : R} {z : ι → R}
    (h : A *ᵥ z = mu • z) (p : ℕ) : (A ^ p) *ᵥ z = mu ^ p • z := by
  induction p with
  | zero => simp
  | succ q ih =>
      rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]

omit [Nonempty ι] in
private theorem map_pow_ofReal (M : Matrix ι ι ℝ) (p : ℕ) :
    (M ^ p).map (fun a : ℝ => (a : ℂ)) = (M.map (fun a : ℝ => (a : ℂ))) ^ p := by
  have hcoe : (fun a : ℝ => (a : ℂ)) = ⇑(Complex.ofRealHom : ℝ →+* ℂ) := rfl
  have h : ((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix) (M ^ p)
      = (((Complex.ofRealHom : ℝ →+* ℂ).mapMatrix) M) ^ p := map_pow _ _ _
  simp only [RingHom.mapMatrix_apply] at h
  rw [hcoe]
  exact h

omit [Nonempty ι] in
private theorem pow_nonneg_entries (hM : ∀ i j, 0 ≤ M i j) (k : ℕ) : ∀ i j, 0 ≤ (M ^ k) i j := by
  induction k with
  | zero => intro i j; rw [pow_zero, Matrix.one_apply]; positivity
  | succ q ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hM l j)

/-- **A primitive matrix has a strictly positive eigenvector.**  With `M` nonnegative and `M^p`
entrywise positive, the eigenvalue is `ρ = (perronRoot (M^p))^{1/p}` and the eigenvector is the
telescoping sum `Σ_{k<p} ρ^{-k} M^k w` over the Perron vector `w` of `M^p`. -/
theorem exists_pos_eigenvector_of_pow_pos (hM : ∀ i j, 0 ≤ M i j) {p : ℕ} (hp1 : p ≠ 0)
    (hp : ∀ i j, 0 < (M ^ p) i j) :
    ∃ (rho : ℝ) (v : ι → ℝ), 0 < rho ∧ (∀ i, 0 < v i) ∧ M *ᵥ v = rho • v ∧
      rho ^ p = perronRoot (M ^ p) := by
  classical
  obtain ⟨hRpos, w, hwpos, -, hweig⟩ := exists_perron_eigenvector (M ^ p) hp
  set R := perronRoot (M ^ p) with hR
  set rho : ℝ := R ^ ((p : ℝ)⁻¹) with hrho
  have hrhopos : 0 < rho := Real.rpow_pos_of_pos hRpos _
  have hrhop : rho ^ p = R := Real.rpow_inv_natCast_pow hRpos.le hp1
  set g : ℕ → ι → ℝ := fun k => (rho ^ k)⁻¹ • ((M ^ k) *ᵥ w) with hg
  set v : ι → ℝ := ∑ k ∈ Finset.range p, g k with hv
  have hgp : g p = g 0 := by
    have h0 : g 0 = w := by
      simp only [hg, pow_zero, inv_one, one_smul, Matrix.one_mulVec]
    have hpw : g p = (rho ^ p)⁻¹ • (R • w) := by simp only [hg]; rw [hweig]
    rw [hpw, h0, hrhop, smul_smul, inv_mul_cancel₀ hRpos.ne', one_smul]
  have hgnn : ∀ k i, 0 ≤ g k i := by
    intro k i
    simp only [hg, Pi.smul_apply, smul_eq_mul]
    refine mul_nonneg (by positivity) ?_
    exact Finset.sum_nonneg fun j _ => mul_nonneg (pow_nonneg_entries hM k i j) (hwpos j).le
  have hvpos : ∀ i, 0 < v i := by
    intro i
    have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (Nat.pos_of_ne_zero hp1)
    have hg0 : 0 < g 0 i := by
      simp only [hg, pow_zero, inv_one, one_smul, Matrix.one_mulVec]
      exact hwpos i
    rw [show v = ∑ k ∈ Finset.range p, g k from hv]
    simp only [Finset.sum_apply]
    exact Finset.sum_pos' (fun k _ => hgnn k i) ⟨0, h0, hg0⟩
  refine ⟨rho, v, hrhopos, hvpos, ?_, hrhop⟩
  -- the telescoping identity
  have hshift : ∀ k, M *ᵥ g k = rho • g (k + 1) := by
    intro k
    have h1 : M *ᵥ ((M ^ k) *ᵥ w) = (M ^ (k + 1)) *ᵥ w := by
      rw [Matrix.mulVec_mulVec, pow_succ']
    have h2 : (rho ^ k)⁻¹ = rho * (rho ^ (k + 1))⁻¹ := by
      rw [pow_succ]
      field_simp
    calc M *ᵥ g k = (rho ^ k)⁻¹ • ((M ^ (k + 1)) *ᵥ w) := by
          simp only [hg, Matrix.mulVec_smul, h1]
      _ = rho • ((rho ^ (k + 1))⁻¹ • ((M ^ (k + 1)) *ᵥ w)) := by rw [smul_smul, ← h2]
      _ = rho • g (k + 1) := by simp only [hg]
  have hsum : ∑ k ∈ Finset.range p, g (k + 1) = v := by
    have hvv : v = ∑ k ∈ Finset.range p, g k := hv
    have h1 : ∑ k ∈ Finset.range (p + 1), g k = (∑ k ∈ Finset.range p, g (k + 1)) + g 0 :=
      Finset.sum_range_succ' g p
    have h2 : ∑ k ∈ Finset.range (p + 1), g k = (∑ k ∈ Finset.range p, g k) + g p :=
      Finset.sum_range_succ g p
    rw [hgp] at h2
    rw [hvv]
    have := h1.symm.trans h2
    exact add_right_cancel this
  calc M *ᵥ v = ∑ k ∈ Finset.range p, M *ᵥ g k := by
        rw [show v = ∑ k ∈ Finset.range p, g k from hv, Matrix.mulVec_sum]
    _ = ∑ k ∈ Finset.range p, rho • g (k + 1) := Finset.sum_congr rfl fun k _ => hshift k
    _ = rho • ∑ k ∈ Finset.range p, g (k + 1) := by rw [Finset.smul_sum]
    _ = rho • v := by rw [hsum]

/-- **Strict dominance for a primitive matrix.**  If `M` is nonnegative, `M^p` is entrywise
positive, and `M v = ρ v` with `v` strictly positive, then `ρ` is the only eigenvalue of modulus
`ρ`: a complex eigenvalue of that modulus equals it.

The `p`-th power lands on the Perron root of `M^p`, `exists_smul_norm_of_eigenvector` makes the
eigenvector a complex multiple of a strictly positive real vector, and
`eigenvalue_eq_of_pos_eigenvectors` then forces the eigenvalue to be `ρ`. -/
theorem eq_of_norm_eq_of_pow_pos (hM : ∀ i j, 0 ≤ M i j) {p : ℕ}
    (hp : ∀ i j, 0 < (M ^ p) i j) {rho : ℝ} {v : ι → ℝ} (hvpos : ∀ i, 0 < v i)
    (hveig : M *ᵥ v = rho • v) {mu : ℂ} {z : ι → ℂ} (hz : z ≠ 0)
    (heig : (M.map (fun a : ℝ => (a : ℂ))) *ᵥ z = mu • z) (hnorm : ‖mu‖ = rho) :
    mu = (rho : ℂ) := by
  classical
  -- the power of the real eigenvector identifies the Perron root of `M ^ p`
  have hvp : (M ^ p) *ᵥ v = rho ^ p • v := mulVec_pow_smul hveig p
  have hReq : rho ^ p = perronRoot (M ^ p) :=
    eq_perronRoot_of_pos_eigenvector hp hvpos hvp
  -- the same power on the complex side
  have hzp : ((M ^ p).map (fun a : ℝ => (a : ℂ))) *ᵥ z = mu ^ p • z := by
    rw [map_pow_ofReal]
    exact mulVec_pow_smul heig p
  have hnp : ‖mu ^ p‖ = perronRoot (M ^ p) := by
    rw [norm_pow, hnorm, hReq]
  have hmup : mu ^ p = ((perronRoot (M ^ p) : ℝ) : ℂ) :=
    eq_perronRoot_of_norm_eq hp hz hzp hnp
  -- align `z` with its modulus vector
  obtain ⟨c, hc, hzc, hypos, hyeig⟩ :=
    exists_smul_norm_of_eigenvector hp hz (by rw [hzp, hmup])
  set y : ι → ℝ := fun i => ‖z i‖ with hy
  have hyval : ∀ i, y i = ‖z i‖ := fun i => rfl
  -- the eigenvalue is real, being a ratio of real numbers
  have hcoordM : ∀ i, mu * z i = ∑ j, (M i j : ℂ) * z j := by
    intro i
    have h := congrFun heig i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.symm
  have hreal : ∀ i, ((M *ᵥ y) i : ℂ) = mu * (y i : ℂ) := by
    intro i
    have h1 : ∑ j, (M i j : ℂ) * z j = c * ((M *ᵥ y) i : ℂ) := by
      rw [Matrix.mulVec, dotProduct]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hzc j, ← hyval j]
      ring
    have h2 := (hcoordM i).trans h1
    rw [hzc i, ← hyval i] at h2
    refine mul_left_cancel₀ hc ?_
    linear_combination -h2
  set i₀ : ι := Classical.arbitrary ι with hi₀
  have hy0 : (y i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hypos i₀).ne'
  set a : ℝ := (M *ᵥ y) i₀ / y i₀ with ha
  have hmua : mu = (a : ℝ) := by
    have h := hreal i₀
    have : mu = ((M *ᵥ y) i₀ : ℂ) / (y i₀ : ℂ) := by
      field_simp at h ⊢
      linear_combination -h
    rw [this, ha]
    push_cast
    ring
  have hyeigA : M *ᵥ y = a • y := by
    funext i
    have h := hreal i
    rw [hmua] at h
    have h2 : (((M *ᵥ y) i : ℝ) : ℂ) = ((a * y i : ℝ) : ℂ) := by push_cast; linear_combination h
    have := Complex.ofReal_injective h2
    simpa [Pi.smul_apply, smul_eq_mul] using this
  have : a = rho := eigenvalue_eq_of_pos_eigenvectors hM hypos hvpos hyeigA hveig
  rw [hmua, this]

/-- **The Perron root of a primitive matrix dominates every eigenvalue in modulus.**  The `p`-th
power lands under the Perron root of the positive matrix `M ^ p`, which is `ρ ^ p`. -/
theorem norm_le_of_pow_pos {p : ℕ} (hp1 : p ≠ 0) (hp : ∀ i j, 0 < (M ^ p) i j)
    {rho : ℝ} (hrhopos : 0 < rho) {v : ι → ℝ} (hvpos : ∀ i, 0 < v i)
    (hveig : M *ᵥ v = rho • v) {mu : ℂ} {z : ι → ℂ} (hz : z ≠ 0)
    (heig : (M.map (fun a : ℝ => (a : ℂ))) *ᵥ z = mu • z) : ‖mu‖ ≤ rho := by
  have hvp : (M ^ p) *ᵥ v = rho ^ p • v := mulVec_pow_smul hveig p
  have hReq : rho ^ p = perronRoot (M ^ p) := eq_perronRoot_of_pos_eigenvector hp hvpos hvp
  have hzp : ((M ^ p).map (fun a : ℝ => (a : ℂ))) *ᵥ z = mu ^ p • z := by
    rw [map_pow_ofReal]
    exact mulVec_pow_smul heig p
  have hb : ‖mu ^ p‖ ≤ perronRoot (M ^ p) := norm_le_perronRoot hp hz hzp
  rw [norm_pow, ← hReq] at hb
  exact le_of_pow_le_pow_left₀ hp1 hrhopos.le hb

end Primitive

end EdreiRecon
