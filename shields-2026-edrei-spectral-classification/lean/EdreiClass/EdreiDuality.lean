import EdreiClass.Base.PencilRecurrence

/-!
# Exact exterior Edrei duality

Formalizes `shields-2026-edrei-spectral-classification.tex`, §4 «Exact exterior Edrei
duality» (`sec:duality`, `lem:scalar-duality`, `thm:exterior-duality`,
`cor:zero-reflection`, `cor:self-dual`).

What is proved:

* the determinant sign algebra behind `eq:D-duality`: scaling the `(i,j)` entry of a
  `k × k` matrix by `c · s i · s j` scales the determinant by `c ^ k`, the row and
  column signs canceling because each `s i` squares to `1` (`det_scale_sign`).  The
  paper's own bookkeeping `(-1)^{k(k+1)} = 1` is confirmed separately
  (`neg_one_pow_mul_succ`);
* `eq:D-duality` for an abstract coefficient sequence obeying the scalar duality
  relation (`det_staircase_dual`) — pure algebra, valid whether or not the
  determinants vanish;
* `lem:scalar-duality` / `eq:B-duality` from the series identity
  `F^{f∨}_{1-p}(-t) = f(t) F^f_p(t)` (`rescale_dualPencil`, `coeff_pencil_duality`);
* `eq:Pnk`, the exact divisibility of the staircase determinant by `p^k`
  (`det_staircase_eq_pow_mul`), and `eq:P-duality` after canceling `p^k (1-p)^k`
  over an integral domain (`det_staircase_P_duality`);
* the polynomial-level assembly over `K[X]` with `p` the indeterminate
  (`pPoly_duality`), and `cor:zero-reflection` and `cor:self-dual` from it: reflection
  of the zeros with multiplicity (`rootMultiplicity_reflect`, `roots_reflect`), the
  monic normalization identity (`monicNorm_reflect`), and vanishing at `1/2` in the
  self-dual odd-degree case (`selfDual_isRoot_half_of_odd_natDegree`).

Every duality identity is stated in the form cleared of denominators, so no
invertibility of `p` or `1-p` is assumed except where a cancellation is explicitly
being performed.  `eq:B-duality` holds for `n ≥ 1` only: at `n = 0` both pencil
coefficients are `1` and the two sides read `1-p` and `-p`.

Sorry-free.
-/

open scoped BigOperators
open PowerSeries

namespace EdreiClass

/-! ### Scaled determinants (`thm:exterior-duality`, sign bookkeeping) -/

section DetAlgebra

variable {R : Type*} [CommRing R]

/-- Scaling the `(i,j)` entry of a `k × k` matrix by `c * s i * t j` scales the
determinant by `c ^ k * (∏ s) * (∏ t)`. -/
theorem det_scale_entries {k : ℕ} (c : R) (s t : Fin k → R)
    (M : Matrix (Fin k) (Fin k) R) :
    (Matrix.of fun (i j : Fin k) => c * s i * t j * M i j).det
      = c ^ k * ((∏ i, s i) * (∏ j, t j)) * M.det := by
  have h1 : (Matrix.of fun (i j : Fin k) => t j * M i j).det = (∏ j, t j) * M.det :=
    Matrix.det_mul_row t M
  have h2 : (Matrix.of fun (i j : Fin k) => s i * (t j * M i j)).det
      = (∏ i, s i) * ((∏ j, t j) * M.det) := by
    have h := Matrix.det_mul_column s (Matrix.of fun (i j : Fin k) => t j * M i j)
    simp only [Matrix.of_apply] at h
    rw [h, h1]
  have h3 : (Matrix.of fun (i j : Fin k) => c * s i * t j * M i j)
      = c • (Matrix.of fun (i j : Fin k) => s i * (t j * M i j)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [h3, Matrix.det_smul, Fintype.card_fin, h2]
  ring

/-- **Paper `thm:exterior-duality`.**  When the row and column scalings are the same
sign sequence, they cancel: each `s i` squares to `1`, so `(∏ s)^2 = 1` and only
`c ^ k` survives. -/
theorem det_scale_sign {k : ℕ} (c : R) (s : Fin k → R) (hs : ∀ i, s i * s i = 1)
    (M : Matrix (Fin k) (Fin k) R) :
    (Matrix.of fun (i j : Fin k) => c * s i * s j * M i j).det = c ^ k * M.det := by
  have hprod : (∏ i, s i) * (∏ j, s j) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => hs i
  rw [det_scale_entries, hprod, mul_one]

/-- **Paper `thm:exterior-duality`.**  The paper's one-based bookkeeping
`∏_{i=1}^k (-1)^i · ∏_{j=1}^k (-1)^j = (-1)^{k(k+1)} = 1`, verified rather than
assumed: `k(k+1)` is even. -/
theorem neg_one_pow_mul_succ (k : ℕ) : ((-1 : R)) ^ (k * (k + 1)) = 1 :=
  Even.neg_one_pow (Nat.even_mul_succ_self k)

/-- The zero-based counterpart `(-1)^{k(k-1)} = 1`, which is the form the `Fin k`
indexing of `staircaseMatrix` produces. -/
theorem neg_one_pow_mul_pred (k : ℕ) : ((-1 : R)) ^ (k * (k - 1)) = 1 := by
  rcases k with - | m
  · simp
  · have h : (m + 1) * (m + 1 - 1) = m * (m + 1) := by
      simp [Nat.mul_comm]
    rw [h]
    exact neg_one_pow_mul_succ m

end DetAlgebra

/-! ### The staircase determinant (`eq:dualJT-main`) -/

section Staircase

variable {R : Type*} [CommRing R]

/-- The staircase matrix of `eq:dualJT-main`, in zero-based indices: the `k × k`
matrix with `(i,j)` entry `B (n - i + j)`.  The paper's one-based `B_{n-i+j}` with
`1 ≤ i, j ≤ k` is the same family of entries, and on the staircase domain `n ≥ k`
every index is at least `n - k + 1 ≥ 1`. -/
def staircaseMatrix (B : ℕ → R) (n k : ℕ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => B (n - (i : ℕ) + (j : ℕ))

omit [CommRing R] in
@[simp] theorem staircaseMatrix_apply (B : ℕ → R) (n k : ℕ) (i j : Fin k) :
    staircaseMatrix B n k i j = B (n - (i : ℕ) + (j : ℕ)) := rfl

private theorem neg_one_sq_pow (m : ℕ) : ((-1 : R)) ^ m * ((-1 : R)) ^ m = 1 := by
  rw [← pow_add]
  exact Even.neg_one_pow ⟨m, rfl⟩

/-- **Paper `thm:exterior-duality`, `eq:D-duality`, for an abstract coefficient
sequence.**  If two sequences satisfy the scalar duality relation
`a · B m = (-1)^{m+1} · b · B' m` for every `m ≥ 1`, then their staircase determinants
satisfy `a^k 𝒟 = (-1)^{k(n+1)} b^k 𝒟'`.

No nonvanishing of any determinant is used, so the identity survives where the
determinants lose degree or vanish identically, exactly as the paper claims. -/
theorem det_staircase_dual {a b : R} {B B' : ℕ → R}
    (hB : ∀ m, 1 ≤ m → a * B m = (-1) ^ (m + 1) * (b * B' m)) {n k : ℕ} (hkn : k ≤ n) :
    a ^ k * (staircaseMatrix B n k).det
      = (-1) ^ (k * (n + 1)) * b ^ k * (staircaseMatrix B' n k).det := by
  have key : (Matrix.of fun (i j : Fin k) => ((-1 : R)) ^ (n + 1) * b
        * ((-1 : R)) ^ (i : ℕ) * ((-1 : R)) ^ (j : ℕ) * staircaseMatrix B' n k i j)
      = a • staircaseMatrix B n k := by
    ext i j
    have hik : (i : ℕ) < k := i.isLt
    have hm : 1 ≤ n - (i : ℕ) + (j : ℕ) := by omega
    have h1 : n - (i : ℕ) + (i : ℕ) = n := by omega
    have h2 : ((-1 : R)) ^ (n - (i : ℕ)) * ((-1 : R)) ^ (i : ℕ) = (-1 : R) ^ n := by
      rw [← pow_add, h1]
    have h3 : ((-1 : R)) ^ (n - (i : ℕ)) = (-1 : R) ^ n * (-1 : R) ^ (i : ℕ) := by
      calc ((-1 : R)) ^ (n - (i : ℕ))
          = ((-1 : R)) ^ (n - (i : ℕ)) * (((-1 : R)) ^ (i : ℕ) * ((-1 : R)) ^ (i : ℕ)) := by
            rw [neg_one_sq_pow, mul_one]
        _ = (((-1 : R)) ^ (n - (i : ℕ)) * ((-1 : R)) ^ (i : ℕ)) * ((-1 : R)) ^ (i : ℕ) := by
            ring
        _ = (-1 : R) ^ n * (-1 : R) ^ (i : ℕ) := by rw [h2]
    have hsign : ((-1 : R)) ^ (n - (i : ℕ) + (j : ℕ) + 1)
        = (-1 : R) ^ (n + 1) * (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ) := by
      rw [pow_add, pow_add, pow_one, h3, pow_succ]
      ring
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, staircaseMatrix_apply]
    rw [hB _ hm, hsign]
    ring
  calc a ^ k * (staircaseMatrix B n k).det
      = (a • staircaseMatrix B n k).det := by
        rw [Matrix.det_smul, Fintype.card_fin]
    _ = (Matrix.of fun (i j : Fin k) => ((-1 : R)) ^ (n + 1) * b * ((-1 : R)) ^ (i : ℕ)
          * ((-1 : R)) ^ (j : ℕ) * staircaseMatrix B' n k i j).det := by rw [key]
    _ = (((-1 : R)) ^ (n + 1) * b) ^ k * (staircaseMatrix B' n k).det :=
        det_scale_sign _ _ (fun i => neg_one_sq_pow _) _
    _ = (-1) ^ (k * (n + 1)) * b ^ k * (staircaseMatrix B' n k).det := by
        rw [mul_pow, ← pow_mul, mul_comm (n + 1) k]

end Staircase

/-! ### The reciprocal pencil and the dual symbol (`eq:dual-def`) -/

section Pencil

variable {R : Type*} [CommRing R]

/-- The pencil denominator `1 - p + p f = 1 - p(1 - f)` of `eq:intro-pencil`, written
from the symbol `f` rather than from its coefficient sequence. -/
noncomputable def symbolDenom (p : R) (f : PowerSeries R) : PowerSeries R :=
  1 - PowerSeries.C p * (1 - f)

/-- Bridge to the coefficient-sequence form used elsewhere in this development:
`f = 1 - h` with `h` the series of `hSeries`. -/
theorem symbolDenom_eq_pencilDenom (p : R) (d : ℕ → R) :
    symbolDenom p (1 - hSeries d) = pencilDenom p d := by
  rw [symbolDenom, pencilDenom, sub_sub_cancel]

theorem symbolDenom_eq (p : R) (f : PowerSeries R) :
    symbolDenom p f = PowerSeries.C (1 - p) + PowerSeries.C p * f := by
  rw [symbolDenom, map_sub, map_one]
  ring

theorem constantCoeff_symbolDenom {p : R} {f : PowerSeries R} (hf : constantCoeff f = 1) :
    constantCoeff (symbolDenom p f) = 1 := by
  rw [symbolDenom, map_sub, map_one, map_mul, PowerSeries.constantCoeff_C, map_sub,
    map_one, hf, sub_self, mul_zero, sub_zero]

private theorem eq_of_mul_eq_one_left {A X Y : PowerSeries R} (hX : A * X = 1)
    (hY : A * Y = 1) : X = Y := by
  calc X = X * (A * Y) := by rw [hY, mul_one]
    _ = (A * X) * Y := by ring
    _ = Y := by rw [hX, one_mul]

theorem rescale_C_eq (a x : R) :
    PowerSeries.rescale a (PowerSeries.C x) = PowerSeries.C x := by
  ext n
  rw [coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · rw [mul_zero]

theorem rescale_neg_one_involutive (f : PowerSeries R) :
    PowerSeries.rescale (-1) (PowerSeries.rescale (-1) f) = f := by
  rw [PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one,
    RingHom.id_apply]

/-- **Paper `lem:scalar-duality`, the series identity behind it.**  With `g` the dual
symbol `f^∨`, characterized by `f(-t) g(t) = 1` (`eq:dual-def`),
`F^{f∨}_{1-p}(-t) = f(t) F^f_p(t)`.

Stated through the defining relation of each inverse, so no invertibility hypothesis
beyond the existence of the three series is needed. -/
theorem rescale_dualPencil {p : R} {f g Fp G : PowerSeries R}
    (hg : PowerSeries.rescale (-1) f * g = 1)
    (hF : symbolDenom p f * Fp = 1)
    (hG : symbolDenom (1 - p) g * G = 1) :
    PowerSeries.rescale (-1) G = f * Fp := by
  have hfg : f * PowerSeries.rescale (-1) g = 1 := by
    have h := congrArg (PowerSeries.rescale (-1)) hg
    rwa [map_mul, map_one, rescale_neg_one_involutive] at h
  have hA1 : PowerSeries.rescale (-1) (symbolDenom (1 - p) g)
      * PowerSeries.rescale (-1) G = 1 := by
    rw [← map_mul, hG, map_one]
  have hAeq : PowerSeries.rescale (-1) (symbolDenom (1 - p) g)
      = PowerSeries.C p + PowerSeries.C (1 - p) * PowerSeries.rescale (-1) g := by
    rw [symbolDenom_eq, map_add, map_mul, rescale_C_eq, rescale_C_eq, sub_sub_cancel]
  have hA2 : PowerSeries.rescale (-1) (symbolDenom (1 - p) g) * (f * Fp) = 1 := by
    rw [hAeq]
    calc (PowerSeries.C p + PowerSeries.C (1 - p) * PowerSeries.rescale (-1) g) * (f * Fp)
        = (PowerSeries.C p * f
            + PowerSeries.C (1 - p) * (f * PowerSeries.rescale (-1) g)) * Fp := by ring
      _ = (PowerSeries.C (1 - p) + PowerSeries.C p * f) * Fp := by rw [hfg]; ring
      _ = 1 := by rw [← symbolDenom_eq]; exact hF
  exact eq_of_mul_eq_one_left hA1 hA2

/-- **Paper `lem:scalar-duality`, `eq:B-duality`, cleared of denominators.**  For
`n ≥ 1`,
`(1-p) B_n^f(p) = (-1)^{n+1} p B_n^{f∨}(1-p)`.

The cleared form needs no invertibility of `p` or `1-p`.  The hypothesis `n ≥ 1` is
sharp: at `n = 0` both coefficients are `1`. -/
theorem coeff_pencil_duality {p : R} {f g Fp G : PowerSeries R}
    (hg : PowerSeries.rescale (-1) f * g = 1)
    (hF : symbolDenom p f * Fp = 1)
    (hG : symbolDenom (1 - p) g * G = 1) {n : ℕ} (hn : 1 ≤ n) :
    (1 - p) * coeff n Fp = (-1) ^ (n + 1) * (p * coeff n G) := by
  have hF' := hF
  rw [symbolDenom_eq] at hF'
  have hkey : PowerSeries.C p * PowerSeries.rescale (-1) G
      = 1 - PowerSeries.C (1 - p) * Fp := by
    rw [rescale_dualPencil hg hF hG]
    linear_combination hF'
  have hcoeff := congrArg (PowerSeries.coeff n) hkey
  rw [coeff_C_mul, coeff_rescale, map_sub, PowerSeries.coeff_one,
    ite_eq_right (by omega : ¬ n = 0), coeff_C_mul] at hcoeff
  rw [pow_succ]
  linear_combination hcoeff

/-- **Paper `eq:Pnk`.**  Every pencil coefficient of positive index is divisible by
`p`, with explicit quotient: `B_m = p · [t^m]((1-f) F_p)` for `m ≥ 1`. -/
theorem coeff_pencil_eq_mul (p : R) {f Fp : PowerSeries R}
    (hF : symbolDenom p f * Fp = 1) {n : ℕ} (hn : 1 ≤ n) :
    coeff n Fp = p * coeff n ((1 - f) * Fp) := by
  have hF' := hF
  rw [symbolDenom] at hF'
  have h : Fp = 1 + PowerSeries.C p * ((1 - f) * Fp) := by linear_combination hF'
  have hc := congrArg (PowerSeries.coeff n) h
  rwa [map_add, PowerSeries.coeff_one, ite_eq_right (by omega : ¬ n = 0), coeff_C_mul,
    zero_add] at hc

/-- **Paper `eq:Pnk`.**  `𝒟_{n,k} = p^k P_{n,k}` on the staircase domain `n ≥ k`, with
`P_{n,k}` the determinant of the staircase built from the quotients `B_m / p`.  The
division is exact over any commutative ring. -/
theorem det_staircase_eq_pow_mul (p : R) {f Fp : PowerSeries R}
    (hF : symbolDenom p f * Fp = 1) {n k : ℕ} (hkn : k ≤ n) :
    (staircaseMatrix (fun m => coeff m Fp) n k).det
      = p ^ k * (staircaseMatrix (fun m => coeff m ((1 - f) * Fp)) n k).det := by
  have hmat : staircaseMatrix (fun m => coeff m Fp) n k
      = p • staircaseMatrix (fun m => coeff m ((1 - f) * Fp)) n k := by
    ext i j
    have hik : (i : ℕ) < k := i.isLt
    have hm : 1 ≤ n - (i : ℕ) + (j : ℕ) := by omega
    simp only [staircaseMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    exact coeff_pencil_eq_mul p hF hm
  rw [hmat, Matrix.det_smul, Fintype.card_fin]

/-- **Paper `thm:exterior-duality`, `eq:D-duality`, cleared of denominators.**
For `n ≥ k`,
`(1-p)^k 𝒟^f_{n,k}(p) = (-1)^{k(n+1)} p^k 𝒟^{f∨}_{n,k}(1-p)`. -/
theorem det_staircase_duality {p : R} {f g Fp G : PowerSeries R}
    (hg : PowerSeries.rescale (-1) f * g = 1)
    (hF : symbolDenom p f * Fp = 1)
    (hG : symbolDenom (1 - p) g * G = 1) {n k : ℕ} (hkn : k ≤ n) :
    (1 - p) ^ k * (staircaseMatrix (fun m => coeff m Fp) n k).det
      = (-1) ^ (k * (n + 1)) * p ^ k * (staircaseMatrix (fun m => coeff m G) n k).det :=
  det_staircase_dual (fun _ hm => coeff_pencil_duality hg hF hG hm) hkn

end Pencil

section PencilDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Paper `thm:exterior-duality`, `eq:P-duality`.**  Canceling the universal factors
`p^k` and `(1-p)^k` from `eq:D-duality`:
`P^f_{n,k}(p) = (-1)^{k(n+1)} P^{f∨}_{n,k}(1-p)`.

The cancellation is the only place invertibility-type hypotheses enter; over a domain
it needs `p ≠ 0` and `1 - p ≠ 0`, which is exactly the paper's "polynomial identities
after cross multiplication" when `p` is the indeterminate. -/
theorem det_staircase_P_duality {p : R} (hp : p ≠ 0) (hp' : 1 - p ≠ 0)
    {f g Fp G : PowerSeries R}
    (hg : PowerSeries.rescale (-1) f * g = 1)
    (hF : symbolDenom p f * Fp = 1)
    (hG : symbolDenom (1 - p) g * G = 1) {n k : ℕ} (hkn : k ≤ n) :
    (staircaseMatrix (fun m => coeff m ((1 - f) * Fp)) n k).det
      = (-1) ^ (k * (n + 1))
          * (staircaseMatrix (fun m => coeff m ((1 - g) * G)) n k).det := by
  have hD := det_staircase_duality hg hF hG hkn
  rw [det_staircase_eq_pow_mul p hF hkn, det_staircase_eq_pow_mul (1 - p) hG hkn] at hD
  have hne : ((1 - p) ^ k * p ^ k) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp') (pow_ne_zero _ hp)
  refine mul_left_cancel₀ hne ?_
  linear_combination hD

end PencilDomain

/-! ### Reflection of the spectral parameter (`cor:zero-reflection`) -/

section Reflection

variable {R : Type*} [CommRing R]

/-- The substitution `p ↦ 1 - p` on polynomials in the spectral parameter, as a ring
homomorphism. -/
noncomputable def reflectHom : Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom Polynomial.C (1 - Polynomial.X)

theorem reflectHom_apply (Q : Polynomial R) :
    reflectHom Q = Q.comp (1 - Polynomial.X) := rfl

@[simp] theorem reflectHom_C (a : R) :
    reflectHom (Polynomial.C a) = Polynomial.C a := by
  rw [reflectHom_apply, Polynomial.C_comp]

@[simp] theorem reflectHom_X :
    reflectHom (Polynomial.X : Polynomial R) = 1 - Polynomial.X := by
  rw [reflectHom_apply, Polynomial.X_comp]

@[simp] theorem reflectHom_reflectHom (Q : Polynomial R) :
    reflectHom (reflectHom Q) = Q := by
  rw [reflectHom_apply, reflectHom_apply, Polynomial.comp_assoc, Polynomial.sub_comp,
    Polynomial.one_comp, Polynomial.X_comp, sub_sub_cancel, Polynomial.comp_X]

@[simp] theorem eval_reflectHom (Q : Polynomial R) (r : R) :
    (reflectHom Q).eval r = Q.eval (1 - r) := by
  rw [reflectHom_apply, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_X]

theorem reflectHom_eq_zero_iff {Q : Polynomial R} : reflectHom Q = 0 ↔ Q = 0 := by
  constructor
  · intro h
    have h2 := congrArg reflectHom h
    rwa [reflectHom_reflectHom, map_zero] at h2
  · intro h; rw [h, map_zero]

theorem reflectHom_dvd_iff {a b : Polynomial R} :
    reflectHom a ∣ reflectHom b ↔ a ∣ b := by
  refine ⟨fun h => ?_, fun h => map_dvd reflectHom h⟩
  have h2 := map_dvd reflectHom h
  rwa [reflectHom_reflectHom, reflectHom_reflectHom] at h2

theorem reflectHom_X_sub_C (r : R) :
    reflectHom (Polynomial.X - Polynomial.C r)
      = -(Polynomial.X - Polynomial.C (1 - r)) := by
  rw [map_sub, reflectHom_X, reflectHom_C, Polynomial.C_sub, Polynomial.C_1]
  ring

private theorem dvd_unit_mul_iff {A : Type*} [CommRing A] {u a b : A} (hu : IsUnit u) :
    a ∣ u * b ↔ a ∣ b := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have h2 := h.mul_right ((v⁻¹ : Aˣ) : A)
  rwa [mul_comm ((v : A)) b, mul_assoc, Units.mul_inv, mul_one] at h2

private theorem unit_mul_dvd_iff {A : Type*} [CommRing A] {u a b : A} (hu : IsUnit u) :
    u * a ∣ b ↔ a ∣ b := by
  obtain ⟨v, rfl⟩ := hu
  refine ⟨fun h => dvd_trans ⟨(v : A), by ring⟩ h, ?_⟩
  rintro ⟨c, rfl⟩
  refine ⟨((v⁻¹ : Aˣ) : A) * c, ?_⟩
  have hv : ((v : A)) * ((v⁻¹ : Aˣ) : A) = 1 := v.mul_inv
  calc a * c = (((v : A)) * ((v⁻¹ : Aˣ) : A)) * (a * c) := by rw [hv, one_mul]
    _ = ((v : A) * a) * (((v⁻¹ : Aˣ) : A) * c) := by ring

/-- The divisibility transfer behind `cor:zero-reflection`: `(X - r)^m` divides
`Q = c · Q'(1-X)` exactly when `(X - (1-r))^m` divides `Q'`. -/
theorem pow_X_sub_C_dvd_reflect_iff {Q Q' : Polynomial R} {c : R} (hc : IsUnit c)
    (h : Q = Polynomial.C c * reflectHom Q') (r : R) (m : ℕ) :
    (Polynomial.X - Polynomial.C r) ^ m ∣ Q
      ↔ (Polynomial.X - Polynomial.C (1 - r)) ^ m ∣ Q' := by
  have hrefl : reflectHom ((Polynomial.X - Polynomial.C (1 - r)) ^ m)
      = ((-1 : Polynomial R)) ^ m * (Polynomial.X - Polynomial.C r) ^ m := by
    rw [map_pow, reflectHom_X_sub_C, sub_sub_cancel, neg_pow]
  calc (Polynomial.X - Polynomial.C r) ^ m ∣ Q
      ↔ (Polynomial.X - Polynomial.C r) ^ m ∣ Polynomial.C c * reflectHom Q' := by rw [h]
    _ ↔ (Polynomial.X - Polynomial.C r) ^ m ∣ reflectHom Q' :=
        dvd_unit_mul_iff (hc.map Polynomial.C)
    _ ↔ ((-1 : Polynomial R)) ^ m * (Polynomial.X - Polynomial.C r) ^ m ∣ reflectHom Q' :=
        (unit_mul_dvd_iff ((isUnit_one.neg).pow m)).symm
    _ ↔ reflectHom ((Polynomial.X - Polynomial.C (1 - r)) ^ m) ∣ reflectHom Q' := by
        rw [hrefl]
    _ ↔ (Polynomial.X - Polynomial.C (1 - r)) ^ m ∣ Q' := reflectHom_dvd_iff

/-- **Paper `cor:zero-reflection`.**  If `Q(p) = c · Q'(1-p)` with `c` a unit, then
`p₀` is a zero of `Q` exactly when `1 - p₀` is a zero of `Q'`. -/
theorem isRoot_reflect {Q Q' : Polynomial R} {c : R} (hc : IsUnit c)
    (h : Q = Polynomial.C c * reflectHom Q') (r : R) :
    Q.IsRoot r ↔ Q'.IsRoot (1 - r) := by
  obtain ⟨v, rfl⟩ := hc
  rw [Polynomial.IsRoot, Polynomial.IsRoot, h, Polynomial.eval_mul, Polynomial.eval_C,
    eval_reflectHom]
  exact ⟨fun hz => by
      have := congrArg (fun x => ((v⁻¹ : Rˣ) : R) * x) hz
      simpa [← mul_assoc] using this,
    fun hz => by rw [hz, mul_zero]⟩

/-- **Paper `cor:zero-reflection`, with multiplicity.**  The zeros of `Q` and `Q'` are
matched by `p ↦ 1 - p` with equal multiplicities. -/
theorem rootMultiplicity_reflect {Q Q' : Polynomial R} {c : R} (hc : IsUnit c)
    (h : Q = Polynomial.C c * reflectHom Q') (r : R) :
    Q.rootMultiplicity r = Q'.rootMultiplicity (1 - r) := by
  rcases eq_or_ne Q' 0 with hQ' | hQ'
  · have hQ : Q = 0 := by rw [h, hQ', map_zero, mul_zero]
    rw [hQ, hQ', Polynomial.rootMultiplicity_zero, Polynomial.rootMultiplicity_zero]
  · have hQ : Q ≠ 0 := by
      intro hz
      refine hQ' (reflectHom_eq_zero_iff.mp ?_)
      obtain ⟨v, hv⟩ := hc
      have h0 : Polynomial.C c * reflectHom Q' = 0 := by rw [← h, hz]
      have h1 := congrArg (fun P => Polynomial.C (((v⁻¹ : Rˣ) : R)) * P) h0
      simp only [mul_zero] at h1
      rw [← mul_assoc, ← Polynomial.C_mul, ← hv, Units.inv_mul, Polynomial.C_1,
        one_mul] at h1
      exact h1
    refine Nat.le_antisymm ?_ ?_
    · rw [Polynomial.le_rootMultiplicity_iff hQ']
      exact (pow_X_sub_C_dvd_reflect_iff hc h r _).mp
        (Polynomial.pow_rootMultiplicity_dvd Q r)
    · rw [Polynomial.le_rootMultiplicity_iff hQ]
      exact (pow_X_sub_C_dvd_reflect_iff hc h r _).mpr
        (Polynomial.pow_rootMultiplicity_dvd Q' (1 - r))

end Reflection

section ReflectionDomain

variable {R : Type*} [CommRing R] [IsDomain R]

/-- **Paper `cor:zero-reflection`.**  The full root multiset of `Q` is the image of
that of `Q'` under `p ↦ 1 - p`. -/
theorem roots_reflect {Q Q' : Polynomial R} {c : R} (hc : IsUnit c)
    (h : Q = Polynomial.C c * reflectHom Q') :
    Q.roots = Q'.roots.map (fun x => 1 - x) := by
  classical
  have hinj : Function.Injective (fun x : R => 1 - x) := by
    intro x y hxy
    have h2 := congrArg (fun z : R => 1 - z) hxy
    simpa using h2
  refine Multiset.ext.mpr fun r => ?_
  have hmap : (Q'.roots.map (fun x : R => 1 - x)).count r = Q'.roots.count (1 - r) := by
    have hcount := Multiset.count_map_eq_count' (fun x : R => 1 - x) Q'.roots hinj (1 - r)
    simpa [sub_sub_cancel] using hcount
  rw [hmap, Polynomial.count_roots, Polynomial.count_roots]
  exact rootMultiplicity_reflect hc h r

end ReflectionDomain

/-! ### Monic normalization and self-dual symbols -/

section Field

variable {K : Type*} [Field K]

theorem natDegree_one_sub_X : ((1 : Polynomial K) - Polynomial.X).natDegree = 1 := by
  have h : (1 : Polynomial K) - Polynomial.X = -(Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1]; ring
  rw [h, Polynomial.natDegree_neg, Polynomial.natDegree_X_sub_C]

theorem leadingCoeff_one_sub_X :
    ((1 : Polynomial K) - Polynomial.X).leadingCoeff = -1 := by
  have h : (1 : Polynomial K) - Polynomial.X = -(Polynomial.X - Polynomial.C 1) := by
    rw [Polynomial.C_1]; ring
  rw [h, Polynomial.leadingCoeff_neg, (Polynomial.monic_X_sub_C (1 : K)).leadingCoeff]

theorem natDegree_reflectHom (Q : Polynomial K) :
    (reflectHom Q).natDegree = Q.natDegree := by
  rw [reflectHom_apply, Polynomial.natDegree_comp, natDegree_one_sub_X, mul_one]

theorem leadingCoeff_reflectHom (Q : Polynomial K) :
    (reflectHom Q).leadingCoeff = (-1) ^ Q.natDegree * Q.leadingCoeff := by
  rw [reflectHom_apply, Polynomial.leadingCoeff_comp (by rw [natDegree_one_sub_X]; omega),
    leadingCoeff_one_sub_X]
  ring

/-- Monic normalization `P̂ = P / lc(P)` of `cor:zero-reflection`. -/
noncomputable def monicNorm (Q : Polynomial K) : Polynomial K :=
  Polynomial.C (Q.leadingCoeff)⁻¹ * Q

/-- **Paper `cor:zero-reflection`.**  `P̂^f_{n,k}(p) = (-1)^m P̂^{f∨}_{n,k}(1-p)` with
`m = deg P_{n,k}`: whatever the unit `c` relating the two polynomials, monic
normalization replaces it by the reflection sign `(-1)^m`. -/
theorem monicNorm_reflect {Q Q' : Polynomial K} {c : K} (hc : c ≠ 0) (hQ' : Q' ≠ 0)
    (h : Q = Polynomial.C c * reflectHom Q') :
    monicNorm Q = Polynomial.C ((-1 : K) ^ Q.natDegree) * reflectHom (monicNorm Q') := by
  have hdeg : Q.natDegree = Q'.natDegree := by
    rw [h, Polynomial.natDegree_C_mul hc, natDegree_reflectHom]
  have hlcQ' : Q'.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ'
  have hlc : Q.leadingCoeff = c * ((-1 : K) ^ Q'.natDegree * Q'.leadingCoeff) := by
    rw [h, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      leadingCoeff_reflectHom]
  have hsq : (-1 : K) ^ Q'.natDegree * (-1 : K) ^ Q'.natDegree = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨Q'.natDegree, rfl⟩
  have hsgn : ((-1 : K) ^ Q'.natDegree)⁻¹ = (-1 : K) ^ Q'.natDegree :=
    inv_eq_of_mul_eq_one_right hsq
  have hcoef : (Q.leadingCoeff)⁻¹ * c
      = (-1 : K) ^ Q'.natDegree * (Q'.leadingCoeff)⁻¹ := by
    rw [hlc, mul_inv, mul_inv, hsgn]
    field_simp
  have hgoal : (Q.leadingCoeff)⁻¹ * c
      = (-1 : K) ^ Q.natDegree * (Q'.leadingCoeff)⁻¹ := by rw [hdeg]; exact hcoef
  calc monicNorm Q
      = Polynomial.C ((Q.leadingCoeff)⁻¹) * (Polynomial.C c * reflectHom Q') := by
        rw [monicNorm, ← h]
    _ = Polynomial.C ((Q.leadingCoeff)⁻¹ * c) * reflectHom Q' := by
        rw [Polynomial.C_mul, mul_assoc]
    _ = Polynomial.C ((-1 : K) ^ Q.natDegree * (Q'.leadingCoeff)⁻¹) * reflectHom Q' := by
        rw [hgoal]
    _ = Polynomial.C ((-1 : K) ^ Q.natDegree) * reflectHom (monicNorm Q') := by
        rw [Polynomial.C_mul, mul_assoc, monicNorm, map_mul, reflectHom_C]

/-- **Paper `cor:self-dual`.**  For a self-dual symbol the zero set of each band is
symmetric about `1/2`. -/
theorem selfDual_isRoot_iff {Q : Polynomial K} {c : K} (hc : c ≠ 0)
    (h : Q = Polynomial.C c * reflectHom Q) (r : K) :
    Q.IsRoot r ↔ Q.IsRoot (1 - r) :=
  isRoot_reflect (isUnit_iff_ne_zero.mpr hc) h r

/-- **Paper `cor:self-dual`.**  If a self-dual band polynomial satisfies the reflection
identity with an odd sign exponent, then `p = 1/2` is a zero.  In characteristic `2`
the hypothesis `(2 : K) ≠ 0` fails and so does the argument, which is why it is carried
explicitly. -/
theorem selfDual_isRoot_half {Q : Polynomial K} {m : ℕ} (hm : Odd m) (h2 : (2 : K) ≠ 0)
    (h : Q = Polynomial.C ((-1 : K) ^ m) * reflectHom Q) :
    Q.IsRoot (2⁻¹ : K) := by
  have hval := congrArg (fun P => Polynomial.eval (2⁻¹ : K) P) h
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_reflectHom] at hval
  have hhalf : (1 : K) - 2⁻¹ = (2 : K)⁻¹ := by
    rw [eq_comm, eq_sub_iff_add_eq, ← two_mul, mul_inv_cancel₀ h2]
  rw [hhalf, hm.neg_one_pow] at hval
  have h2' : (2 : K) * Q.eval (2⁻¹ : K) = 0 := by linear_combination hval
  exact (mul_eq_zero.mp h2').resolve_left h2

/-- A nonzero polynomial satisfying a reflection identity forces the sign in it to be the
degree sign: comparing leading coefficients in `Q = s · Q(1-p)` gives `s = (-1)^{deg Q}`.
This is what makes the paper's "odd residual degree" hypothesis in `cor:self-dual`
equivalent to the sign exponent `k(n+1)` being odd. -/
theorem sign_eq_neg_one_pow_natDegree {Q : Polynomial K} (hQ : Q ≠ 0) {s : K}
    (h : Q = Polynomial.C s * reflectHom Q) : s = (-1 : K) ^ Q.natDegree := by
  have hlcQ : Q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ
  have hlc : Q.leadingCoeff = s * ((-1 : K) ^ Q.natDegree * Q.leadingCoeff) := by
    conv_lhs => rw [h]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, leadingCoeff_reflectHom]
  have hz : Q.leadingCoeff * (1 - s * (-1 : K) ^ Q.natDegree) = 0 := by
    linear_combination hlc
  have hone : s * (-1 : K) ^ Q.natDegree = 1 :=
    (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hlcQ)).symm
  have hsq : (-1 : K) ^ Q.natDegree * (-1 : K) ^ Q.natDegree = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨Q.natDegree, rfl⟩
  calc s = s * ((-1 : K) ^ Q.natDegree * (-1 : K) ^ Q.natDegree) := by rw [hsq, mul_one]
    _ = (s * (-1 : K) ^ Q.natDegree) * (-1 : K) ^ Q.natDegree := by ring
    _ = (-1 : K) ^ Q.natDegree := by rw [hone, one_mul]

/-- **Paper `cor:self-dual`, as stated there.**  A self-dual band polynomial that is not
identically zero and has odd degree vanishes at `p = 1/2`. -/
theorem selfDual_isRoot_half_of_odd_natDegree {Q : Polynomial K} (h2 : (2 : K) ≠ 0)
    (hQ : Q ≠ 0) {s : K} (h : Q = Polynomial.C s * reflectHom Q)
    (hodd : Odd Q.natDegree) : Q.IsRoot (2⁻¹ : K) := by
  refine selfDual_isRoot_half (m := Q.natDegree) hodd h2 ?_
  rwa [← sign_eq_neg_one_pow_natDegree hQ h]

end Field

/-! ### The polynomial level: the pencil over `K[X]` with `p` the indeterminate -/

section PolyLevel

variable {K : Type*} [Field K]

/-- The reciprocal pencil `F_p` formed over `K[X]`, the spectral parameter being the
indeterminate. -/
noncomputable def pencilOf (f : PowerSeries K) : PowerSeries (Polynomial K) :=
  PowerSeries.invOfUnit (symbolDenom Polynomial.X (PowerSeries.map Polynomial.C f)) 1

theorem constantCoeff_map_C {f : PowerSeries K} (hf : constantCoeff f = 1) :
    constantCoeff (PowerSeries.map (Polynomial.C (R := K)) f) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hf, map_one]

theorem symbolDenom_mul_pencilOf {f : PowerSeries K} (hf : constantCoeff f = 1) :
    symbolDenom Polynomial.X (PowerSeries.map Polynomial.C f) * pencilOf f = 1 :=
  PowerSeries.mul_invOfUnit _ 1
    (by rw [constantCoeff_symbolDenom (constantCoeff_map_C hf), Units.val_one])

theorem map_symbolDenom {S : Type*} [CommRing S] (φ : Polynomial K →+* S)
    (p : Polynomial K) (f : PowerSeries (Polynomial K)) :
    PowerSeries.map φ (symbolDenom p f) = symbolDenom (φ p) (PowerSeries.map φ f) := by
  rw [symbolDenom, symbolDenom, map_sub, map_one, map_mul, map_sub, map_one,
    PowerSeries.map_C]

theorem map_reflectHom_map_C (f : PowerSeries K) :
    PowerSeries.map (reflectHom (R := K)) (PowerSeries.map Polynomial.C f)
      = PowerSeries.map Polynomial.C f := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, reflectHom_C]

/-- Naturality of the pencil under `p ↦ 1 - p`: the pencil of a symbol with constant
coefficients, taken at parameter `1 - X`, is the reflection of the pencil at parameter
`X`.  This is what identifies `B_n^{f∨}(1-p)` with the reflection of `B_n^{f∨}(p)`. -/
theorem symbolDenom_one_sub_X_mul_map_reflectHom {f : PowerSeries K}
    (hf : constantCoeff f = 1) :
    symbolDenom (1 - Polynomial.X) (PowerSeries.map Polynomial.C f)
        * PowerSeries.map reflectHom (pencilOf f) = 1 := by
  have h := congrArg (PowerSeries.map (reflectHom (R := K))) (symbolDenom_mul_pencilOf hf)
  rw [map_mul, map_one, map_symbolDenom, reflectHom_X, map_reflectHom_map_C] at h
  exact h

/-- The staircase determinant `𝒟_{n,k}` as a polynomial in the spectral parameter
(`eq:dualJT-main`). -/
noncomputable def dPoly (f : PowerSeries K) (n k : ℕ) : Polynomial K :=
  (staircaseMatrix (fun m => coeff m (pencilOf f)) n k).det

/-- The residual polynomial `P_{n,k} = 𝒟_{n,k} / p^k` of `eq:Pnk`, defined by the
staircase of the exact quotients `B_m / p`. -/
noncomputable def pPoly (f : PowerSeries K) (n k : ℕ) : Polynomial K :=
  (staircaseMatrix (fun m =>
    coeff m ((1 - PowerSeries.map Polynomial.C f) * pencilOf f)) n k).det

/-- **Paper `eq:Pnk`.**  `𝒟_{n,k}(p) = p^k P_{n,k}(p)` as polynomials. -/
theorem dPoly_eq {f : PowerSeries K} (hf : constantCoeff f = 1) {n k : ℕ} (hkn : k ≤ n) :
    dPoly f n k = Polynomial.X ^ k * pPoly f n k :=
  det_staircase_eq_pow_mul _ (symbolDenom_mul_pencilOf hf) hkn

/-- The dual-symbol relation `f(-t) f^∨(t) = 1` of `eq:dual-def`, transported to
coefficients in `K[X]`. -/
theorem rescale_map_C {f g : PowerSeries K} (hg : PowerSeries.rescale (-1) f * g = 1) :
    PowerSeries.rescale (-1) (PowerSeries.map (Polynomial.C (R := K)) f)
      * PowerSeries.map Polynomial.C g = 1 := by
  have hC : ((-1 : Polynomial K)) = Polynomial.C ((-1 : K)) := by
    rw [Polynomial.C_neg, Polynomial.C_1]
  rw [hC, PowerSeries.rescale_map, ← map_mul, hg, map_one]

/-- **Paper `thm:exterior-duality`, `eq:P-duality`, at the polynomial level.**
`P^f_{n,k}(p) = (-1)^{k(n+1)} P^{f∨}_{n,k}(1-p)` as an identity in `K[X]`. -/
theorem pPoly_duality {f g : PowerSeries K} (hf : constantCoeff f = 1)
    (hg : PowerSeries.rescale (-1) f * g = 1) {n k : ℕ} (hkn : k ≤ n) :
    pPoly f n k
      = Polynomial.C ((-1 : K) ^ (k * (n + 1))) * reflectHom (pPoly g n k) := by
  have hgf : constantCoeff g = 1 := by
    have h := congrArg constantCoeff hg
    rw [map_mul, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      hf, one_mul] at h
    exact h
  have hX : (Polynomial.X : Polynomial K) ≠ 0 := Polynomial.X_ne_zero
  have hX' : (1 : Polynomial K) - Polynomial.X ≠ 0 := fun hz => by
    have hd := congrArg Polynomial.natDegree hz
    rw [natDegree_one_sub_X, Polynomial.natDegree_zero] at hd
    exact one_ne_zero hd
  have hmain := det_staircase_P_duality hX hX' (rescale_map_C hg)
    (symbolDenom_mul_pencilOf hf) (symbolDenom_one_sub_X_mul_map_reflectHom hgf) hkn
  have hmapmul : PowerSeries.map reflectHom
        ((1 - PowerSeries.map Polynomial.C g) * pencilOf g)
      = (1 - PowerSeries.map Polynomial.C g)
          * PowerSeries.map reflectHom (pencilOf g) := by
    rw [map_mul, map_sub, map_one, map_reflectHom_map_C]
  have hdet : (staircaseMatrix (fun m =>
        coeff m ((1 - PowerSeries.map Polynomial.C g)
          * PowerSeries.map reflectHom (pencilOf g))) n k).det
      = reflectHom (pPoly g n k) := by
    rw [pPoly, RingHom.map_det]
    congr 1
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, staircaseMatrix_apply,
      staircaseMatrix_apply, ← PowerSeries.coeff_map, hmapmul]
  rw [pPoly, hmain, hdet, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1]

/-- **Paper `cor:zero-reflection`.**  Every zero of `P^f_{n,k}`, with multiplicity, is
the reflection `p ↦ 1 - p` of a zero of `P^{f∨}_{n,k}`. -/
theorem pPoly_rootMultiplicity {f g : PowerSeries K} (hf : constantCoeff f = 1)
    (hg : PowerSeries.rescale (-1) f * g = 1) {n k : ℕ} (hkn : k ≤ n) (r : K) :
    (pPoly f n k).rootMultiplicity r = (pPoly g n k).rootMultiplicity (1 - r) :=
  rootMultiplicity_reflect
    (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (pPoly_duality hf hg hkn) r

/-- **Paper `cor:zero-reflection`.**  The monic normalizations differ exactly by the
degree sign. -/
theorem pPoly_monicNorm {f g : PowerSeries K} (hf : constantCoeff f = 1)
    (hg : PowerSeries.rescale (-1) f * g = 1) {n k : ℕ} (hkn : k ≤ n)
    (hne : pPoly g n k ≠ 0) :
    monicNorm (pPoly f n k)
      = Polynomial.C ((-1 : K) ^ (pPoly f n k).natDegree)
          * reflectHom (monicNorm (pPoly g n k)) :=
  monicNorm_reflect (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hne
    (pPoly_duality hf hg hkn)

/-- **Paper `cor:self-dual`.**  For a self-dual symbol `f = f^∨` the rank-`k` band is
symmetric about `1/2`. -/
theorem pPoly_selfDual_isRoot_iff {f : PowerSeries K} (hf : constantCoeff f = 1)
    (hself : PowerSeries.rescale (-1) f * f = 1) {n k : ℕ} (hkn : k ≤ n) (r : K) :
    (pPoly f n k).IsRoot r ↔ (pPoly f n k).IsRoot (1 - r) :=
  isRoot_reflect (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))
    (pPoly_duality hf hself hkn) r

/-- **Paper `cor:self-dual`.**  For a self-dual symbol, if `k(n+1)` is odd then
`p = 1/2` is a zero of the rank-`k` band polynomial. -/
theorem pPoly_selfDual_isRoot_half {f : PowerSeries K} (h2 : (2 : K) ≠ 0)
    (hf : constantCoeff f = 1) (hself : PowerSeries.rescale (-1) f * f = 1)
    {n k : ℕ} (hkn : k ≤ n) (hodd : Odd (k * (n + 1))) :
    (pPoly f n k).IsRoot (2⁻¹ : K) :=
  selfDual_isRoot_half hodd h2 (pPoly_duality hf hself hkn)

/-- **Paper `cor:self-dual`, in the paper's own hypothesis.**  For a self-dual symbol,
if `P_{n,k} ≢ 0` has odd residual degree then `p = 1/2` is a zero. -/
theorem pPoly_selfDual_isRoot_half_of_odd_natDegree {f : PowerSeries K} (h2 : (2 : K) ≠ 0)
    (hf : constantCoeff f = 1) (hself : PowerSeries.rescale (-1) f * f = 1)
    {n k : ℕ} (hkn : k ≤ n) (hne : pPoly f n k ≠ 0)
    (hodd : Odd (pPoly f n k).natDegree) :
    (pPoly f n k).IsRoot (2⁻¹ : K) :=
  selfDual_isRoot_half_of_odd_natDegree h2 hne (pPoly_duality hf hself hkn) hodd

end PolyLevel

end EdreiClass
