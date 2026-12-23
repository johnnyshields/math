/-
# The staircase minor factors as `p^k P_{n,k}(p)`, and when that is positive

`../shields-2026-exterior-sinc-hierarchies.tex`, §3 `prop:degree-parity`: for
`n ≥ k` the staircase minor is divisible by `p^k`, and the quotient `P_{n,k}` is
a polynomial in the spectral parameter.  §7 `cor:staircase-critical-positive`
then reads `D_{n,k}(p_r) > 0` off two properties of `P_{n,k}`: a positive leading
coefficient, and every root strictly below `p_r`.

Both halves are proved here.  The divisibility comes from `pencil_geometric` —
`B_m(p) = ∑_{ℓ=1}^m p^ℓ [t^m]h^ℓ` visibly has a factor `p` for `m ≥ 1`, and for
`n ≥ k` every entry of the `k × k` staircase matrix carries index `≥ 1`, so
`det` scales by `p^k`.  The positivity is the elementary fact that a real
polynomial splitting with positive leading coefficient is positive to the right
of its largest root.

What this buys is a division of labor.  `staircaseMinor_pos_of_roots_lt` shows
that `SincInputs.Dpr_pos` needs exactly two inputs and no more: real-rootedness
of `P_{n,k}` (`prop:degree-parity`, via total nonnegativity of `T_{n,k}` and the
reality of the eigenvalues of a totally nonnegative matrix) and the location of
the edge above every root (§7 `thm:hierarchy`).  Neither is assumed here.  The
first is now proved in `PencilSpectrum`, on the scope stated there, together with
the positive leading coefficient; the second is what remains.

Sorry-free and axiom-clean.
-/
import EdreiClass.Base.Staircase

open scoped BigOperators
open PowerSeries

namespace EdreiClass

variable {R : Type*} [CommRing R]

/-
[COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/StaircaseFactor.lean, verbatim apart from
the namespace and import renaming.  Building block reused here; not new mathematics
of this paper.
-/

/-! ### The factor `p` in every pencil coefficient (§10 `sec:scalar`) -/

/-- The pencil coefficient with its factor `p` removed:
`B_m(p) = p · Q_m(p)` with `Q_m(p) = ∑_{ℓ=1}^m p^{ℓ-1}[t^m]h^ℓ`.  Written out
rather than obtained by choice, so the quotient is a definite element. -/
noncomputable def pencilQuot (p : R) (d : ℕ → R) (m : ℕ) : R :=
  ∑ ℓ ∈ Finset.Icc 1 m, p ^ (ℓ - 1) * coeff m (hSeries d ^ ℓ)

/-- **Paper §10 `sec:scalar`.**  Every pencil coefficient of positive index is
divisible by `p`: `B_m(p) = p · Q_m(p)` for `m ≥ 1`.  Immediate from the
geometric description, whose every term carries `p^ℓ` with `ℓ ≥ 1`. -/
theorem coeff_pencilInv_eq_mul (p : R) (d : ℕ → R) (m : ℕ) (hm : 1 ≤ m) :
    coeff m (pencilInv p d) = p * pencilQuot p d m := by
  rw [pencil_geometric p d _ (pencilDenom_mul_pencilInv p d) m hm, pencilQuot,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  have hpow : p ^ ℓ = p * p ^ (ℓ - 1) := by
    conv_lhs => rw [show ℓ = (ℓ - 1) + 1 from by omega]
    ring
  rw [hpow, mul_assoc]

/-! ### `p^k` divides the staircase minor (§3 `prop:degree-parity`) -/

/-- The staircase minor of the reduced pencil coefficients: `det[Q_{n-i+j}(p)]`.
For `n ≥ k` this is `P_{n,k}` of `prop:degree-parity` evaluated at `p`. -/
noncomputable def staircaseQuot (p : R) (d : ℕ → R) (k n : ℕ) : R :=
  (Matrix.of fun i j : Fin k => pencilQuot p d (n + j - i)).det

/-- **Paper §3 `prop:degree-parity`, the divisibility.**  For `n ≥ k`,
`D_{n,k}(p) = p^k P_{n,k}(p)`.  Every entry of the `k × k` staircase matrix has
index `n - i + j ≥ n - k + 1 ≥ 1`, hence a factor `p`; pulling it out of each of
the `k` rows scales the determinant by `p^k`. -/
theorem staircaseMinor_eq_pow_mul (p : R) (d : ℕ → R) (k n : ℕ) (hn : k ≤ n) :
    staircaseMinor p d k n = p ^ k * staircaseQuot p d k n := by
  have hmat : (Matrix.of fun i j : Fin k => staircaseEntry p d n i j)
      = p • Matrix.of fun i j : Fin k => pencilQuot p d (n + j - i) := by
    ext i j
    have hi : (i : ℕ) < k := i.isLt
    have hlt : ¬ n + (j : ℕ) < (i : ℕ) := by omega
    have hm : 1 ≤ n + (j : ℕ) - (i : ℕ) := by omega
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, staircaseEntry,
      ite_eq_right hlt]
    exact coeff_pencilInv_eq_mul p d _ hm
  rw [staircaseMinor, hmat, Matrix.det_smul, Fintype.card_fin, staircaseQuot]

/-! ### The staircase minor as a polynomial in the spectral parameter

Forming the pencil over `S[X]` with `p` the indeterminate turns `D_{n,k}` into an
actual polynomial, whose evaluation at a scalar `p` recovers the scalar minor.
This is what makes "the roots of `P_{n,k}`" a statement about a Mathlib
`Polynomial` rather than about an informal function of `p`. -/

section Poly

variable {S : Type*} [CommRing S]

/-- Base change commutes with the pencil inverse: a ring map applied
coefficientwise to `F_p` gives the pencil of the image data.  Both sides invert
the same series, and inverses in a commutative ring are unique. -/
theorem pencilInv_map {R' : Type*} [CommRing R'] (φ : S →+* R') (p : S) (d : ℕ → S) :
    PowerSeries.map φ (pencilInv p d) = pencilInv (φ p) (fun j => φ (d j)) := by
  have hden : PowerSeries.map φ (pencilDenom p d)
      = pencilDenom (φ p) (fun j => φ (d j)) := by
    rw [pencilDenom, pencilDenom, map_sub, map_one, map_mul, PowerSeries.map_C,
      map_hSeries]
  have h1 : pencilDenom (φ p) (fun j => φ (d j))
      * PowerSeries.map φ (pencilInv p d) = 1 := by
    rw [← hden, ← map_mul, pencilDenom_mul_pencilInv, map_one]
  have hc : pencilInv (φ p) (fun j => φ (d j))
      * pencilDenom (φ p) (fun j => φ (d j)) = 1 := by
    rw [mul_comm]; exact pencilDenom_mul_pencilInv _ _
  calc PowerSeries.map φ (pencilInv p d)
      = (pencilInv (φ p) (fun j => φ (d j)) * pencilDenom (φ p) (fun j => φ (d j)))
          * PowerSeries.map φ (pencilInv p d) := by rw [hc, one_mul]
    _ = pencilInv (φ p) (fun j => φ (d j))
          * (pencilDenom (φ p) (fun j => φ (d j))
              * PowerSeries.map φ (pencilInv p d)) := mul_assoc _ _ _
    _ = pencilInv (φ p) (fun j => φ (d j)) := by rw [h1, mul_one]

/-- **Paper §1 `eq:staircase-intro`, over `S[X]`.**  The staircase minor formed
with the indeterminate as spectral parameter: a genuine polynomial `D_{n,k}(X)`. -/
noncomputable def staircasePoly (d : ℕ → S) (k n : ℕ) : Polynomial S :=
  staircaseMinor (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)) k n

/-- Evaluating the polynomial staircase minor at `p` gives the scalar one. -/
theorem staircasePoly_eval (d : ℕ → S) (k n : ℕ) (p : S) :
    (staircasePoly d k n).eval p = staircaseMinor p d k n := by
  have hcoeff : ∀ m : ℕ,
      Polynomial.eval p (coeff m (pencilInv (Polynomial.X : Polynomial S)
        (fun j => Polynomial.C (d j)))) = coeff m (pencilInv p d) := by
    intro m
    have h := congrArg (coeff m) (pencilInv_map (Polynomial.evalRingHom p)
      (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)))
    rw [PowerSeries.coeff_map] at h
    simpa using h
  rw [staircasePoly, staircaseMinor, staircaseMinor,
    ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    staircaseEntry, Polynomial.coe_evalRingHom]
  split_ifs with h
  · exact Polynomial.eval_zero
  · exact hcoeff _

/-- **Paper §3 `prop:degree-parity`.**  The reduced staircase polynomial
`P_{n,k} = D_{n,k}/X^k`, as a polynomial. -/
noncomputable def staircaseReduced (d : ℕ → S) (k n : ℕ) : Polynomial S :=
  staircaseQuot (Polynomial.X : Polynomial S) (fun j => Polynomial.C (d j)) k n

/-- **Paper §3 `prop:degree-parity`.**  `D_{n,k} = X^k P_{n,k}` as polynomials,
for `n ≥ k`. -/
theorem staircasePoly_eq (d : ℕ → S) (k n : ℕ) (hn : k ≤ n) :
    staircasePoly d k n = Polynomial.X ^ k * staircaseReduced d k n :=
  staircaseMinor_eq_pow_mul _ _ k n hn

/-- The scalar form of the factorization: `D_{n,k}(p) = p^k P_{n,k}(p)` with
`P_{n,k}` the polynomial of `staircaseReduced`. -/
theorem staircaseMinor_eq_eval (d : ℕ → S) (k n : ℕ) (hn : k ≤ n) (p : S) :
    staircaseMinor p d k n = p ^ k * (staircaseReduced d k n).eval p := by
  rw [← staircasePoly_eval, staircasePoly_eq d k n hn, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X]

end Poly

/-! ### Positivity to the right of the largest root

Two forms.  The second needs strictly less: **not that `P_{n,k}` splits over `ℝ`,
only that it has no real root at or above `p_r`.**  A polynomial with positive
leading coefficient is eventually positive, and without a root on `[p_r, ∞)` it
cannot change sign there.  That matters, because splitting is the expensive
input — it is what `prop:degree-parity` extracts from the eigenvalues of a
totally nonnegative matrix — and the weaker hypothesis does not need it. -/

/-- A real polynomial with positive leading coefficient and **no real root at or
above `p`** is positive at `p`.  It is eventually positive and cannot change sign
without a root, so the intermediate value theorem closes it. -/
theorem eval_pos_of_no_root_ge {P : Polynomial ℝ} (hlead : 0 < P.leadingCoeff)
    {p : ℝ} (hroots : ∀ r, p ≤ r → P.eval r ≠ 0) :
    0 < P.eval p := by
  rcases eq_or_lt_of_le (Polynomial.zero_le_degree_iff.mpr
      (fun h => by simp [h] at hlead) : (0 : WithBot ℕ) ≤ P.degree) with hdeg | hdeg
  · -- Constant: the value is the leading coefficient.
    have hnd : P.natDegree = 0 :=
      Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr hdeg.symm.le
    have hP : P = Polynomial.C P.leadingCoeff := by
      rw [Polynomial.leadingCoeff, hnd]
      exact Polynomial.eq_C_of_degree_eq_zero hdeg.symm
    rw [hP, Polynomial.eval_C]; exact hlead
  · -- Positive degree: eventually positive, so a sign change would need a root.
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((P.tendsto_atTop_of_leadingCoeff_nonneg hdeg hlead.le).eventually_gt_atTop 0)
    rcases lt_or_ge (P.eval p) 0 with hneg | hpos
    · exfalso
      have hpM : p ≤ max p M := le_max_left _ _
      have hMpos : 0 < P.eval (max p M) := hM _ (le_max_right _ _)
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc hpM
        (Polynomial.continuous P).continuousOn
        (Set.mem_Icc.mpr ⟨hneg.le, hMpos.le⟩)
      exact hroots r (Set.mem_Icc.mp hr).1 hr0
    · exact lt_of_le_of_ne hpos (Ne.symm (hroots p le_rfl))

/-- **Paper §7 `cor:staircase-critical-positive`, the reduction that needs least.**
`D_{n,k}(p_r) > 0` follows from a positive leading coefficient of `P_{n,k}` plus
the absence of a parameter zero at or above `p_r`.  Real-rootedness is *not*
needed — which removes the total-positivity dependence from this half of
`SincInputs.Dpr_pos` entirely. -/
theorem staircaseMinor_pos_of_no_root_ge (d : ℕ → ℝ) (k n : ℕ) (hn : k ≤ n)
    {pr : ℝ} (hpr : 0 < pr)
    (hlead : 0 < (staircaseReduced d k n).leadingCoeff)
    (hroots : ∀ r, pr ≤ r → (staircaseReduced d k n).eval r ≠ 0) :
    0 < staircaseMinor pr d k n := by
  rw [staircaseMinor_eq_eval d k n hn]
  exact mul_pos (pow_pos hpr k) (eval_pos_of_no_root_ge hlead hroots)

/-! ### The same conclusion from the splitting hypothesis -/

/-- A real polynomial that splits over `ℝ`, has positive leading coefficient, and
has every root strictly below `p`, is positive at `p`.  Writing it as
`leadingCoeff · ∏(X − r)` makes every factor positive. -/
theorem eval_pos_of_roots_lt {P : Polynomial ℝ}
    (hsplit : Multiset.card P.roots = P.natDegree) (hlead : 0 < P.leadingCoeff)
    {p : ℝ} (hroots : ∀ r ∈ P.roots, r < p) :
    0 < P.eval p := by
  have hfac : P.eval p = P.leadingCoeff * (P.roots.map fun a => p - a).prod := by
    conv_lhs => rw [← Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hsplit]
    have hmap : Multiset.map
          (Polynomial.eval p ∘ fun a : ℝ => Polynomial.X - Polynomial.C a) P.roots
        = P.roots.map fun a => p - a :=
      Multiset.map_congr rfl fun r _ => by simp
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map, hmap]
  rw [hfac]
  refine mul_pos hlead (Multiset.prod_pos fun x hx => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hx
  exact sub_pos.mpr (hroots r hr)

/-- **Paper §7 `cor:staircase-critical-positive`, the reduction.**
`D_{n,k}(p_r) > 0` follows from exactly two properties of `P_{n,k}` and nothing
else: that it splits over `ℝ` with positive leading coefficient, and that every
one of its roots lies strictly below `p_r`.

This is the whole of the elementary content of `SincInputs.Dpr_pos`.  The two
hypotheses are the paper's `prop:degree-parity` (real-rootedness, from total
nonnegativity of `T_{n,k}`) and §7 `thm:hierarchy` (the edge sits above every
parameter zero); both are recorded as gaps in `MathlibGaps`. -/
theorem staircaseMinor_pos_of_roots_lt (d : ℕ → ℝ) (k n : ℕ) (hn : k ≤ n)
    {pr : ℝ} (hpr : 0 < pr)
    (hsplit : Multiset.card (staircaseReduced d k n).roots
      = (staircaseReduced d k n).natDegree)
    (hlead : 0 < (staircaseReduced d k n).leadingCoeff)
    (hroots : ∀ r ∈ (staircaseReduced d k n).roots, r < pr) :
    0 < staircaseMinor pr d k n := by
  rw [staircaseMinor_eq_eval d k n hn]
  exact mul_pos (pow_pos hpr k) (eval_pos_of_roots_lt hsplit hlead hroots)

end EdreiClass
