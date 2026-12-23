/-
# The reduced staircase polynomial splits over the reals

`../shields-2026-exterior-sinc-hierarchies.tex`, §3 `prop:degree-parity`: the
parameter zeros of `P_{n,k} = D_{n,k}/p^k` are the images `p = μ/(1+μ)` of the
eigenvalues `μ` of `A_{n,k} = -T_{n,k}^{-1}S_n^k`, and those are real because
`Σ A_{n,k} Σ = (-1)^{k+1} K_{n,k}S_n^k` with `K_{n,k} = Σ T_{n,k}^{-1} Σ` totally
nonnegative.

Every step is now available:

* `DualJT.staircaseMinor_eq_det_pencilWindow` — `D_{n,k}(p) = det(pT_{n,k}+(1-p)S_n^k)`;
* `JacobiMinor.minorsNonneg_sigmaConj_inv` — `K_{n,k}` is totally nonnegative;
* `minorsNonneg_shiftPow` below and `Bidiagonal.MinorsNonneg.mul` — so is `K_{n,k}S_n^k`;
* `Smoothing.charpoly_roots_card_of_minorsNonneg` — its characteristic polynomial
  splits over `ℝ`;
* `JacobiMinor.charpoly_sigmaConj` — and so does that of `A_{n,k}`.

The Möbius change of variable is carried as a **polynomial identity** rather than
a substitution: writing the eigenvalue multiset as `ρ`,
\[
  D_{n,k}(p)=\det T_{n,k}\prod_{\mu\in\rho}\bigl((1+\mu)p-\mu\bigr),
\]
which is checked at every real `p` and then promoted by
`Polynomial.eq_of_infinite_eval_eq`.  Each factor is linear, so `D_{n,k}` splits,
and `P_{n,k}` divides it.

**Scope.**  The hypotheses are that the Toeplitz window is totally nonnegative
with positive determinant, and that the rank `k` is odd — the paper's case, where
`Σ A_{n,k} Σ` is `K_{n,k}S_n^k` on the nose.  Total nonnegativity of the window
is `lem:strict-pf`'s Aissen–Schoenberg–Whitney input, proved here for a finite
Pólya-frequency symbol by `ToeplitzMul.minorsNonneg_rootProd`; positivity of its
determinant is `eq:strict-rect`, which the paper obtains from an exponential
factor or from Schur positivity in infinitely many variables and which is *not*
proved here.  `oneRootSymbol` inhabits the whole scope outright, so the results
below are not statements about an empty class; it is the smallest such symbol, not
the paper's regime.

Sorry-free and axiom-clean.
-/
import ExtSinc.DualJT
import ExtSinc.Smoothing

open Finset PowerSeries

namespace ExtSinc

/-! ### The shift is totally nonnegative

Only the identity permutation contributes to an increasing-selection minor of the
`k`-fold shift: an inversion would need the two band conditions
`g a = f(σ a) + k` to reverse two increasing selections at once. -/

theorem minorsNonneg_shiftPow (k n r : ℕ) : MinorsNonneg r (shiftPow (R := ℝ) k n) := by
  intro f g hf hg
  rw [mem_increasingSelections] at hf hg
  have hdiag : ((shiftPow (R := ℝ) k n).submatrix f g).det
      = ∏ a, shiftPow (R := ℝ) k n (f a) (g a) := by
    rw [Matrix.det_apply, Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
    · simp
    · intro σ _ hσ
      have hinv : ∃ a b, a < b ∧ σ b < σ a := by
        by_contra hc
        push Not at hc
        exact hσ (perm_eq_one_of_strictMono fun a b hab => lt_of_le_of_ne (hc a b hab)
          (fun he => absurd (σ.injective he) (ne_of_lt hab)))
      obtain ⟨a, b, hab, hba⟩ := hinv
      have hband : ∀ i : Fin r, ((shiftPow (R := ℝ) k n).submatrix f g) (σ i) i ≠ 0 →
          (g i : ℕ) = (f (σ i) : ℕ) + k := by
        intro i hi
        by_contra hc
        exact hi (by simp [Matrix.submatrix_apply, shiftPow, hc])
      by_cases ha : ((shiftPow (R := ℝ) k n).submatrix f g) (σ a) a = 0
      · exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ a) ha)
      · by_cases hb : ((shiftPow (R := ℝ) k n).submatrix f g) (σ b) b = 0
        · exact smul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ b) hb)
        · exfalso
          have h1 := hband a ha
          have h2 := hband b hb
          have hfba : (f (σ b) : ℕ) < (f (σ a) : ℕ) := hf hba
          have hgab : (g a : ℕ) < (g b : ℕ) := hg hab
          omega
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hdiag]
  refine Finset.prod_nonneg fun a _ => ?_
  simp only [shiftPow, Matrix.of_apply]
  split_ifs <;> norm_num

/-- The `k`-fold shift is checkerboard-odd: `Σ S_n^k Σ = (-1)^k S_n^k`. -/
theorem sigmaConj_shiftPow (k n : ℕ) :
    sigmaConj (shiftPow (R := ℝ) k n) = (-1 : ℝ) ^ k • shiftPow (R := ℝ) k n := by
  ext i j
  rw [sigmaConj_apply, Matrix.smul_apply, smul_eq_mul, shiftPow]
  simp only [Matrix.of_apply]
  by_cases h : (j : ℕ) = (i : ℕ) + k
  · rw [ite_eq_left h, h,
      show (i : ℕ) + ((i : ℕ) + k) = 2 * (i : ℕ) + k from by omega, pow_add, pow_mul]
    simp
  · rw [ite_eq_right h, mul_zero, mul_zero]

/-! ### The eigenvalue factorization of the pencil determinant -/

/-- `det (a·I − b·A)` is the eigenvalue product `∏ (a − bμ)` for a matrix whose
characteristic polynomial splits.  The `b = 0` case is the empty scaling. -/
theorem det_smul_one_sub_smul {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hsplit : A.charpoly.Splits) (a b : ℝ) :
    (a • (1 : Matrix (Fin n) (Fin n) ℝ) - b • A).det
      = (A.charpoly.roots.map fun r => a - b * r).prod := by
  have hcard : Multiset.card A.charpoly.roots = n := by
    rw [← hsplit.natDegree_eq_card_roots, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hdet : ∀ t : ℝ, (t • (1 : Matrix (Fin n) (Fin n) ℝ) - A).det
      = (A.charpoly.roots.map fun r => t - r).prod := by
    intro t
    rw [← hsplit.eval_eq_prod_roots_of_monic A.charpoly_monic t, Matrix.eval_charpoly,
      Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal]
  rcases eq_or_ne b 0 with rfl | hb
  · rw [zero_smul, sub_zero, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
    rw [show (A.charpoly.roots.map fun r => a - 0 * r)
        = A.charpoly.roots.map fun _ => a from Multiset.map_congr rfl fun r _ => by ring,
      Multiset.map_const', Multiset.prod_replicate, hcard]
  · have hfac : a • (1 : Matrix (Fin n) (Fin n) ℝ) - b • A
        = b • ((a / b) • (1 : Matrix (Fin n) (Fin n) ℝ) - A) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ _ hb]
    have hmul : (A.charpoly.roots.map fun r => a - b * r).prod
        = (A.charpoly.roots.map fun _ : ℝ => b).prod
          * (A.charpoly.roots.map fun r => a / b - r).prod := by
      rw [← Multiset.prod_map_mul]
      exact congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => by field_simp)
    rw [hfac, Matrix.det_smul, Fintype.card_fin, hdet, hmul, Multiset.map_const',
      Multiset.prod_replicate, hcard]

/-! ### The spectral bridge -/

variable {d : ℕ → ℝ} {k n : ℕ}

/-- The matrix whose spectrum carries the parameter zeros:
`A_{n,k} = -T_{n,k}^{-1}S_n^k`, transposed as everywhere in `DualJT`. -/
noncomputable def pencilMap (d : ℕ → ℝ) (k n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  -((symbolWindow d k n)⁻¹ * shiftPow k n)

/-- **Paper §3 `prop:degree-parity`, the reality input.**  For odd `k`,
`Σ A_{n,k} Σ = K_{n,k}S_n^k` is totally nonnegative, so the characteristic
polynomial of `A_{n,k}` splits over `ℝ`. -/
theorem splits_charpoly_pencilMap (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    (pencilMap d k n).charpoly.Splits := by
  have hconj : sigmaConj (pencilMap d k n)
      = sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n := by
    rw [pencilMap, sigmaConj_neg, sigmaConj_mul, sigmaConj_shiftPow, hodd.neg_one_pow]
    ext i j
    simp [Matrix.mul_apply]
  have hKS : ∀ r, MinorsNonneg r (sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n) :=
    fun r => (minorsNonneg_sigmaConj_inv hTN hdet r).mul (minorsNonneg_shiftPow k n r)
  rw [Polynomial.splits_iff_card_roots, ← charpoly_sigmaConj, hconj,
    charpoly_roots_card_of_minorsNonneg _ hKS, ← hconj, charpoly_sigmaConj,
    Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- **Paper §3 `eq:pencil-det-general`, in Möbius form.**  The staircase
polynomial factors over `ℝ` into linear factors indexed by the spectrum, one
factor `(1+μ)X - μ` per eigenvalue: the parameter zero `p = μ/(1+μ)` cleared of
its denominator, with `μ = -1` contributing a constant, which is the "zero at
infinity" the proposition records. -/
theorem staircasePoly_eq_prod (hd0 : d 0 = 1) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    staircasePoly d k n
      = Polynomial.C (symbolWindow d k n).det
        * ((pencilMap d k n).charpoly.roots.map fun r =>
            Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r).prod := by
  have hsplit := splits_charpoly_pencilMap hodd hTN hdet
  have hTinv : symbolWindow d k n * (symbolWindow d k n)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (ne_of_gt hdet))
  refine Polynomial.eq_of_infinite_eval_eq _ _ ?_
  have huniv : {p : ℝ | Polynomial.eval p (staircasePoly d k n)
      = Polynomial.eval p (Polynomial.C (symbolWindow d k n).det
          * ((pencilMap d k n).charpoly.roots.map fun r =>
              Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r).prod)} = Set.univ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [staircasePoly_eval, staircaseMinor_eq_det_pencilWindow p d hd0]
    -- the pencil factors through the symbol window
    have hfactor : pencilWindow p d k n
        = symbolWindow d k n
          * (p • (1 : Matrix (Fin n) (Fin n) ℝ) - (1 - p) • pencilMap d k n) := by
      rw [pencilMap, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul,
        Matrix.mul_neg, ← Matrix.mul_assoc, hTinv, Matrix.one_mul, pencilWindow]
      simp
    rw [hfactor, Matrix.det_mul, det_smul_one_sub_smul _ hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod,
      Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r _ => ?_)
    simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [huniv]
  exact Set.infinite_univ

/-- **Paper §3 `prop:degree-parity`, the real-rootedness.**  For an odd exterior
rank and a totally nonnegative Toeplitz window of positive determinant, the
reduced staircase polynomial `P_{n,k} = D_{n,k}/p^k` splits over `ℝ`. -/
theorem splits_staircaseReduced (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    (staircaseReduced d k n).Splits := by
  have hprod := staircasePoly_eq_prod hd0 hodd hTN hdet
  -- the product of linear factors splits
  have hlin : ∀ r : ℝ,
      (Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r : Polynomial ℝ).Splits := by
    intro r
    rcases eq_or_ne (1 + r) 0 with h0 | h0
    · rw [h0]
      simp
    · rw [show (Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r : Polynomial ℝ)
          = Polynomial.C (1 + r) * (Polynomial.X - Polynomial.C (r / (1 + r))) from by
        rw [mul_sub, ← Polynomial.C_mul, mul_div_cancel₀ _ h0]]
      exact (Polynomial.Splits.X_sub_C _).C_mul _
  have hsplitPoly : (staircasePoly d k n).Splits := by
    rw [hprod]
    exact (Polynomial.Splits.multisetProd fun q hq => by
      obtain ⟨r, _, rfl⟩ := Multiset.mem_map.mp hq
      exact hlin r).C_mul _
  -- the staircase polynomial is nonzero: at `p = 1` it is `det T_{n,k} > 0`
  have hne : staircasePoly d k n ≠ 0 := by
    intro hzero
    have hval : (staircasePoly d k n).eval 1 = (symbolWindow d k n).det := by
      rw [staircasePoly_eval, staircaseMinor_eq_det_pencilWindow 1 d hd0, pencilWindow]
      simp
    rw [hzero, Polynomial.eval_zero] at hval
    exact absurd hval.symm (ne_of_gt hdet)
  exact hsplitPoly.of_dvd hne ⟨Polynomial.X ^ k, by rw [staircasePoly_eq d k n hkn]; ring⟩

/-- **Paper §3 `prop:degree-parity`.**  `P_{n,k}` has as many real roots, counted
with multiplicity, as its degree.  This is exactly the hypothesis `hsplit` of
`StaircaseFactor.staircaseMinor_pos_of_roots_lt`. -/
theorem card_roots_staircaseReduced (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    Multiset.card (staircaseReduced d k n).roots = (staircaseReduced d k n).natDegree :=
  Polynomial.splits_iff_card_roots.mp (splits_staircaseReduced hd0 hkn hodd hTN hdet)

/-! ### The eigenvalues are nonnegative, and what that pins down

`TotallyNonneg.charpoly_roots_nonneg` puts the spectrum of `K_{n,k}S_n^k` in
`[0,∞)`, so every linear factor `(1+μ)X - μ` has its root at `μ/(1+μ) ∈ [0,1)`
and positive leading coefficient.  That discharges the *second* hypothesis of
`StaircaseFactor.staircaseMinor_pos_of_roots_lt` as well, and confines the
parameter zeros to `[0,1)`.  `prop:degree-parity` places them in the open
interval `(0,1)`; excluding the endpoint `0` needs the exact vanishing order of
the pencil determinant there, which is not formalized. -/

theorem roots_charpoly_pencilMap_nonneg (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det)
    {μ : ℝ} (hμ : μ ∈ (pencilMap d k n).charpoly.roots) : 0 ≤ μ := by
  have hconj : sigmaConj (pencilMap d k n)
      = sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n := by
    rw [pencilMap, sigmaConj_neg, sigmaConj_mul, sigmaConj_shiftPow, hodd.neg_one_pow]
    ext i j
    simp [Matrix.mul_apply]
  refine charpoly_roots_nonneg (A := sigmaConj ((symbolWindow d k n)⁻¹) * shiftPow k n)
    (fun r => (minorsNonneg_sigmaConj_inv hTN hdet r).mul (minorsNonneg_shiftPow k n r)) ?_
  rwa [← hconj, charpoly_sigmaConj]

/-- **Paper §3 `prop:degree-parity`, the confinement.**  Every parameter zero of
`P_{n,k}` lies in `[0,1)`: it is `μ/(1+μ)` at a nonnegative eigenvalue. -/
theorem roots_staircaseReduced_mem_Ico (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det)
    {x : ℝ} (hx : x ∈ (staircaseReduced d k n).roots) : 0 ≤ x ∧ x < 1 := by
  have hroot : (staircasePoly d k n).eval x = 0 := by
    rw [staircasePoly_eq d k n hkn, Polynomial.eval_mul,
      Polynomial.IsRoot.eq_zero (Polynomial.isRoot_of_mem_roots hx), mul_zero]
  rw [staircasePoly_eq_prod hd0 hodd hTN hdet, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_multiset_prod, Multiset.map_map] at hroot
  have hmapeq : ((pencilMap d k n).charpoly.roots.map
        (Polynomial.eval x ∘ fun r => Polynomial.C (1 + r) * Polynomial.X - Polynomial.C r))
      = (pencilMap d k n).charpoly.roots.map fun r => (1 + r) * x - r :=
    Multiset.map_congr rfl fun r _ => by simp
  rw [hmapeq] at hroot
  have hprod : ((pencilMap d k n).charpoly.roots.map fun r => (1 + r) * x - r).prod = 0 :=
    (mul_eq_zero.mp hroot).resolve_left (ne_of_gt hdet)
  obtain ⟨μ, hμ, hzero⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hprod)
  have hμ0 : 0 ≤ μ := roots_charpoly_pencilMap_nonneg hodd hTN hdet hμ
  constructor
  · nlinarith [hzero]
  · nlinarith [hzero]

/-- **Paper §3 `prop:degree-parity`, the leading coefficient.**  `P_{n,k}` has a
positive leading coefficient: it is `det T_{n,k}\prod(1+\mu)` over the spectrum,
and every eigenvalue is nonnegative. -/
theorem leadingCoeff_staircaseReduced_pos (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) :
    0 < (staircaseReduced d k n).leadingCoeff := by
  have hlc : (staircasePoly d k n).leadingCoeff
      = (symbolWindow d k n).det
        * ((pencilMap d k n).charpoly.roots.map fun r => 1 + r).prod := by
    rw [staircasePoly_eq_prod hd0 hodd hTN hdet, Polynomial.leadingCoeff_mul,
      Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_multiset_prod, Multiset.map_map]
    congr 1
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun r hr => ?_)
    have hr0 : 0 ≤ r := roots_charpoly_pencilMap_nonneg hodd hTN hdet hr
    have h1 : (1 : ℝ) + r ≠ 0 := by linarith
    simp only [Function.comp_apply, sub_eq_add_neg, ← Polynomial.C_neg]
    exact Polynomial.leadingCoeff_linear h1
  have hpos : 0 < (staircasePoly d k n).leadingCoeff := by
    rw [hlc]
    refine mul_pos hdet (Multiset.prod_pos fun y hy => ?_)
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
    have := roots_charpoly_pencilMap_nonneg hodd hTN hdet hr
    linarith
  rwa [staircasePoly_eq d k n hkn, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_X_pow,
    one_mul] at hpos

/-- **Paper §3 `eq:Pk-endpoints`, extended to the whole ray.**  The staircase
minor is positive at and beyond `p = 1`: each factor `(1+μ)p - μ` is at least
`1` there. -/
theorem staircaseMinor_pos_of_one_le (hd0 : d 0 = 1) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det) {p : ℝ} (hp : 1 ≤ p) :
    0 < staircaseMinor p d k n := by
  rw [← staircasePoly_eval, staircasePoly_eq_prod hd0 hodd hTN hdet, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
  refine mul_pos hdet (Multiset.prod_pos fun y hy => ?_)
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hy
  have hr0 : 0 ≤ r := roots_charpoly_pencilMap_nonneg hodd hTN hdet hr
  simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

/-! ### The hypothesis on the symbol, for a finite Pólya-frequency sequence

A minor of a window is a minor of the whole Toeplitz matrix, so
`ToeplitzMul.minorsNonneg_rootProd` supplies total nonnegativity of
`symbolWindow` for `f(-t) = ∏_{y ∈ ys}(1 + yt)` with every `y ≥ 0`.  The
remaining input, `det T_{n,k} > 0` (`eq:strict-rect`), is not proved here. -/

/-- Total nonnegativity passes to a window cut out by two increasing
selections. -/
theorem MinorsNonneg.submatrix {R : Type*} [CommRing R] [PartialOrder R] [IsOrderedRing R]
    {r N m : ℕ} {A : Matrix (Fin N) (Fin N) R} (hA : MinorsNonneg r A)
    {u v : Fin m → Fin N} (hu : StrictMono u) (hv : StrictMono v) :
    MinorsNonneg r (A.submatrix u v) := by
  intro f g hf hg
  rw [mem_increasingSelections] at hf hg
  exact hA (u ∘ f) (v ∘ g) (mem_increasingSelections.mpr (hu.comp hf))
    (mem_increasingSelections.mpr (hv.comp hg))

/-- The symbol window is the `n × n` window of the Toeplitz matrix of `f(-t)` on
rows `{k,…,k+n-1}` and columns `{0,…,n-1}`. -/
theorem symbolWindow_eq_submatrix {R : Type*} [CommRing R] (d : ℕ → R) (k n : ℕ) :
    symbolWindow d k n
      = (toeplitzLower d (k + n)).submatrix
          (fun i : Fin n => (⟨k + (i : ℕ), by omega⟩ : Fin (k + n)))
          (fun j : Fin n => (⟨(j : ℕ), by omega⟩ : Fin (k + n))) := by
  ext i j
  by_cases h : (j : ℕ) ≤ k + (i : ℕ)
  · have h2 : ¬ (k + (i : ℕ) < (j : ℕ)) := by omega
    simp [symbolWindow, toeplitzLower_apply, h, h2]
  · have h2 : k + (i : ℕ) < (j : ℕ) := by omega
    simp [symbolWindow, toeplitzLower_apply, h, h2]

/-- **Paper §3 `lem:strict-pf`, the nonnegativity half, for a finite
Pólya-frequency symbol.**  Every minor of `T_{n,k}` is nonnegative when
`f(-t) = ∏_{y ∈ ys}(1 + yt)` with each `y ≥ 0`. -/
theorem minorsNonneg_symbolWindow_rootProd {ys : List ℝ} (hy : ∀ y ∈ ys, 0 ≤ y)
    (k n r : ℕ) : MinorsNonneg r (symbolWindow (rootProdCoeff ys) k n) := by
  rw [symbolWindow_eq_submatrix]
  refine MinorsNonneg.submatrix (minorsNonneg_rootProd ys hy r (k + n)) ?_ ?_ <;>
    intro a b hab <;> exact Fin.mk_lt_mk.mpr (by have : (a : ℕ) < (b : ℕ) := hab; omega)

/-- The constant term of a finite Pólya-frequency symbol is `1`. -/
theorem rootProdCoeff_zero {R : Type*} [CommRing R] (ys : List R) :
    rootProdCoeff ys 0 = 1 := by
  induction ys with
  | nil => simp [rootProdCoeff]
  | cons y ys ih => simp [rootProdCoeff, convCoeff, ih]

/-! ### The scope hypothesis, read as a value of the staircase minor

`eq:strict-rect` is `det T_{n,k} > 0`, and `eq:Pk-endpoints` records it as
`P_{n,k}(1) = det T_{n,k}`.  In the pencil coordinates that is immediate: at
`p = 1` the shift term drops out. -/

/-- **Paper §3 `eq:Pk-endpoints`.**  `det T_{n,k} = D_{n,k}(1)`. -/
theorem det_symbolWindow_eq (hd0 : d 0 = 1) :
    (symbolWindow d k n).det = staircaseMinor 1 d k n := by
  rw [staircaseMinor_eq_det_pencilWindow 1 d hd0, pencilWindow]
  simp

/-! ### An instance of the whole scope

The smallest symbol on which every hypothesis holds outright: one root, at odd
rank `k = 1`.  Its pencil denominator is `1 - pyt`, so `B_n(p) = (py)^n` and the
scope hypotheses are all computations.  This makes the results above statements
about an inhabited class rather than a vacuous one; it does **not** exhibit the
paper's regime, where the symbol has infinitely many zeros. -/

/-- The one-root symbol `f(-t) = 1 + yt`. -/
def oneRootSymbol (y : ℝ) : ℕ → ℝ := rootProdCoeff [y]

theorem oneRootSymbol_zero (y : ℝ) : oneRootSymbol y 0 = 1 := rootProdCoeff_zero [y]

/-- The one-root pencil is the geometric series at rate `py`: its denominator is
`1 - C(py)X`, which is the degenerate pencil's denominator at spectral parameter
`py`. -/
theorem pencilInv_oneRootSymbol (y p : ℝ) (n : ℕ) :
    coeff n (pencilInv p (oneRootSymbol y)) = (p * y) ^ n := by
  have hden : pencilDenom p (oneRootSymbol y)
      = pencilDenom (p * y) (degenerateSymbol : ℕ → ℝ) := by
    have hcoeff : ∀ j, oneRootSymbol y j = if j = 0 then 1 else if j = 1 then y else 0 := by
      intro j
      simp only [oneRootSymbol, rootProdCoeff, convCoeff]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb
          simp [hb]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    have hh : hSeries (oneRootSymbol y) = PowerSeries.C y * (PowerSeries.X : PowerSeries ℝ) := by
      ext j
      rw [coeff_hSeries, hcoeff]
      rcases eq_or_ne j 0 with rfl | hj0
      · simp
      · rcases eq_or_ne j 1 with rfl | hj1
        · simp
        · simp [hj0, hj1, PowerSeries.coeff_X]
    rw [pencilDenom, pencilDenom, hh, hSeries_degenerateSymbol, map_mul, ← mul_assoc]
  have hinv : pencilInv p (oneRootSymbol y)
      = pencilInv (p * y) (degenerateSymbol : ℕ → ℝ) := by
    unfold pencilInv
    rw [hden]
  rw [hinv, pencilInv_degenerateSymbol]

/-- The one-root Toeplitz window has determinant `y^n`. -/
theorem det_symbolWindow_oneRoot (y : ℝ) (n : ℕ) :
    (symbolWindow (oneRootSymbol y) 1 n).det = y ^ n := by
  rw [det_symbolWindow_eq (oneRootSymbol_zero y), staircaseMinor_one,
    pencilInv_oneRootSymbol, one_mul]

theorem minorsNonneg_symbolWindow_oneRoot {y : ℝ} (hy : 0 ≤ y) (n r : ℕ) :
    MinorsNonneg r (symbolWindow (oneRootSymbol y) 1 n) :=
  minorsNonneg_symbolWindow_rootProd (by simpa using hy) 1 n r

/-- **The scope is inhabited: `P_{n,1}` splits over `ℝ` unconditionally** for the
one-root symbol. -/
theorem oneRoot_splits {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) :
    (staircaseReduced (oneRootSymbol y) 1 n).Splits :=
  splits_staircaseReduced (oneRootSymbol_zero y) hn odd_one
    (minorsNonneg_symbolWindow_oneRoot hy.le n)
    (by rw [det_symbolWindow_oneRoot]; positivity)

/-- Its parameter zeros lie in `[0,1)`, unconditionally. -/
theorem oneRoot_roots_mem_Ico {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ (staircaseReduced (oneRootSymbol y) 1 n).roots) : 0 ≤ x ∧ x < 1 :=
  roots_staircaseReduced_mem_Ico (oneRootSymbol_zero y) hn odd_one
    (minorsNonneg_symbolWindow_oneRoot hy.le n)
    (by rw [det_symbolWindow_oneRoot]; positivity) hx

/-- And its leading coefficient is positive, unconditionally. -/
theorem oneRoot_leadingCoeff_pos {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) :
    0 < (staircaseReduced (oneRootSymbol y) 1 n).leadingCoeff :=
  leadingCoeff_staircaseReduced_pos (oneRootSymbol_zero y) hn odd_one
    (minorsNonneg_symbolWindow_oneRoot hy.le n)
    (by rw [det_symbolWindow_oneRoot]; positivity)

/-- `D_{n,1}(X) = y^n X^n` for the one-root symbol: the minor is `(py)^n`, and the
polynomial with that value at every real `p` is unique. -/
theorem staircasePoly_oneRootSymbol (y : ℝ) :
    staircasePoly (oneRootSymbol y) 1 n = Polynomial.C (y ^ n) * Polynomial.X ^ n := by
  refine Polynomial.funext fun p => ?_
  rw [staircasePoly_eval, staircaseMinor_one, pencilInv_oneRootSymbol,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- **The reduced one-root polynomial is `y^n X^{n-1}`.**  Stripping the factor
`X^k = X` of `prop:degree-parity` from `D_{n,1} = y^n X^n` leaves a monomial, so
every parameter zero of `P_{n,1}` sits at the origin. -/
theorem staircaseReduced_oneRootSymbol (y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    staircaseReduced (oneRootSymbol y) 1 n
      = Polynomial.C (y ^ n) * Polynomial.X ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := staircasePoly_eq (oneRootSymbol y) 1 (m + 1) hn
  rw [staircasePoly_oneRootSymbol, pow_one] at h
  refine mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℝ)) ?_
  rw [← h, Nat.add_sub_cancel]
  ring

/-- **The edge separation of §7 `thm:hierarchy`, holding outright at rank one.**
Every parameter zero of `P_{n,1}` for the one-root symbol is `0`, so any positive
`p_r` lies strictly above all of them.  This is the one hypothesis of
`staircaseMinor_pos_of_edge_above_roots` that the paper obtains from the §4–§7
analysis, and on this symbol it is a computation. -/
theorem oneRoot_roots_lt {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n)
    {pr : ℝ} (hpr : 0 < pr)
    {x : ℝ} (hx : x ∈ (staircaseReduced (oneRootSymbol y) 1 n).roots) : x < pr := by
  have hev := Polynomial.isRoot_of_mem_roots hx
  rw [Polynomial.IsRoot.def, staircaseReduced_oneRootSymbol y hn, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X] at hev
  rcases mul_eq_zero.mp hev with h | h
  · exact absurd h (by positivity)
  · rcases Nat.eq_zero_or_pos (n - 1) with h1 | h1
    · rw [h1, pow_zero] at h
      exact absurd h one_ne_zero
    · rw [pow_eq_zero_iff (by omega)] at h
      rw [h]
      exact hpr

/-- **Positivity of `D_{n,k}(p_r)` with no edge hypothesis at all, for `p_r ≥ 1`.**
`staircaseMinor_pos_of_one_le` covers the whole ray `p ≥ 1` from the symbol data
alone.  So the confinement of the parameter zeros below the edge — the §7 input —
is needed *only* because the paper's edge satisfies `p_r < 1`; on `[1,∞)` the
`Dpr_pos` shape is a theorem. -/
theorem Dpr_pos_of_one_le {r : ℕ} (hr : 1 ≤ r) (hd0 : d 0 = 1)
    {pr : ℝ} (hpr : 1 ≤ pr)
    (hTN : ∀ n r', MinorsNonneg r' (symbolWindow d (2 * r - 1) n))
    (hdet : ∀ n, 2 * r - 1 ≤ n → 0 < (symbolWindow d (2 * r - 1) n).det) :
    ∀ n, 2 * r - 1 ≤ n → 0 < staircaseMinor pr d (2 * r - 1) n := by
  intro n hn
  exact staircaseMinor_pos_of_one_le hd0 ⟨r - 1, by omega⟩ (hTN n) (hdet n hn) hpr

/-! ### What is left of the endpoint positivity

`StaircaseFactor.staircaseMinor_pos_of_roots_lt` needs three properties of
`P_{n,k}`.  Two of them — that it splits over `ℝ`, and that its leading
coefficient is positive — are theorems on the scope above.  The third, that the
hard edge sits above every parameter zero, is §7 `thm:hierarchy`.  It is not the
only remaining input: `Dpr_pos_of_edge_above_roots` also takes `hdet`, which is
`eq:strict-rect` and which this module does not prove, and `hd0 : d 0 = 1`. -/

/-- **Paper §7 `cor:staircase-critical-positive`, with the total-positivity half
discharged.**  On a totally nonnegative symbol window of positive determinant and
odd rank, `D_{n,k}(p_r) > 0` follows from one remaining fact: that `p_r` exceeds
every parameter zero. -/
theorem staircaseMinor_pos_of_edge_above_roots (hd0 : d 0 = 1) (hkn : k ≤ n) (hodd : Odd k)
    (hTN : ∀ r, MinorsNonneg r (symbolWindow d k n))
    (hdet : 0 < (symbolWindow d k n).det)
    {pr : ℝ} (hpr : 0 < pr)
    (hedge : ∀ x ∈ (staircaseReduced d k n).roots, x < pr) :
    0 < staircaseMinor pr d k n :=
  staircaseMinor_pos_of_roots_lt d k n hkn hpr
    (card_roots_staircaseReduced hd0 hkn hodd hTN hdet)
    (leadingCoeff_staircaseReduced_pos hd0 hkn hodd hTN hdet) hedge

/-- **The `SincInputs.Dpr_pos` field, in the shape `Bridge` asks for.**  At rank
`k = 2r-1` the bundle's endpoint positivity is derivable from symbol-level data
plus the edge location: total nonnegativity of every Toeplitz window
(`lem:strict-pf`), nonvanishing of its determinant (`eq:strict-rect`), and the
confinement of the parameter zeros below `p_r` (§7 `thm:hierarchy`). -/
theorem Dpr_pos_of_edge_above_roots {r : ℕ} (hr : 1 ≤ r) (hd0 : d 0 = 1)
    {pr : ℝ} (hpr : 0 < pr)
    (hTN : ∀ n r', MinorsNonneg r' (symbolWindow d (2 * r - 1) n))
    (hdet : ∀ n, 2 * r - 1 ≤ n → 0 < (symbolWindow d (2 * r - 1) n).det)
    (hedge : ∀ n, 2 * r - 1 ≤ n →
      ∀ x ∈ (staircaseReduced d (2 * r - 1) n).roots, x < pr) :
    ∀ n, 2 * r - 1 ≤ n → 0 < staircaseMinor pr d (2 * r - 1) n := by
  intro n hn
  exact staircaseMinor_pos_of_edge_above_roots hd0 hn ⟨r - 1, by omega⟩ (hTN n)
    (hdet n hn) hpr (hedge n hn)

end ExtSinc
