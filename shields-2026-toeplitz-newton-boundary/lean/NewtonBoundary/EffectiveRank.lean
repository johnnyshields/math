import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.Common
import Shields.LinearAlgebra.Matrix.CauchyBinet
import NewtonBoundary.FactorialHankel

/-!
# The effective rank and the surviving leading coefficient

Formalizes `shields-2026-toeplitz-newton-boundary.tex`, Appendix A «Finite Newton-face
classification» (`app:Newton-proof`) — the algebraic core of the converse direction of
`lem:appNF-effective-rank`, which runs from the residue expansion `eq:appNF-VGV` through
`eq:appNF-exponential-sum` to the factorial Hankel determinant `eq:appNF-factorial-hankel`.

Proved here:

* `det_antiTriangular` — the paper's `Θ_i` of `eq:appNF-VGV`: a matrix vanishing strictly
  below its antidiagonal and constant `β` along it has determinant `(-1)^{n(n-1)/2} β^n`.
  The sign is pinned by worked `n = 2` and `n = 3` instances, and
  `det_antiTriangular_ne_zero` is the nonvanishing the proof uses.
* `exists_unique_strict_max` — the greedy multi-index of `eq:appNF-exponential-sum` is the
  unique maximizer of `∑_i κ_i x_i` over `admissible`, and beats every other admissible
  multi-index strictly.  `greedy_of_isMax` is the exchange argument and `eq_of_greedy` its
  converse; `admissible_nonempty` supplies existence.
* `eq_zero_of_confluent_annihilates` and `det_confVandermonde_ne_zero` — the confluent
  (Hermite) Vandermonde columns `v_{i,j}(s) = \binom sj ζ_i^{s-j}` of `eq:appNF-VGV` are
  linearly independent when the nodes `ζ_i` are distinct and the multiplicities sum to the
  number of rows.
* `det_mul_eq_sum_increasing`, `det_mul_mul_eq_sum_increasing` and
  `det_mul_mul_eq_sum_matching` — Cauchy--Binet, its double application to `V Θ W`, and the
  block annihilation: for block-diagonal `Θ` the double expansion runs only over pairs of
  selections whose block counts agree in every block.
* `appNF_leading_coeff_ne_zero` — the coefficient of `c^{ϱ(e-ϱ)}` displayed after
  `eq:appNF-exponential-sum` is nonzero, as a product of four factors each nonzero for its
  own reason, the last by `det_factHankel_ne_zero` of `NewtonBoundary.FactorialHankel`.

**Scope.**  This is the algebra of the converse, not the converse.  It does not establish
`𝒥_k ≢ 0`; `appNF_leading_coeff_ne_zero` carries the itemized list of what stands between
the two.  The confluent Vandermonde is proved from scratch because Mathlib
`8e45b0548034eeda677a64e1e0b07837390835b6` carries only the ordinary
`Matrix.vandermonde`, with no confluent or Hermite form; the route here reads a null vector
as a functional on Taylor coefficients.  Cauchy--Binet is likewise absent from that
revision for rectangular factors — Mathlib has the square `Matrix.det_mul` only — and is
copied from the sibling development rather than reproved.  What remains analytic and is not
formalized: the contour representation of `L_c` and the residue computation producing
`eq:appNF-VGV`; the identification of the surviving pairs with the multi-indices `(k_i)`;
the degree count on `Θ_{i_*}`; and the dominance along `c = Re^{iψ}` as `R → ∞`, of which
only the combinatorial half — that the greedy exponent is strictly largest — is proved here.

Sorry-free.
-/

namespace NewtonBoundary

open Finset Matrix Polynomial

/-! ### The anti-triangular block determinant -/

/-- The sign of the reversal permutation of `Fin k`. -/
-- [COPIED] from exterior-sinc-hierarchies/lean/ExtSinc/ContourAndreief.lean
-- Adapted: `private` here, since only `det_antiTriangular` below consumes it.
private theorem sign_finRevPerm (k : ℕ) :
    ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ)) = (-1) ^ (k * (k - 1) / 2) := by
  set v : Fin k → ℤ := fun i => (i.val : ℤ) with hv
  have hinj : Function.Injective v := by
    intro i j h
    exact Fin.val_injective (Nat.cast_injective h)
  have hne : (Matrix.vandermonde v).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hinj
  have hcard : (∑ i : Fin k, (Finset.Ioi i).card) = k * (k - 1) / 2 := by
    have h1 : ∀ i : Fin k, (Finset.Ioi i).card = k - 1 - i.val := fun i => Fin.card_Ioi i
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i]
    rw [Fin.sum_univ_eq_sum_range fun m => k - 1 - m]
    rw [Finset.sum_range_reflect (fun m => m) k]
    exact Finset.sum_range_id k
  -- Reversing the points negates every Vandermonde factor.
  have hstep : ∀ i j : Fin k, v (Fin.rev j) - v (Fin.rev i) = -(v j - v i) := by
    intro i j
    have hi : (Fin.rev i).val = k - 1 - i.val := by
      rw [Fin.val_rev]; omega
    have hj : (Fin.rev j).val = k - 1 - j.val := by
      rw [Fin.val_rev]; omega
    have hik : i.val < k := i.isLt
    have hjk : j.val < k := j.isLt
    simp only [hv, hi, hj]
    have ci : ((k - 1 - i.val : ℕ) : ℤ) = (k : ℤ) - 1 - i.val := by omega
    have cj : ((k - 1 - j.val : ℕ) : ℤ) = (k : ℤ) - 1 - j.val := by omega
    rw [ci, cj]; ring
  have hleft : (Matrix.vandermonde (v ∘ Fin.rev)).det
      = ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin k)) : ℤ))
        * (Matrix.vandermonde v).det := by
    rw [show Matrix.vandermonde (v ∘ Fin.rev)
          = (Matrix.vandermonde v).submatrix (Fin.revPerm : Equiv.Perm (Fin k)) id from
        Matrix.ext fun _ _ => rfl, Matrix.det_permute]
    simp
  have hright : (Matrix.vandermonde (v ∘ Fin.rev)).det
      = (-1) ^ (k * (k - 1) / 2) * (Matrix.vandermonde v).det := by
    rw [Matrix.det_vandermonde, Matrix.det_vandermonde, ← hcard]
    rw [show (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, ((v ∘ Fin.rev) j - (v ∘ Fin.rev) i))
        = ∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (-1 : ℤ) * (v j - v i) from
      Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => by
        simpa using hstep i j]
    rw [show (∏ i : Fin k, ∏ j ∈ Finset.Ioi i, (-1 : ℤ) * (v j - v i))
        = ∏ i : Fin k, ((-1 : ℤ) ^ (Finset.Ioi i).card * ∏ j ∈ Finset.Ioi i, (v j - v i)) from
      Finset.prod_congr rfl fun i _ => by
        rw [Finset.prod_mul_distrib, Finset.prod_const]]
    rw [Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  exact mul_right_cancel₀ hne (hleft.symm.trans hright)
-- [COPIED] end

/-- The paper's `Θ_i` of `eq:appNF-VGV`: a matrix that vanishes strictly below its
antidiagonal and is constant `β` along it has determinant `(-1)^{n(n-1)/2} β^n`.

The hypotheses are the paper's `j + j' > n - 1` and `j + j' = n - 1` written without
natural subtraction, so that they also read correctly at `n = 0`.  Reversing the rows
turns the matrix into a lower-triangular one with `β` down the diagonal; the reversal is
`Fin.revPerm`, whose sign is the stated power of `-1`. -/
theorem det_antiTriangular {R : Type*} [CommRing R] {n : ℕ} (β : R)
    (M : Matrix (Fin n) (Fin n) R)
    (hbelow : ∀ j j' : Fin n, n ≤ (j : ℕ) + (j' : ℕ) → M j j' = 0)
    (hanti : ∀ j j' : Fin n, (j : ℕ) + (j' : ℕ) + 1 = n → M j j' = β) :
    M.det = (-1) ^ (n * (n - 1) / 2) * β ^ n := by
  classical
  set N : Matrix (Fin n) (Fin n) R :=
    M.submatrix (Fin.revPerm : Equiv.Perm (Fin n)) id with hN
  have htri : N.BlockTriangular ⇑OrderDual.toDual := by
    intro i j hij
    have hlt : (i : ℕ) < (j : ℕ) := hij
    have hi : (i : ℕ) < n := i.isLt
    refine hbelow _ _ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]
    omega
  have hdiag : ∀ i : Fin n, N i i = β := by
    intro i
    have hi : (i : ℕ) < n := i.isLt
    refine hanti _ _ ?_
    simp only [Fin.revPerm_apply, Fin.val_rev, id_eq]
    omega
  have hNdet : N.det = β ^ n := by
    rw [Matrix.det_of_isLowerTriangular N htri,
      Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => hdiag i]
    simp
  have hperm : N.det = (-1 : R) ^ (n * (n - 1) / 2) * M.det := by
    rw [hN, Matrix.det_permute, sign_finRevPerm]
    push_cast
    ring
  have hkey : (-1 : R) ^ (n * (n - 1) / 2) * M.det = β ^ n := hperm ▸ hNdet
  have hsq : (-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2) = 1 := by
    rw [← pow_add]
    exact Even.neg_one_pow ⟨n * (n - 1) / 2, rfl⟩
  calc M.det = 1 * M.det := (one_mul _).symm
    _ = ((-1 : R) ^ (n * (n - 1) / 2) * (-1 : R) ^ (n * (n - 1) / 2)) * M.det := by rw [hsq]
    _ = (-1 : R) ^ (n * (n - 1) / 2) * ((-1 : R) ^ (n * (n - 1) / 2) * M.det) := by ring
    _ = (-1 : R) ^ (n * (n - 1) / 2) * β ^ n := by rw [hkey]

/-- The `2 × 2` instance of `det_antiTriangular`, pinning the sign convention: the sign is
`(-1)^{2·1/2} = -1`. -/
example {R : Type*} [CommRing R] (a β : R) :
    (Matrix.of ![![a, β], ![β, 0]] : Matrix (Fin 2) (Fin 2) R).det = -β ^ 2 := by
  rw [det_antiTriangular β _ ?_ ?_]
  · norm_num
  · intro j j' hj; fin_cases j <;> fin_cases j' <;> simp_all
  · intro j j' hj; fin_cases j <;> fin_cases j' <;> simp_all

/-- The `3 × 3` instance of `det_antiTriangular`, pinning the sign convention: the sign is
`(-1)^{3·2/2} = -1`. -/
example {R : Type*} [CommRing R] (a b c β : R) :
    (Matrix.of ![![a, b, β], ![c, β, 0], ![β, 0, 0]] : Matrix (Fin 3) (Fin 3) R).det
      = -β ^ 3 := by
  rw [det_antiTriangular β _ ?_ ?_]
  · norm_num
  · intro j j' hj; fin_cases j <;> fin_cases j' <;> simp_all
  · intro j j' hj; fin_cases j <;> fin_cases j' <;> simp_all

/-! ### The greedy multi-index -/

variable {p : ℕ}

/-- The index set of `eq:appNF-exponential-sum`: multi-indices with `κ_i ≤ e_i` and total
`k`. -/
def admissible (e : Fin p → ℕ) (k : ℕ) : Finset (Fin p → ℕ) :=
  Finset.filter (fun κ => ∑ i, κ i = k) (Fintype.piFinset fun i => Finset.range (e i + 1))

@[simp] theorem mem_admissible {e : Fin p → ℕ} {k : ℕ} {κ : Fin p → ℕ} :
    κ ∈ admissible e k ↔ (∀ i, κ i ≤ e i) ∧ ∑ i, κ i = k := by
  simp [admissible]

/-- The exponent `∑_i κ_i Re(e^{iψ}ζ_i)` maximized in the proof of
`lem:appNF-effective-rank`. -/
def weight (x : Fin p → ℝ) (κ : Fin p → ℕ) : ℝ := ∑ i, (κ i : ℝ) * x i

/-- Any total below the capacity is realized by some multi-index: fill the blocks one at a
time, taking as much of each as is left to place. -/
private theorem exists_le_sum_eq {ι : Type*} (e : ι → ℕ) :
    ∀ (s : Finset ι) (k : ℕ), k ≤ ∑ i ∈ s, e i →
      ∃ κ : ι → ℕ, (∀ i, κ i ≤ e i) ∧ ∑ i ∈ s, κ i = k := by
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
      intro k hk
      refine ⟨fun _ => 0, fun _ => Nat.zero_le _, ?_⟩
      simp only [Finset.sum_empty] at hk ⊢
      omega
  | @insert a s ha ih =>
      intro k hk
      rw [Finset.sum_insert ha] at hk
      obtain ⟨κ₀, hκ₀le, hκ₀sum⟩ := ih (k - min k (e a)) (by omega)
      refine ⟨fun i => if i = a then min k (e a) else κ₀ i, fun i => ?_, ?_⟩
      · dsimp only
        by_cases h : i = a
        · rw [ite_eq_left h, h]; omega
        · rw [ite_eq_right h]; exact hκ₀le i
      · rw [Finset.sum_insert ha, ite_eq_left rfl,
          Finset.sum_congr rfl fun i hi => ite_eq_right (fun h : i = a => ha (h ▸ hi)), hκ₀sum]
        omega

theorem admissible_nonempty {e : Fin p → ℕ} {k : ℕ} (hk : k ≤ ∑ i, e i) :
    (admissible e k).Nonempty := by
  obtain ⟨κ, hle, hsum⟩ := exists_le_sum_eq e Finset.univ k hk
  exact ⟨κ, mem_admissible.mpr ⟨hle, hsum⟩⟩

/-- The paper's exchange: one unit of the multi-index moved from `i'` to `i`. -/
def shift (κ : Fin p → ℕ) (i i' : Fin p) : Fin p → ℕ :=
  fun j => if j = i then κ i + 1 else if j = i' then κ i' - 1 else κ j

@[simp] theorem shift_fst (κ : Fin p → ℕ) (i i' : Fin p) : shift κ i i' i = κ i + 1 :=
  ite_eq_left rfl

theorem shift_snd (κ : Fin p → ℕ) {i i' : Fin p} (h : i ≠ i') :
    shift κ i i' i' = κ i' - 1 := by
  simp [shift, Ne.symm h]

theorem shift_other (κ : Fin p → ℕ) {i i' j : Fin p} (h1 : j ≠ i) (h2 : j ≠ i') :
    shift κ i i' j = κ j := by
  simp [shift, h1, h2]

private theorem sum_pair_erase {M : Type*} [AddCommMonoid M] (f : Fin p → M) {i i' : Fin p}
    (h : i ≠ i') :
    ∑ j, f j = f i + f i' + ∑ j ∈ (Finset.univ.erase i').erase i, f j := by
  classical
  have h1 : ∑ j, f j = f i' + ∑ j ∈ Finset.univ.erase i', f j :=
    (Finset.add_sum_erase _ f (Finset.mem_univ i')).symm
  have h2 : ∑ j ∈ Finset.univ.erase i', f j
      = f i + ∑ j ∈ (Finset.univ.erase i').erase i, f j :=
    (Finset.add_sum_erase _ f (Finset.mem_erase.mpr ⟨h, Finset.mem_univ i⟩)).symm
  rw [h1, h2]
  abel

private theorem sum_erase_shift (κ : Fin p → ℕ) {i i' : Fin p} {M : Type*} [AddCommMonoid M]
    (g : Fin p → ℕ → M) :
    ∑ j ∈ (Finset.univ.erase i').erase i, g j (shift κ i i' j)
      = ∑ j ∈ (Finset.univ.erase i').erase i, g j (κ j) := by
  classical
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_erase, Finset.mem_erase] at hj
  rw [shift_other κ hj.1 hj.2.1]

theorem shift_mem_admissible {e : Fin p → ℕ} {k : ℕ} {κ : Fin p → ℕ}
    (hκ : κ ∈ admissible e k) {i i' : Fin p} (hne : i ≠ i')
    (hi : κ i < e i) (hi' : 0 < κ i') : shift κ i i' ∈ admissible e k := by
  rw [mem_admissible] at hκ ⊢
  obtain ⟨hle, hsum⟩ := hκ
  refine ⟨fun j => ?_, ?_⟩
  · by_cases h1 : j = i
    · subst h1; rw [shift_fst]; omega
    · by_cases h2 : j = i'
      · subst h2; rw [shift_snd κ hne]; have := hle j; omega
      · rw [shift_other κ h1 h2]; exact hle j
  · rw [sum_pair_erase (shift κ i i') hne, shift_fst, shift_snd κ hne,
      sum_erase_shift κ (fun _ m => m)]
    rw [sum_pair_erase κ hne] at hsum
    omega

/-- The paper's exchange step: moving one unit to a block with a strictly larger `x`
strictly increases `∑_i κ_i x_i`. -/
theorem weight_lt_weight_shift {x : Fin p → ℝ} {κ : Fin p → ℕ} {i i' : Fin p}
    (hne : i ≠ i') (hi' : 0 < κ i') (hlt : x i' < x i) :
    weight x κ < weight x (shift κ i i') := by
  unfold weight
  rw [sum_pair_erase (fun j => ((shift κ i i' j : ℕ) : ℝ) * x j) hne,
    sum_pair_erase (fun j => ((κ j : ℕ) : ℝ) * x j) hne,
    sum_erase_shift κ (fun j m => (m : ℝ) * x j), shift_fst, shift_snd κ hne]
  have h1 : ((κ i + 1 : ℕ) : ℝ) = (κ i : ℝ) + 1 := by push_cast; ring
  have h2 : ((κ i' - 1 : ℕ) : ℝ) = (κ i' : ℝ) - 1 := by
    rw [Nat.cast_sub hi']; push_cast; ring
  rw [h1, h2]
  have hexp : ((κ i : ℝ) + 1) * x i + ((κ i' : ℝ) - 1) * x i'
      = (κ i : ℝ) * x i + (κ i' : ℝ) * x i' + (x i - x i') := by ring
  have hpos : 0 < x i - x i' := sub_pos.mpr hlt
  linarith

/-- The paper's characterization of the greedy multi-index: no block with room to spare
carries a larger `x` than a block already drawn on.  Blocks are saturated in decreasing
order of `x_i`, which is what "greedy" names. -/
def Greedy (x : Fin p → ℝ) (e κ : Fin p → ℕ) : Prop :=
  ∀ i i' : Fin p, κ i < e i → 0 < κ i' → x i ≤ x i'

theorem greedy_of_isMax {x : Fin p → ℝ} {e : Fin p → ℕ} {k : ℕ} {κ : Fin p → ℕ}
    (hκ : κ ∈ admissible e k)
    (hmax : ∀ κ' ∈ admissible e k, weight x κ' ≤ weight x κ) : Greedy x e κ := by
  intro i i' hi hi'
  by_contra hcon
  push Not at hcon
  have hne : i ≠ i' := by rintro rfl; exact lt_irrefl _ hcon
  have h1 := hmax _ (shift_mem_admissible hκ hne hi hi')
  have h2 := weight_lt_weight_shift (x := x) hne hi' hcon
  linarith

/-- Distinct `x` makes the greedy condition pin the multi-index down. -/
theorem eq_of_greedy {x : Fin p → ℝ} (hx : Function.Injective x) {e : Fin p → ℕ} {k : ℕ}
    {κ κ' : Fin p → ℕ} (hκ : κ ∈ admissible e k) (hκ' : κ' ∈ admissible e k)
    (hg : Greedy x e κ) (hg' : Greedy x e κ') : κ = κ' := by
  rw [mem_admissible] at hκ hκ'
  by_contra hcon
  obtain ⟨i, hi⟩ : ∃ i, κ i ≠ κ' i := by
    by_contra h
    push Not at h
    exact hcon (funext h)
  have key : ∀ a b : Fin p → ℕ, ∑ j, a j = k → ∑ j, b j = k → ∀ j, b j < a j →
      ∃ j', a j' < b j' := by
    intro a b hasum hbsum j hj
    by_contra hno
    push Not at hno
    have : ∑ j', b j' < ∑ j', a j' :=
      Finset.sum_lt_sum (fun j' _ => hno j') ⟨j, Finset.mem_univ j, hj⟩
    omega
  have main : ∀ a b : Fin p → ℕ, (∀ j, a j ≤ e j) → (∀ j, b j ≤ e j) →
      ∑ j, a j = k → ∑ j, b j = k → Greedy x e a → Greedy x e b →
      ∀ j, b j < a j → False := by
    intro a b hae hbe hasum hbsum hga hgb j hj
    obtain ⟨j', hj'⟩ := key a b hasum hbsum j hj
    have h1 : x j' ≤ x j := hga j' j (lt_of_lt_of_le hj' (hbe j')) (by omega)
    have h2 : x j ≤ x j' := hgb j j' (lt_of_lt_of_le hj (hae j)) (by omega)
    have : j = j' := hx (le_antisymm h2 h1)
    subst this
    omega
  rcases lt_trichotomy (κ i) (κ' i) with h | h | h
  · exact main κ' κ hκ'.1 hκ.1 hκ'.2 hκ.2 hg' hg i h
  · exact hi h
  · exact main κ κ' hκ.1 hκ'.1 hκ.2 hκ'.2 hg hg' i h

theorem exists_greedy_max {x : Fin p → ℝ} {e : Fin p → ℕ} {k : ℕ} (hk : k ≤ ∑ i, e i) :
    ∃ κ ∈ admissible e k, Greedy x e κ ∧ ∀ κ' ∈ admissible e k, weight x κ' ≤ weight x κ := by
  obtain ⟨κ, hκ, hmax⟩ :=
    Finset.exists_max_image (admissible e k) (weight x) (admissible_nonempty hk)
  exact ⟨κ, hκ, greedy_of_isMax hκ hmax, hmax⟩

/-- `lem:appNF-effective-rank`: over the index set of `eq:appNF-exponential-sum` the
exponent `∑_i κ_i x_i` has a unique maximizer, and it beats every other admissible
multi-index strictly.  The maximizer is the greedy one — `Greedy` holds at it by
`greedy_of_isMax`, and by `eq_of_greedy` no other admissible multi-index satisfies
`Greedy`. -/
theorem exists_unique_strict_max {x : Fin p → ℝ} (hx : Function.Injective x)
    {e : Fin p → ℕ} {k : ℕ} (hk : k ≤ ∑ i, e i) :
    ∃! κ, κ ∈ admissible e k ∧ Greedy x e κ ∧
      ∀ κ' ∈ admissible e k, κ' ≠ κ → weight x κ' < weight x κ := by
  obtain ⟨κ, hκ, hg, hmax⟩ := exists_greedy_max (x := x) hk
  have hstrict : ∀ κ' ∈ admissible e k, κ' ≠ κ → weight x κ' < weight x κ := by
    intro κ' hκ' hne
    rcases lt_or_eq_of_le (hmax κ' hκ') with h | h
    · exact h
    · exact absurd (eq_of_greedy hx hκ' hκ
        (greedy_of_isMax hκ' fun κ'' hκ'' => (hmax κ'' hκ'').trans h.ge) hg) hne
  refine ⟨κ, ⟨hκ, hg, hstrict⟩, ?_⟩
  rintro κ₁ ⟨hκ₁, -, hs₁⟩
  by_contra hne
  have h1 := hs₁ κ hκ fun h => hne h.symm
  have h2 := hstrict κ₁ hκ₁ hne
  linarith

/-! ### The confluent Vandermonde matrix -/

/-- The column `v_{i,j}` of `eq:appNF-VGV` read in row `s`:
`v_{i,j}(s) = \binom{s}{j} ζ_i^{s-j}`. -/
noncomputable def confEntry (ζ : ℂ) (s j : ℕ) : ℂ := (s.choose j : ℂ) * ζ ^ (s - j)

/-- `v_{i,j}(s)` is the `j`-th Taylor coefficient at `ζ_i` of `z ↦ z^s`.  This is what lets
a null vector of the confluent Vandermonde matrix be read as a functional on
polynomials. -/
theorem confEntry_eq_taylor_coeff (ζ : ℂ) (s j : ℕ) :
    confEntry ζ s j = (Polynomial.taylor ζ (Polynomial.X ^ s)).coeff j := by
  rw [Polynomial.taylor_X_pow, Polynomial.coeff_X_add_C_pow, confEntry]
  ring

/-- Taylor coefficients at `c` of a polynomial carrying a zero of order `m` there: they
vanish below `m`, and from `m` on they are the cofactor's, shifted. -/
private theorem taylor_coeff_X_sub_C_pow_mul (c : ℂ) (m : ℕ) (g : Polynomial ℂ) (j : ℕ) :
    (Polynomial.taylor c ((Polynomial.X - Polynomial.C c) ^ m * g)).coeff j
      = if m ≤ j then (Polynomial.taylor c g).coeff (j - m) else 0 := by
  have hc : Polynomial.taylor c ((Polynomial.X - Polynomial.C c) ^ m * g)
      = Polynomial.taylor c g * Polynomial.X ^ m := by
    simp only [Polynomial.taylor_apply, Polynomial.mul_comp, Polynomial.pow_comp,
      Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    ring
  rw [hc, Polynomial.coeff_mul_X_pow']

/-- The functional a null vector of the confluent Vandermonde matrix defines:
`q ↦ ∑_{i,j} a_{i,j} · (j\text{-th Taylor coefficient of } q \text{ at } ζ_i)`. -/
noncomputable def taylorFunctional (ζ : Fin p → ℂ) (n : Fin p → ℕ)
    (a : (i : Fin p) × Fin (n i) → ℂ) (q : Polynomial ℂ) : ℂ :=
  ∑ c : (i : Fin p) × Fin (n i), a c * (Polynomial.taylor (ζ c.1) q).coeff (c.2 : ℕ)

/-- Killing every monomial `z^s` with `s < k` is killing every polynomial of degree
`< k`. -/
private theorem taylorFunctional_eq_zero_of_natDegree_lt {ζ : Fin p → ℂ} {n : Fin p → ℕ}
    {a : (i : Fin p) × Fin (n i) → ℂ} {k : ℕ}
    (h : ∀ s < k, taylorFunctional ζ n a (Polynomial.X ^ s) = 0)
    {q : Polynomial ℂ} (hq : q.natDegree < k) : taylorFunctional ζ n a q = 0 := by
  have hq' : q = ∑ s ∈ Finset.range k, Polynomial.C (q.coeff s) * Polynomial.X ^ s := by
    conv_lhs => rw [Polynomial.as_sum_range' q k hq]
    exact Finset.sum_congr rfl fun s _ => Polynomial.C_mul_X_pow_eq_monomial.symm
  have hstep : ∀ c : (i : Fin p) × Fin (n i),
      (Polynomial.taylor (ζ c.1) q).coeff (c.2 : ℕ)
        = ∑ s ∈ Finset.range k,
            q.coeff s * (Polynomial.taylor (ζ c.1) (Polynomial.X ^ s)).coeff (c.2 : ℕ) := by
    intro c
    conv_lhs => rw [hq']
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Polynomial.smul_eq_C_mul, map_smul, Polynomial.coeff_smul, smul_eq_mul]
  simp only [taylorFunctional] at h ⊢
  calc ∑ c : (i : Fin p) × Fin (n i), a c * (Polynomial.taylor (ζ c.1) q).coeff (c.2 : ℕ)
      = ∑ c : (i : Fin p) × Fin (n i), ∑ s ∈ Finset.range k, q.coeff s *
          (a c * (Polynomial.taylor (ζ c.1) (Polynomial.X ^ s)).coeff (c.2 : ℕ)) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hstep c, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => by ring
    _ = ∑ s ∈ Finset.range k, q.coeff s * ∑ c : (i : Fin p) × Fin (n i),
          a c * (Polynomial.taylor (ζ c.1) (Polynomial.X ^ s)).coeff (c.2 : ℕ) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
    _ = 0 := Finset.sum_eq_zero fun s hs => by
        rw [h s (Finset.mem_range.mp hs), mul_zero]

/-- `eq:appNF-VGV`: with the `ζ_i` distinct and `∑_i n_i = k`, the confluent Vandermonde
columns `v_{i,j}(s) = \binom{s}{j} ζ_i^{s-j}` (`0 ≤ j < n_i`, `0 ≤ s < k`) are linearly
independent.

The paper's argument.  A null vector `a` turns into a functional on polynomials built from
Taylor coefficients at the `ζ_i`, and killing the monomials `z^s`, `s < k`, is killing
every polynomial of degree `< k`.  Feed it
`(X - ζ_{i_0})^{j_0} ∏_{i ≠ i_0}(X - ζ_i)^{n_i}`, where `j_0` is the largest index with
`a_{i_0,j_0} ≠ 0`.  Its degree is `< k` exactly because `∑_i n_i = k`, and every term drops
out but one, leaving `a_{i_0,j_0} ∏_{i ≠ i_0}(ζ_{i_0} - ζ_i)^{n_i} ≠ 0`. -/
theorem eq_zero_of_confluent_annihilates {k : ℕ} {ζ : Fin p → ℂ}
    (hζ : Function.Injective ζ) {n : Fin p → ℕ} (hn : ∑ i, n i = k)
    (a : (i : Fin p) × Fin (n i) → ℂ)
    (h : ∀ s : Fin k, ∑ c : (i : Fin p) × Fin (n i),
      a c * confEntry (ζ c.1) (s : ℕ) (c.2 : ℕ) = 0) :
    a = 0 := by
  classical
  by_contra hcon
  obtain ⟨c₀, hc₀⟩ : ∃ c, a c ≠ 0 := by
    by_contra hno
    push Not at hno
    exact hcon (funext hno)
  obtain ⟨i₀, j₀'⟩ := c₀
  -- The largest index at which `a` is nonzero in the block `i₀`.
  obtain ⟨S, hSdef⟩ : ∃ S : Finset (Fin (n i₀)), ∀ j, j ∈ S ↔ a ⟨i₀, j⟩ ≠ 0 :=
    ⟨Finset.univ.filter fun j => a ⟨i₀, j⟩ ≠ 0, fun j => by simp⟩
  have hSne : S.Nonempty := ⟨j₀', (hSdef j₀').mpr hc₀⟩
  obtain ⟨j₀, hj₀def⟩ : ∃ j₀ : Fin (n i₀), j₀ = S.max' hSne := ⟨_, rfl⟩
  have hj₀ : a ⟨i₀, j₀⟩ ≠ 0 := by
    refine (hSdef j₀).mp ?_
    rw [hj₀def]
    exact S.max'_mem hSne
  have hj₀max : ∀ j : Fin (n i₀), (j₀ : ℕ) < (j : ℕ) → a ⟨i₀, j⟩ = 0 := by
    intro j hj
    by_contra hne
    have hle : j ≤ S.max' hSne := S.le_max' j ((hSdef j).mpr hne)
    rw [← hj₀def, Fin.le_def] at hle
    omega
  obtain ⟨g, hgdef⟩ : ∃ g : Polynomial ℂ,
      g = ∏ i ∈ Finset.univ.erase i₀, (Polynomial.X - Polynomial.C (ζ i)) ^ n i := ⟨_, rfl⟩
  obtain ⟨q, hqdef⟩ : ∃ q : Polynomial ℂ,
      q = (Polynomial.X - Polynomial.C (ζ i₀)) ^ (j₀ : ℕ) * g := ⟨_, rfl⟩
  have hsum : n i₀ + ∑ i ∈ Finset.univ.erase i₀, n i = k := by
    rw [Finset.add_sum_erase _ n (Finset.mem_univ i₀), hn]
  have hdeg : q.natDegree < k := by
    have h1 : q.natDegree ≤ (j₀ : ℕ) + ∑ i ∈ Finset.univ.erase i₀, n i := by
      rw [hqdef, hgdef]
      refine le_trans Polynomial.natDegree_mul_le (add_le_add ?_ ?_)
      · exact le_of_eq (by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
      · refine le_trans (Polynomial.natDegree_prod_le _ _) (Finset.sum_le_sum fun i _ => ?_)
        exact le_of_eq (by
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
    have h3 : (j₀ : ℕ) < n i₀ := j₀.isLt
    omega
  have hmono : ∀ s < k, taylorFunctional ζ n a (Polynomial.X ^ s) = 0 := by
    intro s hs
    have hh := h ⟨s, hs⟩
    simp only [confEntry_eq_taylor_coeff] at hh
    exact hh
  have hzero : taylorFunctional ζ n a q = 0 :=
    taylorFunctional_eq_zero_of_natDegree_lt hmono hdeg
  -- Every block other than `i₀` contributes nothing: `q` has a zero of order `n i` at `ζ i`.
  have hother : ∀ i : Fin p, i ≠ i₀ → ∀ j : Fin (n i),
      (Polynomial.taylor (ζ i) q).coeff (j : ℕ) = 0 := by
    intro i hi j
    obtain ⟨P, hP⟩ : ∃ P : Polynomial ℂ,
        q = (Polynomial.X - Polynomial.C (ζ i)) ^ n i * P := by
      refine ⟨(Polynomial.X - Polynomial.C (ζ i₀)) ^ (j₀ : ℕ) *
        ∏ i' ∈ (Finset.univ.erase i₀).erase i,
          (Polynomial.X - Polynomial.C (ζ i')) ^ n i', ?_⟩
      rw [hqdef, hgdef,
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)]
      ring
    rw [hP, taylor_coeff_X_sub_C_pow_mul, ite_eq_right (Nat.not_le.mpr j.isLt)]
  -- In the block `i₀` everything below `j₀` is killed by the zero of order `j₀`.
  have hbelow : ∀ j : Fin (n i₀), (j : ℕ) < (j₀ : ℕ) →
      (Polynomial.taylor (ζ i₀) q).coeff (j : ℕ) = 0 := by
    intro j hj
    rw [hqdef, taylor_coeff_X_sub_C_pow_mul, ite_eq_right (by omega)]
  have hpeak : (Polynomial.taylor (ζ i₀) q).coeff (j₀ : ℕ) = g.eval (ζ i₀) := by
    rw [hqdef, taylor_coeff_X_sub_C_pow_mul, ite_eq_left le_rfl, Nat.sub_self,
      Polynomial.taylor_coeff_zero]
  have hgval : g.eval (ζ i₀) ≠ 0 := by
    rw [hgdef, Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i hi => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact pow_ne_zero _
      (sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hi).1 (hζ heq.symm))
  have hsplit : taylorFunctional ζ n a q
      = ∑ i : Fin p, ∑ j : Fin (n i), a ⟨i, j⟩ * (Polynomial.taylor (ζ i) q).coeff (j : ℕ) := by
    unfold taylorFunctional
    rw [← Finset.univ_sigma_univ, Finset.sum_sigma]
  have hfinal : taylorFunctional ζ n a q = a ⟨i₀, j₀⟩ * g.eval (ζ i₀) := by
    rw [hsplit, Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single j₀]
      · rw [hpeak]
      · intro j _ hjne
        rcases lt_trichotomy (j : ℕ) (j₀ : ℕ) with hlt | heq | hgt
        · rw [hbelow j hlt, mul_zero]
        · exact absurd (Fin.val_injective heq) hjne
        · rw [hj₀max j hgt, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ j₀) hmem
    · intro i _ hine
      exact Finset.sum_eq_zero fun j _ => by rw [hother i hine j, mul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  rw [hzero] at hfinal
  exact mul_ne_zero hj₀ hgval hfinal.symm

/-- `eq:appNF-VGV`, determinant form: the square confluent Vandermonde matrix obtained from
any enumeration `e` of the `k` columns `(i,j)`, `j < n_i`, is nonsingular. -/
theorem det_confVandermonde_ne_zero {k : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {n : Fin p → ℕ} (hn : ∑ i, n i = k) (e : Fin k ≃ (i : Fin p) × Fin (n i)) :
    (Matrix.of fun s t : Fin k => confEntry (ζ (e t).1) (s : ℕ) ((e t).2 : ℕ)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hv (funext fun t => ?_)
  have hzero := eq_zero_of_confluent_annihilates hζ hn (fun c => v (e.symm c)) ?_
  · have := congrFun hzero (e t)
    simpa using this
  · intro s
    calc ∑ c : (i : Fin p) × Fin (n i),
          v (e.symm c) * confEntry (ζ c.1) (s : ℕ) (c.2 : ℕ)
        = ∑ t : Fin k, v t * confEntry (ζ (e t).1) (s : ℕ) ((e t).2 : ℕ) :=
          (Fintype.sum_equiv e _ _ fun t => by simp).symm
      _ = ∑ t : Fin k, (Matrix.of fun s t : Fin k =>
            confEntry (ζ (e t).1) (s : ℕ) ((e t).2 : ℕ)) s t * v t :=
          Finset.sum_congr rfl fun t _ => by rw [Matrix.of_apply]; ring
      _ = 0 := by simpa [Matrix.mulVec, dotProduct] using congrFun hmul s

/-! ### Cauchy--Binet and the block annihilation -/

section CauchyBinet

/-! Cauchy--Binet is `Shields.LinearAlgebra.Matrix.CauchyBinet`, shared across the papers in
this repository and written in the form a Mathlib pull request would take.
`increasingSelections k n` enumerates the `k`-element subsets of `Fin n` in increasing order,
and `det_mul_eq_sum_increasing` is the rectangular expansion
`det (A * B) = ∑_S det A_{•,S} · det B_{S,•}` over those subsets.  Both are re-exported here so
that every reference below resolves unqualified. -/

export Shields (increasingSelections mem_increasingSelections det_mul_eq_sum_increasing)

variable {k n : ℕ} {R : Type*} [CommRing R]

/-- The two applications of Cauchy--Binet that carry `eq:appNF-VGV` into
`eq:appNF-exponential-sum`: `det(V Θ W)` expands over *pairs* of `k`-element selections,
the first indexing the columns of `V` and the second the rows of `W`, with the
corresponding minor of `Θ` between them. -/
theorem det_mul_mul_eq_sum_increasing (V : Matrix (Fin k) (Fin n) R)
    (Θ : Matrix (Fin n) (Fin n) R) (W : Matrix (Fin n) (Fin k) R) :
    (V * Θ * W).det
      = ∑ f ∈ increasingSelections k n, ∑ g ∈ increasingSelections k n,
          (V.submatrix id f).det * (Θ.submatrix f g).det * (W.submatrix g id).det := by
  rw [Matrix.mul_assoc, det_mul_eq_sum_increasing V (Θ * W)]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hrow : (Θ * W).submatrix f id = Θ.submatrix f id * W := rfl
  rw [hrow, det_mul_eq_sum_increasing (Θ.submatrix f id) W, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Matrix.submatrix_submatrix]
  simp only [Function.comp_id, Function.id_comp]
  ring

/-- The block annihilation of `eq:appNF-exponential-sum`.  With `Θ` block diagonal for the
partition `blk` of its index set, a minor `Θ_{f,g}` vanishes as soon as `f` and `g` draw
different numbers of indices from some block: in the Leibniz expansion a permutation `σ`
contributes only when `blk ∘ f ∘ σ = blk ∘ g`, which forces the two counts to agree in
every block at once. -/
theorem det_submatrix_eq_zero_of_blockCount_ne {m : ℕ} (blk : Fin n → Fin m)
    (Θ : Matrix (Fin n) (Fin n) R) (hΘ : ∀ x y : Fin n, blk x ≠ blk y → Θ x y = 0)
    (f g : Fin k → Fin n) {i : Fin m}
    (hcard : (Finset.univ.filter fun s => blk (f s) = i).card
        ≠ (Finset.univ.filter fun s => blk (g s) = i).card) :
    (Θ.submatrix f g).det = 0 := by
  rw [Matrix.det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  rcases eq_or_ne (∏ s, (Θ.submatrix f g) (σ s) s) 0 with h | h
  · rw [h, mul_zero]
  · exfalso
    have hmatch : ∀ s : Fin k, blk (f (σ s)) = blk (g s) := by
      intro s
      by_contra hne
      exact h (Finset.prod_eq_zero (Finset.mem_univ s) (hΘ _ _ hne))
    refine hcard ?_
    calc (Finset.univ.filter fun s => blk (f s) = i).card
        = (Finset.univ.filter fun s => blk (f (σ s)) = i).card :=
          (Finset.card_equiv σ fun s => by simp).symm
      _ = (Finset.univ.filter fun s => blk (g s) = i).card := by
          simp only [hmatch]

/-- `eq:appNF-exponential-sum`: the double Cauchy--Binet expansion of `det(V Θ W)` for a
block-diagonal `Θ` runs only over the pairs of selections whose block counts agree in every
block.  This is what reduces the paper's sum over pairs of `k`-subsets to a sum over the
multi-indices `(k_i)` of `admissible`. -/
theorem det_mul_mul_eq_sum_matching {m : ℕ} (blk : Fin n → Fin m) (V : Matrix (Fin k) (Fin n) R)
    (Θ : Matrix (Fin n) (Fin n) R) (hΘ : ∀ x y : Fin n, blk x ≠ blk y → Θ x y = 0)
    (W : Matrix (Fin n) (Fin k) R) :
    (V * Θ * W).det
      = ∑ f ∈ increasingSelections k n,
          ∑ g ∈ (increasingSelections k n).filter (fun g => ∀ i : Fin m,
              (Finset.univ.filter fun s => blk (f s) = i).card
                = (Finset.univ.filter fun s => blk (g s) = i).card),
            (V.submatrix id f).det * (Θ.submatrix f g).det * (W.submatrix g id).det := by
  rw [det_mul_mul_eq_sum_increasing V Θ W]
  refine Finset.sum_congr rfl fun f _ => (Finset.sum_filter_of_ne fun g _ hne i => ?_).symm
  by_contra hi
  exact hne (by rw [det_submatrix_eq_zero_of_blockCount_ne blk Θ hΘ f g hi, mul_zero, zero_mul])

end CauchyBinet

/-! ### The surviving leading coefficient -/

/-- The paper's `det Θ_i = ±β_{i,e_i}^{e_i} ≠ 0` of `eq:appNF-VGV`: an anti-triangular
block whose antidiagonal value is nonzero is nonsingular. -/
theorem det_antiTriangular_ne_zero {n : ℕ} {β : ℂ} (hβ : β ≠ 0)
    (M : Matrix (Fin n) (Fin n) ℂ)
    (hbelow : ∀ j j' : Fin n, n ≤ (j : ℕ) + (j' : ℕ) → M j j' = 0)
    (hanti : ∀ j j' : Fin n, (j : ℕ) + (j' : ℕ) + 1 = n → M j j' = β) :
    M.det ≠ 0 := by
  rw [det_antiTriangular β M hbelow hanti]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ hβ)

/-- The coefficient of `c^{ϱ(e-ϱ)}` in `C_{(k^0_i)}` displayed after
`eq:appNF-exponential-sum`,
`± (det V_{A^0})^2 ∏_{i∈S} β_{i,e_i}^{e_i} · β_{i_*,e}^{ϱ} · D_{ϱ,e-1}`,
is nonzero.  Its four factors are nonzero for four separate reasons:

* `det V_{A^0} ≠ 0` by `det_confVandermonde_ne_zero`, the confluent Vandermonde on the
  distinct nodes `ζ_i` with multiplicities `k^0_i` summing to `k`;
* `β_{i,e_i} ≠ 0` by hypothesis — this is the definition of `e_i` as the order of the pole
  of `G` at `ζ_i`, and it is what `det_antiTriangular_ne_zero` converts into
  `det Θ_i ≠ 0`;
* `β_{i_*,e} ≠ 0` likewise;
* `D_{ϱ,e-1} ≠ 0` by `det_factHankel_ne_zero`, whose side condition `ϱ ≤ N + 1` reads
  `ϱ ≤ e` here with `N = e - 1`; the paper's `0 < ϱ < e` supplies it.

What this does **not** establish is `𝒥_k ≢ 0`.  Between this coefficient and that
conclusion the paper still needs: the contour representation of `L_c` and the residue
computation that identifies `[L_c(w^{s+t})]` with `V Θ V^{\mathsf T}` for the block-diagonal
`Θ = diag(e^{cζ_i} Θ_i)` of `eq:appNF-VGV`; the reading of the surviving pairs of
`det_mul_mul_eq_sum_matching` as the multi-indices `(k_i)` of `admissible`, and of the
matching minors of `Θ` as `∏_i e^{c k_i ζ_i} det (Θ_i)_{A_i,B_i}`; the degree count on
`Θ_{i_*}` making `A^0` paired with itself the only contributor at order `c^{ϱ(e-ϱ)}`; and
the dominance along `c = Re^{iψ}`, `R → ∞`, of the greedy term over the finitely many
others.  The last of those has its combinatorial half here, in `exists_unique_strict_max`, and
its analytic half in `RayDominance.eventually_raySum_ne_zero`, which says that a finite sum of
terms `a_j c^{d_j}e^{cν_j}` on the ray is nonzero for large `R` as soon as one index has a
nonzero coefficient and strictly the largest `Re(ν_je^{iψ})`; and the second has its determinant
half in `det_mul_mul_eq_sum_matching`.  What is not formalized is the identification of the
`a_j`, `d_j` and `ν_j` with the matching minors, which is what would join the two halves. -/
theorem appNF_leading_coeff_ne_zero {k : ℕ} {ζ : Fin p → ℂ} (hζ : Function.Injective ζ)
    {k₀ : Fin p → ℕ} (hk₀ : ∑ i, k₀ i = k) (enum : Fin k ≃ (i : Fin p) × Fin (k₀ i))
    {sgn : ℂ} (hsgn : sgn ≠ 0) (S : Finset (Fin p)) (d : Fin p → ℕ) {β : Fin p → ℂ}
    (hβ : ∀ i ∈ S, β i ≠ 0) {βstar : ℂ} (hβstar : βstar ≠ 0) {ϱ e : ℕ} (hϱ : ϱ < e) :
    sgn *
        (Matrix.of fun s t : Fin k =>
          confEntry (ζ (enum t).1) (s : ℕ) ((enum t).2 : ℕ)).det ^ 2 *
        (∏ i ∈ S, β i ^ d i) * βstar ^ ϱ * ((factHankel ϱ (e - 1)).det : ℂ) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hsgn ?_) ?_) ?_) ?_
  · exact pow_ne_zero _ (det_confVandermonde_ne_zero hζ hk₀ enum)
  · exact Finset.prod_ne_zero_iff.mpr fun i hi => pow_ne_zero _ (hβ i hi)
  · exact pow_ne_zero _ hβstar
  · exact_mod_cast Rat.cast_ne_zero.mpr (det_factHankel_ne_zero ϱ (e - 1) (by omega))

end NewtonBoundary
