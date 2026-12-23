import EdreiRecon.Core
import EdreiRecon.SuperSchur

/-!
# Complete homogeneous polynomials, Toeplitz minors, and the hook test

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, Appendix A
(`app:spectral-tests`): the index half of `lem:app-skew-Schur`, and the hook
input to `prop:app-no-finite`.

`EdreiRecon.Core` carries the paper's `𝒮_λ(μ)` of `eq:Schur-mu` as the
Jacobi--Trudi determinant `jacobiTrudi`; `EdreiRecon.Schur` and
`EdreiRecon.SuperSchur` carry the tableau generating functions `schur`,
`skewSchur` and the branching sum `superSkewSchur`.  This module joins them
where the join is an identity of determinants, and marks the one place where it
is not.

* **Complete homogeneous.**  `homog n x` is `h_m(x_0, …, x_{n-1})` presented as a
  coefficient sequence `ℤ → R`: the Schur polynomial of the single row of length
  `m`, and `0` on the negatives.  It satisfies `IsCoeffSeq`, so it is an
  admissible argument of `jacobiTrudi`.
* **Minors and skew Jacobi--Trudi.**  `toeplitzMinorOn d Rw Cl` is the minor of
  `T_μ = [d_{i-j}]` on rows `Rw` and columns `Cl`.
  `toeplitzMinorOn_eq_skewJacobiTrudi` rewrites every such minor as the skew
  Jacobi--Trudi determinant of the pair of shapes read off the two index sets by
  `λ_i = R_i - i` in the reversed order, and `jacobiTrudi_eq_toeplitzMinorOn`
  runs the converse: the straight test `𝒮_λ` is the minor of `T_μ` on rows
  `λ_i + (p - 1 - i)` and the *first* `p` columns.  This is the index content of
  `lem:app-skew-Schur`.  What the lemma asserts beyond it — that the skew
  Jacobi--Trudi determinant is the skew Schur specialization `s_{λ/ν}(ρ_μ)`, and
  the Littlewood--Richardson positivity carrying nonnegativity from straight
  shapes to skew ones — is not proved here.
* **Jacobi--Trudi as a hypothesis.**  `IsJacobiTrudi n x` is
  `𝒮_λ = s_λ` of `eq:Schur-mu` with the tableau side of `EdreiRecon.Schur` on the
  right.  `isJacobiTrudi_of_colLen_le_one` proves its single-row instances,
  which is the whole of it that is a computation rather than a bijection between
  tableaux and signed permutation terms.
* **The hook test.**  `superSkewSchur_pos_of_rowLen_le` is step (i) of
  `prop:app-no-finite` on the shape side.  The determinant side, which is what
  `EdreiRecon.FractionalCayley` consumes, does not go through here at all: it goes
  through the rectangle criterion, in `EdreiRecon.CayleyHook`.  The shape side reads: at
  `a = M` the reconstructed alphabet
  has `M` even and `M` odd variables, and the two-alphabet function of a shape
  inside the `(M, M)` hook is positive.  Only a hypothesis on the shape enters,
  and `superSkewSchur_pos_of_colLen_le` is the paper's sufficient form, a shape
  with at most `M` rows.  `superSkewSchur_rect_succ_eq_zero` is the failing side.

Sorry-free.
-/

namespace EdreiRecon

open Finset

variable {R : Type*}

/-! ## Complete homogeneous polynomials as a coefficient sequence -/

section CommSemiring

variable [CommSemiring R]

/-- `h_m(x_0, …, x_{n-1})`, the Schur polynomial of the single row of length `m`,
extended to `ℤ` by `0` on the negatives.

This is the alphabet the paper's `ρ_μ` names: `h_n(ρ_μ) = d̂_n` of `eq:dhat-mu`.
Presenting it on `ℤ` rather than `ℕ` is what makes it an argument of
`jacobiTrudi`, whose indices `λ_i - i + j` go negative. -/
noncomputable def homog (n : ℕ) (x : ℕ → R) (m : ℤ) : R :=
  if 0 ≤ m then schur (rect 1 m.toNat) n x else 0

theorem homog_of_neg (n : ℕ) (x : ℕ → R) {m : ℤ} (h : m < 0) : homog n x m = 0 :=
  ite_eq_right (by omega)

theorem homog_natCast (n m : ℕ) (x : ℕ → R) :
    homog n x (m : ℤ) = schur (rect 1 m) n x := by
  rw [homog, ite_eq_left (Int.natCast_nonneg m)]
  simp

@[simp] theorem homog_zero (n : ℕ) (x : ℕ → R) : homog n x 0 = 1 := by
  have h : rect 1 0 = (⊥ : YoungDiagram) := by ext c; simp
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, homog_natCast, h, schur_bot]

/-- A shape with at most one row is the single row of its own length. -/
theorem eq_rect_one_of_colLen_le_one {μ : YoungDiagram} (h : μ.colLen 0 ≤ 1) :
    μ = rect 1 (μ.rowLen 0) := by
  ext c
  obtain ⟨i, j⟩ := c
  simp only [YoungDiagram.mem_cells, mem_rect]
  constructor
  · intro hc
    have hi : i = 0 := by
      have h1 : i < μ.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hc
      have h2 := μ.colLen_anti 0 j (Nat.zero_le j)
      omega
    subst hi
    exact ⟨Nat.one_pos, YoungDiagram.mem_iff_lt_rowLen.mp hc⟩
  · rintro ⟨hi, hj⟩
    have hi0 : i = 0 := by omega
    subst hi0
    exact YoungDiagram.mem_iff_lt_rowLen.mpr hj

end CommSemiring

/-! ## Jacobi--Trudi

`eq:Schur-mu` states `𝒮_λ(μ) = det[d̂_{λ_i-i+j}] = s_λ(ρ_μ)`; the paper cites the
second equality to Macdonald and this development does not prove it.  It is
recorded here as a predicate on the alphabet, so that every result standing on
it carries it in its type.
-/

section JacobiTrudi

variable [CommRing R]

/-- **Jacobi--Trudi, as a hypothesis.**  The paper's `𝒮_λ` of `eq:Schur-mu`, the
determinant `det[h_{λ_i-i+j}]` in the alphabet `x_0, …, x_{n-1}`, equals the
generating function of the semistandard tableaux of shape `λ` with entries `< n`.

The partition is presented as `μ.rowLen` padded with zeros to any length `p` at
least the number of rows of `μ`, which is the padding convention of
`eq:Schur-mu`.

Proved at one row here (`isJacobiTrudi_of_colLen_le_one`, where the determinant is `1 × 1`
and no bijection is needed) and **at every shape** in `EdreiRecon.JacobiTrudiLGV`, from
`Shields.jacobiTrudiDet_eq_skewSchur`: the Lindström--Gessel--Viennot chain in
`Shields.Combinatorics.Young` collapses the signed sum over path families to the
non-intersecting ones and identifies those with the semistandard tableaux of the shape.
Mathlib carries no Schur polynomials at all, so all of that is built from `Matrix.det`
upward. -/
def IsJacobiTrudi (n : ℕ) (x : ℕ → R) : Prop :=
  ∀ (p : ℕ) (μ : YoungDiagram), μ.colLen 0 ≤ p →
    jacobiTrudi (homog n x) (fun i : Fin p => ((μ.rowLen i : ℕ) : ℤ)) = schur μ n x

/-- One row of length `m` is `h_m`, so `𝒮_{(m)}` is the `1 × 1` Jacobi--Trudi
determinant. -/
theorem jacobiTrudi_one_row (n m : ℕ) (x : ℕ → R) :
    jacobiTrudi (homog n x) (fun _ : Fin 1 => (m : ℤ)) = schur (rect 1 m) n x := by
  rw [jacobiTrudi, Matrix.det_fin_one]
  simpa using homog_natCast n m x

/-- **The single-row instances of `IsJacobiTrudi`, unconditionally.** -/
theorem isJacobiTrudi_of_colLen_le_one (n : ℕ) (x : ℕ → R) {μ : YoungDiagram}
    (h : μ.colLen 0 ≤ 1) :
    jacobiTrudi (homog n x) (fun i : Fin 1 => ((μ.rowLen i : ℕ) : ℤ)) = schur μ n x := by
  have hshape : μ = rect 1 (μ.rowLen 0) := eq_rect_one_of_colLen_le_one h
  have hzero : ∀ i : Fin 1, ((μ.rowLen i : ℕ) : ℤ) = ((μ.rowLen 0 : ℕ) : ℤ) := by
    intro i
    have : (i : ℕ) = 0 := Nat.lt_one_iff.mp i.isLt
    rw [this]
  rw [funext hzero, jacobiTrudi_one_row, ← hshape]

end JacobiTrudi

/-! ## Toeplitz minors and skew Jacobi--Trudi determinants

`lem:app-skew-Schur` reads a minor of `T_μ = [d̂_{i-j}]` as a skew Schur
specialization and a straight Schur test as a minor.  At the level of
determinants both halves are one index identity: the Toeplitz entry
`d_{r_s - c_t}` is the skew Jacobi--Trudi entry `d_{λ_i - ν_j - i + j}` once each
index set is read backwards and shifted by its position, because `i + \bar i` is
the constant `p - 1` on `Fin p`.
-/

section Minors

variable [CommRing R]

/-- The `p × p` minor of the Toeplitz array `T_μ = [d_{i-j}]` on rows `Rw` and
columns `Cl`.  The orientation is the appendix's lower-triangular one. -/
def toeplitzMinorOn (d : ℤ → R) {p : ℕ} (Rw Cl : Fin p → ℤ) : R :=
  Matrix.det (Matrix.of fun s t : Fin p => d (Rw s - Cl t))

/-- The skew Jacobi--Trudi determinant `det[d_{λ_i - ν_j - i + j}]_{i,j=0}^{p-1}`.
At `ν = 0` it is `EdreiRecon.jacobiTrudi`. -/
def skewJacobiTrudi (d : ℤ → R) {p : ℕ} (lam nu : Fin p → ℤ) : R :=
  Matrix.det (Matrix.of fun i j : Fin p => d (lam i - nu j - (i : ℕ) + (j : ℕ)))

@[simp] theorem skewJacobiTrudi_zero (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) :
    skewJacobiTrudi d lam (fun _ => 0) = jacobiTrudi d lam := by
  unfold skewJacobiTrudi jacobiTrudi
  congr 1
  ext i j
  simp

/-- The reversal on `Fin p` pairs an index with its complement. -/
theorem val_add_val_rev {p : ℕ} (i : Fin p) :
    ((i.rev : ℕ) : ℤ) + ((i : ℕ) : ℤ) = (p : ℤ) - 1 := by
  have h : (i.rev : ℕ) + (i : ℕ) + 1 = p := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  omega

/-- **`lem:app-skew-Schur`, forward half, at the determinant level.**  Every
`p × p` minor of `T_μ = [d_{i-j}]` is the skew Jacobi--Trudi determinant of the
pair of shapes obtained by reading each index set backwards and subtracting the
position.  No monotonicity of `Rw` or `Cl` is used; that the two shapes are
partitions when the index sets are the increasing enumerations of a minor's rows
and columns is `antitone_shapeOfIndices`. -/
theorem toeplitzMinorOn_eq_skewJacobiTrudi (d : ℤ → R) {p : ℕ} (Rw Cl : Fin p → ℤ) :
    toeplitzMinorOn d Rw Cl
      = skewJacobiTrudi d (fun i => Rw i.rev - ((i.rev : ℕ) : ℤ))
          (fun j => Cl j.rev - ((j.rev : ℕ) : ℤ)) := by
  rw [toeplitzMinorOn, skewJacobiTrudi,
    ← Matrix.det_submatrix_equiv_self (Fin.revPerm (n := p))]
  congr 1
  ext s t
  have hs := val_add_val_rev s
  have ht := val_add_val_rev t
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Fin.revPerm_apply]
  congr 1
  omega

/-- Subtracting the position from a strictly increasing index set gives a weakly
increasing one: a strictly increasing sequence of integers gains at least one at
each step. -/
theorem monotone_sub_of_strictMono {p : ℕ} {Rw : Fin p → ℤ} (h : StrictMono Rw) :
    Monotone fun k : Fin p => Rw k - ((k : ℕ) : ℤ) := by
  cases p with
  | zero => intro k; exact k.elim0
  | succ q =>
    rw [Fin.monotone_iff_le_succ]
    intro i
    have hlt := (Fin.strictMono_iff_lt_succ.mp h) i
    have hval : ((i.succ : Fin (q + 1)) : ℕ) = ((i.castSucc : Fin (q + 1)) : ℕ) + 1 := by
      simp [Fin.val_succ]
    change Rw i.castSucc - ((i.castSucc : ℕ) : ℤ) ≤ Rw i.succ - ((i.succ : ℕ) : ℤ)
    rw [hval]
    push_cast
    omega

/-- The shape a minor's row set produces is a partition: weakly decreasing, and
nonnegative once the smallest row index is. -/
theorem antitone_shapeOfIndices {p : ℕ} {Rw : Fin p → ℤ} (h : StrictMono Rw) :
    Antitone fun i : Fin p => Rw i.rev - ((i.rev : ℕ) : ℤ) :=
  fun _ _ hij => monotone_sub_of_strictMono h (Fin.rev_le_rev.mpr hij)

/-- **`lem:app-skew-Schur`, converse half, at the determinant level.**  The
straight test `𝒮_λ = det[d_{λ_i - i + j}]` is a minor of `T_μ = [d_{i-j}]`: rows
`λ_i + (p - 1 - i)` against the first `p` columns.  The initial column set is
what `prop:app-finite-depth` needs of it.

`EdreiRecon.TotalPositivity.jacobiTrudi_eq_det_submatrix` is the same identity
with the row set presented over `ℕ` as `jtRows`, and that is the form the
rectangle criterion of `EdreiRecon.Fekete` consumes.  This one is the `ν = 0`
instance of the skew identity above, where the two index sets are `ℤ`-valued and
unconstrained. -/
theorem jacobiTrudi_eq_toeplitzMinorOn (d : ℤ → R) {p : ℕ} (lam : Fin p → ℤ) :
    jacobiTrudi d lam
      = toeplitzMinorOn d (fun k : Fin p => lam k.rev + ((k : ℕ) : ℤ))
          (fun t : Fin p => ((t : ℕ) : ℤ)) := by
  rw [toeplitzMinorOn_eq_skewJacobiTrudi]
  have hlam : (fun i : Fin p => (lam i.rev.rev + ((i.rev : ℕ) : ℤ)) - ((i.rev : ℕ) : ℤ)) = lam := by
    funext i
    rw [Fin.rev_rev]
    ring
  have hnu : (fun j : Fin p => ((j.rev : ℕ) : ℤ) - ((j.rev : ℕ) : ℤ))
      = fun _ : Fin p => (0 : ℤ) := by
    funext j
    ring
  rw [hlam, hnu, skewJacobiTrudi_zero]

/-! ### `eq:app-straight-equivalence`

`lem:app-skew-Schur` concludes that `T_μ` is totally nonnegative exactly when
every straight test is nonnegative.  One direction is now unconditional: a
straight test *is* a minor, so total nonnegativity gives it at once.  The other
direction has to pass from skew shapes back to straight ones, and that is the
Littlewood--Richardson expansion `s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ` with
`c^λ_{νκ} ∈ ℕ₀`.  Mathlib carries no Littlewood--Richardson coefficients, and
`EdreiRecon.SuperSchur` supplies nothing equivalent: `superSkewSchur` is the
Berele--Regev branching sum over intermediate shapes, and both of its factors are
skew.  What is proved below is that the index bookkeeping between minors and skew
determinants is not part of the gap.
-/

/-- **`eq:app-straight-equivalence`, the direction that is a consequence of the
index identity alone.**  If every minor of `T_μ` is nonnegative, so is every
straight test `𝒮_λ`. -/
theorem jacobiTrudi_nonneg_of_toeplitzMinorOn_nonneg {d : ℤ → ℝ}
    (h : ∀ (q : ℕ) (Rw Cl : Fin q → ℤ), 0 ≤ toeplitzMinorOn d Rw Cl)
    {p : ℕ} (lam : Fin p → ℤ) : 0 ≤ jacobiTrudi d lam := by
  rw [jacobiTrudi_eq_toeplitzMinorOn]
  exact h _ _ _

/-- **`eq:app-straight-equivalence`, the other direction, with its one missing
input named.**  Nonnegativity of every *skew* Jacobi--Trudi determinant already
gives total nonnegativity of `T_μ`; the step this does not supply is the
Littlewood--Richardson expansion that would deduce `hskew` from nonnegativity of
the straight tests alone. -/
theorem toeplitzMinorOn_nonneg_of_skew {d : ℤ → ℝ}
    (hskew : ∀ (q : ℕ) (lam nu : Fin q → ℤ), 0 ≤ skewJacobiTrudi d lam nu)
    {p : ℕ} (Rw Cl : Fin p → ℤ) : 0 ≤ toeplitzMinorOn d Rw Cl := by
  rw [toeplitzMinorOn_eq_skewJacobiTrudi]
  exact hskew _ _ _

end Minors

/-! ## The hook test of `prop:app-no-finite`

Step (i) of `prop:app-no-finite` evaluates the tests at the integral point
`a = M`, where the reconstructed germ is the rational Schoenberg--Edrei product
with `M` numerator and `M` denominator factors.  Its alphabet is therefore `M`
even and `M` odd variables, and the two-alphabet function of `EdreiRecon.SuperSchur`
is positive exactly on the shapes inside the `(M, M)` hook.
-/

section Hook

/-- A shape with at most `M` rows has an empty row `M`. -/
theorem rowLen_eq_zero_of_colLen_le {μ : YoungDiagram} {M : ℕ} (h : μ.colLen 0 ≤ M) :
    μ.rowLen M = 0 := by
  by_contra hne
  have hmem : (M, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero hne)
  exact absurd (YoungDiagram.mem_iff_lt_colLen.mp hmem) (by omega)

/-- **`prop:app-no-finite`, step (i), on the shape side, sharp form.**  With `M`
positive even and `M` positive odd variables, the two-alphabet function of `μ` is
positive exactly when `μ` fits inside the `(M, M)` hook, `λ_{M+1} ≤ M`. -/
theorem superSkewSchur_pos_of_rowLen_le {μ : YoungDiagram} {M : ℕ} {β α : ℕ → ℝ}
    (hβ : ∀ i, i < M → 0 < β i) (hα : ∀ i, i < M → 0 < α i) (h : μ.rowLen M ≤ M) :
    0 < superSkewSchur μ ⊥ M M β α :=
  (superSkewSchur_bot_pos_iff hβ hα).mpr h

/-- **`prop:app-no-finite`, step (i), in the form the proof uses it.**  `M` is
chosen larger than every width and length occurring in the finite family `ℱ`; the
length alone already places the shape inside the hook. -/
theorem superSkewSchur_pos_of_colLen_le {μ : YoungDiagram} {M : ℕ} {β α : ℕ → ℝ}
    (hβ : ∀ i, i < M → 0 < β i) (hα : ∀ i, i < M → 0 < α i) (h : μ.colLen 0 ≤ M) :
    0 < superSkewSchur μ ⊥ M M β α :=
  superSkewSchur_pos_of_rowLen_le hβ hα (by rw [rowLen_eq_zero_of_colLen_le h]; omega)

/-- Both hypotheses of the paper's phrase «lies strictly inside the `(M, M)`
hook», with the width one unused. -/
theorem superSkewSchur_pos_of_inside_hook {μ : YoungDiagram} {M : ℕ} {β α : ℕ → ℝ}
    (hβ : ∀ i, i < M → 0 < β i) (hα : ∀ i, i < M → 0 < α i)
    (_hwidth : μ.rowLen 0 < M) (hlength : μ.colLen 0 < M) :
    0 < superSkewSchur μ ⊥ M M β α :=
  superSkewSchur_pos_of_colLen_le hβ hα (le_of_lt hlength)

/-- The other verdict occurs: the `(M+1) × (M+1)` square is the smallest shape
outside the `(M, M)` hook, and its two-alphabet function vanishes. -/
theorem superSkewSchur_rect_succ_eq_zero {R : Type*} [CommSemiring R] (M : ℕ) (β α : ℕ → R) :
    superSkewSchur (rect (M + 1) (M + 1)) ⊥ M M β α = 0 :=
  superSkewSchur_eq_zero_of_block (i := 0) (j := 0) β α bot_le
    (mem_rect.mpr ⟨by omega, by omega⟩) (YoungDiagram.notMem_bot _)

/-- **`prop:app-no-finite`, step (i), on the determinant side.**  `hJT` is the
supersymmetric Jacobi--Trudi identification of the paper's `𝒮_λ(μ_M)` with the
two-alphabet function at the `M`-by-`M` alphabet; the paper cites it to
[Macdonald1995] and it is not proved here.  Everything after it is. -/
theorem jacobiTrudi_pos_of_colLen_le {d : ℤ → ℝ} {p M : ℕ} {μ : YoungDiagram} {β α : ℕ → ℝ}
    (hβ : ∀ i, i < M → 0 < β i) (hα : ∀ i, i < M → 0 < α i) (hrows : μ.colLen 0 ≤ M)
    (hJT : jacobiTrudi d (fun i : Fin p => ((μ.rowLen i : ℕ) : ℤ))
      = superSkewSchur μ ⊥ M M β α) :
    0 < jacobiTrudi d (fun i : Fin p => ((μ.rowLen i : ℕ) : ℤ)) := by
  rw [hJT]
  exact superSkewSchur_pos_of_colLen_le hβ hα hrows

/-- The family form of step (i): a finite collection of shapes, `M` past every
length in it, and every test at `μ_M` strictly positive. -/
theorem superSkewSchur_pos_of_forall {ℱ : Finset YoungDiagram} {M : ℕ} {β α : ℕ → ℝ}
    (hβ : ∀ i, i < M → 0 < β i) (hα : ∀ i, i < M → 0 < α i)
    (hM : ∀ μ ∈ ℱ, μ.colLen 0 ≤ M) :
    ∀ μ ∈ ℱ, 0 < superSkewSchur μ ⊥ M M β α :=
  fun μ hμ => superSkewSchur_pos_of_colLen_le hβ hα (hM μ hμ)

end Hook

/-! ## Positivity of the alphabet -/

section Positivity

/-- Every complete homogeneous polynomial of positive variables is positive. -/
theorem homog_pos {n : ℕ} {x : ℕ → ℝ} (hn : 1 ≤ n) (hx : ∀ i, i < n → 0 < x i) {m : ℤ}
    (hm : 0 ≤ m) : 0 < homog n x m := by
  rw [homog, ite_eq_left hm]
  exact schur_pos hx fun j => le_trans (colLen_rect_le 1 m.toNat j) hn

theorem isCoeffSeq_homog {R : Type*} [CommRing R] (n : ℕ) (x : ℕ → R) :
    IsCoeffSeq (homog n x) where
  neg := fun _ hj => homog_of_neg n x hj
  zero := homog_zero n x

end Positivity

/-! ## Jacobi--Trudi in one variable

The bridge holds for every shape when the alphabet has a single letter, and both
verdicts of `eq:Schur-mu` are visible there: a shape with one row makes the
determinant unitriangular, and a shape with two makes its first two rows
proportional.  This is a complete instance of `IsJacobiTrudi`, so the hypothesis
is consistent and stated the right way round; it is not evidence for the general
case, where neither side degenerates.
-/

section OneVariable

variable [CommRing R]

theorem homog_one_natCast (x : ℕ → R) (m : ℕ) : homog 1 x (m : ℤ) = x 0 ^ m := by
  rw [homog_natCast, schur_rect]
  simp

theorem homog_one_apply (x : ℕ → R) {m : ℤ} (hm : 0 ≤ m) :
    homog 1 x m = x 0 ^ m.toNat := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
  rw [homog_one_natCast]
  simp

/-- In one variable a shape contributes its row length or nothing: a column of
height two cannot be filled strictly below `1`. -/
theorem schur_one_variable (x : ℕ → R) (μ : YoungDiagram) :
    schur μ 1 x = if μ.colLen 0 ≤ 1 then x 0 ^ μ.rowLen 0 else 0 := by
  by_cases h : μ.colLen 0 ≤ 1
  · rw [ite_eq_left h, eq_rect_one_of_colLen_le_one h, schur_rect]
    have hr : (rect 1 (μ.rowLen 0)).rowLen 0 = μ.rowLen 0 := by
      conv_rhs => rw [eq_rect_one_of_colLen_le_one h]
    rw [hr]
    simp
  · rw [ite_eq_right h]
    exact schur_eq_zero_of_lt_colLen (j := 0) x (by omega)

/-- **Jacobi--Trudi, proved, in one variable.**  For every shape and every
padding length past its number of rows, `det[h_{λ_i-i+j}]` in the single variable
`x_0` is the tableau generating function of that shape. -/
theorem isJacobiTrudi_one_variable (x : ℕ → R) : IsJacobiTrudi 1 x := by
  intro p μ hp
  rw [schur_one_variable]
  by_cases hcol : μ.colLen 0 ≤ 1
  · -- one row: the Jacobi--Trudi matrix is upper triangular
    rw [ite_eq_left hcol]
    have hzero : ∀ i : ℕ, 1 ≤ i → μ.rowLen i = 0 := fun i hi =>
      rowLen_eq_zero_of_colLen_le (le_trans hcol hi)
    unfold jacobiTrudi
    have htri : (Matrix.of fun i j : Fin p =>
        homog 1 x (((μ.rowLen i : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ))).BlockTriangular id := by
      intro i j hij
      have hji : (j : ℕ) < (i : ℕ) := hij
      have hi1 : 1 ≤ (i : ℕ) := by omega
      simp only [Matrix.of_apply, hzero _ hi1]
      exact homog_of_neg 1 x (by push_cast; omega)
    rw [Matrix.det_of_isUpperTriangular htri]
    have hdiag : ∀ i : Fin p,
        homog 1 x (((μ.rowLen i : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((i : ℕ) : ℤ))
          = x 0 ^ μ.rowLen (i : ℕ) := by
      intro i
      rw [show ((μ.rowLen i : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((i : ℕ) : ℤ)
            = ((μ.rowLen i : ℕ) : ℤ) by ring, homog_one_natCast]
    simp only [Matrix.of_apply, hdiag]
    cases p with
    | zero =>
      have : μ.rowLen 0 = 0 := rowLen_eq_zero_of_colLen_le hp
      simp [this]
    | succ q =>
      rw [Finset.prod_eq_single (0 : Fin (q + 1))]
      · rfl
      · intro i _ hne
        have hi1 : 1 ≤ (i : ℕ) := by
          rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | h0
          · exact absurd (Fin.ext h0 : i = 0) hne
          · omega
        rw [hzero _ hi1, pow_zero]
      · intro h
        exact absurd (Finset.mem_univ _) h
  · -- two rows: rows `0` and `1` of the Jacobi--Trudi matrix are proportional
    rw [ite_eq_right hcol]
    have hcol2 : 2 ≤ μ.colLen 0 := by omega
    have hp2 : 2 ≤ p := le_trans hcol2 hp
    have hmem : (1, 0) ∈ μ := YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hr1 : 1 ≤ μ.rowLen 1 := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    have hr01 : μ.rowLen 1 ≤ μ.rowLen 0 := μ.rowLen_anti 0 1 (Nat.zero_le 1)
    set A : Matrix (Fin p) (Fin p) R := Matrix.of fun i j : Fin p =>
      homog 1 x (((μ.rowLen i : ℕ) : ℤ) - ((i : ℕ) : ℤ) + ((j : ℕ) : ℤ)) with hA
    set i0 : Fin p := ⟨0, by omega⟩ with hi0
    set i1 : Fin p := ⟨1, by omega⟩ with hi1
    have hne : i0 ≠ i1 := by simp [hi0, hi1, Fin.ext_iff]
    set c : R := x 0 ^ (μ.rowLen 0 - μ.rowLen 1 + 1) with hc
    have hrow : ∀ j : Fin p, A i0 j = c * A i1 j := by
      intro j
      have e0 : ((μ.rowLen (i0 : ℕ) : ℕ) : ℤ) - ((i0 : ℕ) : ℤ) + ((j : ℕ) : ℤ)
          = ((μ.rowLen 0 + (j : ℕ) : ℕ) : ℤ) := by simp [hi0]
      have e1 : ((μ.rowLen (i1 : ℕ) : ℕ) : ℤ) - ((i1 : ℕ) : ℤ) + ((j : ℕ) : ℤ)
          = ((μ.rowLen 1 - 1 + (j : ℕ) : ℕ) : ℤ) := by
        simp only [hi1]
        push_cast [Nat.cast_sub hr1]
        ring
      simp only [hA, Matrix.of_apply, e0, e1, homog_one_natCast, hc, ← pow_add]
      congr 1
      omega
    have hsum : (A i0 + (-c) • A i1) = 0 := by
      funext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, hrow j]
      ring
    rw [show jacobiTrudi (homog 1 x) (fun i : Fin p => ((μ.rowLen i : ℕ) : ℤ)) = A.det from rfl,
      ← Matrix.det_updateRow_add_smul_self A hne (-c), hsum]
    refine Matrix.det_eq_zero_of_row_eq_zero i0 fun j => ?_
    simp

end OneVariable

end EdreiRecon
