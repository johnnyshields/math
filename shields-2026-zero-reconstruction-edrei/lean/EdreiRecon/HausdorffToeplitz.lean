import EdreiRecon.SchurBridge
import EdreiRecon.TotalPositivity

/-!
# Total nonnegativity and the straight Schur tests

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, §4.2
(`thm:Hausdorff-Toeplitz`), the leg `(2) ⟹ (3)`, and the reverse leg with its one
missing input isolated.

The theorem's three conditions are: `(1)` membership of `μ` in the Schoenberg--Edrei
spectral image; `(2)` total nonnegativity of the Toeplitz matrix
`[d̂_{j-i}(μ)]_{i,j ≥ 0}`; `(3)` `𝒮_λ(μ) ≥ 0` for every partition `λ`.

* **Orientation.**  The appendix fixes the lower-triangular `[d̂_{i-j}]`, the theorem
  writes `[d̂_{j-i}]`, and the two are transposes.  `isTN_toeplitzMatUpper_iff` proves
  what the appendix asserts of that: total nonnegativity does not distinguish them, so
  `IsTN (toeplitzMat d)` is condition `(2)` in either orientation.
* **`(2) ⟹ (3)`, unconditionally.**  `EdreiRecon.TotalPositivity` exhibits the straight
  test `𝒮_λ` as the minor of `T` on the row set `jtRows λ` against the initial column
  block, and a totally nonnegative matrix has every minor nonnegative;
  `jacobiTrudi_nonneg_of_isTN` is the composition.  `toeplitzMinor_nonneg_of_isTN` is the
  same for the rectangles `R_{r,k}` of `eq:app-Rrk`.
* **`(3) ⟹ (2)`, with the gap named.**  `isTN_of_skewJacobiTrudi_nonneg` reaches `(2)`
  from nonnegativity of the skew Jacobi--Trudi determinants of genuine skew shapes: the
  minors whose rows fail to dominate their columns vanish by triangularity, and the rest
  are skew determinants of a pair of partitions `ν ⊆ λ` by the index identity of
  `EdreiRecon.SchurBridge`.  What is *not* proved is the passage from straight shapes to
  skew ones, the Littlewood--Richardson expansion `s_{λ/ν} = Σ_κ c^λ_{νκ} s_κ` with
  `c^λ_{νκ} ∈ ℕ₀`; it is carried as the predicate `SkewNonnegOfStraight`, and
  `isTN_iff_forall_jacobiTrudi_nonneg` is `(2) ⟺ (3)` conditional on it.  Mathlib
  carries no Littlewood--Richardson coefficients.
* **Non-vacuity.**  `isTN_toeplitzMat_delta` proves `(2)` for the symbol `D ≡ 1`, whose
  Toeplitz matrix is the identity, and `skewNonnegOfStraight_delta` derives the
  Littlewood--Richardson hypothesis there, so neither the class nor the hypothesis is
  empty.

`(1) ⟺ (2)` is the Aissen--Schoenberg--Whitney--Edrei classification, which the paper
cites to [Aissen1952]; nothing here bears on it.

Sorry-free.
-/

namespace EdreiRecon

open Matrix

/-! ## The two orientations of the Toeplitz matrix -/

section Orientation

variable {R : Type*} [CommRing R]

/-- The orientation of `thm:Hausdorff-Toeplitz`: `T^{op} = [d_{j-i}]_{i,j ≥ 0}`, upper
triangular for a coefficient sequence.  `EdreiRecon.TotalPositivity.toeplitzMat` is the
appendix's transpose of it. -/
def toeplitzMatUpper (d : ℤ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j : ℕ => d ((j : ℤ) - (i : ℤ))

omit [CommRing R] in
@[simp] theorem toeplitzMatUpper_apply (d : ℤ → R) (i j : ℕ) :
    toeplitzMatUpper d i j = d ((j : ℤ) - (i : ℤ)) := rfl

omit [CommRing R] in
theorem toeplitzMatUpper_eq_transpose (d : ℤ → R) :
    toeplitzMatUpper d = (toeplitzMat d)ᵀ := rfl

/-- **The two orientations carry the same information.**  Transposition exchanges the row
and column selections of a minor and leaves its determinant alone, so the paper's
`[d̂_{j-i}]` is totally nonnegative exactly when the appendix's `[d̂_{i-j}]` is. -/
theorem isTN_toeplitzMatUpper_iff [PartialOrder R] (d : ℤ → R) :
    IsTN (toeplitzMatUpper d) ↔ IsTN (toeplitzMat d) := by
  have hswap : ∀ {k : ℕ} (ρ σ : Fin k → ℕ),
      ((toeplitzMatUpper d).submatrix σ ρ) = ((toeplitzMat d).submatrix ρ σ)ᵀ := fun _ _ => rfl
  constructor
  · intro h k ρ σ hρ hσ
    have := h k σ ρ hσ hρ
    rwa [hswap ρ σ, Matrix.det_transpose] at this
  · intro h k ρ σ hρ hσ
    have := h k σ ρ hσ hρ
    rwa [← Matrix.det_transpose, ← hswap σ ρ] at this

end Orientation

/-! ## `(2) ⟹ (3)` -/

section Forward

variable {R : Type*} [CommRing R] [PartialOrder R] {d : ℤ → R}

/-- **`thm:Hausdorff-Toeplitz`, `(2) ⟹ (3)`.**  If the Toeplitz matrix of the
reconstructed coefficients is totally nonnegative then every straight Schur test
`𝒮_λ` of `eq:Schur-mu` is nonnegative.

The straight test is itself a minor of that matrix — rows `λ_i + (r-1-i)` against the
first `r` columns, which is `EdreiRecon.TotalPositivity.jacobiTrudi_eq_det_submatrix` —
so nothing beyond the index identity is used. -/
theorem jacobiTrudi_nonneg_of_isTN (h : IsTN (toeplitzMat d)) {r : ℕ} (lam : Fin r → ℕ)
    (hlam : Antitone lam) : 0 ≤ jacobiTrudi d (fun i => (lam i : ℤ)) := by
  rw [jacobiTrudi_eq_det_submatrix]
  exact h r _ _ (jtRows_strictMono hlam) (strictMono_val r)

/-- `(2) ⟹ (3)` with the partition presented as a Young diagram padded with zeros to any
length, which is the padding convention of `eq:Schur-mu`. -/
theorem jacobiTrudi_nonneg_of_isTN' (h : IsTN (toeplitzMat d)) (p : ℕ) (μ : YoungDiagram) :
    0 ≤ jacobiTrudi d (fun i : Fin p => ((μ.rowLen i : ℕ) : ℤ)) :=
  jacobiTrudi_nonneg_of_isTN h (fun i : Fin p => μ.rowLen i)
    fun a b hab => μ.rowLen_anti a b hab

/-- The rectangles `R_{r,k}` of `eq:app-Rrk` are the constant partitions, so `(2)` gives
them too. -/
theorem toeplitzMinor_nonneg_of_isTN (h : IsTN (toeplitzMat d)) (r k : ℕ) :
    0 ≤ toeplitzMinor d r (k : ℤ) := by
  rw [toeplitzMinor_eq_det_submatrix]
  exact h r _ _ (strictMono_val_add r k) (strictMono_val r)

end Forward

/-! ## `(3) ⟹ (2)`, and the one step that is missing -/

section Converse

variable {R : Type*} [CommRing R] [PartialOrder R] {d : ℤ → R}

omit [PartialOrder R] in
/-- A minor of `T` is the Toeplitz minor of `EdreiRecon.SchurBridge` at the two index sets
read over `ℤ`. -/
theorem det_submatrix_toeplitzMat {k : ℕ} (d : ℤ → R) (ρ σ : Fin k → ℕ) :
    ((toeplitzMat d).submatrix ρ σ).det
      = toeplitzMinorOn d (fun s => ((ρ s : ℕ) : ℤ)) (fun t => ((σ t : ℕ) : ℤ)) := rfl

/-- **`thm:Hausdorff-Toeplitz`, the reverse leg, from the skew tests.**  Total
nonnegativity of `T` follows from nonnegativity of the skew Jacobi--Trudi determinants of
genuine skew shapes: a pair of partitions `ν ⊆ λ`.

Two ingredients, both already available.  A minor whose rows fail to dominate its columns
vanishes, because `T` is lower triangular
(`Shields.det_submatrix_eq_zero_of_row_lt_col`, re-exported by `TotalPositivity`); and a
dominating minor is the
skew determinant of the shapes read off its index sets by `λ_i = ρ_i - i` in the reversed
order (`EdreiRecon.SchurBridge.toeplitzMinorOn_eq_skewJacobiTrudi`), whose weak decrease
and containment are exactly strict monotonicity and domination of the index sets.

Stated for skew shapes only.  `EdreiRecon.SchurBridge.toeplitzMinorOn_nonneg_of_skew` runs
the same argument from nonnegativity of *every* skew Jacobi--Trudi determinant, over
unconstrained `ℤ`-valued `lam` and `nu`; that hypothesis is far stronger than the shape it
is used at, and for a nonconstant coefficient sequence it is incompatible with total
nonnegativity itself. -/
theorem isTN_of_skewJacobiTrudi_nonneg (hd : IsCoeffSeq d)
    (hskew : ∀ (q : ℕ) (lam nu : Fin q → ℤ), Antitone lam → Antitone nu → (∀ i, nu i ≤ lam i) →
      0 ≤ skewJacobiTrudi d lam nu) :
    IsTN (toeplitzMat d) := by
  intro k ρ σ hρ hσ
  have hρZ : StrictMono fun s : Fin k => ((ρ s : ℕ) : ℤ) := fun _ _ hab =>
    Int.ofNat_lt.mpr (hρ hab)
  have hσZ : StrictMono fun t : Fin k => ((σ t : ℕ) : ℤ) := fun _ _ hab =>
    Int.ofNat_lt.mpr (hσ hab)
  by_cases hdom : ∀ a, σ a ≤ ρ a
  · rw [det_submatrix_toeplitzMat, toeplitzMinorOn_eq_skewJacobiTrudi]
    refine hskew _ _ _ (antitone_shapeOfIndices hρZ) (antitone_shapeOfIndices hσZ) fun i => ?_
    have : ((σ i.rev : ℕ) : ℤ) ≤ ((ρ i.rev : ℕ) : ℤ) := by exact_mod_cast hdom i.rev
    omega
  · push Not at hdom
    obtain ⟨a₀, ha₀⟩ := hdom
    rw [det_submatrix_eq_zero_of_row_lt_col (toeplitzMat_lowerTriangular hd) hρ hσ.monotone ha₀]

end Converse

section LittlewoodRichardson

variable {d : ℤ → ℝ}

/-- **Littlewood--Richardson positivity, as a hypothesis.**  Nonnegativity of the straight
Schur tests carries to the skew ones.

This is the step `thm:Hausdorff-Toeplitz` cites for `(3) ⟹ (2)`: `s_{λ/ν}` expands as
`Σ_κ c^λ_{νκ} s_κ` with `c^λ_{νκ} ∈ ℕ₀`, so a skew determinant is a nonnegative
combination of straight ones.  It is not proved here, and it no longer has to be:
`EdreiRecon.TriangularCriterion.skewNonnegOfStraight_of_isCoeffSeq` proves it for **every**
coefficient sequence, by the triangular criterion of `Pinkus2010TotallyPositive` Thm. 2.8 rather
than by any expansion, so `isTN_iff_forall_jacobiTrudi_nonneg'` there is the equivalence below
with no hypothesis.  What follows is the record of the expansion route.  Mathlib carries no
Littlewood--Richardson coefficients and no Schur polynomials, and
`EdreiRecon.SuperSchur` supplies nothing equivalent: `superSkewSchur` is the
Berele--Regev branching sum, both of whose factors are skew.  A proof would also have to
pass through `EdreiRecon.SchurBridge.IsJacobiTrudi`, which identifies these determinants
with the Schur specializations the expansion is a statement about.  That identification is no
longer the obstacle -- `EdreiRecon.isJacobiTrudi` proves it at every shape -- but the
expansion itself still needs Littlewood--Richardson coefficients, and this predicate
quantifies over an arbitrary coefficient sequence rather than over a Schur specialization.
For a finite Schoenberg--Edrei symbol it is discharged another way, by
`EdreiRecon.skewNonnegOfStraight_seSeq`. -/
def SkewNonnegOfStraight (d : ℤ → ℝ) : Prop :=
  (∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → 0 ≤ jacobiTrudi d fun i => (lam i : ℤ)) →
    ∀ (q : ℕ) (lam nu : Fin q → ℤ), Antitone lam → Antitone nu → (∀ i, nu i ≤ lam i) →
      0 ≤ skewJacobiTrudi d lam nu

/-- **`thm:Hausdorff-Toeplitz`, `(3) ⟹ (2)`, conditional on Littlewood--Richardson
positivity.** -/
theorem isTN_of_forall_jacobiTrudi_nonneg (hd : IsCoeffSeq d) (hLR : SkewNonnegOfStraight d)
    (h : ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → 0 ≤ jacobiTrudi d fun i => (lam i : ℤ)) :
    IsTN (toeplitzMat d) :=
  isTN_of_skewJacobiTrudi_nonneg hd (hLR h)

/-- **`thm:Hausdorff-Toeplitz`, `(2) ⟺ (3)`, conditional on Littlewood--Richardson
positivity.**  The forward direction is unconditional; only the converse consumes
`hLR`. -/
theorem isTN_iff_forall_jacobiTrudi_nonneg (hd : IsCoeffSeq d) (hLR : SkewNonnegOfStraight d) :
    IsTN (toeplitzMat d) ↔
      ∀ (r : ℕ) (lam : Fin r → ℕ), Antitone lam → 0 ≤ jacobiTrudi d fun i => (lam i : ℤ) :=
  ⟨fun h _r lam hlam => jacobiTrudi_nonneg_of_isTN h lam hlam,
    isTN_of_forall_jacobiTrudi_nonneg hd hLR⟩

/-- A skew determinant sees its two shapes only through their difference: translating
both by one constant leaves every entry `d_{λ_i - ν_j - i + j}` alone.  So a skew shape
whose inner partition dips below zero can be slid up until it does not, which is what
lets `skewJacobiTrudi_nonneg_of_isTN` read every skew shape off a minor of `T`. -/
theorem skewJacobiTrudi_add_const {R : Type*} [CommRing R] (e : ℤ → R) {p : ℕ}
    (lam nu : Fin p → ℤ) (c : ℤ) :
    skewJacobiTrudi e (fun i => lam i + c) (fun j => nu j + c)
      = skewJacobiTrudi e lam nu := by
  unfold skewJacobiTrudi
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  congr 1
  ring

/-- The converse of `isTN_of_skewJacobiTrudi_nonneg` for a shape whose inner partition is
nonnegative, where the index sets `ρ_i = λ_{rev i} + rev i` and `σ_j = ν_{rev j} + rev j`
are honest naturals and the minor they cut out of `T` is the skew determinant itself. -/
theorem skewJacobiTrudi_nonneg_of_isTN_of_nonneg (h : IsTN (toeplitzMat d))
    {q : ℕ} (lam nu : Fin q → ℤ) (hlam : Antitone lam) (hnu : Antitone nu)
    (hle : ∀ i, nu i ≤ lam i) (hpos : ∀ i : Fin q, 0 ≤ nu i) :
    0 ≤ skewJacobiTrudi d lam nu := by
  classical
  -- The index sets a skew shape comes from.
  set ρ : Fin q → ℕ := fun s => (lam s.rev + ((s : ℕ) : ℤ)).toNat with hρdef
  set σ : Fin q → ℕ := fun t => (nu t.rev + ((t : ℕ) : ℤ)).toNat with hσdef
  have hnu0 : ∀ t : Fin q, ((σ t : ℕ) : ℤ) = nu t.rev + ((t : ℕ) : ℤ) := fun t =>
    Int.toNat_of_nonneg (by have := hpos t.rev; omega)
  have hlam0 : ∀ s : Fin q, ((ρ s : ℕ) : ℤ) = lam s.rev + ((s : ℕ) : ℤ) := fun s =>
    Int.toNat_of_nonneg (by have := (hpos s.rev).trans (hle s.rev); omega)
  have hρmono : StrictMono ρ := by
    intro a b hab
    have h1 : lam a.rev ≤ lam b.rev := hlam (Fin.rev_le_rev.mpr hab.le)
    have h2 : ((a : ℕ) : ℤ) < ((b : ℕ) : ℤ) := by exact_mod_cast hab
    have := hlam0 a; have := hlam0 b
    omega
  have hσmono : StrictMono σ := by
    intro a b hab
    have h1 : nu a.rev ≤ nu b.rev := hnu (Fin.rev_le_rev.mpr hab.le)
    have h2 : ((a : ℕ) : ℤ) < ((b : ℕ) : ℤ) := by exact_mod_cast hab
    have := hnu0 a; have := hnu0 b
    omega
  have hmin := h q ρ σ hρmono hσmono
  rw [det_submatrix_toeplitzMat, toeplitzMinorOn_eq_skewJacobiTrudi] at hmin
  have hlamfun : (fun i : Fin q => ((ρ i.rev : ℕ) : ℤ) - ((i.rev : ℕ) : ℤ)) = lam := by
    funext i
    rw [hlam0 i.rev, Fin.rev_rev]
    ring
  have hnufun : (fun j : Fin q => ((σ j.rev : ℕ) : ℤ) - ((j.rev : ℕ) : ℤ)) = nu := by
    funext j
    rw [hnu0 j.rev, Fin.rev_rev]
    ring
  rwa [hlamfun, hnufun] at hmin

/-- The converse of `isTN_of_skewJacobiTrudi_nonneg`: total nonnegativity gives the skew
tests back.  So the hypothesis of the reverse leg is not stronger than its conclusion, and
the whole of the gap is the passage from straight shapes to skew ones.

No nonnegativity is asked of `ν`: a shape sitting below zero is translated up by
`skewJacobiTrudi_add_const` until its index sets are naturals, which changes no entry. -/
theorem skewJacobiTrudi_nonneg_of_isTN (h : IsTN (toeplitzMat d))
    {q : ℕ} (lam nu : Fin q → ℤ) (hlam : Antitone lam) (hnu : Antitone nu)
    (hle : ∀ i, nu i ≤ lam i) : 0 ≤ skewJacobiTrudi d lam nu := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℤ, ∀ i, 0 ≤ nu i + c := by
    rcases isEmpty_or_nonempty (Fin q) with hq | hq
    · exact ⟨0, fun i => (hq.false i).elim⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_min_image Finset.univ nu Finset.univ_nonempty
      exact ⟨-nu j, fun i => by have := hj i (Finset.mem_univ i); omega⟩
  have hshift := skewJacobiTrudi_nonneg_of_isTN_of_nonneg h
    (fun i => lam i + c) (fun i => nu i + c) (hlam.add_const c) (hnu.add_const c)
    (fun i => by have := hle i; omega) hc
  rwa [skewJacobiTrudi_add_const] at hshift

end LittlewoodRichardson

end EdreiRecon
