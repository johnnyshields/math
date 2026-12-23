import EdreiRecon.Core
import Shields.LinearAlgebra.Matrix.TotallyNonneg.TriangularCriterion
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Total positivity of the Toeplitz matrix of a coefficient sequence

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A
(`app:spectral-tests`, `prop:app-strict-rectangles`).

The paper reads its two determinant families as minors of the single
semi-infinite lower-triangular Toeplitz matrix `T = [d_{i-j}]_{i,j ≥ 0}`:

* the rectangle `R_{k,i}` of `eq:app-Rrk` is the minor on the consecutive row
  block `i, …, i+k-1` against the initial column block `0, …, k-1`;
* the straight-Schur test `𝒮_λ` of `eq:Schur-mu` is the minor on the initial
  column block against the row set `ρ_c = λ_{r-1-c} + c`, which is strictly
  increasing and weakly dominates the columns.

Both correspondences are proved here (`toeplitzMinor_eq_det_submatrix`,
`jacobiTrudi_eq_det_submatrix`), with the index order the paper's: the minor at
offset `i` and size `k` is `R_{k,i}`, not `R_{i,k}`.

Three positivity classes are defined for a semi-infinite matrix: `IsTN` (every
minor nonnegative), `IsTP` (every minor positive), and `IsLowerSTP` (every minor
whose rows weakly dominate its columns is positive).  `IsTP` is the wrong class
for `T`: `det_submatrix_eq_zero_of_row_lt_col` shows every non-dominating minor of a
lower-triangular matrix vanishes, so `T` is never totally positive
(`not_isTP_toeplitzMat`) and the dominating minors are exactly those not forced
to zero by the shape.  That is why `IsLowerSTP` is the class in which
`prop:app-strict-rectangles` is stateable at all.

Given `IsLowerSTP T`, both families are positive: `toeplitzMinor_pos_of_isLowerSTP`
and `jacobiTrudi_pos_of_isLowerSTP`.  The converse — the triangular Fekete
criterion, that positivity of the rectangles alone forces every dominating minor
positive — is proved here **for minors of size at most two**
(`lowerSTPUpTo_two`), from the rectangles of sizes one and two alone, which
yields `𝒮_λ > 0` for every partition of length at most two
(`jacobiTrudi_pos_of_rectangles_two`).  The step is division-free: positivity of
`R_{2,k}` says the sequence is strictly log-concave, `ratio_lt` chains that into
strict monotonicity of the consecutive ratios, and `cross_lt` widens it to every
index pair of fixed sum.

The criterion itself — that positivity of the rectangles alone forces every
initial-block minor positive, at every size — is proved in `EdreiRecon.Fekete`
(`blockMinor_pos_of_rectangles`, `jacobiTrudi_pos_of_rectangles`), by a double
induction on size and on the dispersion of the row set.  The T-system
`R_{r,k}² = R_{r,k-1}R_{r,k+1} + R_{r-1,k}R_{r+1,k}` does not supply that
induction: it relates rectangles to rectangles and never leaves that family,
whereas the minors to be reached are the non-rectangular `𝒮_λ`.  What does
supply it is a three-term relation in which the target is multiplied by a
smaller minor and the other side is a *sum* of two such products, so the sign
survives; see `blockMinor_three_term`.

What the criterion here does not give is `IsLowerSTP T` in full, which quantifies
over dominating minors against arbitrary column sets.  The induction closed here
stays inside the initial-block family, which is the family both of the paper's
determinant families live in.

Sorry-free.
-/

namespace EdreiRecon

open Matrix

export Shields (det_submatrix_eq_zero_of_row_lt_col)

/-! ### Minor classes for a semi-infinite matrix

Rows and columns are selected by strictly monotone maps `Fin k → ℕ`, so a minor
is a determinant of a `k × k` submatrix and the selection carries its own
increasing order.  This is what makes the paper's restriction to *dominating*
row sets expressible: it is a condition on the selection maps, not on the
matrix. -/

section Classes

variable {R : Type*} [CommRing R] [PartialOrder R]

/-- The rows of a minor weakly dominate its columns: `σ_a ≤ ρ_a` at every
position. -/
def Dominates {k : ℕ} (ρ σ : Fin k → ℕ) : Prop := ∀ a, σ a ≤ ρ a

/-- Total nonnegativity: every minor is nonnegative. -/
def IsTN (A : Matrix ℕ ℕ R) : Prop :=
  ∀ (k : ℕ) (ρ σ : Fin k → ℕ), StrictMono ρ → StrictMono σ →
    0 ≤ (A.submatrix ρ σ).det

/-- Total positivity: every minor is positive. -/
def IsTP (A : Matrix ℕ ℕ R) : Prop :=
  ∀ (k : ℕ) (ρ σ : Fin k → ℕ), StrictMono ρ → StrictMono σ →
    0 < (A.submatrix ρ σ).det

/-- Lower strict total positivity: every minor whose rows weakly dominate its
columns is positive.  For a lower-triangular matrix the remaining minors vanish
identically, so this asks positivity of exactly the minors the shape leaves
free. -/
def IsLowerSTP (A : Matrix ℕ ℕ R) : Prop :=
  ∀ (k : ℕ) (ρ σ : Fin k → ℕ), StrictMono ρ → StrictMono σ → Dominates ρ σ →
    0 < (A.submatrix ρ σ).det

/-- Lower strict total positivity truncated at size `n`. -/
def LowerSTPUpTo (A : Matrix ℕ ℕ R) (n : ℕ) : Prop :=
  ∀ (k : ℕ), k ≤ n → ∀ ρ σ : Fin k → ℕ, StrictMono ρ → StrictMono σ →
    Dominates ρ σ → 0 < (A.submatrix ρ σ).det

theorem isLowerSTP_iff_forall_upTo (A : Matrix ℕ ℕ R) :
    IsLowerSTP A ↔ ∀ n, LowerSTPUpTo A n :=
  ⟨fun h _ k _ ρ σ hρ hσ hd => h k ρ σ hρ hσ hd,
   fun h k ρ σ hρ hσ hd => h k k le_rfl ρ σ hρ hσ hd⟩

theorem IsTP.isTN {A : Matrix ℕ ℕ R} (h : IsTP A) : IsTN A :=
  fun k ρ σ hρ hσ => (h k ρ σ hρ hσ).le

theorem IsTP.isLowerSTP {A : Matrix ℕ ℕ R} (h : IsTP A) : IsLowerSTP A :=
  fun k ρ σ hρ hσ _ => h k ρ σ hρ hσ

end Classes

/-! ### The Toeplitz matrix of a coefficient sequence -/

section Toeplitz

variable {R : Type*} [CommRing R]

/-- The semi-infinite lower-triangular Toeplitz matrix `T = [d_{i-j}]_{i,j ≥ 0}`
of a coefficient sequence.  At `d = d̂(μ)` this is the paper's `T_μ`. -/
def toeplitzMat (d : ℤ → R) : Matrix ℕ ℕ R :=
  Matrix.of fun i j : ℕ => d ((i : ℤ) - (j : ℤ))

omit [CommRing R] in
@[simp] theorem toeplitzMat_apply (d : ℤ → R) (i j : ℕ) :
    toeplitzMat d i j = d ((i : ℤ) - (j : ℤ)) := rfl


/-- A coefficient sequence has no entry below the diagonal reversed: `T` is
lower triangular. -/
theorem toeplitzMat_lowerTriangular {d : ℤ → R} (hd : IsCoeffSeq d) (i j : ℕ)
    (hij : i < j) : toeplitzMat d i j = 0 := by
  refine hd.neg _ ?_
  have : (i : ℤ) < (j : ℤ) := by exact_mod_cast hij
  omega

/-- Every non-dominating minor of `T` vanishes, so `T` is not totally positive
and `IsTP` cannot be the class in which `prop:app-strict-rectangles` is stated. -/
theorem not_isTP_toeplitzMat [PartialOrder R] [Nontrivial R] {d : ℤ → R}
    (hd : IsCoeffSeq d) : ¬ IsTP (toeplitzMat d) := by
  intro h
  have hzero : ((toeplitzMat d).submatrix (fun _ : Fin 1 => 0) (fun _ : Fin 1 => 1)).det = 0 :=
    det_submatrix_eq_zero_of_row_lt_col (toeplitzMat_lowerTriangular hd)
      (Subsingleton.strictMono _) (Subsingleton.monotone _) (a₀ := 0) (by norm_num)
  have := h 1 (fun _ => 0) (fun _ => 1) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
  rw [hzero] at this
  exact lt_irrefl 0 this

/-! ### The two determinant families as minors of `T` -/

/-- `eq:app-Rrk` as a minor: the rectangle `R_{k,i}` is the determinant of the
submatrix of `T` on rows `i, …, i+k-1` and columns `0, …, k-1`.

The index order is load-bearing — the minor at row offset `i` and size `k` is
`R_{k,i}`, the Toeplitz minor of size `k` shifted by `i`. -/
theorem toeplitzMinor_eq_det_submatrix (d : ℤ → R) (k i : ℕ) :
    toeplitzMinor d k (i : ℤ)
      = ((toeplitzMat d).submatrix (fun a : Fin k => (a : ℕ) + i)
          (fun b : Fin k => (b : ℕ))).det := by
  have h : ((toeplitzMat d).submatrix (fun a : Fin k => (a : ℕ) + i)
      (fun b : Fin k => (b : ℕ)))
      = (Matrix.of fun a b : Fin k => d ((i : ℤ) + (b : ℕ) - (a : ℕ)))ᵀ := by
    ext a b
    simp only [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.of_apply,
      toeplitzMat_apply]
    push_cast
    ring_nf
  rw [h, Matrix.det_transpose, toeplitzMinor]

/-- The `i = 0` row of the paper's convention `R_{r,0} = 1`, restated on the
matrix side: the initial-block minors of `T` are unitriangular. -/
theorem toeplitzMinor_shift_zero' {d : ℤ → R} (hd : IsCoeffSeq d) (k : ℕ) :
    ((toeplitzMat d).submatrix (fun a : Fin k => (a : ℕ)) (fun b : Fin k => (b : ℕ))).det = 1 := by
  have h := toeplitzMinor_eq_det_submatrix d k 0
  simp only [Nat.cast_zero, add_zero] at h
  rw [← h]
  exact toeplitzMinor_shift_zero hd k

/-- The row selection of a Jacobi--Trudi minor: the partition read backwards and
shifted, `ρ_c = λ_{r-1-c} + c`. -/
def jtRows {r : ℕ} (lam : Fin r → ℕ) : Fin r → ℕ := fun c => lam c.rev + (c : ℕ)

/-- A weakly decreasing partition gives a strictly increasing row selection. -/
theorem jtRows_strictMono {r : ℕ} {lam : Fin r → ℕ} (hlam : Antitone lam) :
    StrictMono (jtRows lam) := by
  intro c c' hcc
  have hle : lam c.rev ≤ lam c'.rev := hlam (Fin.rev_le_rev.mpr hcc.le)
  have hval : (c : ℕ) < (c' : ℕ) := hcc
  simpa [jtRows] using Nat.add_lt_add_of_le_of_lt hle hval

/-- The Jacobi--Trudi row selection weakly dominates the initial column block. -/
theorem jtRows_dominates {r : ℕ} (lam : Fin r → ℕ) :
    Dominates (jtRows lam) (fun b : Fin r => (b : ℕ)) :=
  fun _ => Nat.le_add_left _ _

/-- `eq:Schur-mu` as a minor: the straight-Schur test `𝒮_λ` is the determinant
of the submatrix of `T` on the initial column block `0, …, r-1` and the row set
`jtRows λ`.

Reversing rows and columns by the same involution leaves the determinant
unchanged, which is why no sign appears. -/
theorem jacobiTrudi_eq_det_submatrix (d : ℤ → R) {r : ℕ} (lam : Fin r → ℕ) :
    jacobiTrudi d (fun i => (lam i : ℤ))
      = ((toeplitzMat d).submatrix (jtRows lam) (fun b : Fin r => (b : ℕ))).det := by
  have h : ((toeplitzMat d).submatrix (jtRows lam) (fun b : Fin r => (b : ℕ)))
      = (Matrix.of fun i j : Fin r =>
          d ((lam i : ℤ) - (i : ℕ) + (j : ℕ))).submatrix Fin.revPerm Fin.revPerm := by
    ext c b
    simp only [Matrix.submatrix_apply, Matrix.of_apply, toeplitzMat_apply, jtRows,
      Fin.revPerm_apply, Fin.val_rev]
    congr 1
    have hc := c.isLt
    have hb := b.isLt
    push_cast
    omega
  rw [h, Matrix.det_submatrix_equiv_self, jacobiTrudi]

end Toeplitz

/-! ### What lower strict total positivity delivers -/

section Consequences

variable {R : Type*} [CommRing R] [PartialOrder R] {d : ℤ → R}

theorem strictMono_val_add (k i : ℕ) : StrictMono (fun a : Fin k => (a : ℕ) + i) :=
  fun _ _ hab => Nat.add_lt_add_right hab i

theorem strictMono_val (k : ℕ) : StrictMono (fun b : Fin k => (b : ℕ)) := fun _ _ h => h

/-- Under `IsLowerSTP T` every rectangle test is positive. -/
theorem toeplitzMinor_pos_of_isLowerSTP (h : IsLowerSTP (toeplitzMat d)) (k i : ℕ) :
    0 < toeplitzMinor d k (i : ℤ) := by
  rw [toeplitzMinor_eq_det_submatrix]
  exact h k _ _ (strictMono_val_add k i) (strictMono_val k) fun _ => Nat.le_add_right _ _

/-- Under `IsLowerSTP T` every straight-Schur test is positive: the content of
`prop:app-strict-rectangles` downstream of the criterion. -/
theorem jacobiTrudi_pos_of_isLowerSTP (h : IsLowerSTP (toeplitzMat d))
    {r : ℕ} (lam : Fin r → ℕ) (hlam : Antitone lam) :
    0 < jacobiTrudi d (fun i => (lam i : ℤ)) := by
  rw [jacobiTrudi_eq_det_submatrix]
  exact h r _ _ (jtRows_strictMono hlam) (strictMono_val r) (jtRows_dominates lam)

/-- The graded form: minors up to size `n` suffice for partitions of length at
most `n`. -/
theorem jacobiTrudi_pos_of_lowerSTPUpTo {n : ℕ} (h : LowerSTPUpTo (toeplitzMat d) n)
    {r : ℕ} (hr : r ≤ n) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    0 < jacobiTrudi d (fun i => (lam i : ℤ)) := by
  rw [jacobiTrudi_eq_det_submatrix]
  exact h r hr _ _ (jtRows_strictMono hlam) (strictMono_val r) (jtRows_dominates lam)

end Consequences

/-! ### The criterion at size at most two

`R_{1,k} > 0` says the sequence is positive on `ℕ`; `R_{2,k} > 0` says it is
strictly log-concave there.  Those two force every `2 × 2` dominating minor of
`T` positive, by a division-free chain: strict log-concavity makes consecutive
ratios strictly decreasing (`ratio_lt`), which widens to the statement that
`d_p d_q` strictly exceeds `d_u d_v` whenever `u + v = p + q` and `u` lies
strictly below both `p` and `q` (`cross_lt`). -/

section OrderTwo

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℤ → R}

variable (hpos : ∀ m : ℤ, 0 ≤ m → 0 < d m)
variable (hlc : ∀ k : ℤ, 1 ≤ k → d (k + 1) * d (k - 1) < d k * d k)

include hpos hlc

/-- Strict decrease of the consecutive ratios, stated without division:
`d_t d_{s-1} < d_s d_{t-1}` for `1 ≤ s < t`. -/
theorem ratio_lt (n : ℕ) (s : ℤ) (hs : 1 ≤ s) :
    d (s + n + 1) * d (s - 1) < d s * d (s + n) := by
  induction n with
  | zero => simpa using hlc s hs
  | succ n ih =>
    have hstep : d (s + n + 1 + 1) * d (s + n + 1 - 1) < d (s + n + 1) * d (s + n + 1) :=
      hlc (s + n + 1) (by omega)
    have hds : 0 < d s := hpos s (by omega)
    have hdt : 0 < d (s + n + 1) := hpos _ (by omega)
    have hdt1 : 0 < d (s + n + 1 + 1) := hpos _ (by omega)
    have h₁ : d (s + n + 1) * d (s - 1) * d (s + n + 1 + 1)
        < d s * d (s + n) * d (s + n + 1 + 1) := mul_lt_mul_of_pos_right ih hdt1
    have h₂ : d s * (d (s + n + 1 + 1) * d (s + n + 1 - 1))
        < d s * (d (s + n + 1) * d (s + n + 1)) := mul_lt_mul_of_pos_left hstep hds
    have hsn : s + n + 1 - 1 = s + n := by ring
    rw [hsn] at h₂
    have h₃ : d (s + n + 1) * (d (s + n + 1 + 1) * d (s - 1))
        < d (s + n + 1) * (d s * d (s + n + 1)) := by linarith
    have h₄ : d (s + n + 1 + 1) * d (s - 1) < d s * d (s + n + 1) :=
      lt_of_mul_lt_mul_left h₃ hdt.le
    have e₁ : s + ((n : ℤ) + 1) + 1 = s + n + 1 + 1 := by ring
    have e₂ : s + ((n : ℤ) + 1) = s + n + 1 := by ring
    push_cast
    rw [e₁, e₂]
    exact h₄

variable (hneg : ∀ m : ℤ, m < 0 → d m = 0)

include hneg

/-- The adjacent step: moving one unit apart strictly decreases the product. -/
theorem adjacent_lt (a b : ℤ) (ha : 0 ≤ a) (hab : a ≤ b) :
    d (a - 1) * d (b + 1) < d a * d b := by
  rcases eq_or_lt_of_le ha with h | h
  · rw [hneg (a - 1) (by omega), zero_mul]
    exact mul_pos (hpos a ha) (hpos b (by omega))
  · have hb : a + ((b - a).toNat : ℤ) = b := by
      have : ((b - a).toNat : ℤ) = b - a := Int.toNat_of_nonneg (by omega)
      omega
    have := ratio_lt hpos hlc (b - a).toNat a h
    rw [hb] at this
    linarith

/-- Widening: for `u + v = p + q` with `u` strictly below both `p` and `q`, the
product `d_p d_q` strictly exceeds `d_u d_v`. -/
theorem cross_le (n : ℕ) (a b : ℤ) (ha : (n : ℤ) ≤ a) (hab : a ≤ b) :
    d (a - n) * d (b + n) ≤ d a * d b := by
  induction n generalizing a b with
  | zero => simp
  | succ n ih =>
    have h₁ : d (a - 1 - n) * d (b + 1 + n) ≤ d (a - 1) * d (b + 1) := by
      refine ih (a - 1) (b + 1) ?_ (by omega)
      push_cast at ha ⊢
      omega
    have h₂ : d (a - 1) * d (b + 1) < d a * d b :=
      adjacent_lt hpos hlc hneg a b (by push_cast at ha; omega) hab
    have e₁ : a - 1 - (n : ℤ) = a - ((n : ℤ) + 1) := by ring
    have e₂ : b + 1 + (n : ℤ) = b + ((n : ℤ) + 1) := by ring
    rw [e₁, e₂] at h₁
    push_cast
    linarith

theorem cross_lt (n : ℕ) (hn : 1 ≤ n) (a b : ℤ) (ha : (n : ℤ) ≤ a) (hab : a ≤ b) :
    d (a - n) * d (b + n) < d a * d b := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  have h₁ : d (a - 1 - m) * d (b + 1 + m) ≤ d (a - 1) * d (b + 1) := by
    refine cross_le hpos hlc hneg m (a - 1) (b + 1) ?_ (by omega)
    push_cast at ha
    omega
  have h₂ : d (a - 1) * d (b + 1) < d a * d b :=
    adjacent_lt hpos hlc hneg a b (by push_cast at ha; omega) hab
  have e₁ : a - 1 - (m : ℤ) = a - ((m : ℤ) + 1) := by ring
  have e₂ : b + 1 + (m : ℤ) = b + ((m : ℤ) + 1) := by ring
  rw [e₁, e₂] at h₁
  push_cast
  linarith

/-- Every `2 × 2` dominating minor of `T` is positive. -/
theorem det_submatrix_two_pos {ρ σ : Fin 2 → ℕ} (hρ : StrictMono ρ) (hσ : StrictMono σ)
    (hdom : Dominates ρ σ) : 0 < ((toeplitzMat d).submatrix ρ σ).det := by
  have hr : ρ 0 < ρ 1 := hρ (by norm_num)
  have hs : σ 0 < σ 1 := hσ (by norm_num)
  have hd0 : σ 0 ≤ ρ 0 := hdom 0
  have hd1 : σ 1 ≤ ρ 1 := hdom 1
  rw [Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, toeplitzMat_apply]
  set P : ℤ := (ρ 0 : ℤ) - (σ 0 : ℤ) with hP
  set Q : ℤ := (ρ 1 : ℤ) - (σ 1 : ℤ) with hQ
  set U : ℤ := (ρ 0 : ℤ) - (σ 1 : ℤ) with hU
  set V : ℤ := (ρ 1 : ℤ) - (σ 0 : ℤ) with hV
  have hrz : (ρ 0 : ℤ) < (ρ 1 : ℤ) := by exact_mod_cast hr
  have hsz : (σ 0 : ℤ) < (σ 1 : ℤ) := by exact_mod_cast hs
  have hd0z : (σ 0 : ℤ) ≤ (ρ 0 : ℤ) := by exact_mod_cast hd0
  have hd1z : (σ 1 : ℤ) ≤ (ρ 1 : ℤ) := by exact_mod_cast hd1
  have hPnn : 0 ≤ P := by omega
  have hQnn : 0 ≤ Q := by omega
  have hsum : U + V = P + Q := by omega
  have hUP : U < P := by omega
  have hUQ : U < Q := by omega
  rcases lt_or_ge U 0 with hUneg | hUnn
  · rw [hneg U hUneg, zero_mul, sub_zero]
    exact mul_pos (hpos P hPnn) (hpos Q hQnn)
  · have key : d U * d V < d P * d Q := by
      rcases le_total P Q with hPQ | hQP
      · have hn : (((P - U).toNat : ℤ)) = P - U := Int.toNat_of_nonneg (by omega)
        have h := cross_lt hpos hlc hneg (P - U).toNat (by omega) P Q (by omega) hPQ
        rw [hn] at h
        have e₁ : P - (P - U) = U := by ring
        have e₂ : Q + (P - U) = V := by omega
        rw [e₁, e₂] at h
        exact h
      · have hn : (((Q - U).toNat : ℤ)) = Q - U := Int.toNat_of_nonneg (by omega)
        have h := cross_lt hpos hlc hneg (Q - U).toNat (by omega) Q P (by omega) hQP
        rw [hn] at h
        have e₁ : Q - (Q - U) = U := by ring
        have e₂ : P + (Q - U) = V := by omega
        rw [e₁, e₂] at h
        linarith [h]
    linarith

end OrderTwo

/-! ### The criterion, and the straight tests it reaches -/

section Criterion

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {d : ℤ → R}

/-- **The triangular criterion at size at most two.**  Positivity of the
rectangles `R_{1,k}` for `k ≥ 0` and `R_{2,k}` for `k ≥ 1` forces every
dominating minor of `T` of size at most two to be positive.

This is the fragment of the triangular Fekete criterion that is proved here; the
general statement, at size three and above, is not. -/
theorem lowerSTPUpTo_two (hd : IsCoeffSeq d)
    (h1 : ∀ k : ℤ, 0 ≤ k → 0 < toeplitzMinor d 1 k)
    (h2 : ∀ k : ℤ, 1 ≤ k → 0 < toeplitzMinor d 2 k) :
    LowerSTPUpTo (toeplitzMat d) 2 := by
  have hpos : ∀ m : ℤ, 0 ≤ m → 0 < d m := by
    intro m hm
    simpa using h1 m hm
  have hlc : ∀ k : ℤ, 1 ≤ k → d (k + 1) * d (k - 1) < d k * d k := by
    intro k hk
    have := h2 k hk
    rw [toeplitzMinor_two] at this
    linarith
  intro k hk ρ σ hρ hσ hdom
  match k, hk with
  | 0, _ => rw [Matrix.det_isEmpty]; exact zero_lt_one
  | 1, _ =>
    rw [Matrix.det_fin_one]
    simp only [Matrix.submatrix_apply, toeplitzMat_apply]
    refine hpos _ ?_
    have : (σ 0 : ℤ) ≤ (ρ 0 : ℤ) := by exact_mod_cast hdom 0
    omega
  | 2, _ => exact det_submatrix_two_pos hpos hlc hd.neg hρ hσ hdom

/-- **`𝒮_λ > 0` for every partition of length at most two**, from the rectangles
of sizes one and two alone.

This is `prop:app-strict-rectangles` restricted to `ℓ(λ) ≤ 2`.  The hypotheses
are visibly narrower than the proposition's: only `R_{1,k}` and `R_{2,k}` are
used, and only partitions of length at most two are concluded about. -/
theorem jacobiTrudi_pos_of_rectangles_two (hd : IsCoeffSeq d)
    (h1 : ∀ k : ℤ, 0 ≤ k → 0 < toeplitzMinor d 1 k)
    (h2 : ∀ k : ℤ, 1 ≤ k → 0 < toeplitzMinor d 2 k)
    {r : ℕ} (hr : r ≤ 2) (lam : Fin r → ℕ) (hlam : Antitone lam) :
    0 < jacobiTrudi d (fun i => (lam i : ℤ)) :=
  jacobiTrudi_pos_of_lowerSTPUpTo (lowerSTPUpTo_two hd h1 h2) hr lam hlam

end Criterion

end EdreiRecon
