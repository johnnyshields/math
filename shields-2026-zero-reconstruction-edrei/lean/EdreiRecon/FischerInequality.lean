/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
-/
import EdreiRecon.SylvesterIdentity
import Shields.LinearAlgebra.Matrix.TotallyNonneg.Basic

/-!
# The fundamental determinantal inequality for totally nonnegative matrices

Fischer's inequality: a totally nonnegative matrix satisfies

  `det A ≤ det A[1..p] · det A[p+1..n]`

for every split point `p`.  The consequence used downstream is that a nonsingular totally
nonnegative matrix has every *contiguous* principal minor positive, which is the input the
classical oscillation criterion consumes.

The proof is the classical one.  It runs by strong induction on the order, and the engine is
Sylvester's identity in the bordered-minor form of `EdreiRecon.SylvesterIdentity`: when the
leading block of order `p - 1` is nonsingular, the matrix `D` of minors bordering it is again
totally nonnegative, its determinant is a power of that block's determinant times `det A`, and
the inequality for `D` -- available by induction, since `D` has smaller order -- converts back.
When the leading block of order `p - 1` is singular the inequality is not needed: the
determinant is then zero outright, by descending to the first singular leading block and
reading off a vanishing corner entry.

The split point `p = 1` is not reachable by that argument, and is obtained instead from the
split point `n - 1` on the matrix reversed about its anti-diagonal, which reversal preserves
total nonnegativity because it applies one permutation to the rows and the same one to the
columns.
-/

namespace EdreiRecon

open Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Total nonnegativity, stated on strictly monotone selections.  This is
`Shields.MinorsNonneg` at every order, phrased so that the selections are supplied directly. -/
def TotNonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∀ (r : ℕ) (f g : Fin r → Fin n), StrictMono f → StrictMono g → 0 ≤ (A.submatrix f g).det

omit [IsStrictOrderedRing R] in
theorem TotNonneg.of_minorsNonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (h : ∀ r, Shields.MinorsNonneg r A) : TotNonneg A := fun r f g hf hg =>
  h r f g (Shields.mem_increasingSelections.mpr hf) (Shields.mem_increasingSelections.mpr hg)

omit [IsStrictOrderedRing R] in
theorem TotNonneg.minorsNonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (h : TotNonneg A) (r : ℕ) : Shields.MinorsNonneg r A := fun f g hf hg =>
  h r f g (Shields.mem_increasingSelections.mp hf) (Shields.mem_increasingSelections.mp hg)

omit [IsStrictOrderedRing R] in
/-- Total nonnegativity passes to any submatrix on a strictly monotone selection. -/
theorem TotNonneg.submatrix {n m : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : TotNonneg A)
    {e : Fin m → Fin n} (he : StrictMono e) : TotNonneg (A.submatrix e e) := by
  intro r f g hf hg
  have : (A.submatrix e e).submatrix f g = A.submatrix (e ∘ f) (e ∘ g) := rfl
  rw [this]
  exact h r _ _ (he.comp hf) (he.comp hg)

omit [IsStrictOrderedRing R] in
/-- Every entry of a totally nonnegative matrix is nonnegative. -/
theorem TotNonneg.entry_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : TotNonneg A)
    (i k : Fin n) : 0 ≤ A i k := by
  have := h 1 (fun _ => i) (fun _ => k) (Subsingleton.strictMono _) (Subsingleton.strictMono _)
  rwa [Matrix.det_fin_one, Matrix.submatrix_apply] at this

omit [IsStrictOrderedRing R] in
/-- The determinant of a totally nonnegative matrix is nonnegative. -/
theorem TotNonneg.det_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : TotNonneg A) :
    0 ≤ A.det := by
  have := h n id id strictMono_id strictMono_id
  rwa [Matrix.submatrix_id_id] at this

/-- The two-element selection `![0, j]` is strictly monotone whenever `j ≠ 0`. -/
private theorem strictMono_zero_pair {m : ℕ} {j : Fin (m + 1)} (hj : j ≠ 0) :
    StrictMono ![(0 : Fin (m + 1)), j] := by
  intro a b hab
  have hcase : ∀ a b : Fin 2, a < b → a = 0 ∧ b = 1 := by decide
  obtain ⟨rfl, rfl⟩ := hcase a b hab
  simpa using (Fin.pos_iff_ne_zero.mpr hj)

/-- **A vanishing corner forces a vanishing determinant.**  If the `(1,1)` entry of a totally
nonnegative matrix is zero, then every `2 × 2` minor in the first row and column reduces to
`- A 0 k * A i 0`, so each of those products vanishes; hence the first row or the first
column is entirely zero. -/
theorem det_eq_zero_of_corner_zero {n : ℕ} {A : Matrix (Fin (n + 1)) (Fin (n + 1)) R}
    (h : TotNonneg A) (h00 : A 0 0 = 0) : A.det = 0 := by
  by_cases hcol : ∀ i, A i 0 = 0
  · exact Matrix.det_eq_zero_of_column_eq_zero 0 hcol
  · push Not at hcol
    obtain ⟨i, hi⟩ := hcol
    have hi0 : i ≠ 0 := by rintro rfl; exact hi h00
    have hipos : 0 < A i 0 := lt_of_le_of_ne (h.entry_nonneg i 0) (Ne.symm hi)
    refine Matrix.det_eq_zero_of_row_eq_zero 0 fun k => ?_
    by_cases hk : k = 0
    · subst hk; exact h00
    · have h2 := h 2 ![0, i] ![0, k] (strictMono_zero_pair hi0) (strictMono_zero_pair hk)
      rw [Matrix.det_fin_two] at h2
      simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
      rw [h00] at h2
      have hmul : A 0 k * A i 0 ≤ 0 := by nlinarith
      have := h.entry_nonneg 0 k
      nlinarith

omit [IsStrictOrderedRing R] in
/-- Reversal about the anti-diagonal preserves total nonnegativity: it applies one permutation
to the rows and the same permutation to the columns, so every minor is carried to a minor with
the same value. -/
theorem TotNonneg.rev {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (h : TotNonneg A) :
    TotNonneg (A.submatrix Fin.rev Fin.rev) := by
  intro r f g hf hg
  have hstrict : ∀ {p : Fin r → Fin n}, StrictMono p → StrictMono (Fin.rev ∘ p ∘ Fin.rev) := by
    intro p hp a b hab
    exact Fin.rev_lt_rev.mpr (hp (Fin.rev_lt_rev.mpr hab))
  have hkey : (A.submatrix Fin.rev Fin.rev).submatrix f g
      = (A.submatrix (Fin.rev ∘ f ∘ Fin.rev) (Fin.rev ∘ g ∘ Fin.rev)).submatrix
          Fin.revPerm Fin.revPerm := by
    ext a b
    simp [Function.comp, Fin.rev_rev]
  rw [hkey, Matrix.det_submatrix_equiv_self]
  exact h r _ _ (hstrict hf) (hstrict hg)

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Reversal about the anti-diagonal preserves the determinant. -/
theorem det_submatrix_rev {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    (A.submatrix Fin.rev Fin.rev).det = A.det :=
  Matrix.det_submatrix_equiv_self Fin.revPerm A

/-! ### The block decomposition at a split point -/

section Blocks

variable {a b : ℕ}

/-- The leading principal block of order `a`. -/
def loBlock (a b : ℕ) (A : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin a) R :=
  A.submatrix (Fin.castAdd b) (Fin.castAdd b)

/-- The trailing principal block of order `b`. -/
def hiBlock (a b : ℕ) (A : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin b) R :=
  A.submatrix (Fin.natAdd a) (Fin.natAdd a)

/-- The upper right block. -/
def loHiBlock (a b : ℕ) (A : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin a) (Fin b) R :=
  A.submatrix (Fin.castAdd b) (Fin.natAdd a)

/-- The lower left block. -/
def hiLoBlock (a b : ℕ) (A : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin a) R :=
  A.submatrix (Fin.natAdd a) (Fin.castAdd b)

theorem strictMono_natAdd (a b : ℕ) : StrictMono (Fin.natAdd a : Fin b → Fin (a + b)) := by
  intro i j h
  rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd]
  have := Fin.lt_def.mp h
  omega

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
theorem fromBlocks_loBlock (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    fromBlocks (loBlock a b A) (loHiBlock a b A) (hiLoBlock a b A) (hiBlock a b A)
      = A.submatrix finSumFinEquiv finSumFinEquiv := by
  ext i k
  cases i <;> cases k <;>
    simp [loBlock, hiBlock, loHiBlock, hiLoBlock, Matrix.submatrix_apply]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_fromBlocks_loBlock (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    (fromBlocks (loBlock a b A) (loHiBlock a b A) (hiLoBlock a b A) (hiBlock a b A)).det
      = A.det := by
  rw [fromBlocks_loBlock, Matrix.det_submatrix_equiv_self]

/-- The matrix of minors bordering the leading block of order `a`. -/
def borderMatrix (a b : ℕ) (A : Matrix (Fin (a + b)) (Fin (a + b)) R) : Matrix (Fin b) (Fin b) R :=
  borderedMinorMatrix (loBlock a b A) (loHiBlock a b A) (hiLoBlock a b A) (hiBlock a b A)

/-- A selection of the trailing block, extended by the whole leading block. -/
def keepLo (a b : ℕ) {r : ℕ} (I : Fin r → Fin b) : Fin (a + r) → Fin (a + b) :=
  Fin.addCases (fun x => Fin.castAdd b x) (fun y => Fin.natAdd a (I y))

theorem strictMono_keepLo {r : ℕ} {I : Fin r → Fin b} (hI : StrictMono I) :
    StrictMono (keepLo a b I) := by
  have hL : ∀ x : Fin a, ((keepLo a b I (Fin.castAdd r x) : Fin (a + b)) : ℕ) = (x : ℕ) := by
    intro x; rw [keepLo, Fin.addCases_left]; rfl
  have hR : ∀ y : Fin r,
      ((keepLo a b I (Fin.natAdd a y) : Fin (a + b)) : ℕ) = a + (I y : ℕ) := by
    intro y; rw [keepLo, Fin.addCases_right]; rfl
  intro j j'
  induction j using Fin.addCases with
  | left x =>
    induction j' using Fin.addCases with
    | left x' =>
      intro h
      rw [Fin.lt_def, hL, hL]
      rw [Fin.lt_def, Fin.val_castAdd, Fin.val_castAdd] at h
      exact h
    | right y' =>
      intro _
      rw [Fin.lt_def, hL, hR]
      have := x.isLt
      omega
  | right y =>
    induction j' using Fin.addCases with
    | left x' =>
      intro h
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_castAdd] at h
      have := x'.isLt
      omega
    | right y' =>
      intro h
      rw [Fin.lt_def, hR, hR]
      rw [Fin.lt_def, Fin.val_natAdd, Fin.val_natAdd] at h
      have hyy : y < y' := Fin.lt_def.mpr (by omega)
      have := Fin.lt_def.mp (hI hyy)
      omega

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- The block matrix bordering the leading block by a selection of rows and columns from the
trailing block is a minor of `A` on the corresponding selection of the whole. -/
theorem fromBlocks_border_eq {r : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (I K : Fin r → Fin b) :
    fromBlocks (loBlock a b A) ((loHiBlock a b A).submatrix id K)
        ((hiLoBlock a b A).submatrix I id) ((hiBlock a b A).submatrix I K)
      = (A.submatrix (keepLo a b I) (keepLo a b K)).submatrix finSumFinEquiv finSumFinEquiv := by
  ext i k
  cases i <;> cases k <;>
    simp [loBlock, hiBlock, loHiBlock, hiLoBlock, keepLo, Matrix.submatrix_apply]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_fromBlocks_border {r : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R)
    (I K : Fin r → Fin b) :
    (fromBlocks (loBlock a b A) ((loHiBlock a b A).submatrix id K)
        ((hiLoBlock a b A).submatrix I id) ((hiBlock a b A).submatrix I K)).det
      = (A.submatrix (keepLo a b I) (keepLo a b K)).det := by
  rw [fromBlocks_border_eq, Matrix.det_submatrix_equiv_self]

/-- **The bordered-minor matrix of a totally nonnegative matrix is totally nonnegative.**
Each of its minors is a power of `det` of the retained block times a minor of `A`. -/
theorem totNonneg_borderMatrix (A : Matrix (Fin (a + b)) (Fin (a + b)) R) (hA : TotNonneg A)
    [Invertible (loBlock a b A)] : TotNonneg (borderMatrix a b A) := by
  intro r I K hI hK
  cases r with
  | zero =>
    rw [Matrix.det_fin_zero]
    exact zero_le_one
  | succ e =>
    rw [borderMatrix, det_submatrix_borderedMinorMatrix _ _ _ _ I K (Fintype.card_fin _),
      det_fromBlocks_border]
    refine mul_nonneg (pow_nonneg ?_ e) (hA _ _ _ (strictMono_keepLo hI) (strictMono_keepLo hK))
    exact (hA.submatrix (Fin.strictMono_castAdd (n := a) b)).det_nonneg

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Sylvester's identity in the split form: the determinant of the bordered-minor matrix is a
power of the leading block's determinant times the determinant of the whole. -/
theorem det_borderMatrix (A : Matrix (Fin (a + b)) (Fin (a + b)) R)
    [Invertible (loBlock a b A)] {q : ℕ} (hb : b = q + 1) :
    (borderMatrix a b A).det = (loBlock a b A).det ^ q * A.det := by
  rw [borderMatrix, det_borderedMinorMatrix _ _ _ _ (by rw [Fintype.card_fin, hb]),
    det_fromBlocks_loBlock]

end Blocks

/-! ### Leading principal minors -/

/-- The leading principal minor of order `m`. -/
def leadMinor {n : ℕ} (A : Matrix (Fin n) (Fin n) R) (m : ℕ) (h : m ≤ n) : R :=
  (A.submatrix (Fin.castLE h) (Fin.castLE h)).det

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_loBlock {a b : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    (loBlock a b A).det = leadMinor A a (Nat.le_add_right a b) := rfl

/-- View a square matrix of order `n` as one of order `a + b`. -/
def recast {n a b : ℕ} (h : a + b = n) (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  A.submatrix (Fin.cast h) (Fin.cast h)

omit [IsStrictOrderedRing R] in
theorem TotNonneg.recast {n a b : ℕ} (h : a + b = n) {A : Matrix (Fin n) (Fin n) R}
    (hA : TotNonneg A) : TotNonneg (EdreiRecon.recast h A) :=
  hA.submatrix (Fin.cast_strictMono h)

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_recast {n a b : ℕ} (h : a + b = n) (A : Matrix (Fin n) (Fin n) R) :
    (EdreiRecon.recast h A).det = A.det :=
  Matrix.det_submatrix_equiv_self (finCongr h) A

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem leadMinor_recast {n a b : ℕ} (h : a + b = n) (A : Matrix (Fin n) (Fin n) R) {m : ℕ}
    (hm : m ≤ a + b) (hm' : m ≤ n) : leadMinor (EdreiRecon.recast h A) m hm = leadMinor A m hm' :=
  rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_loBlock_recast {n a b : ℕ} (h : a + b = n) (A : Matrix (Fin n) (Fin n) R)
    (ha : a ≤ n) : (loBlock a b (EdreiRecon.recast h A)).det = leadMinor A a ha := rfl

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- The `(1,1)` entry of the bordered-minor matrix is the next leading principal minor. -/
theorem borderMatrix_apply_zero_zero {a b : ℕ}
    (A : Matrix (Fin (a + (b + 1))) (Fin (a + (b + 1))) R)
    [Invertible (loBlock a (b + 1) A)] :
    borderMatrix a (b + 1) A 0 0 = leadMinor A (a + 1) (by omega) := by
  have hone : ((borderMatrix a (b + 1) A).submatrix (fun _ : Fin 1 => (0 : Fin (b + 1)))
      (fun _ : Fin 1 => (0 : Fin (b + 1)))).det = borderMatrix a (b + 1) A 0 0 := by
    rw [Matrix.det_fin_one]; rfl
  rw [← hone, borderMatrix, det_submatrix_borderedMinorMatrix _ _ _ _ _ _ (Fintype.card_fin 1),
    det_fromBlocks_border, pow_zero, one_mul]
  have hsel : keepLo a (b + 1) (fun _ : Fin 1 => (0 : Fin (b + 1)))
      = Fin.castLE (by omega : a + 1 ≤ a + (b + 1)) := by
    funext j
    induction j using Fin.addCases with
    | left x => apply Fin.ext; rw [keepLo, Fin.addCases_left]; simp
    | right y => apply Fin.ext; rw [keepLo, Fin.addCases_right]; simp
  rw [hsel]
  rfl

theorem strictMono_castLE {m n : ℕ} (h : m ≤ n) : StrictMono (Fin.castLE h) := by
  intro i j hij
  rw [Fin.lt_def, Fin.val_castLE, Fin.val_castLE]
  exact Fin.lt_def.mp hij

omit [IsStrictOrderedRing R] in
/-- Every leading principal minor of a totally nonnegative matrix is nonnegative. -/
theorem leadMinor_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : TotNonneg A) (m : ℕ)
    (hm : m ≤ n) : 0 ≤ leadMinor A m hm :=
  hA m _ _ (strictMono_castLE hm) (strictMono_castLE hm)

/-! ### The degenerate splits, and the reversal that exchanges them -/

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_hiBlock_zero {a : ℕ} (A : Matrix (Fin (a + 0)) (Fin (a + 0)) R) :
    (hiBlock a 0 A).det = 1 := Matrix.det_fin_zero

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_loBlock_zero_left {b : ℕ} (A : Matrix (Fin (0 + b)) (Fin (0 + b)) R) :
    (loBlock 0 b A).det = 1 := Matrix.det_fin_zero

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_loBlock_add_zero {a : ℕ} (A : Matrix (Fin (a + 0)) (Fin (a + 0)) R) :
    (loBlock a 0 A).det = A.det := by
  have hmap : (Fin.castAdd 0 : Fin a → Fin (a + 0)) = finCongr (by omega) := by
    funext i; apply Fin.ext; simp
  rw [loBlock, hmap, Matrix.det_submatrix_equiv_self]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_hiBlock_zero_left {b : ℕ} (A : Matrix (Fin (0 + b)) (Fin (0 + b)) R) :
    (hiBlock 0 b A).det = A.det := by
  have hmap : (Fin.natAdd 0 : Fin b → Fin (0 + b)) = finCongr (by omega) := by
    funext i; apply Fin.ext; simp
  rw [hiBlock, hmap, Matrix.det_submatrix_equiv_self]

/-- The index map that reverses the order and exchanges the two blocks of a split. -/
def revEmb (a b : ℕ) : Fin (b + a) → Fin (a + b) :=
  fun i => Fin.rev (finCongr (Nat.add_comm b a) i)

/-- The matrix reversed about its anti-diagonal, presented at the exchanged split. -/
def revMat (a b : ℕ) (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    Matrix (Fin (b + a)) (Fin (b + a)) R := A.submatrix (revEmb a b) (revEmb a b)

omit [IsStrictOrderedRing R] in
theorem totNonneg_revMat {a b : ℕ} {A : Matrix (Fin (a + b)) (Fin (a + b)) R} (hA : TotNonneg A) :
    TotNonneg (revMat a b A) :=
  (hA.rev).submatrix (Fin.cast_strictMono (Nat.add_comm b a))

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_revMat {a b : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    (revMat a b A).det = A.det := by
  have h : revMat a b A = (A.submatrix Fin.rev Fin.rev).submatrix (finCongr (Nat.add_comm b a))
      (finCongr (Nat.add_comm b a)) := rfl
  rw [h, Matrix.det_submatrix_equiv_self, det_submatrix_rev]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_loBlock_revMat {a b : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    (loBlock b a (revMat a b A)).det = (hiBlock a b A).det := by
  have hmap : (fun i : Fin b => revEmb a b (Fin.castAdd a i))
      = fun i : Fin b => Fin.natAdd a (Fin.rev i) := by
    funext i
    apply Fin.ext
    have := i.isLt
    simp [revEmb, Fin.val_rev]
    omega
  have hb : (hiBlock a b A).submatrix Fin.rev Fin.rev
      = A.submatrix (fun i : Fin b => Fin.natAdd a (Fin.rev i))
        (fun i : Fin b => Fin.natAdd a (Fin.rev i)) := rfl
  change (A.submatrix (fun i : Fin b => revEmb a b (Fin.castAdd a i))
    (fun i : Fin b => revEmb a b (Fin.castAdd a i))).det = _
  rw [hmap, ← hb, det_submatrix_rev]

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem det_hiBlock_revMat {a b : ℕ} (A : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    (hiBlock b a (revMat a b A)).det = (loBlock a b A).det := by
  have hmap : (fun i : Fin a => revEmb a b (Fin.natAdd b i))
      = fun i : Fin a => Fin.castAdd b (Fin.rev i) := by
    funext i
    apply Fin.ext
    have := i.isLt
    simp [revEmb, Fin.val_rev]
    omega
  have hb : (loBlock a b A).submatrix Fin.rev Fin.rev
      = A.submatrix (fun i : Fin a => Fin.castAdd b (Fin.rev i))
        (fun i : Fin a => Fin.castAdd b (Fin.rev i)) := rfl
  change (A.submatrix (fun i : Fin a => revEmb a b (Fin.natAdd b i))
    (fun i : Fin a => revEmb a b (Fin.natAdd b i))).det = _
  rw [hmap, ← hb, det_submatrix_rev]

/-! ### Selecting all but the first border -/

theorem keepLo_castAdd {a b r : ℕ} (I : Fin r → Fin b) (x : Fin a) :
    keepLo a b I (Fin.castAdd r x) = Fin.castAdd b x := by
  rw [keepLo, Fin.addCases_left]

theorem keepLo_natAdd {a b r : ℕ} (I : Fin r → Fin b) (y : Fin r) :
    keepLo a b I (Fin.natAdd a y) = Fin.natAdd a (I y) := by
  rw [keepLo, Fin.addCases_right]

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Splitting off the first index: the leading block of order one is the corner entry. -/
theorem det_loBlock_one_recast {e : ℕ} (h : 1 + e = e + 1)
    (D : Matrix (Fin (e + 1)) (Fin (e + 1)) R) :
    (loBlock 1 e (EdreiRecon.recast h D)).det = D 0 0 := by
  have hidx : (Fin.cast h (Fin.castAdd e (0 : Fin 1)) : Fin (e + 1)) = 0 := by
    apply Fin.ext
    rw [Fin.val_cast, Fin.val_castAdd]
    rfl
  rw [Matrix.det_fin_one]
  change D (Fin.cast h (Fin.castAdd e 0)) (Fin.cast h (Fin.castAdd e 0)) = D 0 0
  rw [hidx]

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- Splitting off the first index: the trailing block of order `e` drops it. -/
theorem hiBlock_one_recast {e : ℕ} (h : 1 + e = e + 1)
    (D : Matrix (Fin (e + 1)) (Fin (e + 1)) R) :
    hiBlock 1 e (EdreiRecon.recast h D) = D.submatrix Fin.succ Fin.succ := by
  have hidx : ∀ y : Fin e, (Fin.cast h (Fin.natAdd 1 y) : Fin (e + 1)) = Fin.succ y := by
    intro y
    apply Fin.ext
    rw [Fin.val_cast, Fin.val_natAdd, Fin.val_succ]
    omega
  funext x y
  change D (Fin.cast h (Fin.natAdd 1 x)) (Fin.cast h (Fin.natAdd 1 y)) = D x.succ y.succ
  rw [hidx, hidx]

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- Keeping the leading block and every border but the first leaves the leading block alone. -/
theorem loBlock_keepLo {a e : ℕ} (A : Matrix (Fin (a + (e + 1))) (Fin (a + (e + 1))) R) :
    loBlock a e (A.submatrix (keepLo a (e + 1) Fin.succ) (keepLo a (e + 1) Fin.succ))
      = loBlock a (e + 1) A := by
  funext x y
  change A (keepLo a (e + 1) Fin.succ (Fin.castAdd e x))
      (keepLo a (e + 1) Fin.succ (Fin.castAdd e y))
    = A (Fin.castAdd (e + 1) x) (Fin.castAdd (e + 1) y)
  rw [keepLo_castAdd, keepLo_castAdd]

omit [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] in
/-- Keeping the leading block and every border but the first shifts the split by one. -/
theorem hiBlock_keepLo {a e a' : ℕ} (ha : a + 1 = a')
    (A : Matrix (Fin (a + (e + 1))) (Fin (a + (e + 1))) R) (h : a' + e = a + (e + 1)) :
    hiBlock a e (A.submatrix (keepLo a (e + 1) Fin.succ) (keepLo a (e + 1) Fin.succ))
      = hiBlock a' e (EdreiRecon.recast h A) := by
  have hidx : ∀ y : Fin e,
      keepLo a (e + 1) Fin.succ (Fin.natAdd a y) = Fin.cast h (Fin.natAdd a' y) := by
    intro y
    rw [keepLo_natAdd]
    apply Fin.ext
    rw [Fin.val_natAdd, Fin.val_succ, Fin.val_cast, Fin.val_natAdd]
    omega
  funext x y
  change A (keepLo a (e + 1) Fin.succ (Fin.natAdd a x))
      (keepLo a (e + 1) Fin.succ (Fin.natAdd a y))
    = A (Fin.cast h (Fin.natAdd a' x)) (Fin.cast h (Fin.natAdd a' y))
  rw [hidx, hidx]

section OrderedField

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **A singular leading principal block forces a singular matrix.**  Descending on the order of
the vanishing leading minor, either the previous one vanishes too -- and the induction applies --
or it is invertible, in which case the bordered-minor matrix has a vanishing corner entry, hence
a vanishing determinant, which is a nonzero power of that previous minor times `det A`. -/
theorem det_eq_zero_of_leadMinor_eq_zero {n : ℕ} :
    ∀ m : ℕ, ∀ (hmn : m + 1 ≤ n) (A : Matrix (Fin n) (Fin n) R), TotNonneg A →
      leadMinor A (m + 1) hmn = 0 → A.det = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hmn A hA h
    cases m with
    | zero =>
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      refine det_eq_zero_of_corner_zero hA ?_
      rw [leadMinor, Matrix.det_fin_one] at h
      exact h
    | succ c =>
      by_cases hprev : leadMinor A (c + 1) (by omega) = 0
      · exact ih c (by omega) (by omega) A hA hprev
      · obtain ⟨d, hd⟩ : ∃ d, n = (c + 1) + (d + 1) := ⟨n - c - 2, by omega⟩
        have hsplit : (c + 1) + (d + 1) = n := hd.symm
        set A' := EdreiRecon.recast hsplit A with hA'def
        have hlo : (loBlock (c + 1) (d + 1) A').det = leadMinor A (c + 1) (by omega) :=
          det_loBlock_recast hsplit A _
        have hunit : IsUnit (loBlock (c + 1) (d + 1) A').det := by
          rw [hlo]; exact isUnit_iff_ne_zero.mpr hprev
        letI : Invertible (loBlock (c + 1) (d + 1) A') := Matrix.invertibleOfIsUnitDet _ hunit
        have hAT : TotNonneg A' := hA.recast hsplit
        have hB : TotNonneg (borderMatrix (c + 1) (d + 1) A') := totNonneg_borderMatrix A' hAT
        have hcorner : borderMatrix (c + 1) (d + 1) A' 0 0 = 0 := by
          rw [borderMatrix_apply_zero_zero A', leadMinor_recast hsplit A _ (by omega)]
          exact h
        have hdetB : (borderMatrix (c + 1) (d + 1) A').det = 0 :=
          det_eq_zero_of_corner_zero hB hcorner
        rw [det_borderMatrix A' (q := d) rfl, hlo, det_recast] at hdetB
        rcases mul_eq_zero.mp hdetB with hz | hz
        · exact absurd hz (pow_ne_zero d hprev)
        · exact hz

/-- **A nonsingular totally nonnegative matrix has every leading principal minor positive.** -/
theorem leadMinor_pos_of_det_ne_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : TotNonneg A)
    (hdet : A.det ≠ 0) (m : ℕ) (hm : m ≤ n) : 0 < leadMinor A m hm := by
  refine lt_of_le_of_ne (leadMinor_nonneg hA m hm) (Ne.symm ?_)
  cases m with
  | zero =>
    rw [leadMinor, Matrix.det_fin_zero]
    exact one_ne_zero
  | succ c => exact fun h => hdet (det_eq_zero_of_leadMinor_eq_zero c hm A hA h)

/-- **Fischer's inequality for totally nonnegative matrices.**  The determinant is at most the
product of the determinants of the two diagonal blocks of any split. -/
theorem det_le_loBlock_mul_hiBlock :
    ∀ n : ℕ, ∀ a b : ℕ, a + b = n → ∀ A : Matrix (Fin (a + b)) (Fin (a + b)) R, TotNonneg A →
      A.det ≤ (loBlock a b A).det * (hiBlock a b A).det := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have core : ∀ c b : ℕ, 1 ≤ b → (c + 2) + b = n →
        ∀ A : Matrix (Fin ((c + 2) + b)) (Fin ((c + 2) + b)) R, TotNonneg A →
          A.det ≤ (loBlock (c + 2) b A).det * (hiBlock (c + 2) b A).det := by
      intro c b hb1 hab A hA
      obtain ⟨d, rfl⟩ : ∃ d, b = d + 1 := ⟨b - 1, by omega⟩
      have hsplit : (c + 1) + ((d + 1) + 1) = (c + 2) + (d + 1) := by omega
      have hple : c + 1 ≤ (c + 2) + (d + 1) := by omega
      have hLnn : 0 ≤ (loBlock (c + 2) (d + 1) A).det := by
        rw [det_loBlock]
        exact leadMinor_nonneg hA _ _
      have hHnn : 0 ≤ (hiBlock (c + 2) (d + 1) A).det :=
        (hA.submatrix (strictMono_natAdd (c + 2) (d + 1))).det_nonneg
      rcases eq_or_ne (leadMinor A (c + 1) hple) 0 with hz | hp
      · rw [det_eq_zero_of_leadMinor_eq_zero c hple A hA hz]
        exact mul_nonneg hLnn hHnn
      · have hp0 : 0 < leadMinor A (c + 1) hple :=
          lt_of_le_of_ne (leadMinor_nonneg hA _ _) (Ne.symm hp)
        set A₁ := EdreiRecon.recast hsplit A with hA₁def
        have hA₁ : TotNonneg A₁ := hA.recast hsplit
        have hpdef : (loBlock (c + 1) ((d + 1) + 1) A₁).det = leadMinor A (c + 1) hple :=
          det_loBlock_recast hsplit A hple
        have hunit : IsUnit (loBlock (c + 1) ((d + 1) + 1) A₁).det := by
          rw [hpdef]
          exact isUnit_iff_ne_zero.mpr hp
        letI : Invertible (loBlock (c + 1) ((d + 1) + 1) A₁) :=
          Matrix.invertibleOfIsUnitDet _ hunit
        have hs2 : 1 + (d + 1) = (d + 1) + 1 := by omega
        have hBT : TotNonneg (borderMatrix (c + 1) ((d + 1) + 1) A₁) :=
          totNonneg_borderMatrix A₁ hA₁
        have hD₁ : TotNonneg (EdreiRecon.recast hs2 (borderMatrix (c + 1) ((d + 1) + 1) A₁)) :=
          hBT.recast hs2
        have hdetD : (borderMatrix (c + 1) ((d + 1) + 1) A₁).det
            = leadMinor A (c + 1) hple ^ (d + 1) * A.det := by
          rw [det_borderMatrix A₁ (q := d + 1) rfl, hpdef, hA₁def, det_recast]
        have hcorner : borderMatrix (c + 1) ((d + 1) + 1) A₁ 0 0
            = (loBlock (c + 2) (d + 1) A).det := by
          rw [borderMatrix_apply_zero_zero A₁, hA₁def, leadMinor_recast hsplit A _ (by omega),
            det_loBlock]
        have hE : TotNonneg (A₁.submatrix (keepLo (c + 1) ((d + 1) + 1) Fin.succ)
            (keepLo (c + 1) ((d + 1) + 1) Fin.succ)) :=
          hA₁.submatrix (strictMono_keepLo Fin.strictMono_succ)
        have hdethi : ((borderMatrix (c + 1) ((d + 1) + 1) A₁).submatrix Fin.succ Fin.succ).det
            = leadMinor A (c + 1) hple ^ d
              * (A₁.submatrix (keepLo (c + 1) ((d + 1) + 1) Fin.succ)
                  (keepLo (c + 1) ((d + 1) + 1) Fin.succ)).det := by
          rw [borderMatrix, det_submatrix_borderedMinorMatrix _ _ _ _ Fin.succ Fin.succ
            (Fintype.card_fin (d + 1)), det_fromBlocks_border, hpdef]
        have hrecA : EdreiRecon.recast hsplit.symm A₁ = A := rfl
        have hihD := ih ((d + 1) + 1) (by omega) 1 (d + 1) hs2
          (EdreiRecon.recast hs2 (borderMatrix (c + 1) ((d + 1) + 1) A₁)) hD₁
        rw [det_recast, det_loBlock_one_recast, hiBlock_one_recast, hdetD, hcorner,
          hdethi] at hihD
        have hihE := ih ((c + 1) + (d + 1)) (by omega) (c + 1) (d + 1) rfl
          (A₁.submatrix (keepLo (c + 1) ((d + 1) + 1) Fin.succ)
            (keepLo (c + 1) ((d + 1) + 1) Fin.succ)) hE
        rw [loBlock_keepLo, hiBlock_keepLo (by omega : (c + 1) + 1 = c + 2) A₁ hsplit.symm,
          hrecA, hpdef] at hihE
        set p := leadMinor A (c + 1) hple with hpset
        set L := (loBlock (c + 2) (d + 1) A).det with hLset
        set H := (hiBlock (c + 2) (d + 1) A).det with hHset
        set e := (A₁.submatrix (keepLo (c + 1) ((d + 1) + 1) Fin.succ)
          (keepLo (c + 1) ((d + 1) + 1) Fin.succ)).det with heset
        have h2 : p ^ d * e ≤ p ^ d * (p * H) :=
          mul_le_mul_of_nonneg_left hihE (pow_nonneg hp0.le d)
        have h3 : L * (p ^ d * e) ≤ L * (p ^ d * (p * H)) :=
          mul_le_mul_of_nonneg_left h2 hLnn
        have hring : L * (p ^ d * (p * H)) = p ^ (d + 1) * (L * H) := by ring
        have h4 : p ^ (d + 1) * A.det ≤ p ^ (d + 1) * (L * H) := by linarith
        exact le_of_mul_le_mul_left h4 (pow_pos hp0 (d + 1))
    intro a b hab A hA
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [det_loBlock_zero_left, det_hiBlock_zero_left, one_mul]
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [det_hiBlock_zero, det_loBlock_add_zero, mul_one]
    rcases lt_or_ge a 2 with ha2 | ha2
    · have ha1 : a = 1 := by omega
      subst ha1
      rcases lt_or_ge b 2 with hb2 | hb2
      · have hb1 : b = 1 := by omega
        subst hb1
        have hnat : (Fin.natAdd 1 (0 : Fin 1) : Fin (1 + 1)) = 1 := by decide
        have hL : (loBlock 1 1 A).det = A 0 0 := by rw [Matrix.det_fin_one]; rfl
        have hH : (hiBlock 1 1 A).det = A 1 1 := by
          rw [Matrix.det_fin_one]
          change A (Fin.natAdd 1 0) (Fin.natAdd 1 0) = A 1 1
          rw [hnat]
        rw [hL, hH, Matrix.det_fin_two]
        have := mul_nonneg (hA.entry_nonneg 0 1) (hA.entry_nonneg 1 0)
        linarith
      · obtain ⟨d, rfl⟩ : ∃ d, b = d + 2 := ⟨b - 2, by omega⟩
        have hrev := core d 1 (by omega) (by omega) (revMat 1 (d + 2) A) (totNonneg_revMat hA)
        rw [det_revMat, det_loBlock_revMat, det_hiBlock_revMat] at hrev
        rw [mul_comm]
        exact hrev
    · obtain ⟨c, rfl⟩ : ∃ c, a = c + 2 := ⟨a - 2, by omega⟩
      exact core c b hb hab A hA


/-! ### Contiguous principal minors -/

/-- The contiguous selection of `r` indices starting at `s`. -/
def contigEmb {n : ℕ} (s r : ℕ) (h : s + r ≤ n) : Fin r → Fin n :=
  fun i => Fin.castLE h (Fin.natAdd s i)

theorem strictMono_contigEmb {n : ℕ} (s r : ℕ) (h : s + r ≤ n) :
    StrictMono (contigEmb (n := n) s r h) :=
  (strictMono_castLE h).comp (strictMono_natAdd s r)

theorem contigEmb_val {n : ℕ} (s r : ℕ) (h : s + r ≤ n) (i : Fin r) :
    (contigEmb (n := n) s r h i : ℕ) = s + (i : ℕ) := rfl

/-- **Every contiguous principal minor of a nonsingular totally nonnegative matrix is
positive.**  Fischer's inequality at the split before the block makes the trailing block
nonsingular, and a second application at the split after it makes the block itself nonsingular;
total nonnegativity supplies the other sign in each case. -/
theorem det_contig_pos {n : ℕ} {A : Matrix (Fin n) (Fin n) R} (hA : TotNonneg A)
    (hdet : A.det ≠ 0) (s r : ℕ) (h : s + r ≤ n) :
    0 < (A.submatrix (contigEmb s r h) (contigEmb s r h)).det := by
  have hdpos : 0 < A.det := lt_of_le_of_ne hA.det_nonneg (Ne.symm hdet)
  have hsn : s + (n - s) = n := by omega
  have hA' : TotNonneg (EdreiRecon.recast hsn A) := hA.recast hsn
  have hF := det_le_loBlock_mul_hiBlock n s (n - s) hsn _ hA'
  rw [det_recast] at hF
  have hlo : 0 ≤ (loBlock s (n - s) (EdreiRecon.recast hsn A)).det :=
    (hA'.submatrix (Fin.strictMono_castAdd (n := s) (n - s))).det_nonneg
  have hhi : 0 ≤ (hiBlock s (n - s) (EdreiRecon.recast hsn A)).det :=
    (hA'.submatrix (strictMono_natAdd s (n - s))).det_nonneg
  have hTpos : 0 < (hiBlock s (n - s) (EdreiRecon.recast hsn A)).det := by
    rcases hhi.lt_or_eq with hlt | heq
    · exact hlt
    · rw [← heq, mul_zero] at hF
      exact absurd hF (not_le.mpr hdpos)
  have hT : TotNonneg (hiBlock s (n - s) (EdreiRecon.recast hsn A)) :=
    hA'.submatrix (strictMono_natAdd s (n - s))
  have hsr : r + (n - s - r) = n - s := by omega
  have hT' : TotNonneg (EdreiRecon.recast hsr (hiBlock s (n - s) (EdreiRecon.recast hsn A))) :=
    hT.recast hsr
  have hF2 := det_le_loBlock_mul_hiBlock (n - s) r (n - s - r) hsr _ hT'
  rw [det_recast] at hF2
  have hlo2 : 0 ≤ (loBlock r (n - s - r)
      (EdreiRecon.recast hsr (hiBlock s (n - s) (EdreiRecon.recast hsn A)))).det :=
    (hT'.submatrix (Fin.strictMono_castAdd (n := r) (n - s - r))).det_nonneg
  have hhi2 : 0 ≤ (hiBlock r (n - s - r)
      (EdreiRecon.recast hsr (hiBlock s (n - s) (EdreiRecon.recast hsn A)))).det :=
    (hT'.submatrix (strictMono_natAdd r (n - s - r))).det_nonneg
  have hblock : loBlock r (n - s - r)
      (EdreiRecon.recast hsr (hiBlock s (n - s) (EdreiRecon.recast hsn A)))
        = A.submatrix (contigEmb s r h) (contigEmb s r h) := by
    have hidx : ∀ x : Fin r, Fin.cast hsn (Fin.natAdd s (Fin.cast hsr (Fin.castAdd (n - s - r) x)))
        = contigEmb (n := n) s r h x := by
      intro x
      apply Fin.ext
      rw [Fin.val_cast, Fin.val_natAdd, Fin.val_cast, Fin.val_castAdd, contigEmb_val]
    funext x y
    change A (Fin.cast hsn (Fin.natAdd s (Fin.cast hsr (Fin.castAdd (n - s - r) x))))
        (Fin.cast hsn (Fin.natAdd s (Fin.cast hsr (Fin.castAdd (n - s - r) y))))
      = A (contigEmb s r h x) (contigEmb s r h y)
    rw [hidx, hidx]
  rw [← hblock]
  rcases hlo2.lt_or_eq with hlt | heq
  · exact hlt
  · rw [← heq, zero_mul] at hF2
    exact absurd hF2 (not_le.mpr hTpos)

end OrderedField

end EdreiRecon
