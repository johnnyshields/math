/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/NERank.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Operators.Projection
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# The northeast rank test

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`lem:register`, "the northeast rank test"): the upper triangle of a weak padded inverse `L`
determines both neutral lists even after multiplication on either side by unknown invertible
lower triangular matrices, since these multipliers preserve the ranks of northeast rectangles.

`rank_ne_mul`: for lower triangular `S`, `T` with nonzero diagonals, the northeast rectangle
`{rows ≤ i} × {cols ≥ i}` (or `rows < i`) of `S L T` has the rank of that of `L`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

theorem sum_subtype_of_zero {M : Type*} [AddCommMonoid M] (P : Fin n → Prop) [DecidablePred P]
    (F : Fin n → M) (h : ∀ d, ¬ P d → F d = 0) :
    ∑ d, F d = ∑ d : {d // P d}, F d := by
  rw [← Finset.sum_subtype (Finset.univ.filter P) (fun x => by simp) F, Finset.sum_filter_of_ne]
  intro d _ hd
  by_contra hP
  exact hd (h d hP)

/-- The submatrix of a product restricted to a lower set of rows and an upper set of columns is the
product of the restrictions, when both outer factors are lower triangular. -/
theorem submatrix_mul3 (S L T : Matrix (Fin n) (Fin n) K) (P Q : Fin n → Prop)
    [DecidablePred P] [DecidablePred Q]
    (hS : ∀ a c, P a → S a c ≠ 0 → P c) (hT : ∀ d b, Q b → T d b ≠ 0 → Q d) :
    (S * L * T).submatrix (Subtype.val : {a // P a} → Fin n) (Subtype.val : {b // Q b} → Fin n) =
      S.submatrix (Subtype.val : {a // P a} → Fin n) (Subtype.val : {a // P a} → Fin n) *
        L.submatrix (Subtype.val : {a // P a} → Fin n) (Subtype.val : {b // Q b} → Fin n) *
        T.submatrix (Subtype.val : {b // Q b} → Fin n) (Subtype.val : {b // Q b} → Fin n) := by
  ext a b
  simp only [submatrix_apply, Matrix.mul_apply]
  have h1 : ∀ d : Fin n, (∑ c, S a c * L c d) = ∑ c : {c // P c}, S a c * L c d := fun d =>
    sum_subtype_of_zero P (fun c => S a c * L c d) (fun c hc => by
      by_cases hs : S a c = 0
      · rw [hs, zero_mul]
      · exact absurd (hS a c a.2 hs) hc)
  simp_rw [h1]
  rw [sum_subtype_of_zero Q (fun d => (∑ c : {c // P c}, S a c * L c d) * T d b) (fun d hd => by
    by_cases ht : T d b = 0
    · rw [ht, mul_zero]
    · exact absurd (hT d b b.2 ht) hd)]

/-- Lower triangular with nonzero diagonal. -/
def LowerUnit (S : Matrix (Fin n) (Fin n) K) : Prop :=
  (∀ a c, a < c → S a c = 0) ∧ ∀ a, S a a ≠ 0

theorem LowerUnit.det_submatrix_ne {S : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S)
    (P : Fin n → Prop) [DecidablePred P] :
    (S.submatrix (Subtype.val : {a // P a} → Fin n)
      (Subtype.val : {a // P a} → Fin n)).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_ne_zero_iff.mpr fun a _ => hS.2 _
  · intro a c hac
    exact hS.1 _ _ hac

/-- **Lower triangular units preserve the ranks of northeast rectangles.** -/
theorem rank_ne_mul {S L T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T)
    (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ a c, P a → c ≤ a → P c) (hQ : ∀ b d, Q b → b ≤ d → Q d) :
    ((S * L * T).submatrix (Subtype.val : {a // P a} → Fin n)
      (Subtype.val : {b // Q b} → Fin n)).rank =
      (L.submatrix (Subtype.val : {a // P a} → Fin n) (Subtype.val : {b // Q b} → Fin n)).rank := by
  rw [submatrix_mul3 S L T P Q (fun a c ha hne => hP a c ha (by
      by_contra h; exact hne (hS.1 a c (not_le.mp h))))
    (fun d b hb hne => hQ b d hb (by
      by_contra h; exact hne (hT.1 d b (not_le.mp h))))]
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr (hT.det_submatrix_ne Q)),
    Matrix.rank_mul_eq_right_of_isUnit_det _ _ (isUnit_iff_ne_zero.mpr (hS.det_submatrix_ne P))]

section Detect

open SkewRestorationClock.Operators

/-- The northeast rectangle `{rows ≤ i} × {cols ≥ i}`. -/
def neLE (L : Matrix (Fin n) (Fin n) K) (i : Fin n) : Matrix {a // a ≤ i} {b // i ≤ b} K :=
  L.submatrix Subtype.val Subtype.val

/-- The northeast rectangle `{rows < i} × {cols ≥ i}`. -/
def neLT (L : Matrix (Fin n) (Fin n) K) (i : Fin n) : Matrix {a // a < i} {b // i ≤ b} K :=
  L.submatrix Subtype.val Subtype.val

theorem rank_neLT_le (L : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLT L i).rank ≤ (neLE L i).rank := by
  have : neLT L i = (neLE L i).submatrix
      (fun a : {a // a < i} => (⟨a.1, a.2.le⟩ : {a // a ≤ i})) id := by
    ext a b; rfl
  rw [this]
  exact Matrix.rank_submatrix_le _ _ _

/-- **A selected seat raises the rank.**  For a padded inverse `L` of a lower triangular `M`,
adjoining row `i` to the rows `< i` on the columns `≥ i` raises the rank if `i` is a selected
column, and leaves it unchanged otherwise. -/
theorem rank_neLE_eq_of_notMem {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) {i : Fin n} (hi : i ∉ C) :
    (neLE L i).rank = (neLT L i).rank := by
  refine le_antisymm ?_ (rank_neLT_le L i)
  let X : Matrix {a // a ≤ i} {a // a < i} K := Matrix.of fun a c => if a.1 = c.1 then 1 else 0
  have : neLE L i = X * neLT L i := by
    ext a b
    simp only [neLE, neLT, submatrix_apply, X, Matrix.mul_apply, Matrix.of_apply]
    by_cases hai : a.1 = i
    · rw [h.row_eq_zero a.1 (by rw [hai]; exact hi) b.1]
      refine (Finset.sum_eq_zero fun c _ => ?_).symm
      have : a.1 ≠ c.1 := by rw [hai]; exact c.2.ne'
      simp [this]
    · have hlt : a.1 < i := lt_of_le_of_ne a.2 hai
      rw [Finset.sum_eq_single ⟨a.1, hlt⟩]
      · simp
      · intro c _ hc
        have : a.1 ≠ c.1 := fun h' => hc (Subtype.ext h'.symm)
        simp [this]
      · intro h'; exact absurd (Finset.mem_univ _) h'
  rw [this]
  exact Matrix.rank_mul_le_right _ _

theorem neLE_mulVec {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (hM : ∀ j c : Fin n, j < c → M j c = 0) {i : Fin n}
    (hi : i ∈ C) (a : {a // a ≤ i}) :
    (neLE L i *ᵥ fun b : {b // i ≤ b} => M b.1 i) a = if a.1 = i then 1 else 0 := by
  have h1 : (neLE L i *ᵥ fun b : {b // i ≤ b} => M b.1 i) a = (L * M) a.1 i := by
    simp only [Matrix.mulVec, dotProduct, neLE, submatrix_apply, Matrix.mul_apply]
    exact (sum_subtype_of_zero (fun j : Fin n => i ≤ j) (fun j => L a.1 j * M j i) (fun j hj => by
      rw [hM j i (not_le.mp hj), mul_zero])).symm
  rw [h1, h.mul_apply_left]
  by_cases hac : a.1 ∈ C
  · rw [h.left a.1 hac i hi]
  · have hne : a.1 ≠ i := by intro h'; apply hac; rw [h']; exact hi
    simp [h.row_eq_zero a.1 hac, hne]

theorem rank_neLT_lt_of_mem {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (hM : ∀ j c : Fin n, j < c → M j c = 0) {i : Fin n}
    (hi : i ∈ C) : (neLT L i).rank < (neLE L i).rank := by
  let v : {b // i ≤ b} → K := fun b => M b.1 i
  let f : ({b // i ≤ b} → K) →ₗ[K] K :=
    { toFun := fun w => w ⬝ᵥ v
      map_add' := fun x y => add_dotProduct x y v
      map_smul' := fun c x => smul_dotProduct c x v }
  have hLE : ∀ a : {a // a ≤ i}, f (neLE L i a) = if a.1 = i then 1 else 0 := fun a =>
    neLE_mulVec h hM hi a
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row]
  apply Submodule.finrank_lt_finrank_of_lt
  rw [SetLike.lt_iff_le_and_exists]
  refine ⟨Submodule.span_mono ?_,
    ⟨neLE L i ⟨i, le_rfl⟩, Submodule.subset_span ⟨⟨i, le_rfl⟩, rfl⟩, ?_⟩⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨⟨c.1, c.2.le⟩, rfl⟩
  · intro hmem
    have hker : Submodule.span K (Set.range (neLT L i).row) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨c, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      have := hLE ⟨c.1, c.2.le⟩
      have e : (neLT L i).row c = neLE L i ⟨c.1, c.2.le⟩ := rfl
      rw [e]
      simpa [c.2.ne] using this
    have := hker hmem
    rw [LinearMap.mem_ker, hLE ⟨i, le_rfl⟩] at this
    simp at this

/-- **The northeast rank test (selected columns).**  For a padded inverse `L` of a lower triangular
`M`, and unknown lower triangular units `S`, `T`, the selected column `i ∈ C` is exactly where
adjoining row `i` to the rows `< i` raises the rank of the northeast rectangle of `S L T` on the
columns `≥ i`. -/
theorem mem_iff_rank_ne {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (hM : ∀ j c : Fin n, j < c → M j c = 0)
    {S T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T) (i : Fin n) :
    i ∈ C ↔ (neLT (S * L * T) i).rank < (neLE (S * L * T) i).rank := by
  have e1 : (neLE (S * L * T) i).rank = (neLE L i).rank :=
    rank_ne_mul hS hT (fun a => a ≤ i) (fun b => i ≤ b) (fun a c ha hca => hca.trans ha)
      (fun b d hb hbd => hb.trans hbd)
  have e2 : (neLT (S * L * T) i).rank = (neLT L i).rank :=
    rank_ne_mul hS hT (fun a => a < i) (fun b => i ≤ b) (fun a c ha hca => lt_of_le_of_lt hca ha)
      (fun b d hb hbd => hb.trans hbd)
  rw [e1, e2]
  constructor
  · exact rank_neLT_lt_of_mem h hM
  · intro hlt
    by_contra hi
    have := rank_neLE_eq_of_notMem h hi
    omega

/-- The northeast rectangle `{rows ≤ i} × {cols > i}`. -/
def neLEgt (L : Matrix (Fin n) (Fin n) K) (i : Fin n) : Matrix {a // a ≤ i} {b // i < b} K :=
  L.submatrix Subtype.val Subtype.val

theorem antiT_isLowerUnit {S : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) :
    LowerUnit (antiT S) := by
  refine ⟨fun a c hac => ?_, fun a => ?_⟩
  · rw [antiT_apply]
    exact hS.1 _ _ (by simpa using hac)
  · rw [antiT_apply]
    simpa using hS.2 (Fin.rev a)

theorem rank_neLE_antiT (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLE (antiT X) (Fin.rev i)).rank = (neLE X i).rank := by
  let e1 : {a // a ≤ Fin.rev i} ≃ {b // i ≤ b} :=
    Equiv.subtypeEquiv Fin.revPerm (fun a => by simp [Fin.le_rev_iff])
  let e2 : {b // Fin.rev i ≤ b} ≃ {a // a ≤ i} :=
    Equiv.subtypeEquiv Fin.revPerm (fun a => by simp [Fin.rev_le_iff])
  have : neLE (antiT X) (Fin.rev i) = ((neLE X i)ᵀ).submatrix e1 e2 := by
    ext a b; rfl
  rw [this, Matrix.rank_submatrix _ e1 e2, Matrix.rank_transpose]

theorem rank_neLT_antiT (X : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    (neLT (antiT X) (Fin.rev i)).rank = (neLEgt X i).rank := by
  let e1 : {a // a < Fin.rev i} ≃ {b // i < b} :=
    Equiv.subtypeEquiv Fin.revPerm (fun a => by simp [Fin.lt_rev_iff])
  let e2 : {b // Fin.rev i ≤ b} ≃ {a // a ≤ i} :=
    Equiv.subtypeEquiv Fin.revPerm (fun a => by simp [Fin.rev_le_iff])
  have : neLT (antiT X) (Fin.rev i) = ((neLEgt X i)ᵀ).submatrix e1 e2 := by
    ext a b; rfl
  rw [this, Matrix.rank_submatrix _ e1 e2, Matrix.rank_transpose]

/-- **The northeast rank test (selected rows).**  The dual of `mem_iff_rank_ne`: `i ∈ I` exactly
when adjoining column `i` to the columns `> i` raises the rank of the northeast rectangle of
`S L T` on the rows `≤ i`. -/
theorem mem_I_iff_rank_ne {M L : Matrix (Fin n) (Fin n) K} {C I : Finset (Fin n)}
    (h : IsPaddedInverse M L C I) (hM : ∀ j c : Fin n, j < c → M j c = 0)
    {S T : Matrix (Fin n) (Fin n) K} (hS : LowerUnit S) (hT : LowerUnit T) (i : Fin n) :
    i ∈ I ↔ (neLEgt (S * L * T) i).rank < (neLE (S * L * T) i).rank := by
  have h' := h.antiT
  have hM' : ∀ j c : Fin n, j < c → antiT M j c = 0 := fun j c hjc => by
    rw [antiT_apply]; exact hM _ _ (by simpa using hjc)
  have key := mem_iff_rank_ne h' hM' (antiT_isLowerUnit hT) (antiT_isLowerUnit hS) (Fin.rev i)
  have e : antiT T * antiT L * antiT S = antiT (S * L * T) := by
    rw [antiT_mul, antiT_mul, Matrix.mul_assoc]
  rw [e, rank_neLT_antiT, rank_neLE_antiT] at key
  rw [← key]
  simp

end Detect

end SkewRestorationClock.Domino
