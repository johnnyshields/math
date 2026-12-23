import Mathlib.Tactic.LinearCombination
import EdreiRecon.Core
import EdreiRecon.Condensation
import EdreiRecon.TotalPositivity
import Shields.Order.Monotone.Fin
import Shields.LinearAlgebra.Matrix.Determinant.SnocBorder

/-!
# The triangular criterion for initial-block minors

Formalizes `shields-2026-zero-reconstruction-edrei.tex`, App. A
(`app:spectral-tests`, `prop:app-strict-rectangles`).

The proposition says that positivity of the rectangles forces positivity of every
Jacobi--Trudi determinant.  Its engine is a three-term identity among minors of a
lower-triangular matrix with unit diagonal: writing `[S]` for the minor on rows
`S` against an initial column block, and `[S⟩` for the minor on rows `S` against
the block shifted up by one, for rows `r 0 < ⋯ < r (m+1)` and an interior index,

    [R ∖ rₗ] [R ∖ r₀ ∖ rₘ₊₁⟩ = [R ∖ r₀] [R ∖ rₗ ∖ rₘ₊₁⟩ + [R ∖ rₘ₊₁] [R ∖ r₀ ∖ rₗ⟩.

Every factor is a minor against an initial or once-shifted block, so the
induction it drives never leaves that family, and the two minors of full size on
the right have strictly smaller dispersion than the target.

The identity is Desnanot--Jacobi applied to the matrix on rows `R` and columns
`0, …, m, r (m+1)`.  That last column, restricted to `R`, is the last standard
basis vector: it collapses three of the six terms to minors one size down, and
makes the fourth vanish.

The two index lemmas the dispersion induction runs on -- that a monotone family
with a gap is a longer one with an interior entry deleted, and that a family with
no gap is consecutive -- are `Shields.Order.Monotone.Fin`; the two reindexings and
the border collapse the identity is assembled from are
`Shields.LinearAlgebra.Matrix.Determinant.SnocBorder`.  Both are re-exported below.

Sorry-free.
-/

namespace EdreiRecon

open Matrix

variable {R : Type*} [CommRing R]

export Shields (val_le_of_strictMono exists_insert_of_gap eq_consecutive_of_no_gap
  snoc_succAbove_eq_comp det_submatrix_snoc_succAbove det_submatrix_border)

/-- The minor of `A` on rows `ρ` and the initial column block `0, …, n-1`. -/
def blockMinor (A : Matrix ℕ ℕ R) {n : ℕ} (ρ : Fin n → ℕ) : R :=
  (A.submatrix ρ fun b : Fin n => (b : ℕ)).det

/-- The minor of `A` on rows `ρ` and the once-shifted column block `1, …, n`. -/
def shiftMinor (A : Matrix ℕ ℕ R) {n : ℕ} (ρ : Fin n → ℕ) : R :=
  (A.submatrix ρ fun b : Fin n => (b : ℕ) + 1).det


/-! ### The three-term identity -/

/-- **The identity the triangular criterion runs on.**  For a lower-triangular
matrix with unit diagonal and rows `r 0 < ⋯ < r (m+1)`, the minor that deletes an
interior row is determined by those that delete the first and the last row. -/
theorem blockMinor_three_term {A : Matrix ℕ ℕ R}
    (hlow : ∀ i j : ℕ, i < j → A i j = 0) (hdiag : ∀ i : ℕ, A i i = 1)
    {m : ℕ} (r : Fin (m + 2) → ℕ) (hr : StrictMono r) (l : Fin m) :
    blockMinor A (r ∘ (l.castSucc.succ).succAbove)
        * shiftMinor A ((r ∘ Fin.succ) ∘ Fin.castSucc)
      = blockMinor A (r ∘ Fin.succ)
          * shiftMinor A ((r ∘ (l.castSucc.succ).succAbove) ∘ Fin.castSucc)
        + blockMinor A (r ∘ Fin.castSucc)
            * shiftMinor A ((r ∘ (l.castSucc.succ).succAbove) ∘ Fin.succ) := by
  have hcl : ∀ {k : ℕ} (j : Fin k), j.castSucc < Fin.last k := by
    intro k j
    rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact j.isLt
  have hlt : l.castSucc < Fin.last m := hcl l
  have hsA_last : (l.castSucc.succ).succAbove (Fin.last m) = Fin.last (m + 1) := by
    rw [Fin.succAbove_succ_of_lt _ _ hlt]; rfl
  -- Desnanot--Jacobi on the matrix with rows `r` and columns `0, …, m, r (m+1)`
  have hDJ := desnanot_jacobi (A.submatrix
    (Fin.snoc (r ∘ (l.castSucc.succ).succAbove) (r (l.castSucc.succ)))
    (Fin.snoc (fun b : Fin (m + 1) => (b : ℕ)) (r (Fin.last (m + 1)))))
  simp only [Matrix.submatrix_submatrix] at hDJ
  -- the row and column maps of the four terms and the interior block
  have hσc : (Fin.snoc (fun b : Fin (m + 1) => (b : ℕ)) (r (Fin.last (m + 1)))
      : Fin (m + 2) → ℕ) ∘ Fin.castSucc = fun b : Fin (m + 1) => (b : ℕ) := by
    funext b; simp only [Function.comp_apply, Fin.snoc_castSucc]
  have hσs : (Fin.snoc (fun b : Fin (m + 1) => (b : ℕ)) (r (Fin.last (m + 1)))
      : Fin (m + 2) → ℕ) ∘ Fin.succ
      = Fin.snoc (fun b : Fin m => (b : ℕ) + 1) (r (Fin.last (m + 1))) := by
    funext b
    induction b using Fin.lastCases with
    | last =>
        have h1 : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp only [Function.comp_apply, h1, Fin.snoc_last]
    | cast j =>
        have h1 : (j.castSucc : Fin (m + 1)).succ = (j.succ : Fin (m + 1)).castSucc :=
          (Fin.succ_castSucc j).symm
        simp only [Function.comp_apply, h1, Fin.snoc_castSucc, Fin.val_succ]
  have hσi : (Fin.snoc (fun b : Fin (m + 1) => (b : ℕ)) (r (Fin.last (m + 1)))
      : Fin (m + 2) → ℕ) ∘ (fun i : Fin m => i.castSucc.succ)
      = fun i : Fin m => (i : ℕ) + 1 := by
    funext j
    have h1 : (j.castSucc : Fin (m + 1)).succ = (j.succ : Fin (m + 1)).castSucc :=
      (Fin.succ_castSucc j).symm
    simp only [Function.comp_apply, h1, Fin.snoc_castSucc, Fin.val_succ]
  have hρc : (Fin.snoc (r ∘ (l.castSucc.succ).succAbove) (r (l.castSucc.succ))
      : Fin (m + 2) → ℕ) ∘ Fin.castSucc = r ∘ (l.castSucc.succ).succAbove := by
    funext b; simp only [Function.comp_apply, Fin.snoc_castSucc]
  have hρs : (Fin.snoc (r ∘ (l.castSucc.succ).succAbove) (r (l.castSucc.succ))
      : Fin (m + 2) → ℕ) ∘ Fin.succ
      = Fin.snoc ((r ∘ Fin.succ) ∘ (l.castSucc).succAbove) ((r ∘ Fin.succ) l.castSucc) := by
    funext b
    induction b using Fin.lastCases with
    | last =>
        have h1 : (Fin.last m).succ = Fin.last (m + 1) := rfl
        simp only [Function.comp_apply, h1, Fin.snoc_last]
    | cast j =>
        have h1 : (j.castSucc : Fin (m + 1)).succ = (j.succ : Fin (m + 1)).castSucc :=
          (Fin.succ_castSucc j).symm
        simp only [Function.comp_apply, h1, Fin.snoc_castSucc, Fin.succ_succAbove_succ]
  have hρi : (Fin.snoc (r ∘ (l.castSucc.succ).succAbove) (r (l.castSucc.succ))
      : Fin (m + 2) → ℕ) ∘ (fun i : Fin m => i.castSucc.succ)
      = (r ∘ (l.castSucc.succ).succAbove) ∘ Fin.succ := by
    funext j
    have h1 : (j.castSucc : Fin (m + 1)).succ = (j.succ : Fin (m + 1)).castSucc :=
      (Fin.succ_castSucc j).symm
    simp only [Function.comp_apply, h1, Fin.snoc_castSucc]
  rw [hρc, hσc, hρs, hσs, hρi, hσi] at hDJ
  -- the two rows-out-of-order terms, and the three border collapses
  rw [det_submatrix_snoc_succAbove A r _ (l.castSucc.succ),
    det_submatrix_snoc_succAbove A (r ∘ Fin.succ) _ l.castSucc,
    det_submatrix_snoc_succAbove A (r ∘ Fin.succ) _ l.castSucc] at hDJ
  rw [det_submatrix_border hlow hdiag r rfl (fun j => hr (hcl j)),
    det_submatrix_border hlow hdiag (r ∘ Fin.succ)
      (show (r ∘ Fin.succ) (Fin.last m) = r (Fin.last (m + 1)) from rfl)
      (fun j => hr (by
        rw [Fin.lt_def, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
        exact Nat.succ_lt_succ j.isLt)),
    det_submatrix_border hlow hdiag (r ∘ (l.castSucc.succ).succAbove)
      (by rw [Function.comp_apply, hsA_last])
      (fun j => hr (by
        rw [← hsA_last]
        exact Fin.succAbove_lt_succAbove_iff.mpr (hcl j)))] at hDJ
  -- the signs on the two sides agree
  have hexp : ((l.castSucc.succ : Fin (m + 2)) : ℕ) + (m + 1)
      = ((l.castSucc : Fin (m + 1)) : ℕ) + m + 2 := by
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  rw [hexp, pow_add] at hDJ
  have hsq : ((-1 : R)) ^ (2 : ℕ) = 1 := by norm_num
  rw [hsq, mul_one] at hDJ
  have hXX : ((-1 : R) ^ (((l.castSucc : Fin (m + 1)) : ℕ) + m))
      * ((-1 : R) ^ (((l.castSucc : Fin (m + 1)) : ℕ) + m)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have key := congrArg (fun z : R =>
    ((-1 : R) ^ (((l.castSucc : Fin (m + 1)) : ℕ) + m)) * z) hDJ
  simp only [mul_sub, ← mul_assoc, hXX, one_mul] at key
  unfold blockMinor shiftMinor
  linear_combination -key


/-! ### Positivity -/

section Positivity

variable [LinearOrder R] [IsStrictOrderedRing R]

/-- The step the identity buys: the interior deletion is positive once the two
extreme deletions are, the two shifted minors flanking them are, and the third
is merely nonnegative. -/
theorem blockMinor_pos_of_three_term {A : Matrix ℕ ℕ R}
    (hlow : ∀ i j : ℕ, i < j → A i j = 0) (hdiag : ∀ i : ℕ, A i i = 1)
    {m : ℕ} (r : Fin (m + 2) → ℕ) (hr : StrictMono r) (l : Fin m)
    (hS₁ : 0 < shiftMinor A ((r ∘ Fin.succ) ∘ Fin.castSucc))
    (hS₂ : 0 ≤ shiftMinor A ((r ∘ (l.castSucc.succ).succAbove) ∘ Fin.castSucc))
    (hS₃ : 0 < shiftMinor A ((r ∘ (l.castSucc.succ).succAbove) ∘ Fin.succ))
    (hDf : 0 < blockMinor A (r ∘ Fin.succ))
    (hDl : 0 < blockMinor A (r ∘ Fin.castSucc)) :
    0 < blockMinor A (r ∘ (l.castSucc.succ).succAbove) := by
  have hid := blockMinor_three_term hlow hdiag r hr l
  have hrhs : 0 < blockMinor A (r ∘ Fin.succ)
        * shiftMinor A ((r ∘ (l.castSucc.succ).succAbove) ∘ Fin.castSucc)
      + blockMinor A (r ∘ Fin.castSucc)
        * shiftMinor A ((r ∘ (l.castSucc.succ).succAbove) ∘ Fin.succ) :=
    add_pos_of_nonneg_of_pos (mul_nonneg hDf.le hS₂) (mul_pos hDl hS₃)
  rw [← hid] at hrhs
  by_contra hcon
  rw [not_lt] at hcon
  nlinarith [hrhs, hS₁, hcon]

end Positivity


/-! ### The criterion for a coefficient Toeplitz matrix -/

section Toeplitz

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem strictMono_sub_one {n : ℕ} {ν : Fin n → ℕ} (hν : StrictMono ν)
    (h1 : ∀ a, 1 ≤ ν a) : StrictMono fun a => ν a - 1 := by
  intro a b hab
  change ν a - 1 < ν b - 1
  have h2 := hν hab
  have h3 := h1 a
  have h4 := h1 b
  omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Shifting the column block up by one is shifting the rows down by one. -/
theorem shiftMinor_toeplitz {d : ℤ → R} {n : ℕ} (ν : Fin n → ℕ) (hν : ∀ a, 1 ≤ ν a) :
    shiftMinor (toeplitzMat d) ν = blockMinor (toeplitzMat d) fun a => ν a - 1 := by
  unfold shiftMinor blockMinor
  congr 1
  funext a b
  simp only [Matrix.submatrix_apply, toeplitzMat_apply]
  congr 1
  have := hν a
  omega

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- A row of index zero is a zero row against the shifted block. -/
theorem shiftMinor_eq_zero {d : ℤ → R} (hd : IsCoeffSeq d) {n : ℕ} (ν : Fin n → ℕ)
    (a : Fin n) (ha : ν a = 0) : shiftMinor (toeplitzMat d) ν = 0 := by
  unfold shiftMinor
  refine Matrix.det_eq_zero_of_row_eq_zero a ?_
  intro b
  simp only [Matrix.submatrix_apply, toeplitzMat_apply, ha]
  exact hd.neg _ (by omega)

/-- **`prop:app-strict-rectangles`, graded by size.**  If every rectangle of a
coefficient sequence with at most `N` rows is positive, every minor of
`T = [d_{i-j}]` of size at most `N`, on an initial column block and strictly
increasing rows, is positive.

The bound threads through because the induction never widens: the outer step
descends from size `m+1` to `m`, the inner step holds the size fixed and reduces
the dispersion of the row set, and the only rectangle consumed at size `m+1` is
the one whose rows are already consecutive.  The offset of that rectangle is
unbounded, which is what makes the graded form usable on a sequence whose
rectangles are positive up to a row bound and vanish past it. -/
theorem blockMinor_pos_of_rectangles_upTo {d : ℤ → R} (hd : IsCoeffSeq d) {N : ℕ}
    (hrect : ∀ k i : ℕ, k ≤ N → 0 < toeplitzMinor d k (i : ℤ)) :
    ∀ (n : ℕ), n ≤ N → ∀ ρ : Fin n → ℕ, StrictMono ρ →
      0 < blockMinor (toeplitzMat d) ρ := by
  have hlow : ∀ i j : ℕ, i < j → toeplitzMat d i j = 0 :=
    fun i j h => toeplitzMat_lowerTriangular hd i j h
  have hdiag : ∀ i : ℕ, toeplitzMat d i i = 1 := by
    intro i
    simp only [toeplitzMat_apply, sub_self, hd.zero]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
    match n with
    | 0 =>
        intro _ ρ _
        rw [blockMinor, Matrix.det_isEmpty]
        exact zero_lt_one
    | (m + 1) =>
      intro hN
      have inner : ∀ S : ℕ, ∀ ρ : Fin (m + 1) → ℕ, StrictMono ρ →
          ρ (Fin.last m) - ρ 0 ≤ S → 0 < blockMinor (toeplitzMat d) ρ := by
        intro S
        induction S using Nat.strong_induction_on with
        | _ S ihS =>
          intro ρ hρ hS
          by_cases hgap : ∃ j : Fin m, ρ j.castSucc + 1 < ρ j.succ
          · obtain ⟨j, hj⟩ := hgap
            obtain ⟨r, hrm, hrρ⟩ := exists_insert_of_gap ρ hρ j hj
            -- the inserted family, and where its two ends sit
            have hpos : ∀ x : Fin (m + 2), 0 < (x : ℕ) → 1 ≤ r x := by
              intro x hx
              have h0 : r 0 < r x := hrm (by rw [Fin.lt_def]; simpa using hx)
              omega
            have hsA0 : (j.castSucc.succ).succAbove 0 = 0 := by
              rw [Fin.succAbove_of_castSucc_lt]
              · rfl
              · rw [Fin.lt_def, Fin.val_succ]; simp
            have hsAlast : (j.castSucc.succ).succAbove (Fin.last m) = Fin.last (m + 1) := by
              rw [Fin.succAbove_succ_of_lt]
              · rfl
              · rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last]; exact j.isLt
            have hρ0 : ρ 0 = r 0 := by rw [← hrρ]; simp [hsA0]
            have hρlast : ρ (Fin.last m) = r (Fin.last (m + 1)) := by
              rw [← hrρ]; simp [hsAlast]
            -- the three shifted minors
            have hshift : ∀ ν : Fin m → ℕ, StrictMono ν → (∀ a, 1 ≤ ν a) →
                0 < shiftMinor (toeplitzMat d) ν := by
              intro ν hν h1
              rw [shiftMinor_toeplitz ν h1]
              exact ihn m (by omega) (by omega) _ (strictMono_sub_one hν h1)
            have hS₁ : 0 < shiftMinor (toeplitzMat d) ((r ∘ Fin.succ) ∘ Fin.castSucc) := by
              refine hshift _ (fun a b hab => hrm ?_) (fun a => hpos _ ?_)
              · rw [Fin.lt_def, Fin.val_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc]
                rw [Fin.lt_def] at hab; omega
              · rw [Fin.val_succ]; omega
            have hS₃ : 0 < shiftMinor (toeplitzMat d)
                ((r ∘ (j.castSucc.succ).succAbove) ∘ Fin.succ) := by
              refine hshift _ (fun a b hab => hrm ?_) (fun a => hpos _ ?_)
              · refine Fin.succAbove_lt_succAbove_iff.mpr ?_
                rw [Fin.lt_def, Fin.val_succ, Fin.val_succ]
                rw [Fin.lt_def] at hab; omega
              · simp
            have hS₂ : 0 ≤ shiftMinor (toeplitzMat d)
                ((r ∘ (j.castSucc.succ).succAbove) ∘ Fin.castSucc) := by
              by_cases h1 : ∀ a : Fin m,
                  1 ≤ ((r ∘ (j.castSucc.succ).succAbove) ∘ Fin.castSucc) a
              · refine le_of_lt (hshift _ (fun a b hab => hrm ?_) h1)
                refine Fin.succAbove_lt_succAbove_iff.mpr ?_
                rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]
                rw [Fin.lt_def] at hab; omega
              · rw [not_forall] at h1
                obtain ⟨a, ha⟩ := h1
                rw [shiftMinor_eq_zero hd _ a (by omega)]
            -- the two families of the same size, of smaller spread
            have hDf : 0 < blockMinor (toeplitzMat d) (r ∘ Fin.succ) := by
              refine ihS ((r ∘ Fin.succ) (Fin.last m) - (r ∘ Fin.succ) 0) ?_ _
                (fun a b hab => hrm (by
                  rw [Fin.lt_def, Fin.val_succ, Fin.val_succ]
                  rw [Fin.lt_def] at hab; omega)) le_rfl
              have h1 : r 0 < r 1 := hrm (by rw [Fin.lt_def]; simp)
              have h2 : r 1 ≤ r (Fin.last (m + 1)) := hrm.monotone (by
                rw [Fin.le_def, Fin.val_last]; simp)
              have h3 : (r ∘ Fin.succ) (Fin.last m) = r (Fin.last (m + 1)) := rfl
              have h4 : (r ∘ Fin.succ) (0 : Fin (m + 1)) = r 1 := rfl
              rw [h3, h4]
              rw [hρ0, hρlast] at hS
              omega
            have hDl : 0 < blockMinor (toeplitzMat d) (r ∘ Fin.castSucc) := by
              refine ihS ((r ∘ Fin.castSucc) (Fin.last m) - (r ∘ Fin.castSucc) 0) ?_ _
                (fun a b hab => hrm (by
                  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_castSucc]
                  rw [Fin.lt_def] at hab; omega)) le_rfl
              have h1 : r ((Fin.last m).castSucc) < r (Fin.last (m + 1)) := hrm (by
                rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last, Fin.val_last]; omega)
              have h2 : r 0 ≤ r ((Fin.last m).castSucc) := hrm.monotone (by
                rw [Fin.le_def, Fin.val_castSucc, Fin.val_last]; simp)
              have h3 : (r ∘ Fin.castSucc) (Fin.last m) = r ((Fin.last m).castSucc) := rfl
              have h4 : (r ∘ Fin.castSucc) (0 : Fin (m + 1)) = r 0 := rfl
              rw [h3, h4]
              rw [hρ0, hρlast] at hS
              omega
            rw [← hrρ]
            exact blockMinor_pos_of_three_term hlow hdiag r hrm j hS₁ hS₂ hS₃ hDf hDl
          · rw [not_exists] at hgap
            rw [eq_consecutive_of_no_gap ρ hρ (fun j => hgap j), blockMinor,
              ← toeplitzMinor_eq_det_submatrix]
            exact hrect _ _ hN
      exact fun ρ hρ => inner _ ρ hρ le_rfl

/-- **`prop:app-strict-rectangles`.**  If every rectangle of a coefficient
sequence is positive, every minor of `T = [d_{i-j}]` on an initial column block
and strictly increasing rows is positive. -/
theorem blockMinor_pos_of_rectangles {d : ℤ → R} (hd : IsCoeffSeq d)
    (hrect : ∀ k i : ℕ, 0 < toeplitzMinor d k (i : ℤ)) :
    ∀ (n : ℕ) (ρ : Fin n → ℕ), StrictMono ρ → 0 < blockMinor (toeplitzMat d) ρ :=
  fun n => blockMinor_pos_of_rectangles_upTo hd (N := n) (fun k i _ => hrect k i) n le_rfl

/-- The rectangles the paper tests are those of `eq:app-Rrk`, indexed from one;
the degenerate rows `R_{r,0} = R_{0,k} = 1` are automatic for a coefficient
sequence. -/
theorem blockMinor_pos_of_rectangles_one_le {d : ℤ → R} (hd : IsCoeffSeq d)
    (hrect : ∀ k i : ℕ, 1 ≤ k → 1 ≤ i → 0 < toeplitzMinor d k (i : ℤ)) :
    ∀ (n : ℕ) (ρ : Fin n → ℕ), StrictMono ρ → 0 < blockMinor (toeplitzMat d) ρ := by
  refine blockMinor_pos_of_rectangles hd ?_
  intro k i
  match k, i with
  | 0, _ => rw [toeplitzMinor, Matrix.det_isEmpty]; exact zero_lt_one
  | (k + 1), 0 => rw [Nat.cast_zero, toeplitzMinor_shift_zero hd]; exact zero_lt_one
  | (k + 1), (i + 1) => exact hrect _ _ (by omega) (by omega)

/-- The graded form of `blockMinor_pos_of_rectangles_one_le`. -/
theorem blockMinor_pos_of_rectangles_one_le_upTo {d : ℤ → R} (hd : IsCoeffSeq d) {N : ℕ}
    (hrect : ∀ k i : ℕ, 1 ≤ k → k ≤ N → 1 ≤ i → 0 < toeplitzMinor d k (i : ℤ)) :
    ∀ (n : ℕ), n ≤ N → ∀ ρ : Fin n → ℕ, StrictMono ρ →
      0 < blockMinor (toeplitzMat d) ρ := by
  refine blockMinor_pos_of_rectangles_upTo hd ?_
  intro k i hk
  match k, i with
  | 0, _ => rw [toeplitzMinor, Matrix.det_isEmpty]; exact zero_lt_one
  | (k + 1), 0 => rw [Nat.cast_zero, toeplitzMinor_shift_zero hd]; exact zero_lt_one
  | (k + 1), (i + 1) => exact hrect _ _ (by omega) hk (by omega)

/-- **`prop:app-strict-rectangles`, graded by size.**  If every rectangle
`R_{r,k}` with `1 ≤ r ≤ N` and `k ≥ 1` is positive, then `𝒮_λ` of `eq:Schur-mu`
is positive for every partition of length at most `N`.

This is the form a sequence with a finite hook uses.  A Schoenberg--Edrei symbol
with `M` numerator and `M` denominator factors has `R_{r,k} = 0` once `r` and `k`
both exceed `M`, so the ungraded hypothesis is unavailable; the rectangles with
at most `M` rows are positive at every offset, and those decide every partition
of length at most `M`. -/
theorem jacobiTrudi_pos_of_rectangles_upTo {d : ℤ → R} (hd : IsCoeffSeq d) {N : ℕ}
    (hrect : ∀ k i : ℕ, 1 ≤ k → k ≤ N → 1 ≤ i → 0 < toeplitzMinor d k (i : ℤ))
    {n : ℕ} (hn : n ≤ N) (lam : Fin n → ℕ) (hlam : Antitone lam) :
    0 < jacobiTrudi d fun i => (lam i : ℤ) := by
  rw [jacobiTrudi_eq_det_submatrix]
  exact blockMinor_pos_of_rectangles_one_le_upTo hd hrect n hn (jtRows lam)
    (jtRows_strictMono hlam)

/-- **`prop:app-strict-rectangles`.**  If every rectangle `R_{r,k}` with
`r, k ≥ 1` is positive, then every straight-shape determinant `S_λ` of
`eq:Schur-mu` is positive. -/
theorem jacobiTrudi_pos_of_rectangles {d : ℤ → R} (hd : IsCoeffSeq d)
    (hrect : ∀ k i : ℕ, 1 ≤ k → 1 ≤ i → 0 < toeplitzMinor d k (i : ℤ))
    {n : ℕ} (lam : Fin n → ℕ) (hlam : Antitone lam) :
    0 < jacobiTrudi d fun i => (lam i : ℤ) := by
  rw [jacobiTrudi_eq_det_submatrix]
  exact blockMinor_pos_of_rectangles_one_le hd hrect n (jtRows lam) (jtRows_strictMono hlam)

end Toeplitz

end EdreiRecon
