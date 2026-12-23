-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionJTBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionJTBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionJTBlocks.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Sort

/-!
# Jacobi--Trudi determinants of separated blocks

Formalizes the block-triangular step of `shields-2026-skew-ribbon-recognition.tex`
(`rt:principal-star`, "The actual source blocks and endpoint records"): the native Jacobi--Trudi
matrix `N = JT(I_M, C_M)` is block triangular in the marked and private blocks, so
`det N = B^{M+1} C^M`.

`jtDet h I C` is the determinant `det (h (b - c))` over the finite integer sets `I` (rows) and
`C` (columns) of equal size, both listed in ascending order.  Listing both in descending order, as
the paper does, conjugates the matrix by the order-reversing permutation and leaves the
determinant unchanged (`jtDet_rev`).  The weight function `h : ℤ → R` is arbitrary here: the
statements use only that the entries which the cuts forbid are zero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {R : Type*} [CommRing R]

/-- The Jacobi--Trudi determinant of row set `I` and column set `C` of common size `k`, both in
ascending order. -/
noncomputable def jtDetK (h : ℤ → R) (k : ℕ) (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) :
    R :=
  (Matrix.of fun i j : Fin k => h (I.orderEmbOfFin hI i - C.orderEmbOfFin hC j)).det

/-- The Jacobi--Trudi determinant of two finite integer sets; `0` if their sizes differ. -/
noncomputable def jtDet (h : ℤ → R) (I C : Finset ℤ) : R :=
  if hc : I.card = C.card then jtDetK h I.card I C rfl hc.symm else 0

theorem jtDet_eq (h : ℤ → R) {k : ℕ} {I C : Finset ℤ} (hI : I.card = k) (hC : C.card = k) :
    jtDet h I C = jtDetK h k I C hI hC := by
  subst hI
  simp only [jtDet, hC.symm, dite_true]

/-- The ascending order embedding of a union of two separated sets is the concatenation. -/
theorem orderEmbOfFin_union {s t : Finset ℤ} (hst : ∀ x ∈ s, ∀ y ∈ t, x < y) {a b : ℕ}
    (hs : s.card = a) (ht : t.card = b) (hu : (s ∪ t).card = a + b) :
    (s ∪ t).orderEmbOfFin hu = Fin.append (s.orderEmbOfFin hs) (t.orderEmbOfFin ht) := by
  symm
  have hmono : StrictMono (Fin.append (s.orderEmbOfFin hs) (t.orderEmbOfFin ht)) := by
    intro i j hij
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left]
        exact (s.orderEmbOfFin hs).strictMono (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        exact hst _ (s.orderEmbOfFin_mem hs i) _ (t.orderEmbOfFin_mem ht j)
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        exfalso
        simp [Fin.lt_def] at hij
        omega
      | right j =>
        simp only [Fin.append_right]
        exact (t.orderEmbOfFin ht).strictMono (by rw [Fin.lt_def] at hij ⊢; simpa using hij)
  refine Finset.orderEmbOfFin_unique hu ?_ hmono
  intro x
  induction x using Fin.addCases with
  | left i => simp [s.orderEmbOfFin_mem hs i]
  | right i => simp [t.orderEmbOfFin_mem ht i]

/-- **Two separated blocks.**  If the rows (columns) of `I₁` (`C₁`) all lie below those of
`I₂` (`C₂`), and the entries from `I₁` to `C₂` vanish, the determinant is the product of the
diagonal-block determinants. -/
theorem jtDet_union (h : ℤ → R) {I₁ I₂ C₁ C₂ : Finset ℤ} (hI : ∀ x ∈ I₁, ∀ y ∈ I₂, x < y)
    (hC : ∀ x ∈ C₁, ∀ y ∈ C₂, x < y) (h1 : I₁.card = C₁.card) (h2 : I₂.card = C₂.card)
    (hz : ∀ x ∈ I₁, ∀ y ∈ C₂, h (x - y) = 0) :
    jtDet h (I₁ ∪ I₂) (C₁ ∪ C₂) = jtDet h I₁ C₁ * jtDet h I₂ C₂ := by
  have hdI : Disjoint I₁ I₂ := Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hI x hx x hx')
  have hdC : Disjoint C₁ C₂ := Finset.disjoint_left.2 fun x hx hx' => lt_irrefl x (hC x hx x hx')
  have cI : (I₁ ∪ I₂).card = I₁.card + I₂.card := Finset.card_union_of_disjoint hdI
  have cC : (C₁ ∪ C₂).card = I₁.card + I₂.card := by
    rw [Finset.card_union_of_disjoint hdC, ← h1, ← h2]
  rw [jtDet_eq h cI cC, jtDet_eq h rfl h1.symm, jtDet_eq h rfl h2.symm]
  unfold jtDetK
  rw [orderEmbOfFin_union hI rfl rfl cI, orderEmbOfFin_union hC h1.symm h2.symm cC]
  refine (Matrix.det_submatrix_equiv_self finSumFinEquiv _).symm.trans ?_
  have hb : (Matrix.of fun i j : Fin (I₁.card + I₂.card) => h (Fin.append (I₁.orderEmbOfFin rfl)
      (I₂.orderEmbOfFin rfl) i - Fin.append (C₁.orderEmbOfFin h1.symm)
      (C₂.orderEmbOfFin h2.symm) j)).submatrix finSumFinEquiv finSumFinEquiv =
      fromBlocks (Matrix.of fun i j : Fin I₁.card => h (I₁.orderEmbOfFin rfl i - C₁.orderEmbOfFin h1.symm j))
        0 (Matrix.of fun (i : Fin I₂.card) (j : Fin I₁.card) =>
          h (I₂.orderEmbOfFin rfl i - C₁.orderEmbOfFin h1.symm j))
        (Matrix.of fun i j : Fin I₂.card => h (I₂.orderEmbOfFin rfl i - C₂.orderEmbOfFin h2.symm j)) := by
    ext (i | i) (j | j)
    · simp
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Fin.append_left, Fin.append_right, Matrix.of_apply, fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hz _ (I₁.orderEmbOfFin_mem rfl i) _ (C₂.orderEmbOfFin_mem h2.symm j)
    · simp
    · simp
  rw [hb, Matrix.det_fromBlocks_zero₁₂]

/-- The union of the first `n` blocks of an increasing chain. -/
def chainUnion (R : ℕ → Finset ℤ) (n : ℕ) : Finset ℤ := (Finset.range n).biUnion R

theorem chainUnion_succ (R : ℕ → Finset ℤ) (n : ℕ) :
    chainUnion R (n + 1) = chainUnion R n ∪ R n := by
  simp [chainUnion, Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm]

theorem chainUnion_card (R : ℕ → Finset ℤ) (hR : ∀ a b, a < b → ∀ x ∈ R a, ∀ y ∈ R b, x < y)
    (n : ℕ) : (chainUnion R n).card = ∑ a ∈ Finset.range n, (R a).card := by
  induction n with
  | zero => simp [chainUnion]
  | succ n ih =>
    rw [chainUnion_succ, Finset.card_union_of_disjoint, ih, Finset.sum_range_succ]
    refine Finset.disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
    exact lt_irrefl x (hR a n (Finset.mem_range.1 ha) x hxa x hx')

/-- **A chain of separated blocks.**  Rows `R a` and columns `C a` increase with `a`, each pair
`R a`, `C a` has equal size, and every entry from `R a` to `C b` with `a < b` vanishes; then the
Jacobi--Trudi determinant over the first `n` blocks is the product of the diagonal-block ones. -/
theorem jtDet_chain (h : ℤ → R) (R C : ℕ → Finset ℤ)
    (hR : ∀ a b, a < b → ∀ x ∈ R a, ∀ y ∈ R b, x < y)
    (hC : ∀ a b, a < b → ∀ x ∈ C a, ∀ y ∈ C b, x < y)
    (hcard : ∀ a, (R a).card = (C a).card)
    (hz : ∀ a b, a < b → ∀ x ∈ R a, ∀ y ∈ C b, h (x - y) = 0) (n : ℕ) :
    jtDet h (chainUnion R n) (chainUnion C n) = ∏ a ∈ Finset.range n, jtDet h (R a) (C a) := by
  induction n with
  | zero =>
    rw [chainUnion, chainUnion, Finset.range_zero, Finset.biUnion_empty,
      jtDet_eq h (k := 0) (by simp) (by simp)]
    simp [jtDetK]
  | succ n ih =>
    rw [chainUnion_succ, chainUnion_succ, Finset.prod_range_succ, ← ih]
    refine jtDet_union h ?_ ?_ ?_ (hcard n) ?_
    · intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      exact hR a n (Finset.mem_range.1 ha) x hxa y hy
    · intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      exact hC a n (Finset.mem_range.1 ha) x hxa y hy
    · rw [chainUnion_card R hR, chainUnion_card C hC]
      exact Finset.sum_congr rfl fun a _ => hcard a
    · intro x hx y hy
      obtain ⟨a, ha, hxa⟩ := Finset.mem_biUnion.1 hx
      exact hz a n (Finset.mem_range.1 ha) x hxa y hy

/-! ### Translation invariance -/

/-- The translate `I + c`. -/
def shiftSet (c : ℤ) (I : Finset ℤ) : Finset ℤ := I.image (· + c)

theorem card_shiftSet (c : ℤ) (I : Finset ℤ) : (shiftSet c I).card = I.card :=
  Finset.card_image_of_injective _ (add_left_injective c)

theorem orderEmbOfFin_shiftSet (c : ℤ) {I : Finset ℤ} {k : ℕ} (hI : I.card = k)
    (hs : (shiftSet c I).card = k) (i : Fin k) :
    (shiftSet c I).orderEmbOfFin hs i = I.orderEmbOfFin hI i + c := by
  have hm : StrictMono fun i : Fin k => I.orderEmbOfFin hI i + c :=
    fun i j hij => by simpa using (I.orderEmbOfFin hI).strictMono hij
  have := Finset.orderEmbOfFin_unique hs (f := fun i : Fin k => I.orderEmbOfFin hI i + c)
    (fun i => Finset.mem_image.2 ⟨_, I.orderEmbOfFin_mem hI i, rfl⟩) hm
  exact (congrFun this i).symm

/-- Simultaneous translation of rows and columns leaves the determinant unchanged. -/
theorem jtDet_shiftSet (h : ℤ → R) (c : ℤ) (I C : Finset ℤ) :
    jtDet h (shiftSet c I) (shiftSet c C) = jtDet h I C := by
  by_cases hc : I.card = C.card
  · rw [jtDet_eq h (k := I.card) (card_shiftSet c I) (by rw [card_shiftSet, hc]),
      jtDet_eq h (k := I.card) rfl hc.symm]
    unfold jtDetK
    congr 1
    ext i j
    simp only [Matrix.of_apply, orderEmbOfFin_shiftSet c rfl, orderEmbOfFin_shiftSet c hc.symm]
    congr 1; ring
  · rw [jtDet, jtDet, dif_neg hc, dif_neg (by rwa [card_shiftSet, card_shiftSet])]

/-! ### The native blocks of a marked source -/

/-- Block `a` of the native lists: the marked block `r j + Bp` for `a = 2 j` and the private block
`r j + Bm` for `a = 2 j + 1`. -/
def nativeBlock (r : ℤ) (Bp Bm : Finset ℤ) (a : ℕ) : Finset ℤ :=
  if a % 2 = 0 then shiftSet (r * (a / 2 : ℕ)) Bp else shiftSet (r * (a / 2 : ℕ)) Bm

theorem nativeBlock_bounds {r v : ℤ} (hv : v < r) {Bp Bm : Finset ℤ}
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) (a : ℕ) :
    ∀ x ∈ nativeBlock r Bp Bm a,
      r * (a / 2 : ℕ) + (if a % 2 = 0 then 0 else v + 1) ≤ x ∧
      x ≤ r * (a / 2 : ℕ) + (if a % 2 = 0 then v else r - 1) := by
  intro x hx
  unfold nativeBlock at hx
  by_cases he : a % 2 = 0
  · rw [if_pos he] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := hp y hy
    simp only [if_pos he]; constructor <;> linarith
  · rw [if_neg he] at hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨h1, h2⟩ := hm y hy
    simp only [if_neg he]; constructor <;> linarith

theorem nativeBlock_lt {r v : ℤ} (hv : v < r) {Bp Bm Cp Cm : Finset ℤ}
    (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v) (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1)
    (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v) (hm' : ∀ x ∈ Cm, v < x ∧ x ≤ r - 1) (hv0 : 0 ≤ v)
    {a b : ℕ} (hab : a < b) :
    ∀ x ∈ nativeBlock r Bp Bm a, ∀ y ∈ nativeBlock r Cp Cm b, x < y := by
  intro x hx y hy
  have h1 := (nativeBlock_bounds hv hp hm a x hx).2
  have h2 := (nativeBlock_bounds hv hp' hm' b y hy).1
  have key : ∀ j k : ℕ, j < k → r * (j : ℤ) + r ≤ r * (k : ℤ) := by
    intro j k hjk
    have : (j : ℤ) + 1 ≤ k := by exact_mod_cast hjk
    nlinarith
  have hcase : a / 2 < b / 2 ∨ (a / 2 = b / 2 ∧ a % 2 = 0 ∧ b % 2 = 1) := by omega
  rcases hcase with hj | ⟨hj, ea, eb⟩
  · have := key _ _ hj
    have hA : (if a % 2 = 0 then v else r - 1) ≤ r - 1 := by split_ifs <;> linarith
    have hB : 0 ≤ (if b % 2 = 0 then (0 : ℤ) else v + 1) := by split_ifs <;> linarith
    linarith
  · rw [ea, if_pos rfl] at h1
    rw [eb, if_neg (by norm_num), ← hj] at h2
    linarith

theorem jtDet_nativeBlock (h : ℤ → R) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (a : ℕ) :
    jtDet h (nativeBlock r Bp Bm a) (nativeBlock r Cp Cm a) =
      if a % 2 = 0 then jtDet h Bp Cp else jtDet h Bm Cm := by
  unfold nativeBlock
  split_ifs <;> exact jtDet_shiftSet h _ _ _

theorem prod_nativeBlock (h : ℤ → R) (r : ℤ) (Bp Bm Cp Cm : Finset ℤ) (M : ℕ) :
    ∏ a ∈ Finset.range (2 * M + 1), jtDet h (nativeBlock r Bp Bm a) (nativeBlock r Cp Cm a) =
      jtDet h Bp Cp ^ (M + 1) * jtDet h Bm Cm ^ M := by
  induction M with
  | zero => simp [jtDet_nativeBlock]
  | succ M ih =>
    rw [show 2 * (M + 1) + 1 = 2 * M + 1 + 1 + 1 by ring, Finset.prod_range_succ,
      Finset.prod_range_succ, ih, jtDet_nativeBlock, jtDet_nativeBlock]
    have e1 : (2 * M + 1) % 2 = 1 := by omega
    have e2 : (2 * M + 1 + 1) % 2 = 0 := by omega
    rw [e1, e2]
    simp only [one_ne_zero, if_false, if_true]
    ring

/-- **`det N = B^{M+1} C^M`** (`rt:principal-star`, the native determinant): the native
Jacobi--Trudi matrix of the lists `I_M = ⨆ⱼ≤M (r j + B₊) ⊔ ⨆ⱼ<M (r j + B₋)`,
`C_M` likewise, is block triangular in the `M + 1` marked and `M` private blocks.  The marked
sets lie in `[0, v]` and the private sets in `(v, r - 1]`; `h` vanishes on negative integers. -/
theorem det_native (h : ℤ → R) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {r v : ℤ} (hv : v < r)
    (hv0 : 0 ≤ v) {Bp Bm Cp Cm : Finset ℤ} (hp : ∀ x ∈ Bp, 0 ≤ x ∧ x ≤ v)
    (hm : ∀ x ∈ Bm, v < x ∧ x ≤ r - 1) (hp' : ∀ x ∈ Cp, 0 ≤ x ∧ x ≤ v)
    (hm' : ∀ x ∈ Cm, v < x ∧ x ≤ r - 1) (hcp : Bp.card = Cp.card) (hcm : Bm.card = Cm.card)
    (M : ℕ) :
    jtDet h (chainUnion (nativeBlock r Bp Bm) (2 * M + 1))
        (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)) =
      jtDet h Bp Cp ^ (M + 1) * jtDet h Bm Cm ^ M := by
  rw [jtDet_chain h (nativeBlock r Bp Bm) (nativeBlock r Cp Cm)
    (fun a b hab => nativeBlock_lt hv hp hm hp hm hv0 hab)
    (fun a b hab => nativeBlock_lt hv hp' hm' hp' hm' hv0 hab) ?_ ?_, prod_nativeBlock]
  · intro a
    unfold nativeBlock
    split_ifs <;> rw [card_shiftSet, card_shiftSet] <;> assumption
  · intro a b hab x hx y hy
    exact hneg _ (sub_neg.2 (nativeBlock_lt hv hp hm hp' hm' hv0 hab x hx y hy))

end SkewRibbonRecognition
