-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Coarsening.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Coarsening.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Coarsening.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.HessenbergRecurrence
import SkewRibbonPeriod.CellCut.BoardMatrix

/-!
# The interval-cycle expansion of a Hessenberg determinant

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), `eq:cell-coarsenings`.

For an upper Hessenberg array `a`, the leading `N × N` determinant is a sum over the cut sets
`K ⊆ {1, …, N - 1}` of contiguous partitions of `[0, N)`:
`det = ∑_K (-1)^(N - 1 - |K|) ∏_{blocks [i, j)} a_{i, j-1} ∏_{k ∈ [i, j-1)} a_{k+1, k}`.
A partition is read off the cut set through the descending list `N :: K ++ [0]`.  For a board
whose adjacent gaps `x_{k+1} - y_k` are `0` or `1`, the block weight is `h_{q_B} h_1^{(gaps in B)}`
with `q_B = x_i - y_{j-1}`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Finset

section

variable {R : Type*} [CommRing R]

/-- The weight of the block `[i, j)`: the corner entry times the subdiagonal entries inside. -/
def blockWt (a : ℕ → ℕ → R) (i j : ℕ) : R :=
  a i (j - 1) * ∏ k ∈ Ico i (j - 1), a (k + 1) k

/-- The product of block weights along a descending list of cut points. -/
def cutProd (a : ℕ → ℕ → R) (l : List ℕ) : R :=
  ((l.zip l.tail).map fun p => blockWt a p.2 p.1).prod

/-- The descending cut list `N, K, 0` of a cut set `K`. -/
def cutList (K : Finset ℕ) (N : ℕ) : List ℕ := N :: (K.sort (· ≥ ·) ++ [0])

theorem cutProd_cons_cons (a : ℕ → ℕ → R) (p q : ℕ) (t : List ℕ) :
    cutProd a (p :: q :: t) = blockWt a q p * cutProd a (q :: t) := by
  simp [cutProd]

theorem cutProd_cutList_insert (a : ℕ → ℕ → R) {N i : ℕ} (K : Finset ℕ) (hK : ∀ k ∈ K, k < i) :
    cutProd a (cutList (insert i K) N) = blockWt a i N * cutProd a (cutList K i) := by
  have hi : i ∉ K := fun h => lt_irrefl _ (hK i h)
  unfold cutList
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hK b hb).le) hi]
  simp only [List.cons_append]
  rw [cutProd_cons_cons]

theorem sum_powerset_Ioo {M : Type*} [AddCommMonoid M] (f : Finset ℕ → M) (N : ℕ) :
    ∑ K ∈ (Finset.Ioo 0 N).powerset, f K =
      f ∅ + ∑ i ∈ Finset.Ioo 0 N, ∑ K ∈ (Finset.Ioo 0 i).powerset, f (insert i K) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · have h1 : Finset.Ioo 0 1 = ∅ := by decide
      simp [h1]
    · have hI : Finset.Ioo 0 (N + 1) = insert N (Finset.Ioo 0 N) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      have hN' : N ∉ Finset.Ioo 0 N := by simp
      rw [hI, Finset.sum_powerset_insert hN', Finset.sum_insert hN', ih, add_assoc]
      congr 1
      rw [add_comm]

/-- **Interval-cycle expansion** (`eq:cell-coarsenings`): for a Hessenberg array, the leading
`N × N` determinant is the signed sum of block-weight products over the contiguous partitions of
`[0, N)`. -/
theorem leadDet_eq_sum_partitions (a : ℕ → ℕ → R) (hH : ∀ i j, j + 1 < i → a i j = 0) :
    ∀ N : ℕ, 1 ≤ N → leadDet a N =
      ∑ K ∈ (Finset.Ioo 0 N).powerset,
        (-1 : R) ^ (N - 1 - K.card) * cutProd a (cutList K N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    have hrec : leadDet a (n + 1) = ∑ i ∈ range (n + 1), (-1 : R) ^ (n - i) * a i n *
        (∏ k ∈ Ico i n, a (k + 1) k) * leadDet a i := by
      have := det_hessMat a (fun r => a r n) hH n
      have hm : hessMat a (fun r => a r n) n = Matrix.of fun r c : Fin (n + 1) => a r c := by
        ext r c
        simp only [hessMat, Matrix.of_apply]
        split_ifs with h
        · rw [h]
        · rfl
      rw [hm] at this
      exact this
    rw [sum_powerset_Ioo, hrec]
    have h0 : cutProd a (cutList ∅ (n + 1)) = blockWt a 0 (n + 1) := by
      simp [cutList, cutProd]
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [leadDet_zero]
    have hIoo : Finset.Ioo 0 (n + 1) = Finset.Ico 1 (n + 1) := by
      ext x; simp only [Finset.mem_Ioo, Finset.mem_Ico]; omega
    rw [hIoo]
    congr 1
    · rw [Finset.card_empty, h0, blockWt]
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.sub_zero]
      ring
    · apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hrest := ih i (by omega) (by omega)
      rw [hrest, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro K hK
      rw [Finset.mem_powerset] at hK
      have hlt : ∀ k ∈ K, k < i := fun k hk => (Finset.mem_Ioo.mp (hK hk)).2
      have hnot : i ∉ K := fun h => lt_irrefl _ (hlt i h)
      have hcard : K.card ≤ i - 1 := by
        have := Finset.card_le_card hK
        simpa using this
      rw [Finset.card_insert_of_notMem hnot, cutProd_cutList_insert a K hlt, blockWt]
      simp only [Nat.add_sub_cancel]
      have hs : (-1 : R) ^ (n - (K.card + 1)) = (-1) ^ (n - i) * (-1) ^ (i - 1 - K.card) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hs]
      ring

end

/-- The gap-0/1 form of the block weight: `h_{q} h_1^{(number of gap-one edges in the block)}`. -/
theorem blockWt_gap {R : Type*} [CommRing R] (h : ℤ → R) (h0 : h 0 = 1) (x y : ℕ → ℤ)
    (g : ℕ → ℕ) (hg : ∀ k, x (k + 1) - y k = g k) (hg1 : ∀ k, g k = 0 ∨ g k = 1) (i j : ℕ) :
    blockWt (fun r c => h (x r - y c)) i j =
      h (x i - y (j - 1)) * (h 1) ^ (∑ k ∈ Ico i (j - 1), g k) := by
  unfold blockWt
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro k _
  rcases hg1 k with h1 | h1
  · show h (x (k + 1) - y k) = _
    rw [hg, h1]; simp [h0]
  · show h (x (k + 1) - y k) = _
    rw [hg, h1]; simp

open SkewJacobiNegative

/-- Extension of a beta list by `X i` for `i < s` and by a negative value beyond. -/
def extX {s : ℕ} (X : Fin s → ℤ) (i : ℕ) : ℤ := if h : i < s then X ⟨i, h⟩ else -1 - i

/-- Extension of a beta list by `Y j` for `j < s` and by zero beyond. -/
def extY {s : ℕ} (Y : Fin s → ℤ) (j : ℕ) : ℤ := if h : j < s then Y ⟨j, h⟩ else 0

/-- **Interval-cycle expansion of a board determinant** (`eq:cell-coarsenings`): a board whose
Jacobi--Trudi matrix is upper Hessenberg (`X i < Y j` for `j + 2 ≤ i`) and whose column labels are
nonnegative has determinant the signed sum of block-weight products over the contiguous partitions
of its rows. -/
theorem boardDet_eq_sum_partitions {s : ℕ} (hs : 1 ≤ s) (X Y : Fin s → ℤ) (hY : ∀ j, 0 ≤ Y j)
    (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j) :
    boardDet X Y = ∑ K ∈ (Finset.Ioo 0 s).powerset,
      (-1 : CompleteRing) ^ (s - 1 - K.card) *
        cutProd (fun r c => complete (extX X r - extY Y c)) (cutList K s) := by
  have hdet : boardDet X Y = leadDet (fun r c => complete (extX X r - extY Y c)) s := by
    unfold boardDet leadDet boardMat
    congr 1
    ext r c
    simp [extX, extY, r.isLt, c.isLt]
  rw [hdet]
  apply leadDet_eq_sum_partitions _ _ s hs
  intro i j hij
  apply complete_of_neg
  by_cases hi : i < s
  · have hj : j < s := by omega
    have := hH ⟨i, hi⟩ ⟨j, hj⟩ hij
    simp only [extX, extY, hi, hj, dite_true]
    omega
  · have hy : 0 ≤ extY Y j := by
      unfold extY; split_ifs with h
      · exact hY _
      · exact le_refl _
    have : extX X i = -1 - i := by simp [extX, hi]
    rw [this]; omega

end SkewRibbonPeriod
