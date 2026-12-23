-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/ChainStep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/ChainStep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/ChainStep.lean (dependency closure of the cell admission)
import Shields.LinearAlgebra.Matrix.DesnanotJacobi

/-!
# The ordered conormal chain as a determinant identity

Formalizes the residue factorization of `lem:conormal-caps` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`, `eq:ordered-conormal-chain`): modulo a
prime dividing the determinant of every occurrence block, the source determinant times the
proper corners of the occurrences is the product of the window numerators.

A matrix is a function `f : ℕ → ℕ → R`, and `win f r c k` is the determinant of the `k × k` window
with rows `r, …, r + k - 1` and columns `c, …, c + k - 1`.  An *occurrence* at `(p, g)` is a
`g × g` block in rows `p, …, p + g - 1` and columns `p - 1, …, p + g - 2`, with zeros below and to
the left: `f a b = 0` when `a ≥ p`, `b + 1 < p` and when `a ≥ p + g`, `b + 1 < p + g`.  This is the
bordered Jacobi--Trudi matrix of the source, whose row `i` is paired with column `i`, so the
diagonal blocks of the proper matrix sit one row below their columns.

* `win_step`: for one occurrence in the window starting at `o`,
  `win(o, n) · win(p, g - 1) ≡ win(o, p + g - 1) · win(p, n - p)` modulo the block determinant
  `win f p (p - 1) g`.  The four windows are the source, the proper corner of the occurrence with
  its last row and first column deleted, the numerator ending at the occurrence, and the source
  restarted at the occurrence.  The base case is Desnanot--Jacobi; the left part is removed by
  expansion along the first column and the right part by expansion along the last row.
* `win_chain`: iterating `win_step` over occurrences `p_0 < p_1 < ⋯`, the source times every
  corner is congruent to the product of the consecutive window numerators.

The paper deletes the first row and last column of each occurrence; conjugating each occurrence
block by the cyclic permutation of its rows and of its columns exchanges the two conventions, and
changes each window determinant only by a sign.

Sorry-free.
-/

namespace SkewRibbonPeriod.Chain

open Matrix

variable {R : Type*} [CommRing R]

/-- The window determinant with rows `r, …, r + k - 1` and columns `c, …, c + k - 1`. -/
def win (f : ℕ → ℕ → R) (r c k : ℕ) : R := (Matrix.of fun i j : Fin k => f (r + i) (c + j)).det

/-- Delete row `t` and column `s`. -/
def del (f : ℕ → ℕ → R) (t s : ℕ) : ℕ → ℕ → R :=
  fun a b => f (if a < t then a else a + 1) (if b < s then b else b + 1)

theorem win_congr {f f' : ℕ → ℕ → R} {r c r' c' k : ℕ}
    (h : ∀ i j, i < k → j < k → f (r + i) (c + j) = f' (r' + i) (c' + j)) :
    win f r c k = win f' r' c' k := by
  unfold win; congr 1; ext i j; exact h i j i.2 j.2

/-- The value of `succAbove`. -/
theorem val_succAbove' {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    ((p.succAbove i : Fin (n + 1)) : ℕ) =
      if (i : ℕ) < (p : ℕ) then (i : ℕ) else (i : ℕ) + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h)]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]; simp

/-- Expansion along the first column. -/
theorem win_col (f : ℕ → ℕ → R) (r c k : ℕ) :
    win f r c (k + 1) =
      ∑ i ∈ Finset.range (k + 1), (-1) ^ i * f (r + i) c * win (del f (r + i) c) r c k := by
  unfold win
  rw [det_succ_column_zero, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  ext a b
  simp only [submatrix_apply, of_apply, del, val_succAbove', Fin.val_succ]
  congr 1
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- Expansion along the last row. -/
theorem win_row (f : ℕ → ℕ → R) (r c k : ℕ) :
    win f r c (k + 1) =
      ∑ j ∈ Finset.range (k + 1), (-1) ^ (k + j) * f (r + k) (c + j) *
        win (del f (r + k) (c + j)) r c k := by
  unfold win
  rw [det_succ_row _ (Fin.last k), Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.val_last, of_apply]
  congr 2
  ext a b
  simp only [submatrix_apply, of_apply, del, val_succAbove', Fin.succAbove_last, Fin.val_castSucc]
  congr 1
  · split_ifs <;> omega
  · split_ifs <;> omega

/-- The base case: one top row and no right part, by Desnanot--Jacobi. -/
theorem win_step_base (f : ℕ → ℕ → R) (o g : ℕ) (hg : 1 ≤ g) :
    win f o o (g + 1) * win f (o + 1) (o + 1) (g - 1) -
        win f o o g * win f (o + 1) (o + 1) g ∈ Ideal.span {win f (o + 1) o g} := by
  obtain ⟨m, rfl⟩ : ∃ m, g = m + 1 := ⟨g - 1, by omega⟩
  set A : Matrix (Fin (m + 2)) (Fin (m + 2)) R := Matrix.of fun i j => f (o + i) (o + j) with hA
  have hdj := Shields.desnanot_jacobi A
  have e0 : win f o o (m + 1 + 1) = A.det := rfl
  have e1 : win f (o + 1) (o + 1) (m + 1 - 1) =
      (A.submatrix (fun i : Fin m => i.castSucc.succ) fun j : Fin m => j.castSucc.succ).det := by
    unfold win; congr 1; ext i j; simp [hA]; all_goals ring_nf
  have e2 : win f o o (m + 1) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
    unfold win; congr 1
  have e3 : win f (o + 1) (o + 1) (m + 1) = (A.submatrix Fin.succ Fin.succ).det := by
    unfold win; congr 1; ext i j; simp [hA]; all_goals ring_nf
  have e4 : win f (o + 1) o (m + 1) = (A.submatrix Fin.succ Fin.castSucc).det := by
    unfold win; congr 1; ext i j; simp [hA]; all_goals ring_nf
  rw [e0, e1, e2, e3, e4, hdj, Ideal.mem_span_singleton]
  exact ⟨-(A.submatrix Fin.castSucc Fin.succ).det, by ring⟩

/-- **One occurrence.**  For an occurrence at `(o + p, g)`, `p ≥ 1`, in the window of size
`p + g + m` starting at `o`, whose block determinant lies in `I`,
`win(o) · corner ≡ numerator · win(o + p)` modulo `I`. -/
theorem win_step (I : Ideal R) (o g : ℕ) (hg : 1 ≤ g) :
    ∀ m p : ℕ, ∀ f : ℕ → ℕ → R, 1 ≤ p →
      (∀ a b, o + p ≤ a → b + 1 < o + p → f a b = 0) →
      (∀ a b, o + p + g ≤ a → b + 1 < o + p + g → f a b = 0) →
      win f (o + p) (o + p - 1) g ∈ I →
      win f o o (p + g + m) * win f (o + p) (o + p) (g - 1) -
        win f o o (p + g - 1) * win f (o + p) (o + p) (g + m) ∈ I := by
  intro m
  induction m with
  | zero =>
    intro p
    induction p with
    | zero => intro f h; omega
    | succ p ihp =>
      intro f _ hz1 hz2 hG
      rcases Nat.eq_zero_or_pos p with rfl | hp
      · have hb := win_step_base f o g hg
        have hI : Ideal.span {win f (o + 1) o g} ≤ I := by
          rw [Ideal.span_le, Set.singleton_subset_iff]
          simpa using hG
        have := hI hb
        rw [show 0 + 1 + g + 0 = g + 1 by ring, show o + (0 + 1) = o + 1 by ring,
          show 0 + 1 + g - 1 = g by omega, show g + 0 = g by ring]
        exact this
      · -- expand along the first column; the rows of the occurrence and below vanish there
        have hsplit : ∀ K : ℕ, p + 1 ≤ K + 1 →
            win f o o (K + 1) = ∑ i ∈ Finset.range (p + 1),
              (-1) ^ i * f (o + i) o * win (del f (o + i) o) o o K := by
          intro K hK
          rw [win_col]
          obtain ⟨d, hd⟩ : ∃ d, K + 1 = (p + 1) + d := ⟨K - p, by omega⟩
          rw [hd, Finset.sum_range_add, add_eq_left]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [hz1 (o + (p + 1 + i)) o (by omega) (by omega)]; ring
        have hX := hsplit (p + g) (by omega)
        have hN := hsplit (p + g - 1) (by omega)
        rw [show p + 1 + g + 0 = p + g + 1 by ring, hX,
          show p + 1 + g - 1 = p + g - 1 + 1 by omega, hN, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_sub_distrib]
        refine Submodule.sum_mem _ fun i hi => ?_
        have hi' : i < p + 1 := Finset.mem_range.mp hi
        set f' := del f (o + i) o with hf'
        have hsh : ∀ k, win f' (o + p) (o + p) k = win f (o + (p + 1)) (o + (p + 1)) k := by
          intro k
          refine win_congr fun a b _ _ => ?_
          simp only [hf', del]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1 <;> ring
        have hGf : win f' (o + p) (o + p - 1) g = win f (o + (p + 1)) (o + (p + 1) - 1) g := by
          refine win_congr fun a b _ _ => ?_
          simp only [hf', del]
          rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1 <;> omega
        have ih := ihp f' hp
          (fun a b ha hb => by
            simp only [hf', del]
            exact hz1 _ _ (by split_ifs <;> omega) (by split_ifs <;> omega))
          (fun a b ha hb => by
            simp only [hf', del]
            exact hz2 _ _ (by split_ifs <;> omega) (by split_ifs <;> omega))
          (by rw [hGf]; exact hG)
        rw [hsh, hsh, show p + g + 0 = p + g by ring] at ih
        have e : (-1) ^ i * f (o + i) o * win f' o o (p + g) *
              win f (o + (p + 1)) (o + (p + 1)) (g - 1) -
            (-1) ^ i * f (o + i) o * win f' o o (p + g - 1) *
              win f (o + (p + 1)) (o + (p + 1)) (g + 0) =
            ((-1) ^ i * f (o + i) o) *
              (win f' o o (p + g) * win f (o + (p + 1)) (o + (p + 1)) (g - 1) -
                win f' o o (p + g - 1) * win f (o + (p + 1)) (o + (p + 1)) (g + 0)) := by ring
        rw [e]
        exact I.mul_mem_left _ ih
  | succ m ihm =>
    intro p f hp hz1 hz2 hG
    -- expand along the last row; only the columns from `o + p + g - 1` survive
    have hX : win f o o (p + g + (m + 1)) = ∑ j ∈ Finset.range (g + m + 1),
        (-1) ^ (p + g + m + (p + j)) * f (o + (p + g + m)) (o + (p + j)) *
          win (del f (o + (p + g + m)) (o + (p + j))) o o (p + g + m) := by
      rw [show p + g + (m + 1) = (p + g + m) + 1 by ring, win_row,
        show p + g + m + 1 = p + (g + m + 1) by ring, Finset.sum_range_add]
      have h0 : ∑ j ∈ Finset.range p, (-1) ^ (p + g + m + j) * f (o + (p + g + m)) (o + j) *
          win (del f (o + (p + g + m)) (o + j)) o o (p + g + m) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have := Finset.mem_range.mp hj
        rw [hz2 (o + (p + g + m)) (o + j) (by omega) (by omega)]; ring
      rw [h0, zero_add]
    have hY : win f (o + p) (o + p) (g + (m + 1)) = ∑ j ∈ Finset.range (g + m + 1),
        (-1) ^ (g + m + j) * f (o + (p + g + m)) (o + (p + j)) *
          win (del f (o + (p + g + m)) (o + (p + j))) (o + p) (o + p) (g + m) := by
      rw [show g + (m + 1) = (g + m) + 1 by ring, win_row]
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 2 <;> ring_nf
    rw [hX, hY, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun j hj => ?_
    have hj' : j < g + m + 1 := Finset.mem_range.mp hj
    rcases lt_or_ge (p + j + 1) (p + g) with hjl | hjl
    · rw [hz2 (o + (p + g + m)) (o + (p + j)) (by omega) (by omega)]
      simp
    set f' := del f (o + (p + g + m)) (o + (p + j)) with hf'
    have hκ : win f' (o + p) (o + p) (g - 1) = win f (o + p) (o + p) (g - 1) := by
      refine win_congr fun a b ha hb => ?_
      simp only [hf', del]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hN : win f' o o (p + g - 1) = win f o o (p + g - 1) := by
      refine win_congr fun a b ha hb => ?_
      simp only [hf', del]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have hGf : win f' (o + p) (o + p - 1) g = win f (o + p) (o + p - 1) g := by
      refine win_congr fun a b ha hb => ?_
      simp only [hf', del]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    have ih := ihm p f' hp
      (fun a b ha hb => by
        simp only [hf', del]
        rw [ite_eq_left (show b < o + (p + j) by omega)]
        exact hz1 _ _ (by split_ifs <;> omega) hb)
      (fun a b ha hb => by
        simp only [hf', del]
        rw [ite_eq_left (show b < o + (p + j) by omega)]
        exact hz2 _ _ (by split_ifs <;> omega) hb)
      (by rw [hGf]; exact hG)
    rw [hκ, hN] at ih
    have hs : ((-1 : R) ^ (p + g + m + (p + j))) = (-1) ^ (g + m + j) := by
      rw [show p + g + m + (p + j) = (g + m + j) + 2 * p by ring, pow_add, pow_mul]; simp
    rw [hs, show p + g + m = p + g + m by rfl]
    have e : (-1) ^ (g + m + j) * f (o + (p + g + m)) (o + (p + j)) * win f' o o (p + g + m) *
          win f (o + p) (o + p) (g - 1) -
        win f o o (p + g - 1) * ((-1) ^ (g + m + j) * f (o + (p + g + m)) (o + (p + j)) *
          win f' (o + p) (o + p) (g + m)) =
        ((-1) ^ (g + m + j) * f (o + (p + g + m)) (o + (p + j))) *
          (win f' o o (p + g + m) * win f (o + p) (o + p) (g - 1) -
            win f o o (p + g - 1) * win f' (o + p) (o + p) (g + m)) := by ring
    rw [e]
    exact I.mul_mem_left _ ih

/-- The product of the consecutive window numerators along a list of occurrences `(p_i, g_i)`,
closed by the source restarted at the last occurrence. -/
def chainProd (f : ℕ → ℕ → R) : ℕ → ℕ → List (ℕ × ℕ) → R
  | o, n, [] => win f o o n
  | o, n, x :: l => win f o o (x.1 + x.2 - 1 - o) * chainProd f x.1 (o + n - x.1) l

/-- **The ordered chain.**  For occurrences `(p_i, g_i)` with `p_0 < p_1 < ⋯`, each inside the
window of size `n` at `o` and each with block determinant in `I`, the source times every proper
corner is congruent modulo `I` to the product of the consecutive numerators and the final
restarted source. -/
theorem win_chain (I : Ideal R) (f : ℕ → ℕ → R) :
    ∀ (l : List (ℕ × ℕ)) (o n : ℕ),
      List.Pairwise (fun x y => x.1 < y.1) l →
      (∀ x ∈ l, 1 ≤ x.2 ∧ o + 1 ≤ x.1 ∧ x.1 + x.2 ≤ o + n) →
      (∀ x ∈ l, ∀ a b, x.1 ≤ a → b + 1 < x.1 → f a b = 0) →
      (∀ x ∈ l, ∀ a b, x.1 + x.2 ≤ a → b + 1 < x.1 + x.2 → f a b = 0) →
      (∀ x ∈ l, win f x.1 (x.1 - 1) x.2 ∈ I) →
      win f o o n * (l.map fun x => win f x.1 x.1 (x.2 - 1)).prod - chainProd f o n l ∈ I := by
  intro l
  induction l with
  | nil => intro o n _ _ _ _ _; simp [chainProd]
  | cons x l ih =>
    intro o n hpw hpos hz1 hz2 hG
    obtain ⟨hx, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hg, ho, hn⟩ := hpos x List.mem_cons_self
    have hstep := win_step I o x.2 hg (o + n - x.1 - x.2) (x.1 - o) f (by omega)
      (fun a b ha hb => hz1 x List.mem_cons_self a b (by omega) (by omega))
      (fun a b ha hb => hz2 x List.mem_cons_self a b (by omega) (by omega))
      (by
        have := hG x List.mem_cons_self
        rwa [show o + (x.1 - o) = x.1 by omega])
    rw [show o + (x.1 - o) = x.1 by omega, show x.1 - o + x.2 + (o + n - x.1 - x.2) = n by omega,
      show x.1 - o + x.2 - 1 = x.1 + x.2 - 1 - o by omega,
      show x.2 + (o + n - x.1 - x.2) = o + n - x.1 by omega] at hstep
    have hih := ih x.1 (o + n - x.1) hpw'
      (fun y hy => by
        obtain ⟨h1, h2, h3⟩ := hpos y (List.mem_cons_of_mem _ hy)
        have := hx y hy
        exact ⟨h1, by omega, by omega⟩)
      (fun y hy => hz1 y (List.mem_cons_of_mem _ hy))
      (fun y hy => hz2 y (List.mem_cons_of_mem _ hy))
      (fun y hy => hG y (List.mem_cons_of_mem _ hy))
    rw [List.map_cons, List.prod_cons, chainProd]
    set K := (l.map fun x => win f x.1 x.1 (x.2 - 1)).prod
    have e : win f o o n * (win f x.1 x.1 (x.2 - 1) * K) -
        win f o o (x.1 + x.2 - 1 - o) * chainProd f x.1 (o + n - x.1) l =
        (win f o o n * win f x.1 x.1 (x.2 - 1) -
          win f o o (x.1 + x.2 - 1 - o) * win f x.1 x.1 (o + n - x.1)) * K +
        win f o o (x.1 + x.2 - 1 - o) *
          (win f x.1 x.1 (o + n - x.1) * K - chainProd f x.1 (o + n - x.1) l) := by ring
    rw [e]
    exact I.add_mem (I.mul_mem_right _ hstep) (I.mul_mem_left _ hih)

end SkewRibbonPeriod.Chain
