-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/ChainPerm.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/ChainPerm.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/ChainPerm.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.ChainStep

/-!
# The ordered conormal chain in the proper-corner convention

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`,
`eq:ordered-conormal-chain`).  `win_chain` pairs each occurrence with the minor deleting its last
row and first column.  The paper deletes the first row and last column (the proper corner), and in
the numerators the last column of `G_i` and the first row of `G_{i+1}`.  Moving the first row of
each occurrence block to its end, and its last column to its front, exchanges the two conventions:
after the move, the window deleting the last row and first column of a block is the paper's proper
corner, the window ending at a block omits exactly its first row, and the window restarting at a
block omits exactly its last column.

`rowCyc`, `colCyc` are these moves for one block, and `rowPerm`, `colPerm` compose them over a list
of disjoint blocks.  They preserve the zero pattern of every block (`perm_zero_left`,
`perm_zero_below`) and move the rows and columns of each block among themselves, so each block
determinant changes only by a sign (`win_perm_block_mem`).  `win_chain_perm` is `win_chain` for the
moved matrix.

Sorry-free.
-/

namespace SkewRibbonPeriod.Chain

open Matrix

variable {R : Type*} [CommRing R]

/-- **Permuting a window.**  If `σ`, `τ` permute the row and column ranges of a window, its
determinant changes by a unit, so membership in an ideal is unchanged. -/
theorem win_perm_mem_iff (I : Ideal R) (f : ℕ → ℕ → R) (σ τ : ℕ → ℕ) (r c k : ℕ)
    (hσ : ∀ i < k, r ≤ σ (r + i) ∧ σ (r + i) < r + k)
    (hσi : ∀ i < k, ∀ j < k, σ (r + i) = σ (r + j) → i = j)
    (hτ : ∀ j < k, c ≤ τ (c + j) ∧ τ (c + j) < c + k)
    (hτi : ∀ i < k, ∀ j < k, τ (c + i) = τ (c + j) → i = j) :
    win (fun a b => f (σ a) (τ b)) r c k ∈ I ↔ win f r c k ∈ I := by
  let es : Fin k → Fin k := fun i => ⟨σ (r + i) - r, by have := hσ i i.2; omega⟩
  let et : Fin k → Fin k := fun j => ⟨τ (c + j) - c, by have := hτ j j.2; omega⟩
  have hes : Function.Injective es := fun i j h => by
    have h' := congrArg Fin.val h
    simp only [es] at h'
    have := hσ i i.2; have := hσ j j.2
    exact Fin.ext (hσi i i.2 j j.2 (by omega))
  have het : Function.Injective et := fun i j h => by
    have h' := congrArg Fin.val h
    simp only [et] at h'
    have := hτ i i.2; have := hτ j j.2
    exact Fin.ext (hτi i i.2 j j.2 (by omega))
  set eσ := Equiv.ofBijective es (Finite.injective_iff_bijective.mp hes)
  set eτ := Equiv.ofBijective et (Finite.injective_iff_bijective.mp het)
  have hM : (Matrix.of fun i j : Fin k => f (σ (r + i)) (τ (c + j))) =
      ((Matrix.of fun i j : Fin k => f (r + i) (c + j)).submatrix eσ id).submatrix id eτ := by
    ext i j
    simp only [of_apply, submatrix_apply, id, eσ, eτ, Equiv.ofBijective_apply, es, et]
    have := hσ i i.2; have := hτ j j.2
    congr 1 <;> omega
  have hdet : win (fun a b => f (σ a) (τ b)) r c k =
      (Equiv.Perm.sign eσ : R) * ((Equiv.Perm.sign eτ : R) * win f r c k) := by
    unfold win
    rw [hM, det_permute', det_permute]
    ring
  have hu : ∀ s : ℤˣ, ((s : ℤ) : R) * ((s : ℤ) : R) = 1 := fun s => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp
  rw [hdet]
  constructor
  · intro h
    have := I.mul_mem_left ((Equiv.Perm.sign eτ : R) * (Equiv.Perm.sign eσ : R)) h
    rwa [show (Equiv.Perm.sign eτ : R) * (Equiv.Perm.sign eσ : R) *
        ((Equiv.Perm.sign eσ : R) * ((Equiv.Perm.sign eτ : R) * win f r c k)) =
        ((Equiv.Perm.sign eσ : ℤ) : R) * ((Equiv.Perm.sign eσ : ℤ) : R) *
          (((Equiv.Perm.sign eτ : ℤ) : R) * ((Equiv.Perm.sign eτ : ℤ) : R)) * win f r c k by
        ring, hu, hu, one_mul, one_mul] at this
  · intro h
    exact I.mul_mem_left _ (I.mul_mem_left _ h)

/-- Move the first row `p` of the block `[p, p + g)` to its end. -/
def rowCyc (p g a : ℕ) : ℕ :=
  if p ≤ a ∧ a + 1 < p + g then a + 1 else if a = p + g - 1 then p else a

/-- Move the last column `p + g - 2` of the block columns `[p - 1, p + g - 1)` to their front. -/
def colCyc (p g b : ℕ) : ℕ :=
  if b = p - 1 then p + g - 2 else if p - 1 < b ∧ b < p + g - 1 then b - 1 else b

theorem rowCyc_mem {p g a : ℕ} (h1 : p ≤ a) (h2 : a < p + g) :
    p ≤ rowCyc p g a ∧ rowCyc p g a < p + g := by
  unfold rowCyc; split_ifs <;> omega

theorem rowCyc_out {p g a : ℕ} (h : a < p ∨ p + g ≤ a) (hg : 1 ≤ g) : rowCyc p g a = a := by
  unfold rowCyc; split_ifs <;> omega

theorem rowCyc_inj {p g a b : ℕ} (hg : 1 ≤ g) (h : rowCyc p g a = rowCyc p g b) : a = b := by
  unfold rowCyc at h; split_ifs at h <;> omega

theorem colCyc_mem {p g b : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) :
    p - 1 ≤ b → b < p + g - 1 → p - 1 ≤ colCyc p g b ∧ colCyc p g b < p + g - 1 := by
  intro h1 h2; unfold colCyc; split_ifs <;> omega

theorem colCyc_out {p g b : ℕ} (hp : 1 ≤ p) (h : b + 1 < p ∨ p + g - 1 ≤ b) (hg : 1 ≤ g) :
    colCyc p g b = b := by
  unfold colCyc; split_ifs <;> omega

theorem colCyc_inj {p g a b : ℕ} (hp : 1 ≤ p) (hg : 1 ≤ g) (h : colCyc p g a = colCyc p g b) :
    a = b := by
  unfold colCyc at h; split_ifs at h <;> omega

/-- The row moves of a list of blocks. -/
def rowPerm : List (ℕ × ℕ) → ℕ → ℕ
  | [], a => a
  | x :: l, a => rowCyc x.1 x.2 (rowPerm l a)

/-- The column moves of a list of blocks. -/
def colPerm : List (ℕ × ℕ) → ℕ → ℕ
  | [], b => b
  | x :: l, b => colCyc x.1 x.2 (colPerm l b)

/-- Blocks are valid and disjoint. -/
def Disjoint (l : List (ℕ × ℕ)) : Prop :=
  (∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2) ∧ List.Pairwise (fun x y => x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1) l

theorem Disjoint.tail {x : ℕ × ℕ} {l : List (ℕ × ℕ)} (h : Disjoint (x :: l)) : Disjoint l :=
  ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy), (List.pairwise_cons.mp h.2).2⟩

theorem Disjoint.sep {l : List (ℕ × ℕ)} (h : Disjoint l) {x y : ℕ × ℕ} (hx : x ∈ l) (hy : y ∈ l) :
    x = y ∨ x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1 := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hz, hpw⟩ := List.pairwise_cons.mp h.2
    rcases List.mem_cons.mp hx with rfl | hx'
    · rcases List.mem_cons.mp hy with rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr (hz y hy')
    · rcases List.mem_cons.mp hy with rfl | hy'
      · rcases hz x hx' with h' | h'
        · exact Or.inr (Or.inr h')
        · exact Or.inr (Or.inl h')
      · exact ih h.tail hx' hy'

/-- Every block lies on one side of the start of the block `x`. -/
theorem Disjoint.side_start {l : List (ℕ × ℕ)} (h : Disjoint l) {x : ℕ × ℕ} (hx : x ∈ l) :
    ∀ y ∈ l, x.1 ≤ y.1 ∨ y.1 + y.2 ≤ x.1 := by
  intro y hy
  rcases h.sep hx hy with rfl | h' | h'
  · left; rfl
  · left; omega
  · right; exact h'

/-- Every block lies on one side of the end of the block `x`. -/
theorem Disjoint.side_end {l : List (ℕ × ℕ)} (h : Disjoint l) {x : ℕ × ℕ} (hx : x ∈ l) :
    ∀ y ∈ l, x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1 + x.2 := by
  intro y hy
  rcases h.sep hx hy with rfl | h' | h'
  · right; rfl
  · left; exact h'
  · right; omega

theorem rowPerm_ge (l : List (ℕ × ℕ)) (hl : Disjoint l) {t : ℕ}
    (ht : ∀ x ∈ l, t ≤ x.1 ∨ x.1 + x.2 ≤ t) {a : ℕ} (ha : t ≤ a) : t ≤ rowPerm l a := by
  induction l with
  | nil => exact ha
  | cons x l ih =>
    have h1 := ih hl.tail (fun y hy => ht y (List.mem_cons_of_mem _ hy))
    have hg := (hl.1 x List.mem_cons_self).2
    have htx := ht x List.mem_cons_self
    simp only [rowPerm]
    by_cases hin : x.1 ≤ rowPerm l a ∧ rowPerm l a < x.1 + x.2
    · have := rowCyc_mem (g := x.2) hin.1 hin.2; omega
    · rw [rowCyc_out (by omega) hg]; exact h1

theorem rowPerm_lt (l : List (ℕ × ℕ)) (hl : Disjoint l) {s : ℕ}
    (hs : ∀ x ∈ l, s ≤ x.1 ∨ x.1 + x.2 ≤ s) {a : ℕ} (ha : a < s) : rowPerm l a < s := by
  induction l with
  | nil => exact ha
  | cons x l ih =>
    have h1 := ih hl.tail (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hg := (hl.1 x List.mem_cons_self).2
    have hsx := hs x List.mem_cons_self
    simp only [rowPerm]
    by_cases hin : x.1 ≤ rowPerm l a ∧ rowPerm l a < x.1 + x.2
    · have := rowCyc_mem (g := x.2) hin.1 hin.2; omega
    · rw [rowCyc_out (by omega) hg]; exact h1

theorem colPerm_ge (l : List (ℕ × ℕ)) (hl : Disjoint l) {t : ℕ}
    (ht : ∀ x ∈ l, t + 1 ≤ x.1 ∨ x.1 + x.2 ≤ t + 1) {b : ℕ} (hb : t ≤ b) : t ≤ colPerm l b := by
  induction l with
  | nil => exact hb
  | cons x l ih =>
    have h1 := ih hl.tail (fun y hy => ht y (List.mem_cons_of_mem _ hy))
    have hp := (hl.1 x List.mem_cons_self).1
    have hg := (hl.1 x List.mem_cons_self).2
    have htx := ht x List.mem_cons_self
    simp only [colPerm]
    by_cases hin : x.1 - 1 ≤ colPerm l b ∧ colPerm l b < x.1 + x.2 - 1
    · have := colCyc_mem hp hg hin.1 hin.2; omega
    · rw [colCyc_out hp (by omega) hg]; exact h1

theorem colPerm_lt (l : List (ℕ × ℕ)) (hl : Disjoint l) {s : ℕ}
    (hs : ∀ x ∈ l, s + 1 ≤ x.1 ∨ x.1 + x.2 ≤ s + 1) {b : ℕ} (hb : b < s) : colPerm l b < s := by
  induction l with
  | nil => exact hb
  | cons x l ih =>
    have h1 := ih hl.tail (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hp := (hl.1 x List.mem_cons_self).1
    have hg := (hl.1 x List.mem_cons_self).2
    have hsx := hs x List.mem_cons_self
    simp only [colPerm]
    by_cases hin : x.1 - 1 ≤ colPerm l b ∧ colPerm l b < x.1 + x.2 - 1
    · have := colCyc_mem hp hg hin.1 hin.2; omega
    · rw [colCyc_out hp (by omega) hg]; exact h1

theorem rowPerm_inj (l : List (ℕ × ℕ)) (hl : Disjoint l) {a b : ℕ}
    (h : rowPerm l a = rowPerm l b) : a = b := by
  induction l with
  | nil => exact h
  | cons x l ih => exact ih hl.tail (rowCyc_inj (hl.1 x List.mem_cons_self).2 h)

theorem colPerm_inj (l : List (ℕ × ℕ)) (hl : Disjoint l) {a b : ℕ}
    (h : colPerm l a = colPerm l b) : a = b := by
  induction l with
  | nil => exact h
  | cons x l ih =>
    exact ih hl.tail (colCyc_inj (hl.1 x List.mem_cons_self).1 (hl.1 x List.mem_cons_self).2 h)

/-- The moved matrix. -/
def moved (l : List (ℕ × ℕ)) (f : ℕ → ℕ → R) : ℕ → ℕ → R := fun a b => f (rowPerm l a) (colPerm l b)

theorem perm_zero_left (l : List (ℕ × ℕ)) (hl : Disjoint l) (f : ℕ → ℕ → R) {x : ℕ × ℕ}
    (hx : x ∈ l) (hz : ∀ a b, x.1 ≤ a → b + 1 < x.1 → f a b = 0) :
    ∀ a b, x.1 ≤ a → b + 1 < x.1 → moved l f a b = 0 := by
  intro a b ha hb
  have hblk := hl.side_start hx
  have hp := (hl.1 x hx).1
  have h1 := rowPerm_ge l hl hblk ha
  have h2 := colPerm_lt l hl (s := x.1 - 1) (fun y hy => by have := hblk y hy; omega)
    (b := b) (by omega)
  exact hz _ _ h1 (by omega)

theorem perm_zero_below (l : List (ℕ × ℕ)) (hl : Disjoint l) (f : ℕ → ℕ → R) {x : ℕ × ℕ}
    (hx : x ∈ l) (hz : ∀ a b, x.1 + x.2 ≤ a → b + 1 < x.1 + x.2 → f a b = 0) :
    ∀ a b, x.1 + x.2 ≤ a → b + 1 < x.1 + x.2 → moved l f a b = 0 := by
  intro a b ha hb
  have hblk := hl.side_end hx
  have hp := (hl.1 x hx).1
  have h1 := rowPerm_ge l hl hblk ha
  have h2 := colPerm_lt l hl (s := x.1 + x.2 - 1) (fun y hy => by have := hblk y hy; omega)
    (b := b) (by omega)
  exact hz _ _ h1 (by omega)

/-- Each block determinant changes only by a sign. -/
theorem win_perm_block_mem (I : Ideal R) (l : List (ℕ × ℕ)) (hl : Disjoint l) (f : ℕ → ℕ → R)
    {x : ℕ × ℕ} (hx : x ∈ l) :
    win (moved l f) x.1 (x.1 - 1) x.2 ∈ I ↔ win f x.1 (x.1 - 1) x.2 ∈ I := by
  have hp := (hl.1 x hx).1
  have hblk := hl.side_start hx
  have hblk' := hl.side_end hx
  refine win_perm_mem_iff I f (rowPerm l) (colPerm l) x.1 (x.1 - 1) x.2 ?_ ?_ ?_ ?_
  · intro i hi
    exact ⟨rowPerm_ge l hl hblk (by omega), rowPerm_lt l hl hblk' (by omega)⟩
  · intro i _ j _ h; have := rowPerm_inj l hl h; omega
  · intro j hj
    exact ⟨colPerm_ge l hl (t := x.1 - 1) (fun y hy => by have := hblk y hy; omega) (by omega),
      colPerm_lt l hl (s := x.1 - 1 + x.2) (fun y hy => by have := hblk' y hy; omega)
        (by omega)⟩
  · intro i _ j _ h; have := colPerm_inj l hl h; omega

/-- **The ordered chain, proper-corner convention.** -/
theorem win_chain_perm (I : Ideal R) (f : ℕ → ℕ → R) (l : List (ℕ × ℕ)) (o n : ℕ)
    (hl : Disjoint l) (hord : List.Pairwise (fun x y => x.1 < y.1) l)
    (hpos : ∀ x ∈ l, o + 1 ≤ x.1 ∧ x.1 + x.2 ≤ o + n)
    (hz1 : ∀ x ∈ l, ∀ a b, x.1 ≤ a → b + 1 < x.1 → f a b = 0)
    (hz2 : ∀ x ∈ l, ∀ a b, x.1 + x.2 ≤ a → b + 1 < x.1 + x.2 → f a b = 0)
    (hG : ∀ x ∈ l, win f x.1 (x.1 - 1) x.2 ∈ I) :
    win (moved l f) o o n * (l.map fun x => win (moved l f) x.1 x.1 (x.2 - 1)).prod -
      chainProd (moved l f) o n l ∈ I :=
  win_chain I (moved l f) l o n hord
    (fun x hx => ⟨(hl.1 x hx).2, (hpos x hx).1, (hpos x hx).2⟩)
    (fun x hx => perm_zero_left l hl f hx (hz1 x hx))
    (fun x hx => perm_zero_below l hl f hx (hz2 x hx))
    (fun x hx => (win_perm_block_mem I l hl f hx).mpr (hG x hx))

end SkewRibbonPeriod.Chain
