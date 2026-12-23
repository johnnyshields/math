-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/NumeratorProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/NumeratorProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/NumeratorProfile.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.ChainProfile
import SkewRibbonPeriod.Aligned.Conormal.ChainPerm

/-!
# Each conormal link numerator is the function of a connected sub-profile

Supports `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): "Each link
has an actual connected numerator.  For consecutive occurrences, retain all intervening regular
records, delete the last column of `G_i` and the first row of `G_{i+1}`, and nothing else.  Between
these deletions an old row pairs with the next old column; positive rows and the old weak
diagonals prove connectedness … At the left end keep the original first row and delete the first
row of the first component; at the right end delete the last component column and keep the
original column `0`."

* `Chain.win_reindex`: a window whose rows and columns are injectively relabeled onto the ranges
  of `ρ`, `κ` is, up to a sign, the determinant of `(f (ρ i) (κ j))`.
* `Chain.skip d a`: the increasing enumeration of `[a, a + k] \ {d}`.
* `Chain.chainList`: the numerators whose product is `chainProd`.
* `sub_schur`: rows `skip dr o` and columns `skip dc o'` of the bordered Jacobi--Trudi matrix of a
  profile, paired by weak diagonals (`r = c + 1`), rows (`r = c`), or linked block diagonals
  (`r = c + 2`), form the Jacobi--Trudi matrix of a profile.
* `chain_numerators`: every numerator of `Chain.win_chain_perm` on `jtFun P`, for linked disjoint
  occurrence blocks, is `±` the function of a profile whose beta lists are those of `P` on
  `skip dr o` and `skip dc o'`, translated.

Sorry-free.
-/

namespace SkewRibbonPeriod.Chain

open Matrix

variable {R : Type*} [CommRing R]

/-- **Relabeling a window.**  If the rows `σ (r + i)` and columns `τ (c + j)` of a window are
injective and lie in the ranges of `ρ`, `κ`, the window is a unit times
`det (f (ρ i) (κ j))`. -/
theorem win_reindex (f : ℕ → ℕ → R) (σ τ : ℕ → ℕ) (r c k : ℕ) (ρ κ : Fin k → ℕ)
    (hσ : ∀ i : Fin k, ∃ i' : Fin k, σ (r + i) = ρ i')
    (hτ : ∀ j : Fin k, ∃ j' : Fin k, τ (c + j) = κ j')
    (hσi : ∀ i < k, ∀ j < k, σ (r + i) = σ (r + j) → i = j)
    (hτi : ∀ i < k, ∀ j < k, τ (c + i) = τ (c + j) → i = j) :
    ∃ ε : ℤˣ, win (fun a b => f (σ a) (τ b)) r c k =
      ((ε : ℤ) : R) * (Matrix.of fun i j : Fin k => f (ρ i) (κ j)).det := by
  classical
  choose es hes using hσ
  choose et het using hτ
  have hesi : Function.Injective es := fun i j h => by
    have h1 : σ (r + i) = σ (r + j) := by rw [hes i, hes j, h]
    exact Fin.ext (hσi i i.2 j j.2 h1)
  have heti : Function.Injective et := fun i j h => by
    have h1 : τ (c + i) = τ (c + j) := by rw [het i, het j, h]
    exact Fin.ext (hτi i i.2 j j.2 h1)
  set eσ := Equiv.ofBijective es (Finite.injective_iff_bijective.mp hesi)
  set eτ := Equiv.ofBijective et (Finite.injective_iff_bijective.mp heti)
  have hM : (Matrix.of fun i j : Fin k => f (σ (r + i)) (τ (c + j))) =
      ((Matrix.of fun i j : Fin k => f (ρ i) (κ j)).submatrix eσ id).submatrix id eτ := by
    ext i j
    simp only [of_apply, submatrix_apply, id, eσ, eτ, Equiv.ofBijective_apply, hes, het]
  refine ⟨Equiv.Perm.sign eσ * Equiv.Perm.sign eτ, ?_⟩
  unfold win
  rw [hM, det_permute', det_permute]
  push_cast
  ring

/-- The increasing enumeration of `[a, a + k] \ {d}`. -/
def skip (d a j : ℕ) : ℕ := if a + j < d then a + j else a + j + 1

theorem skip_strictMono (d a : ℕ) : StrictMono (skip d a) := by
  intro i j h; unfold skip; split_ifs <;> omega

theorem skip_ge (d a j : ℕ) : a + j ≤ skip d a j := by unfold skip; split_ifs <;> omega

theorem skip_le (d a j : ℕ) : skip d a j ≤ a + j + 1 := by unfold skip; split_ifs <;> omega

theorem skip_ne (d a j : ℕ) : skip d a j ≠ d := by unfold skip; split_ifs <;> omega

/-- Every point of `[a, a + k] \ {d}` is enumerated by `skip d a` before `k`, when
`a ≤ d ≤ a + k`. -/
theorem exists_skip {d a k : ℕ} (hd1 : a ≤ d) (hd2 : d ≤ a + k) {v : ℕ} (hv1 : a ≤ v)
    (hv2 : v ≤ a + k) (hvd : v ≠ d) : ∃ j : Fin k, skip d a j = v := by
  by_cases h : v < d
  · exact ⟨⟨v - a, by omega⟩, by unfold skip; simp only; split_ifs <;> omega⟩
  · exact ⟨⟨v - a - 1, by omega⟩, by unfold skip; simp only; split_ifs <;> omega⟩

/-! ### Locating the moved rows and columns -/

theorem rowPerm_out (l : List (ℕ × ℕ)) (hl : Disjoint l) {a : ℕ}
    (ha : ∀ x ∈ l, a < x.1 ∨ x.1 + x.2 ≤ a) : rowPerm l a = a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [rowPerm]
    rw [ih hl.tail (fun y hy => ha y (List.mem_cons_of_mem _ hy))]
    exact rowCyc_out (ha x List.mem_cons_self) (hl.1 x List.mem_cons_self).2

theorem colPerm_out (l : List (ℕ × ℕ)) (hl : Disjoint l) {b : ℕ}
    (hb : ∀ x ∈ l, b + 1 < x.1 ∨ x.1 + x.2 - 1 ≤ b) : colPerm l b = b := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [colPerm]
    rw [ih hl.tail (fun y hy => hb y (List.mem_cons_of_mem _ hy))]
    exact colCyc_out (hl.1 x List.mem_cons_self).1 (hb x List.mem_cons_self)
      (hl.1 x List.mem_cons_self).2

/-- Inside one block, the composite row move is that block's move. -/
theorem rowPerm_of_mem (l : List (ℕ × ℕ)) (hl : Disjoint l) {x : ℕ × ℕ} (hx : x ∈ l) {a : ℕ}
    (ha1 : x.1 ≤ a) (ha2 : a < x.1 + x.2) : rowPerm l a = rowCyc x.1 x.2 a := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hz, hpw⟩ := List.pairwise_cons.mp hl.2
    simp only [rowPerm]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [rowPerm_out l hl.tail (fun y hy => by
        have := hz y hy; omega)]
    · rw [ih hl.tail hx']
      have hg := (hl.1 x hx).2
      have hm := rowCyc_mem (g := x.2) ha1 ha2
      have := hz x hx'
      exact rowCyc_out (by omega) (hl.1 z List.mem_cons_self).2

/-- Inside one block, the composite column move is that block's move. -/
theorem colPerm_of_mem (l : List (ℕ × ℕ)) (hl : Disjoint l) {x : ℕ × ℕ} (hx : x ∈ l) {b : ℕ}
    (hb1 : x.1 - 1 ≤ b) (hb2 : b < x.1 + x.2 - 1) : colPerm l b = colCyc x.1 x.2 b := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hz, hpw⟩ := List.pairwise_cons.mp hl.2
    have hx1 := (hl.1 x hx).1
    have hz1 := (hl.1 z List.mem_cons_self).1
    simp only [colPerm]
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [colPerm_out l hl.tail (fun y hy => by
        have := hz y hy; have := (hl.1 y (List.mem_cons_of_mem _ hy)).1; omega)]
    · rw [ih hl.tail hx']
      have hg := (hl.1 x hx).2
      have hm := colCyc_mem hx1 hg hb1 hb2
      have := hz x hx'
      exact colCyc_out hz1 (by omega) (hl.1 z List.mem_cons_self).2

theorem rowPerm_block_last (l : List (ℕ × ℕ)) (hl : Disjoint l) {x : ℕ × ℕ} (hx : x ∈ l) :
    rowPerm l (x.1 + x.2 - 1) = x.1 := by
  have hg := (hl.1 x hx).2
  rw [rowPerm_of_mem l hl hx (by omega) (by omega)]
  unfold rowCyc; split_ifs <;> omega

theorem colPerm_block_first (l : List (ℕ × ℕ)) (hl : Disjoint l) {x : ℕ × ℕ} (hx : x ∈ l) :
    colPerm l (x.1 - 1) = x.1 + x.2 - 2 := by
  have hg := (hl.1 x hx).2
  have hp := (hl.1 x hx).1
  rw [colPerm_of_mem l hl hx (by omega) (by omega)]
  unfold colCyc; split_ifs <;> omega

/-! ### The numerator list -/

/-- The consecutive numerators of `chainProd`, in order. -/
def chainList (f : ℕ → ℕ → R) : ℕ → ℕ → List (ℕ × ℕ) → List R
  | o, n, [] => [win f o o n]
  | o, n, x :: l => win f o o (x.1 + x.2 - 1 - o) :: chainList f x.1 (o + n - x.1) l

theorem chainProd_eq_prod (f : ℕ → ℕ → R) (o n : ℕ) (l : List (ℕ × ℕ)) :
    chainProd f o n l = (chainList f o n l).prod := by
  induction l generalizing o n with
  | nil => simp [chainProd, chainList]
  | cons x l ih => simp [chainProd, chainList, ih]

/-! ### A moved window is a window of the original matrix -/

/-- **A moved window.**  If the moved rows of the window `[o, o + k)` lie in `[o, o + k] \ {dr}`
and its moved columns in `[ac, ac + k] \ {dc}`, the window is a sign times the window of `f` on
those rows and columns. -/
theorem win_moved (L : List (ℕ × ℕ)) (hL : Disjoint L) (f : ℕ → ℕ → R) (o k dr ac dc : ℕ)
    (hdr : o ≤ dr ∧ dr ≤ o + k) (hdc : ac ≤ dc ∧ dc ≤ ac + k)
    (hrow : ∀ i < k, o ≤ rowPerm L (o + i) ∧ rowPerm L (o + i) ≤ o + k ∧ rowPerm L (o + i) ≠ dr)
    (hcol : ∀ j < k, ac ≤ colPerm L (o + j) ∧ colPerm L (o + j) ≤ ac + k ∧
      colPerm L (o + j) ≠ dc) :
    ∃ ε : ℤˣ, win (moved L f) o o k =
      ((ε : ℤ) : R) * (Matrix.of fun i j : Fin k => f (skip dr o i) (skip dc ac j)).det := by
  refine win_reindex f (rowPerm L) (colPerm L) o o k (fun i => skip dr o i)
    (fun j => skip dc ac j) (fun i => ?_) (fun j => ?_) ?_ ?_
  · obtain ⟨h1, h2, h3⟩ := hrow i i.2
    obtain ⟨i', hi'⟩ := exists_skip hdr.1 hdr.2 h1 h2 h3
    exact ⟨i', hi'.symm⟩
  · obtain ⟨h1, h2, h3⟩ := hcol j j.2
    obtain ⟨j', hj'⟩ := exists_skip hdc.1 hdc.2 h1 h2 h3
    exact ⟨j', hj'.symm⟩
  · intro i _ j _ h; have := rowPerm_inj L hL h; omega
  · intro i _ j _ h; have := colPerm_inj L hL h; omega

/-- Where a moved row lands: one below inside a block, the block start at its last row, and in
place outside every block. -/
theorem rowPerm_cases (L : List (ℕ × ℕ)) (hL : Disjoint L) (a : ℕ) :
    (∃ y ∈ L, y.1 ≤ a ∧ a + 1 < y.1 + y.2 ∧ rowPerm L a = a + 1) ∨
      (∃ y ∈ L, a + 1 = y.1 + y.2 ∧ rowPerm L a = y.1) ∨
      ((∀ y ∈ L, a < y.1 ∨ y.1 + y.2 ≤ a) ∧ rowPerm L a = a) := by
  by_cases h : ∃ y ∈ L, y.1 ≤ a ∧ a < y.1 + y.2
  · obtain ⟨y, hy, h1, h2⟩ := h
    rw [rowPerm_of_mem L hL hy h1 h2]
    unfold rowCyc
    by_cases h3 : a + 1 < y.1 + y.2
    · left; exact ⟨y, hy, h1, h3, by split_ifs <;> omega⟩
    · right; left
      exact ⟨y, hy, by omega, by split_ifs <;> omega⟩
  · simp only [not_exists, not_and, not_lt] at h
    right; right
    exact ⟨fun y hy => by have := h y hy; omega, rowPerm_out L hL fun y hy => by
      have := h y hy; omega⟩

/-- Where a moved column lands: the block's last column at its first, one left elsewhere inside
a block, and in place outside every block. -/
theorem colPerm_cases (L : List (ℕ × ℕ)) (hL : Disjoint L) (b : ℕ) :
    (∃ y ∈ L, b + 1 = y.1 ∧ colPerm L b = y.1 + y.2 - 2) ∨
      (∃ y ∈ L, y.1 ≤ b ∧ b + 1 < y.1 + y.2 ∧ colPerm L b = b - 1) ∨
      ((∀ y ∈ L, b + 1 < y.1 ∨ y.1 + y.2 - 1 ≤ b) ∧ colPerm L b = b) := by
  by_cases h : ∃ y ∈ L, y.1 - 1 ≤ b ∧ b < y.1 + y.2 - 1
  · obtain ⟨y, hy, h1, h2⟩ := h
    have hp := (hL.1 y hy).1
    rw [colPerm_of_mem L hL hy h1 h2]
    unfold colCyc
    by_cases h3 : b = y.1 - 1
    · left; exact ⟨y, hy, by omega, by split_ifs <;> omega⟩
    · right; left
      exact ⟨y, hy, by omega, by omega, by split_ifs <;> omega⟩
  · simp only [not_exists, not_and, not_lt] at h
    right; right
    refine ⟨fun y hy => ?_, colPerm_out L hL fun y hy => ?_⟩ <;>
    · have := h y hy; have := (hL.1 y hy).1; omega

/-! ### The three shapes of a chain numerator -/

/-- **A middle numerator** between consecutive occurrences `x`, `y`: rows `[x₁, y₁ + y₂) \ {y₁}`,
columns `[x₁ - 1, y₁ + y₂ - 1) \ {x₁ + x₂ - 2}`. -/
theorem win_moved_mid (L : List (ℕ × ℕ)) (hL : Disjoint L) (f : ℕ → ℕ → R) {x y : ℕ × ℕ}
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x.1 + x.2 ≤ y.1)
    (hz : ∀ z ∈ L, z = x ∨ z = y ∨ z.1 + z.2 ≤ x.1 ∨ y.1 + y.2 ≤ z.1) :
    ∃ ε : ℤˣ, win (moved L f) x.1 x.1 (y.1 + y.2 - 1 - x.1) =
      ((ε : ℤ) : R) * (Matrix.of fun i j : Fin (y.1 + y.2 - 1 - x.1) =>
        f (skip y.1 x.1 i) (skip (x.1 + x.2 - 2) (x.1 - 1) j)).det := by
  have hx1 := hL.1 x hx
  have hy1 := hL.1 y hy
  refine win_moved L hL f _ _ _ _ _ (by omega) (by omega) (fun i hi => ?_) (fun j hj => ?_)
  · rcases rowPerm_cases L hL (x.1 + i) with ⟨z, hzL, h1, h2, h3⟩ | ⟨z, hzL, h1, h3⟩ | ⟨h1, h3⟩
    · rw [h3]
      rcases hz z hzL with rfl | rfl | h | h <;> omega
    · rw [h3]
      have := hL.1 z hzL
      rcases hz z hzL with rfl | rfl | h | h <;> omega
    · rw [h3]
      have := h1 y hy
      omega
  · rcases colPerm_cases L hL (x.1 + j) with ⟨z, hzL, h1, h3⟩ | ⟨z, hzL, h1, h2, h3⟩ | ⟨h1, h3⟩
    · rw [h3]
      have := hL.1 z hzL
      rcases hz z hzL with rfl | rfl | h | h <;> omega
    · rw [h3]
      rcases hz z hzL with rfl | rfl | h | h <;> omega
    · rw [h3]
      have := h1 x hx
      omega

/-- **The first numerator**, from a start `o` before every occurrence to the first occurrence
`y`: rows `[o, y₁ + y₂) \ {y₁}`, all columns `[o, y₁ + y₂ - 1)`. -/
theorem win_moved_first (L : List (ℕ × ℕ)) (hL : Disjoint L) (f : ℕ → ℕ → R) {o : ℕ}
    {y : ℕ × ℕ} (hy : y ∈ L) (hoy : o + 1 ≤ y.1)
    (hz : ∀ z ∈ L, z = y ∨ y.1 + y.2 ≤ z.1) :
    ∃ ε : ℤˣ, win (moved L f) o o (y.1 + y.2 - 1 - o) =
      ((ε : ℤ) : R) * (Matrix.of fun i j : Fin (y.1 + y.2 - 1 - o) =>
        f (skip y.1 o i) (skip (y.1 + y.2 - 1) o j)).det := by
  have hy1 := hL.1 y hy
  refine win_moved L hL f _ _ _ _ _ (by omega) (by omega) (fun i hi => ?_) (fun j hj => ?_)
  · rcases rowPerm_cases L hL (o + i) with ⟨z, hzL, h1, h2, h3⟩ | ⟨z, hzL, h1, h3⟩ | ⟨h1, h3⟩
    · rw [h3]
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      have := hL.1 z hzL
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      have := h1 y hy
      omega
  · rcases colPerm_cases L hL (o + j) with ⟨z, hzL, h1, h3⟩ | ⟨z, hzL, h1, h2, h3⟩ | ⟨h1, h3⟩
    · rw [h3]
      have := hL.1 z hzL
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      omega

/-- **The last numerator**, from the last occurrence `x` to the end `o + n` of the source:
all rows `[x₁, o + n)`, columns `[x₁ - 1, o + n - 1) \ {x₁ + x₂ - 2}`. -/
theorem win_moved_last (L : List (ℕ × ℕ)) (hL : Disjoint L) (f : ℕ → ℕ → R) {E : ℕ}
    {x : ℕ × ℕ} (hx : x ∈ L) (hxE : x.1 + x.2 ≤ E)
    (hz : ∀ z ∈ L, z = x ∨ z.1 + z.2 ≤ x.1) :
    ∃ ε : ℤˣ, win (moved L f) x.1 x.1 (E - x.1) =
      ((ε : ℤ) : R) * (Matrix.of fun i j : Fin (E - x.1) =>
        f (skip E x.1 i) (skip (x.1 + x.2 - 2) (x.1 - 1) j)).det := by
  have hx1 := hL.1 x hx
  refine win_moved L hL f _ _ _ _ _ (by omega) (by omega) (fun i hi => ?_) (fun j hj => ?_)
  · rcases rowPerm_cases L hL (x.1 + i) with ⟨z, hzL, h1, h2, h3⟩ | ⟨z, hzL, h1, h3⟩ | ⟨h1, h3⟩
    · rw [h3]
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      have := hL.1 z hzL
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      omega
  · rcases colPerm_cases L hL (x.1 + j) with ⟨z, hzL, h1, h3⟩ | ⟨z, hzL, h1, h2, h3⟩ | ⟨h1, h3⟩
    · rw [h3]
      have := hL.1 z hzL
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      rcases hz z hzL with rfl | h <;> omega
    · rw [h3]
      have := h1 x hx
      omega

end SkewRibbonPeriod.Chain

namespace SkewRibbonPeriod

open SkewGluing Matrix

/-- **Strictly decreasing connected lists are a profile.**  Translated so that the last column
label is zero, lists `ξ`, `ζ` with `ζ_j ≤ ξ_{j+1}` and a nonempty last row are the beta lists of a
profile, whose function is the Jacobi--Trudi determinant of the lists. -/
theorem exists_profile_of_lists {k : ℕ} (ξ ζ : Fin (k + 1) → ℤ) (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hlink : ∀ j : Fin k, ζ j.castSucc ≤ ξ j.succ)
    (hlast : ζ (Fin.last k) < ξ (Fin.last k)) :
    ∃ Pr : Profile k, (∀ i, Pr.xi i = ξ i - ζ (Fin.last k)) ∧
      (∀ i, Pr.zeta i = ζ i - ζ (Fin.last k)) ∧
      Pr.schur = (Matrix.of fun i j : Fin (k + 1) => hh (ξ i - ζ j)).det := by
  set c := ζ (Fin.last k)
  let B : Profile.BetaPair k :=
    { xi := fun i => ξ i - c
      zeta := fun i => ζ i - c
      xi_strictAnti := fun a b h => by have := hξ h; show ξ _ - c < ξ _ - c; omega
      zeta_strictAnti := fun a b h => by have := hζ h; show ζ _ - c < ζ _ - c; omega
      zeta_last := by simp [c]
      zeta_le_xi_succ := fun j => by have := hlink j; show ζ _ - c ≤ ξ _ - c; omega
      xi_last_pos := by show 0 < ξ (Fin.last k) - c; omega }
  set Pr := Profile.equivBetaPair.symm B
  have hB : Profile.equivBetaPair Pr = B := Equiv.apply_symm_apply _ _
  have hxi : Pr.xi = B.xi := by
    have := congrArg Profile.BetaPair.xi hB; exact this
  have hzeta : Pr.zeta = B.zeta := by
    have := congrArg Profile.BetaPair.zeta hB; exact this
  refine ⟨Pr, fun i => by rw [hxi], fun i => by rw [hzeta], ?_⟩
  unfold Profile.schur
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [of_apply, of_apply, hxi, hzeta]
  show hh ((ξ i - c) - (ζ j - c)) = hh (ξ i - ζ j)
  congr 1
  ring

/-- The row beta list of a profile, indexed by `ℕ`. -/
def xN {n : ℕ} (P : Profile n) (a : ℕ) : ℤ := if h : a < n + 1 then P.xi ⟨a, h⟩ else 0

/-- The column beta list of a profile, indexed by `ℕ`. -/
def zN {n : ℕ} (P : Profile n) (b : ℕ) : ℤ := if h : b < n + 1 then P.zeta ⟨b, h⟩ else 0

theorem jtFun_eq_xN {n : ℕ} (P : Profile n) {a b : ℕ} (ha : a ≤ n) (hb : b ≤ n) :
    jtFun P a b = hh (xN P a - zN P b) := by
  unfold jtFun xN zN
  rw [dif_pos ⟨by omega, by omega⟩, dif_pos (by omega), dif_pos (by omega)]

theorem xN_lt {n : ℕ} (P : Profile n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    xN P b < xN P a := by
  unfold xN
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact P.xi_strictAnti (show (⟨a, by omega⟩ : Fin (n + 1)) < ⟨b, by omega⟩ from hab)

theorem zN_lt {n : ℕ} (P : Profile n) {a b : ℕ} (hab : a < b) (hb : b ≤ n) :
    zN P b < zN P a := by
  unfold zN
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact P.zeta_strictAnti (show (⟨a, by omega⟩ : Fin (n + 1)) < ⟨b, by omega⟩ from hab)

theorem zN_le_xN_succ {n : ℕ} (P : Profile n) {c : ℕ} (hc : c + 1 ≤ n) :
    zN P c ≤ xN P (c + 1) := by
  unfold xN zN
  rw [dif_pos (by omega), dif_pos (by omega)]
  exact P.zeta_le_xi_succ ⟨c, by omega⟩

theorem zN_lt_xN {n : ℕ} (P : Profile n) {c : ℕ} (hc : c ≤ n) : zN P c < xN P c := by
  unfold xN zN
  rw [dif_pos (by omega), dif_pos (by omega)]
  have := P.xi_sub_zeta ⟨c, by omega⟩
  have := P.r_pos ⟨c, by omega⟩
  omega

/-- **A skip window of the bordered Jacobi--Trudi matrix is a profile function.**  If every
retained column `c` pairs with the next retained row at `c + 1`, or at `c + 2` across a linked
diagonal, and the last retained row is nonempty, the window is the function of the profile with
the retained beta lists. -/
theorem jt_window_profile {n : ℕ} (P : Profile n) (dr o dc ac m : ℕ)
    (hr : Chain.skip dr o m ≤ n) (hc : Chain.skip dc ac m ≤ n)
    (hpair : ∀ j < m, Chain.skip dr o (j + 1) = Chain.skip dc ac j + 1 ∨
      (Chain.skip dr o (j + 1) = Chain.skip dc ac j + 2 ∧
        zN P (Chain.skip dc ac j) ≤ xN P (Chain.skip dc ac j + 2)))
    (hlast : zN P (Chain.skip dc ac m) < xN P (Chain.skip dr o m)) :
    ∃ Pr : Profile m,
      (∀ i : Fin (m + 1), Pr.xi i = xN P (Chain.skip dr o i) - zN P (Chain.skip dc ac m)) ∧
      (∀ i : Fin (m + 1), Pr.zeta i = zN P (Chain.skip dc ac i) - zN P (Chain.skip dc ac m)) ∧
      Pr.schur = (Matrix.of fun i j : Fin (m + 1) =>
        jtFun P (Chain.skip dr o i) (Chain.skip dc ac j)).det := by
  have hrm : ∀ i : Fin (m + 1), Chain.skip dr o i ≤ n := fun i =>
    le_trans ((Chain.skip_strictMono dr o).monotone (by omega : (i : ℕ) ≤ m)) hr
  have hcm : ∀ j : Fin (m + 1), Chain.skip dc ac j ≤ n := fun j =>
    le_trans ((Chain.skip_strictMono dc ac).monotone (by omega : (j : ℕ) ≤ m)) hc
  obtain ⟨Pr, h1, h2, h3⟩ := exists_profile_of_lists (fun i : Fin (m + 1) => xN P (Chain.skip dr o i))
    (fun j : Fin (m + 1) => zN P (Chain.skip dc ac j))
    (fun a b hab => xN_lt P (Chain.skip_strictMono dr o hab) (hrm b))
    (fun a b hab => zN_lt P (Chain.skip_strictMono dc ac hab) (hcm b))
    (fun j => by
      simp only [Fin.val_castSucc, Fin.val_succ]
      have hsucc := hrm j.succ
      simp only [Fin.val_succ] at hsucc
      rcases hpair j j.2 with h | ⟨h, h'⟩
      · rw [h]; exact zN_le_xN_succ P (by omega)
      · rw [h]; exact h')
    (by simpa using hlast)
  refine ⟨Pr, fun i => by rw [h1]; simp, fun i => by rw [h2]; simp, ?_⟩
  rw [h3]
  congr 1
  refine Matrix.ext fun i j => ?_
  rw [of_apply, of_apply, jtFun_eq_xN P (hrm i) (hcm j)]

/-- **The moved source is the source up to sign.** -/
theorem win_moved_full {n : ℕ} (P : Profile n) (L : List (ℕ × ℕ)) (hL : Chain.Disjoint L)
    (hpos : ∀ x ∈ L, x.1 + x.2 ≤ n + 1) :
    ∃ ε : ℤˣ, Chain.win (Chain.moved L (jtFun P)) 0 0 (n + 1) = ((ε : ℤ) : Lambda) * P.schur := by
  have he : ∀ x ∈ L, n + 1 ≤ x.1 ∨ x.1 + x.2 ≤ n + 1 := fun x hx => Or.inr (hpos x hx)
  obtain ⟨ε, hε⟩ := Chain.win_reindex (jtFun P) (Chain.rowPerm L) (Chain.colPerm L) 0 0 (n + 1)
    (fun i : Fin (n + 1) => (i : ℕ)) (fun j : Fin (n + 1) => (j : ℕ))
    (fun i => ⟨⟨Chain.rowPerm L (0 + i), by
      have := Chain.rowPerm_lt L hL he (a := 0 + i) (by omega); omega⟩, rfl⟩)
    (fun j => ⟨⟨Chain.colPerm L (0 + j), by
      have := Chain.colPerm_lt L hL (s := n + 1) (fun x hx => Or.inr (by have := hpos x hx; omega))
        (b := 0 + j) (by omega); omega⟩, rfl⟩)
    (fun i _ j _ h => by have := Chain.rowPerm_inj L hL h; omega)
    (fun i _ j _ h => by have := Chain.colPerm_inj L hL h; omega)
  refine ⟨ε, ?_⟩
  have hfull : (Matrix.of fun i j : Fin (n + 1) => jtFun P i j).det = P.schur := by
    rw [← win_jtFun_full]; unfold Chain.win; simp only [zero_add]
  rw [← hfull]
  exact hε

/-- **The conormal chain of a whole profile.**  For an ordered list of disjoint connected blocks
of the proper matrix of `P`, each with block determinant divisible by `Q`, the moved source times
the moved proper corners is congruent modulo `Q` to the product of the chain numerators. -/
theorem jt_chain {n : ℕ} (P : Profile n) (Q : Lambda) (L : List (ℕ × ℕ))
    (hL : ∀ x ∈ L, ∃ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e ∧
      x = ((s : ℕ) + 1, (e : ℕ) - s + 1))
    (hdisj : Chain.Disjoint L) (hord : L.Pairwise fun x y => x.1 < y.1)
    (hQ : ∀ x ∈ L, Q ∣ Chain.win (jtFun P) x.1 (x.1 - 1) x.2) :
    Q ∣ Chain.win (Chain.moved L (jtFun P)) 0 0 (n + 1) *
        (L.map fun x => Chain.win (Chain.moved L (jtFun P)) x.1 x.1 (x.2 - 1)).prod -
      (Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L).prod := by
  rw [← Chain.chainProd_eq_prod, ← Ideal.mem_span_singleton]
  refine Chain.win_chain_perm _ (jtFun P) L 0 (n + 1) hdisj hord (fun x hx => ?_)
    (fun x hx a b ha hb => ?_) (fun x hx a b ha hb => ?_)
    (fun x hx => Ideal.mem_span_singleton.mpr (hQ x hx))
  · obtain ⟨s, e, hbl, rfl⟩ := hL x hx
    have := hbl.le
    have := e.2
    simp only
    omega
  · obtain ⟨s, e, hbl, rfl⟩ := hL x hx
    exact jtFun_zero_left P hbl ha hb
  · obtain ⟨s, e, hbl, rfl⟩ := hL x hx
    have := hbl.le
    exact jtFun_zero_below P hbl (by simp only at ha; omega) (by simp only at hb; omega)

/-- A linked block diagonal in `ℕ` indices. -/
theorem IsBlock.linkedN {n : ℕ} {P : Profile n} {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {c : ℕ} (h1 : (s : ℕ) ≤ c)
    (h2 : c < e) : zN P c ≤ xN P (c + 2) := by
  have h := hb.linked c (by omega) h1 h2
  simp only [Function.comp_apply] at h
  unfold xN zN
  rw [dif_pos (by omega), dif_pos (by omega)]
  convert h using 2 <;> exact Fin.ext (by simp)

/-- The pairing condition of `jt_window_profile` inside one block. -/
theorem pair_of_block {n : ℕ} {P : Profile n} {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {r c : ℕ}
    (h : r = c + 1 ∨ (r = c + 2 ∧ (s : ℕ) ≤ c ∧ c < e)) :
    r = c + 1 ∨ (r = c + 2 ∧ zN P c ≤ xN P (c + 2)) := by
  rcases h with h | ⟨h, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, hb.linkedN h1 h2⟩

/-- The pairing condition of `jt_window_profile` across two blocks. -/
theorem pair_of_blocks {n : ℕ} {P : Profile n} {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') {r c : ℕ}
    (h : r = c + 1 ∨ (r = c + 2 ∧ (s : ℕ) ≤ c ∧ c < e) ∨ (r = c + 2 ∧ (s' : ℕ) ≤ c ∧ c < e')) :
    r = c + 1 ∨ (r = c + 2 ∧ zN P c ≤ xN P (c + 2)) := by
  rcases h with h | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, hb.linkedN h1 h2⟩
  · exact Or.inr ⟨h, hb'.linkedN h1 h2⟩

/-- The last retained row of a numerator ending at a block is nonempty. -/
theorem IsBlock.last_lt {n : ℕ} {P : Profile n} {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) {r : ℕ}
    (h : r = e ∨ (r = e + 1 ∧ (s : ℕ) < e)) : zN P e < xN P r := by
  rcases h with rfl | ⟨rfl, hse⟩
  · exact zN_lt_xN P (by omega)
  · have h1 := hb.linkedN (c := e - 1) (by omega) (by omega)
    have h2 := zN_lt P (show (e : ℕ) - 1 < e by omega) (by omega)
    rw [show (e : ℕ) - 1 + 2 = e + 1 by omega] at h1
    omega

/-- **The first numerator is a profile function**: rows `[0, e' + 2) \ {s' + 1}`, columns
`[0, e' + 1)`, before the first block `s'..e'`. -/
theorem first_numerator_profile {n : ℕ} (P : Profile n) {s' e' : Fin n}
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') :
    ∃ Pr : Profile e',
      (∀ i : Fin (e' + 1), Pr.xi i =
        xN P (Chain.skip (s' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) ∧
      (∀ i : Fin (e' + 1), Pr.zeta i =
        zN P (Chain.skip (e' + 1) 0 i) - zN P (Chain.skip (e' + 1) 0 e')) ∧
      Pr.schur = (Matrix.of fun i j : Fin (e' + 1) =>
        jtFun P (Chain.skip (s' + 1) 0 i) (Chain.skip (e' + 1) 0 j)).det := by
  have hle := hb'.le
  have he := e'.2
  refine jt_window_profile P _ _ _ _ _ ?_ ?_ (fun j hj => pair_of_block hb' ?_) ?_
  · unfold Chain.skip; split_ifs <;> omega
  · unfold Chain.skip; split_ifs <;> omega
  · unfold Chain.skip; split_ifs <;> omega
  · rw [show Chain.skip ((e' : ℕ) + 1) 0 e' = e' by unfold Chain.skip; split_ifs <;> omega]
    exact hb'.last_lt (by unfold Chain.skip; split_ifs <;> omega)

/-- **A middle numerator is a profile function**: rows `[s + 1, e' + 2) \ {s' + 1}`, columns
`[s, e' + 1) \ {e}`, between consecutive blocks `s..e` and `s'..e'`. -/
theorem mid_numerator_profile {n : ℕ} (P : Profile n) {s e s' e' : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e)
    (hb' : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s' e') (hlt : (e : ℕ) < s') :
    ∃ Pr : Profile (e' - s - 1),
      (∀ i : Fin (e' - s - 1 + 1), Pr.xi i =
        xN P (Chain.skip (s' + 1) (s + 1) i) - zN P (Chain.skip e s (e' - s - 1))) ∧
      (∀ i : Fin (e' - s - 1 + 1), Pr.zeta i =
        zN P (Chain.skip e s i) - zN P (Chain.skip e s (e' - s - 1))) ∧
      Pr.schur = (Matrix.of fun i j : Fin (e' - s - 1 + 1) =>
        jtFun P (Chain.skip (s' + 1) (s + 1) i) (Chain.skip e s j)).det := by
  have hle := hb.le
  have hle' := hb'.le
  have he := e'.2
  refine jt_window_profile P _ _ _ _ _ ?_ ?_ (fun j hj => pair_of_blocks hb hb' ?_) ?_
  · unfold Chain.skip; split_ifs <;> omega
  · unfold Chain.skip; split_ifs <;> omega
  · unfold Chain.skip; split_ifs <;> omega
  · rw [show Chain.skip (e : ℕ) s (e' - s - 1) = e' by unfold Chain.skip; split_ifs <;> omega]
    exact hb'.last_lt (by unfold Chain.skip; split_ifs <;> omega)

/-- **The last numerator is a profile function**: rows `[s + 1, n + 1)`, columns
`[s, n + 1) \ {e}`, after the last block `s..e`. -/
theorem last_numerator_profile {n : ℕ} (P : Profile n) {s e : Fin n}
    (hb : IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e) :
    ∃ Pr : Profile (n - s - 1),
      (∀ i : Fin (n - s - 1 + 1), Pr.xi i =
        xN P (Chain.skip (n + 1) (s + 1) i) - zN P (Chain.skip e s (n - s - 1))) ∧
      (∀ i : Fin (n - s - 1 + 1), Pr.zeta i =
        zN P (Chain.skip e s i) - zN P (Chain.skip e s (n - s - 1))) ∧
      Pr.schur = (Matrix.of fun i j : Fin (n - s - 1 + 1) =>
        jtFun P (Chain.skip (n + 1) (s + 1) i) (Chain.skip e s j)).det := by
  have hle := hb.le
  have he := e.2
  refine jt_window_profile P _ _ _ _ _ ?_ ?_ (fun j hj => pair_of_block hb ?_) ?_
  · unfold Chain.skip; split_ifs <;> omega
  · unfold Chain.skip; split_ifs <;> omega
  · unfold Chain.skip; split_ifs <;> omega
  · rw [show Chain.skip (e : ℕ) s (n - s - 1) = n by unfold Chain.skip; split_ifs <;> omega,
      show Chain.skip (n + 1) ((s : ℕ) + 1) (n - s - 1) = n by
        unfold Chain.skip; split_ifs <;> omega]
    exact zN_lt_xN P le_rfl

theorem det_of_congr {k k' : ℕ} (h : k = k') (g g' : ℕ → ℕ → Lambda)
    (hg : ∀ i j, i < k → j < k → g i j = g' i j) :
    (Matrix.of fun i j : Fin k => g i j).det = (Matrix.of fun i j : Fin k' => g' i j).det := by
  subst h
  congr 1
  exact Matrix.ext fun i j => hg i j i.2 j.2

/-- Blocks of a list of occurrences. -/
def BlockList {n : ℕ} (P : Profile n) (L : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ L, ∃ s e : Fin n, IsBlock (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) s e ∧
    x = ((s : ℕ) + 1, (e : ℕ) - s + 1)

/-- The numerators after an occurrence `x` are profile functions up to sign. -/
theorem numerators_after {n : ℕ} (P : Profile n) (L : List (ℕ × ℕ)) (hL : BlockList P L)
    (hdisj : Chain.Disjoint L) :
    ∀ (l : List (ℕ × ℕ)) (x : ℕ × ℕ), x ∈ L → (∀ z ∈ L, z ∈ l ∨ z = x ∨ z.1 + z.2 ≤ x.1) →
      l.Pairwise (fun a b => a.1 < b.1) → (∀ y ∈ l, x.1 + x.2 ≤ y.1) → (∀ y ∈ l, y ∈ L) →
      ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) x.1 (n + 1 - x.1) l,
        ∃ (m : ℕ) (Pr : Profile m) (ε : ℤˣ), N = ((ε : ℤ) : Lambda) * Pr.schur := by
  intro l
  induction l with
  | nil =>
    intro x hx hz _ _ _ N hN
    simp only [Chain.chainList, List.mem_singleton] at hN
    subst hN
    obtain ⟨s, e, hb, rfl⟩ := hL x hx
    have hle := hb.le
    have he := e.2
    obtain ⟨ε, hε⟩ := Chain.win_moved_last L hdisj (jtFun P) (E := n + 1) hx
      (by simp only; omega) (fun z hzL => by
        rcases hz z hzL with h | h | h
        · simp at h
        · exact Or.inl h
        · exact Or.inr h)
    obtain ⟨Pr, -, -, hPr⟩ := last_numerator_profile P hb
    refine ⟨_, Pr, ε, ?_⟩
    rw [hε, hPr]
    congr 1
    refine det_of_congr (by omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
        (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
    unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
  | cons y l ih =>
    intro x hx hz hpw hafter hsub N hN
    obtain ⟨hy, hpw'⟩ := List.pairwise_cons.mp hpw
    have hyL := hsub y List.mem_cons_self
    have hxy := hafter y List.mem_cons_self
    simp only [Chain.chainList, List.mem_cons] at hN
    have hyz : ∀ z ∈ l, y.1 + y.2 ≤ z.1 := fun z hzl => by
      have hzL := hsub z (List.mem_cons_of_mem _ hzl)
      have hlt := hy z hzl
      rcases hdisj.sep hyL hzL with h | h | h
      · subst h; omega
      · exact h
      · have := (hdisj.1 y hyL).2; omega
    rcases hN with rfl | hN
    · obtain ⟨s, e, hb, rfl⟩ := hL x hx
      obtain ⟨s', e', hb', rfl⟩ := hL y hyL
      have hle := hb.le
      have hle' := hb'.le
      simp only at hxy
      obtain ⟨ε, hε⟩ := Chain.win_moved_mid L hdisj (jtFun P) hx hyL (by simp only; omega)
        (fun z hzL => by
          rcases hz z hzL with h | h | h
          · rcases List.mem_cons.mp h with h | h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (hyz z h)))
          · exact Or.inl h
          · exact Or.inr (Or.inr (Or.inl h)))
      obtain ⟨Pr, -, -, hPr⟩ := mid_numerator_profile P hb hb' (by omega)
      refine ⟨_, Pr, ε, ?_⟩
      rw [hε, hPr]
      congr 1
      refine det_of_congr (by omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
        (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
      unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
    · have hxn : x.1 + (n + 1 - x.1) - y.1 = n + 1 - y.1 := by
        obtain ⟨s, e, hb, rfl⟩ := hL x hx
        have := e.2
        simp only
        omega
      rw [hxn] at hN
      refine ih y hyL (fun z hzL => ?_) hpw' hyz (fun z hzl => hsub z (List.mem_cons_of_mem _ hzl))
        N hN
      rcases hz z hzL with h | h | h
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
      · subst h; exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inr (by omega))

/-- **Every chain numerator is a connected profile function up to sign.**  For an ordered list of
disjoint blocks of the proper matrix of `P`, every factor of the chain product of
`jt_chain` is `±` the skew Schur function of a profile. -/
theorem chain_numerators {n : ℕ} (P : Profile n) (L : List (ℕ × ℕ)) (hL : BlockList P L)
    (hdisj : Chain.Disjoint L) (hord : L.Pairwise fun x y => x.1 < y.1) :
    ∀ N ∈ Chain.chainList (Chain.moved L (jtFun P)) 0 (n + 1) L,
      ∃ (m : ℕ) (Pr : Profile m) (ε : ℤˣ), N = ((ε : ℤ) : Lambda) * Pr.schur := by
  intro N hN
  cases L with
  | nil =>
    simp only [Chain.chainList, List.mem_singleton] at hN
    subst hN
    obtain ⟨ε, hε⟩ := win_moved_full P [] hdisj (by simp)
    exact ⟨n, P, ε, hε⟩
  | cons y l =>
    obtain ⟨hy, hpw'⟩ := List.pairwise_cons.mp hord
    have hyL : y ∈ y :: l := List.mem_cons_self
    have hyz : ∀ z ∈ l, y.1 + y.2 ≤ z.1 := fun z hzl => by
      have hzL := List.mem_cons_of_mem y hzl
      have hlt := hy z hzl
      rcases hdisj.sep hyL hzL with h | h | h
      · subst h; omega
      · exact h
      · have := (hdisj.1 y hyL).2; omega
    simp only [Chain.chainList, List.mem_cons] at hN
    rcases hN with rfl | hN
    · obtain ⟨s', e', hb', rfl⟩ := hL y hyL
      have hle' := hb'.le
      obtain ⟨ε, hε⟩ := Chain.win_moved_first _ hdisj (jtFun P) (o := 0) hyL
        (by simp only; omega) (fun z hzL => by
          rcases List.mem_cons.mp hzL with h | h
          · exact Or.inl h
          · exact Or.inr (hyz z h))
      obtain ⟨Pr, -, -, hPr⟩ := first_numerator_profile P hb'
      refine ⟨_, Pr, ε, ?_⟩
      rw [hε, hPr]
      congr 1
      refine det_of_congr (by omega) (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j))
        (fun i j => jtFun P (Chain.skip _ _ i) (Chain.skip _ _ j)) fun i j hi hj => ?_
      unfold Chain.skip; dsimp only; split_ifs <;> (congr 1 <;> omega)
    · rw [show 0 + (n + 1) - y.1 = n + 1 - y.1 by omega] at hN
      refine numerators_after P (y :: l) hL hdisj l y hyL (fun z hzL => ?_) hpw' hyz
        (fun z hzl => List.mem_cons_of_mem _ hzl) N hN
      rcases List.mem_cons.mp hzL with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h

end SkewRibbonPeriod
