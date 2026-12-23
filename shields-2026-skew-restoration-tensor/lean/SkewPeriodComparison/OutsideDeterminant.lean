-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OutsideDeterminant.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OutsideDeterminant.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OutsideDeterminant.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Sort
import CornerGluing.ConnectedSchur
import CornerGluing.DiagramSchur
import CornerGluing.InteriorProfile
import CornerGluing.ProfileDiscrete

/-!
# The outside determinant of a connected skew diagram

Formalizes `shields-2026-skew-period-comparison.tex`, «Complete two-window ribbon recognition»
(`sec:recovered-recognition`, `eq:oo-outside` in the proof of `lem:oo-window-construction`).

A connected skew diagram is encoded by its profile, whose beta lists `ξ`, `ζ` are the contents
bounding its rows: row `i` occupies the contents `[ζ_i, ξ_i)`.  Write `Ξ`, `Ζ` for the two beta
sets.  The cutting strip is the ribbon whose cut set is `S = Ξ ∩ Ζ`; its sources are
`U = Ζ ∖ Ξ` and its sinks `W = Ξ ∖ Ζ`.  The strip section on the half-open content interval
`[u, w)` has Schur function `stripSchur h S u w`: `1` on an empty interval, `0` on a negative
one, and otherwise the Jacobi--Trudi determinant of that ribbon (`stripSchur_eq_setDet`), which
is the Schur function of an actual connected ribbon diagram (`stripSchur_eq_cellSchur`).  The
paper's closed interval `𝒯[u, v]` is `[u, v + 1)` here.

* `setDet`: the determinant `det (f x_i z_j)` over two finite sets read in increasing order.
* `setDet_pivot`: eliminating a common element `s` of the row and column sets.
* `stripSchur_pivot`: the strip identity that makes each elimination step close.
* `setDet_eq_outside`: `det (h_{x - z})_{x ∈ Ξ, z ∈ Ζ} = det (s_{𝒯[z, x)})_{x ∈ W, z ∈ U}`.
* `schur_eq_outside`, `cellSchur_eq_outside`: **the outside determinant** `eq:oo-outside` for
  every connected skew diagram, `s_X = det (s_{𝒯[u_i, w_j)})`.
* `mem_sources`, `mem_sinks`: when every content diagonal meets at most two rows (`HeightTwo`,
  the paper's height-two band condition), `U` is `0` together with the band entrances and `W`
  is `ξ₀` together with one past each band exit, the `u_i`, `v_j + 1` of the paper.
  `schur_eq_outside_bands` is `eq:oo-outside` in that form.
* `cellSchur_eq_outside_discrete`: the discrete-interior case consumed by
  `lem:two-window-recognition` and `thm:ordinary-probes`.
* `stripSchur_eq_cellSchur`: each entry is the Schur function of an actual ribbon.

The arithmetic placement of the bands (content starts `α_i = a ∑_{j<i} k_j`, common span `m`) is
a hypothesis on `U`, `W` and is not imposed here; the identity holds for every connected skew
diagram.

Sorry-free.
-/

namespace SkewPeriodComparison
namespace OutsideDeterminant

open Finset

section Strip

variable {R : Type*} [CommRing R] (h : ℤ → R)

/-- The ribbon recursion over a descending cut list: cutting at the largest cut `k` below `r`
multiplies the part below `k` by `h_{r - k}` and subtracts the merged ribbon. -/
def ribList (c : ℤ) : ℤ → List ℤ → R
  | r, [] => h (r - c)
  | r, k :: l => ribList c k l * h (r - k) - ribList c r l

/-- Splitting a descending cut list at an inserted cut `s`. -/
theorem ribList_split (c s : ℤ) (lL : List ℤ) :
    ∀ (lR : List ℤ) (r : ℤ), ribList h c r (lR ++ s :: lL) =
      ribList h c s lL * ribList h s r lR - ribList h c r (lR ++ lL)
  | [], r => by simp only [List.nil_append, ribList]
  | k :: lR, r => by
    simp only [List.cons_append, ribList]
    rw [ribList_split c s lL lR k, ribList_split c s lL lR r]
    ring

/-- The cuts of `T` strictly inside `(c, r)`. -/
def innerCuts (T : Finset ℤ) (c r : ℤ) : Finset ℤ := T.filter fun x => c < x ∧ x < r

/-- The Schur function of the section on contents `[c, r)` of the strip with cut set `T`. -/
def stripSchur (T : Finset ℤ) (c r : ℤ) : R :=
  ribList h c r ((innerCuts T c r).sort (· ≥ ·))

theorem sort_append_of_lt {A B C : Finset ℤ} (hBC : ∀ x ∈ B, ∀ y ∈ C, y < x)
    (hA : ∀ x, x ∈ A ↔ x ∈ B ∨ x ∈ C) :
    A.sort (· ≥ ·) = B.sort (· ≥ ·) ++ C.sort (· ≥ ·) := by
  apply List.SortedGT.eq_of_mem_iff (sortedGT_sort A)
  · refine List.sortedGT_append.mpr ⟨sortedGT_sort B, sortedGT_sort C, ?_⟩
    intro a ha b hb
    exact hBC a (by simpa using ha) b (by simpa using hb)
  · intro a
    simp only [List.mem_append, mem_sort, hA]

theorem stripSchur_empty (c r : ℤ) : stripSchur h ∅ c r = h (r - c) := by
  simp [stripSchur, innerCuts, ribList]

theorem stripSchur_self (T : Finset ℤ) (s : ℤ) : stripSchur h T s s = h 0 := by
  have : innerCuts T s s = ∅ := filter_eq_empty_iff.mpr fun x _ hx => by omega
  simp [stripSchur, this, ribList]

theorem stripSchur_of_lt (hneg : ∀ k < 0, h k = 0) (T : Finset ℤ) {c r : ℤ} (hrc : r < c) :
    stripSchur h T c r = 0 := by
  have : innerCuts T c r = ∅ := filter_eq_empty_iff.mpr fun x _ hx => by omega
  simp [stripSchur, this, ribList, hneg (r - c) (by omega)]

/-- **The strip elimination identity.**  Adding a cut `s` to the strip changes a section by the
product of its two halves at `s`, with sign `(-1)^{[r < s] + [c < s]}`. -/
theorem stripSchur_pivot (hneg : ∀ k < 0, h k = 0) {T : Finset ℤ} {s c r : ℤ} (hs : s ∉ T)
    (hc : c ≠ s) (hr : r ≠ s) :
    stripSchur h T c r - stripSchur h T s r * stripSchur h T c s =
      (-1) ^ ((if r < s then 1 else 0) + (if c < s then 1 else 0)) *
        stripSchur h (insert s T) c r := by
  by_cases hin : c < s ∧ s < r
  · rw [ite_eq_right (show ¬ r < s by omega), ite_eq_left hin.1]
    have hL : (innerCuts (insert s T) c r).sort (· ≥ ·) =
        (innerCuts T s r).sort (· ≥ ·) ++ s :: (innerCuts T c s).sort (· ≥ ·) := by
      have hsC : s ∉ innerCuts T c s := fun hm => by
        simp only [innerCuts, mem_filter] at hm; omega
      rw [sort_append_of_lt (B := innerCuts T s r) (C := insert s (innerCuts T c s)),
        sort_insert (r := (· ≥ ·)) _ hsC]
      · intro x hx
        simp only [innerCuts, mem_filter] at hx
        omega
      · intro x hx y hy
        simp only [innerCuts, mem_filter, mem_insert] at hx hy
        omega
      · intro x
        simp only [innerCuts, mem_filter, mem_insert]
        constructor
        · rintro ⟨hx | hx, h1, h2⟩
          · exact Or.inr (Or.inl hx)
          · rcases lt_trichotomy x s with h3 | h3 | h3
            · exact Or.inr (Or.inr ⟨hx, h1, h3⟩)
            · exact Or.inr (Or.inl h3)
            · exact Or.inl ⟨hx, h3, h2⟩
        · rintro (⟨hx, h1, h2⟩ | hx | ⟨hx, h1, h2⟩)
          · exact ⟨Or.inr hx, by omega, h2⟩
          · subst hx; exact ⟨Or.inl rfl, hin.1, hin.2⟩
          · exact ⟨Or.inr hx, h1, by omega⟩
    have hK : (innerCuts T c r).sort (· ≥ ·) =
        (innerCuts T s r).sort (· ≥ ·) ++ (innerCuts T c s).sort (· ≥ ·) := by
      apply sort_append_of_lt
      · intro x hx y hy
        simp only [innerCuts, mem_filter] at hx hy
        omega
      · intro x
        simp only [innerCuts, mem_filter]
        constructor
        · rintro ⟨hx, h1, h2⟩
          have hne : x ≠ s := fun e => hs (e ▸ hx)
          rcases lt_or_gt_of_ne hne with h3 | h3
          · exact Or.inr ⟨hx, h1, h3⟩
          · exact Or.inl ⟨hx, h3, h2⟩
        · rintro (⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩)
          · exact ⟨hx, by omega, h2⟩
          · exact ⟨hx, h1, by omega⟩
    unfold stripSchur
    rw [hL, hK, ribList_split]
    ring
  · have hI : innerCuts (insert s T) c r = innerCuts T c r := by
      unfold innerCuts
      rw [filter_insert, ite_eq_right hin]
    have hE : stripSchur h (insert s T) c r = stripSchur h T c r := by
      simp only [stripSchur, hI]
    rw [hE]
    rcases lt_or_gt_of_ne hc with hcs | hcs
    · have hrs : r < s := by
        rcases lt_or_gt_of_ne hr with h1 | h1
        · exact h1
        · exact absurd ⟨hcs, h1⟩ hin
      rw [stripSchur_of_lt h hneg T hrs, ite_eq_left hrs, ite_eq_left hcs]
      ring
    · rw [stripSchur_of_lt h hneg T hcs, ite_eq_right (show ¬ c < s by omega)]
      by_cases hrs : r < s
      · rw [stripSchur_of_lt h hneg T (show r < c by omega)]
        ring
      · rw [ite_eq_right hrs]
        ring

end Strip

section SetDet

variable {R : Type*} [CommRing R]

/-- The determinant `det (f x_i z_j)` over finite sets `X`, `Z` read in increasing order, and
`0` when the two sets have different sizes. -/
noncomputable def setDet (f : ℤ → ℤ → R) (X Z : Finset ℤ) : R :=
  if hZ : Z.card = X.card then
    (Matrix.of fun i j : Fin X.card => f (X.orderEmbOfFin rfl i) (Z.orderEmbOfFin hZ j)).det
  else 0

theorem setDet_eq (f : ℤ → ℤ → R) {X Z : Finset ℤ} {n : ℕ} (hX : X.card = n)
    (hZ : Z.card = n) :
    setDet f X Z =
      (Matrix.of fun i j : Fin n => f (X.orderEmbOfFin hX i) (Z.orderEmbOfFin hZ j)).det := by
  subst hX
  rw [setDet, dite_eq_left hZ]

theorem setDet_singleton (f : ℤ → ℤ → R) (x z : ℤ) : setDet f {x} {z} = f x z := by
  rw [setDet_eq f (card_singleton x) (card_singleton z), Matrix.det_unique]
  simp [orderEmbOfFin_singleton]

theorem orderEmbOfFin_succAbove {X : Finset ℤ} {n : ℕ} (hX : X.card = n + 1) {s : ℤ}
    {i0 : Fin (n + 1)} (hi0 : X.orderEmbOfFin hX i0 = s) (hX' : (X.erase s).card = n)
    (k : Fin n) : X.orderEmbOfFin hX (i0.succAbove k) = (X.erase s).orderEmbOfFin hX' k := by
  have := orderEmbOfFin_unique hX' (f := fun k => X.orderEmbOfFin hX (i0.succAbove k))
    (fun k => mem_erase.mpr ⟨fun e => Fin.succAbove_ne i0 k
      ((X.orderEmbOfFin hX).injective (e.trans hi0.symm)), orderEmbOfFin_mem _ _ _⟩)
    ((X.orderEmbOfFin hX).strictMono.comp (Fin.strictMono_succAbove i0))
  exact congrFun this k

theorem prod_sign_succAbove {n : ℕ} (e : Fin (n + 1) ↪o ℤ) (i0 : Fin (n + 1)) :
    ∏ k : Fin n, (-1 : R) ^ (if e (i0.succAbove k) < e i0 then 1 else 0) =
      (-1) ^ (i0 : ℕ) := by
  have hk : ∀ k : Fin n, (e (i0.succAbove k) < e i0) ↔ (k : ℕ) < i0 := fun k => by
    rw [e.lt_iff_lt, Fin.succAbove_lt_iff_castSucc_lt, Fin.lt_def, Fin.val_castSucc]
  simp_rw [hk]
  rw [prod_pow_eq_pow_sum, sum_boole, Nat.cast_id, Fin.card_filter_val_lt]
  congr 1
  have := i0.isLt
  omega

theorem sign_cancel (a b : ℕ) (D : R) : (-1 : R) ^ (a + b) * ((-1) ^ a * ((-1) ^ b * D)) = D := by
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add,
    show a + b + a + b = 2 * (a + b) by ring, pow_mul]
  norm_num

/-- **Elimination of a common element.**  If `s` lies in both `X` and `Z`, `f s s = 1`, and the
Schur complement `f x z - f x s f s z` is `g x z` up to the sign `(-1)^{[x < s] + [z < s]}`,
then the determinant over `X`, `Z` equals the determinant of `g` with `s` deleted. -/
theorem setDet_pivot (f g : ℤ → ℤ → R) {X Z : Finset ℤ} {s : ℤ} (hsX : s ∈ X) (hsZ : s ∈ Z)
    (hss : f s s = 1)
    (hfg : ∀ x ∈ X, ∀ z ∈ Z, x ≠ s → z ≠ s →
      f x z - f x s * f s z = (-1) ^ ((if x < s then 1 else 0) + (if z < s then 1 else 0)) *
        g x z) :
    setDet f X Z = setDet g (X.erase s) (Z.erase s) := by
  have hXe := card_erase_of_mem hsX
  have hZe := card_erase_of_mem hsZ
  have hXp := card_pos.mpr ⟨s, hsX⟩
  have hZp := card_pos.mpr ⟨s, hsZ⟩
  by_cases hc : Z.card = X.card
  swap
  · rw [setDet, dite_eq_right hc, setDet, dite_eq_right (show ¬ _ by omega)]
  obtain ⟨n, hn⟩ : ∃ n, X.card = n + 1 := ⟨X.card - 1, by omega⟩
  have hX' : (X.erase s).card = n := by omega
  have hZ' : (Z.erase s).card = n := by omega
  have hZn : Z.card = n + 1 := by omega
  rw [setDet_eq f hn hZn, setDet_eq g hX' hZ']
  obtain ⟨i0, hi0⟩ : ∃ i0, X.orderEmbOfFin hn i0 = s := by
    have : s ∈ Set.range (X.orderEmbOfFin hn) := by rw [range_orderEmbOfFin]; exact hsX
    exact this
  obtain ⟨j0, hj0⟩ : ∃ j0, Z.orderEmbOfFin hZn j0 = s := by
    have : s ∈ Set.range (Z.orderEmbOfFin hZn) := by rw [range_orderEmbOfFin]; exact hsZ
    exact this
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => f (X.orderEmbOfFin hn i) (Z.orderEmbOfFin hZn j)
  let c : Fin (n + 1) → R := fun i => if i = i0 then 0 else -f (X.orderEmbOfFin hn i) s
  have hA := Matrix.det_eq_of_forall_row_eq_smul_add_const
    (A := Matrix.of fun i j => B i j + c i * B i0 j) c i0 (by simp [c]) (fun i j => rfl)
  change B.det = _
  rw [← hA, Matrix.det_succ_column _ j0, sum_eq_single i0]
  · have h1 : (Matrix.of fun i j => B i j + c i * B i0 j) i0 j0 = 1 := by
      simp [B, c, hi0, hj0, hss]
    rw [h1, mul_one]
    have hsub : (Matrix.of fun i j => B i j + c i * B i0 j).submatrix i0.succAbove j0.succAbove =
        Matrix.of fun k l => (-1 : R) ^
          (if X.orderEmbOfFin hn (i0.succAbove k) < X.orderEmbOfFin hn i0 then 1 else 0) *
          (Matrix.of fun k l => (-1 : R) ^
            (if Z.orderEmbOfFin hZn (j0.succAbove l) < Z.orderEmbOfFin hZn j0 then 1 else 0) *
            (Matrix.of fun k l => g ((X.erase s).orderEmbOfFin hX' k)
              ((Z.erase s).orderEmbOfFin hZ' l)) k l) k l := by
      ext k l
      have hx := orderEmbOfFin_succAbove hn hi0 hX' k
      have hz := orderEmbOfFin_succAbove hZn hj0 hZ' l
      have hne : i0.succAbove k ≠ i0 := Fin.succAbove_ne i0 k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, B, c, ite_eq_right hne]
      rw [hx, hz, hi0, hj0]
      have hxm := mem_erase.mp (orderEmbOfFin_mem (X.erase s) hX' k)
      have hzm := mem_erase.mp (orderEmbOfFin_mem (Z.erase s) hZ' l)
      have key := hfg _ hxm.2 _ hzm.2 hxm.1 hzm.1
      rw [pow_add] at key
      linear_combination key
    rw [hsub, Matrix.det_mul_column, Matrix.det_mul_row, prod_sign_succAbove,
      prod_sign_succAbove]
    exact sign_cancel _ _ _
  · intro i _ hi
    have h0 : (Matrix.of fun i j => B i j + c i * B i0 j) i j0 = 0 := by
      simp [B, c, hi, hi0, hj0, hss]
    rw [h0, mul_zero, zero_mul]
  · intro h
    exact absurd (mem_univ i0) h

end SetDet

section Outside

variable {R : Type*} [CommRing R] (h : ℤ → R)

/-- Eliminating a set `S` of common elements, one at a time, turns the strip kernel with cut set
`T` into the strip kernel with cut set `T ∪ S`. -/
theorem setDet_strip_sdiff (h0 : h 0 = 1) (hneg : ∀ k < 0, h k = 0) (T X Z : Finset ℤ) :
    ∀ S : Finset ℤ, S ⊆ X → S ⊆ Z → Disjoint S T →
      setDet (fun x z => stripSchur h T z x) X Z =
        setDet (fun x z => stripSchur h (T ∪ S) z x) (X \ S) (Z \ S) := by
  intro S
  induction S using Finset.induction_on with
  | empty => intro _ _ _; simp only [union_empty, sdiff_empty]
  | insert s S hs ih =>
    intro hX hZ hd
    rw [ih ((subset_insert _ _).trans hX) ((subset_insert _ _).trans hZ)
      (disjoint_of_subset_left (subset_insert _ _) hd)]
    have hsT : s ∉ T := disjoint_left.mp hd (mem_insert_self s S)
    rw [setDet_pivot (s := s) _ (fun x z => stripSchur h (insert s (T ∪ S)) z x)]
    · rw [union_insert, sdiff_insert, sdiff_insert]
    · exact mem_sdiff.mpr ⟨hX (mem_insert_self _ _), hs⟩
    · exact mem_sdiff.mpr ⟨hZ (mem_insert_self _ _), hs⟩
    · exact (stripSchur_self h _ s).trans h0
    · intro x _ z _ hx hz
      exact stripSchur_pivot h hneg (by simp [hsT, hs]) hz hx

/-- **The outside determinant over beta sets.**  The Jacobi--Trudi determinant over row set `X`
and column set `Z` equals the determinant of strip sections with cut set `X ∩ Z`, rows the sinks
`X ∖ Z` and columns the sources `Z ∖ X`.

**Differs from the paper's route.**  The paper cuts the Jacobi--Trudi lattice paths at the band
entrances and exits and cancels intersecting families by a tail exchange; here each common beta
value is eliminated by a pivot, and the strip identity `stripSchur_pivot` closes each step. -/
theorem setDet_eq_outside (h0 : h 0 = 1) (hneg : ∀ k < 0, h k = 0) (X Z : Finset ℤ) :
    setDet (fun x z => h (x - z)) X Z =
      setDet (fun x z => stripSchur h (X ∩ Z) z x) (X \ Z) (Z \ X) := by
  have := setDet_strip_sdiff h h0 hneg ∅ X Z (X ∩ Z) inter_subset_left inter_subset_right
    (disjoint_empty_right _)
  simp only [stripSchur_empty, empty_union] at this
  have e1 : X \ (X ∩ Z) = X \ Z := by ext a; simp only [mem_sdiff, mem_inter]; tauto
  have e2 : Z \ (X ∩ Z) = Z \ X := by ext a; simp only [mem_sdiff, mem_inter]; tauto
  rw [this, e1, e2]

/-- A strip section is the Jacobi--Trudi determinant of the ribbon on `[c, r)` with the cuts of
the strip inside it: rows `{r} ∪ K`, columns `{c} ∪ K`. -/
theorem stripSchur_eq_setDet (h0 : h 0 = 1) (hneg : ∀ k < 0, h k = 0) (T : Finset ℤ) {c r : ℤ}
    (hcr : c < r) :
    stripSchur h T c r =
      setDet (fun x z => h (x - z)) (insert r (innerCuts T c r)) (insert c (innerCuts T c r)) := by
  rw [setDet_eq_outside h h0 hneg]
  have hm : ∀ x, x ∈ innerCuts T c r ↔ x ∈ T ∧ c < x ∧ x < r := fun x => mem_filter
  have e1 : insert r (innerCuts T c r) ∩ insert c (innerCuts T c r) = innerCuts T c r := by
    ext x
    simp only [mem_inter, mem_insert, hm]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · omega
      · exact h2
      · exact h1
      · exact h1
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  have e2 : insert r (innerCuts T c r) \ insert c (innerCuts T c r) = {r} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, hm]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (Or.inr h1) h2
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  have e3 : insert c (innerCuts T c r) \ insert r (innerCuts T c r) = {c} := by
    ext x
    simp only [mem_sdiff, mem_insert, mem_singleton, hm]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd (Or.inr h1) h2
    · rintro rfl
      exact ⟨Or.inl rfl, by omega⟩
  rw [e1, e2, e3, setDet_singleton]
  have e4 : innerCuts (innerCuts T c r) c r = innerCuts T c r := by
    ext x
    simp only [innerCuts, mem_filter]
    tauto
  simp only [stripSchur, e4]

end Outside

section Diagram

open CornerGluing

/-- The beta set `Ξ = {ξ_i}` of a profile. -/
def xiSet {n : ℕ} (P : Profile n) : Finset ℤ := univ.image P.xi

/-- The beta set `Ζ = {ζ_i}` of a profile. -/
def zetaSet {n : ℕ} (P : Profile n) : Finset ℤ := univ.image P.zeta

/-- The Jacobi--Trudi function of a profile is the determinant over its two beta sets. -/
theorem schur_eq_setDet {n : ℕ} (P : Profile n) :
    P.schur = setDet (fun x z => hh (x - z)) (xiSet P) (zetaSet P) := by
  have hX : (xiSet P).card = n + 1 := by
    rw [xiSet, card_image_of_injective _ P.xi_strictAnti.injective]; simp
  have hZ : (zetaSet P).card = n + 1 := by
    rw [zetaSet, card_image_of_injective _ P.zeta_strictAnti.injective]; simp
  rw [setDet_eq _ hX hZ]
  have ex : ⇑((xiSet P).orderEmbOfFin hX) = fun k => P.xi (Fin.rev k) :=
    (orderEmbOfFin_unique hX (fun k => mem_image_of_mem _ (mem_univ _))
      (P.xi_strictAnti.comp Fin.rev_strictAnti)).symm
  have ez : ⇑((zetaSet P).orderEmbOfFin hZ) = fun k => P.zeta (Fin.rev k) :=
    (orderEmbOfFin_unique hZ (fun k => mem_image_of_mem _ (mem_univ _))
      (P.zeta_strictAnti.comp Fin.rev_strictAnti)).symm
  rw [ex, ez, Profile.schur,
    ← Matrix.det_submatrix_equiv_self Fin.revPerm (Matrix.of fun i j => hh (P.xi i - P.zeta j))]
  rfl

/-- **The outside determinant** (`eq:oo-outside`), at the level of profiles: the skew Schur
function of a connected diagram is the determinant of the sections of its cutting strip, whose
cut set is `Ξ ∩ Ζ`, from the sources `Ζ ∖ Ξ` to the sinks `Ξ ∖ Ζ`. -/
theorem schur_eq_outside {n : ℕ} (P : Profile n) :
    P.schur = setDet (fun x z => stripSchur hh (xiSet P ∩ zetaSet P) z x)
      (xiSet P \ zetaSet P) (zetaSet P \ xiSet P) := by
  rw [schur_eq_setDet, setDet_eq_outside _ hh_zero (fun k hk => hh_of_neg hk)]

/-- **The outside determinant** (`eq:oo-outside`) for a connected skew diagram presented by a
profile: `s_X = det (s_{𝒯[u, w)})` over the sources `u` and sinks `w` of its cutting strip. -/
theorem cellSchur_eq_outside {D : Diagram} (hD : IsConnectedSkew D) {n : ℕ} (P : Profile n)
    (v : ℤ × ℤ) (hP : D = translate v P.cells) :
    cellSchur D hD.1 = setDet (fun x z => stripSchur hh (xiSet P ∩ zetaSet P) z x)
      (xiSet P \ zetaSet P) (zetaSet P \ xiSet P) := by
  rw [cellSchur_eq_connected hD, connectedSchur_eq_profile hD P v hP, schur_eq_outside]

end Diagram

section Bands

open CornerGluing

variable {n : ℕ} (P : Profile n)

/-- Every content diagonal of the diagram meets at most two rows: rows `i` and `j ≥ i + 2` share
no content.  This is the paper's condition that the interior components occupy height-two
diagonal bands; the equivalence with ribbon interior components is not formalized here. -/
def HeightTwo : Prop := ∀ i j : Fin (n + 1), (i : ℕ) + 2 ≤ j → P.xi j ≤ P.zeta i

/-- `c` is the content of a cell of the southeast interior: row `i` of the interior occupies the
contents `[ζ_i, ξ_{i+1})`. -/
def InteriorContent (c : ℤ) : Prop :=
  ∃ i j : Fin (n + 1), (j : ℕ) = i + 1 ∧ P.zeta i ≤ c ∧ c < P.xi j

variable {P}

theorem xi_lt_of_lt {i j : Fin (n + 1)} (h : (i : ℕ) < j) : P.xi j < P.xi i :=
  P.xi_strictAnti (Fin.lt_def.mpr h)

theorem zeta_lt_of_lt {i j : Fin (n + 1)} (h : (i : ℕ) < j) : P.zeta j < P.zeta i :=
  P.zeta_strictAnti (Fin.lt_def.mpr h)

theorem zeta_le_of_le {i j : Fin (n + 1)} (h : (i : ℕ) ≤ j) : P.zeta j ≤ P.zeta i :=
  P.zeta_strictAnti.antitone (Fin.le_iff_val_le_val.mpr h)

theorem xi_le_of_le {i j : Fin (n + 1)} (h : (i : ℕ) ≤ j) : P.xi j ≤ P.xi i :=
  P.xi_strictAnti.antitone (Fin.le_iff_val_le_val.mpr h)

theorem zeta_lt_xi (i : Fin (n + 1)) : P.zeta i < P.xi i := by
  have := P.xi_sub_zeta i
  have := P.r_pos i
  omega

theorem zeta_le_xi_of {i j : Fin (n + 1)} (h : (j : ℕ) = i + 1) : P.zeta i ≤ P.xi j := by
  have hi : (i : ℕ) < n := by have := j.isLt; omega
  have := P.zeta_le_xi_succ ⟨i, hi⟩
  have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
  have e2 : (⟨i, hi⟩ : Fin n).succ = j := Fin.ext (by simp [h])
  rwa [e1, e2] at this

/-- The interior contents are the contents of the cells of the southeast interior. -/
theorem interiorContent_iff (c : ℤ) :
    InteriorContent P c ↔ ∃ y ∈ diagramInterior P.cells, content y = c := by
  constructor
  · rintro ⟨i, j, hj, h1, h2⟩
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    refine ⟨((i : ℕ), c + (i : ℕ)), ?_, by simp [content]⟩
    rw [P.mem_interior_cells]
    have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i, hi⟩ : Fin n).succ = j := Fin.ext (by simp [hj])
    refine ⟨⟨i, hi⟩, rfl, ?_, ?_⟩
    · rw [e1]; push_cast; omega
    · rw [e2]; push_cast; omega
  · rintro ⟨⟨a, b⟩, hy, rfl⟩
    rw [P.mem_interior_cells] at hy
    obtain ⟨i, rfl, h1, h2⟩ := hy
    exact ⟨i.castSucc, i.succ, by simp, by simp only [content] at h1 ⊢; omega,
      by simp only [content] at h2 ⊢; omega⟩

/-- **The sources of the cutting strip.**  Under the height-two hypothesis, `Ζ ∖ Ξ` consists of
the lowest content `0` and the band entrances: the interior contents `c` with `c - 1` not an
interior content. -/
theorem mem_sources (hH : HeightTwo P) (x : ℤ) :
    x ∈ zetaSet P \ xiSet P ↔ x = 0 ∨ (InteriorContent P x ∧ ¬ InteriorContent P (x - 1)) := by
  simp only [mem_sdiff, zetaSet, xiSet, mem_image, mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨⟨i, rfl⟩, hX⟩
    by_cases hi : (i : ℕ) = n
    · left
      rw [show i = Fin.last n from Fin.ext hi, P.zeta_last]
    · right
      let j : Fin (n + 1) := ⟨i + 1, by omega⟩
      have hj : (j : ℕ) = i + 1 := rfl
      have h1 := zeta_le_xi_of (P := P) hj
      have h2 := hX j
      refine ⟨⟨i, j, hj, le_rfl, by omega⟩, ?_⟩
      rintro ⟨k, l, hl, hk1, hk2⟩
      rcases lt_trichotomy (k : ℕ) i with hki | hki | hki
      · have := zeta_lt_of_lt (P := P) hki
        omega
      · have : k = i := Fin.ext hki
        subst this
        omega
      · have := hH i l (by omega)
        exact hX l (by omega)
  · rintro (rfl | ⟨⟨i, j, hj, h1, h2⟩, hn⟩)
    · refine ⟨⟨Fin.last n, P.zeta_last⟩, fun k e => ?_⟩
      have := zeta_lt_xi (P := P) k
      have := P.zeta_nonneg k
      omega
    · have hx : x = P.zeta i := by
        by_contra hne
        exact hn ⟨i, j, hj, by omega, by omega⟩
      subst hx
      refine ⟨⟨i, rfl⟩, fun k e => ?_⟩
      rcases Nat.lt_or_ge (k : ℕ) (i + 2) with hk | hk
      · rcases Nat.lt_or_ge (i : ℕ) k with hik | hik
        · have : k = j := Fin.ext (by omega)
          subst this
          omega
        · have h3 := zeta_lt_xi (P := P) k
          have h4 := zeta_le_of_le (P := P) hik
          omega
      · let k' : Fin (n + 1) := ⟨k - 1, by omega⟩
        have hk' : (k' : ℕ) = k - 1 := rfl
        have := zeta_lt_of_lt (P := P) (show (i : ℕ) < k' by omega)
        exact hn ⟨k', k, by omega, by omega, by omega⟩

/-- **The sinks of the cutting strip.**  Under the height-two hypothesis, `Ξ ∖ Ζ` consists of
the top content `ξ₀` and one past each band exit: the `x` with `x - 1` an interior content and
`x` not. -/
theorem mem_sinks (hH : HeightTwo P) (x : ℤ) :
    x ∈ xiSet P \ zetaSet P ↔
      x = P.xi 0 ∨ (InteriorContent P (x - 1) ∧ ¬ InteriorContent P x) := by
  simp only [mem_sdiff, zetaSet, xiSet, mem_image, mem_univ, true_and, not_exists]
  constructor
  · rintro ⟨⟨k, rfl⟩, hZ⟩
    by_cases hk : (k : ℕ) = 0
    · left
      rw [show k = 0 from Fin.ext hk]
    · right
      let i : Fin (n + 1) := ⟨k - 1, by omega⟩
      have hik : (k : ℕ) = i + 1 := by simp only [i]; omega
      have h1 := zeta_le_xi_of (P := P) hik
      have h2 := hZ i
      refine ⟨⟨i, k, hik, by omega, by omega⟩, ?_⟩
      rintro ⟨l, m, hm, hl1, hl2⟩
      rcases Nat.lt_or_ge (m : ℕ) k with hmk | hmk
      · have := hH l k (by omega)
        exact hZ l (by omega)
      · have := xi_le_of_le (P := P) hmk
        omega
  · rintro (rfl | ⟨⟨i, j, hj, h1, h2⟩, hn⟩)
    · refine ⟨⟨0, rfl⟩, fun l e => ?_⟩
      have := zeta_lt_xi (P := P) 0
      have := zeta_le_of_le (P := P) (i := 0) (j := l) (Nat.zero_le _)
      omega
    · have hx : x = P.xi j := by
        by_contra hne
        exact hn ⟨i, j, hj, by omega, by omega⟩
      subst hx
      refine ⟨⟨j, rfl⟩, fun l e => ?_⟩
      rcases Nat.lt_or_ge (l : ℕ) i with hli | hli
      · let m : Fin (n + 1) := ⟨l + 1, by omega⟩
        have hm : (m : ℕ) = l + 1 := rfl
        have := xi_lt_of_lt (P := P) (show (m : ℕ) < j by omega)
        exact hn ⟨l, m, hm, by omega, by omega⟩
      · rcases Nat.lt_or_ge (i : ℕ) l with hil | hil
        · have h3 := zeta_le_of_le (P := P) (show (j : ℕ) ≤ l by omega)
          have := zeta_lt_xi (P := P) j
          omega
        · have : l = i := Fin.ext (by omega)
          subst this
          omega

/-- **The outside determinant in band form** (`eq:oo-outside`).  If every diagonal of a connected
diagram has height at most two, its skew Schur function is the determinant of the strip sections
from the sources `U = {0} ∪ {band entrances}` to the sinks `W = {ξ₀} ∪ {band exits + 1}`. -/
theorem schur_eq_outside_bands (hH : HeightTwo P) {U W : Finset ℤ}
    (hU : ∀ x, x ∈ U ↔ x = 0 ∨ (InteriorContent P x ∧ ¬ InteriorContent P (x - 1)))
    (hW : ∀ x, x ∈ W ↔ x = P.xi 0 ∨ (InteriorContent P (x - 1) ∧ ¬ InteriorContent P x)) :
    P.schur = setDet (fun x z => stripSchur hh (xiSet P ∩ zetaSet P) z x) W U := by
  have eU : U = zetaSet P \ xiSet P := by ext x; rw [hU, mem_sources hH]
  have eW : W = xiSet P \ zetaSet P := by ext x; rw [hW, mem_sinks hH]
  rw [eU, eW, schur_eq_outside]

/-- A discrete southeast interior has diagonals of height at most two. -/
theorem heightTwo_of_discrete {D : Diagram} (v : ℤ × ℤ) (h : D = translate v P.cells)
    (hd : HasDiscreteInterior D) : HeightTwo P := by
  intro i j hij
  have hi : (i : ℕ) < n := by have := j.isLt; omega
  have hg := P.gaps_le_one_of_discrete v h hd ⟨i, hi⟩
  have hx := P.xi_succ_sub_zeta_castSucc ⟨i, hi⟩
  have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
  rw [e1] at hx
  have := xi_lt_of_lt (P := P) (i := (⟨i, hi⟩ : Fin n).succ) (j := j) (by simp; omega)
  omega

/-- **The discrete-interior case** of `eq:oo-outside`: for a connected diagram whose interior
components are isolated cells, the band entrances are the interior contents `c` and the sinks
one past them, and each band section `[c, c + 1)` is `h₁`. -/
theorem cellSchur_eq_outside_discrete {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ)
    (hP : D = translate v P.cells) (hd : HasDiscreteInterior D) {U W : Finset ℤ}
    (hU : ∀ x, x ∈ U ↔ x = 0 ∨ (InteriorContent P x ∧ ¬ InteriorContent P (x - 1)))
    (hW : ∀ x, x ∈ W ↔ x = P.xi 0 ∨ (InteriorContent P (x - 1) ∧ ¬ InteriorContent P x)) :
    cellSchur D hD.1 = setDet (fun x z => stripSchur hh (xiSet P ∩ zetaSet P) z x) W U := by
  rw [cellSchur_eq_connected hD, connectedSchur_eq_profile hD P v hP,
    schur_eq_outside_bands (heightTwo_of_discrete v hP hd) hU hW]

/-- A strip section across a single content is `h₁`. -/
theorem stripSchur_succ {R : Type*} [CommRing R] (h : ℤ → R) (T : Finset ℤ) (c : ℤ) :
    stripSchur h T c (c + 1) = h 1 := by
  have : innerCuts T c (c + 1) = ∅ := filter_eq_empty_iff.mpr fun x _ hx => by omega
  simp [stripSchur, this, ribList]

/-- **A ribbon is its own strip.**  A connected diagram with all adjacent overlaps one (`g = 0`)
has a single source `0` and a single sink `ξ₀`, so its function is the strip section
`[0, ξ₀)` with cut set `Ξ ∩ Ζ`. -/
theorem schur_of_ribbon (hg : ∀ j, P.g j = 0) :
    P.schur = stripSchur hh (xiSet P ∩ zetaSet P) 0 (P.xi 0) := by
  have hIC : ∀ c, ¬ InteriorContent P c := by
    rintro c ⟨i, j, hj, h1, h2⟩
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    have hx := P.xi_succ_sub_zeta_castSucc ⟨i, hi⟩
    have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    have e2 : (⟨i, hi⟩ : Fin n).succ = j := Fin.ext (by simp [hj])
    rw [e1, e2, hg] at hx
    omega
  have hH : HeightTwo P := by
    intro i j hij
    have hi : (i : ℕ) < n := by have := j.isLt; omega
    have hx := P.xi_succ_sub_zeta_castSucc ⟨i, hi⟩
    have e1 : (⟨i, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
    rw [e1, hg] at hx
    have := xi_lt_of_lt (P := P) (i := (⟨i, hi⟩ : Fin n).succ) (j := j) (by simp; omega)
    omega
  rw [schur_eq_outside_bands hH (U := {0}) (W := {P.xi 0}) (fun x => by simp [hIC])
    (fun x => by simp [hIC]), setDet_singleton]

end Bands

section Realization

open CornerGluing

/-- Shifting a cut list and its endpoints together leaves the ribbon recursion unchanged. -/
theorem ribList_sub {R : Type*} [CommRing R] (h : ℤ → R) (a c : ℤ) :
    ∀ (l : List ℤ) (r : ℤ), ribList h (c - a) (r - a) (l.map (· - a)) = ribList h c r l
  | [], r => by simp only [List.map_nil, ribList, sub_sub_sub_cancel_right]
  | k :: l, r => by
    simp only [List.map_cons, ribList, ribList_sub h a c l, sub_sub_sub_cancel_right]

theorem sort_image_sub (s : Finset ℤ) (a : ℤ) :
    (s.image (· - a)).sort (· ≥ ·) = (s.sort (· ≥ ·)).map (· - a) := by
  apply List.SortedGT.eq_of_mem_iff (sortedGT_sort _)
  · rw [List.sortedGT_iff_pairwise, List.pairwise_map]
    exact (List.sortedGT_iff_pairwise.mp (sortedGT_sort s)).imp fun h => by omega
  · intro x
    simp only [mem_sort, mem_image, List.mem_map]

/-- A strip section only sees the cuts strictly inside it. -/
theorem stripSchur_innerCuts {R : Type*} [CommRing R] (h : ℤ → R) (T : Finset ℤ) (c r : ℤ) :
    stripSchur h (innerCuts T c r) c r = stripSchur h T c r := by
  have e : innerCuts (innerCuts T c r) c r = innerCuts T c r := by
    ext x
    simp only [innerCuts, mem_filter]
    tauto
  simp only [stripSchur, e]

/-- Strip sections are invariant under translation of the contents. -/
theorem stripSchur_sub {R : Type*} [CommRing R] (h : ℤ → R) (T : Finset ℤ) (a c r : ℤ) :
    stripSchur h (T.image (· - a)) (c - a) (r - a) = stripSchur h T c r := by
  have e : innerCuts (T.image (· - a)) (c - a) (r - a) = (innerCuts T c r).image (· - a) := by
    ext x
    simp only [innerCuts, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, h1, h2⟩
      exact ⟨y, ⟨hy, by omega, by omega⟩, rfl⟩
    · rintro ⟨y, ⟨hy, h1, h2⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by omega, by omega⟩
  rw [stripSchur, e, sort_image_sub, ribList_sub, stripSchur]

variable {K : Finset ℤ} {N : ℤ}

theorem card_insert_of_bounds (hK : ∀ k ∈ K, 0 < k ∧ k < N) {a : ℤ} (ha : a = 0 ∨ a = N) :
    (insert a K).card = K.card + 1 :=
  card_insert_of_notMem fun hm => by have := hK a hm; omega

/-- The increasing enumeration of `{0} ∪ K` is `0` followed by that of `K`. -/
theorem orderEmb_insert_zero (hK : ∀ k ∈ K, 0 < k ∧ k < N) :
    ⇑((insert 0 K).orderEmbOfFin (card_insert_of_bounds hK (Or.inl rfl))) =
      Fin.cons (0 : ℤ) (K.orderEmbOfFin rfl) := by
  symm
  apply orderEmbOfFin_unique
  · intro i
    induction i using Fin.cases with
    | zero => exact mem_insert_self _ _
    | succ i => exact mem_insert_of_mem (orderEmbOfFin_mem _ _ _)
  · intro i j hij
    induction j using Fin.cases with
    | zero => exact absurd hij (Fin.not_lt_zero _)
    | succ j =>
      induction i using Fin.cases with
      | zero => simpa using (hK _ (orderEmbOfFin_mem K rfl j)).1
      | succ i => simpa using (K.orderEmbOfFin rfl).strictMono (Fin.succ_lt_succ_iff.mp hij)

/-- The increasing enumeration of `K ∪ {N}` is that of `K` followed by `N`. -/
theorem orderEmb_insert_top (hK : ∀ k ∈ K, 0 < k ∧ k < N) :
    ⇑((insert N K).orderEmbOfFin (card_insert_of_bounds hK (Or.inr rfl))) =
      Fin.snoc (α := fun _ => ℤ) (K.orderEmbOfFin rfl) N := by
  symm
  apply orderEmbOfFin_unique
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simp [mem_insert_of_mem (orderEmbOfFin_mem _ _ i)]
  · intro i j hij
    induction i using Fin.lastCases with
    | last => exact absurd hij (not_lt.mpr (Fin.le_last _))
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using (hK _ (orderEmbOfFin_mem K rfl i)).2
      | cast j =>
        simpa using (K.orderEmbOfFin rfl).strictMono (Fin.castSucc_lt_castSucc_iff.mp hij)

/-- The beta lists of the ribbon with cut set `K ⊆ (0, N)`: `ξ` is `K ∪ {N}` and `ζ` is
`{0} ∪ K`, both in decreasing order. -/
noncomputable def ribbonBeta (hK : ∀ k ∈ K, 0 < k ∧ k < N) (hN : 0 < N) :
    Profile.BetaPair K.card where
  xi i := (insert N K).orderEmbOfFin (card_insert_of_bounds hK (Or.inr rfl)) (Fin.rev i)
  zeta i := (insert 0 K).orderEmbOfFin (card_insert_of_bounds hK (Or.inl rfl)) (Fin.rev i)
  xi_strictAnti := (OrderEmbedding.strictMono _).comp_strictAnti Fin.rev_strictAnti
  zeta_strictAnti := (OrderEmbedding.strictMono _).comp_strictAnti Fin.rev_strictAnti
  zeta_last := by
    rw [orderEmb_insert_zero hK, Fin.rev_last, Fin.cons_zero]
  zeta_le_xi_succ j := by
    rw [orderEmb_insert_zero hK, orderEmb_insert_top hK, Fin.rev_castSucc, Fin.rev_succ,
      Fin.cons_succ, Fin.snoc_castSucc]
  xi_last_pos := by
    have hm := orderEmbOfFin_mem (insert N K) (card_insert_of_bounds hK (Or.inr rfl))
      (Fin.rev (Fin.last K.card))
    rcases mem_insert.mp hm with h | h
    · rw [h]; exact hN
    · exact (hK _ h).1

/-- The ribbon profile with cut set `K ⊆ (0, N)`: a connected diagram of `N` cells whose adjacent
rows overlap in one column. -/
noncomputable def ribbonProfile (hK : ∀ k ∈ K, 0 < k ∧ k < N) (hN : 0 < N) : Profile K.card :=
  Profile.ofBetaPair (ribbonBeta hK hN)

theorem ribbonProfile_beta (hK : ∀ k ∈ K, 0 < k ∧ k < N) (hN : 0 < N) :
    (ribbonProfile hK hN).toBetaPair = ribbonBeta hK hN :=
  Profile.equivBetaPair.apply_symm_apply _

theorem image_rev_orderEmb (s : Finset ℤ) {m : ℕ} (hs : s.card = m) :
    univ.image (fun i : Fin m => s.orderEmbOfFin hs (Fin.rev i)) = s := by
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact orderEmbOfFin_mem _ _ _
  · intro hx
    have : x ∈ Set.range (s.orderEmbOfFin hs) := by rw [range_orderEmbOfFin]; exact hx
    obtain ⟨i, rfl⟩ := this
    exact ⟨Fin.rev i, by rw [Fin.rev_rev]⟩

/-- The ribbon profile is a ribbon: every adjacent overlap is one column. -/
theorem ribbonProfile_g (hK : ∀ k ∈ K, 0 < k ∧ k < N) (hN : 0 < N) (j : Fin K.card) :
    (ribbonProfile hK hN).g j = 0 := by
  have h := (ribbonProfile hK hN).xi_succ_sub_zeta_castSucc j
  have hb := ribbonProfile_beta hK hN
  have hx : (ribbonProfile hK hN).xi = (ribbonBeta hK hN).xi := congrArg Profile.BetaPair.xi hb
  have hz : (ribbonProfile hK hN).zeta = (ribbonBeta hK hN).zeta :=
    congrArg Profile.BetaPair.zeta hb
  rw [hx, hz] at h
  have := (ribbonBeta hK hN).zeta_le_xi_succ j
  simp only [ribbonBeta, orderEmb_insert_zero hK, orderEmb_insert_top hK, Fin.rev_castSucc,
    Fin.rev_succ, Fin.cons_succ, Fin.snoc_castSucc, sub_self] at h
  omega

/-- **The ribbon of a cut set has the strip function.** -/
theorem schur_ribbonProfile (hK : ∀ k ∈ K, 0 < k ∧ k < N) (hN : 0 < N) :
    (ribbonProfile hK hN).schur = stripSchur hh K 0 N := by
  have hb := ribbonProfile_beta hK hN
  have hx : (ribbonProfile hK hN).xi = (ribbonBeta hK hN).xi := congrArg Profile.BetaPair.xi hb
  have hz : (ribbonProfile hK hN).zeta = (ribbonBeta hK hN).zeta :=
    congrArg Profile.BetaPair.zeta hb
  have eX : xiSet (ribbonProfile hK hN) = insert N K := by
    rw [xiSet, hx]; exact image_rev_orderEmb _ _
  have eZ : zetaSet (ribbonProfile hK hN) = insert 0 K := by
    rw [zetaSet, hz]; exact image_rev_orderEmb _ _
  have eI : innerCuts K 0 N = K := filter_true_of_mem fun k hk => hK k hk
  rw [schur_eq_setDet, eX, eZ, stripSchur_eq_setDet hh hh_zero (fun k hk => hh_of_neg hk) K hN,
    eI]

/-- **Each entry of the outside determinant is the Schur function of an actual ribbon.**  For
`c < r`, the strip section `𝒯[c, r)` is `s_Y` for a connected ribbon diagram `Y` (all adjacent
overlaps one column) occupying the contents `[0, r - c)`, whose cuts are the cuts of `T` inside
`(c, r)` translated by `-c`. -/
theorem stripSchur_eq_cellSchur (T : Finset ℤ) {c r : ℤ} (hcr : c < r) :
    ∃ (m : ℕ) (Y : Profile m), (∀ j, Y.g j = 0) ∧ Y.xi 0 = r - c ∧
      zetaSet Y ∩ xiSet Y = (innerCuts T c r).image (· - c) ∧
      cellSchur Y.cells Y.isConnectedSkew_cells.1 = stripSchur hh T c r := by
  set K := (innerCuts T c r).image (· - c) with hKdef
  have hK : ∀ k ∈ K, 0 < k ∧ k < r - c := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
    simp only [innerCuts, mem_filter] at hy
    omega
  have hN : 0 < r - c := by omega
  have hb := ribbonProfile_beta hK hN
  have hx : (ribbonProfile hK hN).xi = (ribbonBeta hK hN).xi := congrArg Profile.BetaPair.xi hb
  have hz : (ribbonProfile hK hN).zeta = (ribbonBeta hK hN).zeta :=
    congrArg Profile.BetaPair.zeta hb
  refine ⟨K.card, ribbonProfile hK hN, ribbonProfile_g hK hN, ?_, ?_, ?_⟩
  · rw [hx]
    simp only [ribbonBeta, orderEmb_insert_top hK, Fin.rev_zero, Fin.snoc_last]
  · have eX : xiSet (ribbonProfile hK hN) = insert (r - c) K := by
      rw [xiSet, hx]; exact image_rev_orderEmb _ _
    have eZ : zetaSet (ribbonProfile hK hN) = insert 0 K := by
      rw [zetaSet, hz]; exact image_rev_orderEmb _ _
    rw [eX, eZ]
    ext x
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨h1 | h1, h2 | h2⟩
      · omega
      · exact h2
      · exact h1
      · exact h1
    · intro hx
      exact ⟨Or.inr hx, Or.inr hx⟩
  · have e := stripSchur_sub hh (innerCuts T c r) c c r
    rw [sub_self] at e
    rw [cellSchur_cells, schur_ribbonProfile, e, stripSchur_innerCuts]

end Realization

end OutsideDeterminant
end SkewPeriodComparison
