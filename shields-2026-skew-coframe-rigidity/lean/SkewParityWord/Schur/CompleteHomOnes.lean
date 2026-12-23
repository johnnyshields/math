/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-parity-word/lean/SkewParityWord/Schur/CompleteHomOnes.lean (parity-word converse `parity_converse`, equal word counts give equal skew determinants)
import Shields.Combinatorics.Young.JacobiTrudi
import SkewParityWord.Schur.RowsDiagram

/-!
# The complete homogeneous function on the alphabet of ones

Supports `shields-2026-skew-parity-word.tex`, «Equality of the word counts and the determinant»
(`sec:equivalence`), the positivity of both skew Schur functions on a large alphabet of ones:
`completeHom_ones` shows `h_d(1^m) = C(m + d - 1, d)`, so that the numeric specialization
`onesEval m` of `SkewParityWord.Schur` is the alphabet `(1, …, 1)` of length `m` in the
conventions of `Shields.completeHom`.

A row tableau of shape `(d)` with entries below `m` is a weakly increasing row; adding the
column index `j` to the entry in column `j` makes it strictly increasing, which is a
`d`-element subset of `range (m + d - 1)`.

Sorry-free.
-/

namespace SkewParityWord

open Shields

section Count

variable {m d : ℕ}

/-- The cells of a single row lie in the skew shape `(d) / ⊥`. -/
theorem mem_skewCells_row {j : ℕ} (hj : j < d) :
    ((0, j) : ℕ × ℕ) ∈ skewCells (rect 1 d) ⊥ :=
  mem_skewCells.mpr ⟨mem_rect.mpr ⟨Nat.zero_lt_one, hj⟩, YoungDiagram.notMem_bot _⟩

/-- The entries of a row tableau weakly increase. -/
theorem rowEntry_mono (T : BoundedSkewSSYT (rect 1 d) ⊥ m) {j₁ j₂ : ℕ} (h : j₁ ≤ j₂)
    (hj₂ : j₂ < d) : T 0 j₁ ≤ T 0 j₂ := by
  rcases h.lt_or_eq with h | rfl
  · exact T.1.row_weak' h (mem_rect.mpr ⟨Nat.zero_lt_one, hj₂⟩) (YoungDiagram.notMem_bot _)
  · exact le_rfl

/-- The set `{T 0 j + j}` of shifted entries of a row tableau. -/
def rowSet (T : BoundedSkewSSYT (rect 1 d) ⊥ m) : Finset ℕ :=
  (Finset.range d).image fun j ↦ T 0 j + j

/-- The shifted entries of a row tableau strictly increase. -/
theorem rowSet_strict (T : BoundedSkewSSYT (rect 1 d) ⊥ m) {j₁ j₂ : ℕ} (h : j₁ < j₂)
    (hj₂ : j₂ < d) : T 0 j₁ + j₁ < T 0 j₂ + j₂ := by
  have := rowEntry_mono T h.le hj₂
  omega

/-- The shifted entries are distinct. -/
theorem rowSet_injOn (T : BoundedSkewSSYT (rect 1 d) ⊥ m) :
    Set.InjOn (fun j ↦ T 0 j + j) (Finset.range d) := by
  intro j₁ h₁ j₂ h₂ h
  rw [Finset.coe_range, Set.mem_Iio] at h₁ h₂
  rcases lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact absurd h (rowSet_strict T hlt h₂).ne
  · exact heq
  · exact absurd h.symm (rowSet_strict T hgt h₁).ne

/-- The shifted set has `d` elements. -/
theorem card_rowSet (T : BoundedSkewSSYT (rect 1 d) ⊥ m) : (rowSet T).card = d := by
  rw [rowSet, Finset.card_image_of_injOn (rowSet_injOn T), Finset.card_range]

/-- The shifted set lies in `range (m + d - 1)`. -/
theorem rowSet_subset (T : BoundedSkewSSYT (rect 1 d) ⊥ m) :
    rowSet T ⊆ Finset.range (m + d - 1) := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hj' := Finset.mem_range.mp hj
  have := T.lt_of_mem_cells (mem_skewCells_row hj')
  simp only at this
  rw [Finset.mem_range]
  omega

/-- The entries of the row tableau with a prescribed shifted set. -/
noncomputable def rowEntry (S : Finset ℕ) (hS : S.card = d) (i j : ℕ) : ℕ :=
  if h : i = 0 ∧ j < d then S.orderEmbOfFin hS ⟨j, h.2⟩ - j else 0

/-- The entry of `rowEntry` in a row cell. -/
theorem rowEntry_of {S : Finset ℕ} (hS : S.card = d) {j : ℕ} (hj : j < d) :
    rowEntry S hS 0 j = S.orderEmbOfFin hS ⟨j, hj⟩ - j := by
  rw [rowEntry, dite_eq_left (⟨rfl, hj⟩ : (0 : ℕ) = 0 ∧ j < d)]

/-- The row tableau with a prescribed shifted set of entries. -/
noncomputable def rowTableau (S : Finset ℕ) (hS : S.card = d) (hSa : S ⊆ Finset.range (m + d - 1)) :
    BoundedSkewSSYT (rect 1 d) ⊥ m :=
  ⟨{ entry := rowEntry S hS
     row_weak' := by
       intro i j₁ j₂ hj hlam _
       obtain ⟨hi, hj₂⟩ := mem_rect.mp hlam
       have hi0 : i = 0 := by omega
       subst hi0
       rw [rowEntry_of hS (show j₁ < d by omega), rowEntry_of hS hj₂]
       have := strictMono_add_le_fin (S.orderEmbOfFin hS).strictMono
         (show (⟨j₁, by omega⟩ : Fin d) ≤ ⟨j₂, hj₂⟩ from Fin.mk_le_mk.mpr hj.le)
       simp only at this
       omega
     col_strict' := by
       intro i₁ i₂ j hi hlam _
       exact absurd (mem_rect.mp hlam).1 (by omega)
     zeros' := by
       intro i j hc
       refine dite_eq_right fun h ↦ hc ?_
       rw [h.1]
       exact mem_skewCells_row h.2 },
   by intro i j hc
      obtain ⟨hlam, _⟩ := mem_skewCells.mp hc
      obtain ⟨hi, hj⟩ := mem_rect.mp hlam
      have hi0 : i = 0 := by omega
      subst hi0
      change rowEntry S hS 0 j < m
      rw [rowEntry_of hS hj]
      have h1 := Finset.mem_range.mp (hSa (Finset.orderEmbOfFin_mem S hS ⟨j, hj⟩))
      have h2 := strictMono_add_le_fin (S.orderEmbOfFin hS).strictMono
        (show (⟨j, hj⟩ : Fin d) ≤ ⟨d - 1, by omega⟩ from Fin.mk_le_mk.mpr (by omega))
      have h3 := Finset.mem_range.mp (hSa (Finset.orderEmbOfFin_mem S hS ⟨d - 1, by omega⟩))
      simp only at h2
      have h4 := strictMono_add_le_fin (S.orderEmbOfFin hS).strictMono
        (show (⟨0, by omega⟩ : Fin d) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (by omega))
      simp only at h4
      generalize (S.orderEmbOfFin hS ⟨j, hj⟩ : ℕ) = b at *
      generalize (S.orderEmbOfFin hS ⟨d - 1, by omega⟩ : ℕ) = c at *
      omega⟩

/-- The entry of `rowTableau` in a row cell. -/
theorem rowTableau_apply {S : Finset ℕ} (hS : S.card = d) (hSa : S ⊆ Finset.range (m + d - 1))
    {j : ℕ} (hj : j < d) :
    rowTableau S hS hSa 0 j = S.orderEmbOfFin hS ⟨j, hj⟩ - j := rowEntry_of hS hj

/-- Round trip from the subset. -/
theorem rowSet_rowTableau {S : Finset ℕ} (hS : S.card = d) (hSa : S ⊆ Finset.range (m + d - 1)) :
    rowSet (rowTableau S hS hSa) = S := by
  ext x
  simp only [rowSet, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [rowTableau_apply hS hSa hj]
    have h1 := strictMono_add_le_fin (S.orderEmbOfFin hS).strictMono
      (show (⟨0, by omega⟩ : Fin d) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.mpr (by omega))
    simp only at h1
    have h2 := Finset.orderEmbOfFin_mem S hS ⟨j, hj⟩
    have h3 : ((S.orderEmbOfFin hS ⟨j, hj⟩ : ℕ) - j) + j = S.orderEmbOfFin hS ⟨j, hj⟩ := by
      omega
    rw [h3]
    exact h2
  · intro hx
    have hrange : x ∈ Set.range (S.orderEmbOfFin hS) := by
      rw [Finset.range_orderEmbOfFin S hS]; exact_mod_cast hx
    obtain ⟨i, hi⟩ := hrange
    refine ⟨i, i.isLt, ?_⟩
    rw [rowTableau_apply hS hSa i.isLt]
    have h1 := strictMono_add_le_fin (S.orderEmbOfFin hS).strictMono
      (show (⟨0, i.pos⟩ : Fin d) ≤ i from Fin.mk_le_mk.mpr (by omega))
    simp only at h1
    have : (S.orderEmbOfFin hS ⟨i.val, i.isLt⟩ : ℕ) = x := hi
    omega

/-- Round trip from the tableau. -/
theorem rowTableau_rowSet (T : BoundedSkewSSYT (rect 1 d) ⊥ m) :
    rowTableau (rowSet T) (card_rowSet T) (rowSet_subset T) = T := by
  refine BoundedSkewSSYT.ext fun i j ↦ ?_
  by_cases hc : (i, j) ∈ skewCells (rect 1 d) ⊥
  · obtain ⟨hlam, _⟩ := mem_skewCells.mp hc
    obtain ⟨hi, hj⟩ := mem_rect.mp hlam
    have hi0 : i = 0 := by omega
    subst hi0
    rw [rowTableau_apply _ _ hj]
    have : (rowSet T).orderEmbOfFin (card_rowSet T) ⟨j, hj⟩ = T 0 j + j := by
      have hf := Finset.orderEmbOfFin_unique (s := rowSet T) (card_rowSet T)
        (f := fun x : Fin d ↦ T 0 x + x)
        (fun x ↦ Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr x.isLt, rfl⟩)
        (fun x y hxy ↦ rowSet_strict T hxy y.isLt)
      exact (congrFun hf ⟨j, hj⟩).symm
    rw [this]
    omega
  · rw [(rowTableau (rowSet T) (card_rowSet T) (rowSet_subset T)).zeros hc, T.zeros hc]

/-- **A row tableau is a subset.**  The weakly increasing row `T 0 0 ≤ ⋯ ≤ T 0 (d-1)` with
entries below `m` is the strictly increasing row `T 0 j + j`, a `d`-element subset of
`range (m + d - 1)`; hence `h_d(1^m) = C(m + d - 1, d)`. -/
theorem completeHom_ones (m d : ℕ) {R : Type*} [CommRing R] :
    completeHom m d (fun _ ↦ (1 : R)) = ((m + d - 1).choose d : ℕ) := by
  rw [completeHom, skewSchur]
  simp only [Finset.prod_const_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have : (Finset.univ : Finset (BoundedSkewSSYT (rect 1 d) ⊥ m)).card =
      (Finset.powersetCard d (Finset.range (m + d - 1))).card := by
    refine Finset.card_bij' (fun T _ ↦ rowSet T)
      (fun S hS ↦ rowTableau S (Finset.mem_powersetCard.mp hS).2
        (Finset.mem_powersetCard.mp hS).1)
      (fun T _ ↦ Finset.mem_powersetCard.mpr ⟨rowSet_subset T, card_rowSet T⟩)
      (fun S _ ↦ Finset.mem_univ _) (fun T _ ↦ rowTableau_rowSet T)
      (fun S hS ↦ rowSet_rowTableau _ _)
  rw [Finset.card_powersetCard, Finset.card_range] at this
  rw [Finset.card_univ] at this
  have h5 : Fintype.card (BoundedSkewSSYT (rect 1 d) ⊥ m) = (m + d - 1).choose d := this
  rw [h5]

end Count


end SkewParityWord
