-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/ShavedCut.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/ShavedCut.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/ShavedCut.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitDeletion
import SkewRibbonPeriod.CellCut.Saturation.Contraction.UnitLaplace
import SkewRibbonPeriod.CellCut.Saturation.Core.DegreeBound

/-!
# The physical cut is a signed physical cut of the shaved board

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the subsection "The original unit records and
simultaneous cut signs": delete the forced zero-gap sites of the window `[t, L + t)` and shave the
retained rows (`B_t = B_{Z_t}`).

Every nonzero permutation term of a replaced-row determinant sends each window row `r` to
`r - 1` through the index-zero entry (`term_shape`).  Hence in the multilinear expansion along the
window rows only the term with every window row replaced by its unit vector survives, and the
Laplace expansion along those unit rows (`det_unit_rows`) removes them.  The result is exact, with
no degree restriction:
`N_t = (-1)^{c_t} N_t(B_t)`, where `B_t` keeps the rows outside the window rows and the columns
outside the window columns with their original beta labels, and `c_t` is the number of window
rows.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset

section

variable {s : ℕ} {L : ℕ} (X Y : Fin s → ℤ) (t : ℤ)

open scoped Classical in
/-- The unit rows of the window: row `r ∈ W` carries a `1` in column `r - 1`. -/
noncomputable def windowUnit : Matrix (Fin s) (Fin s) CompleteRing :=
  Matrix.of fun k c => if k ∈ windowRows L X Y t ∧ c.val + 1 = k.val then 1 else 0

/-- The column `r - 1` of the window row `r`. -/
def ucol (r : Fin s) : Fin s := ⟨r.val - 1, by have := r.2; omega⟩

theorem windowRows_pos {r : Fin s} (h : r ∈ windowRows L X Y t) : 1 ≤ r.val := by
  simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨k, hk, _⟩ := h
  omega

theorem windowRows_unit {r : Fin s} (h : r ∈ windowRows L X Y t) : X r = Y (ucol r) := by
  simp only [windowRows, Finset.mem_filter, Finset.mem_univ, true_and] at h
  obtain ⟨k, hk, hX, _⟩ := h
  have : k = ucol r := Fin.ext (by simp [ucol]; omega)
  rw [← this]; exact hX

end

section Cut

variable {s : ℕ} {L : ℕ} (hL : 1 ≤ L) (X Y : Fin s → ℤ) (t : ℤ)
  (hXa : Antitone X) (hYa : Antitone Y)
  (hH : ∀ i j : Fin s, (j : ℕ) + 1 < i → X i < Y j)
  (hgap : ∀ r k : Fin s, (k : ℕ) + 1 = r → X r - Y k < L)

theorem det_eq_zero_of_terms {n : ℕ} (M : Matrix (Fin n) (Fin n) CompleteRing)
    (h : ∀ σ : Equiv.Perm (Fin n), ∏ k, M k (σ k) = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_eq_zero
  intro σ _
  simp [Matrix.transpose_apply, h σ]

open scoped Classical in
include hL hXa hYa hH hgap in
/-- A replaced-row determinant whose marked row is a window row vanishes. -/
theorem det_markRow_window (i : Fin s) (hi : i ∈ windowRows L X Y t) :
    ((boardMat X Y).updateRow i (markRow L X Y t i)).det = 0 := by
  apply det_eq_zero_of_terms
  intro σ
  by_contra hne
  have := (term_shape hL X Y t hXa hYa hH hgap i σ hne).2.2 i hi
  exact this.2.1 rfl

open scoped Classical in
theorem windowUnit_row_zero {k : Fin s} (hk : k ∉ windowRows L X Y t) (c : Fin s) :
    windowUnit (L := L) X Y t k c = 0 := by
  simp [windowUnit, hk]

open scoped Classical in
theorem markedMat_unit {i r : Fin s} (hr : r ∈ windowRows L X Y t)
    (hi : i ∉ windowRows L X Y t) :
    ((boardMat X Y).updateRow i (markRow L X Y t i)) r (ucol r) = 1 := by
  have hri : r ≠ i := fun h => hi (h ▸ hr)
  rw [Matrix.updateRow_ne hri]
  simp only [boardMat, Matrix.of_apply]
  rw [windowRows_unit X Y t hr, sub_self, complete_zero]

open scoped Classical in
theorem windowUnit_eq {k c : Fin s} (h : windowUnit (L := L) X Y t k c ≠ 0) :
    k ∈ windowRows L X Y t ∧ c = ucol k := by
  simp only [windowUnit, Matrix.of_apply] at h
  by_cases hc : k ∈ windowRows L X Y t ∧ c.val + 1 = k.val
  · refine ⟨hc.1, Fin.ext ?_⟩
    simp only [ucol]; omega
  · rw [if_neg hc] at h; exact absurd rfl h

open scoped Classical in
theorem windowUnit_at {k : Fin s} (hk : k ∈ windowRows L X Y t) :
    windowUnit (L := L) X Y t k (ucol k) = 1 := by
  have := windowRows_pos X Y t hk
  simp only [windowUnit, Matrix.of_apply, ucol]
  rw [if_pos ⟨hk, by omega⟩]

open scoped Classical in
/-- The matrix with the rows of `S` replaced by the window unit rows and the window unit entry
removed from the other window rows. -/
noncomputable def splitMat (i : Fin s) (S : Finset (Fin s)) : Matrix (Fin s) (Fin s) CompleteRing :=
  Matrix.of fun k c => if k ∈ S then windowUnit (L := L) X Y t k c else
    ((boardMat X Y).updateRow i (markRow L X Y t i) - windowUnit (L := L) X Y t) k c

open scoped Classical in
include hL hXa hYa hH hgap in
theorem splitMat_term_zero (i : Fin s) (hi : i ∉ windowRows L X Y t) (S : Finset (Fin s))
    (hS : S ⊂ windowRows L X Y t) (σ : Equiv.Perm (Fin s)) :
    ∏ k, splitMat (L := L) X Y t i S k (σ k) = 0 := by
  have hMu : ∀ r ∈ windowRows L X Y t,
      ((boardMat X Y).updateRow i (markRow L X Y t i)) r (ucol r) = 1 :=
    fun r hr => markedMat_unit X Y t hr hi
  have hshape := fun σ' hz => (term_shape hL X Y t hXa hYa hH hgap i σ' hz).2.2
  unfold splitMat
  generalize (boardMat X Y).updateRow i (markRow L X Y t i) = M at hMu hshape
  by_contra hne
  have hall := Finset.prod_ne_zero_iff.mp hne
  have hent : ∀ k, M k (σ k) ≠ 0 := by
    intro k
    have h := hall k (Finset.mem_univ _)
    simp only [Matrix.of_apply] at h
    by_cases hkS : k ∈ S
    · rw [if_pos hkS] at h
      obtain ⟨hkW, hc⟩ := windowUnit_eq X Y t h
      rw [hc, hMu k hkW]; exact one_ne_zero
    · rw [if_neg hkS] at h
      intro h0
      apply h
      rw [Matrix.sub_apply, h0]
      by_cases hu : windowUnit (L := L) X Y t k (σ k) = 0
      · rw [hu]; simp
      · obtain ⟨hkW, hc⟩ := windowUnit_eq X Y t hu
        rw [hc, hMu k hkW] at h0
        exact absurd h0 one_ne_zero
  have hz : ∏ k, M k (σ k) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ => hent k
  obtain ⟨r, hrW, hrS⟩ := Finset.exists_of_ssubset hS
  have hσ := hshape σ hz r hrW
  have hσr : σ r = ucol r := Fin.ext (by simp only [ucol]; omega)
  have h := hall r (Finset.mem_univ _)
  simp only [Matrix.of_apply, if_neg hrS, Matrix.sub_apply] at h
  rw [hσr, windowUnit_at X Y t hrW, hMu r hrW] at h
  simp at h

open scoped Classical in
include hL hXa hYa hH hgap in
theorem splitMat_det_zero (i : Fin s) (hi : i ∉ windowRows L X Y t) (S : Finset (Fin s))
    (hS : S ≠ windowRows L X Y t) : (splitMat (L := L) X Y t i S).det = 0 := by
  by_cases hsub : S ⊆ windowRows L X Y t
  · apply det_eq_zero_of_terms
    exact splitMat_term_zero hL X Y t hXa hYa hH hgap i hi S (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hS⟩)
  · obtain ⟨k, hkS, hkW⟩ := Finset.not_subset.mp hsub
    refine Matrix.det_eq_zero_of_row_eq_zero k fun c => ?_
    simp only [splitMat, Matrix.of_apply, if_pos hkS]
    exact windowUnit_row_zero X Y t hkW c

open scoped Classical in
include hL hXa hYa hH hgap in
/-- Only the term with every window row replaced by its unit row survives. -/
theorem det_markRow_eq_split (i : Fin s) (hi : i ∉ windowRows L X Y t) :
    ((boardMat X Y).updateRow i (markRow L X Y t i)).det =
      (splitMat (L := L) X Y t i (windowRows L X Y t)).det := by
  have h := det_add_eq_sum_rows
    (((boardMat X Y).updateRow i (markRow L X Y t i)) - windowUnit (L := L) X Y t)
    (windowUnit (L := L) X Y t)
  rw [sub_add_cancel] at h
  rw [h, Finset.sum_eq_single (windowRows L X Y t)]
  · rfl
  · intro S _ hS
    exact splitMat_det_zero hL X Y t hXa hYa hH hgap i hi S hS
  · intro h; exact absurd (Finset.mem_univ _) h

open scoped Classical in
theorem ucol_injOn : Set.InjOn (ucol (s := s)) (windowRows L X Y t : Set (Fin s)) := by
  intro a ha b hb h
  have h1 := windowRows_pos X Y t (Finset.mem_coe.mp ha)
  have h2 := windowRows_pos X Y t (Finset.mem_coe.mp hb)
  have := congrArg Fin.val h
  simp only [ucol] at this
  exact Fin.ext (by omega)

open scoped Classical in
theorem ucol_strictMonoOn : StrictMonoOn (ucol (s := s)) (windowRows L X Y t : Set (Fin s)) := by
  intro a ha b hb hab
  have h1 := windowRows_pos X Y t (Finset.mem_coe.mp ha)
  rw [Fin.lt_def] at hab ⊢
  simp only [ucol]; omega

open scoped Classical in
theorem sign_window : (-1 : CompleteRing) ^ (∑ r ∈ windowRows L X Y t, ((r : ℕ) + (ucol r : ℕ))) =
    (-1) ^ (windowRows L X Y t).card := by
  rw [← Finset.prod_pow_eq_pow_sum]
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro r hr
  have h1 := windowRows_pos X Y t hr
  have : Odd ((r : ℕ) + (ucol r : ℕ)) := ⟨(r : ℕ) - 1, by simp only [ucol]; omega⟩
  exact this.neg_one_pow

open scoped Classical in
include hL hXa hYa hH hgap in
/-- **The physical cut as a signed physical cut of the shaved board.**  Deleting the window rows
and their unit columns `r - 1` leaves a board `(X ∘ ρ, Y ∘ γ)` of `s - c_t` rows whose physical cut
at `t` is `(-1)^{c_t}` times the original. -/
theorem physCut_shaved :
    ∃ (d : ℕ) (ρ γ : Fin d → Fin s), StrictMono ρ ∧ StrictMono γ ∧
      d + (windowRows L X Y t).card = s ∧
      (∀ x, x ∈ Set.range ρ ↔ x ∉ windowRows L X Y t) ∧
      (∀ x, x ∈ Set.range γ ↔ x ∉ (windowRows L X Y t).image ucol) ∧
      physCut L X Y t = (-1) ^ (windowRows L X Y t).card * physCut L (X ∘ ρ) (Y ∘ γ) t := by
  set W := windowRows L X Y t with hW
  have hcW : Wᶜ.card = s - W.card := by rw [Finset.card_compl, Fintype.card_fin]
  have hWle : W.card ≤ s := by simpa using Finset.card_le_univ W
  have himg : (W.image ucol).card = W.card := Finset.card_image_of_injOn (ucol_injOn X Y t)
  have hcI : (W.image ucol)ᶜ.card = s - W.card := by
    rw [Finset.card_compl, Fintype.card_fin, himg]
  let ρ : Fin (s - W.card) → Fin s := Wᶜ.orderEmbOfFin hcW
  let γ : Fin (s - W.card) → Fin s := (W.image ucol)ᶜ.orderEmbOfFin hcI
  have hρm : StrictMono ρ := (Wᶜ.orderEmbOfFin hcW).strictMono
  have hγm : StrictMono γ := ((W.image ucol)ᶜ.orderEmbOfFin hcI).strictMono
  have hρr : ∀ x, x ∈ Set.range ρ ↔ x ∉ W := by
    intro x
    have := Finset.range_orderEmbOfFin Wᶜ hcW
    constructor
    · rintro hx
      have : x ∈ ((Wᶜ : Finset (Fin s)) : Set (Fin s)) := by rw [← this]; exact hx
      simpa using this
    · intro hx
      rw [show Set.range ρ = _ from this]; simpa using hx
  have hγr : ∀ x, x ∈ Set.range γ ↔ x ∉ W.image ucol := by
    intro x
    have := Finset.range_orderEmbOfFin (W.image ucol)ᶜ hcI
    constructor
    · rintro hx
      have : x ∈ (((W.image ucol)ᶜ : Finset (Fin s)) : Set (Fin s)) := by rw [← this]; exact hx
      simpa using this
    · intro hx
      rw [show Set.range γ = _ from this]; simpa using hx
  refine ⟨s - W.card, ρ, γ, hρm, hγm, by omega, hρr, hγr, ?_⟩
  -- every row outside the window contributes `(-1)^c` times the shaved determinant
  have hrow : ∀ i : Fin s, ((boardMat X Y).updateRow i (markRow L X Y t i)).det =
      if hi : i ∈ W then 0 else
        (-1) ^ W.card * (((boardMat X Y).updateRow i (markRow L X Y t i)).submatrix ρ γ).det := by
    intro i
    by_cases hi : i ∈ W
    · rw [dif_pos hi]; exact det_markRow_window hL X Y t hXa hYa hH hgap i hi
    · rw [dif_neg hi, det_markRow_eq_split hL X Y t hXa hYa hH hgap i hi]
      have hlap := det_unit_rows W.card s W rfl ucol (splitMat (L := L) X Y t i W)
        (s - W.card) ρ γ (ucol_strictMonoOn X Y t) ?_ hρm hγm hρr hγr
      · rw [hlap, sign_window X Y t]
        congr 2
        ext a b
        simp only [Matrix.submatrix_apply, splitMat, Matrix.of_apply]
        have hρa : ρ a ∉ W := (hρr _).mp ⟨a, rfl⟩
        rw [if_neg hρa, Matrix.sub_apply, windowUnit_row_zero X Y t hρa, sub_zero]
      · intro r hr c
        simp only [splitMat, Matrix.of_apply, if_pos hr]
        have h1 := windowRows_pos X Y t hr
        simp only [windowUnit, Matrix.of_apply]
        by_cases hc : c = ucol r
        · rw [if_pos hc, if_pos ⟨hr, by rw [hc]; simp only [ucol]; omega⟩]
        · rw [if_neg hc, if_neg]
          rintro ⟨_, h2⟩
          exact hc (Fin.ext (by simp only [ucol]; omega))
  rw [physCut_eq_sum_det, physCut_eq_sum_det]
  simp_rw [hrow]
  rw [Finset.mul_sum]
  have hz : ∀ i ∈ (Finset.univ : Finset (Fin s)), i ∉ Finset.univ.image ρ →
      (if hi : i ∈ W then (0 : CompleteRing) else
        (-1) ^ W.card * (((boardMat X Y).updateRow i (markRow L X Y t i)).submatrix ρ γ).det) = 0 := by
    intro i _ hni
    have : i ∈ W := by
      by_contra hn
      exact hni (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, ((hρr i).mpr hn).choose_spec⟩)
    rw [dif_pos this]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ρ)) (fun i hi hni => hz i hi hni),
    Finset.sum_image (fun a _ b _ h => hρm.injective h)]
  apply Finset.sum_congr rfl
  intro a _
  have hρa : ρ a ∉ W := (hρr _).mp ⟨a, rfl⟩
  rw [dif_neg hρa]
  congr 2
  ext b c
  by_cases hb : b = a
  · subst hb
    simp [Matrix.updateRow_self, markRow]
  · have : ρ b ≠ ρ a := fun h => hb (hρm.injective h)
    simp [Matrix.updateRow_ne this, Matrix.updateRow_ne hb, boardMat]

end Cut

end SkewRibbonPeriod
