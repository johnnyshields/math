-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/DiscreteProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/DiscreteProfile.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import SkewGluing.Diagram
import SkewGluing.CellProfile
import SkewGluing.SchurFunction
import SkewGluing.Irreducibility
import SkewGluing.OlsonHarris.Plan.EdgeCase.Counts

/-!
# Discrete interiors at a common period

«Discrete interiors at a common period» (`sec:discrete`) of `shields-2026-skew-marked-factor.tex`.

For a diagram `G` the interior `G⁻ = {x ∈ G : x + e ∈ G}` is `southeastInterior G`.  It is
*discrete* (`DiscreteInterior`) when no two of its cells share an edge, which is the same as every
edge-connected component being one cell.

-/

namespace SkewGluing

/-! ### The southeast interior and `eq:interior-area` -/

/-- The interior `G⁻ = {x ∈ G : x + e ∈ G}` of a diagram. -/
def southeastInterior (D : Diagram) : Diagram := D.filter fun x => x + eCell ∈ D

/-- The interior is *discrete*: no two of its cells share an edge, equivalently each edge-connected
component of the interior is a single cell. -/
def DiscreteInterior (D : Diagram) : Prop :=
  ∀ x ∈ southeastInterior D, ∀ y ∈ southeastInterior D, ¬ CellAdj x y

theorem mem_southeastInterior {D : Diagram} {x : ℤ × ℤ} :
    x ∈ southeastInterior D ↔ x ∈ D ∧ x + eCell ∈ D :=
  Finset.mem_filter

theorem southeastInterior_subset (D : Diagram) : southeastInterior D ⊆ D :=
  Finset.filter_subset _ _

theorem card_southeastInterior (D : Diagram) :
    (southeastInterior D).card = Plan.countSE D := rfl

/-- **`eq:interior-area`.**  `|G| = N_G + |G⁻|` for a skew diagram: translation by `e` maps `G⁻`
bijectively onto the cells that are not the northwest end of their diagonal.  (Connectedness is
not needed.) -/
theorem card_eq_span_add_card_southeastInterior {D : Diagram} (hD : IsSkew D) :
    D.card = span D + (southeastInterior D).card := by
  rw [card_southeastInterior]
  exact Plan.card_eq_span_add_countSE hD

/-! ### The square, and `lem:discrete-profile` (iv) -/

/-- A nonempty interior of a skew diagram yields a `2 × 2` square of cells. -/
theorem interior_square {D : Diagram} (hs : IsSkew D) (h : (southeastInterior D).Nonempty) :
    ∃ a b : ℤ, (a, b) ∈ D ∧ (a, b + 1) ∈ D ∧ (a + 1, b) ∈ D ∧ (a + 1, b + 1) ∈ D := by
  obtain ⟨⟨a, b⟩, hx⟩ := h
  rw [mem_southeastInterior] at hx
  obtain ⟨h1, h2⟩ := hx
  have h2' : (a + 1, b + 1) ∈ D := by simpa [eCell] using h2
  refine ⟨a, b, h1, ?_, ?_, h2'⟩
  · exact hs.mem h1 h2' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · exact hs.mem h1 h2' (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- `r(D) ≥ 2` when the interior is nonempty. -/
theorem two_le_numRows_of_interior {D : Diagram} (hs : IsSkew D)
    (h : (southeastInterior D).Nonempty) : 2 ≤ numRows D := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := interior_square hs h
  have hsub : ({a, a + 1} : Finset ℤ) ⊆ rowSet D := by
    intro i hi
    change i ∈ D.image Prod.fst
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h]
      exact Finset.mem_image.mpr ⟨(a, b), h1, rfl⟩
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_image.mpr ⟨(a + 1, b), h3, rfl⟩
  have hc : ({a, a + 1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have := Finset.card_le_card hsub
  rw [hc] at this
  exact this

/-- `c(D) ≥ 2` when the interior is nonempty. -/
theorem two_le_numCols_of_interior {D : Diagram} (hs : IsSkew D)
    (h : (southeastInterior D).Nonempty) : 2 ≤ numCols D := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := interior_square hs h
  rw [numCols_eq_card_image_snd]
  have hsub : ({b, b + 1} : Finset ℤ) ⊆ D.image Prod.snd := by
    intro i hi
    rcases Finset.mem_insert.mp hi with h | h
    · rw [h]
      exact Finset.mem_image.mpr ⟨(a, b), h1, rfl⟩
    · rw [Finset.mem_singleton.mp h]
      exact Finset.mem_image.mpr ⟨(a, b + 1), h2, rfl⟩
  have hc : ({b, b + 1} : Finset ℤ).card = 2 := Finset.card_pair (by omega)
  have := Finset.card_le_card hsub
  rw [hc] at this
  exact this

/-- `N_D ≥ 3` when the interior is nonempty: the square meets three diagonals. -/
theorem three_le_span_of_interior {D : Diagram} (hs : IsSkew D)
    (h : (southeastInterior D).Nonempty) : 3 ≤ span D := by
  obtain ⟨a, b, h1, h2, h3, h4⟩ := interior_square hs h
  have hsub : ({b - a - 1, b - a, b - a + 1} : Finset ℤ) ⊆ contents D := by
    intro k hk
    change k ∈ D.image content
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with hk | hk | hk
    · rw [hk]
      exact Finset.mem_image.mpr ⟨(a + 1, b), h3, by change b - (a + 1) = b - a - 1; omega⟩
    · rw [hk]
      exact Finset.mem_image.mpr ⟨(a, b), h1, rfl⟩
    · rw [hk]
      exact Finset.mem_image.mpr ⟨(a, b + 1), h2, by change b + 1 - a = b - a + 1; omega⟩
  have h3' : ({b - a - 1, b - a, b - a + 1} : Finset ℤ).card = 3 :=
    Finset.card_eq_three.mpr ⟨b - a - 1, b - a, b - a + 1, by omega, by omega, by omega, rfl⟩
  have := Finset.card_le_card hsub
  rw [h3'] at this
  exact this

/-- `|D| ≥ 4` when the interior is nonempty, by `eq:interior-area` and `N_D ≥ 3`. -/
theorem four_le_card_of_interior {D : Diagram} (hs : IsSkew D)
    (h : (southeastInterior D).Nonempty) : 4 ≤ D.card := by
  have h1 := card_eq_span_add_card_southeastInterior hs
  have h2 := three_le_span_of_interior hs h
  have h3 := Finset.card_pos.mpr h
  omega

/-! ### Rows of the interior: `lem:discrete-profile` (i) -/

section Rows

variable {n : ℕ}

/-- Every interior cell of a profile diagram lies in a row `< n` (the last row has no interior). -/
theorem row_lt_of_mem_southeastInterior (P : Profile n) {x : ℤ × ℤ}
    (hx : x ∈ southeastInterior P.cells) : 0 ≤ x.1 ∧ x.1 + 1 ≤ n := by
  rw [mem_southeastInterior] at hx
  have h1 := (Profile.row_of_mem_cells hx.1).1
  have h2 := (Profile.row_of_mem_cells hx.2).2
  have h3 : (x + eCell).1 = x.1 + 1 := by simp [eCell]
  omega

/-- Row `i < n` of the interior is the interval of `g_i` columns starting at the left end
`ζ_i + i` of row `i`. -/
theorem mem_southeastInterior_cells_castSucc (P : Profile n) (j : Fin n) (b : ℤ) :
    (((j.castSucc : ℕ) : ℤ), b) ∈ southeastInterior P.cells ↔
      P.zeta j.castSucc + (j : ℕ) ≤ b ∧ b < P.zeta j.castSucc + (j : ℕ) + P.g j := by
  have e : (((j.castSucc : ℕ) : ℤ), b) + eCell = (((j.succ : ℕ) : ℤ), b + 1) := by
    refine Prod.ext ?_ ?_
    · simp [eCell]
    · simp [eCell]
  rw [mem_southeastInterior, e, Profile.mem_cells_fin, Profile.mem_cells_fin]
  have h1 := P.zeta_strictAnti (Fin.castSucc_lt_succ (i := j))
  have h2 := P.xi_strictAnti (Fin.castSucc_lt_succ (i := j))
  have h3 := P.xi_succ_sub_zeta_castSucc j
  simp only [Fin.val_castSucc, Fin.val_succ]
  push_cast
  constructor <;> intro h <;> omega

/-- **`lem:discrete-profile` (i), membership.**  The interior of a profile diagram is the union,
over rows `j < n`, of the column intervals `[ζ_j + j, ζ_j + j + g_j)`; row `n` contributes
nothing. -/
theorem mem_southeastInterior_cells_iff (P : Profile n) (a b : ℤ) :
    (a, b) ∈ southeastInterior P.cells ↔ ∃ j : Fin n, ((j.castSucc : ℕ) : ℤ) = a ∧
      P.zeta j.castSucc + (j : ℕ) ≤ b ∧ b < P.zeta j.castSucc + (j : ℕ) + P.g j := by
  constructor
  · intro h
    obtain ⟨h0, h1⟩ := row_lt_of_mem_southeastInterior P h
    have h0' : 0 ≤ a := h0
    have h1' : a + 1 ≤ n := h1
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0'
    have hk : k < n := by omega
    have := (mem_southeastInterior_cells_castSucc P ⟨k, hk⟩ b).mp h
    exact ⟨⟨k, hk⟩, rfl, this⟩
  · rintro ⟨j, rfl, h⟩
    exact (mem_southeastInterior_cells_castSucc P j b).mpr h

/-- **`lem:discrete-profile` (i), count.**  `D⁻` meets row `j < n` in exactly `g_j` cells. -/
theorem card_southeastInterior_row (P : Profile n) (j : Fin n) :
    ((southeastInterior P.cells).filter fun x => x.1 = ((j.castSucc : ℕ) : ℤ)).card =
      P.g j := by
  have h : (southeastInterior P.cells).filter (fun x => x.1 = ((j.castSucc : ℕ) : ℤ)) =
      (Finset.Ico (P.zeta j.castSucc + (j : ℕ)) (P.zeta j.castSucc + (j : ℕ) + P.g j)).image
        fun c => (((j.castSucc : ℕ) : ℤ), c) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨b, (mem_southeastInterior_cells_castSucc P j b).mp hx, rfl, rfl⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨(mem_southeastInterior_cells_castSucc P j c).mpr hc, rfl⟩
  rw [h, Finset.card_image_of_injective _ (fun a b hab => by simpa using hab), Int.card_Ico]
  omega

/-- The last row of a profile diagram contains no interior cell. -/
theorem southeastInterior_row_last (P : Profile n) :
    (southeastInterior P.cells).filter (fun x => x.1 = (n : ℤ)) = ∅ := by
  refine Finset.filter_eq_empty_iff.mpr fun x hx hx1 => ?_
  have := (row_lt_of_mem_southeastInterior P hx).2
  omega

end Rows

/-! ### Discreteness criterion: `lem:discrete-profile` (ii) -/

section Discrete

variable {n : ℕ}

theorem castSucc_eq_succ_of_val_succ {j j' : Fin n} (h : (j' : ℕ) = j + 1) :
    j'.castSucc = j.succ :=
  Fin.ext (by simp [h])

/-- Interior cells in rows `j`, `j + 1` sharing a column force `r_{j+1} ≤ g_j + g_{j+1}`. -/
theorem vertical_overlap_le (P : Profile n) {j j' : Fin n} (hjj : (j' : ℕ) = j + 1) {c : ℤ}
    (h1 : P.zeta j.castSucc + (j : ℕ) ≤ c ∧ c < P.zeta j.castSucc + (j : ℕ) + P.g j)
    (h2 : P.zeta j'.castSucc + (j' : ℕ) ≤ c ∧ c < P.zeta j'.castSucc + (j' : ℕ) + P.g j') :
    (P.r j.succ : ℤ) ≤ P.g j + P.g j' := by
  rw [castSucc_eq_succ_of_val_succ hjj] at h2
  have h3 := P.zeta_castSucc j
  omega

/-- Conversely, if `r_{j+1} ≤ g_j + g_{j+1}` and both gaps are positive, the left end of the
interior interval of row `j` lies in the interval of row `j + 1`. -/
theorem vertical_overlap_exists (P : Profile n) {j j' : Fin n} (hjj : (j' : ℕ) = j + 1)
    (hr : (P.r j.succ : ℤ) ≤ P.g j + P.g j') :
    P.zeta j'.castSucc + (j' : ℕ) ≤ P.zeta j.castSucc + (j : ℕ) ∧
      P.zeta j.castSucc + (j : ℕ) < P.zeta j'.castSucc + (j' : ℕ) + P.g j' := by
  rw [castSucc_eq_succ_of_val_succ hjj]
  have h3 := P.zeta_castSucc j
  have h4 := P.g_lt_succ j
  omega

/-- **`lem:discrete-profile` (ii).**  `D⁻` is discrete if and only if every `g_i ≤ 1` and
`r_{i+1} ≥ 3` whenever `g_i = g_{i+1} = 1`.  Here `j'` is the gap index following `j`, so that the
row between the two gaps is `j.succ`. -/
theorem discreteInterior_cells_iff (P : Profile n) :
    DiscreteInterior P.cells ↔
      (∀ j : Fin n, P.g j ≤ 1) ∧
      (∀ j j' : Fin n, (j' : ℕ) = j + 1 → P.g j = 1 → P.g j' = 1 → 3 ≤ P.r j.succ) := by
  constructor
  · intro hD
    refine ⟨fun j => ?_, fun j j' hjj hg hg' => ?_⟩
    · by_contra hlt
      have hx := (mem_southeastInterior_cells_castSucc P j (P.zeta j.castSucc + (j : ℕ))).mpr
        ⟨le_refl _, by omega⟩
      have hy := (mem_southeastInterior_cells_castSucc P j
        (P.zeta j.castSucc + (j : ℕ) + 1)).mpr ⟨by omega, by omega⟩
      exact hD _ hx _ hy (cellAdj_iff.mpr (Or.inl ⟨rfl, Or.inr rfl⟩))
    · by_contra hlt
      have hx := (mem_southeastInterior_cells_castSucc P j (P.zeta j.castSucc + (j : ℕ))).mpr
        ⟨le_refl _, by omega⟩
      have hy := (mem_southeastInterior_cells_castSucc P j' (P.zeta j.castSucc + (j : ℕ))).mpr
        (vertical_overlap_exists P hjj (by omega))
      refine hD _ hx _ hy (cellAdj_iff.mpr (Or.inr ⟨rfl, Or.inr ?_⟩))
      change ((j'.castSucc : ℕ) : ℤ) = ((j.castSucc : ℕ) : ℤ) + 1
      simp only [Fin.val_castSucc]
      omega
  · rintro ⟨hg1, hg2⟩ ⟨a, b⟩ hx ⟨a', b'⟩ hy hadj
    obtain ⟨j, rfl, hj1, hj2⟩ := (mem_southeastInterior_cells_iff P a b).mp hx
    obtain ⟨j', rfl, hj1', hj2'⟩ := (mem_southeastInterior_cells_iff P a' b').mp hy
    have hadj' := cellAdj_iff.mp hadj
    have hgj := hg1 j
    have hgj' := hg1 j'
    dsimp only at hadj'
    rcases hadj' with ⟨hr, hc | hc⟩ | ⟨hc, hr | hr⟩
    · have hjj : j' = j := Fin.ext (by simp only [Fin.val_castSucc] at hr; omega)
      subst hjj
      omega
    · have hjj : j' = j := Fin.ext (by simp only [Fin.val_castSucc] at hr; omega)
      subst hjj
      omega
    · have hjj : (j : ℕ) = j' + 1 := by simp only [Fin.val_castSucc] at hr; omega
      subst hc
      have h5 := vertical_overlap_le P hjj ⟨hj1', hj2'⟩ ⟨hj1, hj2⟩
      have h6 := hg2 j' j hjj (by omega) (by omega)
      omega
    · have hjj : (j' : ℕ) = j + 1 := by simp only [Fin.val_castSucc] at hr; omega
      subst hc
      have h5 := vertical_overlap_le P hjj ⟨hj1, hj2⟩ ⟨hj1', hj2'⟩
      have h6 := hg2 j j' hjj (by omega) (by omega)
      omega

end Discrete

/-! ### The Jacobi--Trudi matrix is upper Hessenberg -/

section Hessenberg

variable {n : ℕ}

/-- Upper Hessenberg shape: every entry below the first subdiagonal vanishes. -/
def IsUpperHessenberg {N : ℕ} {R : Type*} [Zero R] (M : Matrix (Fin N) (Fin N) R) : Prop :=
  ∀ i j : Fin N, (j : ℕ) + 1 < (i : ℕ) → M i j = 0

/-- The Jacobi--Trudi entry `h_k` vanishes exactly for `k < 0`. -/
theorem hh_eq_zero_iff (k : ℤ) : hh k = 0 ↔ k < 0 := by
  constructor
  · intro h
    by_contra hk
    have hk' : ¬ k < 0 := hk
    have hne : hh k ≠ 0 := by
      unfold hh
      rw [ite_eq_right hk']
      unfold hPos
      split_ifs with h0
      · exact MvPolynomial.X_ne_zero _
      · exact one_ne_zero
    exact hne h
  · intro hk
    exact hh_of_neg hk

/-- The subdiagonal entries of the Jacobi--Trudi matrix are `h_{g_j}`. -/
theorem jtMatrix_subdiag (P : Profile n) (j : Fin n) :
    jtMatrix P.xi P.zeta j.succ j.castSucc = hh (P.g j) := by
  simp only [jtMatrix, Matrix.of_apply, P.xi_succ_sub_zeta_castSucc j]

/-- The second subdiagonal entry is `h_{g_j + g_{j+1} - r_{j+1}}`. -/
theorem jtMatrix_second_subdiag (P : Profile n) {j j' : Fin n} (hjj : (j' : ℕ) = j + 1) :
    jtMatrix P.xi P.zeta j'.succ j.castSucc = hh ((P.g j : ℤ) + P.g j' - P.r j.succ) := by
  have e := castSucc_eq_succ_of_val_succ hjj
  have h1 := P.xi_succ_sub_zeta_castSucc j'
  have h2 := P.zeta_castSucc j
  rw [e] at h1
  simp only [jtMatrix, Matrix.of_apply]
  congr 1
  omega

/-- The Jacobi--Trudi matrix is upper Hessenberg exactly when `ξ_{j+2} < ζ_j` for every `j`,
i.e. `r_{j+1} > g_j + g_{j+1}`. -/
theorem isUpperHessenberg_jtMatrix_iff (P : Profile n) :
    IsUpperHessenberg (jtMatrix P.xi P.zeta) ↔
      ∀ j j' : Fin n, (j' : ℕ) = j + 1 → P.xi j'.succ < P.zeta j.castSucc := by
  constructor
  · intro H j j' hjj
    have h := H j'.succ j.castSucc (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
    have h0 : hh (P.xi j'.succ - P.zeta j.castSucc) = 0 := h
    have := (hh_eq_zero_iff _).mp h0
    omega
  · intro H i j hij
    have hi := i.isLt
    have hjn : (j : ℕ) < n := by omega
    have hjn' : (j : ℕ) + 1 < n := by omega
    have hH := H ⟨(j : ℕ), hjn⟩ ⟨(j : ℕ) + 1, hjn'⟩ rfl
    have e1 : (⟨(j : ℕ), hjn⟩ : Fin n).castSucc = j := Fin.ext rfl
    have h2 : (⟨(j : ℕ) + 1, hjn'⟩ : Fin n).succ ≤ i := by
      rw [Fin.le_def]
      simp only [Fin.val_succ]
      omega
    have h3 := P.xi_strictAnti.antitone h2
    rw [e1] at hH
    simp only [jtMatrix, Matrix.of_apply]
    exact (hh_eq_zero_iff _).mpr (by omega)

/-- **`lem:discrete-profile` (ii), second form.**  `D⁻` is discrete if and only if every
`g_i ≤ 1` and the Jacobi--Trudi matrix is upper Hessenberg. -/
theorem discreteInterior_cells_iff_hessenberg (P : Profile n) :
    DiscreteInterior P.cells ↔
      (∀ j : Fin n, P.g j ≤ 1) ∧ IsUpperHessenberg (jtMatrix P.xi P.zeta) := by
  rw [discreteInterior_cells_iff, isUpperHessenberg_jtMatrix_iff]
  constructor
  · rintro ⟨hg, h3⟩
    refine ⟨hg, fun j j' hjj => ?_⟩
    have e := castSucc_eq_succ_of_val_succ hjj
    have h1 := P.xi_succ_sub_zeta_castSucc j'
    rw [e] at h1
    have h2 := P.zeta_castSucc j
    have h4 := P.g_lt_succ j
    have h5 := P.g_lt_castSucc j'
    rw [e] at h5
    have hgj := hg j
    have hgj' := hg j'
    by_cases hb : P.g j = 1 ∧ P.g j' = 1
    · have := h3 j j' hjj hb.1 hb.2
      omega
    · omega
  · rintro ⟨hg, hH⟩
    refine ⟨hg, fun j j' hjj hg1 hg2 => ?_⟩
    have h0 := hH j j' hjj
    have e := castSucc_eq_succ_of_val_succ hjj
    have h1 := P.xi_succ_sub_zeta_castSucc j'
    rw [e] at h1
    have h2 := P.zeta_castSucc j
    omega

end Hessenberg

/-- The southeast interior commutes with translation. -/
theorem southeastInterior_translate (v : ℤ × ℤ) (D : Diagram) :
    southeastInterior (translate v D) = translate v (southeastInterior D) := by
  ext x
  simp only [mem_southeastInterior, mem_translate]
  rw [show x + eCell - v = x - v + eCell by abel]

/-- Discreteness is a property of the diagram up to translation. -/
theorem discreteInterior_translate (v : ℤ × ℤ) (D : Diagram) :
    DiscreteInterior (translate v D) ↔ DiscreteInterior D := by
  unfold DiscreteInterior
  rw [southeastInterior_translate]
  constructor
  · intro h x hx y hy ha
    apply h (x + v) (by rw [mem_translate, add_sub_cancel_right]; exact hx)
      (y + v) (by rw [mem_translate, add_sub_cancel_right]; exact hy)
    exact (cellAdj_add_iff v x y).mpr ha
  · intro h x hx y hy ha
    rw [mem_translate] at hx hy
    apply h (x - v) hx (y - v) hy
    simpa only [sub_eq_add_neg] using (cellAdj_add_iff (-v) x y).mpr ha

/-- For a connected skew diagram, the actual-cell criterion is the criterion on its profile. -/
theorem discreteInterior_iff_profile {D : Diagram} (hD : IsConnectedSkew D) :
    DiscreteInterior D ↔
      (∀ j, (cellProfile D).2.g j ≤ 1) ∧
      IsUpperHessenberg (jtMatrix (cellProfile D).2.xi (cellProfile D).2.zeta) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  conv_lhs => rw [hv, discreteInterior_translate]
  exact discreteInterior_cells_iff_hessenberg _

/-- Transposing interchanges rows and columns of the southeast interior. -/
theorem southeastInterior_transpose (D : Diagram) :
    southeastInterior (transpose D) = transpose (southeastInterior D) := by
  ext x
  simp only [mem_southeastInterior, mem_transpose]
  have he : (x + eCell).swap = x.swap + eCell := by
    ext <;> rfl
  rw [he]

/-- Discreteness of the southeast interior survives transposition. -/
theorem discreteInterior_transpose (D : Diagram) :
    DiscreteInterior (transpose D) ↔ DiscreteInterior D := by
  unfold DiscreteInterior
  rw [southeastInterior_transpose]
  constructor
  · intro h x hx y hy hxy
    apply h x.swap (by simpa only [mem_transpose, Prod.swap_swap] using hx)
      y.swap (by simpa only [mem_transpose, Prod.swap_swap] using hy)
    exact (cellAdj_swap_iff _ _).mpr hxy
  · intro h x hx y hy hxy
    apply h x.swap (mem_transpose.mp hx) y.swap (mem_transpose.mp hy)
    exact (cellAdj_swap_iff _ _).mpr hxy

end SkewGluing
