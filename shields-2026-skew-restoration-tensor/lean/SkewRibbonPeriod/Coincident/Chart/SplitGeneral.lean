-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/SplitGeneral.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/SplitGeneral.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/SplitGeneral.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.SplitChart

/-!
# The marked/private split for distinct row and column index types

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`).

Rows are indexed by `R` with betas `ρ` and columns by `C` with betas `κ`.  The matrix
`(topE (ρ i) (κ j))` vanishes from a row to a column of a strictly lower band
(`topE_split_zero`).  When the marked rows and columns are equinumerous and every private band has
as many rows as columns, there is a band-preserving bijection of rows with columns, and the
determinant for any bijection `e₀` (for instance the sorted pairing of the two beta lists) is
`±` the marked determinant times the product of the private diagonal band determinants
(`det_split_general`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {R C : Type*} [Fintype R] [DecidableEq R] [Fintype C]
  [DecidableEq C]

theorem topE_split_zero (g u L : ℕ) (hg : 0 < g) (lo x : ℕ → K) (ρ : R → ℕ) (κ : C → ℕ)
    (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L) (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L)
    (i : R) (j : C) (hlt : splitBand g u L κ j < splitBand g u L ρ i) :
    topE g u lo x (ρ i) (κ j) = 0 := by
  by_cases hi : ρ i % g ≤ u
  · have hj : ¬ κ j % g ≤ u := by
      intro hj
      have : splitBand g u L κ j = Fin.last L := by simp [splitBand, hj]
      rw [this] at hlt
      have : splitBand g u L ρ i = Fin.last L := by simp [splitBand, hi]
      rw [this] at hlt
      exact lt_irrefl _ hlt
    exact topE_zero_of_residue g u lo x (by omega)
  · have hj : ¬ κ j % g ≤ u := by
      intro hj
      have h1 : splitBand g u L κ j = Fin.last L := by simp [splitBand, hj]
      have h2 : splitBand g u L ρ i =
          ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by
        simp [splitBand, hi]
      rw [h1, h2, Fin.lt_def] at hlt
      change L < L - 1 - ρ i / g at hlt
      exact absurd hlt (not_lt.mpr (le_trans (Nat.sub_le _ _) (Nat.sub_le _ _)))
    have h1 : splitBand g u L κ j =
        ⟨L - 1 - κ j / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by
      simp [splitBand, hj]
    have h2 : splitBand g u L ρ i =
        ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by
      simp [splitBand, hi]
    rw [h1, h2, Fin.lt_def] at hlt
    change L - 1 - κ j / g < L - 1 - ρ i / g at hlt
    have := hbdρ i hi
    have := hbdκ j hj
    exact topE_zero_of_band g u lo x hg (by omega)

theorem splitBand_eq_last {g u L : ℕ} {ι : Type*} (ρ : ι → ℕ) (i : ι)
    (hbd : ¬ ρ i % g ≤ u → ρ i / g < L) :
    splitBand g u L ρ i = Fin.last L ↔ ρ i % g ≤ u := by
  by_cases h : ρ i % g ≤ u
  · simp [splitBand, h]
  · have hb := hbd h
    have h2 : splitBand g u L ρ i =
        ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by
      simp [splitBand, h]
    rw [h2]
    constructor
    · intro hh
      have h3 : L - 1 - ρ i / g = L := congrArg Fin.val hh
      clear hh h2
      generalize ρ i / g = q at hb h3
      omega
    · intro hh; exact absurd hh h

theorem splitBand_eq_of_lt {g u L : ℕ} {ι : Type*} (ρ : ι → ℕ) (i : ι) (k : Fin (L + 1))
    (hk : (k : ℕ) < L) (hbd : ¬ ρ i % g ≤ u → ρ i / g < L) :
    splitBand g u L ρ i = k ↔ (¬ ρ i % g ≤ u ∧ ρ i / g = L - 1 - k) := by
  by_cases h : ρ i % g ≤ u
  · have h1 : splitBand g u L ρ i = Fin.last L := by simp [splitBand, h]
    rw [h1]
    constructor
    · intro hh
      have := congrArg Fin.val hh
      simp only [Fin.val_last] at this
      omega
    · rintro ⟨hh, _⟩; exact absurd h hh
  · have h2 : splitBand g u L ρ i =
        ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by
      simp [splitBand, h]
    rw [h2]
    constructor
    · intro hh
      have h3 : L - 1 - ρ i / g = (k : ℕ) := congrArg Fin.val hh
      clear hh h2
      refine ⟨h, ?_⟩
      have hb := hbd h
      generalize ρ i / g = q at h3 hb
      generalize (k : ℕ) = kk at h3 hk ⊢
      omega
    · rintro ⟨_, hh⟩
      apply Fin.ext
      change L - 1 - ρ i / g = k
      omega

/-- The fibers of the band function have as many rows as columns. -/
theorem band_card_eq (g u L : ℕ) (ρ : R → ℕ) (κ : C → ℕ)
    (hmk : (Finset.univ.filter fun i => ρ i % g ≤ u).card =
      (Finset.univ.filter fun j => κ j % g ≤ u).card)
    (hpr : ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L)
    (k : Fin (L + 1)) :
    Fintype.card {i : R // splitBand g u L ρ i = k} =
      Fintype.card {j : C // splitBand g u L κ j = k} := by
  rw [Fintype.card_subtype, Fintype.card_subtype]
  by_cases hk : k = Fin.last L
  · subst hk
    simp only [splitBand_eq_last _ _ (hbdρ _), splitBand_eq_last _ _ (hbdκ _)]
    exact hmk
  · have hkL : (k : ℕ) < L := by
      have := k.2; have : (k : ℕ) ≠ L := fun h => hk (Fin.ext (by simpa using h)); omega
    simp only [fun i => splitBand_eq_of_lt (g := g) (u := u) ρ i k hkL (hbdρ i),
      fun j => splitBand_eq_of_lt (g := g) (u := u) κ j k hkL (hbdκ j)]
    exact hpr (L - 1 - k) (by omega)

/-- `eq:marked-floor` for distinct row and column index types: the determinant for any pairing
`e₀` of rows with columns is `±` the marked determinant times the product of the private
diagonal band determinants, taken in a band-preserving pairing `e`. -/
theorem det_split_general (g u L : ℕ) (hg : 0 < g) (lo x : ℕ → K) (ρ : R → ℕ) (κ : C → ℕ)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L)
    (hmk : (Finset.univ.filter fun i => ρ i % g ≤ u).card =
      (Finset.univ.filter fun j => κ j % g ≤ u).card)
    (hpr : ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card)
    (e₀ : R ≃ C) :
    ∃ (e : R ≃ C) (ε : K), (ε = 1 ∨ ε = -1) ∧
      ((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e₀).det =
        ε * (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) (Fin.last L)).det *
          ∏ k : Fin L, (((Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).submatrix id e).toSquareBlock
            (splitBand g u L ρ) k.castSucc).det := by
  classical
  obtain ⟨e, he⟩ : ∃ e : R ≃ C, ∀ i, splitBand g u L κ (e i) = splitBand g u L ρ i := by
    refine ⟨Equiv.ofFiberEquiv (f := splitBand g u L ρ) (g := splitBand g u L κ)
      fun k => Fintype.equivOfCardEq (band_card_eq g u L ρ κ hmk hpr hbdρ hbdκ k),
      fun i => Equiv.ofFiberEquiv_map _ i⟩
  set A : Matrix R C K := Matrix.of fun i j => topE g u lo x (ρ i) (κ j) with hA
  have hz : ∀ i j, splitBand g u L ρ j < splitBand g u L ρ i → (A.submatrix id e) i j = 0 := by
    intro i j hlt
    rw [← he j] at hlt
    exact topE_split_zero g u L hg lo x ρ κ hbdκ hbdρ i (e j) hlt
  have hdet := det_marked_floor (A.submatrix id e) (splitBand g u L ρ) hz
  let σ : Equiv.Perm R := e.trans e₀.symm
  have hperm : (A.submatrix id e).det = Equiv.Perm.sign σ * (A.submatrix id e₀).det := by
    have : A.submatrix id e = (A.submatrix id e₀).submatrix id σ := by
      ext i j; simp [σ]
    rw [this, Matrix.det_permute']
  refine ⟨e, ((Equiv.Perm.sign σ : ℤˣ) : ℤ), ?_, ?_⟩
  · rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  · have h2 : ((Equiv.Perm.sign σ : ℤˣ) : K) * ((Equiv.Perm.sign σ : ℤˣ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    have : (A.submatrix id e₀).det = ((Equiv.Perm.sign σ : ℤˣ) : K) * (A.submatrix id e).det := by
      rw [hperm, ← mul_assoc, h2, one_mul]
    rw [this, hdet]
    ring

end SkewRibbonPeriod
