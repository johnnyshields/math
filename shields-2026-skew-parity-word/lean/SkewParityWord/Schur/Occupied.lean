/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Schur.Connected

/-!
# The unpadded frame of a connected diagram uses only its occupied rows

Formalizes `shields-2026-skew-parity-word.tex`, «Introduction» (`sec:intro`), the sentence «For a
nonempty connected diagram, its unpadded frame uses only the occupied rows».  The occupied rows of
a connected skew diagram `λ / μ` form a band `u₀, …, u₀ + r - 1` (`exists_occupied_band`), since a
chain of adjacent cells changes the row by at most one at each step
(`occupied_between_of_connected`).  Deleting the `u₀` empty rows above the band translates the cell
set up by `u₀` rows, which does not change the skew Schur function
(`Shields.skewSchur_translate`), and the translated diagram is in the situation of
`exists_unpaddedConnected_of_connected`.  The result, `exists_unpaddedConnected_of_cellsConnected`,
has no hypothesis on which rows are occupied.

Sorry-free.
-/

namespace SkewParityWord

open Finset Shields

variable {R : Type*} [CommRing R] [Algebra ℚ R] {lam mu : YoungDiagram}

/-- A diagram has no row from the length of its first column on. -/
theorem rowLen_eq_zero_of_colLen_le (lam : YoungDiagram) {i : ℕ} (hi : lam.colLen 0 ≤ i) :
    lam.rowLen i = 0 := by
  by_contra h
  have hmem : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.pos_of_ne_zero h)
  have := YoungDiagram.mem_iff_lt_colLen.mp hmem
  omega

/-- **The occupied rows of a connected diagram form a band.**  There are `u₀` and `r > 0` such
that the occupied rows (`μ_u < λ_u`) are exactly `u₀, …, u₀ + r - 1`. -/
theorem exists_occupied_band (hconn : CellsConnected (skewCells lam mu)) :
    ∃ u₀ r : ℕ, 0 < r ∧ (∀ t, t < r → mu.rowLen (u₀ + t) < lam.rowLen (u₀ + t)) ∧
      ∀ u, mu.rowLen u < lam.rowLen u → u₀ ≤ u ∧ u < u₀ + r := by
  classical
  obtain ⟨⟨i, j⟩, hc⟩ := hconn.1
  have hij := mem_skewCells_iff_row.mp hc
  set O : Finset ℕ := (range (lam.colLen 0)).filter fun u ↦ mu.rowLen u < lam.rowLen u with hO
  have hmemO : ∀ u, u ∈ O ↔ mu.rowLen u < lam.rowLen u := by
    intro u
    rw [hO, Finset.mem_filter, Finset.mem_range]
    refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
    by_contra hu
    have := rowLen_eq_zero_of_colLen_le lam (by omega : lam.colLen 0 ≤ u)
    omega
  have hne : O.Nonempty := ⟨i, (hmemO i).mpr (by omega)⟩
  have hmin := O.min'_mem hne
  have hmax := O.max'_mem hne
  have hle : O.min' hne ≤ O.max' hne := O.min'_le _ hmax
  refine ⟨O.min' hne, O.max' hne + 1 - O.min' hne, by omega, fun t ht ↦ ?_, fun u hu ↦ ?_⟩
  · exact occupied_between_of_connected hconn ((hmemO _).mp hmin) ((hmemO _).mp hmax)
      (by omega) (by omega)
  · have hu' := (hmemO u).mpr hu
    have h1 := O.min'_le u hu'
    have h2 := O.le_max' u hu'
    omega

/-- **The unpadded frame of a connected diagram.**  For any Young diagrams `λ`, `μ` such that the
cell set of `λ / μ` is connected, no hypothesis on which rows are occupied, the skew Schur
function of `λ / μ` is `s_{X,Y}` for a flag pair in its unpadded frame: `y_1 = 0`, `x_r = N`, and
only the occupied rows. -/
theorem exists_unpaddedConnected_of_cellsConnected (hconn : CellsConnected (skewCells lam mu)) :
    ∃ (N r : ℕ) (F : FlagPair N r), F.UnpaddedConnected ∧
      ∀ (n : ℕ) (β : ℕ → R), alphabetEval n β F.s = skewSchur lam mu n β := by
  obtain ⟨u₀, r, hr, hocc, hband⟩ := exists_occupied_band hconn
  let lam' : YoungDiagram := rowsDiagram (fun t : Fin r ↦ lam.rowLen (u₀ + t))
    (fun a b hab ↦ lam.rowLen_anti _ _ (by have := Fin.le_def.mp hab; omega))
  let mu' : YoungDiagram := rowsDiagram (fun t : Fin r ↦ mu.rowLen (u₀ + t))
    (fun a b hab ↦ mu.rowLen_anti _ _ (by have := Fin.le_def.mp hab; omega))
  have hl' : ∀ t, t < r → lam'.rowLen t = lam.rowLen (u₀ + t) := fun t ht ↦
    rowLen_rowsDiagram (⟨t, ht⟩ : Fin r)
  have hm' : ∀ t, t < r → mu'.rowLen t = mu.rowLen (u₀ + t) := fun t ht ↦
    rowLen_rowsDiagram (⟨t, ht⟩ : Fin r)
  have hl0 : ∀ t, r ≤ t → lam'.rowLen t = 0 := fun t ht ↦ rowLen_rowsDiagram_of_le ht
  have hm0 : ∀ t, r ≤ t → mu'.rowLen t = 0 := fun t ht ↦ rowLen_rowsDiagram_of_le ht
  have hocc' : ∀ t, t < r → mu'.rowLen t < lam'.rowLen t := fun t ht ↦ by
    rw [hl' t ht, hm' t ht]
    exact hocc t ht
  have hmu' : mu' ≤ lam' := rowsDiagram_le fun t ↦ (hocc t t.2).le
  have h : ∀ i j, (i, j) ∈ skewCells lam' mu' ↔ (i + u₀, j + 0) ∈ skewCells lam mu := by
    intro i j
    rw [mem_skewCells_iff_row, mem_skewCells_iff_row]
    by_cases hi : i < r
    · rw [hl' i hi, hm' i hi, Nat.add_comm i u₀, Nat.add_zero]
    · rw [hl0 i (by omega), hm0 i (by omega)]
      constructor
      · intro hc
        omega
      · rintro ⟨h1, h2⟩
        have := (hband (i + u₀) (by omega)).2
        omega
  have hlow : ∀ i j, (i, j) ∈ skewCells lam mu → u₀ ≤ i ∧ 0 ≤ j := fun i j hc ↦ by
    have := mem_skewCells_iff_row.mp hc
    exact ⟨(hband i (by omega)).1, Nat.zero_le _⟩
  have hconn' : CellsConnected (skewCells lam' mu') :=
    (cellsConnected_skewCells_iff hr hl0 hocc').mpr fun t ht ↦ by
      rw [hm' t (by omega), hl' (t + 1) ht]
      exact lt_rowLen_succ_of_connected hconn (hocc t (by omega)) (hocc (t + 1) ht)
  obtain ⟨N, F, hF, hs⟩ := exists_unpaddedConnected_of_connected (R := R) hmu' hr hl0 hocc' hconn'
  refine ⟨N, r, F, hF, fun n β ↦ ?_⟩
  rw [hs n β]
  exact (skewSchur_translate h hlow β).symm

/-! ## Non-vacuity -/

/-- Smallest instance: the one-cell diagram `(1) / ∅` is connected, and the general form gives it
a flag pair in its unpadded frame with no hypothesis on the occupied rows. -/
example :
    let lam := rowsDiagram (fun _ : Fin 1 ↦ 1) (fun _ _ _ ↦ le_rfl)
    ∃ (N r : ℕ) (F : FlagPair N r), F.UnpaddedConnected ∧
      ∀ (n : ℕ) (β : ℕ → ℚ), alphabetEval n β F.s = skewSchur lam ⊥ n β := by
  intro lam
  have hl : lam.rowLen 0 = 1 := rowLen_rowsDiagram (0 : Fin 1)
  have h0 : (⊥ : YoungDiagram).rowLen 0 = 0 := by simp [YoungDiagram.rowLen]
  have hocc : ∀ u, u < 1 → (⊥ : YoungDiagram).rowLen u < lam.rowLen u := fun u hu ↦ by
    obtain rfl : u = 0 := by omega
    rw [h0, hl]
    exact one_pos
  exact exists_unpaddedConnected_of_cellsConnected
    ((cellsConnected_skewCells_iff Nat.one_pos (fun i hi ↦ rowLen_rowsDiagram_of_le hi) hocc).mpr
      fun u hu ↦ by omega)

end SkewParityWord
