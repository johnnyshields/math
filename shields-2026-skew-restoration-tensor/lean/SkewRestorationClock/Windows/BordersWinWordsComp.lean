/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinWordsComp.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinInv
import SkewRestorationClock.Operators.WordLink

/-!
# The words of an occurrence are those of the mate on its window

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their supports give the actual directed windows by the coframe coordinates."

For a positive component `[a, b]` of the flags of a profile `P` (rows `profRows P`, columns
`profCols P`), the words `X`, `Y` of the diagram of the component (`compProfile`) at the positions
`1, …, b - a` are the words of `P.cells` at `a + 1, …, b` (`wordsComp_eq`).  The columns of the
component are the selected columns of `P` at the positions `a + j`, and its rows the selected rows.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  Finset PowerSeries

variable {n : ℕ}

theorem exists_xi_iff_mem (P : Profile n) (x : ℕ) (hx : 0 < x) :
    (∃ i : Fin (n + 1), P.xi i = (x : ℤ)) ↔ x ∈ profRows P ∨ x = Prof.span P := by
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · right
      have : P.xi 0 = (Prof.span P : ℤ) := by
        have := P.xi_pos 0
        unfold Prof.span; omega
      omega
    · left
      have := P.xi_pos j.succ
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, by omega⟩
  · rintro (h | rfl)
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
      refine ⟨j.succ, ?_⟩
      have := P.xi_pos j.succ
      omega
    · refine ⟨0, ?_⟩
      have := P.xi_pos 0
      unfold Prof.span; omega

theorem exists_zeta_iff_mem (P : Profile n) (x : ℕ) (hx : 0 < x) :
    (∃ i : Fin (n + 1), P.zeta i = (x : ℤ)) ↔ x ∈ profCols P := by
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · have := P.zeta_nonneg j.castSucc
      exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, by omega⟩
    · rw [P.zeta_last] at hi
      omega
  · intro h
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 h
    refine ⟨j.castSucc, ?_⟩
    have := P.zeta_nonneg j.castSucc
    omega

/-- **The words of the diagram of a positive component are those of the profile.**  For
`1 ≤ j ≤ b - a`, the words `X`, `Y` of `compProfile h` at `j` are those of `P.cells` at `a + j`. -/
theorem wordsComp_eq (P : Profile n) {a b : ℕ} (h : IsPosComp (profRows P, profCols P) a b) {j : ℕ}
    (hj1 : 1 ≤ j) (hj : j ≤ b - a) :
    wordX (compProfile h).cells j = wordX P.cells (a + j) ∧
      wordY (compProfile h).cells j = wordY P.cells (a + j) := by
  have hb := (posComp_b h).1
  have hbs := rows_lt_span P hb
  have hab := h.1
  constructor
  · rw [Prof.wordX_cells, Prof.wordX_cells]
    have e : (∃ i, (compProfile h).xi i = (j : ℤ)) ↔ ∃ i : Fin (n + 1), P.xi i = ((a + j : ℕ) : ℤ) := by
      rw [exists_xi_iff_mem P (a + j) (by omega)]
      constructor
      · rintro ⟨i, hi⟩
        rw [compProfile_xi] at hi
        have hm := decEnum_mem (compSet (profRows P) a b) (compCard h) i
        have hi' : decEnum (compSet (profRows P) a b) (compCard h) i = j := by exact_mod_cast hi
        rw [hi'] at hm
        exact Or.inl (mem_compSet_iff.1 hm).2
      · rintro (hm | hm)
        · obtain ⟨i, hi⟩ := exists_decEnum (compSet (profRows P) a b) (compCard h)
            (mem_compSet_iff.2 ⟨by omega, hm⟩ : j ∈ compSet (profRows P) a b)
          exact ⟨i, by rw [compProfile_xi, hi]⟩
        · omega
    simp only [e]
  · rw [Prof.wordY_cells, Prof.wordY_cells]
    have e : (∃ i, (compProfile h).zeta i = (j : ℤ)) ↔ ∃ i : Fin (n + 1), P.zeta i = ((a + j : ℕ) : ℤ) := by
      rw [exists_zeta_iff_mem P (a + j) (by omega)]
      constructor
      · rintro ⟨i, hi⟩
        rw [compProfile_zeta] at hi
        have hm := decEnum_mem (compSet (profCols P) a b) (compCardA h) i
        have hi' : decEnum (compSet (profCols P) a b) (compCardA h) i = j := by exact_mod_cast hi
        rw [hi'] at hm
        exact (mem_compSet_iff.1 hm).2
      · intro hm
        obtain ⟨i, hi⟩ := exists_decEnum (compSet (profCols P) a b) (compCardA h)
          (mem_compSet_iff.2 ⟨by omega, hm⟩ : j ∈ compSet (profCols P) a b)
        exact ⟨i, by rw [compProfile_zeta, hi]⟩
    simp only [e]

end SkewRestorationClock.Windows
