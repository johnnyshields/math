-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/OwnerPartition.lean (imported by the absorbed window-exit modules)
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/OwnerPartition.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Max
import SkewGluing.CellProfile

/-!
# Minimum Jacobi–Trudi indices

For a connected skew diagram, let `δ` be the smallest positive raw Jacobi–Trudi index and
`μ` the smallest diagonal index. Both minima are attained. The three cases distinguish
`δ < μ` from the two possibilities for the sites attaining `δ` when `δ = μ`.
-/

namespace SkewAreaInduction

open SkewGluing

variable {n : ℕ}

/-- The raw Jacobi–Trudi index at the row `i` and column `j` of the profile board. -/
def rawIndex (P : Profile n) (i j : Fin (n + 1)) : ℤ := P.xi i - P.zeta j

/-- Each diagonal index is positive: it is the length of the corresponding row. -/
theorem raw_index_diagonal_pos (P : Profile n) (i : Fin (n + 1)) : 0 < rawIndex P i i := by
  rw [rawIndex, P.xi_sub_zeta]
  exact_mod_cast P.r_pos i

private def positiveRawIndices (P : Profile n) : Finset ℤ :=
  ((Finset.univ : Finset (Fin (n + 1) × Fin (n + 1))).image
    (fun ij ↦ rawIndex P ij.1 ij.2)).filter (fun k ↦ 0 < k)

private theorem mem_positiveRawIndices (P : Profile n) {k : ℤ} :
    k ∈ positiveRawIndices P ↔ 0 < k ∧ ∃ i j, rawIndex P i j = k := by
  rw [positiveRawIndices, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨i, j⟩, _, hij⟩, hpos⟩
    exact ⟨hpos, i, j, hij⟩
  · rintro ⟨hpos, i, j, hij⟩
    exact ⟨⟨(i, j), Finset.mem_univ _, hij⟩, hpos⟩

private theorem positiveRawIndices_nonempty (P : Profile n) : (positiveRawIndices P).Nonempty :=
  ⟨rawIndex P 0 0, (mem_positiveRawIndices P).2 ⟨raw_index_diagonal_pos P 0, 0, 0, rfl⟩⟩

private def diagonalIndices (P : Profile n) : Finset ℤ :=
  Finset.univ.image fun i ↦ rawIndex P i i

private theorem mem_diagonalIndices (P : Profile n) {k : ℤ} :
    k ∈ diagonalIndices P ↔ ∃ i, rawIndex P i i = k := by
  simp only [diagonalIndices, Finset.mem_image, Finset.mem_univ, true_and]

private theorem diagonalIndices_nonempty (P : Profile n) : (diagonalIndices P).Nonempty :=
  ⟨rawIndex P 0 0, (mem_diagonalIndices P).2 ⟨0, rfl⟩⟩

/-- The minimum positive raw Jacobi–Trudi index `δ`; zero and negative entries are omitted. -/
def minPositiveRawIndex (P : Profile n) : ℤ :=
  (positiveRawIndices P).min' (positiveRawIndices_nonempty P)

/-- The minimum diagonal Jacobi–Trudi index `μ`. -/
def minDiagonalIndex (P : Profile n) : ℤ :=
  (diagonalIndices P).min' (diagonalIndices_nonempty P)

/-- The positive minimum is attained on the board and bounds all positive raw indices below. -/
theorem min_positive_raw_index_spec (P : Profile n) :
    0 < minPositiveRawIndex P ∧
      (∃ i j, rawIndex P i j = minPositiveRawIndex P) ∧
      ∀ i j, 0 < rawIndex P i j → minPositiveRawIndex P ≤ rawIndex P i j := by
  have hmem : minPositiveRawIndex P ∈ positiveRawIndices P :=
    Finset.min'_mem _ (positiveRawIndices_nonempty P)
  obtain ⟨hpos, hsite⟩ := (mem_positiveRawIndices P).1 hmem
  refine ⟨hpos, hsite, fun i j hij ↦ ?_⟩
  exact Finset.min'_le _ _ ((mem_positiveRawIndices P).2 ⟨hij, i, j, rfl⟩)

/-- The diagonal minimum is attained on the diagonal and bounds all diagonal indices below. -/
theorem min_diagonal_index_spec (P : Profile n) :
    (∃ i, rawIndex P i i = minDiagonalIndex P) ∧
      ∀ i, minDiagonalIndex P ≤ rawIndex P i i := by
  have hmem : minDiagonalIndex P ∈ diagonalIndices P :=
    Finset.min'_mem _ (diagonalIndices_nonempty P)
  refine ⟨(mem_diagonalIndices P).1 hmem, fun i ↦ ?_⟩
  exact Finset.min'_le _ _ ((mem_diagonalIndices P).2 ⟨i, rfl⟩)

/-- The diagonal minimum is positive, so the minimum over positive entries is at most it. -/
theorem min_positive_raw_index_le_min_diagonal_index (P : Profile n) :
    minPositiveRawIndex P ≤ minDiagonalIndex P := by
  obtain ⟨i, hi⟩ := (min_diagonal_index_spec P).1
  rw [← hi]
  exact (min_positive_raw_index_spec P).2.2 i i (raw_index_diagonal_pos P i)

/-- Owner A: `δ = μ`, and every site attaining `δ` is diagonal. -/
def OwnerPureDiagonal (D : Diagram) : Prop :=
  let P := (cellProfile D).2
  IsConnectedSkew D ∧ minPositiveRawIndex P = minDiagonalIndex P ∧
    ∀ i j, rawIndex P i j = minPositiveRawIndex P → i = j

/-- Owner C: `δ < μ`, so the positive minimum is strictly below every diagonal index. -/
def OwnerStrictBelowDiagonal (D : Diagram) : Prop :=
  let P := (cellProfile D).2
  IsConnectedSkew D ∧ minPositiveRawIndex P < minDiagonalIndex P

/-- Owner E: `δ = μ`, and an off-diagonal site also attains `δ`. -/
def OwnerOffDiagonalTie (D : Diagram) : Prop :=
  let P := (cellProfile D).2
  IsConnectedSkew D ∧ minPositiveRawIndex P = minDiagonalIndex P ∧
    ∃ i j, i ≠ j ∧ rawIndex P i j = minPositiveRawIndex P

/-- Exactly one of A, C, and E holds for a connected skew diagram. -/
theorem owner_partition {D : Diagram} (hD : IsConnectedSkew D) :
    (OwnerPureDiagonal D ∨ OwnerStrictBelowDiagonal D ∨ OwnerOffDiagonalTie D) ∧
      ¬ (OwnerPureDiagonal D ∧ OwnerStrictBelowDiagonal D) ∧
      ¬ (OwnerPureDiagonal D ∧ OwnerOffDiagonalTie D) ∧
      ¬ (OwnerStrictBelowDiagonal D ∧ OwnerOffDiagonalTie D) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let P := (cellProfile D).2
    rcases lt_or_eq_of_le (min_positive_raw_index_le_min_diagonal_index P) with hlt | heq
    · exact Or.inr (Or.inl ⟨hD, hlt⟩)
    · by_cases htie : ∃ i j, i ≠ j ∧ rawIndex P i j = minPositiveRawIndex P
      · exact Or.inr (Or.inr ⟨hD, heq, htie⟩)
      · refine Or.inl ⟨hD, heq, fun i j hij ↦ ?_⟩
        by_contra hne
        exact htie ⟨i, j, hne, hij⟩
  · rintro ⟨⟨_, heq, _⟩, ⟨_, hlt⟩⟩
    exact (ne_of_lt hlt) heq
  · rintro ⟨⟨_, _, hdiag⟩, ⟨_, _, i, j, hne, hij⟩⟩
    exact hne (hdiag i j hij)
  · rintro ⟨⟨_, hlt⟩, ⟨_, heq, _⟩⟩
    exact (ne_of_lt hlt) heq

/-- Translating a connected skew diagram preserves each of the three cases. -/
theorem owner_translate {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) :
    (OwnerPureDiagonal (translate v D) ↔ OwnerPureDiagonal D) ∧
      (OwnerStrictBelowDiagonal (translate v D) ↔ OwnerStrictBelowDiagonal D) ∧
      (OwnerOffDiagonalTie (translate v D) ↔ OwnerOffDiagonalTie D) := by
  have hprofile := cellProfile_translate hD v
  simp only [OwnerPureDiagonal, OwnerStrictBelowDiagonal, OwnerOffDiagonalTie,
    isConnectedSkew_translate v hD, hD, true_and]
  generalize cellProfile (translate v D) = P at hprofile ⊢
  subst P
  simp

end SkewAreaInduction
