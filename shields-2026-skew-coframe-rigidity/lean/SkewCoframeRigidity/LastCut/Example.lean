/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.LastCut.Main

/-!
# Smallest instance of the last common cut

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:last-common-cut`).

The two-cell row and the two-cell column are the smallest pair of distinct normalized connected
diagrams of the same span (two).  Their first differing flag position is one, the last position
before it with common height one is zero, the first proper column after zero is `1` (the column has
a proper column at `1`, the row has none), and `ord_z (U_B / U_A - 1) = 1`.  The instance has no
proper column on the row side (`n = 0`) and an empty common prefix (`v = 0`).

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap SkewCoframeRigidity.Coframe

/-- The two-cell row: full flags `X = {2}`, `Y = {0}`. -/
def exRow : BetaDiagram 1 where
  row := ![2]
  col := ![0]
  row_strictAnti := fun i j h => by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
  col_strictAnti := fun i j h => by fin_cases i; fin_cases j; exact absurd h (lt_irrefl _)
  row_nonempty := fun i => by fin_cases i; decide

/-- The two-cell column: full flags `X = {2, 1}`, `Y = {1, 0}`. -/
def exCol : BetaDiagram 2 where
  row := ![2, 1]
  col := ![1, 0]
  row_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := fun i => by fin_cases i <;> decide

lemma exRow_connected : exRow.Connected :=
  ⟨Nat.one_pos, fun i hi => absurd hi (by have := i.isLt; omega)⟩

lemma exCol_connected : exCol.Connected := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi0 : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
  subst hi0
  change (1 : ℤ) ≤ 1
  exact le_rfl

lemma exRow_normalized : exRow.Normalized := fun _ => rfl

lemma exCol_normalized : exCol.Normalized := fun _ => rfl


lemma exRow_hasRow (k : ℤ) : HasRow exRow k ↔ k = 2 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exact hi.symm
  · rintro rfl
    exact ⟨0, rfl⟩

lemma exRow_hasCol (k : ℤ) : HasCol exRow k ↔ k = 0 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    exact hi.symm
  · rintro rfl
    exact ⟨0, rfl⟩

lemma exCol_hasRow (k : ℤ) : HasRow exCol k ↔ k = 2 ∨ k = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma exCol_hasCol (k : ℤ) : HasCol exCol k ↔ k = 1 ∨ k = 0 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  · rintro (rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩

lemma ex_span : span exRow = span exCol := rfl

/-- The first differing flag position of the row and the column is one. -/
lemma ex_firstDiff : IsFirstDiff exRow exCol 1 := by
  refine ⟨Or.inl ?_, ?_⟩
  · rw [exRow_hasRow, exCol_hasRow]
    omega
  · intro k hk hdiff
    have hk0 : k = 0 := by omega
    subst hk0
    rcases hdiff with h | h
    · apply h
      rw [exRow_hasRow, exCol_hasRow]
      omega
    · apply h
      rw [exRow_hasCol, exCol_hasCol]
      omega

/-- The last position before it with common height one is zero. -/
lemma ex_lastCut : IsLastCut exRow exCol 1 0 :=
  ⟨Nat.one_pos, ⟨by simpa using height_zero exRow_connected exRow_normalized,
    by simpa using height_zero exCol_connected exCol_normalized⟩,
    fun k hk hk' => absurd hk' (by omega)⟩

/-- The first proper column after the cut is `1`: the column has one, the row has none. -/
lemma ex_cutColumn : cutColumn exRow exCol 0 = 1 := by
  have hA : firstColAfter exRow 0 = ⊤ := by
    unfold firstColAfter
    rfl
  have hB : firstColAfter exCol 0 = 1 := by
    unfold firstColAfter
    rfl
  rw [cutColumn, hA, hB]
  exact min_top_left _

/-- Non-vacuity of `last_common_cut` (`sc:last-common-cut`): for the two-cell row and column, the
first nonzero degree of `U_B / U_A - 1` is `1`. -/
theorem ex_last_common_cut :
    PowerSeries.order ((physCoframe exCol : PowerSeries K) *
      (physCoframe exRow : PowerSeries K)⁻¹ - 1) = 1 := by
  have h := (last_common_cut exRow exCol exRow_connected exCol_connected exRow_normalized
    exCol_normalized ex_span ex_firstDiff ex_lastCut).2.1
  rwa [ex_cutColumn] at h


/-- The skew diagram `(3,2)`: full flags `X = {4, 2}`, `Y = {1, 0}`. -/
def exTwoThree : BetaDiagram 2 where
  row := ![4, 2]
  col := ![1, 0]
  row_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := fun i => by fin_cases i <;> decide

/-- The skew diagram `(3,3)`: full flags `X = {4, 3}`, `Y = {1, 0}`. -/
def exThreeThree : BetaDiagram 2 where
  row := ![4, 3]
  col := ![1, 0]
  row_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := fun i => by fin_cases i <;> decide

lemma exTwoThree_connected : exTwoThree.Connected := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi0 : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
  subst hi0
  change (1 : ℤ) ≤ 2
  decide

lemma exThreeThree_connected : exThreeThree.Connected := by
  refine ⟨by decide, fun i hi => ?_⟩
  have hi0 : i = 0 := Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega)
  subst hi0
  change (1 : ℤ) ≤ 3
  decide

lemma exTwoThree_normalized : exTwoThree.Normalized := fun _ => rfl

lemma exThreeThree_normalized : exThreeThree.Normalized := fun _ => rfl

lemma exTT_hasRow_two (D : BetaDiagram 2) (h : D = exTwoThree) : HasRow D 2 := by
  subst h; exact ⟨1, rfl⟩

lemma exTT_not_hasRow_two : ¬ HasRow exThreeThree 2 := by
  rintro ⟨i, hi⟩
  fin_cases i <;> simp [exThreeThree] at hi

lemma exTT_row_iff_one (D : BetaDiagram 2) (h : D = exTwoThree ∨ D = exThreeThree) :
    ¬ HasRow D 1 := by
  rintro ⟨i, hi⟩
  rcases h with rfl | rfl <;> (fin_cases i <;> simp [exTwoThree, exThreeThree] at hi)

lemma exTT_row_zero (D : BetaDiagram 2) (h : D = exTwoThree ∨ D = exThreeThree) :
    ¬ HasRow D 0 := by
  rintro ⟨i, hi⟩
  rcases h with rfl | rfl <;> (fin_cases i <;> simp [exTwoThree, exThreeThree] at hi)

lemma exTT_col (D : BetaDiagram 2) (h : D = exTwoThree ∨ D = exThreeThree) (k : ℤ) :
    HasCol D k ↔ k = 1 ∨ k = 0 := by
  rcases h with rfl | rfl <;>
  · constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr hi.symm
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩

lemma exTT_span : span exTwoThree = span exThreeThree := rfl

/-- The first differing flag position of `(3,2)` and `(3,3)` is two. -/
lemma exTT_firstDiff : IsFirstDiff exTwoThree exThreeThree 2 := by
  refine ⟨Or.inl ?_, ?_⟩
  · intro h
    exact exTT_not_hasRow_two (h.mp (exTT_hasRow_two _ rfl))
  · intro k hk hdiff
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hdiff with h | h
    · apply h
      rcases hk' with rfl | rfl
      · exact ⟨fun hr => absurd hr (exTT_row_zero _ (Or.inl rfl)),
          fun hr => absurd hr (exTT_row_zero _ (Or.inr rfl))⟩
      · exact ⟨fun hr => absurd hr (exTT_row_iff_one _ (Or.inl rfl)),
          fun hr => absurd hr (exTT_row_iff_one _ (Or.inr rfl))⟩
    · apply h
      rw [exTT_col _ (Or.inl rfl), exTT_col _ (Or.inr rfl)]

/-- Common height one at zero, and two at one: the last common cut before position two is zero. -/
lemma exTT_lastCut : IsLastCut exTwoThree exThreeThree 2 0 := by
  refine ⟨by norm_num, ⟨by simpa using height_zero exTwoThree_connected exTwoThree_normalized,
    by simpa using height_zero exThreeThree_connected exThreeThree_normalized⟩, ?_⟩
  intro k hk hk'
  have : k = 1 := by omega
  subst this
  rintro ⟨h1, -⟩
  revert h1
  decide

/-- Both diagrams have a proper column at `1`: the common first column after the cut. -/
lemma exTT_cutColumn : cutColumn exTwoThree exThreeThree 0 = 1 := by
  have hA : firstColAfter exTwoThree 0 = 1 := by
    unfold firstColAfter
    rfl
  have hB : firstColAfter exThreeThree 0 = 1 := by
    unfold firstColAfter
    rfl
  rw [cutColumn, hA, hB]
  exact min_self _

/-- Non-vacuity of the common-first-column branch of `last_common_cut`: the diagrams `(3,2)` and
`(3,3)` both have a proper column at `1`, their strict components there (a cell and a row of
length two) are distinct, and `ord_z (U_B / U_A - 1) = 1`. -/
theorem exTT_last_common_cut :
    PowerSeries.order ((physCoframe exThreeThree : PowerSeries K) *
      (physCoframe exTwoThree : PowerSeries K)⁻¹ - 1) = 1 := by
  have h := (last_common_cut exTwoThree exThreeThree exTwoThree_connected exThreeThree_connected
    exTwoThree_normalized exThreeThree_normalized exTT_span exTT_firstDiff exTT_lastCut).2.1
  rwa [exTT_cutColumn] at h


/-- The diagram with full flags `X = {4, 2, 1}`, `Y = {2, 1, 0}`. -/
def exPrefixA : BetaDiagram 3 where
  row := ![4, 2, 1]
  col := ![2, 1, 0]
  row_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := fun i => by fin_cases i <;> decide

/-- The diagram with full flags `X = {4, 3, 1}`, `Y = {2, 1, 0}`. -/
def exPrefixB : BetaDiagram 3 where
  row := ![4, 3, 1]
  col := ![2, 1, 0]
  row_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  col_strictAnti := fun i j h => by fin_cases i <;> fin_cases j <;> simp_all
  row_nonempty := fun i => by fin_cases i <;> decide

lemma exPrefix_connected (D : BetaDiagram 3) (h : D = exPrefixA ∨ D = exPrefixB) :
    D.Connected := by
  refine ⟨by decide, fun i hi => ?_⟩
  obtain rfl | rfl : i = 0 ∨ i = 1 := by
    rcases i with ⟨i, hi'⟩
    have : i = 0 ∨ i = 1 := by simp only at hi; omega
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases h with rfl | rfl
    · change (2 : ℤ) ≤ 2
      exact le_rfl
    · change (2 : ℤ) ≤ 3
      norm_num
  · rcases h with rfl | rfl
    · change (1 : ℤ) ≤ 1
      exact le_rfl
    · change (1 : ℤ) ≤ 1
      exact le_rfl

lemma exPrefix_normalized (D : BetaDiagram 3) (h : D = exPrefixA ∨ D = exPrefixB) :
    D.Normalized := by
  rcases h with rfl | rfl <;> exact fun _ => rfl

lemma exPrefix_span : span exPrefixA = span exPrefixB := rfl

lemma exPrefix_col (D : BetaDiagram 3) (h : D = exPrefixA ∨ D = exPrefixB) (k : ℤ) :
    HasCol D k ↔ k = 2 ∨ k = 1 ∨ k = 0 := by
  rcases h with rfl | rfl <;>
  · constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi.symm
      · exact Or.inr (Or.inl hi.symm)
      · exact Or.inr (Or.inr hi.symm)
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩

lemma exPrefixA_row (k : ℤ) : HasRow exPrefixA k ↔ k = 4 ∨ k = 2 ∨ k = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

lemma exPrefixB_row (k : ℤ) : HasRow exPrefixB k ↔ k = 4 ∨ k = 3 ∨ k = 1 := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

/-- The first differing flag position is two: after the shared row and column at one. -/
lemma exPrefix_firstDiff : IsFirstDiff exPrefixA exPrefixB 2 := by
  refine ⟨Or.inl ?_, ?_⟩
  · rw [exPrefixA_row, exPrefixB_row]
    omega
  · intro k hk hdiff
    have hk' : k = 0 ∨ k = 1 := by omega
    rcases hdiff with h | h
    · apply h
      rw [exPrefixA_row, exPrefixB_row]
      omega
    · apply h
      rw [exPrefix_col _ (Or.inl rfl), exPrefix_col _ (Or.inr rfl)]

/-- The last position before two with common height one is one. -/
lemma exPrefix_lastCut : IsLastCut exPrefixA exPrefixB 2 1 :=
  ⟨by norm_num, ⟨by decide, by decide⟩, fun k hk hk' => absurd hk' (by omega)⟩

/-- The first proper column after the cut is `2` on both sides. -/
lemma exPrefix_cutColumn : cutColumn exPrefixA exPrefixB 1 = 2 := by
  have hA : firstColAfter exPrefixA 1 = 2 := by
    unfold firstColAfter
    rfl
  have hB : firstColAfter exPrefixB 1 = 2 := by
    unfold firstColAfter
    rfl
  rw [cutColumn, hA, hB]
  exact min_self _

/-- Non-vacuity of `last_common_cut` with a nonempty common prefix: the diagrams `X = {4,2,1}`,
`Y = {2,1,0}` and `X = {4,3,1}`, `Y = {2,1,0}` share the proper row and column at `1`, differ first
at `2`, have last common cut `c = 1`, and both continue with a proper column at `b = 2 = c + 1`.
The first nonzero degree of `U_B / U_A - 1` is `2`. -/
theorem ex_prefix_last_common_cut :
    PowerSeries.order ((physCoframe exPrefixB : PowerSeries K) *
      (physCoframe exPrefixA : PowerSeries K)⁻¹ - 1) = 2 := by
  have h := last_common_cut exPrefixA exPrefixB (exPrefix_connected _ (Or.inl rfl))
    (exPrefix_connected _ (Or.inr rfl)) (exPrefix_normalized _ (Or.inl rfl))
    (exPrefix_normalized _ (Or.inr rfl)) exPrefix_span exPrefix_firstDiff exPrefix_lastCut
  rw [exPrefix_cutColumn] at h
  exact h.2.1

end SkewCoframeRigidity.LastCut
