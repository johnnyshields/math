/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Splice
import SkewCofactorIndependence.CornerMinors

/-!
# Literal right `11`-caps and the `11`-splice

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Two caps at a literal `11`-splice»
(`sc:11-splice`).  A literal right `11`-cap at `a` is a pair of absolute flag sets
`X_K ⊆ (a, e]`, `Y_K ⊆ [a, ∞)` with `max X_K = e > a`, `|X_K| = |Y_K| + 1` and nonsingular
matrix `T_K = (h_{x - y})_{x ∈ X_K ∖ {e}, y ∈ Y_K}`.  The flag sets are stored as strictly
decreasing lists, as in `BetaDiagram`.  The paper's further conditions `a ∈ Y_K` and `Y_K < e`
are not needed: the upper bound follows from the weak sorted diagonal, and `a ∈ Y_K` is not used
by any proof.

The literal splice `K ⋆ B` has flags `X = (X_B ∖ {a}) ∪ X_K` and `Y = Y_B ∪ Y_K`.  A nonsingular
square Jacobi--Trudi matrix has a weak sorted diagonal (`RightCap.col_le_row_succ`), and with it
the splice is an actual connected normalized diagram (`splice`, `splice_connected`,
`splice_norm`).  Unlike the `00`-splice `SkewCoframeRigidity.splice`, this splice keeps
the cap's junction column when present.

Sorry-free.
-/

namespace SkewCoframeRigidity.OneOneSplice

open SkewCofactorIndependence SkewCoframeRigidity

/-- A literal right `11`-cap at `a` (`sc:11-splice`): `row` lists `X_K ⊆ (a, e]` decreasingly (so
`row 0 = e`), `col` lists `Y_K ⊆ [a, ∞)` decreasingly, `|Y_K| = k`, and `T_K` is nonsingular. -/
structure RightCap (a k : ℕ) where
  /-- The flag set `X_K`, decreasing; its first entry is the terminal `e`. -/
  row : Fin (k + 1) → ℤ
  /-- The flag set `Y_K`, decreasing. -/
  col : Fin k → ℤ
  row_strictAnti : StrictAnti row
  col_strictAnti : StrictAnti col
  /-- `X_K ⊆ (a, e]`. -/
  row_gt : ∀ i, (a : ℤ) < row i
  /-- `Y_K ⊆ [a, ∞)`. -/
  col_ge : ∀ j, (a : ℤ) ≤ col j
  /-- `T_K = (h_{x - y})_{x ∈ X_K ∖ {e}, y ∈ Y_K}` is nonsingular. -/
  nonsingular : (betaBoard (fun i : Fin k => row i.succ) col).det ≠ 0

namespace RightCap

variable {a k : ℕ} (K : RightCap a k)

/-- The terminal `e = max X_K`. -/
def terminal : ℤ := K.row 0

theorem terminal_gt : (a : ℤ) < K.terminal := K.row_gt 0

/-- A nonsingular square Jacobi--Trudi matrix has a weak sorted diagonal: the `i`-th column
flag lies weakly below the `i`-th proper row flag.

**Differs from the paper's route.**  The paper argues by deficiency: if the diagonal fails at
`i`, the rows from the first deficiency on have too few columns of index at most the last such
row, so the rows are dependent.  Here the matrix is a staircase matrix over the integral ring
and the strict-Monge theorem (`Base.monge_minor_ne_zero_iff`) says a nonzero determinant is
equivalent to feasibility of the increasing matching. -/
theorem col_le_row_succ (i : Fin k) : K.col i ≤ K.row i.succ := by
  have hM : (Base.staircaseMatrix (fun i : Fin k => -K.row i.succ)
      (fun j => -K.col j)).det ≠ 0 := by
    intro hz
    apply K.nonsingular
    have he : betaBoard (fun i : Fin k => K.row i.succ) K.col =
        (Base.staircaseMatrix (fun i : Fin k => -K.row i.succ) (fun j => -K.col j)).map
          integerLift := by
      ext i j
      simp only [betaBoard, Base.staircaseMatrix, Matrix.of_apply, Matrix.map_apply, complete]
      congr 2
      ring_nf
    rw [he, ← integerLift_det, hz, map_zero]
  have hA : StrictMono (fun i : Fin k => -K.row i.succ) := fun i j hij => by
    have := K.row_strictAnti (Fin.succ_lt_succ_iff.2 hij)
    simp only
    omega
  have hd : StrictMono (fun j : Fin k => -K.col j) := fun i j hij => by
    have := K.col_strictAnti hij
    simp only
    omega
  have := (Base.monge_minor_ne_zero_iff Base.squareWeight hA hd).1 hM i
  omega

theorem col_lt_row (i : Fin k) : K.col i < K.row i.castSucc := by
  have h1 := K.col_le_row_succ i
  have h2 := K.row_strictAnti (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  omega

end RightCap

variable {a k n : ℕ}

/-- The row list of the `11`-splice: the cap rows `X_K`, then `X_B` without its top entry. -/
def spliceRow (K : RightCap a k) (B : BetaDiagram (n + 1)) (i : Fin (k + n + 1)) : ℤ :=
  if h : i.val < k + 1 then K.row ⟨i.val, h⟩ else B.row ⟨i.val - k, by omega⟩

/-- The column list of the `11`-splice: the cap columns `Y_K`, then `Y_B`. -/
def spliceCol (K : RightCap a k) (B : BetaDiagram (n + 1)) (i : Fin (k + n + 1)) : ℤ :=
  if h : i.val < k then K.col ⟨i.val, h⟩ else B.col ⟨i.val - k, by omega⟩

theorem spliceRow_top (K : RightCap a k) (B : BetaDiagram (n + 1)) (i : Fin (k + n + 1))
    (h : i.val < k + 1) : spliceRow K B i = K.row ⟨i.val, h⟩ := by
  simp [spliceRow, h]

theorem spliceRow_bot (K : RightCap a k) (B : BetaDiagram (n + 1)) (i : Fin (k + n + 1))
    (h : ¬ i.val < k + 1) : spliceRow K B i = B.row ⟨i.val - k, by omega⟩ := by
  simp [spliceRow, h]

theorem spliceCol_top (K : RightCap a k) (B : BetaDiagram (n + 1)) (i : Fin (k + n + 1))
    (h : i.val < k) : spliceCol K B i = K.col ⟨i.val, h⟩ := by
  simp [spliceCol, h]

theorem spliceCol_bot (K : RightCap a k) (B : BetaDiagram (n + 1)) (i : Fin (k + n + 1))
    (h : ¬ i.val < k) : spliceCol K B i = B.col ⟨i.val - k, by omega⟩ := by
  simp [spliceCol, h]

/-- A proper row of `B` lies strictly below the span `a`. -/
theorem row_lt_of_pos {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) {i : Fin (n + 1)}
    (hi : 0 < i.val) : B.row i < a := by
  have := B.row_strictAnti (show (0 : Fin (n + 1)) < i from hi)
  omega

/-- Every column of `B` lies strictly below `a`. -/
theorem col_lt_span {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) (j : Fin (n + 1)) :
    B.col j < a := by
  have h1 := B.col_strictAnti.antitone (Fin.zero_le j)
  have h2 := B.row_nonempty 0
  omega

/-- **The `11`-splice** `K ⋆ B` (`sc:11-splice`): flags `X = (X_B ∖ {a}) ∪ X_K`, `Y = Y_B ∪ Y_K`,
as an actual beta diagram.  The nonsingularity of `T_K` supplies the weak sorted diagonal that
makes the diagonal strictly positive. -/
def splice (K : RightCap a k) (B : BetaDiagram (n + 1)) (hB : B.row 0 = a) :
    BetaDiagram (k + n + 1) where
  row := spliceRow K B
  col := spliceCol K B
  row_strictAnti := by
    intro i j hij
    have hij' : i.val < j.val := hij
    by_cases h1 : i.val < k + 1
    · by_cases h2 : j.val < k + 1
      · rw [spliceRow_top K B i h1, spliceRow_top K B j h2]
        exact K.row_strictAnti (show (⟨i.val, h1⟩ : Fin (k + 1)) < ⟨j.val, h2⟩ from hij')
      · rw [spliceRow_top K B i h1, spliceRow_bot K B j h2]
        have h3 := row_lt_of_pos hB (i := ⟨j.val - k, by omega⟩) (by simp only; omega)
        have h4 := K.row_gt ⟨i.val, h1⟩
        omega
    · have h2 : ¬ j.val < k + 1 := by omega
      rw [spliceRow_bot K B i h1, spliceRow_bot K B j h2]
      exact B.row_strictAnti (show (⟨i.val - k, by omega⟩ : Fin (n + 1)) < ⟨j.val - k, by omega⟩
        from by simp only [Fin.lt_def]; omega)
  col_strictAnti := by
    intro i j hij
    have hij' : i.val < j.val := hij
    by_cases h1 : i.val < k
    · by_cases h2 : j.val < k
      · rw [spliceCol_top K B i h1, spliceCol_top K B j h2]
        exact K.col_strictAnti (show (⟨i.val, h1⟩ : Fin k) < ⟨j.val, h2⟩ from hij')
      · rw [spliceCol_top K B i h1, spliceCol_bot K B j h2]
        have h3 := col_lt_span hB (⟨j.val - k, by omega⟩ : Fin (n + 1))
        have h4 := K.col_ge ⟨i.val, h1⟩
        omega
    · have h2 : ¬ j.val < k := by omega
      rw [spliceCol_bot K B i h1, spliceCol_bot K B j h2]
      exact B.col_strictAnti (show (⟨i.val - k, by omega⟩ : Fin (n + 1)) < ⟨j.val - k, by omega⟩
        from by simp only [Fin.lt_def]; omega)
  row_nonempty := by
    intro i
    by_cases h1 : i.val < k
    · rw [spliceRow_top K B i (by omega), spliceCol_top K B i h1]
      exact K.col_lt_row ⟨i.val, h1⟩
    · by_cases h2 : i.val < k + 1
      · rw [spliceRow_top K B i h2, spliceCol_bot K B i h1]
        have h3 := col_lt_span hB (⟨i.val - k, by omega⟩ : Fin (n + 1))
        have h4 := K.row_gt ⟨i.val, h2⟩
        omega
      · rw [spliceRow_bot K B i h2, spliceCol_bot K B i h1]
        exact B.row_nonempty ⟨i.val - k, by omega⟩

/-- The `11`-splice is normalized when `B` is. -/
theorem splice_norm (K : RightCap a k) {B : BetaDiagram (n + 1)} (hB : B.row 0 = a)
    (hBn : IsNorm B) : IsNorm (splice K B hB) := by
  change spliceCol K B (Fin.last (k + n)) = 0
  rw [spliceCol_bot K B _ (by simp only [Fin.val_last]; omega)]
  have e : (⟨(Fin.last (k + n)).val - k, by omega⟩ : Fin (n + 1)) = Fin.last n := by
    ext; simp only [Fin.val_last]; omega
  rw [e]
  exact hBn

/-- The `11`-splice of connected `B` is connected: the actual connected diagram of
`sc:11-splice`. -/
theorem splice_connected (K : RightCap a k) {B : BetaDiagram (n + 1)} (hB : B.row 0 = a)
    (hBc : B.Connected) : (splice K B hB).Connected := by
  refine ⟨by omega, ?_⟩
  intro i hi
  change spliceCol K B i ≤ spliceRow K B ⟨i.val + 1, hi⟩
  by_cases h1 : i.val < k
  · rw [spliceCol_top K B i h1, spliceRow_top K B ⟨i.val + 1, hi⟩ (by simp only; omega)]
    exact K.col_le_row_succ ⟨i.val, h1⟩
  · rw [spliceCol_bot K B i h1, spliceRow_bot K B ⟨i.val + 1, hi⟩ (by simp only; omega)]
    have := hBc.2 ⟨i.val - k, by omega⟩ (by simp only; omega)
    have e2 : (⟨i.val + 1 - k, by omega⟩ : Fin (n + 1)) = ⟨i.val - k + 1, by omega⟩ := by
      ext; simp only; omega
    simp only [] at this ⊢
    rw [e2]
    exact this

/-- The span of the `11`-splice is the terminal `e` of the cap. -/
theorem splice_row_zero (K : RightCap a k) {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) :
    (splice K B hB).row 0 = K.terminal := by
  change spliceRow K B 0 = _
  rw [spliceRow_top K B 0 (by simp only [Fin.val_zero]; omega)]
  rfl

/-- **The flag sets of the `11`-splice** (`sc:11-splice`): `X_{K ⋆ B} = (X_B ∖ {a}) ∪ X_K`.  It
ties the diagram `splice` to the paper's definition and has no consumer. -/
theorem splice_range_row (K : RightCap a k) {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) :
    Set.range (splice K B hB).row = (Set.range B.row \ {(a : ℤ)}) ∪ Set.range K.row := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.val < k + 1
    · right
      change spliceRow K B i ∈ _
      rw [spliceRow_top K B i h]
      exact ⟨_, rfl⟩
    · left
      change spliceRow K B i ∈ _
      rw [spliceRow_bot K B i h]
      refine ⟨⟨_, rfl⟩, ?_⟩
      have := row_lt_of_pos hB (i := ⟨i.val - k, by omega⟩) (by simp only; omega)
      simp only [Set.mem_singleton_iff]
      omega
  · rintro (⟨⟨j, rfl⟩, hj⟩ | ⟨i, rfl⟩)
    · have hj0 : j ≠ 0 := by
        rintro rfl
        exact hj hB
      have hjv : 0 < j.val := Nat.pos_of_ne_zero fun h => hj0 (Fin.ext h)
      refine ⟨⟨k + j.val, by omega⟩, ?_⟩
      change spliceRow K B _ = _
      rw [spliceRow_bot K B _ (by simp only; omega)]
      exact congrArg B.row (Fin.ext (by simp only; omega))
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      change spliceRow K B _ = _
      rw [spliceRow_top K B _ (by simp only; omega)]

/-- **The flag sets of the `11`-splice** (`sc:11-splice`): `Y_{K ⋆ B} = Y_B ∪ Y_K`.  It ties the
diagram `splice` to the paper's definition and has no consumer. -/
theorem splice_range_col (K : RightCap a k) {B : BetaDiagram (n + 1)} (hB : B.row 0 = a) :
    Set.range (splice K B hB).col = Set.range B.col ∪ Set.range K.col := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h : i.val < k
    · right
      change spliceCol K B i ∈ _
      rw [spliceCol_top K B i h]
      exact ⟨_, rfl⟩
    · left
      change spliceCol K B i ∈ _
      rw [spliceCol_bot K B i h]
      exact ⟨_, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨i, rfl⟩)
    · refine ⟨⟨k + j.val, by omega⟩, ?_⟩
      change spliceCol K B _ = _
      rw [spliceCol_bot K B _ (by simp only; omega)]
      exact congrArg B.col (Fin.ext (by simp only; omega))
    · refine ⟨⟨i.val, by omega⟩, ?_⟩
      change spliceCol K B _ = _
      rw [spliceCol_top K B _ (by simp only; omega)]

end SkewCoframeRigidity.OneOneSplice
