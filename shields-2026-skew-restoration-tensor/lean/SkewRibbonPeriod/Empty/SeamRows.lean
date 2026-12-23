-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SeamRows.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SeamRows.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SeamRows.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.SeamOrient

/-!
# Row divisibility of the outers from the seam ribbons

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Empty overlaps and zero span remainder"
(`app:empty`, proof of `lem:empty-seams`, last paragraph): "In the row orientation, the two actual
line periods on `R_F` make its ribbon bits vanish outside both the multiples of `A` and the
multiples of `B` … Reading the original rows then gives `eq:empty-outer-factors` … For the column
orientation transpose both whole actual charts."

* `cellProfile_compose_row`: over a row inner of `A` cells, the composite `D ∘_∅ Row_A` has the
  rows of `D` multiplied by `A` (the row action `𝓛_{A,0}`).
* `rows_dvd_of_seam`: if `D ∘_∅ Row_A` and `C ∘_∅ Row_B` are Schur-equal with `gcd (A, B) = 1`,
  then `D` and `C` have equally many rows, every row of `D` is divisible by `B` and every row of
  `C` by `A`.  For column inners the same holds for the antitransposed outers.
* `outerLineSplit_of_dvd`: a ribbon whose rows are all divisible by `B ≥ 2`, with at least `2 B`
  cells, splits as `T ∘_∅ V_B` — including a single row.

**Differs from the paper's route.**  The divisibility is read off the row multisets of the two
Schur-equal seam ribbons (`{A d_i} = {B c_j}`), not off the vanishing of ribbon bits.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.MarkedInner

/-- The empty row shift of period `A`. -/
def emptyShift (A : ℕ) (hA : 2 ≤ A) : RowShift := ⟨A, 0, hA, by omega⟩

theorem rowMark_emptyShift {A : ℕ} (hA : 2 ≤ A) :
    rowMark (emptyShift A hA) = emptyMarkH (rowCells 0 (A : ℤ)) := by
  have e : vH (rowCells 0 (A : ℤ)) = (0, (A : ℤ)) := by
    have := rowMark_vH (s := emptyShift A hA) rfl
    simpa [rowMark, emptyShift] using this
  unfold emptyMarkH
  rw [e]
  simp [rowMark, emptyShift, rowCells]

/-- **The row action of an empty row inner.**  Over a row `X` of `A ≥ 2` cells, the composite
`D ∘_∅ X` has the profile `𝓛_{A,0}` of the profile of `D`. -/
theorem cellProfile_compose_row {X D : Diagram} (hX : IsConnectedSkew X) (hXr : IsRowDiagram X)
    (hA : 2 ≤ X.card) (hD : IsConnectedSkew D) :
    cellProfile ((emptyMarkH X).compose D) =
      ⟨(cellProfile D).1, (cellProfile D).2.lift (emptyShift X.card hA)⟩ := by
  obtain ⟨u, hu⟩ := exists_translate_rowCells_of_isRow hX hXr
  have hW : (emptyMarkH X).W = SkewGluing.translate u (emptyMarkH (rowCells 0 (X.card : ℤ))).W := by
    change (∅ : Diagram) = (∅ : Diagram).image (· + u)
    exact (Finset.image_empty _).symm
  have hv : (emptyMarkH X).v = (emptyMarkH (rowCells 0 (X.card : ℤ))).v := by
    change vH X = vH (rowCells 0 (X.card : ℤ))
    rw [← vH_translate u (rowCells 0 (X.card : ℤ)), ← hu]
  have hc : (emptyMarkH X).compose D =
      SkewGluing.translate u ((rowMark (emptyShift X.card hA)).compose D) := by
    rw [rowMark_emptyShift hA]
    exact compose_translate_inner (ω := emptyMarkH X)
      (ω₀ := emptyMarkH (rowCells 0 (X.card : ℤ))) u hu hW hv rfl hD.2.1
  rw [hc, cellProfile_translate (isConnectedSkew_rowMark_compose _ hD),
    cellProfile_rowMark_compose _ hD]

/-- **Coprime row multisets.**  If `{A d_i} = {B c_j}` as multisets with `gcd (A, B) = 1`, every
`d_i` is divisible by `B`. -/
theorem dvd_of_rowMultiset_lift {m : ℕ} {P Q : Profile m} {A B : ℕ} (hA : 2 ≤ A) (hB : 2 ≤ B)
    (hAB : Nat.Coprime A B)
    (h : (P.lift (emptyShift A hA)).rowMultiset = (Q.lift (emptyShift B hB)).rowMultiset)
    (i : Fin (m + 1)) : B ∣ P.r i := by
  have hm : (P.lift (emptyShift A hA)).r i ∈ (Q.lift (emptyShift B hB)).rowMultiset := by
    rw [← h]; exact Profile.mem_rowMultiset.2 ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := Profile.mem_rowMultiset.1 hm
  simp only [Profile.lift, emptyShift, add_zero] at hj
  have : B ∣ A * P.r i := ⟨Q.r j, by rw [← hj]⟩
  exact (Nat.Coprime.dvd_of_dvd_mul_left hAB.symm this)

/-- **Rows of the outers from the seam ribbons, row orientation.** -/
theorem rows_dvd_of_seam {X Y D C : Diagram} (hX : IsConnectedSkew X) (hXr : IsRowDiagram X)
    (hY : IsConnectedSkew Y) (hYr : IsRowDiagram Y) (hA : 2 ≤ X.card) (hB : 2 ≤ Y.card)
    (hAB : Nat.Coprime X.card Y.card) (hD : IsConnectedSkew D) (hC : IsConnectedSkew C)
    (hs : cellSchur ((emptyMarkH X).compose D) = cellSchur ((emptyMarkH Y).compose C)) :
    (cellProfile D).1 = (cellProfile C).1 ∧ (∀ i, Y.card ∣ (cellProfile D).2.r i) ∧
      ∀ j, X.card ∣ (cellProfile C).2.r j := by
  have hKD := (emptyMarkH_isLegal hX).isConnectedSkew_compose hD
  have hKC := (emptyMarkH_isLegal hY).isConnectedSkew_compose hC
  rw [cellSchur_of_isConnectedSkew hKD, cellSchur_of_isConnectedSkew hKC,
    cellProfile_compose_row hX hXr hA hD, cellProfile_compose_row hY hYr hB hC] at hs
  obtain ⟨hn, hm⟩ := Profile.rows_eq_of_schur_eq hs
  obtain ⟨m, P, hP⟩ : ∃ (m : ℕ) (P : Profile m), cellProfile D = ⟨m, P⟩ := ⟨_, _, rfl⟩
  obtain ⟨m', Q, hQ⟩ : ∃ (m : ℕ) (P : Profile m), cellProfile C = ⟨m, P⟩ := ⟨_, _, rfl⟩
  rw [hP, hQ] at hm hn ⊢
  simp only at hn hm ⊢
  subst hn
  exact ⟨rfl, dvd_of_rowMultiset_lift hA hB hAB hm,
    dvd_of_rowMultiset_lift hB hA hAB.symm hm.symm⟩

/-! ### Splitting a ribbon whose rows are divisible -/

/-- A row of `B k` cells, `k ≥ 2`, splits as `Row_k ∘_∅ Row_B`. -/
theorem row_split {D : Diagram} (hD : IsConnectedSkew D) (hDr : IsRowDiagram D) {B k : ℕ}
    (hB : 2 ≤ B) (hk : 2 ≤ k) (hc : D.card = B * k) : OuterLineSplit D B := by
  have hV : IsConnectedSkew (rowCells 0 (B : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hVB : (rowCells 0 (B : ℤ)).card = B := by have := card_rowCells B; simpa using this
  have hT : IsConnectedSkew (rowCells 0 (k : ℤ)) := isConnectedSkew_rowCells (by omega)
  have hTk : (rowCells 0 (k : ℤ)).card = k := by have := card_rowCells k; simpa using this
  have hTr : IsRowDiagram (rowCells 0 (k : ℤ)) := by
    rcases isLine_rowCells (B := k) with h | h
    · exact h
    · exact ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (k : ℤ) from hx)).1⟩
  have hK := (emptyMarkH_isLegal hV).isConnectedSkew_compose hT
  have hKr : IsRowDiagram ((emptyMarkH (rowCells 0 (B : ℤ))).compose (rowCells 0 (k : ℤ))) := by
    have hp := cellProfile_compose_row hV (by
      exact ⟨0, fun x hx => (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩)
      (by rw [hVB]; exact hB) hT
    have h1 := (cellProfile_spec hK).1
    have h2 := (cellProfile_spec hT).1
    rw [hp] at h1
    rw [numRows_eq_one_of_isRow hT.2.1 hTr] at h2
    simp only at h1
    exact isRowDiagram_of_numRows_eq_one (by omega)
  have hKc : ((emptyMarkH (rowCells 0 (B : ℤ))).compose (rowCells 0 (k : ℤ))).card = B * k := by
    have := card_compose_empty_ribbon_inner (ω := emptyMarkH (rowCells 0 (B : ℤ)))
      (isRibbon_of_interior hV (by
        change interior (rowCells 0 (B : ℤ)) = ∅
        rw [interior_eq_empty_iff_card_eq_span hV.1]
        exact card_eq_span_of_line (Or.inl ⟨0, fun x hx =>
          (mem_rowCells.mp (show (x.1, x.2) ∈ rowCells 0 (B : ℤ) from hx)).1⟩)))
      ⟨rfl, rfl, rfl⟩ hT.2.1
    rw [this, hTk]; change k * (rowCells 0 (B : ℤ)).card = B * k; rw [hVB, mul_comm]
  obtain ⟨v, hv⟩ := eq_translate_of_row hK hD hKr hDr (by rw [hc, hKc])
  refine ⟨rowCells 0 (k : ℤ), rowCells 0 (B : ℤ), v, hT, ?_, by rw [hTk]; exact hk, hV,
    isLine_rowCells, hVB, hv⟩
  rw [interior_eq_empty_iff_card_eq_span hT.1]
  exact card_eq_span_of_line (Or.inl hTr)

end SkewRibbonPeriod
