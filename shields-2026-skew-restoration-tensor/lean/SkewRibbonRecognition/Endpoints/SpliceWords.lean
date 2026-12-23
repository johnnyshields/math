-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Endpoints/SpliceWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Endpoints/SpliceWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Endpoints/SpliceWords.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Splice
import SkewRibbonRecognition.Comparison.EndpointData

/-!
# The boundary words of a splice

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Endpoint scalars and ordinary
reflection" (`app:endpoints`, `ph:endpoint-splice`).

The full lists of the splice `K ◁ B` are `(c + X_K) ∪ (X_B \ {c})` and `(c + (Y_K \ {0})) ∪ Y_B`
with `c` the span of `B`.  Below `c` the boundary word of the splice is that of `B`, above `c` it is
that of `K` shifted by `c`, and at `c` it is `(0, 0)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Endpoints

open SkewCofactorIndependence SkewCoframeRigidity SkewRibbonRecognition.Comparison

variable {k b : ℕ} (K : BetaDiagram (k + 1)) (B : BetaDiagram (b + 1)) (hK : IsNorm K)
  (hB : IsNorm B)

theorem row_pos_of_norm {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) (i : Fin (n + 1)) :
    0 < D.row i := by
  have := D.row_nonempty i
  have := col_nonneg D hD i
  omega

theorem col_lt_row_zero {n : ℕ} (D : BetaDiagram (n + 1)) (i : Fin (n + 1)) :
    D.col i < D.row 0 := by
  have := D.row_nonempty i
  have := D.row_strictAnti.antitone (Fin.zero_le i)
  omega

theorem row_succ_lt_zero {n : ℕ} (D : BetaDiagram (n + 1)) (i : Fin (n + 1)) (hi : i ≠ 0) :
    D.row i < D.row 0 := D.row_strictAnti (Fin.pos_iff_ne_zero.mpr hi)

include hK hB in
/-- Below the span of `B` the boundary word of the splice is that of `B`. -/
theorem betaWord_splice_low {x : ℤ} (h0 : 0 < x) (hx : x < B.row 0) :
    betaWord (splice K B hK hB) x = betaWord B x := by
  unfold betaWord
  have hcol : (∃ i, (splice K B hK hB).col i = x) ↔ ∃ j, B.col j = x := by
    constructor
    · rintro ⟨i, hi⟩
      change spliceCol K B i = x at hi
      by_cases h1 : i.val < k
      · rw [spliceCol_top K B i h1] at hi
        have := col_nonneg K hK ⟨i.val, by omega⟩
        omega
      · rw [spliceCol_bot K B i h1] at hi
        exact ⟨_, hi⟩
    · rintro ⟨j, hj⟩
      refine ⟨⟨k + j.val, by omega⟩, ?_⟩
      change spliceCol K B _ = x
      rw [spliceCol_bot K B _ (by simp)]
      convert hj using 2
      ext; simp
  have hrow : (∃ i, (splice K B hK hB).row i = x) ↔ ∃ j, B.row j = x := by
    constructor
    · rintro ⟨i, hi⟩
      change spliceRow K B i = x at hi
      by_cases h1 : i.val < k + 1
      · rw [spliceRow_top K B i h1] at hi
        have := row_pos_of_norm K hK ⟨i.val, h1⟩
        omega
      · rw [spliceRow_bot K B i h1] at hi
        exact ⟨_, hi⟩
    · rintro ⟨j, hj⟩
      have hj0 : j ≠ 0 := by
        rintro rfl; omega
      have hjv : 0 < j.val := Fin.pos_iff_ne_zero.mpr hj0
      refine ⟨⟨k + j.val, by omega⟩, ?_⟩
      change spliceRow K B _ = x
      rw [spliceRow_bot K B _ (by simp; omega)]
      convert hj using 2
      ext; simp
  simp only [hcol, hrow]

include hK hB in
/-- Above the span of `B` the boundary word of the splice is that of `K` shifted by the span. -/
theorem betaWord_splice_high {x : ℤ} (h0 : 0 < x) :
    betaWord (splice K B hK hB) (x + B.row 0) = betaWord K x := by
  unfold betaWord
  have hcol : (∃ i, (splice K B hK hB).col i = x + B.row 0) ↔ ∃ j, K.col j = x := by
    constructor
    · rintro ⟨i, hi⟩
      change spliceCol K B i = x + B.row 0 at hi
      by_cases h1 : i.val < k
      · rw [spliceCol_top K B i h1] at hi
        exact ⟨⟨i.val, by omega⟩, by omega⟩
      · rw [spliceCol_bot K B i h1] at hi
        have := col_lt_row_zero B ⟨i.val - k, by omega⟩
        omega
    · rintro ⟨j, hj⟩
      have hjl : j.val < k := by
        by_contra hh
        have : j = Fin.last k := by ext; simp; omega
        subst this
        have h := hK
        change K.col (Fin.last k) = 0 at h
        omega
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      change spliceCol K B _ = _
      rw [spliceCol_top K B _ hjl]
      have : (⟨j.val, by omega⟩ : Fin (k + 1)) = j := rfl
      simp only [this, hj]; ring
  have hrow : (∃ i, (splice K B hK hB).row i = x + B.row 0) ↔ ∃ j, K.row j = x := by
    constructor
    · rintro ⟨i, hi⟩
      change spliceRow K B i = x + B.row 0 at hi
      by_cases h1 : i.val < k + 1
      · rw [spliceRow_top K B i h1] at hi
        exact ⟨⟨i.val, h1⟩, by omega⟩
      · rw [spliceRow_bot K B i h1] at hi
        have := col_lt_row_zero B ⟨i.val - k, by omega⟩
        have h2 : B.row ⟨i.val - k, by omega⟩ ≤ B.row 0 :=
          B.row_strictAnti.antitone (Fin.zero_le _)
        omega
    · rintro ⟨j, hj⟩
      refine ⟨⟨j.val, by omega⟩, ?_⟩
      change spliceRow K B _ = _
      rw [spliceRow_top K B _ (by have := j.isLt; simp; omega)]
      simp only [Fin.eta, hj]; ring
  simp only [hcol, hrow]

include hK hB in
/-- At the span of `B` the boundary word of the splice is `(0, 0)`. -/
theorem betaWord_splice_seam : betaWord (splice K B hK hB) (B.row 0) = (0, 0) := by
  unfold betaWord
  have hcol : ¬ ∃ i, (splice K B hK hB).col i = B.row 0 := by
    rintro ⟨i, hi⟩
    change spliceCol K B i = B.row 0 at hi
    by_cases h1 : i.val < k
    · rw [spliceCol_top K B i h1] at hi
      have := col_pos_of_ne_last K hK ⟨i.val, by omega⟩
        (by intro h; have := congrArg Fin.val h; simp at this; omega)
      omega
    · rw [spliceCol_bot K B i h1] at hi
      have := col_lt_row_zero B ⟨i.val - k, by omega⟩
      omega
  have hrow : ¬ ∃ i, (splice K B hK hB).row i = B.row 0 := by
    rintro ⟨i, hi⟩
    change spliceRow K B i = B.row 0 at hi
    by_cases h1 : i.val < k + 1
    · rw [spliceRow_top K B i h1] at hi
      have := row_pos_of_norm K hK ⟨i.val, h1⟩
      omega
    · rw [spliceRow_bot K B i h1] at hi
      have h3 : (⟨i.val - k, by omega⟩ : Fin (b + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      have := row_succ_lt_zero B _ h3
      omega
  simp [hcol, hrow]

open SkewGluing in
/-- The top beta value of the profile of a connected diagram is its span. -/
theorem xi_zero_cellProfile {D : Diagram} (hD : IsConnectedSkew D) :
    (cellProfile D).2.xi 0 = (span D : ℤ) := by
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  have := Profile.span_cells (cellProfile D).2
  rw [← this]
  conv_rhs => rw [hv]
  rw [span_translate]

open SkewGluing in
/-- The word clauses of `ph:endpoint-splice`: the complete shared word of the two splices and the
two `00` seams, for caps of span `δ`. -/
theorem endpointSplice_words (L : LandingData) (hJ : IsConnectedSkew L.μ.E)
    (hB : IsConnectedSkew (capB L)) (hBs : (span (capB L) : ℤ) = L.δ) :
    (∀ x : ℤ, 0 < x → x < (span L.μ.E : ℤ) →
      betaWord (spliceS L) x = betaWord (spliceT L) (x + L.δ) ∧
        betaWord (spliceT L) (x + L.δ) =
          betaWord (betaDiagramOf (cellProfile L.μ.E).2) x) ∧
    betaWord (spliceS L) (span L.μ.E : ℤ) = (0, 0) ∧ betaWord (spliceT L) L.δ = (0, 0) := by
  have hJrow : (betaDiagramOf (cellProfile L.μ.E).2).row 0 = (span L.μ.E : ℤ) :=
    xi_zero_cellProfile hJ
  have hBrow : (betaDiagramOf (cellProfile (capB L)).2).row 0 = L.δ := by
    rw [← hBs]; exact xi_zero_cellProfile hB
  have hnJ := betaDiagramOf_isNorm (cellProfile L.μ.E).2
  have hnB := betaDiagramOf_isNorm (cellProfile (capB L)).2
  have hnD := betaDiagramOf_isNorm (cellProfile (capD L)).2
  unfold spliceS spliceT profileSplice spliceOfProfiles
  refine ⟨fun x h0 hx => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := betaWord_splice_low _ _ hnD hnJ h0 (by rw [hJrow]; exact hx)
    have h2 := betaWord_splice_high _ _ hnJ hnB h0
    rw [hBrow] at h2
    rw [h1, h2]
  · have := betaWord_splice_high _ _ hnJ hnB h0
    rw [hBrow] at this; exact this
  · have := betaWord_splice_seam (betaDiagramOf (cellProfile (capD L)).2)
      (betaDiagramOf (cellProfile L.μ.E).2) hnD hnJ
    rw [hJrow] at this; exact this
  · have := betaWord_splice_seam (betaDiagramOf (cellProfile L.μ.E).2)
      (betaDiagramOf (cellProfile (capB L)).2) hnJ hnB
    rw [hBrow] at this; exact this

end SkewRibbonRecognition.Endpoints
