/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.GapBoardColsSubset
import SkewRestorationBash.Exit.GapBoardRowsSubset
import SkewRestorationBash.Exit.FlagReconstructionWindows
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair

/-!
# Flags of a board against a strictly lower change of normalized inverses

`gap_board_rows_subset` and `gap_board_cols_subset` take the non-first rows of the difference of the
two normalized inverses to be zero.  The compensated entering trace only gives that they vanish on
and above the diagonal.  The same flag inclusions hold: undoing the common lower Toeplitz gauge, the
raw difference is a first-row part (a rank-one matrix \(g\,r\) with \(g_0=1\)) plus a part vanishing
on and above the diagonal, so a column of the first board that the second board does not carry has
every entry on and above the diagonal equal to a multiple of the first-row entry, which is zero
because the first board has no output \(0\); and an input flag has a nonzero entry on or above the
diagonal.

The paper (`rs:two-cap-traces`): "an input row flag absent from the opposite actual inverse would
have all its diagonal/upper entries zero; the cofactor using its own earliest output excludes this."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Board

variable {w : ℕ}

private theorem raw_upper_zero (i j : Fin (w + 1)) (h : i < j) :
    physicalRawMatrix (w + 1) i j = 0 := by
  rw [physicalRawMatrix, Shields.toeplitzLower_apply]
  rw [Fin.lt_def] at h
  simp only [show ¬ j.val ≤ i.val by omega, ↓reduceIte]

/-- The difference of two normalized inverses with a strictly lower non-first part is its first row
conjugated plus a part vanishing on and above the diagonal. -/
private theorem diff_form (Gm Gi X D : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (hGG : Gm * Gi = 1) (hXD : X = Gi * D * Gm)
    (hGl : ∀ i j, i < j → Gm i j = 0) (hGil : ∀ i j, i < j → Gi i j = 0)
    (hX : ∀ i j : Fin (w + 1), i ≠ 0 → i ≤ j → X i j = 0) :
    ∀ i b : Fin (w + 1), i ≤ b → D i b = Gm i 0 * ∑ j, X 0 j * Gi j b := by
  have hDX : D = Gm * X * Gi := by
    rw [hXD]
    calc D = (Gm * Gi) * D * (Gm * Gi) := by rw [hGG, Matrix.one_mul, Matrix.mul_one]
      _ = Gm * (Gi * D * Gm) * Gi := by simp only [Matrix.mul_assoc]
  let F : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := Matrix.of fun i j => if i = 0 then X 0 j else 0
  let X' : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField := Matrix.of fun i j => if i = 0 then 0 else X i j
  have hXs : X = F + X' := by
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [F, X']
    · simp [F, X', hi]
  have hX' : ∀ i j : Fin (w + 1), i ≤ j → X' i j = 0 := by
    intro i j hij
    by_cases hi : i = 0
    · simp [X', hi]
    · simp only [X', hi, ↓reduceIte, Matrix.of_apply]
      exact hX i j hi hij
  have hlow := strict_lower_conj (A := Gm) (B := Gi) (Θ := X') hGl hGil hX'
  have hGF : ∀ i j, (Gm * F) i j = Gm i 0 * X 0 j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · simp [F]
    · intro k _ hk
      simp [F, hk]
    · simp
  intro i b hib
  have h1 : D i b = (Gm * F * Gi) i b + (Gm * X' * Gi) i b := by
    rw [hDX, hXs, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
  rw [h1, hlow i b hib, add_zero, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hGF, mul_assoc]

/-- **Input row flags against a strictly lower difference.**  The first board has no output column
zero; the normalized inverses of the two boards agree in the non-first rows on and above the
diagonal.  Every input row flag of the first board is one of the second. -/
theorem gap_board_rows_subset_lower
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) (hG0 : (↑G : Matrix (Fin (w + 1))
      (Fin (w + 1)) CohField) 0 0 = 1)
    (hGl : ∀ i j : Fin (w + 1), i < j → (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (hGil : ∀ i j : Fin (w + 1), i < j →
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (h0 : (0 : Fin (w + 1)) ∉ T₁.cols)
    (hX : ∀ i j : Fin (w + 1), i ≠ 0 → i ≤ j →
      (normalizedInverse G T₂.physicalInverse - normalizedInverse G T₁.physicalInverse) i j = 0) :
    T₁.rows ⊆ T₂.rows := by
  classical
  intro b hb
  by_contra hb2
  set Gm : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGm
  set Gi : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGi
  have hGG : Gm * Gi = 1 := Units.mul_inv G
  set D := T₂.physicalInverse - T₁.physicalInverse with hD
  set X := normalizedInverse G T₂.physicalInverse - normalizedInverse G T₁.physicalInverse
    with hXdef
  have hXD : X = Gi * D * Gm := by
    have e : Gi * D * Gm = Gi * T₂.physicalInverse * Gm - Gi * T₁.physicalInverse * Gm := by
      simp only [hD, Matrix.mul_sub, Matrix.sub_mul]
    exact e.symm
  have hform := diff_form Gm Gi X D hGG hXD hGl hGil hX
  have hP2 : ∀ i, T₂.physicalInverse i b = 0 := fun i => T₂.input_absent hb2
  have hDb : ∀ i, D i b = -T₁.physicalInverse i b := by
    intro i; simp only [hD, Matrix.sub_apply, hP2 i, zero_sub]
  have hy : ∑ j, X 0 j * Gi j b = 0 := by
    have h1 := hform 0 b (Fin.zero_le _)
    rw [hDb, T₁.output_absent h0, hG0, one_mul] at h1
    simpa using h1.symm
  have hz : ∀ i, i ≤ b → T₁.physicalInverse i b = 0 := by
    intro i hib
    have := hDb i
    rw [hform i b hib, hy, mul_zero] at this
    exact neg_eq_zero.mp this.symm
  have hrow := T₁.row_equation hb b
  have : (physicalRawMatrix (w + 1) * T₁.physicalInverse) b b = 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k ≤ b
    · rw [hz k hk, mul_zero]
    · rw [raw_upper_zero b k (not_le.mp hk), zero_mul]
  rw [this] at hrow
  simp at hrow

/-- **Output columns against a strictly lower difference.** -/
theorem gap_board_cols_subset_lower
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ)
    (hGl : ∀ i j : Fin (w + 1), i < j → (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (hGil : ∀ i j : Fin (w + 1), i < j →
      (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i j = 0)
    (T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hg : ∀ a : Fin (w + 1), a ≠ 0 → a ∉ T₁.cols →
      (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a 0 = 0)
    (hX : ∀ i j : Fin (w + 1), i ≠ 0 → i ≤ j →
      (normalizedInverse G T₂.physicalInverse - normalizedInverse G T₁.physicalInverse) i j = 0) :
    T₂.cols ⊆ insert 0 T₁.cols := by
  classical
  intro a ha
  by_contra hna
  rw [Finset.mem_insert, not_or] at hna
  obtain ⟨ha0, ha1⟩ := hna
  set Gm : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGm
  set Gi : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    (↑G⁻¹ : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) with hGi
  have hGG : Gm * Gi = 1 := Units.mul_inv G
  set D := T₂.physicalInverse - T₁.physicalInverse with hD
  set X := normalizedInverse G T₂.physicalInverse - normalizedInverse G T₁.physicalInverse
    with hXdef
  have hXD : X = Gi * D * Gm := by
    have e : Gi * D * Gm = Gi * T₂.physicalInverse * Gm - Gi * T₁.physicalInverse * Gm := by
      simp only [hD, Matrix.mul_sub, Matrix.sub_mul]
    exact e.symm
  have hform := diff_form Gm Gi X D hGG hXD hGl hGil hX
  have hz : ∀ j, a ≤ j → T₂.physicalInverse a j = 0 := by
    intro j haj
    have h1 := hform a j haj
    rw [hg a ha0 ha1, zero_mul, hD, Matrix.sub_apply, T₁.output_absent ha1, sub_zero] at h1
    exact h1
  have hcol := ordinary_board_col_indicator T₂ a
  rw [if_pos ha, Matrix.mul_apply] at hcol
  have : ∑ k, T₂.physicalInverse a k * physicalRawMatrix (w + 1) k a = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : a ≤ k
    · rw [hz k hk, zero_mul]
    · rw [raw_upper_zero k a (not_le.mp hk), mul_zero]
  rw [this] at hcol
  simp at hcol

end Board

private theorem gauge_lower {a : ℕ → CohField} (ha : a 0 = 1) (n : ℕ) :
    (∀ i j : Fin n, i < j → (↑(toeplitzGaugeUnit n ha : (Matrix (Fin n) (Fin n) CohField)ˣ) :
      Matrix (Fin n) (Fin n) CohField) i j = 0) ∧
    (∀ i j : Fin n, i < j → (↑((toeplitzGaugeUnit n ha : (Matrix (Fin n) (Fin n) CohField)ˣ)⁻¹) :
      Matrix (Fin n) (Fin n) CohField) i j = 0) := by
  constructor
  · intro i j hij
    change Shields.toeplitzLower a n i j = 0
    rw [Shields.toeplitzLower_apply, Fin.lt_def] at *
    simp only [show ¬ j.val ≤ i.val by omega, ↓reduceIte]
  · intro i j hij
    change Shields.toeplitzLower (Shields.recipCoeff a) n i j = 0
    rw [Shields.toeplitzLower_apply]
    rw [Fin.lt_def] at hij
    simp only [show ¬ j.val ≤ i.val by omega, ↓reduceIte]

/-- **The first-window row words are interior-window row words, for a strictly lower change.** -/
theorem cap_rows_in_first_pin_lower {H : Diagram} (hH : IsConnectedSkew H) {N M p w : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 1 < M) (cH : OrdinaryRibbonGridCuts H M p w)
    (hE : ∀ i j : Fin (w + 1), i ≠ 0 → i ≤ j →
      (oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 1 -
        oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0) i j = 0) :
    ∀ x : ℕ, 1 ≤ x → x ≤ w → Xw H (x : ℤ) = 1 → Xw H ((1 * p + x : ℕ) : ℤ) = 1 := by
  classical
  obtain ⟨hg₁, B, hB, hband⟩ := tts_read_band_board hH hT hN hw cH (j := 1) one_pos hM
  obtain ⟨hg₀, C, hC, ⟨h0, hQ0⟩, -⟩ := tts_cap_board_words hH hT hN hw (by omega) cH
  have hp0 : 0 < p := by omega
  have hband0 : oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0 =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg₀) C.physicalInverse := by
    rw [oneTailBand, noTailWindow, Nat.zero_mul, dite_eq_left (by omega)]
    exact hQ0
  have hG0 : ((toeplitzGaugeUnit (w + 1) hg₁ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
      Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) 0 0 = 1 := by
    change Shields.toeplitzLower _ (w + 1) 0 0 = 1
    simpa using hg₁
  have h0C : (0 : Fin (w + 1)) ∉ C.cols := fun h => by
    have := ((hC 0).2.mp h).1
    simp at this
  obtain ⟨hGl, hGil⟩ := gauge_lower hg₁ (w + 1)
  have hsub := gap_board_rows_subset_lower (toeplitzGaugeUnit (w + 1) hg₁) hG0 hGl hGil C B h0C
    (by
      intro i j hi hij
      have := hE i j hi hij
      rw [hband, hband0] at this
      exact this)
  intro x hx1 hxw hx
  have hxF : x < w + 1 := by omega
  have := hsub (show (⟨x, hxF⟩ : Fin (w + 1)) ∈ C.rows from
    ((hC ⟨x, hxF⟩).1.mpr ⟨hx1, hx⟩))
  exact ((hB ⟨x, hxF⟩).1.mp this)

/-- **The columns of the first interior window are columns of the cap, or zero, for a strictly
lower change.** -/
theorem cap_cols_in_first_pin_lower {H : Diagram} (hH : IsConnectedSkew H) {N M p w : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 1 < M) (cH : OrdinaryRibbonGridCuts H M p w)
    (hE : ∀ i j : Fin (w + 1), i ≠ 0 → i ≤ j →
      (oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 1 -
        oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0) i j = 0) :
    ∀ x : ℕ, x ≤ w → Yw H ((1 * p + x : ℕ) : ℤ) = 1 → x = 0 ∨ (1 ≤ x ∧ Yw H (x : ℤ) = 1) := by
  classical
  obtain ⟨hg₁, B, hB, hband⟩ := tts_read_band_board hH hT hN hw cH (j := 1) one_pos hM
  obtain ⟨hg₀, C, hC, ⟨h0, hQ0⟩, hcr⟩ := tts_cap_board_words hH hT hN hw (by omega) cH
  have hp0 : 0 < p := by omega
  have hband0 : oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0 =
      normalizedInverse (toeplitzGaugeUnit (w + 1) hg₀) C.physicalInverse := by
    rw [oneTailBand, noTailWindow, Nat.zero_mul, dite_eq_left (by omega)]
    exact hQ0
  have hgcol : ∀ a : Fin (w + 1), a ≠ 0 → a ∉ C.cols →
      (↑(toeplitzGaugeUnit (w + 1) hg₁ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a 0 = 0 := by
    intro a ha0 ha
    have h := congrFun hcr a
    have hmv : ((toeplitzGaugeUnit (w + 1) hg₀ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) *ᵥ Pi.single 0 1 = fun i =>
        (↑(toeplitzGaugeUnit (w + 1) hg₀ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
          Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) i 0 := by
      funext i
      simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmv] at h
    have h' : (↑(toeplitzGaugeUnit (w + 1) hg₀ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) :
        Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) a 0 =
        creationColumn C.physicalInverse (physicalRawMatrix (w + 1)) (Pi.single 0 1) a := h
    rw [show (toeplitzGaugeUnit (w + 1) hg₁ : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) =
      toeplitzGaugeUnit (w + 1) hg₀ from rfl]
    rw [h']
    simp only [creationColumn, Pi.add_apply, Pi.single_eq_of_ne ha0, zero_add]
    simp [Matrix.mulVec, dotProduct, C.output_absent ha]
  obtain ⟨hGl, hGil⟩ := gauge_lower hg₁ (w + 1)
  have hsub := gap_board_cols_subset_lower (toeplitzGaugeUnit (w + 1) hg₁) hGl hGil C B hgcol
    (by
      intro i j hi hij
      have := hE i j hi hij
      rw [hband, hband0] at this
      exact this)
  intro x hxw hx
  have hxF : x < w + 1 := by omega
  have := hsub (((hB ⟨x, hxF⟩).2.mpr hx))
  rcases Finset.mem_insert.mp this with h | h
  · left; exact congrArg Fin.val h
  · right
    exact ((hC ⟨x, hxF⟩).2.mp h)

end SkewRestorationBash
