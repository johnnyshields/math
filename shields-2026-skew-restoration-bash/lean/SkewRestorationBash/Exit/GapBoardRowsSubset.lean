/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedEdges
import SkewRestorationBash.OrdinaryZeroGap
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCapWords
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpPair

/-!
# Row flags of a board against a first-row difference of normalized inverses

Let two boards have normalized physical inverses \(G^{-1}PG\) in the same gauge \(G\) with
\(G_{00}=1\), and let the first board have no output column \(0\).  If the two normalized inverses
differ only in the first row, then every input row flag of the first board is an input row flag of
the second.

The paper (`rs:interior-cap-separation`): "The exact physical relation is
\(\widehat P_{I,\sigma}=(1-g_\sigma e_0^{\mathsf T})P_{Z,\sigma}\), by the absence of actual output
row 0 in \(I\), unit constant \(g_\sigma\), and \(A_\sigma=e_0r_\sigma\).  Thus the complete input
row flags of \(I_\sigma\) are a subset of those of \(Z_\sigma\)."

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Board

variable {w : ℕ}

/-- **Input row flags against a first-row difference.**  The first board has no output column
zero; the normalized inverses of the two boards differ only in the first row.  Every input row
flag of the first board is one of the second. -/
theorem gap_board_rows_subset
    (G : (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ) (hG0 : (↑G : Matrix (Fin (w + 1))
      (Fin (w + 1)) CohField) 0 0 = 1)
    (T₁ T₂ : OrdinaryGapBoard (physicalRawMatrix (w + 1))) (h0 : (0 : Fin (w + 1)) ∉ T₁.cols)
    (hX : dropFirstRow (normalizedInverse G T₂.physicalInverse -
      normalizedInverse G T₁.physicalInverse) = 0) : T₁.rows ⊆ T₂.rows := by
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
  have hDX : D = Gm * X * Gi := by
    rw [hXD]
    calc D = (Gm * Gi) * D * (Gm * Gi) := by rw [hGG, Matrix.one_mul, Matrix.mul_one]
      _ = Gm * (Gi * D * Gm) * Gi := by simp only [Matrix.mul_assoc]
  have hXrow : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j, X i j = 0 := by
    intro i hi j
    have := congrFun (congrFun hX i) j
    simpa [dropFirstRow, hi] using this
  have hP2 : ∀ i, T₂.physicalInverse i b = 0 := fun i => T₂.input_absent hb2
  have hDb : ∀ i, D i b = -T₁.physicalInverse i b := by
    intro i; simp only [hD, Matrix.sub_apply, hP2 i, zero_sub]
  have hGX : ∀ i j, (Gm * X) i j = Gm i 0 * X 0 j := by
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin (w + 1))]
    · intro k _ hk
      rw [hXrow k hk j, mul_zero]
    · simp
  have hform : ∀ i, D i b = Gm i 0 * ∑ j, X 0 j * Gi j b := by
    intro i
    rw [hDX, Matrix.mul_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hGX, mul_assoc]
  have hy : ∑ j, X 0 j * Gi j b = 0 := by
    have h1 := hform 0
    rw [hDb, T₁.output_absent h0, hG0, one_mul] at h1
    simpa using h1.symm
  have hz : ∀ i, T₁.physicalInverse i b = 0 := by
    intro i
    have := hDb i
    rw [hform i, hy, mul_zero] at this
    exact neg_eq_zero.mp this.symm
  have hrow := T₁.row_equation hb b
  have : (physicalRawMatrix (w + 1) * T₁.physicalInverse) b b = 0 := by
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ => by rw [hz k, mul_zero]
  rw [this] at hrow
  simp at hrow

end Board

/-- **The first-window row words are interior-window row words.**  If the interior window at the
first pin differs from the cap window only in its first row, then every positive row flag of the
first window is a row flag of the window at the first pin. -/
theorem cap_rows_in_first_pin {H : Diagram} (hH : IsConnectedSkew H) {N M p w : ℕ}
    (hT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hw : w < p)
    (hM : 1 < M) (cH : OrdinaryRibbonGridCuts H M p w)
    (hE : dropFirstRow (oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 1 -
      oneTailBand (⟨H, hT⟩ : NoTailRead N) p w 0) = 0) :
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
  have hsub := gap_board_rows_subset (toeplitzGaugeUnit (w + 1) hg₁) hG0 C B h0C (by
    rw [hband, hband0] at hE
    exact hE)
  intro x hx1 hxw hx
  have hxF : x < w + 1 := by omega
  have := hsub (show (⟨x, hxF⟩ : Fin (w + 1)) ∈ C.rows from
    ((hC ⟨x, hxF⟩).1.mpr ⟨hx1, hx⟩))
  exact ((hB ⟨x, hxF⟩).1.mp this)

end SkewRestorationBash
