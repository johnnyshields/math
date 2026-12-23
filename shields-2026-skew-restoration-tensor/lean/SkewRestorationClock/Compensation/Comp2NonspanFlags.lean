/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2NonspanFlags.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2OffPoleHead
import SkewRestorationClock.Domino.PaddedTwist

/-!
# A head whose flags omit the corner has zero residue at every pole

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "A head with a different monic is regular there", for a head whose
selected columns omit `0` or whose selected rows omit `w`.

* `exists_flag_embeddings`: from a padded inverse, embeddings `rows`, `cols : Fin k ↪ Fin (w + 1)`
  whose images are its row and column flag sets.
* `det_flag_block_ne_zero`: the flag block of the raw matrix has nonzero determinant.
* `nonspanning_flags_residue_zero`: `nonspanning_head_residue_zero` from the flag sets alone.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries

section Flags

variable {w : ℕ}

theorem exists_flag_embeddings {Cset Iset : Finset (Fin (w + 1))} (hcard : Iset.card = Cset.card) :
    ∃ (k : ℕ) (rows cols : Fin k ↪ Fin (w + 1)),
      Iset = Finset.univ.map rows ∧ Cset = Finset.univ.map cols := by
  classical
  refine ⟨Cset.card, (Iset.orderEmbOfFin hcard).toEmbedding, (Cset.orderEmbOfFin rfl).toEmbedding,
    ?_, ?_⟩
  · ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hx
      have : x ∈ Set.range (Iset.orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _
  · ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hx
      have : x ∈ Set.range (Cset.orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      obtain ⟨i, hi⟩ := this
      exact ⟨i, hi⟩
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem _ _ _

theorem det_flag_block_ne_zero {k : ℕ} (rows cols : Fin k ↪ Fin (w + 1))
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hrows : Iset = Finset.univ.map rows) (hcols : Cset = Finset.univ.map cols) :
    ((mulMat w jtSeries).submatrix rows cols).det ≠ 0 := by
  classical
  have hNL : (mulMat w jtSeries).submatrix rows cols * Lwin.submatrix cols rows = 1 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have h1 := hL.right (rows i) (by rw [hrows]; simp) (rows i') (by rw [hrows]; simp)
    rw [hcols, Finset.sum_map] at h1
    rw [h1]
    exact if_congr rows.inj'.eq_iff rfl rfl
  intro hz
  have := congrArg Matrix.det hNL
  rw [Matrix.det_mul, hz, zero_mul, Matrix.det_one] at this
  exact zero_ne_one this

/-- **A head whose flags omit the corner has the cleared residue zero at every `α`.** -/
theorem nonspanning_flags_residue_zero (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset)
    (hfl : (0 : Fin (w + 1)) ∉ Cset ∨ Fin.last w ∉ Iset)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1))
    (α : markedCapLowerField w) :
    HasClearedLiveMatrix (markedCapRawEval w) α (-twoSided w (unitU m Lb jtSeries) Lwin) 0 := by
  classical
  obtain ⟨k, rows, cols, hrows, hcols⟩ := exists_flag_embeddings (Domino.IsPaddedInverse.card_eq hL)
  refine nonspanning_head_residue_zero hw rows cols ?_ hL hrows hcols
    (det_flag_block_ne_zero rows cols hL hrows hcols) hLb h0 hwm hcut α
  rcases hfl with h | h
  · left
    intro hx
    apply h
    rw [hcols]
    obtain ⟨i, hi⟩ := hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩
  · right; left
    intro hx
    apply h
    rw [hrows]
    obtain ⟨i, hi⟩ := hx
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩

end Flags

end SkewRestorationClock.Compensation
