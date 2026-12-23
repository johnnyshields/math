/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2SpanningCorner.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2SpanningHead

/-!
# A head with a nonzero upper corner has the flags and the proper block of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`lem:span-head`): "A cut head spans if it has a positive component from 0 to \(w\).  Its upper
corner is then \(1/\chi_C\), and otherwise zero."

For a padded inverse `Lwin` of `mulMat w jtSeries` with `Lwin 0 w ≠ 0`:

* `mem_of_corner_ne_zero`: column `0` and row `w` are selected.
* `flagEmbeddings`: from the selected column set `C ∋ 0` and row set `I ∋ w` of equal size, an index
  type `J` and embeddings `rows`, `cols : (J ⊕ Unit) ↪ Fin (w + 1)` with the anchors `w`, `0` last
  whose images are `I`, `C`.
* `det_proper_ne_zero_of_corner`: the proper block (rows `I ∖ {w}`, columns `C ∖ {0}` along those
  embeddings) has nonzero determinant: the corner is its determinant over the full one.
* `spanning_head_residue_of_corner`: `spanning_head_residue` with these supplied.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open SkewAreaInduction SkewRestorationClock.Operators PowerSeries

section Flags

variable {w : ℕ}

theorem mem_of_corner_ne_zero
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (h : L 0 (Fin.last w) ≠ 0) :
    (0 : Fin (w + 1)) ∈ C ∧ Fin.last w ∈ I := by
  constructor
  · by_contra h0; exact h (hL.row_eq_zero 0 h0 _)
  · by_contra h0; exact h (hL.col_eq_zero _ _ h0)

/-- **Embeddings of the flags of a spanning head, the anchors last.** -/
theorem flagEmbeddings {C I : Finset (Fin (w + 1))} (h0 : (0 : Fin (w + 1)) ∈ C)
    (hl : Fin.last w ∈ I) (hcard : I.card = C.card) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (rows cols : (J ⊕ Unit) ↪ Fin (w + 1)),
      rows (Sum.inr ()) = Fin.last w ∧ cols (Sum.inr ()) = 0 ∧
      I = Finset.univ.map rows ∧ C = Finset.univ.map cols := by
  classical
  have hc' : (I.erase (Fin.last w)).card = (C.erase 0).card := by
    rw [Finset.card_erase_of_mem hl, Finset.card_erase_of_mem h0, hcard]
  let σ : (C.erase 0) ≃ (I.erase (Fin.last w)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe]; exact hc'.symm)
  let rowsF : (C.erase 0) ⊕ Unit → Fin (w + 1) :=
    Sum.elim (fun j => (σ j : Fin (w + 1))) (fun _ => Fin.last w)
  let colsF : (C.erase 0) ⊕ Unit → Fin (w + 1) :=
    Sum.elim (fun j => (j : Fin (w + 1))) (fun _ => 0)
  have hrinj : Function.Injective rowsF := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (σ.injective (Subtype.ext h))
    · exact absurd h (Finset.ne_of_mem_erase (σ a).2)
    · exact absurd h.symm (Finset.ne_of_mem_erase (σ b).2)
    · rfl
  have hcinj : Function.Injective colsF := by
    rintro (a | a) (b | b) h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact absurd h (Finset.ne_of_mem_erase a.2)
    · exact absurd h.symm (Finset.ne_of_mem_erase b.2)
    · rfl
  refine ⟨C.erase 0, inferInstance, inferInstance, ⟨rowsF, hrinj⟩, ⟨colsF, hcinj⟩, rfl, rfl,
    ?_, ?_⟩
  · ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      by_cases hxl : x = Fin.last w
      · exact ⟨Sum.inr (), hxl.symm⟩
      · exact ⟨Sum.inl (σ.symm ⟨x, Finset.mem_erase.mpr ⟨hxl, hx⟩⟩), by simp [rowsF]⟩
    · rintro ⟨a | a, rfl⟩
      · exact Finset.mem_of_mem_erase (σ a).2
      · exact hl
  · ext x
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · intro hx
      by_cases hxl : x = 0
      · exact ⟨Sum.inr (), hxl.symm⟩
      · exact ⟨Sum.inl ⟨x, Finset.mem_erase.mpr ⟨hxl, hx⟩⟩, rfl⟩
    · rintro ⟨a | a, rfl⟩
      · exact Finset.mem_of_mem_erase a.2
      · exact h0

end Flags

section Proper

variable {w : ℕ} {J : Type*} [Fintype J] [DecidableEq J]

/-- **The proper block of a head with a nonzero corner is invertible.**  The corner is the inverse
entry at the two anchors, the cofactor of the anchor entry (the determinant of the proper block)
over the determinant of the bordered matrix. -/
theorem det_proper_ne_zero_of_corner (rows cols : (J ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I)
    (hrows : I = Finset.univ.map rows) (hcols : C = Finset.univ.map cols)
    (hcorner : L 0 (Fin.last w) ≠ 0) :
    ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl)).det ≠ 0 := by
  classical
  have hNL : (mulMat w jtSeries).submatrix rows cols * L.submatrix cols rows = 1 := by
    ext i i'
    simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
    have h1 := hL.right (rows i) (by rw [hrows]; simp) (rows i') (by rw [hrows]; simp)
    rw [hcols, Finset.sum_map] at h1
    rw [h1]
    exact if_congr rows.inj'.eq_iff rfl rfl
  have hinv : ((mulMat w jtSeries).submatrix rows cols)⁻¹ = L.submatrix cols rows :=
    Matrix.inv_eq_right_inv hNL
  set N := (mulMat w jtSeries).submatrix rows cols with hN
  have hent : N⁻¹ (Sum.inr ()) (Sum.inr ()) ≠ 0 := by
    rw [hinv]; simpa [hr, hc] using hcorner
  intro hA
  apply hent
  have hadj : N.adjugate (Sum.inr ()) (Sum.inr ()) = 0 := by
    rw [Matrix.adjugate_apply]
    have hform : N.updateRow (Sum.inr ()) (Pi.single (Sum.inr ()) 1) =
        Matrix.fromBlocks ((mulMat w jtSeries).submatrix (rows ∘ Sum.inl) (cols ∘ Sum.inl))
          (Matrix.of fun i (_ : Unit) => N (Sum.inl i) (Sum.inr ())) 0 1 := by
      ext (x | x) (y | y)
      · simp [Matrix.updateRow_apply, hN]
      · simp [Matrix.updateRow_apply, hN]
      · simp [Matrix.updateRow_apply]
      · simp [Matrix.updateRow_apply]
    rw [hform, Matrix.det_fromBlocks_zero₂₁, hA, zero_mul]
  rw [Matrix.inv_def, Matrix.smul_apply, hadj, smul_zero]

end Proper

section Main

variable {w : ℕ}

/-- **The residue of a spanning head from its corner.**  A padded inverse `Lwin` of
`mulMat w jtSeries` with `Lwin 0 w ≠ 0`, on a board with the cut after its first window, has the
cleared residue `-coframeTensor w u v` at the root of its monic Schur scalar, `u`, `v` of constant
coefficient one. -/
theorem spanning_head_residue_of_corner (hw : 0 < w)
    {Lwin : Matrix (Fin (w + 1)) (Fin (w + 1)) PhysicalCoframeField}
    {Cset Iset : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) Lwin Cset Iset) (hcorner : Lwin 0 (Fin.last w) ≠ 0)
    {m : ℕ} {Lb : Matrix (Fin (m + 1)) (Fin (m + 1)) PhysicalCoframeField}
    {C I : Finset (Fin (m + 1))} (hLb : IsPaddedInverse (mulMat m jtSeries) Lb C I)
    (h0 : (0 : Fin (m + 1)) ∉ C) (hwm : w + 1 ≤ m + 1) (hcut : IsCut Lb (w + 1)) :
    ∃ (α : markedCapLowerField w) (u v : PowerSeries (markedCapLowerField w)),
      PowerSeries.constantCoeff u = 1 ∧ PowerSeries.constantCoeff v = 1 ∧
      HasClearedLiveMatrix (markedCapRawEval w) α
        (-twoSided w (unitU m Lb jtSeries) Lwin) (-coframeTensor w u v) := by
  obtain ⟨h0C, hlI⟩ := mem_of_corner_ne_zero hL hcorner
  obtain ⟨J, hF, hD, rows, cols, hr, hc, hrows, hcols⟩ :=
    flagEmbeddings h0C hlI (Domino.IsPaddedInverse.card_eq hL)
  exact spanning_head_residue hw rows cols hr hc hL hrows hcols
    (det_proper_ne_zero_of_corner rows cols hr hc hL hrows hcols hcorner) hLb h0 hwm hcut

end Main

end SkewRestorationClock.Compensation
