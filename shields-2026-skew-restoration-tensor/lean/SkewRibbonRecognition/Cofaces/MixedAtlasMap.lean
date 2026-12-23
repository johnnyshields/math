-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedAtlasMap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedAtlasMap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedAtlasMap.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AlgIndepDiv
import SkewCoframeRigidity.Coframe.Atlas

/-!
# An injective atlas map

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:matrix-powers` ("the independent own
reflected atlas"): the polynomial ring `ℚ[q_m, c_m]` of the atlas series `Q = 1 + ∑ q_m z^m`,
`C = 1 + ∑ c_m z^m` maps injectively into the generic coherent field, sending `q_m` to the
numerator coefficient divided by `ϑ = H₀` and `c_m` to the coframe coefficient.  The spare variables
go to letters above the span.

* `exists_atlas_map`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewCoframeRigidity SkewCoframeRigidity.Coframe SkewCofactorIndependence MvPolynomial

theorem exists_atlas_map {n : ℕ} (D : BetaDiagram (n + 1)) (hD : D.Connected)
    (NR PC : Finset ℕ) (hNR : ∀ m ∈ NR, 0 < m ∧ m < span D ∧ m ∉ rowSet D)
    (hPC : ∀ m ∈ PC, m ∈ colSet D) :
    ∃ φ : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CohField, Function.Injective φ ∧
      (∀ m ∈ NR, φ (X (Sum.inl m)) = (numerator D).coeff m / cohLetters 0) ∧
      (∀ m ∈ PC, φ (X (Sum.inr m)) = (coframe D).coeff m) := by
  classical
  have hT := properDet_cohLetters_ne_zero hD
  have hz : AlgebraicIndependent ℚ
      (Sum.elim (atlasCoords D) (fun k : ExtIdx D => cohLetters k.1)) := by
    rw [algebraicIndependent_iff_injective_aeval]
    exact toField_injective D hT
  let z : VarIdx D → CohField := Sum.elim (atlasCoords D) (fun k : ExtIdx D => cohLetters k.1)
  let i0 : VarIdx D := Sum.inl none
  let T : Set (VarIdx D) := {v | ∃ i : FreeRows D, v = Sum.inl (some (Sum.inr i))}
  have hi0 : i0 ∉ T := by
    rintro ⟨i, h⟩
    simp [i0] at h
  have hy := SkewRibbonRecognition.algebraicIndependent_div z hz i0 T hi0
  let gl : ℕ → VarIdx D := fun m =>
    if h : m ∈ NR then Sum.inl (some (Sum.inr ⟨m, hNR m h⟩))
    else Sum.inr ⟨span D + Encodable.encode (Sum.inl m : ℕ ⊕ ℕ), Nat.le_add_right _ _⟩
  let colIdx : ∀ m, m ∈ PC → Fin n := fun m h =>
    Classical.choose (Finset.mem_image.mp (hPC m h))
  have colIdx_spec : ∀ m (h : m ∈ PC), colPos D (colIdx m h) = m := fun m h =>
    (Classical.choose_spec (Finset.mem_image.mp (hPC m h))).2
  let gr : ℕ → VarIdx D := fun m =>
    if h : m ∈ PC then Sum.inl (some (Sum.inl (colIdx m h)))
    else Sum.inr ⟨span D + Encodable.encode (Sum.inr m : ℕ ⊕ ℕ), Nat.le_add_right _ _⟩
  let g : ℕ ⊕ ℕ → VarIdx D := Sum.elim gl gr
  have hg : Function.Injective g := by
    intro v v' h
    rcases v with m | m <;> rcases v' with m' | m'
    · by_cases hm : m ∈ NR <;> by_cases hm' : m' ∈ NR <;>
        simp [g, gl, hm, hm', Encodable.encode_inj] at h ⊢ <;> first | exact h | skip
    · by_cases hm : m ∈ NR <;> by_cases hm' : m' ∈ PC <;>
        simp [g, gl, gr, hm, hm', Encodable.encode_inj] at h <;> omega
    · by_cases hm : m ∈ PC <;> by_cases hm' : m' ∈ NR <;>
        simp [g, gl, gr, hm, hm', Encodable.encode_inj] at h <;> omega
    · by_cases hm : m ∈ PC <;> by_cases hm' : m' ∈ PC
      · have h1 : colIdx m hm = colIdx m' hm' := by
          simpa [g, gr, hm, hm'] using h
        rw [← colIdx_spec m hm, ← colIdx_spec m' hm', h1]
      · simp [g, gr, hm, hm'] at h
      · simp [g, gr, hm, hm'] at h
      · simp [g, gr, hm, hm', Encodable.encode_inj] at h
        rw [h]
  have hind : AlgebraicIndependent ℚ ((fun v => if v ∈ T then z v / z i0 else z v) ∘ g) :=
    hy.comp g hg
  have hΦinj : Function.Injective (MvPolynomial.aeval
      ((fun v => if v ∈ T then z v / z i0 else z v) ∘ g) :
      MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] CohField) :=
    algebraicIndependent_iff_injective_aeval.mp hind
  refine ⟨((MvPolynomial.aeval ((fun v => if v ∈ T then z v / z i0 else z v) ∘ g) :
      MvPolynomial (ℕ ⊕ ℕ) ℚ →ₐ[ℚ] CohField) : MvPolynomial (ℕ ⊕ ℕ) ℚ →+* CohField),
    hΦinj, fun m hm => ?_, fun m hm => ?_⟩
  · simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X, Function.comp_apply]
    have hgm : g (Sum.inl m) = Sum.inl (some (Sum.inr ⟨m, hNR m hm⟩)) := by
      simp [g, gl, hm]
    rw [hgm]
    have hmem : (Sum.inl (some (Sum.inr ⟨m, hNR m hm⟩)) : VarIdx D) ∈ T := ⟨_, rfl⟩
    rw [if_pos hmem]
    rfl
  · simp only [AlgHom.coe_toRingHom, MvPolynomial.aeval_X, Function.comp_apply]
    have hgm : g (Sum.inr m) = Sum.inl (some (Sum.inl (colIdx m hm))) := by
      simp [g, gr, hm]
    rw [hgm]
    have hmem : (Sum.inl (some (Sum.inl (colIdx m hm))) : VarIdx D) ∉ T := by
      rintro ⟨i, h⟩
      simp at h
    rw [if_neg hmem]
    show coframeVec D (colIdx m hm) = _
    rw [← coframe_coeff_colPos, colIdx_spec m hm]

end SkewRibbonRecognition.Comparison
