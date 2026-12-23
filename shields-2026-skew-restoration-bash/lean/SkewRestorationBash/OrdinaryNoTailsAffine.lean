/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Exact lower-field decomposition of a live marked panel

The actual bordering solves omit the top raw. The matrix in the original
field retains the original cap unit on both sides. The moving column of
an internal driver is read from that same complete diagonal window.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing
open SkewCoframeRigidity.Coframe (CohField)

section Map

variable {R S I C₀ J : Type*} [CommRing R] [CommRing S] [DecidableEq J]
  [Fintype I] [Fintype C₀]

omit [Fintype I] in
private theorem panel_selector_map (e : R →+* S) (f : I → J) :
    ((1 : Matrix J J R).submatrix f id).map e = (1 : Matrix J J S).submatrix f id := by
  ext i j
  change e ((1 : Matrix J J R) (f i) j) = (1 : Matrix J J S) (f i) j
  by_cases h : f i = j <;> simp [Matrix.one_apply, h]

omit [Fintype I] in
private theorem panel_selector_transpose_map (e : R →+* S) (f : I → J) :
    (((1 : Matrix J J R).submatrix f id).transpose).map e =
      ((1 : Matrix J J S).submatrix f id).transpose := by
  ext i j
  exact congrArg (fun M : Matrix I J S => M j i) (panel_selector_map e f)

private theorem panel_embedded_map (e : R →+* S) (rows : I ↪ J) (cols : C₀ ↪ J)
    (B : Matrix C₀ I R) : (embeddedNegativeInverse rows cols B).map e =
    embeddedNegativeInverse rows cols (B.map e) := by
  change (-(((1 : Matrix J J R).submatrix cols id).transpose * B *
    (1 : Matrix J J R).submatrix rows id)).map e =
    -(((1 : Matrix J J S).submatrix cols id).transpose * B.map e *
      (1 : Matrix J J S).submatrix rows id)
  rw [Matrix.map_neg e (map_neg e), Matrix.map_mul, Matrix.map_mul,
    panel_selector_transpose_map, panel_selector_map]

/-- Applying a coefficient map to the full placed output preserves the
actual flag positions and maps both its proper solve and the added unit. -/
theorem panel_output_map (e : R →+* S) (cols : (I ⊕ Unit) ↪ J)
    (B : Matrix I I R) (b : I → R) :
    e ∘ placedAnchorOutput cols B b =
      placedAnchorOutput cols (B.map e) (e ∘ b) := by
  funext i
  change e ((((1 : Matrix J J R).submatrix cols id).transpose *ᵥ anchorOutput B b) i) = _
  rw [RingHom.map_mulVec, panel_selector_transpose_map]
  have h : e ∘ anchorOutput B b = anchorOutput (B.map e) (e ∘ b) := by
    funext k
    rcases k with k | ⟨⟩
    · change e (-((B *ᵥ b) k)) = -((B.map e *ᵥ (e ∘ b)) k)
      rw [map_neg, RingHom.map_mulVec]
    · exact map_one e
  rw [h]
  rfl

/-- Applying a coefficient map to the full placed input preserves the
actual flag positions and maps both its proper solve and the added unit. -/
theorem panel_input_map (e : R →+* S) (rows : (I ⊕ Unit) ↪ J)
    (B : Matrix I I R) (v : I → R) :
    e ∘ placedAnchorInput rows B v = placedAnchorInput rows (B.map e) (e ∘ v) := by
  funext i
  change e ((anchorInput B v ᵥ* (1 : Matrix J J R).submatrix rows id) i) = _
  rw [RingHom.map_vecMul, panel_selector_map]
  have h : e ∘ anchorInput B v = anchorInput (B.map e) (e ∘ v) := by
    funext k
    rcases k with k | ⟨⟩
    · change e (-((v ᵥ* B) k)) = -(((e ∘ v) ᵥ* B.map e) k)
      rw [map_neg, RingHom.map_vecMul]
    · exact map_one e
  rw [h]
  rfl

end Map

section Affine

variable {L K I : Type*} [Field L] [Field K] [Fintype I] [DecidableEq I] {w : ℕ}
local notation "Mat" => Matrix (Fin (w + 1)) (Fin (w + 1))

/-- The actual proper negative inverse and its actual border tensor over the
lower field, conjugated by the supplied own cap unit, not one solved on the panel. -/
noncomputable def noTailBorderParts (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (B : Matrix I I L) (G : (Mat L)ˣ) : Mat L × Mat L :=
  let H := Shields.toeplitzLower a (w + 1)
  let b := fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))
  (normalizedInverse G (embeddedNegativeInverse (Function.Embedding.inl.trans rows)
    (Function.Embedding.inl.trans cols) B),
    normalizedInverse G (Matrix.vecMulVec (placedAnchorOutput cols B b)
      (placedAnchorInput rows B v)))

/-- Exact original-field identity of the full panel, given its actual proper
inverse and the actual lower cap unit. The same unit and its inverse act on
both pieces of the border decomposition. -/
theorem ordinary_no_tail_affine_border (e : L[X] →+* K) (he : Function.Injective e)
    (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hrow : rows (Sum.inr ()) = Fin.last w) (hcol : cols (Sum.inr ()) = 0)
    (B : Matrix I I L) (G : (Mat L)ˣ)
    (hAB : (Shields.toeplitzLower a (w + 1)).submatrix (rows ∘ Sum.inl)
      (cols ∘ Sum.inl) * B = 1) :
    let H := affineHeadRaw w a
    let inc := e.comp (Polynomial.C : L →+* L[X])
    let G₀ := Units.map inc.mapMatrix.toMonoidHom G
    let α := liveSchurRoot a rows cols B
    let P := noTailBorderParts a rows cols B G
    normalizedInverse G₀ (embeddedNegativeInverse rows cols (((H.submatrix rows cols).map e)⁻¹)) =
      P.1.map inc - (e (X - Polynomial.C α))⁻¹ • P.2.map inc := by
  intro H inc G₀ α P
  let J := Shields.toeplitzLower a (w + 1)
  let b := fun i => J (rows (Sum.inl i)) (cols (Sum.inr ()))
  let v := fun j => J (rows (Sum.inr ())) (cols (Sum.inl j))
  let f : L →+* L[X] := Polynomial.C
  let D := B.map f
  have hj : (Shields.toeplitzLower (fun k => f (a k)) (w + 1)) = J.map f := by
    ext i j
    simp only [J, Matrix.map_apply, Shields.toeplitzLower_apply]
    by_cases h : j.val ≤ i.val <;> simp [h]
  have h := physical_anchor_replace_top_raw w (fun k => f (a k)) (X : L[X]) rows cols hrow hcol
  dsimp only at h
  change H.submatrix rows cols = _ at h
  rw [hj] at h
  have hb (i : I) : H (rows (Sum.inl i)) (cols (Sum.inr ())) = f (b i) :=
    congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) (L[X]) => M (Sum.inl i) (Sum.inr ())) h
  have hv (j : I) : H (rows (Sum.inr ())) (cols (Sum.inl j)) = f (v j) :=
    congrArg (fun M : Matrix (I ⊕ Unit) (I ⊕ Unit) (L[X]) => M (Sum.inr ()) (Sum.inl j)) h
  obtain ⟨hD, hχ⟩ := affine_head_data a rows cols hrow hcol B hAB
  have hne : e (X - Polynomial.C α) ≠ 0 := by
    intro hz
    have heq : (X - Polynomial.C α : L[X]) = 0 := he (hz.trans (map_zero e).symm)
    have hh := congrArg (fun P : L[X] => P.coeff 1) heq
    simp at hh
  have hs := embedded_negative_anchor_inverse e H rows cols D hD (hχ.symm ▸ hne)
  dsimp only at hs
  rw [hχ, show (fun i => H (rows (Sum.inl i)) (cols (Sum.inr ()))) = f ∘ b from funext hb,
    show (fun j => H (rows (Sum.inr ())) (cols (Sum.inl j))) = f ∘ v from funext hv,
    ← panel_output_map f, ← panel_input_map f, ← panel_embedded_map f, Matrix.map_map] at hs
  have hvec : (Matrix.vecMulVec (f ∘ placedAnchorOutput cols B b)
        (f ∘ placedAnchorInput rows B v)).map e =
      (Matrix.vecMulVec (placedAnchorOutput cols B b) (placedAnchorInput rows B v)).map inc := by
    ext i j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply, Function.comp_apply, map_mul, inc, f]
    rfl
  rw [hvec] at hs
  rw [hs]
  change normalizedInverse G₀ (_ - _) = _
  have hp (M : Mat L) : normalizedInverse G₀ (M.map inc) = (normalizedInverse G M).map inc := by
    change ((↑G⁻¹ : Mat L).map inc) * M.map inc * ((G : Mat L).map inc) = _
    rw [← Matrix.map_mul, ← Matrix.map_mul]
    rfl
  change _ = (normalizedInverse G (embeddedNegativeInverse (Function.Embedding.inl.trans rows)
      (Function.Embedding.inl.trans cols) B)).map inc - (e (X - Polynomial.C α))⁻¹ •
      (normalizedInverse G (Matrix.vecMulVec (placedAnchorOutput cols B b)
        (placedAnchorInput rows B v))).map inc
  rw [← hp, ← hp]
  simp only [normalizedInverse, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  rfl

end Affine

end SkewRestorationBash
