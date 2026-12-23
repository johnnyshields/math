-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinBlockDer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinBlockDer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinBlockDer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinBlockSolve
import SkewRibbonRecognition.Completion.OrdPinLowCoframe

/-!
# The low right-coframe coordinates are killed by a derivation that kills the low letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: if the proper block of a
profile has as many rows `≤ v` as columns `≤ v`, and a derivation `D` kills the letters `hk m` for
`m ≤ v`, it kills `cofaceGK hk Q j` at every column `≤ v`.  The low columns of `T⁻¹ b` solve the
low block system, whose entries are letters `≤ v`.

* `cofaceGK_der_zero_low`, `gfullK_der_zero_low`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Matrix

variable {K : Type*} [Field K] [Algebra ℚ K] (D : Derivation ℚ K K)

theorem cofaceGK_der_zero_low {m : ℕ} (hk : ℤ → K) (hneg : ∀ k < 0, hk k = 0) (v : ℤ)
    (hlow : ∀ k : ℤ, k ≤ v → D (hk k) = 0) (Q : Profile m)
    (hdet : (jtK hk (properRows Q) (properCols Q)).det ≠ 0)
    (hcard : (Finset.univ.filter fun i : Fin m => properRows Q i ≤ v).card =
      (Finset.univ.filter fun j : Fin m => properCols Q j ≤ v).card)
    (j : Fin m) (hj : properCols Q j ≤ v) :
    D (cofaceGK hk Q j) = 0 := by
  classical
  set R := Finset.univ.filter fun i : Fin m => properRows Q i ≤ v with hR
  set C := Finset.univ.filter fun j : Fin m => properCols Q j ≤ v with hC
  set T := jtK hk (properRows Q) (properCols Q) with hT
  have hz : ∀ i ∈ R, ∀ j', j' ∉ C → T i j' = 0 := by
    intro i hi j' hj'
    simp only [hR, hC, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hi hj'
    simp only [hT, jtK, Matrix.of_apply]
    exact hneg _ (by omega)
  set g : Fin m → K := T⁻¹ *ᵥ fun i => hk (properRows Q i) with hg
  have hTg : T *ᵥ g = fun i => hk (properRows Q i) := by
    rw [hg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet),
      Matrix.one_mulVec]
  set eR : Fin C.card ≃ R := (R.equivFin.trans (finCongr hcard)).symm with heR
  set eC : Fin C.card ≃ C := C.equivFin.symm with heC
  set M : Matrix (Fin C.card) (Fin C.card) K := Matrix.of fun a b => T (eR a : Fin m) (eC b : Fin m)
    with hM
  have hdetM : M.det ≠ 0 := block_det_ne_zero T hdet R C hcard hz
  set x : Fin C.card → K := fun b => g (eC b : Fin m) with hx
  set bl : Fin C.card → K := fun a => hk (properRows Q (eR a : Fin m)) with hbl
  have hMx : M *ᵥ x = bl := by
    funext a
    have hi : (eR a : Fin m) ∈ R := (eR a).2
    have e := block_rowsum T C (eR a : Fin m) (hz _ hi) g
    rw [hTg] at e
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply, hx, hbl]
    exact e.symm
  have hxM : x = M⁻¹ *ᵥ bl := by
    rw [← hMx, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdetM),
      Matrix.one_mulVec]
  -- entries of `M` and `bl` lie in the kernel subfield
  let F := kerSubfield D
  have hMF : ∀ a b, M a b ∈ F := by
    intro a b
    have hi : (eR a : Fin m) ∈ R := (eR a).2
    have hjC : (eC b : Fin m) ∈ C := (eC b).2
    simp only [hR, hC, Finset.mem_filter, Finset.mem_univ, true_and] at hi hjC
    show D (M a b) = 0
    have e : M a b = hk (properRows Q (eR a : Fin m) - properCols Q (eC b : Fin m)) := rfl
    rw [e]
    apply hlow
    have hz0 : 0 ≤ properCols Q (eC b : Fin m) := by
      have := Q.zeta_strictAnti.antitone (Fin.le_last (Fin.castSucc (eC b : Fin m)))
      rw [Q.zeta_last] at this
      exact this
    omega
  have hblF : ∀ a, bl a ∈ F := by
    intro a
    have hi : (eR a : Fin m) ∈ R := (eR a).2
    simp only [hR, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact hlow _ hi
  -- the solution lies in the subfield
  let M' : Matrix (Fin C.card) (Fin C.card) F := Matrix.of fun a b => ⟨M a b, hMF a b⟩
  let bl' : Fin C.card → F := fun a => ⟨bl a, hblF a⟩
  have hMmap : M'.map F.subtype = M := by ext a b; rfl
  have hdetM' : M'.det ≠ 0 := by
    intro h0
    apply hdetM
    rw [← hMmap, show M'.map F.subtype = F.subtype.mapMatrix M' from rfl, ← RingHom.map_det, h0,
      map_zero]
  have hbl : (fun a => F.subtype (bl' a)) = bl := rfl
  have hxF : ∀ b, x b = F.subtype ((M'⁻¹ *ᵥ bl') b) := by
    intro b
    rw [inv_mulVec_field_map F.subtype M' bl' b, hMmap, hbl, ← hxM]
  have hjC : j ∈ C := by simp [hC, hj]
  have hxj : g j = x (eC.symm ⟨j, hjC⟩) := by simp [hx]
  have hDg : D (g j) = 0 := by
    rw [hxj, hxF]
    exact ((M'⁻¹ *ᵥ bl') _).2
  have hcg : cofaceGK hk Q j = -(g j) := rfl
  rw [hcg, map_neg, hDg, neg_zero]

theorem gfullK_der_zero_low {m : ℕ} (hk : ℤ → K) (hneg : ∀ k < 0, hk k = 0) (v : ℤ)
    (hlow : ∀ k : ℤ, k ≤ v → D (hk k) = 0) (Q : Profile m)
    (hdet : (jtK hk (properRows Q) (properCols Q)).det ≠ 0)
    (hcard : (Finset.univ.filter fun i : Fin m => properRows Q i ≤ v).card =
      (Finset.univ.filter fun j : Fin m => properCols Q j ≤ v).card)
    (y : ℤ) (hy : y ≤ v) : D (gfullK hk Q y) = 0 := by
  classical
  unfold gfullK
  by_cases h0 : y = 0
  · simp [h0, Derivation.map_one_eq_zero]
  · by_cases h : ∃ j : Fin m, Q.zeta j.castSucc = y
    · simp only [h0, h, if_false, dif_pos]
      exact cofaceGK_der_zero_low D hk hneg v hlow Q hdet hcard _ (by
        have := h.choose_spec; show Q.zeta _ ≤ v; omega)
    · simp [h0, h]

end SkewRibbonRecognition
