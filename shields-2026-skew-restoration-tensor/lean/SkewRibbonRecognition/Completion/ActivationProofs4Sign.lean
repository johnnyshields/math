-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs4Sign.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs4Sign.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs4Sign.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs4Sort
import SkewRibbonRecognition.Completion.SourceReductionJTSigns

/-!
# The sorting sign of a block matrix with one inserted port

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` (`app:physical`),
"the common actual sorting signs": a block matrix `(h_{ρ x - κ y})` on `T ⊕ Unit` whose rows and
columns induce the same order on `T`, with a port row `ρ₀` and a port column `γ₀`, is the sorted
Jacobi-Trudi determinant of the enlarged lists up to the sign
`(-1)^{#{x : ρ x < ρ₀} + #{y : κ y < γ₀}}` (`det_portMat_eq`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {T : Type*} [Fintype T] [DecidableEq T] {R : Type*} [CommRing R]

/-- The block matrix with a port row `ρ₀` and a port column `γ₀` on `T ⊕ Unit`. -/
def portMat (h : ℤ → R) (ρ κ : T → ℤ) (ρ₀ γ₀ : ℤ) : Matrix (T ⊕ Unit) (T ⊕ Unit) R :=
  Matrix.of fun x y => h (Sum.elim ρ (fun _ => ρ₀) x - Sum.elim κ (fun _ => γ₀) y)

theorem det_portMat_eq {k : ℕ} (h : ℤ → R) (ρ κ : T → ℤ) (hρ : Function.Injective ρ)
    (hκ : Function.Injective κ) (hcard : Fintype.card T = k)
    (hiff : ∀ x y, ρ x < ρ y ↔ κ x < κ y) (ρ₀ γ₀ : ℤ) (hρ₀ : ρ₀ ∉ Finset.univ.image ρ)
    (hγ₀ : γ₀ ∉ Finset.univ.image κ) :
    ∃ (hX : (insert ρ₀ (Finset.univ.image ρ)).card = k + 1)
      (hY : (insert γ₀ (Finset.univ.image κ)).card = k + 1),
      (portMat h ρ κ ρ₀ γ₀).det = (-1) ^ ((Finset.univ.filter fun x => ρ x < ρ₀).card +
        (Finset.univ.filter fun y => κ y < γ₀).card) *
        jtDetK h (k + 1) (insert ρ₀ (Finset.univ.image ρ)) (insert γ₀ (Finset.univ.image κ)) hX hY := by
  obtain ⟨e, hI, hC, he⟩ := exists_common_equiv ρ κ hρ hκ hcard hiff
  have hX : (insert ρ₀ (Finset.univ.image ρ)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hρ₀, hI]
  have hY : (insert γ₀ (Finset.univ.image κ)).card = k + 1 := by
    rw [Finset.card_insert_of_notMem hγ₀, hC]
  refine ⟨hX, hY, ?_⟩
  obtain ⟨p, q, hp1, hq1, -, -, hdet⟩ := det_jtBorder h hI hC hX hY
  have hsub : portMat h ρ κ ρ₀ γ₀ =
      (jtBorder h (Finset.univ.image ρ) (Finset.univ.image κ) hI hC ρ₀ γ₀).submatrix
        (Equiv.sumCongr e (Equiv.refl Unit)) (Equiv.sumCongr e (Equiv.refl Unit)) := by
    ext (x | x) (y | y)
    · simp [portMat, jtBorder, (he x).1, (he y).2]
    · simp [portMat, jtBorder, (he x).1]
    · simp [portMat, jtBorder, (he y).2]
    · simp [portMat, jtBorder]
  rw [hsub, det_submatrix_equiv_self, hdet]
  have hpc := pos_eq_card_lt hI hX p hp1
  have hqc := pos_eq_card_lt hC hY q hq1
  have c1 : ((Finset.univ.image ρ).filter (· < ρ₀)).card =
      (Finset.univ.filter fun x => ρ x < ρ₀).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hρ]
  have c2 : ((Finset.univ.image κ).filter (· < γ₀)).card =
      (Finset.univ.filter fun y => κ y < γ₀).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hκ]
  rw [hpc, hqc, c1, c2]

/-- A strictly decreasing sorting is the ascending sorting reversed on both sides. -/
theorem det_desc {N : ℕ} (h : ℤ → R) (ξ ζ : Fin N → ℤ) (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) :
    ∃ (hX : (Finset.univ.image ξ).card = N) (hY : (Finset.univ.image ζ).card = N),
      (Matrix.of fun i j => h (ξ i - ζ j)).det =
        jtDetK h N (Finset.univ.image ξ) (Finset.univ.image ζ) hX hY := by
  have hX : (Finset.univ.image ξ).card = N := by
    rw [Finset.card_image_of_injective _ hξ.injective]; simp
  have hY : (Finset.univ.image ζ).card = N := by
    rw [Finset.card_image_of_injective _ hζ.injective]; simp
  refine ⟨hX, hY, ?_⟩
  have e1 : (Finset.univ.image ξ).orderEmbOfFin hX = fun i => ξ (Fin.rev i) := by
    symm
    refine Finset.orderEmbOfFin_unique hX (fun i => ?_) ?_
    · simp
    · exact fun i j hij => hξ (Fin.rev_lt_rev.mpr hij)
  have e2 : (Finset.univ.image ζ).orderEmbOfFin hY = fun i => ζ (Fin.rev i) := by
    symm
    refine Finset.orderEmbOfFin_unique hY (fun i => ?_) ?_
    · simp
    · exact fun i j hij => hζ (Fin.rev_lt_rev.mpr hij)
  unfold jtDetK
  rw [← Matrix.det_submatrix_equiv_self Fin.revPerm (Matrix.of fun i j => h (ξ i - ζ j))]
  congr 1
  ext i j
  simp [e1, e2]

theorem jtDetK_congr (h : ℤ → R) {k : ℕ} {I I' C C' : Finset ℤ} (a : I.card = k)
    (b : C.card = k) (a' : I'.card = k) (b' : C'.card = k) (hI : I = I') (hC : C = C') :
    jtDetK h k I C a b = jtDetK h k I' C' a' b' := by
  subst hI hC; rfl

/-- **The sorting sign.**  A sorted determinant is the port matrix up to the sign
`(-1)^{#{x : ρ x < ρ₀} + #{y : κ y < γ₀}}`. -/
theorem det_sorted_eq_portMat {N : ℕ} (h : ℤ → R) (ρ κ : T → ℤ) (hρ : Function.Injective ρ)
    (hκ : Function.Injective κ) (hiff : ∀ x y, ρ x < ρ y ↔ κ x < κ y) (ρ₀ γ₀ : ℤ)
    (hρ₀ : ρ₀ ∉ Finset.univ.image ρ) (hγ₀ : γ₀ ∉ Finset.univ.image κ)
    (ξ ζ : Fin N → ℤ) (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (er ec : T ⊕ Unit ≃ Fin N)
    (hr : ∀ x, ξ (er x) = Sum.elim ρ (fun _ => ρ₀) x)
    (hc : ∀ y, ζ (ec y) = Sum.elim κ (fun _ => γ₀) y) :
    (Matrix.of fun i j => h (ξ i - ζ j)).det =
      (-1) ^ ((Finset.univ.filter fun x => ρ x < ρ₀).card +
        (Finset.univ.filter fun y => κ y < γ₀).card) * (portMat h ρ κ ρ₀ γ₀).det := by
  have hN : N = Fintype.card T + 1 := by
    have := Fintype.card_congr er
    simpa using this.symm
  subst hN
  obtain ⟨hX, hY, hd1⟩ := det_desc h ξ ζ hξ hζ
  obtain ⟨hX', hY', hd2⟩ := det_portMat_eq h ρ κ hρ hκ rfl hiff ρ₀ γ₀ hρ₀ hγ₀
  have hXe : Finset.univ.image ξ = insert ρ₀ (Finset.univ.image ρ) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := er.surjective i
      rcases x with x | x
      · exact Or.inr ⟨x, by simpa using (hr (Sum.inl x)).symm⟩
      · exact Or.inl (by simpa using (hr (Sum.inr x)))
    · rintro (rfl | ⟨x, rfl⟩)
      · exact ⟨er (Sum.inr ()), by simpa using hr (Sum.inr ())⟩
      · exact ⟨er (Sum.inl x), by simpa using hr (Sum.inl x)⟩
  have hYe : Finset.univ.image ζ = insert γ₀ (Finset.univ.image κ) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨x, rfl⟩ := ec.surjective i
      rcases x with x | x
      · exact Or.inr ⟨x, by simpa using (hc (Sum.inl x)).symm⟩
      · exact Or.inl (by simpa using (hc (Sum.inr x)))
    · rintro (rfl | ⟨x, rfl⟩)
      · exact ⟨ec (Sum.inr ()), by simpa using hc (Sum.inr ())⟩
      · exact ⟨ec (Sum.inl x), by simpa using hc (Sum.inl x)⟩
  rw [hd1, jtDetK_congr h hX hY hX' hY' hXe hYe]
  rw [hd2, ← mul_assoc, ← mul_pow]
  simp

end SkewRibbonRecognition
