-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalProfile.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalProfile.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsFinalProfile.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsStepProfile

/-!
# The replaced-row expansions as profile cofactors

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the passage from the two replaced-row determinants
of `rt:mixed-terminal-reader` to the first-row cofactors of the profiles of `E` and of `V`.

* `sum_adj_asc_card`: `sum_adj_asc` over an index of cardinality `I.card`.
* `source_expansion_map`: the ascending expansion of `E` at the letters `f ∘ hh` is `f (rowRep P a)`.
* `evalT`, `evalT_hh`: the specialization `h_m ↦ T_m` of `Λ`, with `T_0 = 1`.
* `outer_expansion_map`: the residual expansion over the permuted enumerations of `V` is a sign times
  `∑_y evalT (C_y) w_y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing Comparison PowerSeries

theorem sum_adj_asc_card {R : Type*} [CommRing R] (h : ℤ → R) {k m : ℕ} (hk : k = m + 1)
    (I C : Finset ℤ) (hI : I.card = k) (hC : C.card = k) (ξ ζ : Fin (m + 1) → ℤ)
    (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hIξ : I = Finset.univ.image ξ)
    (hCζ : C = Finset.univ.image ζ) (top : Fin k)
    (htop : I.orderEmbOfFin hI top = ξ 0) (a : ℤ) :
    ∑ p' : Fin k, h (a - C.orderEmbOfFin hC p') *
      adjugate (Matrix.of fun p p' : Fin k =>
        h (I.orderEmbOfFin hI p - C.orderEmbOfFin hC p')) p' top =
    ∑ j : Fin (m + 1), h (a - ζ j) * adjugate (Matrix.of fun i j : Fin (m + 1) => h (ξ i - ζ j)) j 0 := by
  subst hk
  exact sum_adj_asc h I C hI hC ξ ζ hξ hζ hIξ hCζ top htop a

/-- **The source expansion at a ring homomorphism of letters.** -/
theorem source_expansion_map {R : Type*} [CommRing R] (f : Lambda →+* R) {D : Diagram}
    (hc : (betaY D).card = (betaX D).card) (top : Fin (betaX D).card)
    (htop : (betaX D).orderEmbOfFin rfl top = (cellProfile D).2.xi 0) (a : ℤ) :
    ∑ p' : Fin (betaX D).card, f (hh (a - (betaY D).orderEmbOfFin hc p')) *
      adjugate (Matrix.of fun p p' : Fin (betaX D).card =>
        f (hh ((betaX D).orderEmbOfFin rfl p - (betaY D).orderEmbOfFin hc p'))) p' top =
    f (rowRep (cellProfile D).2 a) := by
  have hk : (betaX D).card = (cellProfile D).1 + 1 := by
    unfold betaX
    rw [card_image_of_injective _ (cellProfile D).2.xi_strictAnti.injective, card_univ,
      Fintype.card_fin]
  have := sum_adj_asc_card (fun m => f (hh m)) hk (betaX D) (betaY D) rfl hc
    (cellProfile D).2.xi (cellProfile D).2.zeta (cellProfile D).2.xi_strictAnti
    (cellProfile D).2.zeta_strictAnti rfl rfl top htop a
  rw [this, rowRep_eq_adj, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hm : (jtA (cellProfile D).2).map f = Matrix.of fun i j : Fin ((cellProfile D).1 + 1) =>
      f (hh ((cellProfile D).2.xi i - (cellProfile D).2.zeta j)) := by
    ext i j; simp [jtA, SkewGluing.jtMatrix]
  have h2 : (adjugate (jtA (cellProfile D).2)).map f = adjugate ((jtA (cellProfile D).2).map f) :=
    RingHom.map_adjugate f _
  rw [hm] at h2
  rw [map_mul]
  congr 1
  exact (congrFun (congrFun h2 j) 0).symm

section Outer

variable {K : Type*} [Field K] [CharZero K]

/-- The specialization `h_m ↦ T_m` of `Λ`, with `h_0 = 1`. -/
noncomputable def evalT (T : K⟦X⟧) : Lambda →+* K :=
  MvPolynomial.eval₂Hom (algebraMap ℚ K) fun j : ℕ+ => coeff (j : ℕ) T

theorem evalT_hh {T : K⟦X⟧} (hT : coeff 0 T = 1) (m : ℤ) : evalT T (hh m) = Tz T m := by
  unfold hh Tz hPos evalT
  by_cases h : m < 0
  · simp [h, show ¬ 0 ≤ m by omega]
  · have h0 : 0 ≤ m := by omega
    by_cases hm : 0 < m.toNat
    · simp only [h, h0, hm, if_false, if_true, dif_pos]
      exact MvPolynomial.eval₂Hom_X' (algebraMap ℚ K) (fun j : ℕ+ => coeff (j : ℕ) T)
        ⟨m.toNat, hm⟩
    · have : m.toNat = 0 := by omega
      simp [h, h0, this, hT]

theorem perm_of_injective {n : ℕ} (f g : Fin n → ℤ) (hf : Function.Injective f)
    (g_inj : Function.Injective g) (hsub : ∀ i, ∃ j, g j = f i) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, g (σ i) = f i := by
  choose σ0 hσ0 using hsub
  have hinj : Function.Injective σ0 := fun a b hab => hf (by rw [← hσ0 a, ← hσ0 b, hab])
  exact ⟨Equiv.ofBijective σ0 (Finite.injective_iff_bijective.mp hinj), hσ0⟩

/-- **The outer expansion at the specialization.**  The residual row expanded against the cofactors
of `jmat T` on the enumerations of `V` is a sign times the expansion against the first-row cofactors
of the profile. -/
theorem outer_expansion_map {n : ℕ} (P : Profile n) {M : ℕ}
    (hM : P.xi 0 = M) (xlow : Fin n → Fin M) (hx : Function.Injective xlow)
    (hxlow : ∀ x : ℤ, (∃ i, (xlow i : ℤ) = x) ↔ (x ∈ Finset.univ.image P.xi ∧ x ≠ (M : ℤ)))
    (ycol : Fin (n + 1) → Fin M) (hyi : Function.Injective ycol)
    (hycol : ∀ y : ℤ, (∃ i, (ycol i : ℤ) = y) ↔ y ∈ Finset.univ.image P.zeta) :
    ∃ s : ℤˣ, ∀ (T : K⟦X⟧) (_ : coeff 0 T = 1) (w : ℤ → K), ∑ i : Fin (n + 1), w (ycol i : ℤ) *
        adjugate (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))) i 0 =
      ((s : ℤ) : K) * ∑ j : Fin (n + 1), w (P.zeta j) * evalT T (topCof P (P.zeta j)) := by
  classical
  have hxi : Function.Injective (xiV M xlow) := by
    intro a b hab
    induction a using Fin.cases with
    | zero =>
      induction b using Fin.cases with
      | zero => rfl
      | succ b =>
        simp only [xiV, Fin.cons_zero, Fin.cons_succ] at hab
        have := (xlow b).isLt; omega
    | succ a =>
      induction b using Fin.cases with
      | zero =>
        simp only [xiV, Fin.cons_zero, Fin.cons_succ] at hab
        have := (xlow a).isLt; omega
      | succ b =>
        simp only [xiV, Fin.cons_zero, Fin.cons_succ] at hab
        exact congrArg Fin.succ (hx (Fin.ext (by exact_mod_cast hab)))
  have hsubξ : ∀ i, ∃ j, P.xi j = xiV M xlow i := by
    intro i
    induction i using Fin.cases with
    | zero => exact ⟨0, by simp [xiV, hM]⟩
    | succ i =>
      have hmem := ((hxlow (xlow i)).mp ⟨i, rfl⟩).1
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      exact ⟨j, by simpa [xiV] using hj⟩
  have hsubζ : ∀ j, ∃ i, P.zeta i = (ycol j : ℤ) := by
    intro j
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp ((hycol _).mp ⟨j, rfl⟩)
    exact ⟨i, hi⟩
  obtain ⟨σ, hσ⟩ := perm_of_injective (xiV M xlow) P.xi hxi P.xi_strictAnti.injective hsubξ
  obtain ⟨π, hπ⟩ := perm_of_injective (fun j => (ycol j : ℤ)) P.zeta
    (fun a b h => hyi (Fin.ext (by have h' := h; simp only at h'; exact_mod_cast h'))) P.zeta_strictAnti.injective hsubζ
  have hσ0 : σ 0 = 0 := by
    apply P.xi_strictAnti.injective
    rw [hσ 0]; simp [xiV, hM]
  refine ⟨Equiv.Perm.sign σ * Equiv.Perm.sign π, fun T hT w => ?_⟩
  set B : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
    Matrix.of fun i j => Tz T (P.xi i - P.zeta j) with hB
  have hA : jmat T (xiV M xlow) (fun j => (ycol j : ℤ)) = B.submatrix σ π := by
    ext i j
    simp only [jmat, hB, Matrix.of_apply, Matrix.submatrix_apply]
    rw [hσ i, hπ j]
  have hBmap : B = (jtA P).map (evalT T) := by
    ext i j
    simp [hB, jtA, SkewGluing.jtMatrix, evalT_hh hT]
  set u : Fin (n + 1) → K := fun j => w (ycol j : ℤ) with hu
  have hL : ∑ i : Fin (n + 1), w (ycol i : ℤ) *
      adjugate (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))) i 0 =
      ((jmat T (xiV M xlow) (fun j => (ycol j : ℤ))).updateRow 0 u).det := by
    rw [det_updateRow_eq_adjugate]
  rw [hL]
  have hUp : (jmat T (xiV M xlow) (fun j => (ycol j : ℤ))).updateRow 0 u =
      (B.updateRow 0 (u ∘ π.symm)).submatrix σ π := by
    ext i j
    rw [hA]
    simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, Function.comp]
    by_cases hi : i = 0
    · subst hi; simp [hσ0]
    · have : σ i ≠ 0 := fun h => hi (σ.injective (h.trans hσ0.symm))
      simp [hi, this]
  rw [hUp]
  have hd : ((B.updateRow 0 (u ∘ π.symm)).submatrix σ π).det =
      (((Equiv.Perm.sign σ * Equiv.Perm.sign π : ℤˣ) : ℤ) : K) * (B.updateRow 0 (u ∘ π.symm)).det := by
    have e : (B.updateRow 0 (u ∘ π.symm)).submatrix σ π =
        ((B.updateRow 0 (u ∘ π.symm)).submatrix id π).submatrix σ id := rfl
    rw [e, Matrix.det_permute σ, Matrix.det_permute' π]
    push_cast
    ring
  rw [hd, det_updateRow_eq_adjugate]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hBmap, ← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, topCof_zeta]
  simp only [Function.comp, hu]
  rw [← hπ (π.symm j)]
  simp

end Outer

end SkewRibbonRecognition
