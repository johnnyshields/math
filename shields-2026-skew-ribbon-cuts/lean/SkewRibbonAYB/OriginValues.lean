/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/OriginValues.lean (reused unchanged; supplies the common inner factor, the canonical lists and the classification)
import SkewRibbonAYB.MatrixRibbon
import SkewRibbonAYB.PrivatePeriodDefs

/-!
# The proper inverse and its reflections at the origin

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The constant and linear equations" (the values at the origin of the proper generators).

At the origin `h_0 = 1`, `h_j = 0` for `0 < j < N`, the block `K` is the identity, so
`P_U = -diag(1_{C_U})`, `R_U = e_0` and `Q_U = P_U` (`Pmat_origin`, `Rvec_origin`,
`Qmat_origin`).  Evaluation at the origin is a ring homomorphism `Λ_ℤ → ℤ`; the objects of
`eq:proper` commute with a ring homomorphism (`map_Qmat`, `map_Rvec`, …), which transports the
origin values to the matrices over `Λ_ℤ`.  `cutBit` is the indicator of the cuts of a cut list;
`cutBit_ofFinset`, `cutBit_rev_ofFinset` identify it with `cutInd` on `ℤ/N`, and `Phi_eq_sliceL`
identifies the five-term integer expression for the entry of `2 ∂_t` at the origin (`ddM_X_apply`
in `Origin`) with `L_f(t, i)`, the slice of `eq:linear-slice`.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset SkewRibbonCoarsenings

section Origin

variable {K : Type*} [CommRing K] {N : ℕ} {h : ℕ → K}

open Classical in
/-- The diagonal indicator matrix `diag(1_{C_U})` of the cuts of `U`. -/
noncomputable def cutDiag (K : Type*) [CommRing K] {N : ℕ} (U : CutList N) : Mat N K :=
  Matrix.diagonal fun i : Fin (N + 1) => if i ∈ Set.range U.pos then (1 : K) else 0

/-- At the origin `K = 1`. -/
theorem Kmat_origin (h0 : h 0 = 1) (hz : ∀ j, 0 < j → j < N → h j = 0) (U : CutList N) :
    Kmat h U = 1 := by
  ext a b
  rw [Kmat_apply, Matrix.one_apply]
  by_cases hab : a = b
  · subst hab
    have : (⟨(U.pos a : ℕ) - U.pos a, by omega⟩ : Fin (N + 1)) = 0 := by ext; simp
    simp only [le_refl, ite_true, this]
    rw [hVec_zero h (lt_of_le_of_lt (Nat.zero_le _) (U.pos_lt a)), h0]
  · simp only [hab, ite_false]
    split_ifs with hle
    · have hne : (U.pos a : ℕ) ≠ U.pos b := fun h' => hab (U.strictMono.injective (Fin.ext h'))
      have hlt := U.pos_lt a
      have hlt' : (U.pos a : ℕ) - U.pos b < N := by omega
      have hpos : 0 < (U.pos a : ℕ) - U.pos b := by omega
      rw [hVec_pos_apply h (j := ⟨(U.pos a : ℕ) - U.pos b, by omega⟩) hlt']
      exact hz _ hpos hlt'
    · rfl

theorem Kinv_origin (h0 : h 0 = 1) (hz : ∀ j, 0 < j → j < N → h j = 0) (U : CutList N) :
    Kinv h U = 1 := by
  unfold Kinv
  rw [Kmat_origin h0 hz, inv_one]

/-- At the origin of the proper generators, `P_U = -diag(1_{C_U})`. -/
theorem Pmat_origin (h0 : h 0 = 1) (hz : ∀ j, 0 < j → j < N → h j = 0) (U : CutList N) :
    Pmat h U = -cutDiag K U := by
  classical
  ext i j
  unfold Pmat
  rw [properInverse_apply, Kinv_origin h0 hz]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, cutDiag, Matrix.neg_apply,
    Matrix.diagonal_apply, neg_inj, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, U.emb_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ Set.range U.pos
    · obtain ⟨a, rfl⟩ := hi
      simp [U.strictMono.injective.eq_iff]
    · rw [ite_eq_left rfl, ite_eq_right hi]
      apply Finset.sum_eq_zero; intro a _
      have : U.pos a ≠ i := fun h' => hi ⟨a, h'⟩
      simp [this]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero; intro a _
    by_cases h1 : U.pos a = i
    · have : U.pos a ≠ j := fun h' => hij (h1.symm.trans h')
      simp [this]
    · simp [h1]

/-- `P_U h = 0` at the origin. -/
theorem Pmat_mulVec_hVec_origin (h0 : h 0 = 1) (hz : ∀ j, 0 < j → j < N → h j = 0)
    (U : CutList N) : Pmat h U *ᵥ hVec h = 0 := by
  classical
  rw [Pmat_origin h0 hz, Matrix.neg_mulVec]
  ext i
  simp only [cutDiag, Matrix.mulVec_diagonal, Pi.neg_apply, Pi.zero_apply, neg_eq_zero]
  by_cases hi : i ∈ Set.range U.pos
  · obtain ⟨a, rfl⟩ := hi
    have h1 := U.pos_pos a
    have h2 := U.pos_lt a
    simp only [hVec, ite_eq_left h2]
    rw [hz _ h1 h2]; simp
  · simp [hi]

/-- At the origin of the proper generators, `R_U = 1`. -/
theorem Rvec_origin (h0 : h 0 = 1) (hz : ∀ j, 0 < j → j < N → h j = 0) (U : CutList N) :
    Rvec h U = unitVec 0 := by
  unfold Rvec
  rw [Pmat_mulVec_hVec_origin h0 hz, add_zero]

theorem recipVec_unitVec_zero : recipVec (unitVec 0 : Fin (N + 1) → K) = unitVec 0 := by
  have hu : (unitVec 0 : Fin (N + 1) → K) 0 = 1 := by simp [unitVec]
  have := serMul_recipVec hu
  rwa [serMul_unitVec_zero_left] at this

/-- At the origin of the proper generators, `Q_U = -diag(1_{C_U})`. -/
theorem Qmat_origin (h0 : h 0 = 1) (hz : ∀ j, 0 < j → j < N → h j = 0) (U : CutList N) :
    Qmat h U = -cutDiag K U := by
  unfold Qmat
  rw [Rvec_origin h0 hz, recipVec_unitVec_zero, mulMat_unitVec_zero, Matrix.one_mul,
    Matrix.mul_one, Pmat_origin h0 hz]

end Origin

section Natural

variable {K K' : Type*} [CommRing K] [CommRing K'] (f : K →+* K') {N : ℕ}

theorem map_mulMat (v : Fin (N + 1) → K) : (mulMat v : Mat N K).map f = mulMat (f ∘ v) := by
  ext i j
  simp only [Matrix.map_apply, mulMat_apply]
  split_ifs <;> simp

theorem map_unitVec (t : Fin (N + 1)) : f ∘ (unitVec t : Fin (N + 1) → K) = unitVec t := by
  funext i
  simp only [Function.comp, unitVec, Pi.single_apply]
  split_ifs <;> simp

theorem comp_add {ι : Type*} (u v : ι → K) : f ∘ (u + v) = f ∘ u + f ∘ v := by
  funext i; simp

theorem map_mulVec {m n : Type*} [Fintype n] (A : Matrix m n K) (v : n → K) :
    f ∘ (A *ᵥ v) = A.map f *ᵥ (f ∘ v) := by
  funext i; exact f.map_mulVec A v i

theorem map_serMul (u v : Fin (N + 1) → K) :
    f ∘ serMul u v = serMul (f ∘ u) (f ∘ v) := by
  unfold serMul; rw [map_mulVec, map_mulMat]

theorem map_hVec (h : ℕ → K) : f ∘ (hVec h : Fin (N + 1) → K) = hVec (f ∘ h) := by
  funext i
  simp only [Function.comp, hVec]
  split_ifs <;> simp

theorem map_hMat (h : ℕ → K) : (hMat h : Mat N K).map f = hMat (f ∘ h) := by
  unfold hMat; rw [map_mulMat, map_hVec]

theorem map_Kmat (h : ℕ → K) (U : CutList N) : (Kmat h U).map f = Kmat (f ∘ h) U := by
  ext a b
  simp only [Kmat, Matrix.map_apply, Matrix.submatrix_apply]
  exact congrFun (congrFun (map_hMat f h) _) _

theorem map_Kinv {h : ℕ → K} (h0 : h 0 = 1) (U : CutList N) :
    (Kinv h U).map f = Kinv (f ∘ h) U := by
  have hmul : Kmat (f ∘ h) U * (Kinv h U).map f = 1 := by
    rw [← map_Kmat, ← Matrix.map_mul, Kmat_mul_Kinv h h0, Matrix.map_one f (map_zero f) (map_one f)]
  exact (Matrix.inv_eq_right_inv hmul).symm

theorem map_properInverse {ι I : Type*} [DecidableEq ι] [Fintype I] (e : I ↪ ι) (B : Matrix I I K) :
    (properInverse e B).map f = properInverse e (B.map f) := by
  ext i j
  rw [Matrix.map_apply, properInverse_apply, properInverse_apply]
  simp [map_neg, map_sum, apply_ite f, Matrix.map_apply]

theorem map_Pmat {h : ℕ → K} (h0 : h 0 = 1) (U : CutList N) :
    (Pmat h U).map f = Pmat (f ∘ h) U := by
  unfold Pmat
  rw [map_properInverse, map_Kinv f h0]

theorem map_Rvec {h : ℕ → K} (h0 : h 0 = 1) (U : CutList N) :
    f ∘ Rvec h U = Rvec (f ∘ h) U := by
  unfold Rvec
  rw [comp_add, map_unitVec, map_mulVec, map_Pmat f h0, map_hVec]

theorem map_recipVec {u : Fin (N + 1) → K} (hu : u 0 = 1) :
    f ∘ recipVec u = recipVec (f ∘ u) := by
  have hu' : (f ∘ u) 0 = 1 := by simp [hu]
  apply serMul_cancel_left hu'
  rw [← map_serMul, serMul_recipVec hu, serMul_recipVec hu', map_unitVec]

theorem map_Qmat {h : ℕ → K} (h0 : h 0 = 1) (U : CutList N) :
    (Qmat h U).map f = Qmat (f ∘ h) U := by
  unfold Qmat
  rw [Matrix.map_mul, Matrix.map_mul, map_mulMat, map_mulMat, map_recipVec f (Rvec_zero h U),
    map_Pmat f h0, map_Rvec f h0]

end Natural

section CutBits

variable {N : ℕ}

open Classical in
/-- `1_{C_U}`: whether `r` is a cut of `U`. -/
noncomputable def cutBit (U : CutList N) (r : Fin (N + 1)) : ℤ :=
  if r ∈ Set.range U.pos then 1 else 0

theorem cutDiag_eq (U : CutList N) : cutDiag ℤ U = Matrix.diagonal (cutBit U) := rfl

theorem rev_val (j : Fin (N + 1)) : (j.rev : ℕ) = N - j := by
  rw [Fin.val_rev]; omega

theorem rev_val_eq {i j : Fin (N + 1)} : i.rev = j ↔ (i : ℕ) + j = N := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

end CutBits

section Bits

variable {N : ℕ}

theorem mem_range_pos_ofFinset {S : Finset ℕ} (hS : IsCutSet N S) (r : Fin (N + 1)) :
    r ∈ Set.range (CutList.ofFinset N S hS).pos ↔ (r : ℕ) ∈ S := by
  constructor
  · rintro ⟨a, rfl⟩
    exact CutList.mem_ofFinset hS a
  · intro hr
    have h1 : (r : ℕ) ∈ Set.range (S.orderEmbOfFin rfl) := by
      rw [Finset.range_orderEmbOfFin]; exact hr
    obtain ⟨a, ha⟩ := h1
    exact ⟨a, Fin.ext ha⟩

theorem mem_range_rev_pos (U : CutList N) (r : Fin (N + 1)) :
    r ∈ Set.range U.rev.pos ↔ r.rev ∈ Set.range U.pos := by
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a.rev, by simp⟩
  · rintro ⟨b, hb⟩
    refine ⟨b.rev, ?_⟩
    rw [CutList.rev_pos, Fin.rev_rev, hb, Fin.rev_rev]

theorem cutBit_ofFinset {S : Finset ℕ} (hS : IsCutSet N S) (r : Fin (N + 1)) :
    cutBit (CutList.ofFinset N S hS) r = cutInd N S ((r : ℕ) : ZMod N) := by
  unfold cutBit
  by_cases hr : (r : ℕ) < N
  · rw [cutInd_natCast hr]
    by_cases h : (r : ℕ) ∈ S
    · rw [ite_eq_left ((mem_range_pos_ofFinset hS r).mpr h), ite_eq_left h]
    · rw [ite_eq_right (fun h' => h ((mem_range_pos_ofFinset hS r).mp h')), ite_eq_right h]
  · have hrN : (r : ℕ) = N := by have := r.isLt; omega
    have hnot : (r : ℕ) ∉ S := fun h => by have := Finset.mem_Ioo.mp (hS h); omega
    rw [hrN, ZMod.natCast_self, cutInd_zero hS]
    rw [ite_eq_right (fun h' => hnot ((mem_range_pos_ofFinset hS r).mp h'))]

theorem cutBit_rev_ofFinset {S : Finset ℕ} (hS : IsCutSet N S) (r : Fin (N + 1)) :
    cutBit (CutList.ofFinset N S hS).rev r = cutInd N S (-((r : ℕ) : ZMod N)) := by
  unfold cutBit
  rw [if_congr (mem_range_rev_pos _ r) rfl rfl]
  have hrev := rev_val r
  by_cases hr : (r : ℕ) < N
  · rw [cutInd_neg_natCast hS hr]
    by_cases h : N - (r : ℕ) ∈ S
    · rw [ite_eq_left ((mem_range_pos_ofFinset hS r.rev).mpr (by rw [hrev]; exact h)),
        ite_eq_left h]
    · rw [ite_eq_right
        (fun h' => h (by rw [← hrev]; exact (mem_range_pos_ofFinset hS r.rev).mp h')),
        ite_eq_right h]
  · have hrN : (r : ℕ) = N := by have := r.isLt; omega
    have hnot : (r.rev : ℕ) ∉ S := fun h => by
      have := Finset.mem_Ioo.mp (hS h); omega
    rw [hrN, ZMod.natCast_self, neg_zero, cutInd_zero hS]
    rw [ite_eq_right (fun h' => hnot ((mem_range_pos_ofFinset hS r.rev).mp h'))]

/-- An identity of integers behind `eq:linear-slice`.  For `c, g : ZMod N → ℤ` with `c 0 = g 0 = 0`
and `c x + c (-x) = g x + g (-x)`, let `F, Fr, G : ℕ → ℤ` be the sequences `c n`, `c (-n)`, `g n`.
For `t ≤ i ≤ N` the five-term expression in `F, Fr, G` that `ddM_X_apply` gives for the entry of
`2 ∂_t (D H_W⁻¹)` at the origin equals `sliceL (vBit c) (c - g) t i`, that is `L_f(t, i)` for
`f = c - g`. -/
theorem Phi_eq_sliceL (c g : ZMod N → ℤ) (hc0 : c 0 = 0) (hg0 : g 0 = 0)
    (htau : ∀ x, c x + c (-x) = g x + g (-x))
    (F Fr G : ℕ → ℤ) (hF : ∀ n : ℕ, F n = c (n : ZMod N))
    (hFr : ∀ n : ℕ, Fr n = c (-(n : ZMod N))) (hG : ∀ n : ℕ, G n = g (n : ZMod N))
    {t i : ℕ} (ht : t < N) (hti : t ≤ i) (hiN : i ≤ N) :
    (-(F i + Fr i)) * (F (i - t) - G (i - t)) + (F i - G i) * (-(F (i - t) + Fr (i - t))) +
        (F t - G t) * ((-(F i + Fr i)) - (-(F (i - t) + Fr (i - t)))) +
        (-(F t + Fr t)) * ((F i - G i) - (F (i - t) - G (i - t))) +
        2 * (F t + Fr t) * (F i - G i) =
      sliceL (vBit c) (fun x => c x - g x) t i := by
  unfold sliceL
  by_cases h : t < i ∧ i < N
  · rw [ite_eq_left h]
    simp only [hF, hFr, hG, vBit]
    ring
  · rw [ite_eq_right h]
    rcases (show i = t ∨ i = N by omega) with rfl | hiN'
    · simp only [Nat.sub_self, Nat.cast_zero, hF, hFr, hG, neg_zero, hc0, hg0]
      ring
    · subst hiN'
      have hs : ((i - t : ℕ) : ZMod i) = -(t : ZMod i) := by
        rw [Nat.cast_sub ht.le, ZMod.natCast_self]; ring
      have h2 := htau (t : ZMod i)
      simp only [hF, hFr, hG, ZMod.natCast_self, neg_zero, hc0, hg0, hs, neg_neg]
      linear_combination (c (t : ZMod i) + c (-(t : ZMod i))) * h2

end Bits

end SkewRibbonAYB
