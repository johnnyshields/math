/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-ayb/lean/SkewRibbonAYB/MatrixRibbon.lean (ribbon Schur function as the bordered determinant and the product of boundary series, reused unchanged)
import SkewRibbonAYB.MatrixBorder
import SkewRibbonCoarsenings.RibbonExpansion
import SkewRibbonAYB.Cuts

/-!
# The bordered determinant is the ribbon Schur function

Formalizes `shields-2026-skew-ribbon-ayb.tex`, section `sec:two-readings`, subsection
"The proper inverse at the fixed unit" (the display after `eq:proper`, `eq:product`).

A cut set `S` of weight `N` gives the cut list `CutList.ofFinset` (the increasing enumeration of
`S`).  Over `Λ_ℤ` with `h_j = hgen j` (`hgen 0 = 1`), the Jacobi–Trudi determinant `ribbon N S`
of the sibling development is `(-1)^{|S|} χ_U` (`ribbon_eq_chi`): moving column zero of the
full Jacobi–Trudi matrix past the proper columns (`finRotate`, sign `(-1)^{|S|}`) gives the
bordered matrix with blocks `K, u; v, h_N`, whose determinant is `h_N - v K⁻¹ u` by
`Matrix.det_fromBlocks₁₁` since `det K = 1`.

For equal ribbon Schur functions the bordered determinants agree (`chi_eq_of_ribbon_eq`), and
`eq:border-gradient`, `eq:terminal` then give equal products `W = R L` modulo `z^{N+1}`
(`product_eq`, `eq:product`).  The derivation is `pderiv` in the polynomial ring `Λ_ℤ`, so no
fractions are needed anywhere: `K⁻¹` has polynomial entries.  Sorry-free.
-/

open scoped Matrix

namespace SkewRibbonAYB

open Matrix Finset SkewRibbonCoarsenings

section OfFinset

/-- The cut list of a cut set: its elements in increasing order. -/
noncomputable def CutList.ofFinset (N : ℕ) (S : Finset ℕ) (hS : IsCutSet N S) : CutList N where
  size := S.card
  pos a := ⟨S.orderEmbOfFin rfl a, by
    have := Finset.mem_Ioo.mp (hS (S.orderEmbOfFin_mem rfl a)); omega⟩
  strictMono := fun a b hab => Fin.mk_lt_mk.mpr ((S.orderEmbOfFin rfl).strictMono hab)
  pos_pos := fun a => by
    have := Finset.mem_Ioo.mp (hS (S.orderEmbOfFin_mem rfl a)); simpa using this.1
  pos_lt := fun a => by
    have := Finset.mem_Ioo.mp (hS (S.orderEmbOfFin_mem rfl a)); simpa using this.2

variable {N : ℕ} {S : Finset ℕ}

theorem CutList.mem_ofFinset (hS : IsCutSet N S) (a : Fin S.card) :
    (((CutList.ofFinset N S hS).pos a : Fin (N + 1)) : ℕ) ∈ S := S.orderEmbOfFin_mem rfl a

theorem CutList.ofFinset_pos_eq_pSum (hS : IsCutSet N S) (a : Fin S.card) :
    (((CutList.ofFinset N S hS).pos a : Fin (N + 1)) : ℕ) = pSum (cutsParts N S) (a + 1) := by
  obtain ⟨hβ, hsum, hcuts⟩ := cutsParts_spec hS
  have hlen : (cutsParts N S).length = S.card + 1 := by
    rcases (cutsParts N S).eq_nil_or_concat with h | ⟨l, b, h⟩
    · have h0 : S.card = 0 := by
        have : partsCuts (cutsParts N S) = ∅ := by rw [h]; rfl
        rw [hcuts] at this; rw [this]; rfl
      exact absurd a.isLt (by omega)
    · have := card_partsCuts (cutsParts N S) hβ (by rw [h]; simp)
      rw [hcuts] at this; omega
  have hmem : ∀ x : Fin S.card, pSum (cutsParts N S) (x + 1) ∈ S := by
    intro x
    have h1 : pSum (cutsParts N S) (x + 1) ∈ partsCuts (cutsParts N S) :=
      (mem_partsCuts_iff _ _).mpr ⟨x + 1, by omega, by have := x.isLt; omega, rfl⟩
    rwa [hcuts] at h1
  have hmono : StrictMono (fun x : Fin S.card => pSum (cutsParts N S) (x + 1)) := by
    intro x y hxy
    have h := pSum_add_le (cutsParts N S) hβ (i := x + 1) (j := y + 1) (by omega)
      (by have := y.isLt; omega)
    have : (x : ℕ) < y := hxy
    change pSum _ (x + 1) < pSum _ (y + 1)
    omega
  have := Finset.orderEmbOfFin_unique (s := S) (k := S.card) rfl hmem hmono
  exact (congrFun this a).symm

theorem cutsParts_length (hn : 0 < N) (hS : IsCutSet N S) :
    (cutsParts N S).length = S.card + 1 := by
  obtain ⟨hβ, hsum, hcuts⟩ := cutsParts_spec hS
  have hne : cutsParts N S ≠ [] := by
    intro h; rw [h] at hsum; simp at hsum; omega
  have := card_partsCuts (cutsParts N S) hβ hne
  rw [hcuts] at this; omega

end OfFinset

section Bordered

variable {K : Type*} [CommRing K] {N : ℕ}

/-- The Hessenberg matrix `[h_{Q_u - Q_{v+1}}]` with `h_j = 0` for `j < 0`, for a decreasing
sequence `Q` of row ends. -/
def hessMat (h : ℕ → K) (Q : ℕ → ℕ) (m : ℕ) : Matrix (Fin m) (Fin m) K :=
  Matrix.of fun u v : Fin m => if Q (v + 1) ≤ Q u then h (Q u - Q (v + 1)) else 0

theorem det_bordered (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) :
    (Matrix.fromBlocks (Kmat h U)ᵀ (Matrix.of fun (a : Fin U.size) (_ : Fin 1) => vRow h U a)
      (Matrix.of fun (_ : Fin 1) (b : Fin U.size) => uCol h U b)
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => h N)).det = chi h U := by
  have hK : IsUnit (Kmat h U)ᵀ.det := by
    rw [Matrix.det_transpose]; exact isUnit_det_Kmat h h0 U
  let : Invertible (Kmat h U)ᵀ := Matrix.invertibleOfIsUnitDet _ hK
  rw [Matrix.det_fromBlocks₁₁, Matrix.det_transpose, det_Kmat h h0, one_mul,
    Matrix.invOf_eq_nonsing_inv, Matrix.det_unique]
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, Fin.default_eq_zero]
  unfold chi Kinv
  rw [← Matrix.transpose_nonsing_inv]
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `eq:proper`, the display after it: moving column zero of the full Jacobi–Trudi matrix past
the proper columns gives the bordered matrix with blocks `K, u; v, h_N`, whose determinant is
`h_N - v K⁻¹ u` since `det K = 1`; the sign is `(-1)^{|I|}`.  The matrix built here is the
transpose of that one (blocks `Kᵀ, v; u, h_N`), which has the same determinant. -/
theorem det_hessMat_eq_chi (h : ℕ → K) (h0 : h 0 = 1) (U : CutList N) (Q : ℕ → ℕ)
    (hQ0 : Q 0 = N) (hQk : Q (U.size + 1) = 0) (hQa : ∀ a : Fin U.size, Q (a + 1) = N - U.pos a) :
    (hessMat h Q (U.size + 1)).det = (-1) ^ U.size * chi h U := by
  set k := U.size with hk
  set M := hessMat h Q (k + 1) with hM
  let e : Fin k ⊕ Fin 1 ≃ Fin (k + 1) := finSumFinEquiv
  have e_l : ∀ a : Fin k, finRotate (k + 1) (e (Sum.inl a)) = ⟨a + 1, by omega⟩ := by
    intro a
    apply Fin.ext
    simp only [e, finSumFinEquiv_apply_left]
    rw [coe_finRotate_of_ne_last]
    · simp
    · intro h'; have := congrArg Fin.val h'; simp at this; omega
  have e_r : ∀ a : Fin 1, finRotate (k + 1) (e (Sum.inr a)) = 0 := by
    intro a
    have : a = 0 := Subsingleton.elim _ _
    subst this
    simp only [e, finSumFinEquiv_apply_right]
    apply Fin.ext
    rw [coe_finRotate, ite_eq_left]
    · simp
    · apply Fin.ext; simp
  have c_l : ∀ a : Fin k, ((e (Sum.inl a) : Fin (k + 1)) : ℕ) = a := by
    intro a; simp [e]
  have c_r : ∀ a : Fin 1, ((e (Sum.inr a) : Fin (k + 1)) : ℕ) = k := by
    intro a
    have : a = 0 := Subsingleton.elim _ _
    subst this
    simp [e]
  have hB : (M.submatrix (finRotate (k + 1)) id).submatrix e e =
      (Matrix.fromBlocks (Kmat h U)ᵀ (Matrix.of fun (a : Fin k) (_ : Fin 1) => vRow h U a)
      (Matrix.of fun (_ : Fin 1) (b : Fin k) => uCol h U b)
      (Matrix.of fun (_ : Fin 1) (_ : Fin 1) => h N)) := by
    ext i j
    rcases i with a | a <;> rcases j with b | b
    · -- both proper
      simp only [Matrix.submatrix_apply, id, e_l, Matrix.fromBlocks_apply₁₁,
        Matrix.transpose_apply, hM, hessMat, Matrix.of_apply, Kmat_apply, c_l]
      have h1 := U.pos_lt a
      have h2 := U.pos_lt b
      rw [hQa a, hQa b]
      by_cases hle : (U.pos a : ℕ) ≤ U.pos b
      · rw [ite_eq_left (by omega), ite_eq_left hle, hVec_pos_apply h (by dsimp only; omega)]
        congr 1
        dsimp only
        omega
      · rw [ite_eq_right (by omega), ite_eq_right hle]
    · -- proper row, border column
      have h1 := U.pos_lt a
      have h1' := U.pos_pos a
      simp only [Matrix.submatrix_apply, id, e_l, Matrix.fromBlocks_apply₁₂, hM, hessMat,
        Matrix.of_apply, c_r, vRow]
      rw [hQa a, hQk, ite_eq_left (Nat.zero_le _)]
      congr 1
    · -- border row, proper column
      have h2 := U.pos_lt b
      simp only [Matrix.submatrix_apply, id, e_r, Matrix.fromBlocks_apply₂₁, hM, hessMat,
        Matrix.of_apply, c_l, uCol, Fin.val_zero]
      rw [hQ0, hQa b, ite_eq_left (by omega)]
      congr 1
      omega
    · -- border row and column
      simp only [Matrix.submatrix_apply, id, e_r, Matrix.fromBlocks_apply₂₂, hM, hessMat,
        Matrix.of_apply, c_r, Fin.val_zero]
      rw [hQ0, hQk, ite_eq_left (Nat.zero_le _)]
      simp
  have hperm := Matrix.det_permute (finRotate (k + 1)) M
  have hdet := det_bordered h h0 U
  rw [← Matrix.det_submatrix_equiv_self e, hB, hdet, sign_finRotate] at hperm
  simp only [Nat.add_sub_cancel] at hperm
  have hsq : ((-1 : K) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  calc M.det = ((-1 : K) ^ k * (-1) ^ k) * M.det := by rw [hsq, one_mul]
    _ = (-1) ^ k * ((-1) ^ k * M.det) := by ring
    _ = (-1) ^ k * chi h U := by
        congr 1
        rw [hperm]
        simp [Units.val_pow_eq_pow_val]

end Bordered

section Ribbon

variable {N : ℕ} {S : Finset ℕ}

/-- The ribbon Schur function is `(-1)^{|S|} χ_U` (`eq:proper`, the display after it), with the
bordered determinant `χ_U = h_N - v K⁻¹ u` over `Λ_ℤ`, `h_j = hgen j`. -/
theorem ribbon_eq_chi (hn : 0 < N) (hS : IsCutSet N S) :
    ribbon N S = (-1) ^ S.card * chi hgen (CutList.ofFinset N S hS) := by
  obtain ⟨hβ, hsum, hcuts⟩ := cutsParts_spec hS
  have hlen := cutsParts_length hn hS
  have hposval := CutList.ofFinset_pos_eq_pSum hS
  have hrib : ribbon N S =
      (hessMat hgen (fun j => N - pSum (cutsParts N S) j) (S.card + 1)).det := by
    unfold ribbon
    rw [ribbonParts_eq_hessDet hβ, hlen, hsum]
    rfl
  rw [hrib]
  exact det_hessMat_eq_chi hgen hgen_zero (CutList.ofFinset N S hS) _
    (by simp) (by
      change N - pSum (cutsParts N S) (S.card + 1) = 0
      rw [← hlen, pSum_length, hsum]; omega)
    (fun a => by rw [hposval a])

/-- Equal ribbon Schur functions have equal bordered determinants (both parents have the same
number of cuts by `eq:inventory`). -/
theorem chi_eq_of_ribbon_eq (hn : 0 < N) {S S' : Finset ℕ} (hS : IsCutSet N S)
    (hS' : IsCutSet N S') (h : ribbon N S = ribbon N S') :
    chi hgen (CutList.ofFinset N S hS) = chi hgen (CutList.ofFinset N S' hS') := by
  have hc := card_eq_of_ribbon_eq hn hS hS' h
  rw [ribbon_eq_chi hn hS, ribbon_eq_chi hn hS', hc] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h

/-- The partial derivative `∂_{h_t}` of `Λ_ℤ` is the coordinate derivative of the generators
`h_0, …, h_N` (`h_0 = 1` is fixed). -/
theorem coordDerivFull_hgen {t : ℕ} (ht : 0 < t) (N : ℕ) :
    CoordDerivFull (MvPolynomial.pderiv (⟨t, ht⟩ : ℕ+) : Derivation ℤ Lam Lam) hgen N t := by
  intro j _
  by_cases hj : 0 < j
  · simp only [hgen, dite_eq_left hj]
    by_cases hjt : j = t
    · subst hjt
      rw [ite_eq_left rfl]
      exact MvPolynomial.pderiv_X_self (⟨j, ht⟩ : ℕ+)
    · rw [ite_eq_right hjt]
      exact MvPolynomial.pderiv_X_of_ne (fun h' => hjt (congrArg PNat.val h'))
  · have hj0 : j = 0 := by omega
    subst hj0
    simp [hgen, Ne.symm (Nat.pos_iff_ne_zero.mp ht)]

/-- `eq:product`: equal bordered determinants give equal products `W = R_U L_U` of boundary
series modulo `z^{N+1}`.  Coefficients below degree `N` come from `eq:border-gradient`; the
coefficient of degree `N` from `eq:terminal`, whose multiplier is `h_0 = 1`. -/
theorem product_eq_of_chi_eq (UF UH : CutList N) (hχ : chi hgen UF = chi hgen UH) :
    serMul (Rvec hgen UF) (Lvec hgen UF) = serMul (Rvec hgen UH) (Lvec hgen UH) := by
  have hlow : ∀ i : Fin (N + 1), i ≠ Fin.last N →
      serMul (Rvec hgen UF) (Lvec hgen UF) i = serMul (Rvec hgen UH) (Lvec hgen UH) i := by
    intro i hi
    have hiN : (i : ℕ) < N := Fin.val_lt_last hi
    have ht0 : 0 < N - (i : ℕ) := by omega
    have hrev : (Fin.rev ⟨N - (i : ℕ), by omega⟩ : Fin (N + 1)) = i := by
      apply Fin.ext; simp; omega
    have hd := coordDerivFull_hgen ht0 N
    have e1 := deriv_chi_eq_coeff_full hgen_zero UF (t := N - (i : ℕ)) (by omega) hd
    have e2 := deriv_chi_eq_coeff_full hgen_zero UH (t := N - (i : ℕ)) (by omega) hd
    rw [hrev] at e1 e2
    rw [← e1, ← e2, hχ]
  funext i
  by_cases hi : i = Fin.last N
  · subst hi
    set δ : Fin (N + 1) → Lam := serMul (Rvec hgen UF) (Lvec hgen UF) -
      serMul (Rvec hgen UH) (Lvec hgen UH) with hδdef
    have hδ : δ = δ (Fin.last N) • unitVec (Fin.last N) := by
      funext j
      by_cases hj : j = Fin.last N
      · subst hj; simp [unitVec]
      · rw [hδdef, Pi.sub_apply, hlow j hj, sub_self]
        simp [unitVec, hj]
    have hF := terminal_coeff hgen_zero UF
    have hH := terminal_coeff hgen_zero UH
    have hsub : serMul (hFull hgen) δ (Fin.last N) = 0 := by
      have : serMul (hFull hgen) δ = serMul (hFull hgen) (serMul (Rvec hgen UF) (Lvec hgen UF)) -
          serMul (hFull hgen) (serMul (Rvec hgen UH) (Lvec hgen UH)) := by
        rw [hδdef]; unfold serMul; rw [Matrix.mulVec_sub]
      rw [this, Pi.sub_apply, hF, hH, hχ, sub_self]
    have h0 : (hFull hgen : Fin (N + 1) → Lam) 0 = 1 := by simp [hFull, hgen_zero]
    rw [hδ, serMul_comm, serMul_smul_left, serMul_unitVec_last_left _ h0] at hsub
    have h2 : δ (Fin.last N) = 0 := by simpa [unitVec] using hsub
    have h3 := congrFun hδ (Fin.last N)
    have h4 : δ (Fin.last N) = 0 := h2
    have : serMul (Rvec hgen UF) (Lvec hgen UF) (Fin.last N) -
        serMul (Rvec hgen UH) (Lvec hgen UH) (Fin.last N) = 0 := h4
    exact sub_eq_zero.mp this
  · exact hlow i hi

/-- `eq:product`: for cut sets `F, H` of equal weight with equal ribbon Schur functions,
`R_F L_F = R_H L_H` modulo `z^{N+1}`. -/
theorem product_eq (hn : 0 < N) {S S' : Finset ℕ} (hS : IsCutSet N S) (hS' : IsCutSet N S')
    (h : ribbon N S = ribbon N S') :
    serMul (Rvec hgen (CutList.ofFinset N S hS)) (Lvec hgen (CutList.ofFinset N S hS)) =
      serMul (Rvec hgen (CutList.ofFinset N S' hS')) (Lvec hgen (CutList.ofFinset N S' hS')) :=
  product_eq_of_chi_eq _ _ (chi_eq_of_ribbon_eq hn hS hS' h)

end Ribbon

end SkewRibbonAYB
