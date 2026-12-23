-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinOmegaDet.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinOmegaDet.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinOmegaDet.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.JacobiFinset
import SkewRibbonRecognition.Completion.OrdPinCofTransport

/-!
# Jacobi-Trudi duality for complementary flag sets

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`.  The Toeplitz matrix
`A = (h_{i-j})` is lower unitriangular with inverse `C = ((-1)^{i-j} e_{i-j})`.  Jacobi's
complementary-minor identity turns a minor of `C` on a row list and a column list into the
complementary minor of `A`.

* `toepA_mul_toepC`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix

section Toep

/-- The Toeplitz matrix `(h_{i-j})` on `Fin M`. -/
noncomputable def toepA (M : ℕ) : Matrix (Fin M) (Fin M) Lambda :=
  Matrix.of fun i j => hh ((i : ℤ) - j)

/-- Its inverse `((-1)^{i-j} e_{i-j})`. -/
noncomputable def toepC (M : ℕ) : Matrix (Fin M) (Fin M) Lambda :=
  Matrix.of fun i j => if (j : ℕ) ≤ i then (-1) ^ ((i : ℕ) - j) * elem ((i : ℕ) - j) else 0

theorem toepA_mul_toepC (M : ℕ) : toepA M * toepC M = 1 := by
  classical
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [toepA, toepC, Matrix.of_apply]
  rcases lt_trichotomy (i : ℕ) j with hij | hij | hij
  · rw [if_neg (Fin.ne_of_val_ne (by omega))]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (j : ℕ) ≤ k
    · have : (i : ℤ) - k < 0 := by omega
      simp [hh, this]
    · simp [hk]
  · have hij' : i = j := Fin.ext hij
    subst hij'
    rw [if_pos rfl, Finset.sum_eq_single i]
    · simp [hh_zero, elem]
    · intro k _ hk
      by_cases hk' : (i : ℕ) ≤ k
      · have : (i : ℤ) - k < 0 := by
          have : (i : ℕ) < k := lt_of_le_of_ne hk' (fun h => hk (Fin.ext h.symm))
          omega
        simp [hh, this]
      · simp [hk']
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg (Fin.ne_of_val_ne (by omega))]
    set a : ℕ := (i : ℕ) with ha
    set b : ℕ := (j : ℕ) with hb
    have haM : a < M := i.isLt
    set g : ℕ → Lambda := fun k => hh ((a : ℤ) - k) *
      (if b ≤ k then (-1) ^ (k - b) * elem (k - b) else 0) with hg
    have h1 : (∑ k : Fin M, hh ((i : ℤ) - (k : ℕ)) *
        (if (j : ℕ) ≤ (k : ℕ) then (-1) ^ ((k : ℕ) - j) * elem ((k : ℕ) - j) else 0)) =
        ∑ k ∈ Finset.range M, g k :=
      Fin.sum_univ_eq_sum_range g M
    rw [h1, ← Finset.sum_subset (s₁ := Finset.Ico b (a + 1))
      (fun k hk => by
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega)
      (fun k _ hk => by
        rw [Finset.mem_Ico, not_and_or] at hk
        rcases hk with hk | hk
        · simp [hg, show ¬ b ≤ k by omega]
        · have : (a : ℤ) - k < 0 := by omega
          have h0 : hh ((a : ℤ) - k) = 0 := by unfold hh; rw [if_pos this]
          simp [hg, h0])]
    rw [Finset.sum_Ico_eq_sum_range]
    have h2 := altConv_elem_hPos (a - b) (by omega)
    unfold altConv at h2
    rw [← h2]
    have hn : a + 1 - b = a - b + 1 := by omega
    rw [hn]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    simp only [hg]
    rw [if_pos (by omega), show b + l - b = l by omega]
    have : (a : ℤ) - ((b + l : ℕ) : ℤ) = (((a - b - l : ℕ)) : ℤ) := by omega
    rw [this, hh_natCast]
    ring

end Toep

section Dual

theorem toepC_entry_aux (a b : ℕ) :
    (if b ≤ a then (-1 : Lambda) ^ (a - b) * elem (a - b) else 0) =
      (-1) ^ a * schurInvolution (hh ((a : ℤ) - b)) * (-1) ^ b := by
  by_cases h : b ≤ a
  · rw [if_pos h]
    have h1 : ((a : ℤ) - b) = ((a - b : ℕ) : ℤ) := by omega
    rw [h1, hh_natCast, schurInvolution_hPos]
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, pow_add]
    have hsq : (-1 : Lambda) ^ b * (-1) ^ b = 1 := by rw [← mul_pow]; simp
    calc (-1 : Lambda) ^ c * elem c = ((-1) ^ b * (-1) ^ b) * ((-1) ^ c * elem c) := by
          rw [hsq, one_mul]
      _ = _ := by ring
  · rw [if_neg h]
    have : (a : ℤ) - b < 0 := by omega
    have h0 : hh ((a : ℤ) - b) = 0 := by unfold hh; rw [if_pos this]
    rw [h0, map_zero]; ring

theorem toepA_det (M : ℕ) : (toepA M).det = 1 := by
  rw [Matrix.det_of_lowerTriangular (toepA M) (fun i j hij => by
    simp only [toepA, Matrix.of_apply]
    have : (i : ℤ) - j < 0 := by
      have h2 : (i : ℕ) < j := by simpa using hij
      omega
    unfold hh; rw [if_pos this])]
  simp [toepA, hh_zero]

/-- **Jacobi-Trudi duality for complementary index lists.**  If the lists `ξQ, ζR` partition
`{1, …, M}` and so do `ζQ, ξR`, then `ι (det (h_{ξQ_i - ζQ_j})) = ± det (h_{ξR_i - ζR_j})`. -/
theorem omega_jt_dual {M k m : ℕ}
    (ξQ ζQ : Fin k → ℤ) (ξR ζR : Fin m → ℤ)
    (hξQ : ∀ i, 1 ≤ ξQ i ∧ ξQ i ≤ M) (hζQ : ∀ i, 1 ≤ ζQ i ∧ ζQ i ≤ M)
    (hξR : ∀ i, 1 ≤ ξR i ∧ ξR i ≤ M) (hζR : ∀ i, 1 ≤ ζR i ∧ ζR i ≤ M)
    (iξQ : Function.Injective ξQ) (iζQ : Function.Injective ζQ)
    (iξR : Function.Injective ξR) (iζR : Function.Injective ζR)
    (d1 : ∀ i j, ξQ i ≠ ζR j) (d2 : ∀ i j, ζQ i ≠ ξR j)
    (sF : ∀ v : ℤ, 1 ≤ v → v ≤ M → (∃ i, ξQ i = v) ∨ (∃ j, ζR j = v))
    (sG : ∀ v : ℤ, 1 ≤ v → v ≤ M → (∃ i, ζQ i = v) ∨ (∃ j, ξR j = v)) :
    ∃ ε : Lambda, (ε = 1 ∨ ε = -1) ∧
      schurInvolution (SkewGluing.jtMatrix ξQ ζQ).det = ε * (SkewGluing.jtMatrix ξR ζR).det := by
  classical
  let ix : (x : ℤ) → 1 ≤ x ∧ x ≤ M → Fin M := fun x h => ⟨(x - 1).toNat, by omega⟩
  have ixv : ∀ x h, ((ix x h : Fin M) : ℤ) = x - 1 := fun x h => by
    simp only [ix]; omega
  let F0 : Fin k ⊕ Fin m → Fin M :=
    Sum.elim (fun i => ix (ξQ i) (hξQ i)) (fun j => ix (ζR j) (hζR j))
  let G0 : Fin k ⊕ Fin m → Fin M :=
    Sum.elim (fun i => ix (ζQ i) (hζQ i)) (fun j => ix (ξR j) (hξR j))
  have ixinj : ∀ x y hx hy, ix x hx = ix y hy → x = y := fun x y hx hy h => by
    have := congrArg (fun z : Fin M => (z : ℤ)) h
    simp only [ixv] at this; omega
  have hFinj : Function.Injective F0 := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (iξQ (ixinj _ _ (hξQ i) (hξQ j) h))
    · exact absurd (ixinj _ _ (hξQ i) (hζR j) h) (d1 i j)
    · exact absurd (ixinj _ _ (hζR i) (hξQ j) h).symm (d1 j i)
    · exact congrArg Sum.inr (iζR (ixinj _ _ (hζR i) (hζR j) h))
  have hGinj : Function.Injective G0 := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (iζQ (ixinj _ _ (hζQ i) (hζQ j) h))
    · exact absurd (ixinj _ _ (hζQ i) (hξR j) h) (d2 i j)
    · exact absurd (ixinj _ _ (hξR i) (hζQ j) h).symm (d2 j i)
    · exact congrArg Sum.inr (iξR (ixinj _ _ (hξR i) (hξR j) h))
  have hFsurj : Function.Surjective F0 := by
    intro y
    have hy := y.isLt
    rcases sF ((y : ℕ) + 1) (by omega) (by omega) with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨Sum.inl i, Fin.ext ?_⟩
      have := congrArg (fun z : Fin M => (z : ℤ)) (show F0 (Sum.inl i) = ix (ξQ i) (hξQ i) from rfl)
      simp only [ixv] at this
      show ((F0 (Sum.inl i) : Fin M) : ℕ) = y
      have h2 := ixv (ξQ i) (hξQ i)
      have h3 : (((F0 (Sum.inl i) : Fin M) : ℕ) : ℤ) = (y : ℤ) := by
        change (((ix (ξQ i) (hξQ i) : Fin M) : ℕ) : ℤ) = _
        rw [h2]; omega
      exact_mod_cast h3
    · refine ⟨Sum.inr j, Fin.ext ?_⟩
      have h2 := ixv (ζR j) (hζR j)
      have h3 : (((F0 (Sum.inr j) : Fin M) : ℕ) : ℤ) = (y : ℤ) := by
        change (((ix (ζR j) (hζR j) : Fin M) : ℕ) : ℤ) = _
        rw [h2]; omega
      exact_mod_cast h3
  have hGsurj : Function.Surjective G0 := by
    intro y
    have hy := y.isLt
    rcases sG ((y : ℕ) + 1) (by omega) (by omega) with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine ⟨Sum.inl i, Fin.ext ?_⟩
      have h2 := ixv (ζQ i) (hζQ i)
      have h3 : (((G0 (Sum.inl i) : Fin M) : ℕ) : ℤ) = (y : ℤ) := by
        change (((ix (ζQ i) (hζQ i) : Fin M) : ℕ) : ℤ) = _
        rw [h2]; omega
      exact_mod_cast h3
    · refine ⟨Sum.inr j, Fin.ext ?_⟩
      have h2 := ixv (ξR j) (hξR j)
      have h3 : (((G0 (Sum.inr j) : Fin M) : ℕ) : ℤ) = (y : ℤ) := by
        change (((ix (ξR j) (hξR j) : Fin M) : ℕ) : ℤ) = _
        rw [h2]; omega
      exact_mod_cast h3
  let FF : Fin k ⊕ Fin m ≃ Fin M := Equiv.ofBijective F0 ⟨hFinj, hFsurj⟩
  let GG : Fin k ⊕ Fin m ≃ Fin M := Equiv.ofBijective G0 ⟨hGinj, hGsurj⟩
  have key := Shields.det_mul_det_inv_submatrix (toepA M) (toepC M) (toepA_mul_toepC M) FF GG
  have hFv : ∀ x, FF x = F0 x := fun x => rfl
  have hGv : ∀ x, GG x = G0 x := fun x => rfl
  -- the complementary minor of `A`
  have hRHS : (toepA M).submatrix (⇑GG ∘ Sum.inr) (⇑FF ∘ Sum.inr) =
      SkewGluing.jtMatrix ξR ζR := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Function.comp_apply, toepA, Matrix.of_apply,
      SkewGluing.jtMatrix, hFv, hGv, F0, G0, Sum.elim_inr, ixv]
    congr 1; ring
  -- the minor of `C`
  have hnat : ∀ n : ℕ, schurInvolution (hh (n : ℤ)) = elem n := fun n => by
    rw [hh_natCast, schurInvolution_hPos]
  have hsg : ∀ a b : ℕ, (-1 : Lambda) ^ a * (-1) ^ b = (-1) ^ (a + b) := fun a b => by
    rw [pow_add]
  have hsq : ∀ a : ℕ, (-1 : Lambda) ^ a * (-1) ^ a = 1 := fun a => by
    rw [← mul_pow]; simp
  let sQ : Fin k → Lambda := fun i => (-1) ^ (ξQ i - 1).toNat
  let tQ : Fin k → Lambda := fun j => (-1) ^ (ζQ j - 1).toNat
  have hLHS : (toepC M).submatrix (⇑FF ∘ Sum.inl) (⇑GG ∘ Sum.inl) =
      Matrix.of fun i j => sQ i * (schurInvolution.toRingHom.mapMatrix
        (SkewGluing.jtMatrix ξQ ζQ)) i j * tQ j := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Function.comp_apply, toepC, Matrix.of_apply, hFv, hGv, F0,
      G0, Sum.elim_inl, RingHom.mapMatrix_apply, Matrix.map_apply, SkewGluing.jtMatrix, sQ, tQ]
    have e1 : ∀ (x : ℤ) (hx : 1 ≤ x ∧ x ≤ ↑M), ((ix x hx : Fin M) : ℕ) = (x - 1).toNat :=
      fun x hx => rfl
    rw [e1 (ξQ i) (hξQ i), e1 (ζQ j) (hζQ j), toepC_entry_aux]
    have h1 := (hξQ i).1
    have h2 := (hζQ j).1
    have hd : (((ξQ i - 1).toNat : ℕ) : ℤ) - (((ζQ j - 1).toNat : ℕ) : ℤ) = ξQ i - ζQ j := by
      omega
    rw [hd]; rfl
  rw [hLHS, hRHS] at key
  -- the determinant of the minor of `C`
  have hdetC : (Matrix.of fun i j => sQ i * (schurInvolution.toRingHom.mapMatrix
        (SkewGluing.jtMatrix ξQ ζQ)) i j * tQ j).det =
      (∏ i, sQ i) * (∏ j, tQ j) * schurInvolution (SkewGluing.jtMatrix ξQ ζQ).det := by
    have e1 : (Matrix.of fun i j => sQ i * (schurInvolution.toRingHom.mapMatrix
        (SkewGluing.jtMatrix ξQ ζQ)) i j * tQ j) =
        Matrix.of fun i j => tQ j * (Matrix.of fun i j => sQ i *
          (schurInvolution.toRingHom.mapMatrix (SkewGluing.jtMatrix ξQ ζQ)) i j) i j := by
      refine Matrix.ext fun i j => ?_
      simp only [Matrix.of_apply]; ring
    rw [e1, Matrix.det_mul_row, show (Matrix.of fun i j => sQ i *
        (schurInvolution.toRingHom.mapMatrix (SkewGluing.jtMatrix ξQ ζQ)) i j) =
        Matrix.of fun i j => sQ i * (schurInvolution.toRingHom.mapMatrix
          (SkewGluing.jtMatrix ξQ ζQ)) i j from rfl, Matrix.det_mul_column,
      ← RingHom.map_det]
    have e2 : schurInvolution.toRingHom (SkewGluing.jtMatrix ξQ ζQ).det =
        schurInvolution (SkewGluing.jtMatrix ξQ ζQ).det := rfl
    rw [e2]; ring
  -- the determinant of the permuted `A`
  obtain ⟨u, hu1, hu2⟩ : ∃ u : Lambda, (u = 1 ∨ u = -1) ∧
      ((toepA M).submatrix GG FF).det = u := by
    let σ : Equiv.Perm (Fin k ⊕ Fin m) := FF.trans GG.symm
    have h1 : (toepA M).submatrix GG FF = ((toepA M).submatrix GG GG).submatrix id σ := by
      refine Matrix.ext fun x y => ?_
      simp [σ]
    rw [h1, Matrix.det_permute', Matrix.det_submatrix_equiv_self, toepA_det, mul_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; simp⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; simp⟩
  rw [hdetC, hu2] at key
  -- the unit product
  have hsQ : ∏ i, sQ i = (-1) ^ (∑ i, (ξQ i - 1).toNat) := by
    simp only [sQ]; exact Finset.prod_pow_eq_pow_sum _ _ _
  have htQ : ∏ j, tQ j = (-1) ^ (∑ j, (ζQ j - 1).toNat) := by
    simp only [tQ]; exact Finset.prod_pow_eq_pow_sum _ _ _
  have hc : (∏ i, sQ i) * (∏ j, tQ j) = 1 ∨ (∏ i, sQ i) * (∏ j, tQ j) = -1 := by
    rw [hsQ, htQ, ← pow_add]
    exact neg_one_pow_eq_or Lambda _
  have hcc : ((∏ i, sQ i) * (∏ j, tQ j)) * ((∏ i, sQ i) * (∏ j, tQ j)) = 1 := by
    rcases hc with h | h <;> rw [h] <;> simp
  have huu : u * u = 1 := by rcases hu1 with h | h <;> rw [h] <;> simp
  refine ⟨((∏ i, sQ i) * (∏ j, tQ j)) * u, ?_, ?_⟩
  · rcases hc with h | h <;> rcases hu1 with h' | h' <;> rw [h, h'] <;> simp
  · linear_combination (((∏ i, sQ i) * (∏ j, tQ j)) * u) * key -
      schurInvolution (SkewGluing.jtMatrix ξQ ζQ).det * hcc -
      schurInvolution (SkewGluing.jtMatrix ξQ ζQ).det *
        (((∏ i, sQ i) * (∏ j, tQ j)) * ((∏ i, sQ i) * (∏ j, tQ j))) * huu

end Dual

end SkewRibbonRecognition
