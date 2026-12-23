/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSameIndex

/-!
# The paired equation along a combined direction

The three-band equation is linear in the pair `(T_a, M_{D_s e_a})`.  For a coefficient vector `c`
(in the paper `c = t_d = e_d − ρ_d e_w`) it holds with `T_c = Σ c_a T_a` and the column
`D_s c`.  If the earlier-grid defect annihilates `c`, so that `M_{(L_s − \bar L_s) c} = 0`, the
paired Riccati equation for `X_m, X_t` follows.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- `connMat` as a linear map. -/
noncomputable def connMatLin (w : ℕ) :
    (Fin (w + 1) → CohField) →ₗ[CohField] Matrix (Fin (w + 1)) (Fin (w + 1)) CohField where
  toFun := connMat
  map_add' := connMat_add
  map_smul' c v := by
    ext i j
    simp only [connMat, Shields.toeplitzLower_apply, columnCoefficients, Matrix.smul_apply,
      RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs <;> simp

/-- The combined shift `T_c = Σ_a c_a T_a`. -/
noncomputable def combShift (w : ℕ) (c : Fin (w + 1) → CohField) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
  ∑ a, c a • ordinaryStrideShift CohField (w + 1) a.val

theorem connMat_mulVec {w : ℕ} (M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
    (c : Fin (w + 1) → CohField) :
    connMat (M *ᵥ c) = ∑ a, c a • connMat (fun k => M k a) := by
  have : M *ᵥ c = ∑ a, c a • (fun k => M k a) := by
    funext k
    simp [Matrix.mulVec, dotProduct, mul_comm, Finset.sum_apply]
  have h := map_sum (connMatLin w) (fun a => c a • (fun k => M k a)) Finset.univ
  simp only [map_smul] at h
  rw [this]
  exact h

/-- The three-band equation for the combined direction `c`. -/
def ThreeBandComb {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (c : Fin (w + 1) → CohField) : Prop :=
  let D : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun i => headWin hHT p w i - headWin hHrT p w i
  let Db : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
    fun i => headWin hFT p w i - headWin hFrT p w i
  let T := combShift w c
  D (s + t) * T * D t + D (s + t) * connMat (D s *ᵥ c) - connMat (D s *ᵥ c) * D t =
    Db (s + t) * T * Db t + Db (s + t) * connMat (Db s *ᵥ c) - connMat (Db s *ᵥ c) * Db t

theorem comb_expand {w : ℕ} (c : Fin (w + 1) → CohField)
    (Dm Dt Ds : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) :
    Dm * combShift w c * Dt + Dm * connMat (Ds *ᵥ c) - connMat (Ds *ᵥ c) * Dt =
      ∑ a, c a • (Dm * ordinaryStrideShift CohField (w + 1) a.val * Dt +
        Dm * connMat (fun k => Ds k a) - connMat (fun k => Ds k a) * Dt) := by
  rw [connMat_mulVec, combShift]
  simp only [Finset.mul_sum, Finset.sum_mul, smul_add, smul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Matrix.mul_smul, Matrix.smul_mul]

theorem threeBandComb_of_forall {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (h : ∀ a : Fin (w + 1), ThreeBandEquation hFT hFrT hHT hHrT p w s t a)
    (c : Fin (w + 1) → CohField) : ThreeBandComb hFT hFrT hHT hHrT p w s t c := by
  unfold ThreeBandComb
  dsimp only
  rw [comb_expand, comb_expand]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := h a
  unfold ThreeBandEquation at this
  dsimp only at this
  rw [this]


/-- The paired Riccati equation along the combined direction `c`, given the combined three-band
equation, the pair sums at the three grids, and `M_{(L_s − \bar L_s) c} = 0`
(in the paper `(L_s − \bar L_s) t_d = 0` for `c = t_d`). -/
theorem riccati_of_threeBandComb {F H : Diagram} {n : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (p w s t : ℕ)
    (c : Fin (w + 1) → CohField)
    (h2 : ∀ M : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField, 2 • M = 0 → M = 0)
    (hS : ∀ i ∈ [s, t, s + t],
      headWin hHT p w i + headWin hHrT p w i = headWin hFT p w i + headWin hFrT p w i)
    (hTB : ThreeBandComb hFT hFrT hHT hHrT p w s t c)
    (hCs : connMat ((headWin hHT p w s - headWin hFT p w s) *ᵥ c) = 0) :
    let Db : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) CohField :=
      fun i => headWin hFT p w i - headWin hFrT p w i
    pairedRiccati (combShift w c * Db t + connMat (Db s *ᵥ c))
        (Db (s + t) * combShift w c - connMat (Db s *ᵥ c)) (combShift w c)
        (headWin hHT p w (s + t) - headWin hFT p w (s + t))
        (headWin hHT p w t - headWin hFT p w t) = 0 := by
  intro Db
  have hD : ∀ i ∈ [s, t, s + t],
      headWin hHT p w i - headWin hHrT p w i =
        Db i + 2 • (headWin hHT p w i - headWin hFT p w i) := by
    intro i hi
    have hi' := hS i hi
    have hR : headWin hHrT p w i =
        headWin hFT p w i + headWin hFrT p w i - headWin hHT p w i := eq_sub_of_add_eq' hi'
    simp only [Db]
    rw [hR, two_nsmul]
    abel
  have hDs := hD s (by simp)
  have hDt := hD t (by simp)
  have hDm := hD (s + t) (by simp)
  have hconn : connMat ((headWin hHT p w s - headWin hHrT p w s) *ᵥ c) =
      connMat (Db s *ᵥ c) := by
    have hv : (headWin hHT p w s - headWin hHrT p w s) *ᵥ c =
        Db s *ᵥ c + (2 : ℕ) • ((headWin hHT p w s - headWin hFT p w s) *ᵥ c) := by
      rw [hDs, Matrix.add_mulVec, two_nsmul, two_nsmul, Matrix.add_mulVec]
    rw [hv, connMat_add, connMat_two_smul, hCs]
    simp
  have hTB' := hTB
  unfold ThreeBandComb at hTB'
  dsimp only at hTB'
  rw [hconn, hDt, hDm] at hTB'
  exact three_band_edge h2 _ _ _ _ _ _ hTB'


theorem connMat_zero {w : ℕ} : connMat (0 : Fin (w + 1) → CohField) = 0 :=
  map_zero (connMatLin w)

/-- The first-band vector `t_d = e_d − ρ_d e_w`. -/
noncomputable def tdVec (w d : ℕ) (hd : d < w + 1) (ρ : Fin (w + 1) → CohField) : Fin (w + 1) → CohField :=
  Pi.single ⟨d, hd⟩ 1 - ρ ⟨d, hd⟩ • Pi.single (Fin.last w) 1

/-- A defect with row `ρ`, `ρ_w = 1`, annihilates `t_d`. -/
theorem rankOne_mulVec_td {w d : ℕ} (hd : d < w + 1) (u ρ : Fin (w + 1) → CohField)
    (hρ : ρ (Fin.last w) = 1) :
    Matrix.vecMulVec u ρ *ᵥ tdVec w d hd ρ = 0 := by
  funext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, tdVec, mul_sub, Finset.sum_sub_distrib,
    Pi.single_apply, hρ]

/-- `(L_s − \bar L_s) t_d = 0` when the defect at the earlier grid is `u ρ`. -/
theorem connMat_defect_td {w d : ℕ} (hd : d < w + 1) (u ρ : Fin (w + 1) → CohField)
    (hρ : ρ (Fin.last w) = 1) {X : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    (hX : X = Matrix.vecMulVec u ρ) : connMat (X *ᵥ tdVec w d hd ρ) = 0 := by
  rw [hX, rankOne_mulVec_td hd u ρ hρ, connMat_zero]


/-- `(L_s − \bar L_s) c = 0` from the equality of the two directed differences along `c`:
`(L_s − R_s) c = (\bar L_s − \bar R_s) c`, together with the pair sum `S_s = \bar S_s`.
(The paper's two-start entrance identifies both sides with `D_0 t_d`.) -/
theorem defect_mulVec_zero_of_diff_eq {w : ℕ} (c : Fin (w + 1) → CohField)
    (h2 : ∀ v : Fin (w + 1) → CohField, (2 : ℕ) • v = 0 → v = 0)
    {L R Lb Rb : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    (hS : L + R = Lb + Rb) (hD : (L - R) *ᵥ c = (Lb - Rb) *ᵥ c) :
    (L - Lb) *ᵥ c = 0 := by
  apply h2
  have hR : R = Lb + Rb - L := eq_sub_of_add_eq' hS
  have e : (2 : ℕ) • ((L - Lb) *ᵥ c) = (L - R) *ᵥ c - (Lb - Rb) *ᵥ c := by
    rw [hR, two_nsmul, ← Matrix.add_mulVec, ← Matrix.sub_mulVec]
    congr 1
    abel
  rw [e, hD, sub_self]

end SkewRestorationBash
