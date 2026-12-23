/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHeadResidue.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHead
import SkewRestorationClock.Operators.HeadBlocks
import SkewRestorationClock.Operators.HeadsPole

/-!
# The residue of the spanning mate head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`, `lem:neighbors`): "At the unique spanning read the residue of `B_s`
is `E_0` evaluated on the pole by `lem:span-head`".

`span_head_residue` is the first half of `lem_span_head`: the principal `𝒦`-block of the spanning
mate head has expansion `ι K_{ij} = φ + T⁻¹ [i = 0 ∧ j = w]`; the residue is read off from the
source, whose sum has residue `e ⊗ e_w`, since the other mate reading is regular.
`laurent_split` writes `T⁻¹ ρ` as a regular term plus `T⁻¹ ρ(0)`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

theorem laurent_split {F : Type*} [Field F] (ρ : PowerSeries F) :
    single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F ρ =
      ofPowerSeries ℤ F (PowerSeries.mk fun n => PowerSeries.coeff (n + 1) ρ) +
        single (-1 : ℤ) (1 : F) * ofPowerSeries ℤ F (PowerSeries.C (PowerSeries.constantCoeff ρ)) := by
  conv_lhs => rw [PowerSeries.eq_shift_mul_X_add_const ρ]
  rw [map_add, map_mul, HahnSeries.ofPowerSeries_X]
  rw [mul_add, ← mul_assoc, mul_comm (single (-1 : ℤ) (1 : F)), mul_assoc,
    HahnSeries.single_mul_single]
  simp

/-- **The principal `𝒦`-block of the spanning mate head has the residue `e ⊗ e_w`.** -/
theorem span_head_residue {n : ℕ} (P : Profile n) (ι : LambdaField →+* LaurentSeries KK)
    {m a : ℕ} (hw : a + (Prof.span P + 1) ≤ m + 1)
    {LH LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH CF IF : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (h0H : 0 ∉ CH) (h0F : 0 ∉ CF) (hlastH : Fin.last m ∉ IH) (hlastF : Fin.last m ∉ IF)
    (hK : kOp LF (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
        kOp (antiT LF) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries) =
      kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
        kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries))
    (cF : IsCut LF a) (cF' : IsCut LF (a + (Prof.span P + 1)))
    (cFa : IsCut (antiT LF) a) (cFa' : IsCut (antiT LF) (a + (Prof.span P + 1)))
    (cH : IsCut LH a) (cH' : IsCut LH (a + (Prof.span P + 1)))
    (cHa : IsCut (antiT LH) a) (cHa' : IsCut (antiT LH) (a + (Prof.span P + 1)))
    (hC : (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    (π q lam : Fin (Prof.span P + 1) → Fin (Prof.span P + 1) → PowerSeries KK)
    (υ ω : Fin (Prof.span P + 1) → PowerSeries KK) (γ : PowerSeries KK)
    (hP : ∀ i k, ι (mulMat (Prof.span P) (unitU m LH jtSeries)⁻¹ i k) =
      ofPowerSeries ℤ KK (π i k))
    (hQ : ∀ l j, ι (mulMat (Prof.span P) (unitU m (antiT LH) jtSeries)⁻¹ l j) =
      ofPowerSeries ℤ KK (q l j))
    (hLr : ∀ k l, ι (Prof.properPaddedInverse P k l) = ofPowerSeries ℤ KK (lam k l))
    (hu : ∀ k, ι (borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0 k) =
      ofPowerSeries ℤ KK (υ k))
    (hw' : ∀ l, ι (borderW (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P)
      (Fin.last (Prof.span P)) l) = ofPowerSeries ℤ KK (ω l))
    (hχ : ι (borderChi (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0
      (Fin.last (Prof.span P))) = single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK γ)
    (hγ : constantCoeff γ ≠ 0)
    (hY : ∀ i j, Regular (ι (kOp (blk (antiT LH) a a (Prof.span P + 1))
      (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) i j)))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk LF a a (Prof.span P + 1))
        (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (blk (antiT LF) a a (Prof.span P + 1)) (unitU m (antiT LF) jtSeries)
        (unitU m LF jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0))) :
    ∀ i j, ∃ φ : PowerSeries KK,
      ι (kOp (blk LH a a (Prof.span P + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) i j) =
        ofPowerSeries ℤ KK φ + single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)) := by
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  have hUc : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hX : ∀ i j, ι (kOp (blk LH a a ((Prof.span P) + 1)) (unitU m LH jtSeries)
      (unitU m (antiT LH) jtSeries) i j) =
      ofPowerSeries ℤ KK (∑ k, ∑ l, π i k * lam k l * q l j) +
        single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (γ⁻¹ * (∑ k, π i k * υ k) * (∑ l, ω l * q l j)) := by
    intro i j
    rw [← blk_kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)
      (by rw [hUc]; exact one_ne_zero) hw cH cH']
    exact residue_head_kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)
      (by rw [hUc]; exact one_ne_zero) hw cH cH' hH (Prof.properPaddedInverse P) hLp
      (Prof.properPadded_zero_notMem P) (Prof.properPadded_last_notMem P) hC hI ι π q lam υ ω γ hP
      hQ hLr hu hw' hχ hγ i j
  have hsum := head_common_sum hw hF hH h0F h0H hlastF hlastH hK cF cF' cFa cFa' cH cH' cHa cHa'
  choose φ' hφ' using hY
  choose φ'' hφ'' using hZ
  have hres := const_residue_eq ι
    (X := kOp (blk LH a a ((Prof.span P) + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries))
    (Y := kOp (blk (antiT LH) a a ((Prof.span P) + 1)) (unitU m (antiT LH) jtSeries)
      (unitU m LH jtSeries))
    (Z := kOp (blk LF a a ((Prof.span P) + 1)) (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (blk (antiT LF) a a ((Prof.span P) + 1)) (unitU m (antiT LF) jtSeries)
        (unitU m LF jtSeries))
    hsum.symm _ _ _ _ _ hX (fun i j => (hφ' i j).symm) hφ''
  intro i j
  have hc := hres i j
  rw [PowerSeries.constantCoeff_C] at hc
  have hlin := laurent_split (γ⁻¹ * (∑ k, π i k * υ k) * (∑ l, ω l * q l j))
  rw [hc] at hlin
  refine ⟨(∑ k, ∑ l, π i k * lam k l * q l j) +
    PowerSeries.mk fun n => PowerSeries.coeff (n + 1)
      (γ⁻¹ * (∑ k, π i k * υ k) * (∑ l, ω l * q l j)), ?_⟩
  rw [hX i j, hlin, map_add]
  ring

/-- The last column of a matrix times a Toeplitz matrix is scaled by the constant coefficient. -/
theorem mul_mulMat_last {K : Type*} [Field K] {w : ℕ} (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (g : K⟦X⟧) (j : Fin (w + 1)) :
    (A * mulMat w g) j (Fin.last w) = A j (Fin.last w) * constantCoeff g := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last w)]
  · simp [mulMat_apply]
  · intro b _ hb
    have : ¬ ((Fin.last w : Fin (w + 1)) : ℕ) ≤ b := by
      have := b.2
      have h2 : (b : ℕ) ≠ w := fun e => hb (Fin.ext (by simpa using e))
      simp only [Fin.val_last]; omega
    rw [mulMat_apply, if_neg this, mul_zero]
  · simp

/-- **The last column of the head of the projection is the last column of the head of `𝒦`**, when
`H U U'` has constant coefficient `1`. -/
theorem blk_projOpOf_last_col {K : Type*} [Field K] {m : ℕ}
    (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (H U U' : K⟦X⟧) {a w : ℕ}
    (hw : a + (w + 1) ≤ m + 1) (hc1 : IsCut L a) (hc2 : IsCut L (a + (w + 1)))
    (hU : constantCoeff U ≠ 0) (hU' : constantCoeff U' ≠ 0) (hW : constantCoeff (U' * (H * U)) = 1)
    (j : Fin (w + 1)) :
    blk (projOpOf L H U) a a (w + 1) j (Fin.last w) =
      blk (kOp L U U') a a (w + 1) j (Fin.last w) := by
  have hK := blk_kOp L U U' hU hw hc1 hc2
  have hP := blk_projOpOf L H U hw hc1 hc2
  have e : blk (projOpOf L H U) a a (w + 1) =
      blk (kOp L U U') a a (w + 1) * mulMat w (U' * (H * U)) := by
    have e2 : mulMat w U'⁻¹ * mulMat w (U' * (H * U)) = mulMat w (H * U) := by
      rw [← mulMat_mul, ← mul_assoc, PowerSeries.inv_mul_cancel U' hU', one_mul]
    rw [hP, hK]
    unfold kOp
    rw [Matrix.mul_assoc (mulMat w U⁻¹ * blk L a a (w + 1)) (mulMat w U'⁻¹), e2, Matrix.mul_assoc]
  rw [e, mul_mulMat_last, hW, mul_one]

/-- **The last column of the spanning mate head is `T⁻¹ e_0` plus a regular term.**  From the
residue of its principal `𝒦`-block (`span_head_residue`): `hKres`.  This is the input `hBsa` of
`neighbors_both` for the mate in the spanning reading. -/
theorem span_head_last_col {m w a : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {CH IH : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : 0 ∉ CH)
    (hlastH : Fin.last m ∉ IH) (hw : a + (w + 1) ≤ m + 1) (cH : IsCut LH a)
    (cH' : IsCut LH (a + (w + 1)))
    (hKres : ∀ i j, ∃ φ : PowerSeries KK,
      ι (kOp (blk LH a a (w + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) i j) =
        ofPowerSeries ℤ KK φ + single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (PowerSeries.C (if i = 0 ∧ j = Fin.last w then (1 : KK) else 0))) (j : Fin (w + 1)) :
    IsReg (ι (blk (projOp m LH jtSeries) a a (w + 1) j (Fin.last w)) -
      if j = 0 then (single (-1 : ℤ) (1 : KK) : LaurentSeries KK) else 0) := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hUc : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUc' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  have hW : constantCoeff (unitU m (antiT LH) jtSeries * (jtSeries * unitU m LH jtSeries)) = 1 := by
    rw [map_mul, map_mul, hUc, hUc', constantCoeff_jtSeries]; norm_num
  have := blk_projOpOf_last_col LH jtSeries (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) hw
    cH cH' (by rw [hUc]; exact one_ne_zero) (by rw [hUc']; exact one_ne_zero) hW j
  obtain ⟨φ, hφ⟩ := hKres j (Fin.last w)
  have e : blk (projOp m LH jtSeries) a a (w + 1) j (Fin.last w) =
      blk (kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)) a a (w + 1) j
        (Fin.last w) := this
  rw [e, blk_kOp LH _ _ (by rw [hUc]; exact one_ne_zero) hw cH cH', hφ]
  refine ⟨φ, ?_⟩
  by_cases hj : j = 0
  · subst hj
    simp [map_one]
  · simp [hj]

end SkewRestorationClock.Operators
