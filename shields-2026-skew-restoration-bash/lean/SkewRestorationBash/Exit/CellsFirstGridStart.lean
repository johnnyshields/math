/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFirstGridFree
import SkewRestorationBash.PureCellH8StartAt
import SkewRestorationBash.Exit.CellsPairDataExit

/-!
# The first grid's vector of a direction whose first grid is a start

For a read whose first grid starts a full placed child, `FirstH8Start.shape` gives the affine shape
of the whole coframe in the column `N'.initial e_w` of the child's own bordered window.  The native
initial law `normalizedInverse G N'.initial = N.zeroModel - e₀ ⊗ r` of the pair, conjugated by the
gauge, gives `N'.initial e_w = G (N.zeroModel e_w - r_w e₀)`: the paper's `b = I₋ e_w` is the native
column plus a multiple of `e₀`, and the coefficient `-r_w` omits `h_S` by `right_drive_omits`.  So
`FirstGridVector` holds with `b₁ = N.zeroModel e_w - r_w e₀` and no condition on the corner of the
opposite zero table.

Sorry-free.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField topQuotientOf)
open SkewCoframeRigidity.FixedCap (letterField)

noncomputable section

/-- **`FirstGridVector` for a read whose first grid starts a full child.** -/
theorem first_grid_vector_of_start {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hp : 0 < η.period.toNat) (hwp : η.width < η.period.toNat)
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (N O : H8NativeRead η.width) (I : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)
    (cN cO : CohField)
    (hpair : H8NativePairLaws (η.period.toNat + η.width) (nativeWithInitial N I) O
      (centralNativeCellProduct η) cN cO)
    (B : FirstH8Start D (p := η.period.toNat) (w := η.width) ht (nativeWithInitial N I)
      (centralNativeCellProduct η))
    (hchi : B.chi = topQuotientOf physicalLetters (chartBeta η.E))
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 ht).coefficients k =
      PowerSeries.coeff k (N.gauge : PowerSeries CohField)) :
    ∃ b₁ : Fin (η.width + 1) → CohField, FirstGridVector η ht N b₁ := by
  classical
  let e : Fin (η.width + 1) → CohField := Pi.single (Fin.last η.width) 1
  let Gx : (Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)ˣ := capSeriesGauge η.width
      N.gauge
  -- the end gauge is the native gauge
  have hG : capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) =
      Gx := by
    apply Units.ext
    apply Matrix.ext
    intro i j
    change Shields.toeplitzLower (fun k => PowerSeries.coeff k (endWholeGauge
        (wholePhysicalCoframeCap (cellProfile D).2 ht) : PowerSeries CohField))
        (η.width + 1) i j =
      Shields.toeplitzLower (fun k => PowerSeries.coeff k (N.gauge : PowerSeries CohField))
          (η.width + 1) i j
    rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply]
    by_cases hij : j.val ≤ i.val
    · rw [ite_eq_left hij, ite_eq_left hij, endWholeGauge_coeff]
      exact hGauge _ (by have := i.isLt; omega)
    · rw [ite_eq_right hij, ite_eq_right hij]
  have hconst : PowerSeries.constantCoeff (N.gauge : PowerSeries CohField) = 1 :=
    gauge_const_of_whole_cap ht N.gauge (hGauge 0 (Nat.zero_le _))
  have hfix : (Gx : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ e = e :=
    capSeriesGauge_last_fixed N.gauge hconst
  have hfixinv : ((Gx⁻¹ : (Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)ˣ) :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ e = e := by
    have := congrArg (fun v => ((Gx⁻¹ : (Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)ˣ)
        :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ v) hfix
    simp only [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at this
    exact this.symm
  -- the zero model column
  set Z := N.zero.physicalInverse with hZ
  have hzm : N.zeroModel = ((Gx⁻¹ : (Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)ˣ) :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) * Z *
        (Gx : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) := rfl
  have hb : N.zeroModel *ᵥ e = ((Gx⁻¹ : (Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)ˣ)
      :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ (Z *ᵥ e) := by
    rw [hzm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfix]
  -- the correction row and its last entry
  let r : Fin (η.width + 1) → CohField :=
    ((O.zeroModel *ᵥ e) ∘ Fin.rev) ᵥ* powerSeriesToeplitz η.width (centralNativeCellProduct η)
  have hrl : r (Fin.last η.width) ∈ centralOtherRaws (η.period.toNat + η.width) :=
    hpair.right_drive_omits
  let b₁ : Fin (η.width + 1) → CohField :=
    N.zeroModel *ᵥ e + (-(r (Fin.last η.width))) • (Pi.single 0 1 : Fin (η.width + 1) → CohField)
  -- the initial block column is the gauge image of `b₁`
  have hI : I *ᵥ e = (Gx : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁ := by
    have hl := hpair.left_initial
    change normalizedInverse Gx I = N.zeroModel - Matrix.vecMulVec (Pi.single 0 1) r at hl
    have hIeq : I = (Gx : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *
        normalizedInverse Gx I * ((Gx⁻¹ : (Matrix (Fin (η.width + 1)) (Fin (η.width + 1))
            CohField)ˣ) :
          Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) := by
      unfold normalizedInverse
      simp [Matrix.mul_assoc]
    have hRe : Matrix.vecMulVec (Pi.single (0 : Fin (η.width + 1)) (1 : CohField)) r *ᵥ e =
        r (Fin.last η.width) • (Pi.single 0 1 : Fin (η.width + 1) → CohField) := by
      rw [Matrix.vecMulVec_mulVec]
      have : r ⬝ᵥ e = r (Fin.last η.width) := by
        show r ⬝ᵥ (Pi.single (Fin.last η.width) (1 : CohField)) = _
        rw [dotProduct_single, mul_one]
      rw [this]
      simp
    rw [hIeq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hfixinv, hl, Matrix.sub_mulVec, hRe]
    simp only [b₁, sub_eq_add_neg, neg_smul]
  -- the child's own column
  let f : Fin (η.width + 1) → Fin (η.period.toNat + η.width + 1) :=
    strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)
  have hcolG : ∀ i : Fin (η.width + 1),
      ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁) i =
      B.cell.window.proper (f i) (f (Fin.last η.width)) := by
    intro i
    rw [hG, ← hI]
    have h1 := congrFun (congrFun B.initial_read i) (Fin.last η.width)
    simp only [Matrix.submatrix_apply] at h1
    rw [h1]
    change (I *ᵥ Pi.single (Fin.last η.width) 1) i = (nativeWithInitial N I).initial i (Fin.last
        η.width)
    rw [Matrix.mulVec_single_one]
    rfl
  have hlow : ∀ a : Fin (η.period.toNat + η.width + 1), a.val ≤ η.width →
      B.cell.window.proper a (f (Fin.last η.width)) ∈ centralOtherRaws (η.period.toNat + η.width)
          := by
    intro a ha
    rw [B.proper_read]
    apply Subfield.closure_mono _ (native_proper_anchor_lower_rows_low B.rows B.cols B.inverse
      B.raw_mul_inv B.inv_mul_raw B.proper_cut a (f (Fin.last η.width)) (Nat.lt_succ_of_le ha))
    rintro _ ⟨k, hk, rfl⟩
    exact ⟨k, ne_of_lt (lt_of_lt_of_le hk (by omega)), rfl⟩
  have hshape := FirstH8Start.shape B hp
  refine ⟨b₁, ⟨-(r (Fin.last η.width)), (centralOtherRaws (η.period.toNat + η.width)).neg_mem hrl,
    rfl⟩, fun i => ?_, fun k hk => ?_⟩
  · rw [hcolG i]
    exact hlow _ (by simp only [f, strideWindow]; have := i.isLt; omega)
  · obtain ⟨x, e', hx, he, hs⟩ := hshape k hk
    refine ⟨x, e', hx, he, ?_⟩
    have hchi' : B.toAt.chi = topQuotientOf physicalLetters (chartBeta η.E) := hchi
    have hdite : (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
          B.toAt.cell.window.proper ⟨k - η.period.toNat, by omega⟩ ⟨η.width, by omega⟩ else 0) =
        (if h : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width then
          ((capSeriesGauge η.width (endWholeGauge (wholePhysicalCoframeCap (cellProfile D).2 ht)) :
            Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) *ᵥ b₁)
            ⟨k - η.period.toNat, by omega⟩ else 0) := by
      by_cases hk' : η.period.toNat ≤ k ∧ k ≤ η.period.toNat + η.width
      · rw [dif_pos hk', dif_pos hk']
        have hi : k - η.period.toNat < η.width + 1 := by omega
        refine Eq.trans ?_ (hcolG ⟨k - η.period.toNat, hi⟩).symm
        congr 1
        · apply Fin.ext
          simp only [f, strideWindow]
          omega
        · apply Fin.ext
          simp only [f, strideWindow, Fin.val_last]
          omega
      · rw [dif_neg hk', dif_neg hk']
    rw [hs, hdite, hchi']

end
end SkewRestorationBash
