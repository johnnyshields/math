/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/SpanHead.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.ProfileSupport
import SkewRestorationClock.Operators.HeadSum
import SkewRestorationClock.Operators.PoleToeplitz
import SkewRestorationClock.Operators.ResidueSource
import SkewRestorationClock.Operators.GaugeRegular

/-!
# `lem:span-head`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`).

Composition of the steps.  The residue of the principal `𝒦`-block of the spanning mate head is
`γ(0)⁻¹ col ⊗ row` (`residue_head_kOp`); the sum over the two readings equals that of the source
(`head_common_sum`), whose residue is `e ⊗ e_w`; so `col = e` (`column_eq_e`); so the border vector
of the head has the pole values of the gauge (`pole_border_eq`); so the head's selected columns are
selected columns of the initial head (`profile_support_inclusion`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

section Algebra

variable {w : ℕ}

/-- Comparing the coefficients of `T⁻¹` in `X + Y = Z`. -/
theorem const_residue_eq (ι : LambdaField →+* LaurentSeries KK)
    {X Y Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hXYZ : X + Y = Z)
    (φ ρ φ' φ'' ρ'' : Fin (w + 1) → Fin (w + 1) → PowerSeries KK)
    (hX : ∀ i j, ι (X i j) = ofPowerSeries ℤ KK (φ i j) +
      single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ i j))
    (hY : ∀ i j, ι (Y i j) = ofPowerSeries ℤ KK (φ' i j))
    (hZ : ∀ i j, ι (Z i j) = ofPowerSeries ℤ KK (φ'' i j) +
      single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (ρ'' i j)) (i j : Fin (w + 1)) :
    constantCoeff (ρ i j) = constantCoeff (ρ'' i j) := by
  have h1 : ι (X i j) + ι (Y i j) = ι (Z i j) := by rw [← map_add, ← hXYZ]; rfl
  rw [hX, hY, hZ] at h1
  have e1 : ofPowerSeries ℤ KK (φ i j) + single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK (ρ i j) + ofPowerSeries ℤ KK (φ' i j) =
      ofPowerSeries ℤ KK (φ i j + φ' i j) + single (-1 : ℤ) (1 : KK) *
        ofPowerSeries ℤ KK (ρ i j) := by rw [map_add]; ring
  rw [e1] at h1
  have := congrArg (fun f => f.coeff (-1)) h1
  rw [coeff_neg_one, coeff_neg_one] at this
  exact this

/-- From `γ⁻¹ col_i row_j = [i = 0][j = w]` and `col_0 = 1`: `col = e`. -/
theorem column_eq_e {F : Type*} [Field F] (γ : F) (hγ : γ ≠ 0) (col row : Fin (w + 1) → F)
    (h : ∀ i j, γ⁻¹ * col i * row j = if i = 0 ∧ j = Fin.last w then 1 else 0)
    (h0 : col 0 = 1) : ∀ i, col i = if i = 0 then 1 else 0 := by
  have hrow : row (Fin.last w) = γ := by
    have := h 0 (Fin.last w)
    rw [h0, if_pos ⟨rfl, rfl⟩] at this
    field_simp at this
    linear_combination this
  intro i
  have := h i (Fin.last w)
  rw [hrow] at this
  by_cases hi : i = 0
  · rw [if_pos hi]; subst hi; exact h0
  · rw [if_neg hi]
    rw [if_neg (fun hh => hi hh.1)] at this
    field_simp at this
    exact this

end Algebra

/-- **`lem:span-head`** (one occurrence), modulo its named inputs.

The mate head `blk L_H` on the window `[a, a + w]`, `w = span P`, is the full padded inverse of the
profile `P` of its component (`hhead`, `hC`, `hI`; `head_eq_full_of_sorted` produces them from a
spanning head).  The window has cuts on both sides in the four boards (`hcuts`).  The residue of
the principal `𝒦`-block of the mate head is `γ(0)⁻¹ col ⊗ row` (the regularity data `hP, hQ, hLr,
hu, hw', hχ`); the other reading of the mate is regular at the pole (`hY`); the source sum has the
residue `e ⊗ e_w` (`hZ`).  The pole values of the border vector then equal those of the gauge, and
if the initial head `L₀` has the gauge coefficients (`hagree`), every selected column of the head is
a selected column of the initial head. -/
theorem lem_span_head {n : ℕ} (P : Profile n) (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom (Prof.topLetter P) c p)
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
    (hhead : blk LH a a (Prof.span P + 1) = Prof.fullPaddedInverse P)
    (hC : (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ CH) =
      insert 0 (Finset.univ.image (Prof.properCol P)))
    (hI : (Finset.univ.filter fun j => winEmb a (Prof.span P) hw j ∈ IH) =
      insert (Fin.last (Prof.span P)) (Finset.univ.image (Prof.properRow P)))
    -- regularity of the exterior gauge of the mate at the pole
    (hU : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU m LH jtSeries))))
    (hUi : ∀ k ≤ Prof.span P, Regular (ι (coeff k (unitU m LH jtSeries)⁻¹)))
    -- the expansion data of the principal block of the mate head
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
    -- the other reading of the mate is regular at the pole; the source sum has residue `e ⊗ e_w`
    (hY : ∀ i j, Regular (ι (kOp (blk (antiT LH) a a (Prof.span P + 1))
      (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) i j)))
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι ((kOp (blk LF a a (Prof.span P + 1))
        (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (blk (antiT LF) a a (Prof.span P + 1)) (unitU m (antiT LF) jtSeries)
        (unitU m LF jtSeries)) i j) =
      ofPowerSeries ℤ KK φ + single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 ∧ j = Fin.last (Prof.span P) then (1 : KK) else 0)))
    -- the initial head and the agreement of its unit series with the gauge
    {L₀ : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField}
    {C₀ I₀ : Finset (Fin (Prof.span P + 1))}
    (hL₀ : IsPaddedInverse (mulMat (Prof.span P) jtSeries) L₀ C₀ I₀)
    (hagree : ∀ s ≤ Prof.span P, coeff s (unitU m LH jtSeries) =
      coeff s (unitU (Prof.span P) L₀ jtSeries)) :
    ∀ j : Fin n, Prof.properCol P j ∈ C₀ := by
  have hLp := Prof.isPaddedInverse_properPaddedInverse P
  have hUc : constantCoeff (unitU m LH jtSeries) = 1 := constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hU'c : constantCoeff (unitU m (antiT LH) jtSeries) = 1 := constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  -- the plus reading of the mate head
  have hX : ∀ i j, ι (kOp (blk LH a a ((Prof.span P) + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) i j) =
      ofPowerSeries ℤ KK (∑ k, ∑ l, π i k * lam k l * q l j) +
        single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
          (γ⁻¹ * (∑ k, π i k * υ k) * (∑ l, ω l * q l j)) := by
    intro i j
    rw [← blk_kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) (by rw [hUc]; exact one_ne_zero) hw cH cH']
    exact residue_head_kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) (by rw [hUc]; exact one_ne_zero) hw cH cH' hH
      (Prof.properPaddedInverse P) hLp (Prof.properPadded_zero_notMem P)
      (Prof.properPadded_last_notMem P) hC hI ι π q lam υ ω γ hP hQ hLr hu hw' hχ hγ i j
  have hsum := head_common_sum hw hF hH h0F h0H hlastF hlastH hK cF cF' cFa cFa' cH cH' cHa cHa'
  choose φ' hφ' using hY
  choose φ'' hφ'' using hZ
  have hres := const_residue_eq ι (X := kOp (blk LH a a ((Prof.span P) + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries))
    (Y := kOp (blk (antiT LH) a a ((Prof.span P) + 1)) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries)) (Z := kOp (blk LF a a ((Prof.span P) + 1))
      (unitU m LF jtSeries) (unitU m (antiT LF) jtSeries) +
      kOp (blk (antiT LF) a a ((Prof.span P) + 1)) (unitU m (antiT LF) jtSeries) (unitU m LF jtSeries))
    hsum.symm _ _ _ _ _ hX (fun i j => (hφ' i j).symm) hφ''
  have hcolrow : ∀ i j, (constantCoeff γ)⁻¹ *
      (∑ k, constantCoeff (π i k) * constantCoeff (υ k)) *
        (∑ l, constantCoeff (ω l) * constantCoeff (q l j)) =
      if i = 0 ∧ j = Fin.last (Prof.span P) then 1 else 0 := by
    intro i j
    have := hres i j
    simp only [map_mul, map_sum, PowerSeries.constantCoeff_inv, PowerSeries.constantCoeff_C] at this
    rw [this]
  -- the first coordinate of the column is `1`
  have hcol0 : ∑ k, constantCoeff (π 0 k) * constantCoeff (υ k) = 1 := by
    have hυ0 : constantCoeff (υ 0) = 1 := by
      have h1 := hu 0
      rw [borderU_a (0 : Fin ((Prof.span P) + 1)) hLp.row_eq_zero (Prof.properPadded_zero_notMem P), map_one]
        at h1
      have := congrArg (fun f => f.coeff 0) h1
      have h2 : (ofPowerSeries ℤ KK (υ 0)).coeff 0 = constantCoeff (υ 0) := by
        simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (υ 0) 0
      rw [h2] at this
      simpa using this.symm
    have hπ : ∀ k, constantCoeff (π 0 k) = if k = 0 then 1 else 0 := by
      intro k
      rw [const_pole_matrix ι (unitU m LH jtSeries) π hP 0 k, mulMat_apply]
      by_cases hk : k = 0
      · subst hk
        simp only [Fin.val_zero, le_refl, if_true, Nat.sub_self, ite_true, coeff_poleSeries]
        have : coeff 0 (unitU m LH jtSeries)⁻¹ = 1 := by
          rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hUc, inv_one]
        rw [this, map_one]
        simp
      · rw [if_neg hk]
        have : ¬ ((k : ℕ) ≤ (0 : Fin ((Prof.span P) + 1))) := by
          intro hh
          exact hk (Fin.ext (by simp at hh ⊢; omega))
        rw [if_neg this]
    simp only [hπ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact hυ0
  have hcol := column_eq_e (constantCoeff γ) hγ
    (fun i => ∑ k, constantCoeff (π i k) * constantCoeff (υ k))
    (fun j => ∑ l, constantCoeff (ω l) * constantCoeff (q l j)) hcolrow hcol0
  have hcol' : ∀ i, ∑ k, constantCoeff (π i k) * constantCoeff (υ k) = e0 (Prof.span P) i := by
    intro i
    rw [hcol i]
    simp [e0, Pi.single_apply]
  have hpb := pole_border_eq_le ι (unitU m LH jtSeries) hUc hU hUi π υ hP hcol'
  refine Prof.profile_support_inclusion P ι c hι hL₀ fun j => ?_
  have h1 : coeff (Prof.properCol P j : ℕ) (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries) =
      borderU (mulMat (Prof.span P) jtSeries) (Prof.properPaddedInverse P) 0 (Prof.properCol P j) := by
    rw [borderU_eq_unitU]; rfl
  rw [h1, hu, ← hagree _ (Nat.lt_succ_iff.mp (Prof.properCol P j).2)]
  have h2 : (ofPowerSeries ℤ KK (υ (Prof.properCol P j))).coeff 0 =
      constantCoeff (υ (Prof.properCol P j)) := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (υ (Prof.properCol P j)) 0
  rw [h2, hpb]

end SkewRestorationClock.Operators
