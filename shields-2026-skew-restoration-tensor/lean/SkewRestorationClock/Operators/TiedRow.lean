/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedRow.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.SpanHeadTwo

/-!
# `lem:span-head`, both readings spanning, with an arbitrary row in the source residue

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "The comparison of two outer products in `lem:span-head` applies with this
common row in place of `e_d^t`."

On the leading interval of `lem:tied` the window is shorter than the cap, so the source residue is
`e ⊗ ρ` for a row `ρ` of the window, not `2 e ⊗ e_w`.  `two_occurrence_final_rho`: two tensors
`A ⊗ B + A' ⊗ B'` summing to a tensor `e ⊗ ρ` whose columns have first coordinate `1`, whose rows have
last coordinate `1`, and with equal series products, have both columns equal to `e`.
`two_occurrence_cols_rho` and `two_reading_poles_rho` carry this to the pole values of the border
vectors of both readings, as `two_occurrence_cols` and `two_reading_poles` do for `ρ = 2 e_w`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon

section Algebra

variable {F : Type*} [Field F] {w : ℕ}

/-- Two columns with the same series product against a row of last coordinate `1` are equal. -/
theorem eq_of_prodCoeff_eq (A A' B : Fin (w + 1) → F) (hBl : B (Fin.last w) = 1)
    (h : ∀ k : Fin (w + 1), prodCoeff A B k = prodCoeff A' B k) : A = A' := by
  classical
  let a : PowerSeries F := PowerSeries.mk fun n => if hn : n < w + 1 then A ⟨n, hn⟩ else 0
  let a' : PowerSeries F := PowerSeries.mk fun n => if hn : n < w + 1 then A' ⟨n, hn⟩ else 0
  let b : PowerSeries F := PowerSeries.mk fun n => if hn : n < w + 1 then B ⟨w - n, by omega⟩ else 0
  have ha : ∀ i : Fin (w + 1), PowerSeries.coeff (i : ℕ) a = A i := fun i => by
    rw [PowerSeries.coeff_mk, dif_pos i.2]
  have ha' : ∀ i : Fin (w + 1), PowerSeries.coeff (i : ℕ) a' = A' i := fun i => by
    rw [PowerSeries.coeff_mk, dif_pos i.2]
  have hb : ∀ j : Fin (w + 1), PowerSeries.coeff (w - (j : ℕ)) b = B j := fun j => by
    have : w - (j : ℕ) < w + 1 := by omega
    simp only [b, PowerSeries.coeff_mk, dif_pos this]
    congr 1
    exact Fin.ext (by simp only; omega)
  have hb0 : PowerSeries.coeff 0 b = 1 := by
    have := hb (Fin.last w)
    rw [Fin.val_last, Nat.sub_self] at this
    rw [this, hBl]
  have hA : A = fun i : Fin (w + 1) => PowerSeries.coeff (i : ℕ) a := funext fun i => (ha i).symm
  have hA' : A' = fun i : Fin (w + 1) => PowerSeries.coeff (i : ℕ) a' :=
    funext fun i => (ha' i).symm
  have hB : B = fun j : Fin (w + 1) => PowerSeries.coeff (w - (j : ℕ)) b :=
    funext fun j => (hb j).symm
  have hk : ∀ k, k ≤ w → PowerSeries.coeff k (a * b) = PowerSeries.coeff k (a' * b) := by
    intro k hk
    have := h ⟨k, by omega⟩
    rw [hA, hA', hB, prodCoeff_series a b (by simpa using hk),
      prodCoeff_series a' b (by simpa using hk)] at this
    exact this
  have hbne : PowerSeries.constantCoeff b ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hb0]; exact one_ne_zero
  have hbinv : b * b⁻¹ = 1 := PowerSeries.mul_inv_cancel b hbne
  have hc : ∀ k, k ≤ w → PowerSeries.coeff k ((a - a') * b) = 0 := by
    intro k hk'
    rw [sub_mul, map_sub, hk k hk', sub_self]
  have hd : ∀ k, k ≤ w → PowerSeries.coeff k (a - a') = 0 := by
    intro k hk'
    have e : a - a' = ((a - a') * b) * b⁻¹ := by
      rw [mul_assoc, hbinv, mul_one]
    rw [e, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hc x.1 (by omega), zero_mul]
  funext i
  have := hd i (by have := i.2; omega)
  rw [map_sub, ha, ha'] at this
  exact sub_eq_zero.mp this

/-- **The two-occurrence step with an arbitrary source row.**  If `A ⊗ B + A' ⊗ B' = e ⊗ ρ`, the
columns have first coordinate `1`, the rows have last coordinate `1`, and the series products
agree, both columns are `e`. -/
theorem two_occurrence_final_rho [CharZero F] (A A' B B' ρ : Fin (w + 1) → F)
    (hA0 : A 0 = 1) (hA'0 : A' 0 = 1) (hBl : B (Fin.last w) = 1) (hB'l : B' (Fin.last w) = 1)
    (hsum : ∀ i j, A i * B j + A' i * B' j = if i = 0 then ρ j else 0)
    (hprod : ∀ k : Fin (w + 1), prodCoeff A B k = prodCoeff A' B' k) :
    A = (fun i => if i = 0 then (1 : F) else 0) ∧ A' = (fun i => if i = 0 then (1 : F) else 0) := by
  classical
  have h2 : (2 : F) ≠ 0 := by exact_mod_cast (two_ne_zero : (2 : ℕ) ≠ 0)
  have hρ : ρ (Fin.last w) = 2 := by
    have := hsum 0 (Fin.last w)
    rw [hA0, hA'0, hBl, hB'l, if_pos rfl] at this
    linear_combination -this
  have hcolsum : ∀ i, A i + A' i = if i = 0 then 2 else 0 := by
    intro i
    have := hsum i (Fin.last w)
    rw [hBl, hB'l, mul_one, mul_one] at this
    rw [this]
    split_ifs with hi
    · exact hρ
    · rfl
  have hoff : ∀ i, i ≠ 0 → ∀ j, A i * (B j - B' j) = 0 := by
    intro i hi j
    have h1 := hsum i j
    have h3 : A' i = -A i := by
      have := hcolsum i
      rw [if_neg hi] at this
      linear_combination this
    rw [if_neg hi, h3] at h1
    linear_combination h1
  by_cases h : ∃ i, i ≠ 0 ∧ A i ≠ 0
  · exfalso
    obtain ⟨i₀, hi₀, hAi₀⟩ := h
    have hBB : B = B' := by
      funext j
      have := hoff i₀ hi₀ j
      have := (mul_eq_zero.mp this).resolve_left hAi₀
      linear_combination this
    subst hBB
    have hAA := eq_of_prodCoeff_eq A A' B hBl hprod
    have := hcolsum i₀
    rw [if_neg hi₀, ← hAA] at this
    have : 2 * A i₀ = 0 := by linear_combination this
    exact hAi₀ ((mul_eq_zero.mp this).resolve_left h2)
  · push Not at h
    have hAe : A = fun i => if i = 0 then (1 : F) else 0 := by
      funext i
      by_cases hi : i = 0
      · subst hi; simpa using hA0
      · rw [if_neg hi]; exact h i hi
    refine ⟨hAe, ?_⟩
    funext i
    by_cases hi : i = 0
    · subst hi; simpa using hA'0
    · rw [if_neg hi]
      have := hcolsum i
      rw [if_neg hi, h i hi] at this
      linear_combination this

end Algebra

/-- The last coordinate of the row of a border vector pair is `1`. -/
theorem row_last_eq_one {w : ℕ} (ι : LambdaField →+* LaurentSeries KK) (U : PowerSeries LambdaField)
    (h0 : PowerSeries.constantCoeff U = 1)
    (q : Fin (w + 1) → Fin (w + 1) → PowerSeries KK) (ω : Fin (w + 1) → PowerSeries KK)
    (hQ : ∀ l j, ι (mulMat w U⁻¹ l j) = ofPowerSeries ℤ KK (q l j))
    (hω1 : PowerSeries.constantCoeff (ω (Fin.last w)) = 1) :
    ∑ l, PowerSeries.constantCoeff (ω l) * PowerSeries.constantCoeff (q l (Fin.last w)) = 1 := by
  rw [Finset.sum_eq_single (Fin.last w)]
  · rw [const_pole_matrix ι U q hQ (Fin.last w) (Fin.last w), mulMat_apply, hω1]
    simp only [le_refl, if_true, Nat.sub_self, coeff_poleSeries]
    have : PowerSeries.coeff 0 U⁻¹ = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0, inv_one]
    rw [this, map_one]
    simp
  · intro l _ hl
    rw [const_pole_matrix ι U q hQ l (Fin.last w), mulMat_apply]
    have : ¬ (((Fin.last w : Fin (w + 1)) : ℕ) ≤ (l : ℕ)) := by
      intro hh
      exact hl (Fin.ext (by simp at hh ⊢; have := l.2; omega))
    rw [if_neg this, mul_zero]
  · simp

/-- **The columns of the two occurrences are `e`, for a source residue `e ⊗ ρ`.** -/
theorem two_occurrence_cols_rho {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    {X Y Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} (hXYZ : X + Y = Z)
    (Up Um : PowerSeries LambdaField)
    (hUp0 : PowerSeries.constantCoeff Up = 1) (hUm0 : PowerSeries.constantCoeff Um = 1)
    (hUp : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Up)))
    (hUpi : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Up⁻¹)))
    (hUm : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Um)))
    (hUmi : ∀ n ≤ w, Regular (ι (PowerSeries.coeff n Um⁻¹)))
    (Lp Lm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (φ φ' φ'' π q π' q' : Fin (w + 1) → Fin (w + 1) → PowerSeries KK)
    (υ ω υ' ω' : Fin (w + 1) → PowerSeries KK)
    (hP : ∀ i k, ι (mulMat w Up⁻¹ i k) = ofPowerSeries ℤ KK (π i k))
    (hQ : ∀ l j, ι (mulMat w Um⁻¹ l j) = ofPowerSeries ℤ KK (q l j))
    (hu : ∀ k, ι (borderU (mulMat w jtSeries) Lp 0 k) = ofPowerSeries ℤ KK (υ k))
    (hw : ∀ l, ι (borderW (mulMat w jtSeries) Lp (Fin.last w) l) = ofPowerSeries ℤ KK (ω l))
    (hP' : ∀ i k, ι (mulMat w Um⁻¹ i k) = ofPowerSeries ℤ KK (π' i k))
    (hQ' : ∀ l j, ι (mulMat w Up⁻¹ l j) = ofPowerSeries ℤ KK (q' l j))
    (hu' : ∀ k, ι (borderU (mulMat w jtSeries) Lm 0 k) = ofPowerSeries ℤ KK (υ' k))
    (hw' : ∀ l, ι (borderW (mulMat w jtSeries) Lm (Fin.last w) l) = ofPowerSeries ℤ KK (ω' l))
    (hυ0 : PowerSeries.constantCoeff (υ 0) = 1) (hυ0' : PowerSeries.constantCoeff (υ' 0) = 1)
    (hω1 : PowerSeries.constantCoeff (ω (Fin.last w)) = 1)
    (hω1' : PowerSeries.constantCoeff (ω' (Fin.last w)) = 1)
    (hX : ∀ i j, ι (X i j) = ofPowerSeries ℤ KK (φ i j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK ((∑ k, π i k * υ k) * (∑ l, ω l * q l j)))
    (hY : ∀ i j, ι (Y i j) = ofPowerSeries ℤ KK (φ' i j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK ((∑ k, π' i k * υ' k) * (∑ l, ω' l * q' l j)))
    (ρ : Fin (w + 1) → KK)
    (hZ : ∀ i j, ι (Z i j) = ofPowerSeries ℤ KK (φ'' i j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK (PowerSeries.C (if i = 0 then ρ j else 0)))
    (hG : ∀ n ≤ w, PowerSeries.coeff n (poleSeries ι (unitU w Lp jtSeries) *
        poleSeries ι (unitU w (antiT Lp) jtSeries)) =
      PowerSeries.coeff n (poleSeries ι (unitU w Lm jtSeries) *
        poleSeries ι (unitU w (antiT Lm) jtSeries))) :
    (∀ i, ∑ k, PowerSeries.constantCoeff (π i k) * PowerSeries.constantCoeff (υ k) =
      if i = 0 then 1 else 0) ∧
    (∀ i, ∑ k, PowerSeries.constantCoeff (π' i k) * PowerSeries.constantCoeff (υ' k) =
      if i = 0 then 1 else 0) := by
  have hres := const_residue_eq2 ι hXYZ φ _ φ' _ φ'' _ hX hY hZ
  set colp : Fin (w + 1) → KK := fun i =>
    ∑ k, PowerSeries.constantCoeff (π i k) * PowerSeries.constantCoeff (υ k) with hcp
  set rowp : Fin (w + 1) → KK := fun j =>
    ∑ l, PowerSeries.constantCoeff (ω l) * PowerSeries.constantCoeff (q l j) with hrp
  set colm : Fin (w + 1) → KK := fun i =>
    ∑ k, PowerSeries.constantCoeff (π' i k) * PowerSeries.constantCoeff (υ' k) with hcm
  set rowm : Fin (w + 1) → KK := fun j =>
    ∑ l, PowerSeries.constantCoeff (ω' l) * PowerSeries.constantCoeff (q' l j) with hrm
  have hsum : ∀ i j, colp i * rowp j + colm i * rowm j = if i = 0 then ρ j else 0 := by
    intro i j
    have := hres i j
    simp only [map_mul, map_sum, PowerSeries.constantCoeff_C] at this
    simpa [hcp, hrp, hcm, hrm, Finset.sum_mul, Finset.mul_sum] using this
  have hc0p : colp 0 = 1 := col0_eq_one ι Up hUp0 π υ hP hυ0
  have hc0m : colm 0 = 1 := col0_eq_one ι Um hUm0 π' υ' hP' hυ0'
  have hrlp : rowp (Fin.last w) = 1 := row_last_eq_one ι Um hUm0 q ω hQ hω1
  have hrlm : rowm (Fin.last w) = 1 := row_last_eq_one ι Up hUp0 q' ω' hQ' hω1'
  have hprod := Pi_eq (w := w) (poleSeries ι Up) (poleSeries ι Um)
    (poleSeries ι (unitU w Lp jtSeries)) (poleSeries ι (unitU w (antiT Lp) jtSeries))
    (poleSeries ι (unitU w Lm jtSeries)) (poleSeries ι (unitU w (antiT Lm) jtSeries)) hG
    colp colm rowp rowm
    (fun i => col_eq_series ι Up hUp0 hUp hUpi Lp π υ hP hu i)
    (fun j => row_eq_series ι Um hUm0 hUm hUmi Lp q ω hQ hw j)
    (fun i => col_eq_series ι Um hUm0 hUm hUmi Lm π' υ' hP' hu' i)
    (fun j => row_eq_series ι Up hUp0 hUp hUpi Lm q' ω' hQ' hw' j)
  have := two_occurrence_final_rho colp colm rowp rowm ρ hc0p hc0m hrlp hrlm hsum hprod
  exact ⟨fun i => congrFun this.1 i, fun i => congrFun this.2 i⟩

/-- The constant coefficient of the border vector of a board omitting row `w`, at `w`. -/
theorem const_border_last {w : ℕ} (ι : LambdaField →+* LaurentSeries KK)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (hl : Fin.last w ∉ I)
    (ω : Fin (w + 1) → PowerSeries KK)
    (hw : ∀ l, ι (borderW (mulMat w jtSeries) L (Fin.last w) l) = ofPowerSeries ℤ KK (ω l)) :
    constantCoeff (ω (Fin.last w)) = 1 := by
  have h1 := hw (Fin.last w)
  rw [borderW_b (Fin.last w) hL.col_eq_zero hl, map_one] at h1
  have := congrArg (fun f => f.coeff 0) h1
  have h2 : (ofPowerSeries ℤ KK (ω (Fin.last w))).coeff 0 = constantCoeff (ω (Fin.last w)) := by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (ω (Fin.last w)) 0
  rw [h2] at this
  simpa using this.symm

/-- **The pole values of both readings' border vectors**, for a source residue `e ⊗ ρ`. -/
theorem two_reading_poles_rho {m a w : ℕ} (hw0 : 0 < w) (hw : a + (w + 1) ≤ m + 1)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH CH' IH' : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (hH' : IsPaddedInverse (mulMat m jtSeries) (antiT LH) CH' IH')
    (h0H : (0 : Fin (m + 1)) ∉ CH) (h0H' : (0 : Fin (m + 1)) ∉ CH')
    (cH : IsCut LH a) (cH' : IsCut LH (a + (w + 1)))
    (cHa : IsCut (antiT LH) a) (cHa' : IsCut (antiT LH) (a + (w + 1)))
    {Lp Lm : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {Cp Ip Cm Im : Finset (Fin (w + 1))}
    (hLp : IsPaddedInverse (mulMat w jtSeries) Lp Cp Ip) (h0p : (0 : Fin (w + 1)) ∉ Cp)
    (hlp : Fin.last w ∉ Ip)
    (hLm : IsPaddedInverse (mulMat w jtSeries) Lm Cm Im) (h0m : (0 : Fin (w + 1)) ∉ Cm)
    (hlm : Fin.last w ∉ Im)
    (hCp : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH) = insert 0 Cp)
    (hIp : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH) = insert (Fin.last w) Ip)
    (hCm : (Finset.univ.filter fun j => winEmb a w hw j ∈ CH') = insert 0 Cm)
    (hIm : (Finset.univ.filter fun j => winEmb a w hw j ∈ IH') = insert (Fin.last w) Im)
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw0⟩ c p)
    (hχp : ι (borderChi (mulMat w jtSeries) Lp 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK))
    (hχm : ι (borderChi (mulMat w jtSeries) Lm 0 (Fin.last w)) =
      HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK))
    (hχeq : coeff w (valueV w Lp jtSeries) = coeff w (valueV w Lm jtSeries))
    (hUp : ∀ n ≤ w, Regular (ι (coeff n (unitU m LH jtSeries))))
    (hUm : ∀ n ≤ w, Regular (ι (coeff n (unitU m (antiT LH) jtSeries))))
    {Z : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    (hsum : kOp (blk LH a a (w + 1)) (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) +
      kOp (blk (antiT LH) a a (w + 1)) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) = Z)
    (ρ : Fin (w + 1) → KK)
    (hZ : ∀ i j, ∃ φ : PowerSeries KK, ι (Z i j) = ofPowerSeries ℤ KK φ +
      HahnSeries.single (-1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK
        (PowerSeries.C (if i = 0 then ρ j else 0))) :
    (∀ s : Fin (w + 1), (ι (borderU (mulMat w jtSeries) Lp 0 s)).coeff 0 =
      (ι (coeff (s : ℕ) (unitU m LH jtSeries))).coeff 0) ∧
    (∀ s : Fin (w + 1), (ι (borderU (mulMat w jtSeries) Lm 0 s)).coeff 0 =
      (ι (coeff (s : ℕ) (unitU m (antiT LH) jtSeries))).coeff 0) := by
  have hUc : constantCoeff (unitU m LH jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)
  have hUc' : constantCoeff (unitU m (antiT LH) jtSeries) = 1 :=
    constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')
  have hUi := regular_inv_coeff_le ι _ hUc w hUp
  have hUmi := regular_inv_coeff_le ι _ hUc' w hUm
  have hjt : ∀ j : ℕ, Regular (ι (coeff j jtSeries)) := regular_jt_coeff ι _ c hι
  have hMjt : ∀ i j : Fin (w + 1), Regular (ι (mulMat w jtSeries i j)) := by
    intro i j
    rw [mulMat_jtSeries_apply, hι]
    exact regular_of_expand _ _ _
  have hLpreg := paddedInv_regular_window hw0 ι c hι hLp h0p
  have hLmreg := paddedInv_regular_window hw0 ι c hι hLm h0m
  choose π hπ using fun i k => regular_mulMat_entries (N := w) ι _ hUi i k
  choose q hq using fun i k => regular_mulMat_entries (N := w) ι _ hUmi i k
  choose π' hπ' using fun i k => regular_mulMat_entries (N := w) ι _ hUmi i k
  choose q' hq' using fun i k => regular_mulMat_entries (N := w) ι _ hUi i k
  choose lam hlam using fun k l => hLpreg k l
  choose lam' hlam' using fun k l => hLmreg k l
  choose υ hυ using fun k => regular_borderU ι Lp hLpreg (fun j => hjt j) k
  choose ω hω using fun l => regular_borderW ι (Fin.last w) Lp hLpreg hMjt l
  choose υ' hυ' using fun k => regular_borderU ι Lm hLmreg (fun j => hjt j) k
  choose ω' hω' using fun l => regular_borderW ι (Fin.last w) Lm hLmreg hMjt l
  have hUcne : constantCoeff (unitU m LH jtSeries) ≠ 0 := by rw [hUc]; exact one_ne_zero
  have hUcne' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [hUc']; exact one_ne_zero
  have hX : ∀ i j, ι (kOp (blk LH a a (w + 1)) (unitU m LH jtSeries)
      (unitU m (antiT LH) jtSeries) i j) = ofPowerSeries ℤ KK
        (∑ k, ∑ l, π i k * lam k l * q l j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK ((∑ k, π i k * υ k) * (∑ l, ω l * q l j)) := by
    intro i j
    rw [← blk_kOp LH _ _ hUcne hw cH cH']
    have := residue_head_kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries) hUcne hw cH cH'
      hH Lp hLp h0p hlp hCp hIp ι π q lam υ ω 1 (fun i k => (hπ i k).symm)
      (fun i k => (hq i k).symm) (fun k l => (hlam k l).symm) (fun k => (hυ k).symm)
      (fun l => (hω l).symm) hχp one_ne_zero i j
    rw [this, inv_one, one_mul]
  have hY : ∀ i j, ι (kOp (blk (antiT LH) a a (w + 1)) (unitU m (antiT LH) jtSeries)
      (unitU m LH jtSeries) i j) = ofPowerSeries ℤ KK
        (∑ k, ∑ l, π' i k * lam' k l * q' l j) + HahnSeries.single (-1 : ℤ) (1 : KK) *
          ofPowerSeries ℤ KK ((∑ k, π' i k * υ' k) * (∑ l, ω' l * q' l j)) := by
    intro i j
    rw [← blk_kOp (antiT LH) _ _ hUcne' hw cHa cHa']
    have := residue_head_kOp (antiT LH) (unitU m (antiT LH) jtSeries) (unitU m LH jtSeries) hUcne'
      hw cHa cHa' hH' Lm hLm h0m hlm hCm hIm ι π' q' lam' υ' ω' 1 (fun i k => (hπ' i k).symm)
      (fun i k => (hq' i k).symm) (fun k l => (hlam' k l).symm) (fun k => (hυ' k).symm)
      (fun l => (hω' l).symm) hχm one_ne_zero i j
    rw [this, inv_one, one_mul]
  choose φ'' hφ'' using hZ
  -- the pole series of the component gauges
  have hH0 : constantCoeff jtSeries ≠ 0 := by rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hG0 := common_G hLp hLm hlp hlm hH0 hχeq (exists_letter_derivation w)
  obtain ⟨hLp', h0p', -⟩ := board_antiT hLp h0p hlp
  obtain ⟨hLm', h0m', -⟩ := board_antiT hLm h0m hlm
  have hLpreg' := paddedInv_regular_window hw0 ι c hι hLp' h0p'
  have hLmreg' := paddedInv_regular_window hw0 ι c hι hLm' h0m'
  have h1 : ∀ n ≤ w, Regular (ι (coeff n (unitU w Lp jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLpreg (fun j => hjt j) n (by omega)
  have h2 : ∀ n ≤ w, Regular (ι (coeff n (unitU w (antiT Lp) jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLpreg' (fun j => hjt j) n (by omega)
  have h3 : ∀ n ≤ w, Regular (ι (coeff n (unitU w Lm jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLmreg (fun j => hjt j) n (by omega)
  have h4 : ∀ n ≤ w, Regular (ι (coeff n (unitU w (antiT Lm) jtSeries))) := fun n hn =>
    regular_unitU ι _ jtSeries hLmreg' (fun j => hjt j) n (by omega)
  have hG : ∀ n ≤ w, coeff n (poleSeries ι (unitU w Lp jtSeries) *
        poleSeries ι (unitU w (antiT Lp) jtSeries)) =
      coeff n (poleSeries ι (unitU w Lm jtSeries) *
        poleSeries ι (unitU w (antiT Lm) jtSeries)) := by
    intro n hn
    rw [← poleSeries_mul_le ι _ _ w h1 h2 hn, ← poleSeries_mul_le ι _ _ w h3 h4 hn,
      coeff_poleSeries, coeff_poleSeries]
    have := hG0 n hn
    unfold gOf at this
    rw [mul_comm (unitU w (antiT Lp) jtSeries), mul_comm (unitU w (antiT Lm) jtSeries)] at this
    rw [this]
  have hcols := two_occurrence_cols_rho ι hsum (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)
    hUc hUc' hUp hUi hUm hUmi Lp Lm _ _ φ'' π q π' q' υ ω υ' ω'
    (fun i k => (hπ i k).symm) (fun i k => (hq i k).symm) (fun k => (hυ k).symm)
    (fun l => (hω l).symm) (fun i k => (hπ' i k).symm) (fun i k => (hq' i k).symm)
    (fun k => (hυ' k).symm) (fun l => (hω' l).symm)
    (const_border_zero ι hLp h0p υ (fun k => (hυ k).symm))
    (const_border_zero ι hLm h0m υ' (fun k => (hυ' k).symm))
    (const_border_last ι hLp hlp ω (fun l => (hω l).symm))
    (const_border_last ι hLm hlm ω' (fun l => (hω' l).symm))
    hX hY ρ (fun i j => hφ'' i j) hG
  have hcolp : ∀ i, ∑ k, constantCoeff (π i k) * constantCoeff (υ k) = e0 w i := by
    intro i; rw [hcols.1 i]; simp [e0, Pi.single_apply]
  have hcolm : ∀ i, ∑ k, constantCoeff (π' i k) * constantCoeff (υ' k) = e0 w i := by
    intro i; rw [hcols.2 i]; simp [e0, Pi.single_apply]
  have hpb := pole_border_eq_le ι (unitU m LH jtSeries) hUc hUp hUi π υ
    (fun i k => (hπ i k).symm) hcolp
  have hpb' := pole_border_eq_le ι (unitU m (antiT LH) jtSeries) hUc' hUm hUmi π' υ'
    (fun i k => (hπ' i k).symm) hcolm
  have hcz : ∀ (ψ : PowerSeries KK), (ofPowerSeries ℤ KK ψ).coeff 0 = constantCoeff ψ := fun ψ => by
    simpa using HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) ψ 0
  refine ⟨fun s => ?_, fun s => ?_⟩
  · rw [← hυ s, hcz, hpb]
  · rw [← hυ' s, hcz, hpb']

end SkewRestorationClock.Operators
