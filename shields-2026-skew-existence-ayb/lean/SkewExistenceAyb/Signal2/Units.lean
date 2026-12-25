/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.Gauss

/-!
# Each proper input and output is a Gauss unit

`subsec:coefficient` of `shields-2026-skew-existence-ayb.tex`: each individual proper input or
output of a connected word has Gauss valuation zero at every rational prime if it is nonzero.
The same holds for the monic `χ`.  In `subsec:alternating` this excludes a proportionality with
unequal positive weights.
-/

namespace SkewExistenceAyb.Signal2

open Finset Matrix MvPolynomial SkewGluing SkewRestorationClock.Words
open SkewCofactorIndependence SkewCoframeRigidity.Coframe SkewCoframeRigidity.RowCap
open SkewExistenceAyb.Coefficient

/-! ## Closure of the unit property -/

theorem gaussUnit_one : GaussUnit 1 :=
  ⟨1, 1, fun ℓ hℓ => by
      have : Fact ℓ.Prime := ⟨hℓ⟩
      rw [map_one]; exact one_ne_zero,
    fun ℓ hℓ => by
      have : Fact ℓ.Prime := ⟨hℓ⟩
      rw [map_one]; exact one_ne_zero, one_mul _⟩

theorem gaussUnit_mul {x y : HField} (hx : GaussUnit x) (hy : GaussUnit y) :
    GaussUnit (x * y) := by
  obtain ⟨n, d, hn, hd, e⟩ := hx
  obtain ⟨n', d', hn', hd', e'⟩ := hy
  refine ⟨n * n', d * d', fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [map_mul]; exact mul_ne_zero (hn ℓ hℓ) (hn' ℓ hℓ)
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [map_mul]; exact mul_ne_zero (hd ℓ hℓ) (hd' ℓ hℓ)
  · simp only [map_mul]
    rw [← e, ← e']
    ring

theorem gaussUnit_inv {x : HField} (hx : GaussUnit x) : GaussUnit x⁻¹ := by
  have x0 := hx.ne_zero
  obtain ⟨n, d, hn, hd, e⟩ := hx
  exact ⟨d, n, hd, hn, by rw [← e, inv_mul_cancel_left₀ x0]⟩

theorem gaussUnit_div {x y : HField} (hx : GaussUnit x) (hy : GaussUnit y) :
    GaussUnit (x / y) := by
  rw [div_eq_mul_inv]
  exact gaussUnit_mul hx (gaussUnit_inv hy)

theorem gaussUnit_sign {x : HField} (hx : GaussUnit x) (s : ℤˣ) : GaussUnit ((s : ℤ) * x) := by
  rcases Int.units_eq_one_or s with h | h
  · rwa [h, Units.val_one, Int.cast_one, one_mul]
  · rw [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact hx.neg

/-! ## Sorted minors -/

/-- The minor of the complete letters on the rows `x` and the columns `y`. -/
noncomputable def minor {n : ℕ} (x y : Fin n → ℕ) : Lambda :=
  (Matrix.of fun i j => hh ((x i : ℤ) - y j)).det

private theorem minor_eq_zero {n : ℕ} {x y : Fin n → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    {i : Fin n} (c : x i < y i) : minor x y = 0 := by
  rw [minor, det_apply]
  refine sum_eq_zero fun σ _ => ?_
  have : ∃ b, i ≤ b ∧ σ b ≤ i := by
    by_contra q
    push Not at q
    have sub : (Ici i).image σ ⊆ Ioi i := by
      intro a ha
      obtain ⟨b, hb, rfl⟩ := mem_image.mp ha
      exact mem_Ioi.mpr (q b (mem_Ici.mp hb))
    have := card_le_card sub
    rw [card_image_of_injective _ σ.injective, Fin.card_Ici, Fin.card_Ioi] at this
    have := i.isLt
    omega
  obtain ⟨b, ib, bi⟩ := this
  have lt : x (σ b) < y b := (hx.monotone bi).trans_lt (c.trans_le (hy.monotone ib))
  have z : (hh ((x (σ b) : ℤ) - y b) : Lambda) = 0 := hh_of_neg (by omega)
  rw [prod_eq_zero (mem_univ b) (by rw [of_apply, z]), smul_zero]

/-- **A nonzero sorted minor is a Gauss unit**: the fit in order has the least sum of squared
index differences, and it alone. -/
theorem gaussUnit_minor {n : ℕ} {x y : Fin n → ℕ} (hx : StrictMono x) (hy : StrictMono y)
    (ne : minor x y ≠ 0) : GaussUnit (algebraMap Lambda HField (minor x y)) := by
  have le : ∀ i, y i ≤ x i := fun i => by
    by_contra c
    exact ne (minor_eq_zero hx hy (not_le.mp c))
  have e : (board (fun i => (x i : ℤ)) fun i => (y i : ℤ))
      = Matrix.of fun i j => hh ((x i : ℤ) - y j) := by
    ext i j
    simp only [board, of_apply, complete_eq_hh]
  obtain ⟨d, hd⟩ := board_lm_initial (x := fun i => (x i : ℤ)) (y := fun i => (y i : ℤ))
    (fun a b h => Int.ofNat_lt.mpr (hx h)) (fun a b h => Int.ofNat_lt.mpr (hy h))
    (fun i => Int.ofNat_le.mpr (le i))
  rw [e] at hd
  obtain ⟨a, ea⟩ : (minor x y : CompleteRing) ∈ integral :=
    det_integral _ fun i j => by rw [of_apply]; exact hh_integral _
  have one : (minor x y : CompleteRing).coeff d = 1 := by
    have c := congrArg (fun p : CompleteRing => p.coeff d) hd
    simp only [Base.initialForm, coeff_weightedHomogeneousComponent, coeff_monomial,
      ite_eq_left] at c
    split_ifs at c
    · exact c
    · exact absurd c zero_ne_one
  have ad : a.coeff d = 1 := by
    have c : (integerLift a).coeff d = 1 := by rw [ea]; exact one
    change (MvPolynomial.map (Int.castRingHom ℚ) a).coeff d = 1 at c
    rw [MvPolynomial.coeff_map] at c
    exact Int.cast_injective (α := ℚ) (by rw [Int.cast_one]; exact c)
  refine ⟨a, 1, fun ℓ hℓ z => ?_, fun ℓ hℓ => ?_, ?_⟩
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have c := congrArg (fun p : MvPolynomial ℕ+ (ZMod ℓ) => p.coeff d) z
    simp only [MvPolynomial.coeff_map, ad, map_one] at c
    exact one_ne_zero c
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    rw [map_one]; exact one_ne_zero
  · rw [map_one, map_one, mul_one, ea]

/-! ## Inputs, outputs and the monic -/

variable {D : Diagram}

theorem gaussUnit_properDet (S : Seats D) :
    GaussUnit (algebraMap Lambda HField S.properDet) := by
  have e : minor S.properX S.properY = S.properDet := by
    rw [← S.det_properMatrix]
    rfl
  rw [← e]
  exact gaussUnit_minor S.properX_mono S.properY_mono (e ▸ S.properDet_ne_zero)

/-- **A nonzero proper input is a Gauss unit**: the replaced-column minor. -/
theorem gaussUnit_uA (hD : IsConnectedSkew D) {r : ℕ} (ne : uA hD r ≠ 0) :
    GaussUnit (uA hD r) := by
  obtain ⟨S⟩ := nonempty_seats hD
  rw [uA_eq_cleared hD S] at ne ⊢
  refine gaussUnit_div ?_ (gaussUnit_properDet S)
  have cne : clearedNum S r ≠ 0 := fun z => ne (by rw [z, map_zero, zero_div])
  unfold clearedNum at cne ⊢
  split_ifs at cne ⊢ with r0
  · exact gaussUnit_properDet S
  obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero cne
  have yj : S.y j.succ = r := by
    by_contra c
    exact hj (ite_eq_right c)
  have only : (∑ k, if S.y k.succ = r then S.numer k else 0) = S.numer j := by
    rw [sum_eq_single j, ite_eq_left yj]
    · intro k _ kj
      exact ite_eq_right fun c =>
        kj (Fin.succ_injective _ (S.y_mono.injective (c.trans yj.symm)))
    · exact fun c => absurd (mem_univ j) c
  rw [only] at cne ⊢
  set y' : Fin S.rows → ℕ := fun k => S.y (j.succ.succAbove k) with hy'
  have cramer : (S.properMatrix.adjugate *ᵥ S.forcing) j
      = (S.properMatrix.updateCol j S.forcing).det := by
    rw [← cramer_eq_adjugate_mulVec, cramer_apply]
  have perm : S.properMatrix.updateCol j S.forcing
      = (Matrix.of fun a b => hh ((S.properX a : ℤ) - y' b)).submatrix id j.cycleRange := by
    ext a b
    rw [updateCol_apply, submatrix_apply, of_apply, id_eq]
    split_ifs with c
    · subst c
      have : NeZero S.rows := ⟨b.pos.ne'⟩
      have : y' (b.cycleRange b) = 0 := by
        simp only [hy', Fin.cycleRange_self,
          Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero b)]
        exact S.y_zero
      rw [this, Nat.cast_zero, sub_zero, Seats.forcing, ← hh_natCast]
    · have : y' (j.cycleRange b) = S.properY b := by
        have key : j.succ.succAbove (j.cycleRange b) = b.succ := by
          rcases lt_or_gt_of_ne c with l | g
          · have v : (j.cycleRange b).val = b.val + 1 := by
              rw [Fin.coe_cycleRange_of_lt l]
            rw [Fin.succAbove_of_castSucc_lt]
            · exact Fin.ext (by rw [Fin.val_castSucc, v, Fin.val_succ])
            · rw [Fin.lt_def, Fin.val_castSucc, v, Fin.val_succ]
              have := Fin.lt_def.mp l
              omega
          · rw [Fin.cycleRange_of_gt g, Fin.succAbove_of_le_castSucc]
            rw [Fin.le_def, Fin.val_castSucc, Fin.val_succ]
            have := Fin.lt_def.mp g
            omega
        simp only [hy', key]
        rfl
      rw [this]
      rfl
  have value : S.numer j = -((j.cycleRange.sign : ℤ) * minor S.properX y') := by
    rw [Seats.numer, Pi.neg_apply, cramer, perm, det_permute', minor]
  have mne : minor S.properX y' ≠ 0 := fun z => cne (by rw [value, z, mul_zero, neg_zero])
  have g := gaussUnit_minor S.properX_mono
    (S.y_mono.comp (Fin.strictMono_succAbove j.succ)) mne
  rw [value, map_neg, map_mul, map_intCast]
  exact (gaussUnit_sign g _).neg

/-- **A nonzero proper output is a Gauss unit**: the minor with the extra test. -/
theorem gaussUnit_vA (hD : IsConnectedSkew D) {r : ℕ} (ne : vA hD r ≠ 0) :
    GaussUnit (vA hD r) := by
  obtain ⟨S⟩ := nonempty_seats hD
  set φ := algebraMap Lambda HField with hφ
  set x' : Fin (S.rows + 1) → ℕ := Fin.snoc S.properX r with hx'
  set M : Matrix (Fin (S.rows + 1)) (Fin (S.rows + 1)) Lambda :=
    Matrix.of fun i j => hh ((x' i : ℤ) - S.y j) with hM
  set w : Fin (S.rows + 1) → HField := fun j => uA hD (S.y j) with hw
  have row : ∀ i, (M.map φ *ᵥ w) i = vA hD (x' i) := fun i =>
    (S.heat_eq_sum (isInput_uA hD).support (x' i)).symm
  have hMw : M.map φ *ᵥ w = Pi.single (Fin.last S.rows) (vA hD r) := by
    funext i
    rw [row]
    induction i using Fin.lastCases with
    | last => rw [Pi.single_eq_same, hx', Fin.snoc_last]
    | cast i =>
      rw [Pi.single_eq_of_ne (Fin.castSucc_lt_last i).ne, hx', Fin.snoc_castSucc]
      exact vA_test hD (S.mem_boundaryX.mpr ⟨_, rfl⟩) (S.properX_lt i).ne
  have cof : (M.map φ).adjugate 0 (Fin.last S.rows)
      = (-1) ^ S.rows * φ S.properDet := by
    rw [adjugate_fin_succ_eq_det_submatrix, Fin.val_last, Fin.val_zero, add_zero,
      Fin.succAbove_last, Fin.succAbove_zero]
    have : (M.map φ).submatrix Fin.castSucc Fin.succ = S.properMatrix.map φ := by
      ext i j
      rw [submatrix_apply, map_apply, map_apply, hM, of_apply, hx', Fin.snoc_castSucc]
      rfl
    rw [this, ← S.det_properMatrix, RingHom.map_det]
    rfl
  have solve : φ M.det = (-1) ^ S.rows * φ S.properDet * vA hD r := by
    have h := congrFun (congrArg ((M.map φ).adjugate *ᵥ ·) hMw) 0
    rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, Pi.smul_apply, smul_eq_mul,
      mulVec_single, Pi.smul_apply, col_apply, cof, op_smul_eq_mul] at h
    have w0 : w 0 = 1 := by simp only [hw, S.y_zero, uA_zero]
    rw [w0, mul_one] at h
    rw [RingHom.map_det]
    exact h
  have Mne : M.det ≠ 0 := fun z => by
    rw [z, map_zero] at solve
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      S.properDet_map_ne_zero) ne solve.symm
  have inj : Function.Injective x' := by
    intro a b ab
    by_contra c
    exact Mne (det_zero_of_row_eq c (funext fun j => by simp only [hM, of_apply, ab]))
  set σ := Tuple.sort x' with hσ
  have mono : StrictMono (x' ∘ σ) :=
    (Tuple.monotone_sort x').strictMono_of_injective (inj.comp σ.injective)
  have sorted : minor (x' ∘ σ) S.y = (σ.sign : ℤ) * M.det := by
    rw [← det_permute]
    rfl
  have mne : minor (x' ∘ σ) S.y ≠ 0 := by
    rw [sorted]
    exact mul_ne_zero (by rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]) Mne
  have g := gaussUnit_sign (gaussUnit_minor mono S.y_mono mne) σ.sign
  have back : ((σ.sign : ℤ) : HField) * φ (minor (x' ∘ σ) S.y) = φ M.det := by
    rw [sorted, map_mul, map_intCast, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, Int.cast_one, one_mul]
  rw [back] at g
  have value : vA hD r = (((-1 : ℤˣ) ^ S.rows : ℤˣ) : ℤ) * (φ M.det / φ S.properDet) := by
    rw [solve, mul_right_comm, mul_div_assoc, div_self S.properDet_map_ne_zero, mul_one,
      ← mul_assoc]
    push_cast
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [value]
  exact gaussUnit_sign (gaussUnit_div g (gaussUnit_properDet S)) _

/-- The monic is a Gauss unit. -/
theorem gaussUnit_chi (hD : IsConnectedSkew D) : GaussUnit (chi hD) := by
  rw [← vA_span hD]
  exact gaussUnit_vA hD (by rw [vA_span hD]; exact chi_ne_zero hD)

/-! ## Unequal positive weights -/

/-- Two quantities which are each zero or a Gauss unit are proportional with unequal positive
weights only if both vanish. -/
theorem eq_zero_of_weights {x y : HField} (hx : x ≠ 0 → GaussUnit x) (hy : y ≠ 0 → GaussUnit y)
    {a b : ℕ} (a0 : 0 < a) (b0 : 0 < b) (ab : a ≠ b) (e : (a : HField) * x = (b : HField) * y) :
    x = 0 ∧ y = 0 := by
  have an : (a : HField) ≠ 0 := Nat.cast_ne_zero.mpr a0.ne'
  have bn : (b : HField) ≠ 0 := Nat.cast_ne_zero.mpr b0.ne'
  by_cases x0 : x = 0
  · refine ⟨x0, ?_⟩
    rw [x0, mul_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left bn
  by_cases y0 : y = 0
  · rw [y0, mul_zero] at e
    exact absurd ((mul_eq_zero.mp e).resolve_left an) x0
  have q : y = algebraMap ℚ HField (a / b) * x := by
    rw [map_div₀, map_natCast, map_natCast, div_mul_eq_mul_div, eq_div_iff bn, e, mul_comm]
  rcases (hx x0).ratio_eq_one_or (hy y0) _ q with h | h
  · rw [div_eq_one_iff_eq (by exact_mod_cast b0.ne')] at h
    exact absurd (by exact_mod_cast h) ab
  · have : (0 : ℚ) ≤ a / b := by positivity
    rw [h] at this
    exact absurd this (by norm_num)

end SkewExistenceAyb.Signal2
