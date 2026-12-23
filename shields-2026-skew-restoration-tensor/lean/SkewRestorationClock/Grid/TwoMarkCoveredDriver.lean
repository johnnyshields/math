/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/TwoMarkCoveredDriver.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2Direction
import SkewRestorationClock.Grid.PrivateBands

/-!
# The first covered driver

The covered case of `eq:connection` applies the whole-interval kernel formula of
`lem:private-return` to the numerator of `eq:lifts`. The column bound of `lem:strip`
eliminates the positive grid shifts of this numerator, including in the closing head.
This is an action on the full compensated input, not on the polynomial head alone.
-/

namespace SkewRestorationClock.Grid

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Compensation

variable {K : Type*} [Field K]

private theorem first_head_later_nonpivot_entry {m p w M i c : ℕ}
    {P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hm : m = M * p + w) (hM : 0 < M) (hw : w < p) (hS : StripBounds P T p w M)
    (hi : i ≤ w) (hc : p ≤ c) (hphase : c % p ≠ w) :
    Operators.ext T (p + i) (p + c) = 0 := by
  have hp : 0 < p := by omega
  have hq : 1 ≤ c / p := Nat.div_pos hc hp
  have hMp : 0 < M * p := Nat.mul_pos hM hp
  have hdiv : (p + c) / p = c / p + 1 := by
    rw [show p + c = c + 1 * p by rw [one_mul, Nat.add_comm], Nat.add_mul_div_right _ _ hp]
  have hmod : (p + c) % p = c % p := by
    rw [show p + c = c + 1 * p by rw [one_mul, Nat.add_comm], Nat.add_mul_mod_self_right]
  refine hS.colK _ _ (by omega) (by rw [hmod]; exact hphase) ?_
  rw [hdiv]
  have hb := Nat.mul_le_mul_right p (show 2 ≤ c / p + 1 by omega)
  rw [two_mul] at hb
  omega

/-- Every positive grid shift of the nonpivot numerator misses the first trial head.
There is no strict upper bound on the shift index, so this includes the closing head. -/
theorem trial_shifted_nonpivot_head_zero {m p w M j : ℕ}
    {P T : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    (hm : m = M * p + w) (hM : 0 < M) (hw : w < p) (hS : StripBounds P T p w M)
    (hj : 1 ≤ j) (b : Fin (w + 1) → K) (hb : b (Fin.last w) = 0) :
    blk T p (p + j * p) (w + 1) *ᵥ b = 0 := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hcw : (c : ℕ) = w
  · have hlast : c = Fin.last w := Fin.ext hcw
    rw [hlast, hb, mul_zero]
  · have hc : (c : ℕ) < p := by have := c.2; omega
    have hphase : (j * p + (c : ℕ)) % p ≠ w := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]
      exact hcw
    have hge := Nat.mul_le_mul_right p hj
    rw [show blk T p (p + j * p) (w + 1) i c =
      Operators.ext T (p + i) (p + (j * p + (c : ℕ))) by
        change Operators.ext T (p + i) (p + j * p + c) = _
        rw [Nat.add_assoc]]
    rw [first_head_later_nonpivot_entry hm hM hw hS (Nat.lt_succ_iff.mp i.2)
      (by rw [one_mul] at hge; omega) hphase, zero_mul]

/-- The whole-interval formula preserves all the first head's nonpivot kernel columns.
Only the opposite ratio needs grid support through the whole. The current ratio is used below `p`. -/
theorem first_covered_kernel_nonpivot {m p w M l : ℕ}
    {H UH UT UH' UT' R R' : K⟦X⟧}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {large : ℕ → ℕ → Prop}
    (hm : m = M * p + w) (hw : w < p)
    (hPR : PrivateReturn H UH UT UH' UT' R R' LH LT p w large)
    (hS : StripBounds (projOpOf LT H UT) (kOp LT UT UT') p w M)
    (hl : large 1 l) (hwin : p + (l * p + w + 1) ≤ m + 1)
    (hR : AgreeBelow p R 1) (hR'0 : constantCoeff R' = 1)
    (hR' : GriddedBelow p (l * p + w + 1) R')
    (i j : Fin (w + 1)) (hj : (j : ℕ) < w) :
    blk (kOp LH UH UH') p p (w + 1) i j = blk (kOp LT UT UT') p p (w + 1) i j := by
  have hp : 0 < p := by omega
  have hM : 0 < M := by
    by_contra! hM
    simp [show M = 0 by omega] at hm
    omega
  obtain ⟨hleft0, hleft⟩ := inv_agree_one hR hp
  have hright0 : constantCoeff R'⁻¹ = 1 := by
    rw [PowerSeries.constantCoeff_inv, hR'0, inv_one]
  have hright := hR'.inv hp.ne' (show constantCoeff R' ≠ 0 by rw [hR'0]; exact one_ne_zero)
  have hK := hPR.kernel 1 l hl (by simpa only [one_mul] using hwin)
  simp only [one_mul] at hK
  let s := l * p + w
  let T := blk (kOp LT UT UT') p p (s + 1)
  let x : Fin (s + 1) := ⟨i, by have := i.2; omega⟩
  let y : Fin (s + 1) := ⟨j, by have := j.2; omega⟩
  have hK' : blk (kOp LH UH UH') p p (s + 1) = mulMat s R⁻¹ * T * mulMat s R'⁻¹ := hK
  have hinner (a : Fin (s + 1)) :
      (∑ k : Fin (s + 1), mulMat s R⁻¹ x k * T k a) = T x a := by
    rw [Finset.sum_eq_single x]
    · rw [mulMat_apply, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
        hleft0, one_mul]
    · intro k _ hk
      by_cases hkx : (k : ℕ) ≤ (x : ℕ)
      · have hne : (k : ℕ) ≠ (x : ℕ) := fun h => hk (Fin.ext h)
        have hxp : (x : ℕ) < p := by exact (Nat.lt_succ_iff.mp i.2).trans_lt hw
        rw [mulMat_apply, if_pos hkx, hleft _ (by omega) (by omega), zero_mul]
      · rw [mulMat_apply, if_neg hkx, zero_mul]
    · simp
  change blk (kOp LH UH UH') p p (s + 1) x y = T x y
  calc
    _ = (mulMat s R⁻¹ * T * mulMat s R'⁻¹) x y := congrFun (congrFun hK' x) y
    _ = ∑ a : Fin (s + 1), T x a * mulMat s R'⁻¹ a y :=
      (conj_apply R⁻¹ R'⁻¹ T x y).trans
        (Finset.sum_congr rfl fun a _ => congrArg (· * mulMat s R'⁻¹ a y) (hinner a))
    _ = _ := by
      rw [Finset.sum_eq_single y]
      · rw [mulMat_apply, if_pos le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
          hright0, mul_one]
      · intro a _ ha
        by_cases hya : (y : ℕ) ≤ (a : ℕ)
        · by_cases hg : p ∣ (a : ℕ) - y
          · have hne : (a : ℕ) ≠ (y : ℕ) := fun h => ha (Fin.ext h)
            have hpa := Nat.le_of_dvd (show 0 < (a : ℕ) - y by omega) hg
            have hpmod : (a : ℕ) % p ≠ w := by
              obtain ⟨d, hd⟩ := hg
              have ea : (a : ℕ) = (j : ℕ) + p * d := by
                change (a : ℕ) - j = p * d at hd
                omega
              rw [ea, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hj.trans hw)]
              exact hj.ne
            have hh : T x a = 0 := first_head_later_nonpivot_entry hm hM hw hS
              (Nat.lt_succ_iff.mp i.2) (by omega) hpmod
            rw [hh, zero_mul]
          · rw [mulMat_apply, if_pos hya, hright _ (lt_of_le_of_lt (Nat.sub_le _ _) a.2) hg,
              mul_zero]
        · rw [mulMat_apply, if_neg hya, mul_zero]
      · simp

private theorem kernel_mulVec_first_head {m p w : ℕ}
    (T : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hwin : p + (w + 1) ≤ m + 1)
    {b : K⟦X⟧} (hb : ∀ n, w < n → coeff n b = 0) (i : Fin (w + 1)) :
    (T *ᵥ coeffVec m ((X : K⟦X⟧) ^ p * b)) (winEmb p w hwin i) =
      (blk T p p (w + 1) *ᵥ coeffVec w b) i := by
  simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
  rw [sum_window hwin Finset.univ _ (fun j _ hj => ?_)]
  · have hfilter : Finset.univ.filter
        (fun j : Fin (w + 1) => winEmb p w hwin j ∈ Finset.univ) = Finset.univ :=
      Finset.filter_eq_self.mpr fun _ _ => Finset.mem_univ _
    rw [hfilter]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : p ≤ (winEmb p w hwin j : ℕ) := Nat.le_add_right _ _
    rw [blk_apply_win _ hwin, coeff_X_pow_mul', if_pos hj]
    change _ * coeff (p + (j : ℕ) - p) b = _
    rw [Nat.add_sub_cancel_left]
  · rw [coeff_X_pow_mul']
    by_cases hpj : p ≤ (j : ℕ)
    · have hgt : w < (j : ℕ) - p := by
        by_contra! hle
        apply hj
        exact ⟨⟨(j : ℕ) - p, by omega⟩, Fin.ext (by simp only [winEmb]; omega)⟩
      rw [if_pos hpj, hb _ hgt, mul_zero]
    · rw [if_neg hpj, mul_zero]

/-- The full compensated driver has no output before `J₁` and has the native first block.
The native reference is required only on the trial's nonpivot kernel inputs; no native mate
head or after-cut at `J₁` is assumed. -/
theorem first_covered_driver {m p w M l : ℕ}
    {H UH UT UH' UT' R R' : K⟦X⟧}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {large : ℕ → ℕ → Prop}
    (hm : m = M * p + w) (hw : w < p)
    (hPR : PrivateReturn H UH UT UH' UT' R R' LH LT p w large)
    (hS : StripBounds (projOpOf LT H UT) (kOp LT UT UT') p w M)
    (hl : large 1 l) (hwin : p + (l * p + w + 1) ≤ m + 1) (hcut : IsCut LH p)
    (hR : AgreeBelow p R 1) (hR'0 : constantCoeff R' = 1)
    (hR' : GriddedBelow p (l * p + w + 1) R')
    (hH : constantCoeff H ≠ 0) (hU : constantCoeff UH ≠ 0) (hU' : constantCoeff UH' ≠ 0)
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (v : Fin (w + 1) → K)
    (hv : rhoRow w (wOf H UH UH') ⬝ᵥ v = 0)
    (hNative : blk (kOp LT UT UT') p p (w + 1) *ᵥ
      coeffVec w (bSeries (wOf H UH UH') w v) = A *ᵥ v) :
    let u := bSeries (wOf H UH UH') w v * (wOf H UH UH')⁻¹
    (∀ n < p, coeff n (drive (projOpOf LH H UH) u p) = 0) ∧
      Zmat (projOpOf LH H UH) u p (w + 1) = mulMat w (act A u) := by
  intro u
  let W := wOf H UH UH'
  let b := bSeries W w v
  let KH := kOp LH UH UH'
  have hw₁ : p + (w + 1) ≤ m + 1 := by omega
  have hW := constantCoeff_wOf hH hU hU'
  have hb : coeff w b = 0 := coeff_bSeries_w_zero W w v hv
  have hVec : coeffVec w u = v := by
    funext i
    simpa only [coeffVec_apply, fcirc, zero_mul, pow_zero, one_mul, zero_add] using
      (coeff_fcirc_head hW (fun _ _ => rfl) 0 p v i : coeff (0 * p + (i : ℕ))
        (fcirc W W w 0 p v) = v i)
  have hInput : W⁻¹ * ((X : K⟦X⟧) ^ p * b) = X ^ p * u := by
    change W⁻¹ * (X ^ p * b) = X ^ p * (b * W⁻¹)
    ac_rfl
  have hAction : projOpOf LH H UH *ᵥ coeffVec m ((X : K⟦X⟧) ^ p * u) =
      KH *ᵥ coeffVec m (X ^ p * b) := by
    rw [← hInput, ← mulMat_mulVec, Matrix.mulVec_mulVec, projOpOf_mul_inv_wOf LH hH hU hU']
  have hHead (i : Fin (w + 1)) : coeff (p + (i : ℕ)) (drive (projOpOf LH H UH) u p) =
      (A *ᵥ v) i := by
    have hi : p + (i : ℕ) < m + 1 := (winEmb p w hw₁ i).2
    rw [drive, coeff_ofVec_of_lt _ hi, hAction]
    change (KH *ᵥ coeffVec m (X ^ p * b)) (winEmb p w hw₁ i) = _
    rw [kernel_mulVec_first_head KH hw₁ (fun n hn => coeff_bSeries_of_gt W w v hn), ← hNative]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases (Nat.lt_succ_iff.mp j.2).lt_or_eq with hj | hj
    · rw [first_covered_kernel_nonpivot hm hw hPR hS hl hwin hR hR'0 hR' i j hj]
    · rw [hj, hb, mul_zero, mul_zero]
  constructor
  · intro n hn
    have hnm : n < m + 1 := by omega
    rw [drive, coeff_ofVec_of_lt _ hnm, hAction]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : p ≤ (j : ℕ)
    · have e := ext_eq_zero_of_cutAt (cutAt_kOp UH UH' hcut) hn hj
      rw [show Operators.ext KH n j = KH ⟨n, hnm⟩ j from ext_fin KH ⟨n, hnm⟩ j] at e
      rw [e, zero_mul]
    · rw [coeff_X_pow_mul', if_neg hj, mul_zero]
  · ext i j
    simp only [Zmat, Matrix.of_apply, mulMat_apply]
    split_ifs with hij
    · have hn : (i : ℕ) - j < w + 1 := by have := i.2; omega
      rw [Nat.add_comm ((i : ℕ) - j) p, hHead ⟨(i : ℕ) - j, hn⟩,
        act, hVec, coeff_ofVec_of_lt _ hn]
    · rfl

/-- Calibration through `t p` already gives all the coefficients of a shorter whole. For a
maximum first whole, use the covered-`J_t` branch of `lem:free-action` instead. -/
theorem first_whole_grid_of_calibration {p w l t : ℕ} {R : K⟦X⟧}
    (hw : w < p) (hl : l ≤ t) (hcal : GriddedBelow p (t * p) R)
    (hmax : l = t → GriddedBelow p (l * p + w + 1) R) :
    GriddedBelow p (l * p + w + 1) R := by
  rcases hl.lt_or_eq with hlt | heq
  · have hle : (l + 1) * p ≤ t * p := Nat.mul_le_mul_right p hlt
    rw [Nat.add_mul, one_mul] at hle
    exact fun n hn => hcal n (by omega)
  · exact hmax heq

end SkewRestorationClock.Grid
