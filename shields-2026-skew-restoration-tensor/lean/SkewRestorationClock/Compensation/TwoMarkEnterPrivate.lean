/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterPrivate.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkEnterNonpivot

/-!
# Entering lifts at private component ends

The whole-interval private kernel and the gridded ratios determine the nonpivot action at
an opening and at a closing head (`lem:private-return`, `eq:connection`).
-/

namespace SkewRestorationClock.Compensation

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Grid SkewRestorationClock.Probes SkewRestorationClock.Domino
  SkewRestorationClock.Cell

section MatePredecessor

/-- **On `H`, a large end `j = a₀ + l` (`l ≤ t`)** acts on `ξ = z^{j p} b_x / W` with zero output
below `j p` and `blk P_{T_K} (i p) *ᵥ x` on `J_j` (using `PrivateReturn.kernel` and `T_K`). -/
theorem mate_nonpivot_head_of_private_end {m w M p a₀ l i : ℕ} (hm : m = M * p + w)
    (hp : 0 < p) (hwp : w < p) (hl1 : 1 ≤ l)
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT) (h0T : (0 : Fin (m + 1)) ∉ CT)
    (hlastT : Fin.last m ∉ IT)
    (hi1 : 1 ≤ i) (hiM : i < M) (haM : a₀ + l < M)
    (hcut_a : IsCut LH (a₀ * p)) (hcut_end : IsCut LH (a₀ * p + (l * p + w + 1)))
    (hc1T : IsCut LT (i * p)) (hc2T : IsCut LT (i * p + (w + 1)))
    (hSBT : StripBounds (projOp m LT jtSeries)
      (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p w M)
    (hS_turnT : StripRows (projOp m (antiT LT) jtSeries) p M)
    (hPer_turnT : StripPeriodicFrom (projOp m (antiT LT) jtSeries) p M p)
    {R R' : LambdaField⟦X⟧}
    (hR0 : constantCoeff R = 1) (hR'0 : constantCoeff R' = 1)
    (hR_grid : GriddedBelow p (l * p + w + 1) R)
    (hR'_grid : GriddedBelow p (l * p + w + 1) R')
    (hWT_low : ∀ n ≤ w, coeff n (jtSeries * unitU m LT jtSeries * unitU m (antiT LT) jtSeries) =
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hKern : blk (kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)) (a₀ * p) (a₀ * p)
        (l * p + w + 1) =
      mulMat (l * p + w) R⁻¹ *
        blk (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) (a₀ * p) (a₀ * p)
          (l * p + w + 1) *
        mulMat (l * p + w) R'⁻¹)
    {x : LambdaField⟦X⟧}
    (hx : rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
      coeffVec w x = 0) :
    let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
    let j := a₀ + l
    let ξ := (X : LambdaField⟦X⟧) ^ (j * p) * bSeries W w (coeffVec w x) * W⁻¹
    (∀ k (hk : k < m + 1), k < j * p →
      (projOp m LH jtSeries *ᵥ coeffVec m ξ) ⟨k, hk⟩ = 0) ∧
    (fun q : Fin (w + 1) =>
      (projOp m LH jtSeries *ᵥ coeffVec m ξ) ⟨j * p + q, by
        have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p haM
        rw [Nat.add_mul, one_mul] at this; have := q.2; omega⟩) =
      blk (projOp m LT jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w x := by
  intro W j ξ
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  obtain ⟨hT', h0T', -⟩ := board_antiT hT h0T hlastT
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hUH : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W, map_mul]; exact mul_ne_zero (mul_ne_zero hH0 hUH) hUH'
  set WT := jtSeries * unitU m LT jtSeries * unitU m (antiT LT) jtSeries
  set KH := kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)
  set KT := kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)
  set bx := bSeries W w (coeffVec w x)
  have hbx_w : coeff w bx = 0 := coeff_bSeries_w_zero W w (coeffVec w x) hx
  have hbx_gt : ∀ n, w ≤ n → coeff n bx = 0 := fun n hn => by
    rcases hn.eq_or_lt with rfl | hgt
    · exact hbx_w
    · exact coeff_bSeries_of_gt W w (coeffVec w x) hgt
  have hR_ne : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hR'_ne : constantCoeff R' ≠ 0 := by rw [hR'0]; exact one_ne_zero
  have hRi := hR_grid.inv hp.ne' hR_ne
  have hR'i := hR'_grid.inv hp.ne' hR'_ne
  have hRi0 : coeff 0 R⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hR0, inv_one]
  have hR'i0 : coeff 0 R'⁻¹ = 1 := by
    rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, hR'0, inv_one]
  have hpwin : p ≤ l * p := Nat.le_mul_of_pos_left p hl1
  have hR_ag : AgreeBelow p R 1 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one,
        hR0]
    · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
      rw [hR_grid k (by omega) hnd, coeff_one, if_neg (by omega)]
  have hR'_ag : AgreeBelow p R' 1 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one,
        hR'0]
    · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
      rw [hR'_grid k (by omega) hnd, coeff_one, if_neg (by omega)]
  obtain ⟨hRi0_1, hRi_d⟩ := inv_agree_one hR_ag hp
  obtain ⟨hR'i0_1, hR'i_d⟩ := inv_agree_one hR'_ag hp
  have hpm := proj_mulVec_eq_kOp_mulVec hH h0H hlastH (X ^ (j * p) * bx) W hW
  have hWW1 : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel W hW
  change projOp m LH jtSeries *ᵥ coeffVec m ξ =
    KH *ᵥ coeffVec m (W * W⁻¹ * (X ^ (j * p) * bx)) at hpm
  rw [hWW1, one_mul] at hpm
  have hcut_aK : ∀ k c, k < a₀ * p → a₀ * p ≤ c → Operators.ext KH k c = 0 := fun k c hk hc =>
    Grid.ext_eq_zero_of_cutAt (cutAt_kOp _ _ hcut_a) hk hc
  have hbx_supp : ∀ s : Fin (m + 1),
      coeff (s : ℕ) (X ^ (j * p) * bx) ≠ 0 → j * p ≤ (s : ℕ) ∧ (s : ℕ) < j * p + w := by
    intro s hs
    rw [coeff_X_pow_mul'] at hs
    split_ifs at hs with hjs
    · by_contra hcon
      have hge : w ≤ (s : ℕ) - j * p := by omega
      exact hs (hbx_gt _ hge)
    · exact absurd rfl hs
  have hwin_le : a₀ * p + (l * p + w + 1) ≤ m + 1 := by
    have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p haM
    have : j * p + w + 1 ≤ m + 1 := by rw [Nat.add_mul, one_mul] at this; omega
    have : a₀ * p + (l * p + w + 1) = j * p + w + 1 := by simp only [j]; ring
    omega
  let v_in : Fin (l * p + w + 1) → LambdaField := fun s =>
    if l * p ≤ (s : ℕ) then coeff ((s : ℕ) - l * p) bx else 0
  have hv_in_R' : mulMat (l * p + w) R'⁻¹ *ᵥ v_in = v_in := by
    ext q
    simp only [Matrix.mulVec, dotProduct, mulMat_apply]
    rw [Finset.sum_eq_single q]
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
        hR'i0_1, one_mul]
    · intro s _ hsq
      by_cases hle : (s : ℕ) ≤ q
      · by_cases hls : l * p ≤ (s : ℕ)
        · have hqs : (q : ℕ) - s < p := by have := q.2; omega
          have hne0 : 0 < (q : ℕ) - s := by
            have := Fin.val_ne_of_ne hsq; omega
          rw [if_pos hle, hR'i_d _ hne0 hqs, zero_mul]
        · simp [v_in, hls]
      · rw [if_neg hle, zero_mul]
    · simp
  have hjp : a₀ * p + l * p = j * p := by simp only [j]; ring
  have hja : a₀ * p ≤ j * p := by omega
  have hblk_KH : ∀ (k : ℕ) (hk : k ≤ l * p + w),
      (KH *ᵥ coeffVec m (X ^ (j * p) * bx)) ⟨a₀ * p + k, by omega⟩ =
        ((mulMat (l * p + w) R⁻¹ *
          blk KT (a₀ * p) (a₀ * p) (l * p + w + 1)) *ᵥ v_in) ⟨k, by omega⟩ := by
    intro k hk
    conv_lhs => simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    have hsub : Finset.univ.image (winEmb (m := m) (a₀ * p) (l * p + w) hwin_le) =
        Finset.univ.filter fun s : Fin (m + 1) =>
          a₀ * p ≤ (s : ℕ) ∧ (s : ℕ) < a₀ * p + (l * p + w + 1) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
        Fin.ext_iff]
      constructor
      · rintro ⟨c, hc⟩; rw [← hc]; exact ⟨by omega, by have := c.2; omega⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨(s : ℕ) - a₀ * p, by omega⟩, ?_⟩
        change a₀ * p + ((s : ℕ) - a₀ * p) = (s : ℕ)
        omega
    rw [← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.image (winEmb (m := m) (a₀ * p) (l * p + w) hwin_le))) (fun s _ hs => by
      have hs' : ¬ (a₀ * p ≤ (s : ℕ) ∧ (s : ℕ) < a₀ * p + (l * p + w + 1)) := by
        intro hv
        exact hs (hsub.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
      by_cases h0s : coeff (s : ℕ) (X ^ (j * p) * bx) = 0
      · rw [h0s, mul_zero]
      · obtain ⟨h1, h2⟩ := hbx_supp s h0s
        exfalso
        exact hs' ⟨hja.trans h1, by omega⟩)]
    rw [Finset.sum_image (fun a _ b _ hab => winEmb_injective _ _ hwin_le hab)]
    have h1 := congrFun (congrArg (· *ᵥ v_in) hKern) ⟨k, by omega⟩
    simp only [← Matrix.mulVec_mulVec] at h1
    change _ = (mulMat (l * p + w) R⁻¹ *ᵥ
      (blk KT (a₀ * p) (a₀ * p) (l * p + w + 1) *ᵥ (mulMat (l * p + w) R'⁻¹ *ᵥ v_in)))
      ⟨k, by omega⟩ at h1
    rw [hv_in_R'] at h1
    rw [← Matrix.mulVec_mulVec, ← h1]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [blk_apply_win KH hwin_le]
    simp only [winEmb, v_in, Fin.val_mk]
    congr 1
    rw [coeff_X_pow_mul']
    have e_jp : j * p = a₀ * p + l * p := by simp only [j]; ring
    have he : a₀ * p + (c : ℕ) - j * p = (c : ℕ) - l * p := by omega
    by_cases hc : l * p ≤ (c : ℕ)
    · rw [if_pos hc, if_pos (by omega), he]
    · rw [if_neg hc, if_neg (by omega)]
  have hKT_lt : ∀ r : Fin (l * p + w + 1), (r : ℕ) < l * p →
      (blk KT (a₀ * p) (a₀ * p) (l * p + w + 1) *ᵥ v_in) r = 0 := by
    intro r hr
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hlc : l * p ≤ (c : ℕ)
    · by_cases hcw : (c : ℕ) < l * p + w
      · have hml : m - (a₀ * p + (c : ℕ)) < M * p := by
          have : p ≤ a₀ * p + l * p := by omega
          have : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
          omega
        have hc_div : (a₀ * p + (c : ℕ)) / p = j := by
          have hjp : a₀ * p + l * p = j * p := by simp only [j]; ring
          rw [show a₀ * p + (c : ℕ) = j * p + (c - l * p) by omega, Nat.add_comm,
            Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega), zero_add]
        have hc_mod : (a₀ * p + (c : ℕ)) % p ≠ w := by
          have hjp : a₀ * p + l * p = j * p := by simp only [j]; ring
          rw [show a₀ * p + (c : ℕ) = j * p + (c - l * p) by omega, Nat.add_comm,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          omega
        have hcol := hSBT.colK (a₀ * p + r) (a₀ * p + c) hml hc_mod (by
          rw [hc_div]
          omega)
        rw [blk_entry, hcol, zero_mul]
      · have hge : w ≤ (c : ℕ) - l * p := by omega
        simp [v_in, hlc, hbx_gt _ hge]
    · simp [v_in, hlc]
  have hiw_le : i * p + (w + 1) ≤ m + 1 := by
    have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hiM
    rw [Nat.add_mul, one_mul] at this; omega
  constructor
  · intro k hk hkj
    rw [congrFun hpm ⟨k, hk⟩]
    by_cases hka : k < a₀ * p
    · simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
      refine Finset.sum_eq_zero fun s _ => ?_
      by_cases h0s : coeff (s : ℕ) (X ^ (j * p) * bx) = 0
      · rw [h0s, mul_zero]
      · obtain ⟨h1, -⟩ := hbx_supp s h0s
        have h0' := hcut_aK k s hka (hja.trans h1)
        rw [Operators.ext_fin KH ⟨k, hk⟩ s] at h0'
        rw [h0', zero_mul]
    · have hk_le : k - a₀ * p ≤ l * p + w := by omega
      have h1 := hblk_KH (k - a₀ * p) hk_le
      have e_fin : (⟨k, hk⟩ : Fin (m + 1)) = ⟨a₀ * p + (k - a₀ * p), by omega⟩ :=
        Fin.ext (by change k = a₀ * p + (k - a₀ * p); omega)
      rw [e_fin, h1]
      rw [← Matrix.mulVec_mulVec]
      conv_lhs => simp only [Matrix.mulVec, dotProduct]
      simp only [mulMat_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hrk : (r : ℕ) ≤ k - a₀ * p
      · have hrl : (r : ℕ) < l * p := by omega
        change _ * (blk KT (a₀ * p) (a₀ * p) (l * p + w + 1) *ᵥ v_in) r = 0
        rw [hKT_lt r hrl, mul_zero]
      · rw [if_neg hrk, zero_mul]
  · ext q
    have hq_le : (q : ℕ) ≤ w := Nat.lt_succ_iff.mp q.2
    have h1 := hblk_KH (l * p + q) (by omega)
    have e_jpq : a₀ * p + (l * p + q) = j * p + q := by simp only [j]; ring
    have hrow : (projOp m LH jtSeries *ᵥ coeffVec m ξ) ⟨j * p + q, by omega⟩ =
        (blk KT (j * p) (j * p) (w + 1) *ᵥ coeffVec w bx) q := by
      have e_fin : (⟨j * p + q, by omega⟩ : Fin (m + 1)) =
          ⟨a₀ * p + (l * p + q), by omega⟩ := Fin.ext e_jpq.symm
      rw [congrFun hpm ⟨j * p + q, by omega⟩, e_fin, h1]
      rw [← Matrix.mulVec_mulVec]
      conv_lhs => simp only [Matrix.mulVec, dotProduct]
      simp only [mulMat_apply]
      rw [Finset.sum_eq_single ⟨l * p + q, by omega⟩]
      · simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
          hRi0_1, one_mul]
        simp only [Matrix.mulVec, dotProduct]
        have hsub : Finset.univ.image (fun c : Fin (w + 1) =>
            (⟨l * p + c, by have := c.2; omega⟩ : Fin (l * p + w + 1))) =
            Finset.univ.filter fun c : Fin (l * p + w + 1) => l * p ≤ (c : ℕ) := by
          ext c
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
          constructor
          · rintro ⟨d, hd⟩; rw [← hd]; omega
          · intro hlc; exact ⟨⟨c - l * p, by have := c.2; omega⟩, by simp; omega⟩
        rw [← Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => by
          have hc' : (c : ℕ) < l * p := by
            by_contra hcon
            exact hc (hsub ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
          simp [v_in, hc'])]
        rw [Finset.sum_image (fun a _ b _ hab => by
          have := congrArg Fin.val hab; simp at this; exact Fin.ext this)]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [blk_apply_win KT hwin_le, blk_apply_win KT (by
          have : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p haM
          rw [Nat.add_mul, one_mul] at this; omega)]
        simp only [winEmb, v_in, le_add_iff_nonneg_right, zero_le, ↓reduceIte,
          Nat.add_sub_cancel_left, coeffVec_apply]
        congr 1
        · congr 1 <;> (ext; simp [j]; ring)
      · intro r _ hrq
        by_cases hrlp : (r : ℕ) < l * p
        · change _ * (blk KT (a₀ * p) (a₀ * p) (l * p + w + 1) *ᵥ v_in) r = 0
          rw [hKT_lt r hrlp, mul_zero]
        · by_cases hrle : (r : ℕ) ≤ l * p + q
          · have hlt_p : l * p + (q : ℕ) - r < p := by omega
            have hne0 : 0 < l * p + (q : ℕ) - r := by
              have := Fin.val_ne_of_ne hrq; simp at this; omega
            rw [if_pos hrle, hRi_d _ hne0 hlt_p, zero_mul]
          · rw [if_neg hrle, zero_mul]
      · simp
    rw [hrow, ← blk_kOp_bSeries_eq_blk_proj hT h0T hlastT hiw_le hc1T hc2T hW hWT_low x]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcw : (c : ℕ) = w
    · have hc' : c = Fin.last w := Fin.ext hcw
      subst hc'
      change _ * coeff w bx = _ * coeff w bx
      rw [hbx_w, mul_zero, mul_zero]
    · have hc_lt : (c : ℕ) < w := by have := c.2; omega
      have hinv := kOp_nonpivot_head_invariant hm hp hwp hT h0T hlastT hS_turnT hPer_turnT
        (by omega) haM hi1 hiM hq_le hc_lt
      change Operators.ext KT (j * p + (q : ℕ)) (j * p + (c : ℕ)) * coeff (c : ℕ) bx =
        Operators.ext KT (i * p + (q : ℕ)) (i * p + (c : ℕ)) * coeff (c : ℕ) bx
      rw [hinv]

/-- **On `H`, a large start at `1`** (`a₀ = 1`, `l ≤ t`, `1 < M`) acts on `f₁ = z^p b_u / W`
with zero output below `p` and `blk P_{T_K} (i p) *ᵥ u` on `J_1`. -/
theorem mate_nonpivot_head_of_private_first {m w M p l i : ℕ} (hm : m = M * p + w)
    (hp : 0 < p) (hwp : w < p) (hl1 : 1 ≤ l)
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH) (h0H : (0 : Fin (m + 1)) ∉ CH)
    (hlastH : Fin.last m ∉ IH)
    (hT : IsPaddedInverse (mulMat m jtSeries) LT CT IT) (h0T : (0 : Fin (m + 1)) ∉ CT)
    (hlastT : Fin.last m ∉ IT)
    (hi1 : 1 ≤ i) (hiM : i < M) (haM : 1 + l < M)
    (hcut_p : IsCut LH p) (hc1T : IsCut LT (i * p)) (hc2T : IsCut LT (i * p + (w + 1)))
    (hSBT : StripBounds (projOp m LT jtSeries)
      (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) p w M)
    (hS_turnT : StripRows (projOp m (antiT LT) jtSeries) p M)
    (hPer_turnT : StripPeriodicFrom (projOp m (antiT LT) jtSeries) p M p)
    {R R' : LambdaField⟦X⟧}
    (hR0 : constantCoeff R = 1) (hR'0 : constantCoeff R' = 1)
    (hR_grid : GriddedBelow p (l * p + w + 1) R)
    (hR'_grid : GriddedBelow p (l * p + w + 1) R')
    (hWT_low : ∀ n ≤ w, coeff n (jtSeries * unitU m LT jtSeries * unitU m (antiT LT) jtSeries) =
      coeff n (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries))
    (hKern : blk (kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)) (1 * p) (1 * p)
        (l * p + w + 1) =
      mulMat (l * p + w) R⁻¹ *
        blk (kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)) (1 * p) (1 * p)
          (l * p + w + 1) *
        mulMat (l * p + w) R'⁻¹)
    {u : LambdaField⟦X⟧}
    (hu : rhoRow w (jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries) ⬝ᵥ
      coeffVec w u = 0) :
    let W := jtSeries * unitU m LH jtSeries * unitU m (antiT LH) jtSeries
    let f₁ := (X : LambdaField⟦X⟧) ^ p * bSeries W w (coeffVec w u) * W⁻¹
    (∀ k (hk : k < m + 1), k < p →
      (projOp m LH jtSeries *ᵥ coeffVec m f₁) ⟨k, hk⟩ = 0) ∧
    (fun q : Fin (w + 1) =>
      (projOp m LH jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by
        have : 2 * p ≤ M * p := Nat.mul_le_mul_right p (by omega); have := q.2; omega⟩) =
      blk (projOp m LT jtSeries) (i * p) (i * p) (w + 1) *ᵥ coeffVec w u := by
  intro W f₁
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  obtain ⟨hT', h0T', -⟩ := board_antiT hT h0T hlastT
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hUH : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hUH' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff W ≠ 0 := by
    simp only [W, map_mul]; exact mul_ne_zero (mul_ne_zero hH0 hUH) hUH'
  set KH := kOp LH (unitU m LH jtSeries) (unitU m (antiT LH) jtSeries)
  set KT := kOp LT (unitU m LT jtSeries) (unitU m (antiT LT) jtSeries)
  set bu := bSeries W w (coeffVec w u)
  have hbu_w : coeff w bu = 0 := coeff_bSeries_w_zero W w (coeffVec w u) hu
  have hbu_gt : ∀ n, w ≤ n → coeff n bu = 0 := fun n hn => by
    rcases hn.eq_or_lt with rfl | hgt
    · exact hbu_w
    · exact coeff_bSeries_of_gt W w (coeffVec w u) hgt
  have hR_ne : constantCoeff R ≠ 0 := by rw [hR0]; exact one_ne_zero
  have hR'_ne : constantCoeff R' ≠ 0 := by rw [hR'0]; exact one_ne_zero
  have hRi := hR_grid.inv hp.ne' hR_ne
  have hR'i := hR'_grid.inv hp.ne' hR'_ne
  have hpwin : p ≤ l * p := Nat.le_mul_of_pos_left p hl1
  have hR_ag : AgreeBelow p R 1 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one,
        hR0]
    · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
      rw [hR_grid k (by omega) hnd, coeff_one, if_neg (by omega)]
  have hR'_ag : AgreeBelow p R' 1 := fun k hk => by
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, constantCoeff_one,
        hR'0]
    · have hnd : ¬ p ∣ k := fun h => by have := Nat.le_of_dvd hk0 h; omega
      rw [hR'_grid k (by omega) hnd, coeff_one, if_neg (by omega)]
  obtain ⟨hRi0_1, hRi_d⟩ := inv_agree_one hR_ag hp
  obtain ⟨hR'i0_1, hR'i_d⟩ := inv_agree_one hR'_ag hp
  have hpm := proj_mulVec_eq_kOp_mulVec hH h0H hlastH (X ^ p * bu) W hW
  have hWW1 : W * W⁻¹ = 1 := PowerSeries.mul_inv_cancel W hW
  change projOp m LH jtSeries *ᵥ coeffVec m f₁ =
    KH *ᵥ coeffVec m (W * W⁻¹ * (X ^ p * bu)) at hpm
  rw [hWW1, one_mul] at hpm
  have hcut_pK : ∀ k c, k < p → p ≤ c → Operators.ext KH k c = 0 := fun k c hk hc =>
    Grid.ext_eq_zero_of_cutAt (cutAt_kOp _ _ hcut_p) hk hc
  have hwin_le : 1 * p + (l * p + w + 1) ≤ m + 1 := by
    have : (1 + l + 1) * p ≤ M * p := Nat.mul_le_mul_right p haM
    rw [Nat.add_mul, Nat.add_mul, one_mul] at this; omega
  have h1M : 1 < M := by omega
  have hiw_le : i * p + (w + 1) ≤ m + 1 := by
    have : (i + 1) * p ≤ M * p := Nat.mul_le_mul_right p hiM
    rw [Nat.add_mul, one_mul] at this; omega
  let v_in : Fin (l * p + w + 1) → LambdaField := fun s =>
    if (s : ℕ) < w then coeff (s : ℕ) bu else 0
  let v_sh := mulMat (l * p + w) R'⁻¹ *ᵥ v_in
  have hv_sh_0 : ∀ r : Fin (w + 1), v_sh ⟨r, by omega⟩ = coeff r bu := by
    intro r
    simp only [v_sh, Matrix.mulVec, dotProduct, mulMat_apply]
    rw [Finset.sum_eq_single ⟨r, by omega⟩]
    · simp only [le_refl, ↓reduceIte, Nat.sub_self, coeff_zero_eq_constantCoeff_apply, hR'i0_1,
        one_mul, v_in]
      by_cases hrw : (r : ℕ) < w
      · rw [if_pos hrw]
      · have hr_eq : (r : ℕ) = w := by have := r.2; omega
        rw [if_neg hrw, hr_eq, hbu_w]
    · intro s _ hsr
      by_cases hsl : (s : ℕ) ≤ r
      · have hlt_p : (r : ℕ) - s < p := by have := r.2; omega
        have hne0 : 0 < (r : ℕ) - s := by
          have := Fin.val_ne_of_ne hsr; simp at this; omega
        rw [if_pos hsl, hR'i_d _ hne0 hlt_p, zero_mul]
      · rw [if_neg hsl, zero_mul]
    · simp
  have hv_sh_ge : ∀ s : Fin (l * p + w + 1), w ≤ (s : ℕ) → (s : ℕ) < p → v_sh s = 0 := by
    intro s hws hsp
    simp only [v_sh, Matrix.mulVec, dotProduct, mulMat_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hcs : (c : ℕ) ≤ s
    · by_cases hcw : (c : ℕ) < w
      · have hlt_p : (s : ℕ) - c < p := by omega
        have hne0 : 0 < (s : ℕ) - c := by omega
        rw [if_pos hcs, hR'i_d _ hne0 hlt_p, zero_mul]
      · simp [v_in, hcw]
    · rw [if_neg hcs, zero_mul]
  have hv_sh_shifted : ∀ s : Fin (l * p + w + 1), p ≤ (s : ℕ) → (s : ℕ) % p ≥ w → v_sh s = 0 := by
    intro s hsp hmod
    simp only [v_sh, Matrix.mulVec, dotProduct, mulMat_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hcs : (c : ℕ) ≤ s
    · by_cases hcw : (c : ℕ) < w
      · have hnd : ¬ p ∣ ((s : ℕ) - c) := by
          intro hd
          have h1 : (s : ℕ) = c + ((s : ℕ) - c) := by omega
          have h2 : (s : ℕ) % p = c % p := by
            obtain ⟨q, hq⟩ := hd
            rw [h1, hq, Nat.add_mul_mod_self_left]
          rw [Nat.mod_eq_of_lt (by omega : (c : ℕ) < p)] at h2
          omega
        rw [if_pos hcs, hR'i _ (by have := s.2; omega) hnd, zero_mul]
      · simp [v_in, hcw]
    · rw [if_neg hcs, zero_mul]
  have hKT_w_zero : ∀ r : Fin (w + 1),
      (blk KT (1 * p) (1 * p) (l * p + w + 1) *ᵥ v_sh) ⟨r, by omega⟩ =
        (blk KT (1 * p) (1 * p) (w + 1) *ᵥ coeffVec w bu) r := by
    intro r
    simp only [Matrix.mulVec, dotProduct]
    have hsub : Finset.univ.image (fun c : Fin (w + 1) =>
        (⟨c, by omega⟩ : Fin (l * p + w + 1))) =
        Finset.univ.filter fun c : Fin (l * p + w + 1) => (c : ℕ) ≤ w := by
      ext c
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
      constructor
      · rintro ⟨d, hd⟩; rw [← hd]; have := d.2; omega
      · intro hcw; exact ⟨⟨c, by omega⟩, rfl⟩
    rw [← Finset.sum_subset (Finset.subset_univ _) (fun c _ hc => by
      have hc' : w < (c : ℕ) := by
        by_contra hcon; exact hc (hsub ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩)
      by_cases hcp : (c : ℕ) < p
      · rw [hv_sh_ge c (by omega) hcp, mul_zero]
      · by_cases hmod : (c : ℕ) % p ≥ w
        · rw [hv_sh_shifted c (by omega) hmod, mul_zero]
        · have hd1 : 1 ≤ (c : ℕ) / p := Nat.div_pos (by omega) hp
          have hml : m - (1 * p + (c : ℕ)) < M * p := by
            have : (M - 2) * p + 2 * p = M * p := by
              conv_lhs => rw [← Nat.add_mul, show M - 2 + 2 = M by omega]
            omega
          have hc_div : (1 * p + (c : ℕ)) / p = 1 + (c : ℕ) / p := by
            rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.add_comm]
          have hc_mod : (1 * p + (c : ℕ)) % p ≠ w := by
            rw [Nat.add_comm, Nat.add_mul_mod_self_right]; omega
          have hcol := hSBT.colK (1 * p + r) (1 * p + c) hml hc_mod (by
            rw [hc_div]
            have : 2 * p ≤ (1 + (c : ℕ) / p) * p := Nat.mul_le_mul_right p (by omega)
            have := r.2; omega)
          rw [blk_entry, hcol, zero_mul])]
    rw [Finset.sum_image (fun a _ b _ hab => by
      have := congrArg Fin.val hab; simp at this; exact Fin.ext this)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hv_sh_0 c, blk_apply_win KT hwin_le, blk_apply_win KT (by
      have : 2 * p ≤ M * p := Nat.mul_le_mul_right p h1M; omega)]
    rfl
  constructor
  · intro k hk hkp
    rw [congrFun hpm ⟨k, hk⟩]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hsp : (s : ℕ) < p
    · rw [coeff_X_pow_mul', if_neg (by omega), mul_zero]
    · have h0' := hcut_pK k s hkp (by omega)
      rw [Operators.ext_fin KH ⟨k, hk⟩ s] at h0'
      rw [h0', zero_mul]
  · ext q
    have hq_le : (q : ℕ) ≤ w := Nat.lt_succ_iff.mp q.2
    have hrow : (projOp m LH jtSeries *ᵥ coeffVec m f₁) ⟨p + q, by omega⟩ =
        (blk KT (1 * p) (1 * p) (w + 1) *ᵥ coeffVec w bu) q := by
      have e_fin : (⟨p + q, by omega⟩ : Fin (m + 1)) = ⟨1 * p + q, by omega⟩ := by
        ext; simp
      rw [congrFun hpm ⟨p + q, by omega⟩, e_fin]
      conv_lhs => simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
      have hsub : Finset.univ.image (winEmb (m := m) (1 * p) (l * p + w) hwin_le) =
          Finset.univ.filter fun s : Fin (m + 1) =>
            1 * p ≤ (s : ℕ) ∧ (s : ℕ) < 1 * p + (l * p + w + 1) := by
        ext s
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, winEmb,
          Fin.ext_iff]
        constructor
        · rintro ⟨c, hc⟩; rw [← hc]; exact ⟨by omega, by have := c.2; omega⟩
        · rintro ⟨h1, h2⟩
          refine ⟨⟨(s : ℕ) - 1 * p, by omega⟩, ?_⟩
          change 1 * p + ((s : ℕ) - 1 * p) = (s : ℕ)
          omega
      have hsupp : ∀ s : Fin (m + 1), coeff (s : ℕ) (X ^ p * bu) ≠ 0 →
          1 * p ≤ (s : ℕ) ∧ (s : ℕ) < 1 * p + w := by
        intro s hs
        rw [coeff_X_pow_mul'] at hs
        split_ifs at hs with hps
        · by_contra hcon
          exact hs (hbu_gt _ (by omega))
        · exact absurd rfl hs
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.univ.image (winEmb (m := m) (1 * p) (l * p + w) hwin_le))) (fun s _ hs => by
        have hs' : ¬ (1 * p ≤ (s : ℕ) ∧ (s : ℕ) < 1 * p + (l * p + w + 1)) := by
          intro hv
          exact hs (hsub.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
        by_cases h0s : coeff (s : ℕ) (X ^ p * bu) = 0
        · rw [h0s, mul_zero]
        · obtain ⟨h1, h2⟩ := hsupp s h0s
          exact absurd ⟨h1, by omega⟩ hs')]
      rw [Finset.sum_image (fun a _ b _ hab => winEmb_injective _ _ hwin_le hab)]
      have h1 := congrFun (congrArg (· *ᵥ v_in) hKern) ⟨q, by omega⟩
      simp only [← Matrix.mulVec_mulVec] at h1
      change _ = (mulMat (l * p + w) R⁻¹ *ᵥ
          (blk KT (1 * p) (1 * p) (l * p + w + 1) *ᵥ v_sh)) ⟨q, by omega⟩ at h1
      have hR_id : (mulMat (l * p + w) R⁻¹ *ᵥ
          (blk KT (1 * p) (1 * p) (l * p + w + 1) *ᵥ v_sh)) ⟨q, by omega⟩ =
          (blk KT (1 * p) (1 * p) (l * p + w + 1) *ᵥ v_sh) ⟨q, by omega⟩ := by
        simp only [Matrix.mulVec, dotProduct, mulMat_apply]
        rw [Finset.sum_eq_single ⟨q, by omega⟩]
        · simp [hRi0_1]
        · intro r _ hrq
          by_cases hr_le : (r : ℕ) ≤ q
          · have hlt_p : (q : ℕ) - r < p := by have := q.2; omega
            have hne0 : 0 < (q : ℕ) - r := by
              have := Fin.val_ne_of_ne hrq; simp at this; omega
            rw [if_pos hr_le, hRi_d _ hne0 hlt_p, zero_mul]
          · rw [if_neg hr_le, zero_mul]
        · simp
      rw [hR_id, hKT_w_zero q] at h1
      rw [← h1]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [blk_apply_win KH hwin_le]
      simp only [winEmb, v_in]
      have hb : coeff (1 * p + (c : ℕ)) (X ^ p * bu) = coeff c bu := by
        rw [one_mul, coeff_X_pow_mul', if_pos (by omega), Nat.add_sub_cancel_left]
      rw [hb]
      by_cases hcw : (c : ℕ) < w
      · rw [if_pos hcw]
      · rw [if_neg hcw, hbu_gt _ (by omega), mul_zero]
    rw [hrow, ← blk_kOp_bSeries_eq_blk_proj hT h0T hlastT hiw_le hc1T hc2T hW hWT_low u]
    simp only [Matrix.mulVec, dotProduct, coeffVec_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hcw : (c : ℕ) = w
    · have hc' : c = Fin.last w := Fin.ext hcw
      subst hc'
      change _ * coeff w bu = _ * coeff w bu
      rw [hbu_w, mul_zero, mul_zero]
    · have hc_lt : (c : ℕ) < w := by have := c.2; omega
      have hinv := kOp_nonpivot_head_invariant hm hp hwp hT h0T hlastT hS_turnT hPer_turnT
        le_rfl h1M hi1 hiM hq_le hc_lt
      change Operators.ext KT (1 * p + (q : ℕ)) (1 * p + (c : ℕ)) * coeff (c : ℕ) bu =
        Operators.ext KT (i * p + (q : ℕ)) (i * p + (c : ℕ)) * coeff (c : ℕ) bu
      rw [hinv]

end MatePredecessor

end SkewRestorationClock.Compensation
