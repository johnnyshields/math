/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.HeadForward
import SkewExistenceAyb.Forces.Whole
import SkewExistenceAyb.Periods.ShortWindow
import SkewExistenceAyb.Coefficient.HeadRankUnits

/-!
# The forward comparison of `lem:short-window-row`

The two compensated rows of a pair of weak squares agree, and end before the date `τ`, when the
two continuations of the common input have equal quotient coefficients at `τ + w` and differ at
`τ`.  This is the case `η = 0`, `δ = w` of `lem:stopped-suffix` of
`shields-2026-skew-existence-ayb.tex`, under the bound that both rows end before column `τ + w`.
`LongWhole.lean` proves this bound on the gaps of a word.

**Differs from the paper's route.**  Below column `τ + w` the difference of the rows is cut down by
the derivatives in the letters `h_m`, `m ≥ τ + w`, alone; no border of an item is removed.
-/

namespace SkewExistenceAyb.LagMarker

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb
  SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask SkewExistenceAyb.Forces
  SkewExistenceAyb.History
open PowerSeries (coeff)

variable {n : ℕ}

theorem toep_X_pow (ℓ : ℕ) (p q : Fin (n + 1)) :
    toep n (PowerSeries.X ^ ℓ) p q = if p.val = q.val + ℓ then 1 else 0 := by
  rw [toep, of_apply, PowerSeries.coeff_X_pow]
  by_cases h : q ≤ p
  · have h' : q.val ≤ p.val := h
    rw [ite_eq_left h]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right h, ite_eq_right]
    rw [Fin.le_def] at h
    omega

/-- The derivative of the compensated row `e_w^T M_{1/u} L` in a letter which misses the
coefficients of `u⁻¹` through `w`. -/
theorem dh_compensatedRow {L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S P : Finset (Fin (n + 1))} (h : IsPaddedInverse (heatSquare n) S P L)
    (u : PowerSeries HField) (w : Fin (n + 1)) (ℓ : ℕ+)
    (hu : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0) (y : Fin (n + 1)) :
    dh ℓ (postRow u L w 0 y)
      = -∑ q, (∑ p, postRow u L w 0 p * toep n (PowerSeries.X ^ (ℓ : ℕ)) p q) * L q y := by
  set E := toep n (PowerSeries.X ^ (ℓ : ℕ)) with hE
  have dL : ∀ x, dh ℓ (L x y) = -(L * E * L) x y := by
    intro x
    have e := congrFun (congrFun (dM_paddedInverse h ℓ) x) y
    rw [heatSquare_eq_toep, dM_toep_hS] at e
    simpa only [dM, map_apply, Matrix.neg_apply] using e
  have dT : ∀ x, dh ℓ (toep n u⁻¹ w x) = 0 := by
    intro x
    rw [toep, of_apply]
    split_ifs with c
    · exact hu _ (Nat.sub_le _ _)
    · exact dh_zero ℓ
  have row : ∀ q, postRow u L w 0 q = (toep n u⁻¹ * L) w q := fun q => by
    rw [postRow, zero_mul, sub_zero]
  have d₁ : dh ℓ ((toep n u⁻¹ * L) w y) = -(toep n u⁻¹ * (L * E * L)) w y := by
    rw [mul_apply, dh_sum, mul_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun x _ => by rw [dh_mul, dT, zero_mul, zero_add, dL, mul_neg]
  rw [row, d₁]
  congr 1
  change _ = (((fun p => postRow u L w 0 p) ᵥ* E) ᵥ* L) y
  have r : (fun p => postRow u L w 0 p) = (toep n u⁻¹ * L) w := funext row
  rw [r, vecMul_vecMul]
  have : toep n u⁻¹ * (L * E * L) = (toep n u⁻¹ * L) * (E * L) := by
    simp only [Matrix.mul_assoc]
  rw [this]
  rfl

private theorem rectRank_compl_empty (M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) :
    rectRank M (∅ : Finset (Fin (n + 1)))ᶜ (∅ : Finset (Fin (n + 1)))ᶜ = M.rank :=
  M.rank_submatrix (Equiv.subtypeUnivEquiv fun x => by simp)
    (Equiv.subtypeUnivEquiv fun x => by simp)

/-- The difference of two balanced weak squares, multiplied by a unit, has the least rank among
the completions of its upper triangle (`lem:head-rank` with nothing omitted). -/
private theorem rank_minimal {L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂) (c₁ : S₁.card = P₁.card)
    (_c₂ : S₂.card = P₂.card) (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
    (hW : ∀ i j, i ≤ j → W i j = (toep n u⁻¹ * (L₂ - L₁)) i j) :
    (toep n u⁻¹ * (L₂ - L₁)).rank ≤ W.rank := by
  have uc : PowerSeries.constantCoeff u = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
  have heat : heatSquare n = Coefficient.mulMat (n + 1) (hS : PowerSeries HField) :=
    heatSquare_eq_toep
  have one : Coefficient.mulMat (n + 1) (1 : PowerSeries HField)⁻¹ = 1 := by
    have inv : (1 : PowerSeries HField)⁻¹ = 1 := by
      rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), one_mul]
    rw [inv]
    ext i j
    rw [Coefficient.mulMat, of_apply, one_apply]
    split_ifs with a b b
    · rw [b, Nat.sub_self, PowerSeries.coeff_one, ite_eq_left rfl]
    · rw [PowerSeries.coeff_one, ite_eq_right (by
        have : j.val ≠ i.val := fun c => b (Fin.ext c.symm)
        have : j.val ≤ i.val := a
        omega)]
    · exact absurd (b ▸ le_rfl) a
    · rfl
  have units := Coefficient.head_rank_units (K := HField) (n := n + 1) hS u 1 uc (by simp)
    (LA := L₁) (LB := L₂) (SA := S₁) (PA := P₁) (SB := S₂) (PB := P₂) (H := ∅) (Z := ∅) (c := 0)
    (by rw [sdiff_empty, ← heat]; exact h₁) (by rw [sdiff_empty, ← heat]; exact h₂) (by simp)
    (by rw [card_empty, add_zero]; exact c₁) (by simp)
    (fun c => absurd c (singleton_ne_empty _).symm) (fun c => absurd c (by simp))
    (fun c => absurd c (singleton_ne_empty _).symm)
  set D := -Coefficient.mulMat (n + 1) u⁻¹ with hD
  set E := Coefficient.mulMat (n + 1) (1 : PowerSeries HField)⁻¹ with hE
  have e : D * L₂ * E - D * L₁ * E
      = -(toep n u⁻¹ * (L₂ - L₁)) := by
    rw [one, Matrix.mul_one, Matrix.mul_one, hD, Matrix.neg_mul, Matrix.neg_mul,
      Matrix.mul_sub]
    change -(toep n u⁻¹ * L₂) - -(toep n u⁻¹ * L₁) = -(toep n u⁻¹ * L₂ - toep n u⁻¹ * L₁)
    abel
  have neg : ∀ M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField, (-M).rank = M.rank := fun M => by
    have : -M = (-1 : HField) • M := by rw [neg_one_smul]
    rw [this, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (neg_ne_zero.2 one_ne_zero))]
  have lower := units.2 (-W) (fun i j ij _ _ => by
    rw [e, Matrix.neg_apply, Matrix.neg_apply, hW i j ij])
  have upper := units.1
  rw [e, rectRank_compl_empty, neg] at upper
  rw [rectRank_compl_empty, neg] at lower
  rw [upper]
  exact lower

/-- **The rows of two weak squares** (`lem:stopped-suffix` at `η = 0`, `δ = w`).  Let the earlier
compensated rows of the two squares agree, both rows `w` end before column `τ + w`, the two
continuations of the input before `τ` have equal quotient coefficients at `w` and differ at `0`.
Then the rows `w` are equal, and they end before column `τ`. -/
theorem stopped_rows {L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂) (c₁ : S₁.card = P₁.card)
    (c₂ : S₂.card = P₂.card) (u : PowerSeries HField) (u0 : coeff 0 u = 1) {τ : ℕ} (τ0 : 0 < τ)
    (hu : ∀ k < τ, coeff k u ∈ lettersBefore τ) (w : Fin (n + 1)) (wτ : w.val < τ)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < w.val → (toep n u⁻¹ * (L₂ - L₁)) i = 0)
    (end₁ : ∀ l : Fin (n + 1), τ + w.val ≤ l.val → postRow u L₁ w 0 l = 0)
    (end₂ : ∀ l : Fin (n + 1), τ + w.val ≤ l.val → postRow u L₂ w 0 l = 0)
    (scalar : (toep n u⁻¹ *ᵥ (L₂ *ᵥ fun l => postForce u τ l.val)) w
      = (toep n u⁻¹ *ᵥ (L₁ *ᵥ fun l => postForce u τ l.val)) w)
    (lead : (L₂ *ᵥ fun l => postForce u τ l.val) 0 ≠ (L₁ *ᵥ fun l => postForce u τ l.val) 0) :
    postRow u L₁ w 0 = postRow u L₂ w 0 ∧
      ∀ l : Fin (n + 1), τ ≤ l.val → postRow u L₁ w 0 l = 0 := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : Fin (n + 1) → HField, f = fun l => postForce u τ l.val := ⟨_, rfl⟩
  rw [← hf] at scalar lead
  set Z := toep n u⁻¹ * (L₂ - L₁) with hZ
  set B : Fin (n + 1) → HField := fun l => postRow u L₂ w 0 l - postRow u L₁ w 0 l with hB
  have row : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (l : Fin (n + 1)),
      postRow u L w 0 l = (toep n u⁻¹ * L) w l := fun L l => by
    rw [postRow, zero_mul, sub_zero]
  have BZ : B = Z w := by
    funext l
    simp only [hB, row, hZ, Matrix.mul_sub, Matrix.sub_apply]
  have Bf : B ⬝ᵥ f = 0 := by
    rw [BZ]
    change (Z *ᵥ f) w = 0
    rw [hZ, ← mulVec_mulVec, sub_mulVec, mulVec_sub, Pi.sub_apply, scalar, sub_self]
  have inv := unit_inv_low u u0 hu
  have low : ∀ (ℓ : ℕ+), τ ≤ (ℓ : ℕ) → ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 :=
    fun ℓ hℓ k hk => inv k (by omega) ℓ hℓ
  -- a letter past the end of a row does not move it
  have still : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (S P : Finset (Fin (n + 1))),
      IsPaddedInverse (heatSquare n) S P L →
      (∀ l : Fin (n + 1), τ + w.val ≤ l.val → postRow u L w 0 l = 0) →
      ∀ (ℓ : ℕ+), τ + w.val ≤ (ℓ : ℕ) → ∀ y, dh ℓ (postRow u L w 0 y) = 0 := by
    intro L S P h e ℓ hℓ y
    rw [dh_compensatedRow h u w ℓ (low ℓ (by omega)), neg_eq_zero]
    refine sum_eq_zero fun q _ => ?_
    rw [sum_eq_zero fun p _ => ?_, zero_mul]
    rw [toep_X_pow]
    split_ifs with c
    · rw [e p (by omega), zero_mul]
    · rw [mul_zero]
  have supp : ∀ l : Fin (n + 1), w.val ≤ l.val → B l = 0 := by
    have U0 : coeff 0 (PowerSeries.trunc τ u : PowerSeries HField) = 1 := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left τ0, u0]
    refine support_below_of_suffix (z := τ + w.val) U0 B
      (fun l hl => by simp only [hB, end₁ l hl, end₂ l hl, sub_self]) fun s hs hsz => ?_
    set ℓ : ℕ+ := ⟨τ + s.val, by omega⟩ with hℓ
    have hℓv : (ℓ : ℕ) = τ + s.val := rfl
    have d := congrArg (dh ℓ) Bf
    rw [dotProduct, dh_sum, dh_zero] at d
    refine Eq.trans (sum_congr rfl fun l _ => ?_) d
    have dB : dh ℓ (B l) = 0 := by
      simp only [hB]
      rw [sub_eq_add_neg, dh_add, dh_neg, still L₂ S₂ P₂ h₂ end₂ ℓ (by omega),
        still L₁ S₁ P₁ h₁ end₁ ℓ (by omega), neg_zero, add_zero]
    rw [dh_mul, dB, zero_mul, zero_add, hf, dh_postForce u hu ℓ hℓv l s rfl]
    rfl
  -- the difference is a multiple of row zero of `Z`
  have row0 : ∀ j, (toep n u⁻¹ : Matrix _ _ HField) 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [toep, of_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    · rw [ite_eq_right (by rwa [Fin.le_zero_iff]), ite_eq_right hj]
  have Z0 : Z 0 = (L₂ - L₁) 0 := by
    funext j
    rw [hZ, mul_apply, sum_eq_single 0]
    · rw [row0, ite_eq_left rfl, one_mul]
    · exact fun b _ hb => by rw [row0, ite_eq_right hb, zero_mul]
    · exact fun c => absurd (mem_univ _) c
  have psi : Z 0 ⬝ᵥ f ≠ 0 := by
    rw [Z0]
    change ((L₂ - L₁) *ᵥ f) 0 ≠ 0
    rw [sub_mulVec, Pi.sub_apply]
    exact sub_ne_zero.2 lead
  obtain ⟨c, hc⟩ := mem_span_of_visible_minimal Z (fun i j => i ≤ j)
    (rank_minimal h₁ h₂ c₁ c₂ u u0) w.val rows
    (fun i j a b => le_trans a b) w 0 (fun j hj => by
      rw [zero_mul, sub_zero, ← BZ]
      exact supp j hj)
  have Bc : B = c • Z 0 := by
    rw [BZ]
    funext j
    have := congrFun hc j
    simpa only [zero_mul, sub_zero] using this
  have B0 : B = 0 := by
    have : c * (Z 0 ⬝ᵥ f) = 0 := by rw [← smul_eq_mul, ← smul_dotProduct, ← Bc, Bf]
    rw [Bc, (mul_eq_zero.1 this).resolve_right psi, zero_smul]
  have equal : postRow u L₁ w 0 = postRow u L₂ w 0 := by
    funext l
    exact (sub_eq_zero.1 (congrFun B0 l)).symm
  refine ⟨equal, fun l hl => ?_⟩
  -- the last nonzero column lies before `τ`
  by_contra ne
  obtain ⟨M, hM, max⟩ := (univ.filter fun l : Fin (n + 1) => τ ≤ l.val ∧
      postRow u L₁ w 0 l ≠ 0).exists_max_image (fun l => l.val)
    ⟨l, mem_filter.2 ⟨mem_univ _, hl, ne⟩⟩
  obtain ⟨-, Mτ, MH⟩ := mem_filter.1 hM
  set ℓ : ℕ+ := ⟨M.val, by omega⟩ with hℓ
  have hℓv : (ℓ : ℕ) = M.val := rfl
  have beyond : ∀ p : Fin (n + 1), M.val < p.val → postRow u L₁ w 0 p = 0 := fun p hp => by
    by_contra c'
    have := max p (mem_filter.2 ⟨mem_univ _, by omega, c'⟩)
    omega
  have shifted : ∀ q : Fin (n + 1), (∑ p, postRow u L₁ w 0 p
      * toep n (PowerSeries.X ^ (ℓ : ℕ)) p q) = if q = 0 then postRow u L₁ w 0 M else 0 := by
    intro q
    split_ifs with q0
    · subst q0
      rw [sum_eq_single M]
      · rw [toep_X_pow, ite_eq_left (by rw [hℓv, Fin.val_zero, Nat.zero_add]), mul_one]
      · intro p _ pM
        rw [toep_X_pow, hℓv, Fin.val_zero, Nat.zero_add,
          ite_eq_right (fun c' => pM (Fin.ext c')), mul_zero]
      · exact fun c' => absurd (mem_univ _) c'
    · refine sum_eq_zero fun p _ => ?_
      rw [toep_X_pow]
      split_ifs with c'
      · have : q.val ≠ 0 := fun d => q0 (Fin.ext d)
        rw [beyond p (by omega), zero_mul]
      · rw [mul_zero]
  have der : ∀ (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) (S P : Finset (Fin (n + 1))),
      IsPaddedInverse (heatSquare n) S P L → postRow u L w 0 = postRow u L₁ w 0 →
      ∀ y, dh ℓ (postRow u L w 0 y) = -(postRow u L₁ w 0 M * L 0 y) := by
    intro L S P h e y
    rw [dh_compensatedRow h u w ℓ (low ℓ Mτ), e, sum_eq_single 0]
    · rw [shifted, ite_eq_left rfl]
    · exact fun q _ q0 => by rw [shifted, ite_eq_right q0, zero_mul]
    · exact fun c' => absurd (mem_univ _) c'
  apply MH
  by_contra H0
  have same : (L₂ - L₁) 0 = 0 := by
    funext y
    have a := der L₁ S₁ P₁ h₁ rfl y
    have b := der L₂ S₂ P₂ h₂ equal.symm y
    rw [← equal, a, neg_inj] at b
    rw [Matrix.sub_apply, mul_left_cancel₀ H0 b, sub_self, Pi.zero_apply]
  apply psi
  rw [Z0, same, zero_dotProduct]

/-- The hypotheses of `stopped_rows` are consistent: an empty square against the square on the
single position `0`, with `u = 1`, `τ = 2` and `w = 1`; both rows `1` vanish. -/
example : ∃ (L₁ L₂ : Matrix (Fin 2) (Fin 2) HField),
    IsPaddedInverse (heatSquare 1) ∅ ∅ L₁ ∧ IsPaddedInverse (heatSquare 1) {0} {0} L₂ ∧
    (∀ k < 2, coeff k (1 : PowerSeries HField) ∈ lettersBefore 2) ∧
    (∀ l : Fin 2, postRow 1 L₁ 1 0 l = 0) ∧ (∀ l : Fin 2, postRow 1 L₂ 1 0 l = 0) ∧
    (toep 1 (1 : PowerSeries HField)⁻¹ *ᵥ (L₂ *ᵥ fun l => postForce 1 2 l.val)) 1
      = (toep 1 (1 : PowerSeries HField)⁻¹ *ᵥ (L₁ *ᵥ fun l => postForce 1 2 l.val)) 1 ∧
    (L₂ *ᵥ fun l : Fin 2 => postForce 1 2 l.val) 0
      ≠ (L₁ *ᵥ fun l : Fin 2 => postForce 1 2 l.val) 0 := by
  have inv1 : (1 : PowerSeries HField)⁻¹ = 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), one_mul]
  have top : toep 1 (1 : PowerSeries HField) = 1 := by
    ext i j
    rw [toep, of_apply, one_apply, PowerSeries.coeff_one]
    fin_cases i <;> fin_cases j <;> simp
  have h00 : heatSquare 1 0 0 = 1 := by
    rw [heatSquare_eq_toep, toep, of_apply, ite_eq_left le_rfl, hS, PowerSeries.coeff_mk]
    simp [hK]
  set L : Matrix (Fin 2) (Fin 2) HField := Matrix.single 0 0 1 with hL
  have L1 : ∀ j, L 1 j = 0 := fun j => by simp [hL]
  have force : postForce 1 2 0 = hK 2 := by
    rw [postForce, sum_range_succ, sum_range_one]
    simp [PowerSeries.coeff_one]
  have ne : (hK 2 : HField) ≠ 0 := fun c => by
    have := dh_hK (2 : ℕ+) 2
    rw [ite_eq_left (show (2 : ℕ) = ((2 : ℕ+) : ℕ) from rfl)] at this
    rw [c, dh_zero] at this
    exact zero_ne_one this
  refine ⟨0, L, ⟨fun _ _ h => absurd rfl h, by simp, by simp⟩, ⟨fun x y h => ?_, ?_, ?_⟩,
    fun k _ => ?_, fun l => ?_, fun l => ?_, ?_, ?_⟩
  · rw [hL, Matrix.single_apply] at h
    split_ifs at h with c
    · exact ⟨mem_singleton.2 c.1.symm, mem_singleton.2 c.2.symm⟩
    · exact absurd rfl h
  · intro x hx x' hx'
    rw [mem_singleton] at hx hx'
    subst hx hx'
    simp [hL, mul_apply, Fin.sum_univ_two, h00]
  · intro y hy y' hy'
    rw [mem_singleton] at hy hy'
    subst hy hy'
    simp [hL, mul_apply, Fin.sum_univ_two, h00]
  · rw [PowerSeries.coeff_one]
    split_ifs
    exacts [(lettersBefore 2).one_mem, (lettersBefore 2).zero_mem]
  · simp [postRow]
  · simp [postRow, inv1, top, L1]
  · rw [inv1, top, one_mulVec, one_mulVec, zero_mulVec]
    simp [mulVec, dotProduct, L1]
  · rw [zero_mulVec, Pi.zero_apply]
    have : (L *ᵥ fun l : Fin 2 => postForce 1 2 l.val) 0 = postForce 1 2 0 := by
      simp [hL, mulVec, dotProduct, Fin.sum_univ_two]
    rw [this, force]
    exact ne

/-! ## The gaps of a word -/

variable {A : Diagram} {N : ℕ} (hA : IsConnectedSkew A) (hN : span A = N)

/-- **The forward comparison of `lem:short-window-row` from the words.**  The gaps start at
`oᵢ + m + 1`, after two windows with a common negative input.  For every `0 < w < i`: both
rows end before column `τ + w`, and the two continuations of the input before `τ` have equal
quotient coefficients at `w`; they differ at `0`.  Then the two compensated rows agree at every such
`w`, and end before column `τ`. -/
theorem short_window_gap_rows {s₁ s₂ n τ i : ℕ} (s₁0 : 0 < s₁) (s₂0 : 0 < s₂)
    (cut₁₀ : IsCut A (s₁ - 1)) (cut₁₁ : IsCut A (s₁ + n))
    (cut₂₀ : IsCut A (s₂ - 1)) (cut₂₁ : IsCut A (s₂ + n))
    (τ0 : 0 < τ) (hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ) (iτ : i ≤ τ)
    (lead : ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) 0
      ≠ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse *ᵥ fun l => postForce (uS hA) τ l.val) 0)
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → w.val < i →
      (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₂0 cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w
        = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA s₁0 cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w)
    (ends : ∀ w : Fin (n + 1), 0 < w.val → w.val < i → ∀ l : Fin (n + 1), τ + w.val ≤ l.val →
      postRow (uS hA) (gapMask hA s₁0 cut₁₀ cut₁₁).inverse w 0 l = 0 ∧
        postRow (uS hA) (gapMask hA s₂0 cut₂₀ cut₂₁).inverse w 0 l = 0) :
    ∀ w : Fin (n + 1), 0 < w.val → w.val < i →
      (gapMask hA s₁0 cut₁₀ cut₁₁).stopPostRow (uS hA) w 0
          = (gapMask hA s₂0 cut₂₀ cut₂₁).stopPostRow (uS hA) w 0 ∧
        ∀ l : Fin (n + 1), τ ≤ l.val →
          (gapMask hA s₁0 cut₁₀ cut₁₁).stopPostRow (uS hA) w 0 l = 0 := by
  have u0 : coeff 0 (uS hA) = 1 := by rw [uS, PowerSeries.coeff_mk, uA_zero]
  set W₁ := gapMask hA s₁0 cut₁₀ cut₁₁ with hW₁
  set W₂ := gapMask hA s₂0 cut₂₀ cut₂₁ with hW₂
  have main : ∀ v (w : Fin (n + 1)), w.val = v → 0 < w.val → w.val < i →
      postRow (uS hA) W₁.inverse w 0 = postRow (uS hA) W₂.inverse w 0 ∧
        ∀ l : Fin (n + 1), τ ≤ l.val → postRow (uS hA) W₁.inverse w 0 l = 0 := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro w wv w0 wi
      refine stopped_rows W₁.isPaddedInverse W₂.isPaddedInverse W₁.card_eq W₂.card_eq (uS hA) u0
        τ0 hu w (by omega) (fun j j0 jw => ?_) (fun l hl => (ends w w0 wi l hl).1)
        (fun l hl => (ends w w0 wi l hl).2) (scalar w w0 wi) lead
      have jv : j.val ≠ 0 := fun c => j0 (Fin.ext c)
      have eq := (ih j.val (by omega) j rfl (by omega) (by omega)).1
      funext l
      have := congrFun eq l
      simp only [postRow, zero_mul, sub_zero] at this
      rw [Matrix.mul_sub, Matrix.sub_apply, this, sub_self, Pi.zero_apply]
  intro w w0 wi
  obtain ⟨e, z⟩ := main w.val w rfl w0 wi
  rw [stopPostRow_eq, stopPostRow_eq]
  exact ⟨e, z⟩

include hN in
/-- **The forward comparison of `lem:short-window-row`**, after the head adjustment: equal entries
at every row `0 < w < i` of the two gaps, when both rows end before column `τ + w`. -/
theorem short_window_forward {o₁ o₂ m n τ i : ℕ} (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    {S P : Finset (Fin (m + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog S P)
    (inputs₁ : gapS A o₁ m ⊆ S) (inputs₂ : gapS A o₂ m ⊆ S)
    (tests₁ : P ⊆ gapP A o₁ m) (tests₂ : P ⊆ gapP A o₂ m)
    (cut₁₀ : IsCut A (o₁ + (m + 1) - 1)) (cut₁₁ : IsCut A (o₁ + (m + 1) + n))
    (cut₂₀ : IsCut A (o₂ + (m + 1) - 1)) (cut₂₁ : IsCut A (o₂ + (m + 1) + n))
    (g₁ : o₁ + (m + 1) + n < N) (g₂ : o₂ + (m + 1) + n < N) (tn : m + 1 + n < N)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A → o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A → m + 1 + k.val ∈ boundaryX A)
    (τ0 : 0 < τ) (hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ) (iτ : i ≤ τ)
    (lead : ((gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val) 0
      ≠ ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val) 0)
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → w.val < i →
      (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w
        = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w)
    (ends : ∀ w : Fin (n + 1), 0 < w.val → w.val < i → ∀ l : Fin (n + 1), τ + w.val ≤ l.val →
      postRow (uS hA) (gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse w 0 l = 0 ∧
        postRow (uS hA) (gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse w 0 l = 0)
    (w : Fin (n + 1)) (w0 : 0 < w.val) (wi : w.val < i)
    (p : ℕ) (y₁ y₂ : Fin (N + 1)) (p₁ : y₁.val + p = o₁) (p₂ : y₂.val + p = o₂)
    (back : ∀ k, 1 ≤ k → backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k) :
    kernelEntry hA hN (o₁ + (m + 1) + w.val) y₁.val
      = kernelEntry hA hN (o₂ + (m + 1) + w.val) y₂.val := by
  obtain ⟨κ, adj⟩ := exists_backInput_adjusted hA hN h₁ h₂ y₁ y₂ p₁ p₂ back total weak unit
    inputs₁ inputs₂ tests₁ tests₂
  have rows := (short_window_gap_rows hA (s₁ := o₁ + (m + 1)) (s₂ := o₂ + (m + 1)) (n := n)
    (by omega) (by omega) cut₁₀ cut₁₁ cut₂₀ cut₂₁ τ0 hu iτ lead scalar ends w w0 wi).1
  exact entry_eq_of_adjusted hA hN (s₁ := o₁ + (m + 1)) (s₂ := o₂ + (m + 1)) (t := m + 1)
    (p := p + (m + 1)) (by omega) (by omega) cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ tn y₁ y₂ (by omega)
    (by omega) κ adj (by omega) (fun k hk => mem_filter.2 ⟨mem_univ _, inputs k hk⟩)
    (fun k hk => tests k (mem_filter.1 hk).2) w w0 rows

include hN in
/-- **`lem:short-window-row`** for a table `C` whose two placements are read on the gaps of a word
after the head adjustment, conditional on the reflection, the incoming comparison, the placements,
the common negative input and the ends of the rows: at every loss `e < j < n + i`, `j ≠ n + e`,
`d ∤ i - j`, the increment vanishes. -/
theorem short_window_row_of_gaps (C : ℤ → ℤ → HField) (b c d e t R i : ℤ) {o₁ o₂ m n τ ι : ℕ}
    (h₁ : o₁ + m < N) (h₂ : o₂ + m < N)
    {S P : Finset (Fin (m + 1))} (total : S.card = P.card + 1)
    (weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card)
    (unit : vec m (uS hA) ∈ homog S P)
    (inputs₁ : gapS A o₁ m ⊆ S) (inputs₂ : gapS A o₂ m ⊆ S)
    (tests₁ : P ⊆ gapP A o₁ m) (tests₂ : P ⊆ gapP A o₂ m)
    (cut₁₀ : IsCut A (o₁ + (m + 1) - 1)) (cut₁₁ : IsCut A (o₁ + (m + 1) + n))
    (cut₂₀ : IsCut A (o₂ + (m + 1) - 1)) (cut₂₁ : IsCut A (o₂ + (m + 1) + n))
    (g₁ : o₁ + (m + 1) + n < N) (g₂ : o₂ + (m + 1) + n < N) (tn : m + 1 + n < N)
    (inputs : ∀ k : Fin (n + 1), m + 1 + k.val ∈ boundaryY A → o₂ + (m + 1) + k.val ∈ boundaryY A)
    (tests : ∀ k : Fin (n + 1), o₂ + (m + 1) + k.val ∈ boundaryX A → m + 1 + k.val ∈ boundaryX A)
    (τ0 : 0 < τ) (hu : ∀ k < τ, coeff k (uS hA) ∈ lettersBefore τ) (ιτ : ι ≤ τ)
    (ιi : i = (ι : ℤ)) (ιn : ι ≤ n + 1)
    (lead : ((gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val) 0
      ≠ ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val) 0)
    (scalar : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι →
      (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w
        = (toep n (uS hA)⁻¹ *ᵥ ((gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse
          *ᵥ fun l => postForce (uS hA) τ l.val)) w)
    (ends : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι → ∀ l : Fin (n + 1), τ + w.val ≤ l.val →
      postRow (uS hA) (gapMask hA (s := o₁ + (m + 1)) (by omega) cut₁₀ cut₁₁).inverse w 0 l = 0 ∧
        postRow (uS hA) (gapMask hA (s := o₂ + (m + 1)) (by omega) cut₂₀ cut₂₁).inverse w 0 l = 0)
    (reflected : ∀ j, e < j → j < t - R + i →
      C (c - R - (t - R + i + e - j) + (t + i)) (c - R - (t - R + i + e - j) + e)
          - C (b - (t - R + i + e - j) + (t + i)) (b - (t - R + i + e - j) + e)
        = C (c - R - j + (t + i)) (c - R - j + e) - C (b - j + (t + i)) (b - j + e))
    (incoming : ∀ x p, R < x → x < t → 0 < p → p < t - R → placementDiff C (c - R) b x p = 0)
    (placements : ∀ w : Fin (n + 1), 0 < w.val → w.val < ι → e < i - w.val →
      i - w.val ≠ t - R + e → ∃ (p : ℕ) (y₁ y₂ : Fin (N + 1)),
        y₁.val + p = o₁ ∧ y₂.val + p = o₂ ∧
        (∀ k, 1 ≤ k → backInput hA hN o₁ y₁ k = backInput hA hN o₂ y₂ k) ∧
        C (c - R + (t + w.val)) (c - R - (i - w.val - e))
          = kernelEntry hA hN (o₁ + (m + 1) + w.val) y₁.val ∧
        C (b + (t + w.val)) (b - (i - w.val - e))
          = kernelEntry hA hN (o₂ + (m + 1) + w.val) y₂.val)
    (he : 0 ≤ e) {j : ℤ} (lower : e < j) (upper : j < t - R + i) (off : ¬d ∣ i - j)
    (center : j ≠ t - R + e) :
    C (c - R - j + (t + i)) (c - R - j + e) = C (b - j + (t + i)) (b - j + e) := by
  refine sub_eq_zero.1 <| short_window_row_of_forward C (c - R) b d e t R i
    (fun k => C (c - R - k + (t + i)) (c - R - k + e) - C (b - k + (t + i)) (b - k + e))
    (fun _ => rfl) (fun k a b' => ?_) incoming (fun w w0 wi hew hwn => ?_) he lower upper off center
  · rw [reflected k a b']
  obtain ⟨v, rfl⟩ : ∃ v : ℕ, w = (v : ℤ) := ⟨w.toNat, by omega⟩
  have vn : v < n + 1 := by omega
  obtain ⟨p, y₁, y₂, p₁, p₂, back, e₁, e₂⟩ := placements ⟨v, vn⟩ (show 0 < v by omega)
    (show v < ι by omega) hew hwn
  have eq := short_window_forward hA hN (n := n) (τ := τ) (i := ι) h₁ h₂ total weak unit inputs₁
    inputs₂ tests₁ tests₂ cut₁₀ cut₁₁ cut₂₀ cut₂₁ g₁ g₂ tn inputs tests τ0 hu ιτ lead scalar ends
    ⟨v, vn⟩ (show 0 < v by omega) (show v < ι by omega) p y₁ y₂ p₁ p₂ back
  unfold placementDiff
  rw [e₁, e₂, sub_eq_zero]
  exact eq

end SkewExistenceAyb.LagMarker
