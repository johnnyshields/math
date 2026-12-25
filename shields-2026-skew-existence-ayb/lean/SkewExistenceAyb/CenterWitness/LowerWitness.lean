/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.LowerRows

/-!
# An instance of the data of the lower comparison of `lem:center-reading`

The inner `om` of pitch `8` with the empty mark, all three outers `+ + a − a −`, `η = 0` and the
lists of period `b = 4`: the data `Original` and `Lists` hold together with `F 0 ≠ 0` of least
period `4`.  So the hypotheses of `lem:center-reading` at `w = η = 0` are jointly satisfiable.

The pitch of `om` is that of the composite `om = beta ∘ chi`; the lists are read from the
period motion through `chi`, whose pitch is `4`.
-/

-- The rows are computed by one uniform tactic script, not every step of which is needed in
-- every case.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace SkewExistenceAyb.CenterWitness.Lower

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.CellsSec SkewExistenceAyb.Placements SkewExistenceAyb.Clocks.CenterAux
  SkewExistenceAyb.Clocks.CenterLists SkewExistenceAyb.Clocks.CenterCuts
open PowerSeries (coeff)

set_option maxRecDepth 20000

/-! ## The two comparisons -/

theorem om_rot : om.rotate.IsLegal := MarkedInner.isLegal_rotate om_legal

theorem chi_rot : chi.rotate.IsLegal := MarkedInner.isLegal_rotate chi_legal

theorem om_rot_period : om.rotate.period = ((8 : ℕ) : ℤ) := by
  rw [MarkedInner.period_rotate]; exact om_period

theorem hF : IsConnectedSkew (om.compose auxOuter) := om_legal.isConnectedSkew_compose hA

theorem hG : IsConnectedSkew (om.rotate.compose auxOuter) := om_rot.isConnectedSkew_compose hA

theorem span_F : span (om.compose auxOuter) = 40 := by
  rw [span_compose_nat om_legal om_period hA, span_auxOuter, om_width]

/-- The comparison of `om ∘ A` with `om ∘ A*`. -/
theorem cmpOm : Coequal (om.compose auxOuter) (om.compose (SkewGluing.rotate auxOuter)) 40 :=
  ⟨hF, om_legal.isConnectedSkew_compose hAr,
    cellSchur_compose_eq om_legal hA hAr (cellSchur_rotate auxOuter).symm, span_F⟩

/-- The comparison of `chi ∘ T` with `chi ∘ T*`. -/
theorem cmpChi : Coequal (chi.compose outerT) (chi.compose (SkewGluing.rotate outerT)) 40 :=
  ⟨chi_legal.isConnectedSkew_compose hT,
    chi_legal.isConnectedSkew_compose (isConnectedSkew_rotate hT),
    cellSchur_compose_eq chi_legal hT (isConnectedSkew_rotate hT) (cellSchur_rotate outerT).symm,
    by rw [← om_compose_aux]; exact span_F⟩

theorem turn_om : SkewGluing.rotate (om.compose (SkewGluing.rotate auxOuter))
    = om.rotate.compose auxOuter := by
  rw [← MarkedInner.rotate_compose hAr.2.1 om, SkewGluing.rotate_rotate]

theorem turn_chi : SkewGluing.rotate (chi.compose (SkewGluing.rotate outerT))
    = chi.rotate.compose outerT := by
  rw [← MarkedInner.rotate_compose (isConnectedSkew_rotate hT).2.1 chi,
    SkewGluing.rotate_rotate]

theorem uChi_F : uA (chi_legal.isConnectedSkew_compose hT) = uA hF :=
  Induction.uA_congr _ _ om_compose_aux.symm

theorem uChi_G : uA (chi_rot.isConnectedSkew_compose hT) = uA hG :=
  uA_translate _ _ (2, -2) om_rotate_compose_aux

theorem uF_low {k : ℕ} (hk : k < 8) : uA hF k = a k :=
  uA_low om_legal om_period (by norm_num) hA cell_connected hk

theorem uG_low {k : ℕ} (hk : k < 8) : uA hG k = b k :=
  uA_low om_rot om_rot_period (by norm_num) hA cell_connected hk

/-- The log row `n` of the comparison. -/
noncomputable def L (n : ℕ) : HField := logRow hF hG n

theorem dh_L {n : ℕ} (n0 : 0 < n) (n8 : n < 8) (ℓ : ℕ+) : dh ℓ (L n) = R n ℓ := by
  rw [L, SkewExistenceAyb.Clocks.StripRows.dh_logRow _ _ _ n0, R, qa, qb,
    q_congr hF connA ℓ fun k hk => uF_low (by omega),
    q_congr hG connB ℓ fun k hk => uG_low (by omega)]

theorem logRow_chi (n : ℕ) : logRow (chi_legal.isConnectedSkew_compose hT)
    (chi_rot.isConnectedSkew_compose hT) n = L n := by
  have e : ∀ {X Y : Diagram} (hX : IsConnectedSkew X) (hY : IsConnectedSkew Y),
      uA hX = uA hY → zlog hX = zlog hY := fun hX hY h => by
    unfold zlog uS; rw [h]
  rw [L, logRow, logRow, e _ hF uChi_F, e _ hG uChi_G]

/-! ## The entries -/

/-- `[Y]` of the comparison. -/
noncomputable def X (i j : ℕ) : HField := SkewExistenceAyb.ent cmpOm.turn.xM i j

theorem xM_chi : cmpChi.turn.xM = cmpOm.turn.xM := by
  have h' : Coequal (om.compose auxOuter)
      (SkewGluing.rotate (chi.compose (SkewGluing.rotate outerT))) 40 := by
    rw [om_compose_aux]; exact cmpChi.turn
  have e1 : cmpChi.turn.xM = h'.xM := by
    have tr : ∀ {F F' G : Diagram} (h : Coequal F G 40) (h' : Coequal F' G 40), F = F' →
        h.xM = h'.xM := by
      rintro F F' G h h' rfl; rfl
    exact tr _ _ om_compose_aux.symm
  rw [e1]
  refine xM_congr_right h' cmpOm.turn ?_
  have r1 : uA h'.right = uA (chi_rot.isConnectedSkew_compose hT) :=
    Induction.uA_congr _ _ turn_chi
  have r2 : uA cmpOm.turn.right = uA hG := Induction.uA_congr _ _ turn_om
  rw [r1, r2, uChi_G]

/-- The entries of `Q_G - Q_F`. -/
noncomputable def D (m c : ℕ) : HField := SkewExistenceAyb.ent cmpOm.turn.dQ m c

theorem D_eq {m c : ℕ} (m0 : 0 < m) (m8 : m < 8) (ℓ : ℕ+) (e : (ℓ : ℕ) = c) :
    D m c = R m ℓ := by
  subst e
  have h := turn_dQ om_legal hA hA cmpOm m0 (by omega : m ≤ 40) ℓ
  exact h.trans (dh_L m0 m8 _)

theorem R_high {m : ℕ} (m0 : 0 < m) (m7 : m ≤ 7) (ℓ : ℕ+) (h : m < (ℓ : ℕ)) : R m ℓ = 0 := by
  interval_cases m
  exacts [R1_high ℓ h, R2_high ℓ h, R3_high ℓ h, R4_high ℓ h, R5_high ℓ h, R6_high ℓ h,
    R7_high ℓ h]

theorem D_high {m c : ℕ} (m0 : 0 < m) (m7 : m ≤ 7) (h : m < c) : D m c = 0 :=
  (D_eq m0 (by omega) ⟨c, by omega⟩ rfl).trans (R_high m0 m7 _ h)

theorem D_zero {m : ℕ} (m0 : 0 < m) (m7 : m ≤ 7) :
    D m 0 = -∑ c ∈ range m, D m (c + 1) * hK (c + 1) :=
  dQ_zero cmpOm.turn (by omega) fun c hc => D_high m0 m7 hc

theorem D1_1 : D 1 1 = -1 :=
  (D_eq (by norm_num) (by norm_num) 1 rfl).trans R1_1

theorem D1_0 : D 1 0 = -(D 1 1 * hK 1) := by
  rw [D_zero (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]

theorem D2_1 : D 2 1 = hK 1 :=
  (D_eq (by norm_num) (by norm_num) 1 rfl).trans R2_1

theorem D2_2 : D 2 2 = 0 :=
  (D_eq (by norm_num) (by norm_num) 2 rfl).trans R2_2

theorem D2_0 : D 2 0 = -(D 2 1 * hK 1 + D 2 2 * hK 2) := by
  rw [D_zero (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]

theorem D3_1 : D 3 1 = 2*hK 1 ^ 2 - 2*hK 2 :=
  (D_eq (by norm_num) (by norm_num) 1 rfl).trans R3_1

theorem D3_2 : D 3 2 = -2*hK 1 :=
  (D_eq (by norm_num) (by norm_num) 2 rfl).trans R3_2

theorem D3_3 : D 3 3 = 1 :=
  (D_eq (by norm_num) (by norm_num) 3 rfl).trans R3_3

theorem D3_0 : D 3 0 = -(D 3 1 * hK 1 + D 3 2 * hK 2 + D 3 3 * hK 3) := by
  rw [D_zero (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]

theorem D5_1 : D 5 1 = -hK 1 ^ 4 + 3*hK 1 ^ 2*hK 2 - 2*hK 1*hK 3 - 2*hK 2 ^ 2 + hK 4 :=
  (D_eq (by norm_num) (by norm_num) 1 rfl).trans R5_1

theorem D5_2 : D 5 2 = hK 1 ^ 3 - 4*hK 1*hK 2 + 2*hK 3 :=
  (D_eq (by norm_num) (by norm_num) 2 rfl).trans R5_2

theorem D5_3 : D 5 3 = -hK 1 ^ 2 + 2*hK 2 :=
  (D_eq (by norm_num) (by norm_num) 3 rfl).trans R5_3

theorem D5_4 : D 5 4 = hK 1 :=
  (D_eq (by norm_num) (by norm_num) 4 rfl).trans R5_4

theorem D5_5 : D 5 5 = -1 :=
  (D_eq (by norm_num) (by norm_num) 5 rfl).trans R5_5

theorem D5_0 : D 5 0 = -(D 5 1 * hK 1 + D 5 2 * hK 2 + D 5 3 * hK 3 + D 5 4 * hK 4 + D 5 5 * hK 5)
    := by
  rw [D_zero (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]

theorem D6_1 : D 6 1 = -2*hK 1 ^ 5 + 4*hK 1 ^ 3*hK 2 - 2*hK 1*hK 4 + hK 5 :=
  (D_eq (by norm_num) (by norm_num) 1 rfl).trans R6_1

theorem D6_2 : D 6 2 = hK 1 ^ 4 :=
  (D_eq (by norm_num) (by norm_num) 2 rfl).trans R6_2

theorem D6_3 : D 6 3 = -hK 3 :=
  (D_eq (by norm_num) (by norm_num) 3 rfl).trans R6_3

theorem D6_4 : D 6 4 = -hK 1 ^ 2 :=
  (D_eq (by norm_num) (by norm_num) 4 rfl).trans R6_4

theorem D6_5 : D 6 5 = hK 1 :=
  (D_eq (by norm_num) (by norm_num) 5 rfl).trans R6_5

theorem D6_6 : D 6 6 = 0 :=
  (D_eq (by norm_num) (by norm_num) 6 rfl).trans R6_6

theorem D6_0 : D 6 0 = -(D 6 1 * hK 1 + D 6 2 * hK 2 + D 6 3 * hK 3 + D 6 4 * hK 4 + D 6 5 * hK 5
    + D 6 6 * hK 6) := by
  rw [D_zero (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]

theorem D7_1 : D 7 1 = -hK 1 ^ 6 + 4*hK 1 ^ 3*hK 3 + 3*hK 1 ^ 2*hK 2 ^ 2 - 6*hK 1 ^ 2*hK 4 - 6*hK
    1*hK 2*hK 3 + 4*hK 1*hK 5 - 2*hK 2 ^ 3 + 4*hK 2*hK 4 + hK 3 ^ 2 - 2*hK 6 :=
  (D_eq (by norm_num) (by norm_num) 1 rfl).trans R7_1

theorem D7_2 : D 7 2 = 2*hK 1 ^ 3*hK 2 - 3*hK 1 ^ 2*hK 3 - 6*hK 1*hK 2 ^ 2 + 4*hK 1*hK 4 + 4*hK
    2*hK 3 - 2*hK 5 :=
  (D_eq (by norm_num) (by norm_num) 2 rfl).trans R7_2

theorem D7_3 : D 7 3 = hK 1 ^ 4 - 3*hK 1 ^ 2*hK 2 + 2*hK 1*hK 3 + 2*hK 2 ^ 2 - hK 4 :=
  (D_eq (by norm_num) (by norm_num) 3 rfl).trans R7_3

theorem D7_4 : D 7 4 = -2*hK 1 ^ 3 + 4*hK 1*hK 2 - hK 3 :=
  (D_eq (by norm_num) (by norm_num) 4 rfl).trans R7_4

theorem D7_5 : D 7 5 = 2*hK 1 ^ 2 - 2*hK 2 :=
  (D_eq (by norm_num) (by norm_num) 5 rfl).trans R7_5

theorem D7_6 : D 7 6 = -2*hK 1 :=
  (D_eq (by norm_num) (by norm_num) 6 rfl).trans R7_6

theorem D7_7 : D 7 7 = 1 :=
  (D_eq (by norm_num) (by norm_num) 7 rfl).trans R7_7

theorem D7_0 : D 7 0 = -(D 7 1 * hK 1 + D 7 2 * hK 2 + D 7 3 * hK 3 + D 7 4 * hK 4 + D 7 5 * hK 5
    + D 7 6 * hK 6 + D 7 7 * hK 7) := by
  rw [D_zero (by norm_num) (by norm_num)]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd]

/-! ## The paired product -/

/-- The coefficients of `1/(U U*)`. -/
noncomputable def w (t : ℕ) : HField := coeff t (wS cmpOm.turn.left)⁻¹

/-- The coefficients of `U U*`. -/
noncomputable def W (n : ℕ) : HField := ∑ k ∈ range (n + 1), a k * b (n - k)

theorem coeff_W {n : ℕ} (n8 : n < 8) : coeff n (wS cmpOm.turn.left) = W n := by
  unfold wS W
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine sum_congr rfl fun k hk => ?_
  rw [mem_range] at hk
  have r : uA (isConnectedSkew_rotate cmpOm.turn.left)
      = uA (om_rot.isConnectedSkew_compose hAr) :=
    Induction.uA_congr _ _ (MarkedInner.rotate_compose hA.2.1 om).symm
  simp only [uS, PowerSeries.coeff_mk]
  rw [show uA cmpOm.turn.left k = a k from uF_low (by omega), r]
  congr 1
  exact uA_low om_rot om_rot_period (by norm_num) hAr cell_connected (by omega)

theorem w_zero : w 0 = 1 := by
  rw [w, PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.constantCoeff_inv]
  have h : PowerSeries.constantCoeff (wS cmpOm.turn.left) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_W (by norm_num)]
    simp [W, a_zero, b_zero]
  rw [h, inv_one]

theorem w_rec {n : ℕ} (n0 : 0 < n) (n8 : n < 8) :
    w n = -∑ k ∈ range n, W (k + 1) * w (n - 1 - k) := by
  have c0 : PowerSeries.constantCoeff (wS cmpOm.turn.left) ≠ 0 := constantCoeff_wS _
  have e := congrArg (coeff n) (PowerSeries.mul_inv_cancel _ c0)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (by omega), sum_range_succ'] at e
  have z : coeff 0 (wS cmpOm.turn.left) = 1 := by
    rw [coeff_W (by norm_num)]; simp [W, a_zero, b_zero]
  rw [z, one_mul, Nat.sub_zero] at e
  have s : ∑ k ∈ range n, coeff (k + 1) (wS cmpOm.turn.left)
        * coeff (n - (k + 1)) (wS cmpOm.turn.left)⁻¹
      = ∑ k ∈ range n, W (k + 1) * w (n - 1 - k) := by
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [coeff_W (by omega), w, show n - (k + 1) = n - 1 - k by omega]
  rw [s] at e
  exact eq_neg_of_add_eq_zero_right e

/-! ## The lists -/

/-- `[Y]_{m, m-u}` at the reflected input. -/
noncomputable def E (m u : ℕ) : HField := X m (40 - (m - u))

theorem E_sum {m u : ℕ} (m0 : 0 < m) (m7 : m ≤ 7) (um : u ≤ m) :
    E m u = ∑ t ∈ range (u + 1), D m (m - u + t) * w t :=
  entry_formula cmpOm.turn (by omega) (by omega) fun c hc => D_high m0 m7 (by omega)

/-- The lists of grades `0`, `1`, `3`; those of grade `2` vanish. -/
noncomputable def Fl (u : ℕ) (z : ZMod 4) : HField :=
  if u = 0 then (if z = 1 then -1 else if z = 3 then 1 else 0)
  else if u = 1 then (if z = 2 then hK 1 else if z = 3 then -hK 1 else 0)
  else if u = 3 then
    (if z = 3 then -hK 1 ^ 3 else if z = 0 then hK 1 ^ 3
      else if z = 1 then hK 1 ^ 3 - 2 * hK 1 * hK 2 + hK 3
      else -(hK 1 ^ 3 - 2 * hK 1 * hK 2 + hK 3))
  else 0

theorem Fl_reflect (u : ℕ) (u4 : u < 4) (z : ZMod 4) : Fl u (u - z) = -Fl u z := by
  have n : ∀ z : ZMod 4, (0 - z = 1 ↔ z = 3) ∧ (0 - z = 3 ↔ z = 1) ∧ (1 - z = 2 ↔ z = 3)
      ∧ (1 - z = 3 ↔ z = 2) ∧ (3 - z = 3 ↔ z = 0) ∧ (3 - z = 0 ↔ z = 3) ∧ (3 - z = 1 ↔ z = 2)
      ∧ ¬ (z = 1 ∧ z = 3) ∧ ¬ (z = 2 ∧ z = 3) ∧ ¬ (z = 3 ∧ z = 0) := by decide
  have c : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by revert z; decide
  obtain ⟨n1, n2, n3, n4, n5, n6, n7, -, -, -⟩ := n z
  have d : (0 : ZMod 4) ≠ 1 ∧ (0 : ZMod 4) ≠ 2 ∧ (0 : ZMod 4) ≠ 3 ∧ (1 : ZMod 4) ≠ 0
      ∧ (1 : ZMod 4) ≠ 2 ∧ (1 : ZMod 4) ≠ 3 ∧ (2 : ZMod 4) ≠ 0 ∧ (2 : ZMod 4) ≠ 1
      ∧ (2 : ZMod 4) ≠ 3 ∧ (3 : ZMod 4) ≠ 0 ∧ (3 : ZMod 4) ≠ 1 ∧ (3 : ZMod 4) ≠ 2 := by decide
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := d
  interval_cases u <;> simp only [Fl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, n1, n2, n3,
    n4, n5, n6, n7, one_ne_zero, ↓reduceIte, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one,
        Nat.reduceEqDiff] <;>
    rcases c with rfl | rfl | rfl | rfl <;>
    simp only [d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, ↓reduceIte, neg_zero, neg_neg,
      Nat.reduceEqDiff]

theorem E_eq {m u : ℕ} (m0 : 0 < m) (m7 : m ≤ 7) (m4 : m ≠ 4) (u3 : u ≤ 3) (um : u ≤ m) :
    E m u = Fl u (m : ZMod 4) := by
  rw [E_sum m0 m7 um]
  interval_cases m <;> interval_cases u <;> (try omega) <;>
    simp (decide := true) only [Fl, sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceIte, zero_add, add_zero, w_zero, w_rec, W, a_zero, b_zero, a1_eq, a2_eq, a3_eq,
      b1_eq, b2_eq, b3_eq, Nat.sub_self,
      D1_0, D2_0, D3_0, D5_0, D6_0, D7_0,
      D1_1, D2_1, D2_2, D3_1, D3_2, D3_3, D5_1, D5_2, D5_3, D5_4, D5_5, D6_1, D6_2, D6_3, D6_4,
          D6_5, D6_6, D7_1, D7_2, D7_3, D7_4, D7_5, D7_6, D7_7]
  all_goals ring

/-! ## The data -/

/-- The data of the original words for `chi`, of pitch `4`. -/
theorem origChi : Original chi_legal 4 0 outerT outerT outerT 40 40 := by
  refine ⟨chi_period, by norm_num, chi_card, by norm_num, hT, hT, hT, ?_, ?_, ?_, cmpChi, cmpChi,
    fun i i0 i4 j hj => ?_, fun h => ?_⟩
  iterate 3 rw [span_outerT]; norm_num
  · rw [logRow_chi, dh_L i0 (by omega)]
    exact R_high i0 (by omega) j (by omega)
  · rw [chi_width] at h
    omega

theorem listsChi : origChi.Lists Fl := by
  refine ⟨dvd_rfl, by norm_num, fun u u4 i i0 i8 ok ui _ => ?_, fun u u4 z => ?_⟩
  · change SkewExistenceAyb.ent cmpChi.turn.xM i (40 - (i + 0 - u)) = Fl u i
    rw [xM_chi, add_zero]
    have i4 : ¬ 4 ∣ i := by
      rcases ok with h | ⟨-, h⟩
      · exact h
      · rw [chi_width] at h
        omega
    exact E_eq i0 (by omega) (fun h => i4 (h ▸ dvd_rfl)) (by omega) (by omega)
  · rw [chi_width, Nat.cast_zero, add_zero, sub_zero]
    exact Fl_reflect u u4 z

/-- The data of the original words for `om`, of pitch `8`. -/
theorem origOm : Original om_legal 8 0 auxOuter auxOuter auxOuter 40 40 := by
  refine ⟨om_period, by norm_num, om_card, by norm_num, hA, hA, hA, ?_, ?_, ?_, cmpOm, cmpOm,
    fun i i0 i8 j hj => ?_, fun h => ?_⟩
  iterate 3 rw [span_auxOuter]; norm_num
  · change dh j (L i) = 0
    rw [dh_L i0 i8]
    exact R_high i0 (by omega) j (by omega)
  · rw [om_width] at h
    omega

/-- **`Lists` on the data of `om`.** -/
theorem listsOm : origOm.Lists Fl := by
  refine ⟨by norm_num, by norm_num, fun u u4 i i0 i12 _ ui om' => ?_, fun u u4 z => ?_⟩
  · have h := origChi.lists listsChi (u := u) (i := i) u4 i0 ui (by omega) (by omega)
      (by rwa [chi_width, ← om_width])
    rw [xM_chi] at h
    exact h
  · rw [om_width, Nat.cast_zero, add_zero, sub_zero]
    exact Fl_reflect u u4 z

theorem Fl_ne : Fl 0 ≠ 0 := by
  intro h
  have := congrFun h 1
  simp only [Fl, ↓reduceIte, Pi.zero_apply, neg_eq_zero] at this
  exact one_ne_zero this

theorem Fl_least (p : ZMod 4) (h : Function.Periodic (Fl 0) p) : p = 0 := by
  have e := h 1
  have v : Fl 0 1 = -1 := by simp [Fl]
  rw [v] at e
  simp only [Fl, ↓reduceIte] at e
  split_ifs at e with h2 h4
  · exact add_eq_left.1 h2
  · exact absurd (CharZero.eq_neg_self_iff.1 e) one_ne_zero
  · exact absurd e.symm (neg_ne_zero.2 one_ne_zero)

/-- **The hypotheses of `lem:center-reading` at `w = η = 0` are jointly satisfiable** with a
nonzero leading cycle: `om` of pitch `8`, the outers `+ + a − a −`, `b = 4`. -/
theorem center_reading_instance : ∃ (D : Original om_legal 8 0 auxOuter auxOuter auxOuter 40 40)
    (F : ℕ → ZMod 4 → HField), D.Lists F ∧ 2 * 4 ≤ 8 ∧ F 0 ≠ 0 ∧
      (∀ p, Function.Periodic (F 0) p → p = 0) :=
  ⟨origOm, Fl, listsOm, by norm_num, Fl_ne, Fl_least⟩

/-- **`lem:center-reading` on the instance**: every realization of `om` with an outer of
span at least two has a proper chart of period `4`. -/
theorem center_reading_om {A : Diagram}
    (hA' : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (om.compose A) ∧ χ.period = (4 : ℕ) :=
  center_reading_of_twoCuts origOm listsOm (by norm_num) Fl_ne Fl_least hA' hs

end SkewExistenceAyb.CenterWitness.Lower
