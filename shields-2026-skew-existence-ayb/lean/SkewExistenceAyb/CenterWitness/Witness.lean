/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CenterWitness.Rows

/-!
# An instance of the data of `lem:center-reading` with a nonzero leading cycle

The inner `om` of pitch `12` and width `1`, all three outers `+ + a − a −`, the displacement
`η = 1` and the lists of period `b = 6`: the data `Original` and `Lists` hold together with
`F 0 ≠ 0` of least period `6`, as do the measurements `eq:shorter-lists`.  So the hypotheses of
`lem:center-reading` at `w = η > 0` are jointly satisfiable.

The pitch of `om` is that of the composite `om = beta ∘ chi`; the lists are read from the
period motion through `chi`, whose pitch is `6`.
-/

-- The rows are computed by one uniform tactic script, not every step of which is needed in
-- every case.
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

namespace SkewExistenceAyb.CenterWitness

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.CellsSec SkewExistenceAyb.Placements SkewExistenceAyb.Clocks.CenterAux
  SkewExistenceAyb.Clocks.CenterLists SkewExistenceAyb.Clocks.CenterCuts
open PowerSeries (coeff)

set_option maxRecDepth 20000

/-! ## The two comparisons -/

theorem om_rot : om.rotate.IsLegal := MarkedInner.isLegal_rotate om_legal

theorem chi_rot : chi.rotate.IsLegal := MarkedInner.isLegal_rotate chi_legal

theorem om_rot_period : om.rotate.period = ((12 : ℕ) : ℤ) := by
  rw [MarkedInner.period_rotate]; exact om_period

theorem hF : IsConnectedSkew (om.compose auxOuter) := om_legal.isConnectedSkew_compose hA

theorem hG : IsConnectedSkew (om.rotate.compose auxOuter) := om_rot.isConnectedSkew_compose hA

theorem span_F : span (om.compose auxOuter) = 61 := by
  rw [span_compose_nat om_legal om_period hA, span_auxOuter, om_width]

/-- The comparison of `om ∘ A` with `om ∘ A*`. -/
theorem cmpOm : Coequal (om.compose auxOuter) (om.compose (SkewGluing.rotate auxOuter)) 61 :=
  ⟨hF, om_legal.isConnectedSkew_compose hAr,
    cellSchur_compose_eq om_legal hA hAr (cellSchur_rotate auxOuter).symm, span_F⟩

/-- The comparison of `chi ∘ T` with `chi ∘ T*`. -/
theorem cmpChi : Coequal (chi.compose outerT) (chi.compose (SkewGluing.rotate outerT)) 61 :=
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

/-! ## The inputs of the composites -/

theorem uChi_F : uA (chi_legal.isConnectedSkew_compose hT) = uA hF :=
  Induction.uA_congr _ _ om_compose_aux.symm

theorem uChi_G : uA (chi_rot.isConnectedSkew_compose hT) = uA hG :=
  uA_translate _ _ (5, -1) om_rotate_compose_aux

theorem uF_low {k : ℕ} (hk : k < 12) : uA hF k = a k :=
  uA_low om_legal om_period (by norm_num) hA cell_connected hk

theorem uG_low {k : ℕ} (hk : k < 12) : uA hG k = b k :=
  uA_low om_rot om_rot_period (by norm_num) hA cell_connected hk

/-- The log row `n` of the comparison. -/
noncomputable def L (n : ℕ) : HField := logRow hF hG n

theorem dh_L {n : ℕ} (n0 : 0 < n) (n12 : n < 12) (ℓ : ℕ+) : dh ℓ (L n) = R n ℓ := by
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
      (SkewGluing.rotate (chi.compose (SkewGluing.rotate outerT))) 61 := by
    rw [om_compose_aux]; exact cmpChi.turn
  have e1 : cmpChi.turn.xM = h'.xM := by
    have tr : ∀ {F F' G : Diagram} (h : Coequal F G 61) (h' : Coequal F' G 61), F = F' →
        h.xM = h'.xM := by
      rintro F F' G h h' rfl; rfl
    exact tr _ _ om_compose_aux.symm
  rw [e1]
  refine xM_congr_right h' cmpOm.turn ?_
  have r1 : uA h'.right = uA (chi_rot.isConnectedSkew_compose hT) :=
    Induction.uA_congr _ _ turn_chi
  have r2 : uA cmpOm.turn.right = uA hG := Induction.uA_congr _ _ turn_om
  rw [r1, r2, uChi_G]

/-- `Q_G - Q_F` on the rows below the pitch. -/
theorem dQ_row {m : ℕ} (m0 : 0 < m) (m12 : m < 12) {c : ℕ} (c0 : 0 < c) :
    SkewExistenceAyb.ent cmpOm.turn.dQ m c = R m ⟨c, c0⟩ := by
  have h := turn_dQ om_legal hA hA cmpOm m0 (by omega : m ≤ 61) ⟨c, c0⟩
  exact h.trans (dh_L m0 m12 _)

/-- `R` with a natural letter. -/
noncomputable def D (m c : ℕ) : HField := SkewExistenceAyb.ent cmpOm.turn.dQ m c

theorem D_eq {m c : ℕ} (m0 : 0 < m) (m12 : m < 12) (ℓ : ℕ+) (e : (ℓ : ℕ) = c) :
    D m c = R m ℓ := by
  subst e
  exact dQ_row m0 m12 ℓ.pos

theorem R_high {m : ℕ} (m0 : 0 < m) (m6 : m ≤ 6) (ℓ : ℕ+) (h : m + 2 ≤ (ℓ : ℕ)) :
    R m ℓ = 0 := by
  interval_cases m
  exacts [R1_high ℓ h, R2_high ℓ h, R3_high ℓ h, R4_high ℓ h, R5_high ℓ h, R6_high ℓ h]

theorem D_high {m c : ℕ} (m0 : 0 < m) (m6 : m ≤ 6) (h : m + 2 ≤ c) : D m c = 0 := by
  exact (D_eq m0 (by omega) ⟨c, by omega⟩ rfl).trans (R_high m0 m6 _ h)

theorem D_zero {m : ℕ} (m0 : 0 < m) (m6 : m ≤ 5) :
    D m 0 = -∑ c ∈ range (m + 1), D m (c + 1) * hK (c + 1) :=
  dQ_zero cmpOm.turn (by omega) fun c hc => D_high m0 (by omega) (by omega)

theorem D_odd {m : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (c : ℕ) : D m c = 0 := by
  have pos : ∀ c, 0 < c → D m c = 0 := by
    intro c c0
    by_cases h : m + 2 ≤ c
    · exact D_high (by omega) (by omega) h
    have c6 : c ≤ 6 := by omega
    rcases hm with rfl | rfl | rfl <;> interval_cases c
    all_goals first
      | omega
      | exact (D_eq (by norm_num) (by norm_num) 1 rfl).trans R1_1
      | exact (D_eq (by norm_num) (by norm_num) 2 rfl).trans R1_2
      | exact (D_eq (by norm_num) (by norm_num) 1 rfl).trans R3_1
      | exact (D_eq (by norm_num) (by norm_num) 2 rfl).trans R3_2
      | exact (D_eq (by norm_num) (by norm_num) 3 rfl).trans R3_3
      | exact (D_eq (by norm_num) (by norm_num) 4 rfl).trans R3_4
      | exact (D_eq (by norm_num) (by norm_num) 1 rfl).trans R5_1
      | exact (D_eq (by norm_num) (by norm_num) 2 rfl).trans R5_2
      | exact (D_eq (by norm_num) (by norm_num) 3 rfl).trans R5_3
      | exact (D_eq (by norm_num) (by norm_num) 4 rfl).trans R5_4
      | exact (D_eq (by norm_num) (by norm_num) 5 rfl).trans R5_5
      | exact (D_eq (by norm_num) (by norm_num) 6 rfl).trans R5_6
  rcases Nat.eq_zero_or_pos c with rfl | c0
  · rw [D_zero (by omega) (by omega), sum_eq_zero fun c _ => ?_, neg_zero]
    rw [pos (c + 1) (Nat.succ_pos c), zero_mul]
  · exact pos c c0

/-! ## The paired product -/

/-- The coefficients of `1/(U U*)`. -/
noncomputable def w (t : ℕ) : HField := coeff t (wS cmpOm.turn.left)⁻¹

/-- The coefficients of `U U*`. -/
noncomputable def W (n : ℕ) : HField := ∑ k ∈ range (n + 1), a k * b (n - k)

theorem coeff_W {n : ℕ} (n12 : n < 12) : coeff n (wS cmpOm.turn.left) = W n := by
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

theorem w_rec {n : ℕ} (n0 : 0 < n) (n12 : n < 12) :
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

/-! ## The rows of the first block -/

/-- `[Y]_{m, m+1-u}` at the reflected input. -/
noncomputable def E (m u : ℕ) : HField := X m (61 - (m + 1 - u))

theorem entry {m j g : ℕ} (mN : m ≤ 61) (jN : j ≤ 61)
    (reach : ∀ c, j + g < c → D m c = 0) :
    X m (61 - j) = ∑ t ∈ range (g + 1), D m (j + t) * w t :=
  entry_formula cmpOm.turn mN jN reach

theorem E_sum {m u : ℕ} (m0 : 0 < m) (m5 : m ≤ 5) (u1 : u ≤ m + 1) :
    E m u = ∑ t ∈ range (u + 1), D m (m + 1 - u + t) * w t :=
  entry (by omega) (by omega) fun c hc => D_high m0 (by omega) (by omega)

/-- The lists: nonzero only at grade `0` on the classes `2`, `4` and at grade `4` on the classes
`4`, `0`. -/
noncomputable def Fl (u : ℕ) (z : ZMod 6) : HField :=
  if u = 0 then (if z = 2 then (hK 1)⁻¹ else if z = 4 then -(hK 1)⁻¹ else 0)
  else if u = 4 then (if z = 4 then E 4 4 else if z = 0 then -E 4 4 else 0)
  else 0

theorem Fl_reflect (u : ℕ) (u6 : u < 6) (z : ZMod 6) : Fl u (u - z) = -Fl u z := by
  have n : ∀ z : ZMod 6, (0 - z = 2 ↔ z = 4) ∧ (0 - z = 4 ↔ z = 2) ∧ (4 - z = 4 ↔ z = 0)
      ∧ (4 - z = 0 ↔ z = 4) ∧ ¬ (z = 2 ∧ z = 4) ∧ ¬ (z = 4 ∧ z = 0) := by decide
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n z
  unfold Fl
  by_cases u0 : u = 0
  · subst u0
    simp only [↓reduceIte, Nat.cast_zero, n1, n2]
    split_ifs with h4 h2 <;> simp_all
  by_cases u4 : u = 4
  · subst u4
    simp only [u0, ↓reduceIte, Nat.cast_ofNat, n3, n4]
    split_ifs with h0 h4 <;> simp_all
  simp [u0, u4]

theorem E_odd {m u : ℕ} (hm : m = 1 ∨ m = 3 ∨ m = 5) (u1 : u ≤ m + 1) : E m u = 0 := by
  rw [E_sum (by omega) (by omega) u1]
  exact sum_eq_zero fun t _ => by rw [D_odd hm, zero_mul]

theorem E_two {u : ℕ} (u3 : u ≤ 3) : E 2 u = Fl u 2 := by
  have h := hK_one_ne
  have d1 : D 2 1 = (2 * hK 1 ^ 3 - hK 3) / hK 1 ^ 2 :=
    (D_eq (by norm_num) (by norm_num) 1 rfl).trans R2_1
  have d2 : D 2 2 = -2 := (D_eq (by norm_num) (by norm_num) 2 rfl).trans R2_2
  have d3 : D 2 3 = 1 / hK 1 := (D_eq (by norm_num) (by norm_num) 3 rfl).trans R2_3
  have d0 : D 2 0 = -(D 2 1 * hK 1 + D 2 2 * hK 2 + D 2 3 * hK 3) := by
    rw [D_zero (by norm_num) (by norm_num)]
    simp [sum_range_succ]
  rw [E_sum (by norm_num) (by norm_num) (by omega)]
  interval_cases u <;>
    simp (decide := true) only [Fl, sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceIte, zero_add, add_zero, w_zero, w_rec, W, a_zero, b_zero, a1_eq, a2_eq, a_three,
      b1_eq, b2_eq, b3_eq, d0, d1, d2, d3, Nat.sub_self]
  all_goals field_simp
  all_goals ring

theorem E_four {u : ℕ} (u5 : u ≤ 5) : E 4 u = Fl u 4 := by
  have h := hK_one_ne
  have n : (4 : ZMod 6) ≠ 2 := by decide
  by_cases u4 : u = 4
  · subst u4
    simp [Fl]
  have d1 : D 4 1 = -(2 * hK 1 ^ 6 - 4 * hK 1 ^ 4 * hK 2 + 2 * hK 1 ^ 3 * hK 3 - hK 1 * hK 5
      + hK 3 ^ 2) / hK 1 ^ 3 := (D_eq (by norm_num) (by norm_num) 1 rfl).trans R4_1
  have d2 : D 4 2 = 2 * (hK 1 ^ 2 - hK 2) :=
    (D_eq (by norm_num) (by norm_num) 2 rfl).trans R4_2
  have d3 : D 4 3 = -(2 * hK 1 ^ 3 - hK 3) / hK 1 ^ 2 :=
    (D_eq (by norm_num) (by norm_num) 3 rfl).trans R4_3
  have d4 : D 4 4 = 2 := (D_eq (by norm_num) (by norm_num) 4 rfl).trans R4_4
  have d5 : D 4 5 = -(1 / hK 1) := (D_eq (by norm_num) (by norm_num) 5 rfl).trans R4_5
  have d6 : D 4 6 = 0 := D_high (by norm_num) (by norm_num) (by norm_num)
  have d0 : D 4 0 = -(D 4 1 * hK 1 + D 4 2 * hK 2 + D 4 3 * hK 3 + D 4 4 * hK 4
      + D 4 5 * hK 5) := by
    rw [D_zero (by norm_num) (by norm_num)]
    simp [sum_range_succ]
  rw [E_sum (by norm_num) (by norm_num) (by omega)]
  interval_cases u <;> (try omega) <;>
    simp (decide := true) only [Fl, sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub,
      ↓reduceIte, zero_add, add_zero, w_zero, w_rec, W, a_zero, b_zero, a1_eq, a2_eq, a_three,
      a4_eq, a5_eq, b1_eq, b2_eq, b3_eq, b4_eq, b_five, d0, d1, d2, d3, d4, d5, Nat.sub_self]
  all_goals field_simp
  all_goals ring

theorem E_eq {m u : ℕ} (m0 : 0 < m) (m5 : m ≤ 5) (u5 : u ≤ 5) (u1 : u ≤ m + 1) :
    E m u = Fl u (m : ZMod 6) := by
  have odd : ∀ m : ℕ, m = 1 ∨ m = 3 ∨ m = 5 → u ≤ m + 1 → E m u = Fl u (m : ZMod 6) := by
    intro m hm um
    rw [E_odd hm um]
    have n : ((1 : ZMod 6) ≠ 2 ∧ (1 : ZMod 6) ≠ 4 ∧ (1 : ZMod 6) ≠ 0)
        ∧ ((3 : ZMod 6) ≠ 2 ∧ (3 : ZMod 6) ≠ 4 ∧ (3 : ZMod 6) ≠ 0)
        ∧ ((5 : ZMod 6) ≠ 2 ∧ (5 : ZMod 6) ≠ 4 ∧ (5 : ZMod 6) ≠ 0) := by decide
    obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, c1, c2, c3⟩ := n
    unfold Fl
    rcases hm with rfl | rfl | rfl <;>
      simp only [Nat.cast_one, Nat.cast_ofNat, a1, a2, a3, b1, b2, b3, c1, c2, c3, ↓reduceIte,
        ite_self]
  interval_cases m
  · exact odd 1 (Or.inl rfl) u1
  · exact E_two (by omega)
  · exact odd 3 (Or.inr (Or.inl rfl)) u1
  · exact E_four (by omega)
  · exact odd 5 (Or.inr (Or.inr rfl)) u1

/-! ## The data of `chi` -/

/-- The data of the original words for `chi`, of pitch `6`. -/
theorem origChi :
    Original chi_legal 6 1 outerT outerT outerT 61 61 := by
  refine ⟨chi_period, by norm_num, chi_card, by norm_num, hT, hT, hT, ?_, ?_, ?_, cmpChi, cmpChi,
    fun i i0 i6 j hj => ?_, fun h => ?_⟩
  iterate 3 rw [span_outerT]; norm_num
  · rw [logRow_chi, dh_L i0 (by omega)]
    exact R_high i0 (by omega) j (by omega)
  · rw [chi_width] at h
    omega

/-- The period motion of the differentiated rows through `chi`. -/
theorem D_shift {m c : ℕ} (m0 : 0 < m) (m6 : m ≤ 5) (c0 : 0 < c) :
    D (m + 6) (c + 6) = D m c := by
  have e := diag_row chi_legal chi_period (by norm_num) chi_card hT m0 1
    (by rw [span_outerT]; omega) ⟨c, c0⟩ ⟨c + 6, by omega⟩ (by simp)
  rw [one_mul, logRow_chi, logRow_chi] at e
  refine (D_eq (by omega) (by omega) ⟨c + 6, by omega⟩ rfl).trans
    (Eq.trans ?_ (D_eq m0 (by omega) ⟨c, c0⟩ rfl).symm)
  have m12 : m < 12 := by omega
  have m18 : m + 6 < 12 := by omega
  have m7 : 0 < m + 6 := by omega
  exact (dh_L m7 m18 _).symm.trans (e.trans (dh_L m0 m12 _))

theorem D_six {m : ℕ} (m0 : 0 < m) (m4 : m ≤ 4) : D (m + 6) 6 = D m 0 := by
  refine (D_eq (m := m + 6) (by omega) (by omega) 6 rfl).trans ?_
  have d0 := D_zero m0 (by omega)
  interval_cases m
  · rw [R7_6, D_odd (Or.inl rfl)]
  · have d1 : D 2 1 = (2 * hK 1 ^ 3 - hK 3) / hK 1 ^ 2 :=
      (D_eq (by norm_num) (by norm_num) 1 rfl).trans R2_1
    have d2 : D 2 2 = -2 := (D_eq (by norm_num) (by norm_num) 2 rfl).trans R2_2
    have d3 : D 2 3 = 1 / hK 1 := (D_eq (by norm_num) (by norm_num) 3 rfl).trans R2_3
    have h := hK_one_ne
    rw [R8_6, d0]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, d1, d2, d3]
    field_simp
    ring
  · rw [R9_6, D_odd (Or.inr (Or.inl rfl))]
  · have d1 : D 4 1 = R 4 1 := D_eq (by norm_num) (by norm_num) 1 rfl
    have d2 : D 4 2 = R 4 2 := D_eq (by norm_num) (by norm_num) 2 rfl
    have d3 : D 4 3 = R 4 3 := D_eq (by norm_num) (by norm_num) 3 rfl
    have d4 : D 4 4 = R 4 4 := D_eq (by norm_num) (by norm_num) 4 rfl
    have d5 : D 4 5 = R 4 5 := D_eq (by norm_num) (by norm_num) 5 rfl
    have h := hK_one_ne
    rw [R10_6, d0]
    simp only [sum_range_succ, sum_range_zero, zero_add, Nat.reduceAdd, d1, d2, d3, d4, d5,
      R4_1, R4_2, R4_3, R4_4, R4_5]
    field_simp
    ring

/-! ## The rows of the second block -/

theorem X_shift {i j g : ℕ} (i0 : 0 < i) (k : ℕ) (iT : i + k * 6 < 60) (j0 : 0 < j)
    (jN : j + k * 6 ≤ 61) (e : j + g = i + 1) :
    X (i + k * 6) (61 - (j + k * 6)) = X i (61 - j) := by
  have h := origChi.entry_shift (i := i) (j := j) (g := g) (k := k) i0
    (by rw [span_outerT]; omega) j0 jN e
  rwa [xM_chi] at h

theorem X_skew (i j : ℕ) : X i j = -X j i := cmpOm.turn.ent_skew i j

/-- The skew placement: the row `m + 6` above the diagonal is a row of the second block. -/
theorem X_mirror {m u : ℕ} (m0 : 0 < m) (m5 : m ≤ 5) (u5 : u ≤ 5) (mu : m + 2 ≤ u) :
    X (m + 6) (61 - (m + 7 - u)) = -X (u - m + 6) (61 - (7 - m)) := by
  rw [X_skew]
  congr 1
  have h := X_shift (i := u - m + 6) (j := 7 - m) (g := u) (by omega) 8 (by omega) (by omega)
    (by omega) (by omega)
  rw [← h]
  congr 1 <;> omega

/-- Row `9` at grade `5`. -/
theorem X_nine : X (3 + 6) (61 - 5) = 0 := by
  have high : ∀ c, 7 ≤ c → D (3 + 6) c = 0 := fun c hc => by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 6 := ⟨c - 6, by omega⟩
    rw [D_shift (by norm_num) (by norm_num) (by omega), D_odd (Or.inr (Or.inl rfl))]
  have d5 : D (3 + 6) 5 = 0 := (D_eq (by norm_num) (by norm_num) 5 rfl).trans R9_5
  have d6 : D (3 + 6) 6 = 0 := (D_eq (by norm_num) (by norm_num) 6 rfl).trans R9_6
  rw [entry (g := 5) (by norm_num) (by norm_num) fun c hc => high c (by omega)]
  refine sum_eq_zero fun t ht => ?_
  rw [mem_range] at ht
  have : D (3 + 6) (5 + t) = 0 := by
    rcases t with - | - | t
    · exact d5
    · exact d6
    · exact high _ (by omega)
  rw [this, zero_mul]

/-- The border entry of the second block. -/
theorem X_border {m : ℕ} (m0 : 0 < m) (m4 : m ≤ 4) :
    X (m + 6) (61 - 6) = E m (m + 1) := by
  have high : ∀ c, m + 8 ≤ c → D (m + 6) c = 0 := fun c hc => by
    obtain ⟨d, rfl⟩ : ∃ d, c = d + 6 := ⟨c - 6, by omega⟩
    rw [D_shift m0 (by omega) (by omega), D_high m0 (by omega) (by omega)]
  rw [E_sum m0 (by omega) le_rfl,
    entry (g := m + 1) (by omega) (by norm_num) fun c hc => high c (by omega)]
  refine sum_congr rfl fun t _ => ?_
  rw [Nat.sub_self, zero_add]
  congr 1
  rcases Nat.eq_zero_or_pos t with rfl | t0
  · rw [add_zero, D_six m0 m4]
  · rw [add_comm 6 t, D_shift m0 (by omega) t0]

/-- The grades `u ≤ m + 1` of the row `m + 6`. -/
theorem X_block {m u : ℕ} (m0 : 0 < m) (m5 : m ≤ 5) (u5 : u ≤ 5) (u1 : u ≤ m + 1) :
    X (m + 6) (61 - (m + 7 - u)) = Fl u (m : ZMod 6) := by
  rw [← E_eq m0 m5 u5 u1]
  by_cases um : u ≤ m
  · have h := X_shift (i := m) (j := m + 1 - u) (g := u) m0 1 (by omega) (by omega) (by omega)
      (by omega)
    rw [one_mul, show m + 1 - u + 6 = m + 7 - u by omega] at h
    exact h
  have e : u = m + 1 := by omega
  subst e
  rw [show m + 7 - (m + 1) = 6 by omega]
  exact X_border m0 (by omega)

/-- **The rows of the second block**, at every grade. -/
theorem X_second {m u : ℕ} (m0 : 0 < m) (m5 : m ≤ 5) (u5 : u ≤ 5) (ui : u ≤ 1 + (m + 6)) :
    X (m + 6) (61 - (m + 7 - u)) = Fl u (m : ZMod 6) := by
  by_cases u1 : u ≤ m + 1
  · exact X_block m0 m5 u5 u1
  have mu : m + 2 ≤ u := by omega
  have zero : ∀ u m : ℕ, u = 3 ∨ u = 5 ∨ u = 4 ∧ (m = 1 ∨ m = 2) → Fl u (m : ZMod 6) = 0 := by
    intro u m h
    have n : (1 : ZMod 6) ≠ 4 ∧ (1 : ZMod 6) ≠ 0 ∧ (2 : ZMod 6) ≠ 4 ∧ (2 : ZMod 6) ≠ 0 := by
      decide
    obtain ⟨n1, n2, n3, n4⟩ := n
    rcases h with rfl | rfl | ⟨rfl, rfl | rfl⟩ <;> simp [Fl, n1, n2, n3, n4]
  have z : ∀ n : ℕ, 0 < n → n ≤ 4 → n + 1 ≠ 2 → n + 1 ≠ 4 →
      X (n + 6) (61 - 6) = 0 := by
    intro n n0 n4 h2 h4
    rw [X_border n0 n4, E_eq n0 (by omega) (by omega) le_rfl]
    have : n = 2 ∨ n = 4 := by omega
    rcases this with rfl | rfl
    · exact zero 3 2 (Or.inl rfl)
    · exact zero 5 4 (Or.inr (Or.inl rfl))
  have border : ∀ n : ℕ, 0 < n → n ≤ 4 → X (n + 6) (61 - 6) = 0 := by
    intro n n0 n4
    rw [X_border n0 n4, E_eq n0 (by omega) (by omega) le_rfl]
    have v : ∀ n : ℕ, n = 1 ∨ n = 3 → E n (n + 1) = 0 := fun n hn =>
      E_odd (by omega) le_rfl
    interval_cases n
    · rw [← E_eq (by norm_num) (by norm_num) (by norm_num) le_rfl]
      exact v 1 (Or.inl rfl)
    · exact zero 3 2 (Or.inl rfl)
    · rw [← E_eq (by norm_num) (by norm_num) (by norm_num) le_rfl]
      exact v 3 (Or.inr rfl)
    · exact zero 5 4 (Or.inr (Or.inl rfl))
  have rhs : Fl u (m : ZMod 6) = 0 := zero u m (by omega)
  rw [rhs, X_mirror m0 m5 u5 mu, neg_eq_zero]
  have cases : (u = 3 ∧ m = 1) ∨ (u = 4 ∧ m = 1) ∨ (u = 4 ∧ m = 2) ∨ (u = 5 ∧ m = 1)
      ∨ (u = 5 ∧ m = 2) ∨ (u = 5 ∧ m = 3) := by omega
  rcases cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact border 2 (by norm_num) (by norm_num)
  · exact border 3 (by norm_num) (by norm_num)
  · have s := X_mirror (m := 2) (u := 4) (by norm_num) (by norm_num) (by norm_num) le_rfl
    exact CharZero.eq_neg_self_iff.1 s
  · exact border 4 (by norm_num) (by norm_num)
  · have s := X_mirror (m := 2) (u := 5) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have n := X_nine
    rw [show (5 : ℕ) - 2 + 6 = 3 + 6 from rfl, show (7 : ℕ) - 2 = 5 from rfl]
    exact n
  · have s := X_mirror (m := 2) (u := 5) (by norm_num) (by norm_num) le_rfl (by norm_num)
    have n := X_nine
    rw [show (2 : ℕ) + 7 - 5 = 4 from rfl, show (5 : ℕ) - 2 + 6 = 3 + 6 from rfl,
      show (7 : ℕ) - 2 = 5 from rfl, n, neg_zero] at s
    exact s

/-! ## The lists -/

theorem listsChi : origChi.Lists Fl := by
  refine ⟨dvd_rfl, by norm_num, fun u u6 i i0 i12 ok ui _ => ?_, fun u u6 z => ?_⟩
  · change SkewExistenceAyb.ent cmpChi.turn.xM i (61 - (i + 1 - u)) = Fl u i
    rw [xM_chi]
    change X i (61 - (i + 1 - u)) = Fl u i
    have i6 : ¬ 6 ∣ i := by
      rcases ok with h | ⟨-, h⟩
      · exact h
      · rw [chi_width] at h
        omega
    by_cases c : i < 6
    · exact E_eq i0 (by omega) (by omega) (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 6 := ⟨i - 6, by omega⟩
    have m0 : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | h
      · exact absurd (by norm_num) i6
      · exact h
    have cast : ((m + 6 : ℕ) : ZMod 6) = m := by
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    rw [cast]
    exact X_second m0 (by omega) (by omega) (by omega)
  · rw [chi_width, Nat.cast_one, add_sub_cancel_right]
    exact Fl_reflect u u6 z

/-- The data of the original words for `om`, of pitch `12`. -/
theorem origOm : Original om_legal 12 1 auxOuter auxOuter auxOuter 61 61 := by
  refine ⟨om_period, by norm_num, om_card, by norm_num, hA, hA, hA, ?_, ?_, ?_, cmpOm, cmpOm,
    fun i i0 i12 j hj => ?_, fun h => ?_⟩
  iterate 3 rw [span_auxOuter]; norm_num
  · change dh j (L i) = 0
    by_cases c : i ≤ 6
    · rw [dh_L i0 i12]
      exact R_high i0 c j (by omega)
    obtain ⟨m, rfl⟩ : ∃ m, i = m + 6 := ⟨i - 6, by omega⟩
    have m0 : 0 < m := by omega
    obtain ⟨d, hd⟩ : ∃ d, (j : ℕ) = d + 6 := ⟨j - 6, by omega⟩
    rw [dh_L i0 i12, ← D_eq (by omega) (by omega) j hd, D_shift m0 (by omega) (by omega),
      D_high m0 (by omega) (by omega)]
  · rw [om_width] at h
    omega

/-- **`Lists` on the data of `om`.** -/
theorem listsOm : origOm.Lists Fl := by
  refine ⟨by norm_num, by norm_num, fun u u6 i i0 i18 _ ui om' => ?_, fun u u6 z => ?_⟩
  · have h := origChi.lists listsChi (u := u) (i := i) u6 i0 ui (by omega) (by omega)
      (by rwa [chi_width, ← om_width])
    rw [xM_chi] at h
    exact h
  · rw [om_width, Nat.cast_one, add_sub_cancel_right]
    exact Fl_reflect u u6 z

/-! ## The nonzero leading cycle -/

theorem Fl_ne : Fl 0 ≠ 0 := by
  intro h
  have := congrFun h 2
  simp only [Fl, ↓reduceIte, Pi.zero_apply, inv_eq_zero] at this
  exact hK_one_ne this

theorem Fl_least (p : ZMod 6) (h : Function.Periodic (Fl 0) p) : p = 0 := by
  have e := h 2
  have v : Fl 0 2 = (hK 1)⁻¹ := by simp [Fl]
  have v0 : (hK 1)⁻¹ ≠ 0 := inv_ne_zero hK_one_ne
  rw [v] at e
  simp only [Fl, ↓reduceIte] at e
  split_ifs at e with h2 h4
  · exact add_eq_left.1 h2
  · exact absurd (CharZero.neg_eq_self_iff.1 e) v0
  · exact absurd e.symm v0

/-- **The measurements of `eq:shorter-lists`** on the data of `om`, with `H = 0`, `b = d = 6` and
`c = 1`. -/
theorem shorterOm : ShorterLists origOm.orig 0 6 1 6 Fl := by
  have refl : ∀ u < 6, ∀ z : ZMod 6, Fl u (u - (0 : ℕ) - z) = -Fl u z := fun u u6 z => by
    rw [Nat.cast_zero, sub_zero]
    exact Fl_reflect u u6 z
  obtain ⟨reach, lists⟩ := shorterLists_entries origOm (b := 6) (H := 0) (c := 1) (F := Fl)
    (by norm_num) (by norm_num) (by rw [om_width]) rfl listsOm.data refl
  have n : (-1 : ZMod 6) ≠ 2 ∧ (-1 : ZMod 6) ≠ 4 ∧ (1 : ZMod 6) ≠ 2 ∧ (1 : ZMod 6) ≠ 4
      ∧ (0 : ZMod 6) ≠ 2 ∧ (0 : ZMod 6) ≠ 4 := by decide
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := n
  have low : ∀ z : ℤ, -1 ≤ z → z ≤ 1 → Fl 0 (z : ZMod 6) = 0 := by
    intro z z1 z2
    interval_cases z <;> simp [Fl, n1, n2, n3, n4, n5, n6]
  exact
    { width := by norm_num
      step := by norm_num
      dvd := dvd_rfl
      span := ⟨by norm_num, by norm_num⟩
      reach := reach
      lists := lists
      reflect := refl
      lead_period := by rw [ZMod.natCast_self]; exact fun x => by rw [add_zero]
      lead_least := fun p hp => by rw [Fl_least p hp, ZMod.val_zero]; exact dvd_zero _
      lead_blank := fun z z1 z2 => low z (by omega) (by omega)
      lower_blank := fun u u1 z hz _ => by
        have u0 : u = 0 := by omega
        subst u0
        exact low z (by omega) (by omega) }

/-- **The hypotheses of `lem:center-reading` at `w = η > 0` are jointly satisfiable** with a
nonzero leading cycle: `om` of pitch `12` and width `1`, the outers `+ + a − a −`, `b = d = 6`,
`η = c = 1`. -/
theorem center_reading_instance : ∃ (D : Original om_legal 12 1 auxOuter auxOuter auxOuter 61 61)
    (F : ℕ → ZMod 6 → HField), D.Lists F ∧ ShorterLists D.orig 0 6 1 6 F ∧
      OffsetGrowth F 0 6 6 ∧ F 0 ≠ 0 ∧ (∀ p, Function.Periodic (F 0) p → p = 0) ∧
      6 ∣ 12 ∧ 2 * 6 ≤ 12 ∧ 1 < 6 ∧ 1 = om.width % 6 :=
  ⟨origOm, Fl, listsOm, shorterOm, .base, Fl_ne, Fl_least, by norm_num, by norm_num,
    by norm_num, by rw [om_width]⟩

/-- **`lem:center-reading` on the instance**, conditional on `TwoOffsetsLongStatement`: every
realization of `om` with an outer of span at least two has a proper chart of period `6`. -/
theorem center_reading_om (two : TwoOffsetsLongStatement) {A : Diagram}
    (hA' : IsConnectedSkew A) (hs : 2 ≤ span A) :
    ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf (om.compose A) ∧ χ.period = (6 : ℕ) :=
  center_reading_of_twoOffsets two origOm shorterOm .base (by norm_num) (by norm_num)
    (by norm_num) (by rw [om_width]) hA' hs

end SkewExistenceAyb.CenterWitness
