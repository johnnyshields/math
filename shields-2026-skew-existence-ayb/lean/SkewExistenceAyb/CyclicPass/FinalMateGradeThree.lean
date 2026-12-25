/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateOppositeLog
import SkewExistenceAyb.History.GapSolve

/-!
# The single aligned grade-three crossing

The two strict crossing starts are `D-2` and `D-1` and are reflected partners.
At this grade the entire short-cap period defect is one scalar times a pair
of opposite residues. The later physical coefficient has two retained carrier
terms; the low fitted polarized equations do not determine that scalar.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset Matrix SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Forces SkewExistenceAyb.History SkewExistenceAyb.LastColumn
  SkewExistenceAyb.Layers SkewExistenceAyb.Shifted
open PowerSeries (coeff)

private noncomputable def gradeThreePulse (D b : ℕ) : HField :=
  if b % D = D - 2 then 1 else if b % D = D - 1 then -1 else 0

private theorem gradeThreePulse_period (D : ℕ) : ∀ b, gradeThreePulse D (b + D) = gradeThreePulse D b := by
  intro b
  simp [gradeThreePulse]

private theorem gradeThreePulse_interior {D b : ℕ} (fit : b + 3 ≤ D) :
    gradeThreePulse D b = 0 := by
  have h : b % D = b := Nat.mod_eq_of_lt (by omega)
  simp [gradeThreePulse, h, show b ≠ D - 2 by omega, show b ≠ D - 1 by omega]

/-- The physical log derivative at grade three contains the target and exactly
three preceding compensated coefficients. -/
theorem final_grade_three_log_row {F G : Diagram} {N I : ℕ}
    (h : Coequal F G N) (I3 : 3 < I) (IN : I ≤ N)
    (below : ∀ a b, a + b < N → ent h.xM a b = 0) :
    dh (I - 3).toPNat' (logRow h.left h.right I) =
      ent h.xM I (N - I + 3) + ent h.xM I (N - I + 2) * coeff 1 (wS h.left) +
        ent h.xM I (N - I + 1) * coeff 2 (wS h.left) +
        ent h.xM I (N - I) * coeff 3 (wS h.left) := by
  rw [final_stabilized_log_coefficient h I3 IN below]
  have c0 : coeff 0 (wS h.left) = 1 := by
    rw [coeff_wS]
    simp [pairedW, uA_zero]
  norm_num [sum_range_succ, c0]
  ring

private theorem gradeThree_front_mod {B : ℕ → HField} {D f : ℕ} (f0 : 0 < f)
    (inside : ∀ b, b + f + 3 ≤ D → B (b + f) = B b) :
    ∀ b, b + 3 ≤ D → B b = B (b % f) := by
  intro b fit
  have aux : ∀ k, b % f + f * k + 3 ≤ D → B (b % f + f * k) = B (b % f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.mul_succ, ← Nat.add_assoc] at hk ⊢
      exact (inside _ hk).trans (ih (by omega))
  have e := aux (b / f) (by rwa [Nat.mod_add_div])
  rwa [Nat.mod_add_div] at e

/-- All aligned grade-three short-cap values are fixed by the fitted data
except one scalar at `D-2`; reflection inserts its negative at `D-1`. -/
theorem final_grade_three_profile_defect {B : ℕ → HField} {D f : ℕ}
    (fD : f ∣ D) (f3 : 3 < f) (two : 2 * f ≤ D)
    (period : ∀ b, B (b + D) = B b)
    (odd : ∀ b, b + 3 ≤ D → B b = -B (D - 3 - b))
    (tail : B (D - 2) = -B (D - 1))
    (inside : ∀ b, b + f + 3 ≤ D → B (b + f) = B b) :
    ∀ b, B b = B (b % f) + (B (D - 2) - B (f - 2)) * gradeThreePulse D b := by
  have D0 : 0 < D := by omega
  have reduce := gradeThree_front_mod (by omega : 0 < f) inside
  have parity : B (f - 2) = -B (f - 1) := by
    rw [odd (f - 2) (by omega), show D - 3 - (f - 2) = D - f - 1 by omega]
    congr 1
    rw [reduce (D - f - 1) (by omega), reduce (f - 1) (by omega),
      show D - f - 1 = (f - 1) + (D - 2 * f) by omega]
    have e : (f - 1 + (D - 2 * f)) % f = (f - 1) % f := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_sub fD (dvd_mul_left f 2)),
        add_zero, Nat.mod_mod]
    rw [e]
  have endMods (j : ℕ) (j0 : 0 < j) (jf : j < f) : (D - j) % f = f - j := by
    rw [show D - j = (f - j) + (D - f) by omega, Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (Nat.dvd_sub fD (dvd_refl f)), add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : f - j < f)]
  intro b
  have per := periodic_mul period (b / D) (b % D)
  rw [Nat.mul_comm (b / D) D, Nat.mod_add_div] at per
  rw [per, ← Nat.mod_mod_of_dvd b fD]
  let c := b % D
  change B c = B (c % f) + (B (D - 2) - B (f - 2)) * gradeThreePulse D b
  have cD : c < D := Nat.mod_lt _ D0
  by_cases hc : c + 3 ≤ D
  · have p0 : gradeThreePulse D b = gradeThreePulse D c := by
      simp [gradeThreePulse, c]
    rw [p0, gradeThreePulse_interior hc, mul_zero, add_zero, reduce c hc]
  · have e : c = D - 2 ∨ c = D - 1 := by omega
    rcases e with e | e
    · rw [e, endMods 2 (by omega) (by omega)]
      simp [gradeThreePulse, show b % D = D - 2 from e]
    · rw [e, endMods 1 (by omega) (by omega), tail, parity]
      have off : D - 1 ≠ D - 2 := by omega
      simp only [gradeThreePulse, show b % D = D - 1 from e, ite_eq_right off, ite_true]
      ring

/-- The single grade-three crossing has a physical price at the later test.
The two carrier coefficients are the actual `x_D^(t-3)` and
`x_(N-2D-1)^(t-3)`; the remaining sum retains all other grades. -/
theorem final_grade_three_later_price {X W : ℕ → ℕ → HField} {N D t f : ℕ}
    (DN : D ∣ N) (fit : 2 * D + 1 ≤ N) (tD : t < D) (t4 : 4 ≤ t)
    (skX : ∀ a b, X a b = -X b a) (lag : ∀ a < D, ∀ b, X a b = 0)
    (period : ∀ b, W 3 (b + D) = W 3 b)
    (balance : cycSum (carrierList X N) W t D (D - t + 1) (N - (2 * D + 1)) = 0) :
    let a := t - 3
    let j := D - t + 1
    let k := N - (2 * D + 1)
    carrierList X N a D * (W 3 (D - 2) - W 3 (f - 2)) =
      carrierList X N a D * (W 3 j - W 3 (f - 2)) +
      carrierList X N a k * (W 3 0 - W 3 (t - 4)) +
      ∑ v ∈ (range (t + 1)).erase a, triple (carrierList X N) W t v D j k := by
  dsimp only
  have e := final_stabilized_crossing_priced (z := 3) (i := 1) DN fit tD (by decide)
    (by omega) skX lag period balance
  dsimp only at e
  rw [show D - 3 + 1 = D - 2 by omega, show t - 3 - 1 = t - 4 by omega] at e
  linear_combination e

/-- The first three possible later-source dates have zero slope in the
grade-three probe. At `t=n` this is the already paid current vertical
coefficient. At `n+1,n+2` the original minimum forbids the cost. -/
theorem final_grade_three_early_source_blind {X W : ℕ → ℕ → HField} {N p n D t d : ℕ}
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (D0 : 0 < D) (two : 2 * D ≤ p)
    (n3 : 3 ≤ n) (nt : n ≤ t) (tn : t ≤ n + 2) (tD : t < D)
    (fit : D + (t - 3) ≤ N) (d3 : 3 ≤ d)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (per0 : listPeriod (W 0) = d)
    (minimum : MinWeight (carrierList X N) W n p)
    (du : d ∣ n - 3) (paid : carrierList X N (n - 3) D = 0) :
    carrierList X N (t - 3) D = 0 := by
  rcases nt.eq_or_lt with eq | lt
  · simpa [← eq] using paid
  have dL : d ∣ periodLCM (fun v => listPeriod (W v)) (n - (t - 3)) := by
    rw [← per0]
    exact period_dvd_periodLCM _ (by omega : 0 < n - (t - 3))
  have off : ¬ periodLCM (fun v => listPeriod (W v)) (n - (t - 3)) ∣ t - 3 := by
    intro div
    have e := Nat.dvd_sub (dL.trans div) du
    rw [show t - 3 - (n - 3) = t - n by omega] at e
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) e
  exact final_stabilized_crossing_slope_zero skX pN D0 two tD fit (by omega)
    periodP minimum off

/-- The pulse is skew on all true reflected reads of the grade-three array.
It can therefore be varied on the whole measured cycle, not just at one
isolated opposite entry. -/
theorem final_grade_three_pulse_reflect {N D b : ℕ} (DN : D ∣ N) (D3 : 3 < D)
    (fit : b + 3 ≤ N) :
    gradeThreePulse D b = -gradeThreePulse D (N - b - 3) := by
  let c := N - b - 3
  have sum : b + c + 3 = N := by dsimp [c]; omega
  have mr : D ∣ b % D + c % D + 3 := by
    have left := Nat.mod_add_div b D
    have right := Nat.mod_add_div c D
    have e := Nat.dvd_sub DN
      (dvd_add (dvd_mul_right D (b / D)) (dvd_mul_right D (c / D)))
    rwa [show N - (D * (b / D) + D * (c / D)) = b % D + c % D + 3 by omega] at e
  have swap (x y : ℕ) (xD : x < D) (yD : y < D) (dv : D ∣ x + y + 3) :
      (x = D - 2 → y = D - 1) ∧ (x = D - 1 → y = D - 2) := by
    constructor
    · intro hx
      have e := Nat.dvd_sub dv (dvd_refl D)
      rw [show x + y + 3 - D = y + 1 by omega] at e
      have le := Nat.le_of_dvd (by omega : 0 < y + 1) e
      omega
    · intro hx
      have e := Nat.dvd_sub dv (dvd_refl D)
      rw [show x + y + 3 - D = y + 2 by omega] at e
      have le := Nat.le_of_dvd (by omega : 0 < y + 2) e
      have rev : y + 2 ≤ D := by
        by_contra no
        exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega) : ¬ D ∣ y + 2 - D)
          (Nat.dvd_sub e (dvd_refl D))
      omega
  have bD := Nat.mod_lt b (by omega : 0 < D)
  have cD := Nat.mod_lt c (by omega : 0 < D)
  have e := swap (b % D) (c % D) bD cD mr
  have e' := swap (c % D) (b % D) cD bD (by rwa [Nat.add_comm (c % D) (b % D)])
  change gradeThreePulse D b = -gradeThreePulse D c
  unfold gradeThreePulse
  split_ifs <;> first | contradiction | omega | simp_all

/-- Vary the one grade-three crossing discrepancy coherently, together with its
reflected partner and all period lifts. -/
noncomputable def gradeThreeCorrection (W : ℕ → ℕ → HField) (D : ℕ) (δ : HField)
    (v b : ℕ) : HField :=
  W v b + if v = 3 then δ * gradeThreePulse D b else 0

/-- The coherent correction preserves every actual period and reflected read
already measured on the completed profiles, provided the period is on `D`. -/
theorem final_grade_three_correction_period {W : ℕ → ℕ → HField} {D p : ℕ}
    (δ : HField) (Dp : D ∣ p) (per : ∀ v b, W v (b + p) = W v b) :
    ∀ v b, gradeThreeCorrection W D δ v (b + p) = gradeThreeCorrection W D δ v b := by
  intro v b
  unfold gradeThreeCorrection
  rw [per, periodic_of_dvd (gradeThreePulse_period D) Dp]

theorem final_grade_three_correction_reflect {W : ℕ → ℕ → HField} {N D : ℕ}
    (δ : HField) (DN : D ∣ N) (D3 : 3 < D) (odd : Reflect W N) :
    Reflect (gradeThreeCorrection W D δ) N := by
  intro v b fit
  unfold gradeThreeCorrection
  by_cases v3 : v = 3
  · subst v
    rw [ite_eq_left rfl, ite_eq_left rfl, odd 3 b fit,
      final_grade_three_pulse_reflect DN D3 (by omega)]
    ring
  · rw [ite_eq_right v3, ite_eq_right v3, add_zero, add_zero]
    exact odd v b fit

/-- Varying the crossing pulse leaves all paid neutral comparisons in the
actual cap interval unchanged. -/
theorem final_grade_three_correction_fitted {W : ℕ → ℕ → HField}
    {D v b : ℕ} (δ : HField) (fit : b + v ≤ D) :
    gradeThreeCorrection W D δ v b = W v b := by
  by_cases v3 : v = 3
  · subst v
    simp [gradeThreeCorrection, gradeThreePulse_interior fit]
  · simp [gradeThreeCorrection, v3]

/-- Through the low-weight window, each admissible product is insensitive to
the genuine grade-three pulse. At cost zero its shift is on the visible lag
grid; at positive cost the original minimum forbids a private off-grid shift.
This test does not speak about omitted `p`-axis placements or higher weights. -/
theorem final_grade_three_low_product {X W : ℕ → ℕ → HField}
    {N p D n m a c b : ℕ} (δ : HField)
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (Dp : D ∣ p) (nD : n < D)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (grid : ∀ c, carrierList X N 0 c ≠ 0 → D ∣ c)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (growth : ∀ v, 0 < v → v ≤ n → v < periodLCM (fun w => listPeriod (W w)) v)
    (minimum : MinWeight (carrierList X N) W n p)
    (small : 2 * (m - 3) ≤ n) (am : a ≤ m) (fit : c + a ≤ N)
    (privateIndex : c = 0 ∨ ¬ p ∣ c) :
    mv (carrierList X N) (gradeThreeCorrection W D δ) m a c b =
      mv (carrierList X N) W m a c b := by
  by_cases grade : m - a = 3
  · have ma : a = m - 3 := by omega
    have two : 2 * a ≤ n := by omega
    by_cases empty : carrierList X N a c = 0
    · unfold mv
      rw [empty, zero_mul, zero_mul]
    have paid : D ∣ c + a := by
      by_cases a0 : a = 0
      · rw [a0] at empty ⊢
        simpa using grid c empty
      by_cases cp : p ∣ c + a
      · exact Dp.trans cp
      exfalso
      have privateC : ¬ p ∣ c := by
        rcases privateIndex with eq | priv
        · subst c
          exfalso
          apply empty
          unfold carrierList
          rw [Nat.sub_zero, Nat.zero_add, skX, lag a (by omega) _, neg_zero]
        · exact priv
      have grow := growth (n - a) (by omega) (by omega)
      exact empty (final_direct_lag_forbidden_cost skX pN periodP minimum (by omega) fit
        privateC cp (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    unfold mv gradeThreeCorrection
    rw [grade, ite_eq_left rfl, ite_eq_left rfl, show b + c + a = b + (c + a) by omega,
      periodic_of_dvd (gradeThreePulse_period D) paid b]
    ring
  · simp [mv, gradeThreeCorrection, grade]

/-- Every fitted private or literal-zero cubic test in the low window is
unchanged by a coherent variation of the grade-three collar. -/
theorem final_grade_three_low_box {X W : ℕ → ℕ → HField}
    {N p D n m i j k : ℕ} (δ : HField)
    (skX : ∀ a b, X a b = -X b a) (pN : p ∣ N) (Dp : D ∣ p) (nD : n < D)
    (lag : ∀ a < D, ∀ b, X a b = 0)
    (grid : ∀ c, carrierList X N 0 c ≠ 0 → D ∣ c)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (growth : ∀ v, 0 < v → v ≤ n → v < periodLCM (fun w => listPeriod (W w)) v)
    (minimum : MinWeight (carrierList X N) W n p)
    (small : 2 * (m - 3) ≤ n) (fit : i + j + k + m = N)
    (hi : i = 0 ∨ ¬ p ∣ i) (hj : j = 0 ∨ ¬ p ∣ j) (hk : k = 0 ∨ ¬ p ∣ k) :
    cycSum (carrierList X N) (gradeThreeCorrection W D δ) m i j k =
      cycSum (carrierList X N) W m i j k := by
  unfold cycSum
  apply sum_congr rfl
  intro a ha
  have am := mem_range.mp ha
  unfold triple
  rw [final_grade_three_low_product δ skX pN Dp nD lag grid periodP growth minimum
      small (by omega) (by omega) hi,
    final_grade_three_low_product δ skX pN Dp nD lag grid periodP growth minimum
      small (by omega) (by omega) hj,
    final_grade_three_low_product δ skX pN Dp nD lag grid periodP growth minimum
      small (by omega) (by omega) hk]

/-- The same-table paired remainder specialized to the two actual grade-three
entries. It is a single comparison, not two independent unknown entries. -/
theorem final_grade_three_exact_paired {X Y : ℕ → ℕ → HField} {N D f A p : ℕ}
    (skX : ∀ a b, X a b = -X b a) (skY : ∀ a b, Y a b = -Y b a)
    (pol : ∀ a ≤ N, ∀ b ≤ N, ∀ c ≤ N,
      polTerm X Y a b c + polTerm X Y b c a + polTerm X Y c a b = 0)
    (fit : D + 1 ≤ N) (f3 : 3 < f) (fD : f ≤ D) (AN : A ≤ N)
    (IA : D + 1 < A) (qp : p + (D + 1) < N - D + 2) (p0 : 0 < p)
    (slope : oppositeLogSlope X A p (D + 1) (N - D + 2) ≠ 0) :
    Y (D + 1) (N - D + 2) = Y (f + 1) (N - f + 2) ↔
      oppositeLogRemainder X Y A p (D + 1) (N - D + 2) -
        oppositeLogRemainder X Y A p (f + 1) (N - f + 2) =
      (oppositeLogSlope X A p (f + 1) (N - f + 2) -
        oppositeLogSlope X A p (D + 1) (N - D + 2)) * Y (f + 1) (N - f + 2) := by
  apply final_opposite_log_paired_probe skX skY IA (by omega) qp (by omega) (by omega)
    (by omega) p0
  · exact pol _ AN _ (by omega) _ (by omega)
  · exact pol _ AN _ (by omega) _ (by omega)
  · exact slope

/-- At the later source the *coherent* grade-three correction has exactly
the vertical carrier as slope on the selected true triple. All other grades
and both other landings of this grade are retained, not assumed away. -/
theorem final_grade_three_later_sensitivity {X W : ℕ → ℕ → HField} {N D t : ℕ}
    (δ : HField) (DN : D ∣ N) (fit : 2 * D + 1 ≤ N)
    (tD : t < D) (t4 : 4 ≤ t)
    (skX : ∀ a b, X a b = -X b a) (lag : ∀ a < D, ∀ b, X a b = 0)
    (period : ∀ b, W 3 (b + D) = W 3 b) :
    cycSum (carrierList X N) (gradeThreeCorrection W D δ) t D (D - t + 1) (N - (2 * D + 1)) =
      cycSum (carrierList X N) W t D (D - t + 1) (N - (2 * D + 1)) -
        δ * carrierList X N (t - 3) D := by
  let Z := gradeThreeCorrection W D δ
  let j := D - t + 1
  let k := N - (2 * D + 1)
  have zp : ∀ b, Z 3 (b + D) = Z 3 b := by
    intro b
    simp only [Z, gradeThreeCorrection, ite_true]
    rw [period, gradeThreePulse_period]
  have hmem : t - 3 ∈ range (t + 1) := mem_range.mpr (by omega)
  have older :
      (∑ a ∈ (range (t + 1)).erase (t - 3), triple (carrierList X N) Z t a D j k) =
        ∑ a ∈ (range (t + 1)).erase (t - 3), triple (carrierList X N) W t a D j k := by
    apply sum_congr rfl
    intro a ha
    obtain ⟨ne, ar⟩ := mem_erase.mp ha
    have alt := mem_range.mp ar
    have az : t - a ≠ 3 := by omega
    simp [triple, mv, Z, gradeThreeCorrection, az]
  change cycSum (carrierList X N) Z t D j k =
    cycSum (carrierList X N) W t D j k - δ * carrierList X N (t - 3) D
  unfold cycSum
  rw [← sum_erase_add _ _ hmem, ← sum_erase_add _ _ hmem, older,
    final_stabilized_crossing_trace DN fit tD (by decide : 1 < 3) (by omega) skX lag zp,
    final_stabilized_crossing_trace DN fit tD (by decide : 1 < 3) (by omega) skX lag period]
  dsimp only [Z, gradeThreeCorrection]
  simp only [ite_true]
  rw [gradeThreePulse_interior (by omega : D - t + 1 + 3 ≤ D),
    gradeThreePulse_interior (by omega : 0 + 3 ≤ D),
    gradeThreePulse_interior (by omega : t - 3 - 1 + 3 ≤ D)]
  have pulse : gradeThreePulse D (D - 3 + 1) = 1 := by
    have e := Nat.mod_eq_of_lt (by omega : D - 2 < D)
    simp [gradeThreePulse, show D - 3 + 1 = D - 2 by omega, e]
  rw [pulse]
  ring

/-- The incoming response at the first post-scalar row, with its real
corrected load and all preopening terms retained. -/
noncomputable def gradeThreePostResponse {A : Diagram} {N D m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (cut : IsCut A D) (stop : IsCut A (D + 1 + m)) (fit : D + 1 + m < N) : HField :=
  let y : Fin (N + 1) := ⟨D - 2, by omega⟩
  let τ := (gapMask hA (show 0 < D + 1 by omega) (by simpa using cut) stop).inverse *ᵥ
    gapLoad hA hN (D + 1) m fit (kernelLoad hA y)
  earlierTerm hA hN (D + 1) y 0 - τ 0

/-- The first physical row has no nontrivial left normalization inside the
gap, so only row zero of the actual corrected solve is needed. -/
theorem final_grade_three_first_post_gap {A : Diagram} {N D m : ℕ}
    (hA : IsConnectedSkew A) (hN : span A = N)
    (cut : IsCut A D) (stop : IsCut A (D + 1 + m)) (fit : D + 1 + m < N) :
    kernelEntry hA hN (D + 1) (D - 2) = gradeThreePostResponse hA hN cut stop fit := by
  unfold gradeThreePostResponse
  dsimp only
  have entry := entry_on_gap hA hN (s := D + 1) (n := m) (by omega)
    (by simpa using cut) stop fit ⟨D - 2, by omega⟩ 0
  change kernelEntry hA hN (D + 1) (D - 2) = _ at entry
  rw [entry, mulVec_neg, Pi.neg_apply, sub_eq_add_neg, add_comm]
  congr 2
  rw [Matrix.mulVec, dotProduct, sum_eq_single 0]
  · rw [toep, of_apply, ite_eq_left le_rfl, Fin.val_zero, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      constantCoeff_uS_one, inv_one, one_mul]
  · intro j _ j0
    have pos : 0 < j.val := Nat.pos_of_ne_zero fun h => j0 (Fin.ext h)
    have off : toep m (uS hA)⁻¹ (0 : Fin (m + 1)) j = 0 := by
      rw [toep, of_apply, ite_eq_right (not_le.mpr (show (0 : Fin (m + 1)) < j from pos))]
    rw [off, zero_mul]
  · simp

/-- The actual first post on each opposite heading can be followed to a
genuine cut. These two stops are produced separately; they are not replaced
by an artificial common stop or a cut in the reference cell. -/
theorem final_grade_three_genuine_post_stops {F G : Diagram} {N p n D : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (fit : D + 1 ≤ N)
    (D1 : 1 < D) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA h.left i = uA h.right i) (ne : uA h.left D ≠ uA h.right D)
    (φ0 : PowerSeries.constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent h.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1)) :
    ∃ m m', IsCut F D ∧ IsCut (rotate G) D ∧
      IsCut F (D + 1 + m) ∧ IsCut (rotate G) (D + 1 + m') ∧
      D + 1 + m < N ∧ D + 1 + m' < N := by
  have D0 : 0 < D := by omega
  obtain ⟨vis, far⟩ := final_direct_lag_marker_strips pN Dp D1 hD minimum strict
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 (by omega) (by omega) low ne φ0 φ1 strict
  obtain ⟨tr, vert⟩ := final_direct_lag_marker_pair (substXY_skew φ (ent h.xM) h.ent_skew)
    pN periodP minimum two fit D1 n1 (Nat.not_dvd_of_pos_of_lt (by decide) growth)
  have vert' : ∀ j, 0 < j → j ≤ 1 → substXY φ (ent h.xM) (D + j) (N - (D + 0)) = 0 := by
    intro j j0 j1
    rw [show j = 1 by omega, Nat.add_zero]
    exact vert
  have tr' : ∀ j, 0 < j → j ≤ 1 → substXY φ (ent h.xM) D (N - (D + 0) + j) = 0 := by
    intro j j0 j1
    rw [show j = 1 by omega, Nat.add_zero]
    exact tr
  obtain ⟨e, _, _, ege, fc, _, _⟩ :=
    LagMarker.lag_marker_continuation h (J₀ := 0) (s := 1) D0 D0 D1 low ne φ0 φ1
      (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far) vert' tr'
  obtain ⟨e', _, _, ege', _, gc, _⟩ :=
    LagMarker.lag_marker_continuation_turn h (J₀ := 0) (s := 1) D0 D0 D1 low ne φ0 φ1
      (by simpa using vis) (by simpa using pivot) (by simpa using last) (by simpa using far) vert' tr'
  obtain ⟨_, _, fD, gD⟩ := final_opposite_log_true_cuts h D0 (by omega) (by omega) low ne φ0 φ1 strict
  have eq : D + 1 + (e - (D + 1)) = e := Nat.add_sub_of_le (by simpa using ege)
  have eq' : D + 1 + (e' - (D + 1)) = e' := Nat.add_sub_of_le (by simpa using ege')
  exact ⟨e - (D + 1), e' - (D + 1), fD, gD, by rwa [eq], by rwa [eq'],
    by rw [eq]; exact h.span_left ▸ fc.1, by rw [eq']; exact h.turn.span_right ▸ gc.1⟩

/-- The exact cut test for the single grade-three derivative. The two real
incoming responses may use different actual stops. No cut or stop is
postulated at the reference index `f`. -/
theorem final_grade_three_actual_cut_test {F G : Diagram} {N D f m m' : ℕ}
    (h : Coequal F G N) (f3 : 3 < f) (fD : f ≤ D)
    (cutF : IsCut F D) (cutG : IsCut (rotate G) D)
    (stopF : IsCut F (D + 1 + m)) (stopG : IsCut (rotate G) (D + 1 + m'))
    (fitF : D + 1 + m < N) (fitG : D + 1 + m' < N)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (older : ∀ v < 3, ent h.turn.xM (D + 1) (N - (D + 1) + v) =
      ent h.turn.xM (f + 1) (N - (f + 1) + v)) :
    dh (D - 2).toPNat' (logRow h.turn.left h.turn.right (D + 1)) =
      dh (f - 2).toPNat' (logRow h.turn.left h.turn.right (f + 1)) ↔
    gradeThreePostResponse h.turn.right h.turn.span_right cutG stopG fitG -
      gradeThreePostResponse h.left h.span_left cutF stopF fitF =
        ent h.turn.xM (f + 1) (N - f + 2) := by
  have read : ent h.turn.xM (D + 1) (N - D + 2) =
      kernelEntry h.turn.right h.turn.span_right (D + 1) (D - 2) -
        kernelEntry h.left h.span_left (D + 1) (D - 2) := by
    unfold kernelEntry Coequal.xM
    rw [show N - (D - 2) = N - D + 2 by omega]
    rw [ent_of_lt _ (by omega) (by omega), ent_of_lt _ (by omega) (by omega),
      ent_of_lt _ (by omega) (by omega), Matrix.sub_apply]
  have e := final_stabilized_crossing_iff_log h.turn (I := D + 1) (J := f + 1) (z := 3)
    (by omega) (by omega) (by omega) (by omega) below older
  rw [show N - (D + 1) + 3 = N - D + 2 by omega,
    show N - (f + 1) + 3 = N - f + 2 by omega,
    show D + 1 - 3 = D - 2 by omega, show f + 1 - 3 = f - 2 by omega, read,
    final_grade_three_first_post_gap h.turn.right h.turn.span_right cutG stopG fitG,
    final_grade_three_first_post_gap h.left h.span_left cutF stopF fitF] at e
  exact e.symm

end SkewExistenceAyb.CyclicPass
