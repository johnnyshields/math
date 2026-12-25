/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreeNeutral

/-!
# The attached grade-three stationary-mate exit

The single neutral crossing is supplied to the physical collar comparison
at `i = 1`. The aligned case uses the actual caps, the same normalized
minimum, and the genuine fitted current-cycle zero probe.
-/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Induction SkewExistenceAyb.Grids SkewExistenceAyb.Layers
  SkewExistenceAyb.Shifted
open PowerSeries (coeff constantCoeff)

/-- The neutral closure supplies exactly the `i = 1` premise of the aligned
physical collar exit. All fitting, periodicity and reflection hypotheses
in the second part refer to the same physical current list. -/
theorem final_grade_three_attached_collar_exit {F G P Zs : Diagram} {N p n D f s u : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (hf' : χ'.period = f) (aligned : span χ.D * f = D) (f3 : 3 < f)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p) (n1 : 1 ≤ n)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (growth : 1 < periodLCM (fun v => listPeriod (W v)) (n - 1))
    (s3 : 3 < s) (sD : s < D)
    (early : ∀ k, 0 < k → k < s →
      coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a c, a + c < N → ent C.pair.turn.xM a c = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (fu : f ∣ u) (u0 : 0 < u) (un : u + 3 < D)
    (current : listPeriod (W 3) = D)
    (raw : ∀ b, 0 < b → b + 3 ≤ N → ent C.pair.turn.xM (b + 3) (N - b) = - W 3 b)
    (odd : ∀ b, b + 3 ≤ N → W 3 b = - W 3 (N - b - 3)) (zeroProbe : W 3 u = W 3 0) : False := by
  have cross := final_neutral_grade_three_aligned_crossing C pitch hχ hχ' chP chZ hω
    hf hf' aligned f3 pN Dp two n1 hD low φ0 φ1 periodP strict minimum growth s3 sD early top below
  obtain ⟨spanP, J2, _, _⟩ := chart_numbers hχ chP hf
  obtain ⟨spanZ, _, _, _⟩ := chart_numbers hχ' chZ hf'
  have spP : span P = D := by simpa using C.capF.span_P
  have spZ : span (rotate Zs) = D := by rw [span_rotate]; simpa using C.capGs.span_P
  rw [spP] at spanP
  rw [spZ, hω] at spanZ
  have f0 : 0 < f := by omega
  have prod : span χ'.D * f = span χ.D * f := by omega
  have outer := Nat.eq_of_mul_eq_mul_right f0 prod
  have gap : 2 * f ≤ D := aligned ▸ Nat.mul_le_mul_right f J2
  have DN := Dp.trans pN
  have room : 2 * D ≤ N := by
    have D0 : 0 < D := by omega
    have N0 : 0 < N := by have := C.room; omega
    obtain ⟨k, hk⟩ := pN
    have k1 : 1 ≤ k := by by_contra hx; simp [show k = 0 by omega] at hk; omega
    have ep := Nat.mul_le_mul_left p k1
    omega
  apply final_short_direct_physical_collar_exit C pitch hχ hχ' hω chP chZ hf outer aligned DN room
    gap fu (by decide : 0 < 3) (by omega) (by omega) u0 un below units current raw odd zeroProbe
  intro i i0 iz
  have eq : i = 1 := by omega
  subst i
  simpa [show D - 3 + 1 = D - 2 by omega, show f - 3 + 1 = f - 2 by omega,
    show N - (D - 2) = N - D + 2 by omega,
    show N - (f - 2) = N - f + 2 by omega] using cross

/-- A previously selected minimum is short by the actual age-zero witness
and the stabilized period; this does not select a new weight. -/
private theorem gradeThree_same_minimum_short {X W : ℕ → ℕ → HField} {N p n T c : ℕ}
    (hp : 0 < p) (n0 : 0 < n) (Tp : T ≤ p)
    (stable : periodLCM (fun v => listPeriod (W v)) T = p)
    (growth : ∀ t, 0 < t → t < p → t < periodLCM (fun v => listPeriod (W v)) t)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (age : carrierList X N 0 c ≠ 0) (off : ¬ p ∣ c)
    (minimum : MinWeight (carrierList X N) W n p) :
    n < periodLCM (fun v => listPeriod (W v)) n ∧
      2 * periodLCM (fun v => listPeriod (W v)) n ≤ p := by
  let L := periodLCM (fun v => listPeriod (W v)) n
  have Lc : L ∣ c := actual_periodLCM_dvd W n c (fun v hv b => by
    simpa using minimum 0 c (Nat.zero_le n) age off (by simpa using off) v (by simpa using hv) b)
  have np : n < p := by
    by_contra h
    have e : p ∣ L := by
      rw [← stable]
      exact periodLCM_mono _ (by omega)
    exact off (e.trans Lc)
  have Lp : L ∣ p := actual_periodLCM_dvd W n p (fun v _ => periodP v)
  obtain ⟨a, ha⟩ := Lp
  have a2 : 2 ≤ a := by
    by_contra h
    interval_cases a
    · simp at ha
      omega
    · simp at ha
      exact off (ha ▸ Lc)
  refine ⟨growth n n0 np, ?_⟩
  change 2 * L ≤ p
  rw [ha, Nat.mul_comm 2 L]
  exact Nat.mul_le_mul_left _ a2

/-- Read a genuine entry of the same measured opposite list in the physical
letters at any privately fitted start, and at all starts in a positive grade. -/
private theorem gradeThree_actual_read {F G : Diagram} {N p n D v b : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (F₀ : ℕ → HField) (hp : 0 < p)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ D → coeff t φ = 0) (vD : v < D) (vn : v ≤ n)
    (below : ∀ a c, a + c < N → ent h.turn.xM a c = 0)
    (fitPeriod : ∀ z a, 0 < z → z ≤ n → z + (a + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N z (a + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N z a)
    (base : ∀ a < p, ¬ p ∣ a → F₀ a = oppositeList (substXY φ (ent h.turn.xM)) N 0 a)
    (step : ∀ a, a + p ≤ N → ¬ p ∣ a →
      oppositeList (substXY φ (ent h.turn.xM)) N 0 (a + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N 0 a)
    (fit : b + v ≤ N) (privateZero : v = 0 → ¬ p ∣ b) :
    ent h.turn.xM (b + v) (N - b) =
      -fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀ v b := by
  have same := History.substXY_eq_of_flat φ0 φ1 flat below (i := b + v) (b := N - b) (by omega)
  rw [← same, substXY_skew φ (ent h.turn.xM) h.turn.ent_skew]
  congr 1
  by_cases v0 : v = 0
  · have bp := privateZero v0
    subst v
    exact (fittedCompletion_private F₀ hp base step b (by omega) bp).symm
  · exact (fittedCompletion_agrees F₀ fitPeriod v b (by omega) vn (by omega)).symm

/-- Reflection of the *measured* profile in grades used by the exit; at grade
zero the two joint axes are the zero completion, not physical reads. -/
private theorem gradeThree_actual_reflect {Y : ℕ → ℕ → HField} {N p n v b : ℕ}
    (F₀ : ℕ → HField) (hp : 0 < p) (pN : p ∣ N) (skY : ∀ a b, Y a b = -Y b a)
    (zero : F₀ 0 = 0)
    (fitPeriod : ∀ z a, 0 < z → z ≤ n → z + (a + p) ≤ N →
      oppositeList Y N z (a + p) = oppositeList Y N z a)
    (base : ∀ a < p, ¬ p ∣ a → F₀ a = oppositeList Y N 0 a)
    (step : ∀ a, a + p ≤ N → ¬ p ∣ a → oppositeList Y N 0 (a + p) = oppositeList Y N 0 a)
    (vn : v ≤ n) (fit : b + v ≤ N) :
    fittedCompletion Y N p F₀ v b = -fittedCompletion Y N p F₀ v (N - b - v) := by
  have symm : oppositeList Y N v b = -oppositeList Y N v (N - b - v) := by
    unfold oppositeList
    rw [show N - (N - b - v) = b + v by omega, show N - b - v + v = N - b by omega]
    exact skY _ _
  by_cases v0 : v = 0
  · subst v
    by_cases bp : p ∣ b
    · have comp : p ∣ N - b := Nat.dvd_sub pN bp
      simp [fittedCompletion, Nat.mod_eq_zero_of_dvd bp, Nat.mod_eq_zero_of_dvd comp, zero]
    · rw [fittedCompletion_private F₀ hp base step b (by omega) bp,
        fittedCompletion_private F₀ hp base step (N - b - 0) (by omega)
          (by simpa using off_axis_box_reflect pN (b := b) (by omega) bp)]
      exact symm
  · rw [fittedCompletion_agrees F₀ fitPeriod v b (by omega) vn (by omega),
      fittedCompletion_agrees F₀ fitPeriod v (N - b - v) (by omega) vn (by omega)]
    exact symm

/-- The cap-quotient witness is read from the *supplied attached caps*, not
from a second choice of intersection fragments. -/
private theorem gradeThree_same_cap_coefficient {F G P Zs : Diagram} {N p n D u : ℕ}
    (C : CapData F G P Zs N D 0) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (Dp : D < p) (pN : p ∣ N) (two : 2 * D ≤ p)
    (u0 : 0 < u) (hu : u < n) (nD : n < D)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ D → coeff t φ = 0)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (active : substXY φ (ent C.pair.xM) D (N - D + u) ≠ 0) :
    let R := uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹
    coeff u R ≠ 0 ∧
      (∀ k < D, coeff k (wS C.left * (wS C.pair.left)⁻¹) = coeff k R) ∧
      ∃ s, 0 < s ∧ s ≤ u ∧ 2 * s < D ∧ periodLCM (fun v => listPeriod (W v)) (n - s) ∣ s ∧
        coeff s R ≠ 0 ∧ ∀ j, 0 < j → j < s → coeff j R = 0 := by
  classical
  have DN : D ≤ N := by have := C.room; omega
  have D0 : 0 < D := by omega
  let h := C.pair
  let R := uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 DN Dp low C.lag φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) D0 le_rfl le_rfl DN low φ0 φ1
    (fun i _ hi hiD _ _ => by omega) last
  have rawlast : ∀ a < N - D, ent h.xM D a = 0 := fun a ha => rect.1 D le_rfl a ha
  obtain ⟨K, α, αne, _, _, _, amp⟩ := cap_input C
  obtain ⟨unit, cap⟩ := amp (by simpa using rawlast)
  have read : ∀ j, 0 < j → j ≤ u →
      substXY φ (ent h.xM) D (N - D + j) = ent h.xM D (N - D + j) := by
    intro j j0 ju
    have e := transverse_entry h (D := D) (m := D) D0 DN j0 low rawlast φ0 φ1
      (fun t t2 tj => flat t t2 (by omega))
    simpa [flat (j + 1) (by omega) (by omega)] using e
  have amp' : ∀ j < D, ent h.xM D (N - D + j) = α * coeff j R := by
    simpa only [Nat.add_zero] using cap
  have top : coeff u R ≠ 0 := by
    intro z
    exact active (by rw [read u u0 le_rfl, amp' u (by omega), z, mul_zero])
  have ex : ∃ j, 0 < j ∧ j ≤ u ∧ coeff j R ≠ 0 := ⟨u, u0, le_rfl, top⟩
  let s := Nat.find ex
  obtain ⟨s0, su, nz⟩ := Nat.find_spec ex
  have early : ∀ j, 0 < j → j < s → coeff j R = 0 := by
    intro j j0 js
    by_contra hne
    exact Nat.find_min ex js ⟨j0, by omega, hne⟩
  have half := final_tiny_coequal_first_half K.left K.right K.span_left K.span_right K.schur s0 early nz
  refine ⟨top, unit, s, s0, su, half, ?_, nz, early⟩
  by_contra forb
  have offD : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt D0 Dp
  have offq : ¬ p ∣ D - s := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have off₁ := off_axis_box_reflect pN (b := D) DN offD
  have off₂ := off_axis_box_reflect pN (b := D - s) (by omega) offq
  rw [show N - (D - s) = N - D + s by omega] at off₂
  have zz := final_direct_lag_forbidden_cost (substXY_skew φ (ent h.xM) h.ent_skew) pN periodP
    minimum (r := N - D) (by omega) (by omega) off₁ off₂ forb
  have z : substXY φ (ent h.xM) D (N - D + s) = 0 := by
    simpa [carrierList, Nat.sub_sub_self DN] using zz
  rw [read s s0 su, amp' s (by omega)] at z
  exact nz ((mul_eq_zero.mp z).resolve_left αne)

/-- Once the chosen marked chart aligns, a pitch at most three is impossible.
Use exactly the earlier measured grades; outside that range no reflected
completion is required by the bootstrap. -/
private theorem gradeThree_aligned_pitch_gt {F G P Zs : Diagram} {N p n D f s : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (hω : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D) (aligned : span χ.D * f = D)
    {φ : PowerSeries HField} (F₀ : ℕ → HField)
    (hp : 0 < p) (pN : p ∣ N) (Dp : D < p) (n3 : 3 ≤ n) (s3 : 3 ≤ s)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ D → coeff t φ = 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (hzero : F₀ 0 = 0)
    (fitPeriod : ∀ v b, 0 < v → v ≤ n → v + (b + p) ≤ N →
      oppositeList (substXY φ (ent C.pair.turn.xM)) N v (b + p) =
        oppositeList (substXY φ (ent C.pair.turn.xM)) N v b)
    (base : ∀ b < p, ¬ p ∣ b →
      F₀ b = oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 (b + p) =
        oppositeList (substXY φ (ent C.pair.turn.xM)) N 0 b) :
    let W := fittedCompletion (substXY φ (ent C.pair.turn.xM)) N p F₀
    (∀ v, 0 < v → v ≤ n → v < periodLCM (fun k => listPeriod (W k)) v) →
    listPeriod (W 0) ∣ f →
    3 * periodLCM (fun k => listPeriod (W k)) 3 ≤ D → 3 < f := by
  dsimp only
  intro growth leading room
  let Y := substXY φ (ent C.pair.turn.xM)
  let W := fittedCompletion Y N p F₀
  let E (v b : ℕ) := if v < 3 then W v b else 0
  have trunc (v : ℕ) (hv : v < 3) : E v = W v := by
    funext b
    simp [E, hv]
  have per : ∀ v b, W v (b + p) = W v b := fittedCompletion_periodic Y N p F₀
  have lcm (v : ℕ) (hv : v ≤ 3) :
      periodLCM (fun k => listPeriod (E k)) v = periodLCM (fun k => listPeriod (W k)) v := by
    apply Nat.dvd_antisymm
    · apply actual_periodLCM_dvd E
      intro k kv b
      rw [trunc k (by omega)]
      exact periodic_of_dvd (listPeriod_periodic (W k))
        (period_dvd_periodLCM _ kv) b
    · apply actual_periodLCM_dvd W
      intro k kv b
      rw [← trunc k (by omega)]
      exact periodic_of_dvd (listPeriod_periodic (E k))
        (period_dvd_periodLCM _ kv) b
  by_contra fsmall
  have g3 := growth 3 (by decide) n3
  change 3 < periodLCM (fun k => listPeriod (W k)) 3 at g3
  change 3 * periodLCM (fun k => listPeriod (W k)) 3 ≤ D at room
  have room' : 2 * periodLCM (fun k => listPeriod (E k)) 3 + f ≤ D := by
    rw [lcm 3 le_rfl]
    omega
  have DN : D ≤ N := by have := C.room; omega
  have bootstrap := final_large_lag_earlier_chart_lcm C pitch hχ hχ' hω chP chZ hf outer
    s3 below units (W := E)
    (fun v hv b b0 fit => by
      rw [trunc v hv]
      exact gradeThree_actual_read C.pair F₀ hp φ0 φ1 flat (by omega) (by omega) below
        fitPeriod base step (by omega) (fun _ => Nat.not_dvd_of_pos_of_lt b0 (by omega)))
    (fun v b hb => by
      by_cases hv : v < 3
      · rw [trunc v hv]
        exact gradeThree_actual_reflect F₀ hp pN (substXY_skew φ (ent C.pair.turn.xM)
          C.pair.turn.ent_skew) hzero fitPeriod base step (by omega) hb
      · simp [E, hv])
    (fun v hv => by rw [trunc v hv]; exact listPeriod_pos _ hp (per v))
    (fun v v0 hv => by rw [lcm v hv.le]; exact growth v v0 (by omega))
    (by rw [trunc 0 (by decide)]; exact leading)
    (by rw [lcm 3 le_rfl]; exact (actual_periodLCM_dvd W 3 p (fun v _ => per v)).trans pN)
    room' (by rw [aligned]; exact room')
  rw [lcm 3 le_rfl] at bootstrap
  have le := Nat.le_of_dvd (by
    obtain ⟨_, _, f2, _⟩ := chart_numbers hχ chP hf
    omega : 0 < f) bootstrap
  omega

/-- The actual completed leading list supplies the odd primitive cap cycle.
The sign accounts for reading the opposite leading diagonal in output
rather than complementary coordinates. -/
private theorem gradeThree_leading_cycle {B : ℕ → HField} {d N : ℕ}
    (d2 : 1 < d) (dN : d ∣ N) (bound : d ≤ N) (least : listPeriod B = d)
    (zero : B 0 = 0) (odd : ∀ b ≤ N, B b = -B (N - b)) :
    ∃ C : ZMod d → HField, ClosingColumn.CapCycle d 0 0 C ∧ C ≠ 0 ∧
      ∀ b : ℕ, C (b : ZMod d) = -B b := by
  classical
  let _ : NeZero d := ⟨by omega⟩
  let C : ZMod d → HField := fun s => -B s.val
  have per : ∀ b, B (b + d) = B b := by
    rw [← least]
    exact listPeriod_periodic B
  have eval (b : ℕ) : C (b : ZMod d) = -B b := by
    unfold C
    rw [ZMod.val_natCast]
    have e := periodic_mul per (b / d) (b % d)
    rw [Nat.mul_comm (b / d) d, Nat.mod_add_div] at e
    rw [e]
  refine ⟨C, ⟨by omega, ?_, ?_, fun i i1 i0 => by omega⟩, ?_, eval⟩
  · intro s
    rw [Int.cast_zero, zero_sub]
    by_cases s0 : s = 0
    · simp [s0, C, zero]
    · let _ : NeZero s := ⟨s0⟩
      have sd := ZMod.val_lt s
      have e := odd s.val (by omega)
      rw [show N - s.val = (d - s.val) + (N - d) by omega,
        periodic_of_dvd per (Nat.dvd_sub dN (dvd_refl d))] at e
      unfold C
      rw [ZMod.val_neg_of_ne_zero, neg_neg, e]
  · intro k kp
    rw [← least]
    apply listPeriod_dvd
    intro b
    have e := kp (b : ZMod d)
    rwa [← Nat.cast_add, eval, eval, neg_inj] at e
  · intro h
    have e (b : ℕ) : B b = 0 := by
      have q := congrFun h (b : ZMod d)
      rw [eval, Pi.zero_apply, neg_eq_zero] at q
      exact q
    have h1 := listPeriod_dvd B (s := 1) (fun b => by rw [e, e])
    rw [least] at h1
    exact (Nat.not_dvd_of_pos_of_lt (by decide) d2) h1

/-- At the actual equal-head entrance, the grade-three stationary mate cannot
have an aligned direct marked chart at a multiple of the leading period.
The attached caps are produced inside the theorem. Only the final chart
selection is left to the caller; the comparison cannot use a different cap
or a completed list unrelated to the measured opposite array. -/
theorem final_grade_three_stationary_aligned_entrance {F G : Diagram}
    {N m p n u r b c D Q T : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement)
    (Nm : N = m + p) (hp : 0 < p) (pN : p ∣ N)
    (Q0 : 0 < Q) (Qm : Q < m) (pQ : p ∣ Q)
    (rawBelow : VanishesBelow (ent h.xM) N m)
    (firstActive : ent h.xM Q (m - Q) ≠ 0)
    (first : ∀ i < Q, ent h.xM i (m - i) = 0)
    (noWide : ∀ a e, h.Covers Q p a e → e ≤ Q + p)
    (D0 : 0 < D) (DN : D ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (below : ∀ a b, a + b < N → ent h.turn.xM a b = 0)
    (strict : ∀ a b, a + b < N → substXY φ (ent h.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (u0 : 0 < u) (grade : u + 3 = n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY φ (ent h.xM)) N u r ≠ 0)
    (age : carrierList (substXY φ (ent h.xM)) N 0 c ≠ 0) (coff : ¬ p ∣ c)
    (Tp : T ≤ p)
    (hzero : F₀ 0 = 0)
    (fitPeriod : ∀ v b, 0 < v → v ≤ n → v + (b + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N v (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N v b)
    (base : ∀ b < p, ¬ p ∣ b →
      F₀ b = oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
    (step : ∀ b, b + p ≤ N → ¬ p ∣ b →
      oppositeList (substXY φ (ent h.turn.xM)) N 0 (b + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N 0 b) :
    let X := substXY φ (ent h.xM)
    let W := fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀
    MinWeight (carrierList X N) W n p →
    periodLCM (fun v => listPeriod (W v)) T = p →
    (∀ q, 0 < q → q < p → q ∣ p → ∃ v < q, ¬ listPeriod (W v) ∣ q) →
    (∀ a, W 3 (a + (N - r)) = W 3 a) →
    PositiveBox X W N p n u → W 3 (b + u) ≠ W 3 b →
    listPeriod (W 3) = D →
    ∃ (P Zs : Diagram) (C : CapData F G P Zs N D 0),
      D = periodLCM (fun v => listPeriod (W v)) n ∧ N - r = D ∧
      coeff u (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0 ∧
      (FirstMarkBelow N → ∃ f, listPeriod (W 0) ∣ f ∧ 2 ≤ f ∧ f ≤ D / 2 ∧
        f ∣ u ∧ CommonTemplate f P (rotate Zs)) ∧
      ∀ f, 2 ≤ f → f ≤ D / 2 → listPeriod (W 0) ∣ f → f ∣ D →
        ¬ CommonTemplate f P (rotate Zs) := by
  dsimp only
  intro minimum stable source mate positive move current
  let X := substXY φ (ent h.xM)
  let Y := substXY φ (ent h.turn.xM)
  let W := fittedCompletion Y N p F₀
  have per : ∀ v a, W v (a + p) = W v a := fittedCompletion_periodic Y N p F₀
  have positivePeriods : ∀ v, 0 < listPeriod (W v) := fun v => listPeriod_pos _ hp (per v)
  have growth := periodLCM_growth (fun v => listPeriod (W v)) positivePeriods
    (fun v => listPeriod_dvd (W v) (per v)) source
  obtain ⟨gn, short⟩ := gradeThree_same_minimum_short hp (by omega) Tp stable growth per age coff minimum
  have np : n < p := by omega
  have n3 : 3 ≤ n := by omega
  have hu : u < n := by omega
  have zu : n - u = 3 := by omega
  have g3 := growth 3 (by decide) (by omega)
  have skX := substXY_skew φ (ent h.xM) h.ent_skew
  have mate' : ∀ a, W (n - u) (a + (N - r)) = W (n - u) a := by simpa only [zu] using mate
  have move' : W (n - u) (b + u) ≠ W (n - u) b := by simpa only [zu] using move
  have zeroFit := final_independent_zero_fit skX pN per minimum hu (by simpa only [zu] using g3)
    fit roff soff active
  have arc := final_frequency_minimum_arc_bound hp pN hu skX strict per minimum zeroFit.le
    roff soff active mate' positive move'
  have two : 2 * D ≤ p := by
    have v := arc.2.2.1
    have current' : listPeriod (W 3) = D := current
    rwa [zu, current'] at v
  have Dp : D < p := by omega
  obtain ⟨pivot, _⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  have visible : ∃ a, D + a ≤ N ∧ X D a ≠ 0 := ⟨N - D, by omega, pivot⟩
  obtain ⟨eqL, row, _, _, transverse⟩ :=
    final_independent_actual_lag_transverse h φ W hp pN strict per minimum u0 hu
      (by simpa only [zu] using g3) gn fit roff soff active mate' positive move' D0 DN low visible
  have nD : n < D := by omega
  have hdiv : D ∣ p := by rw [eqL]; exact actual_periodLCM_dvd W n p (fun v _ => per v)
  have flat := final_direct_lag_exact_holder_flat h Nm hp pN Q0 Qm pQ D0 hdiv eqL rawBelow
    firstActive first noWide low ne φ0 φ1 strict minimum
  obtain ⟨P, Zs, C, _, _, _⟩ := final_large_lag_cap_data h D0 DN Dp low ne φ0 φ1 strict
  obtain ⟨top, comp, s, s0, su, half, ls, firstCap, earlier⟩ :=
    gradeThree_same_cap_coefficient C Dp pN two u0 hu nD low φ0 φ1 flat per strict minimum transverse
  have incl := periodLCM_mono (fun v => listPeriod (W v)) (by omega : 3 ≤ n - s)
  have Ls := Nat.le_of_dvd s0 (incl.trans ls)
  have s3 : 3 < s := by omega
  let L := periodLCM (fun v => listPeriod (W v)) 3
  have LD : L ∣ D := by rw [eqL]; exact periodLCM_mono _ (by omega)
  have room : 3 * L ≤ D := by
    have one : 0 < D - 2 * L := by change L ≤ s at Ls; omega
    have e := Nat.le_of_dvd one (Nat.dvd_sub LD (dvd_mul_left L 2))
    omega
  have units := final_large_lag_units C (by omega) comp earlier
  have zeroProbe := final_stationary_true_probe hp pN hu strict (per (n - u))
    (by omega) roff active mate' positive 0
    (listPeriod_pos _ hp (per (n - u))) (by omega)
  have zero' : W 3 u = W 3 0 := by simpa only [zero_add, zu] using zeroProbe
  refine ⟨P, Zs, C, eqL, row, top, ?_, ?_⟩
  · intro smaller
    let d := listPeriod (W 0)
    have dL : d ∣ L := period_dvd_periodLCM _ (by decide : 0 < 3)
    have dD := dL.trans LD
    have dLle := Nat.le_of_dvd (by omega : 0 < L) dL
    have d2 : 1 < d := by
      have e : periodLCM (fun v => listPeriod (W v)) 1 = d := by
        apply Nat.dvd_antisymm
        · apply actual_periodLCM_dvd W
          intro v hv b
          have eq : v = 0 := by omega
          subst v
          exact listPeriod_periodic (W 0) b
        · exact period_dvd_periodLCM _ (by decide : 0 < 1)
      have a := growth 1 (by decide) (by omega)
      rwa [e] at a
    have wzero : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
    obtain ⟨B, cyc, nb, eval⟩ := gradeThree_leading_cycle d2 (dD.trans (hdiv.trans pN))
      (by omega) (rfl : listPeriod (W 0) = d) wzero
      (fun i hi => by
        have e := gradeThree_actual_reflect F₀ hp pN (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew)
          hzero fitPeriod base step (Nat.zero_le n) (by simpa using hi)
        simpa using e)
    let H : Coequal P (rotate Zs) D := (cap_input C).1
    obtain ⟨lag, notSame, _⟩ := final_cap_input_lag_of_quotient H.left H.right H.span_left H.span_right
      (by omega : 0 < s) (by omega) earlier firstCap
    have ds : d ≤ s := dLle.trans Ls
    have halfd : 2 * d ≤ D := by omega
    exact final_large_lag_chart_from_leading C smaller pitch fixed faithful cyc nb dD halfd
      (by omega) (fun i hi => (lag.agree i (hi.trans_le ds)).symm) below
      (fun i i0 iD => by
        have e := gradeThree_actual_read (v := 0) (b := i) h F₀ hp φ0 φ1 flat
          (by omega) (Nat.zero_le n) below fitPeriod base step (by omega)
          (fun _ => Nat.not_dvd_of_pos_of_lt i0 (by omega))
        have e' : ent h.turn.xM i (N - i) = -W 0 i := by simpa only [Nat.add_zero] using e
        exact e'.trans (eval i).symm)
      notSame top
  intro f f2 fhalf lead fD tpl
  let H : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨χ, E, hχ, hχ', real, real', hf, co, _, _⟩ :=
    port_quotient_of_commonTemplate pitch fixed faithful H.left H.right H.schur f2
      (by rw [H.span_left]; exact fhalf) tpl
  let χ' : Chart := ⟨E, χ.ω⟩
  have outer : span χ'.D = span χ.D := (coequal_invariants hχ.1 hχ'.1 co).1.symm
  have fp' : χ'.period = f := hf
  have fu := final_cap_direct_pitch_divides pitch fixed faithful H.left H.right H.span_left H.schur
    (by omega) f2 fhalf tpl top
  obtain ⟨sp, _, _, wd⟩ := chart_numbers hχ real hf
  rw [H.span_left] at sp
  have width : χ.ω.width = 0 := by
    have d := Nat.dvd_sub fD (dvd_mul_left f (span χ.D))
    rw [show D - span χ.D * f = χ.ω.width by omega] at d
    by_contra ne'
    exact (Nat.not_dvd_of_pos_of_lt (by omega) wd) d
  have aligned : span χ.D * f = D := by omega
  have f3 := gradeThree_aligned_pitch_gt C pitch hχ hχ' rfl real real' hf outer aligned F₀ hp pN Dp
    n3 (by omega) φ0 φ1 flat below units hzero fitPeriod base step
    (fun t t0 tn => growth t t0 (by omega)) lead room
  apply final_grade_three_attached_collar_exit C pitch hχ hχ' rfl real real' hf fp' aligned f3
    pN hdiv two (by omega : 1 ≤ n) eqL low φ0 φ1 per strict minimum
    (by have := growth (n - 1) (by omega) (by omega); omega) s3 (by omega) earlier firstCap
    below units fu u0 (by omega) current ?_ ?_ zero'
  · intro j j0 jf
    exact gradeThree_actual_read h F₀ hp φ0 φ1 flat (by omega) n3 below fitPeriod base step
      jf (by omega)
  · intro j jf
    exact gradeThree_actual_reflect F₀ hp pN (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew)
      hzero fitPeriod base step n3 jf

end SkewExistenceAyb.CyclicPass
