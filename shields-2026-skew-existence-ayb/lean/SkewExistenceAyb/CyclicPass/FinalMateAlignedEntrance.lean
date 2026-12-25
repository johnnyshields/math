/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateAlignedCollarAssembly

/-! The positive-grade stationary entrance to the aligned `K = D` collar. -/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers SkewExistenceAyb.Grids SkewExistenceAyb.Shifted SkewExistenceAyb.Coefficient
open PowerSeries (coeff constantCoeff)

/-- The growth-source law itself stabilizes the lcm at the finite bound
`p`. It does not require a separately selected stable witness. -/
theorem final_aligned_entrance_period_stable {W : ℕ → ℕ → HField} {p : ℕ}
    (hp : 0 < p) (per : ∀ v b, W v (b + p) = W v b)
    (source : ∀ q, 0 < q → q < p → q ∣ p → ∃ v < q, ¬ listPeriod (W v) ∣ q) :
    periodLCM (fun v => listPeriod (W v)) p = p := by
  let L := periodLCM (fun v => listPeriod (W v)) p
  have Lp : L ∣ p := actual_periodLCM_dvd W p p (fun v _ => per v)
  have L0 : 0 < L := periodLCM_pos _ (fun v => listPeriod_pos (W v) hp (per v)) _
  by_contra e
  have small : L < p := lt_of_le_of_ne (Nat.le_of_dvd hp Lp) e
  obtain ⟨v, hv, off⟩ := source L L0 small Lp
  exact off (period_dvd_periodLCM _ (hv.trans small))

/-- The already selected minimum is short, by the actual age-zero carrier.
The proof does not choose a new minimum or move the carrier. -/
theorem final_aligned_entrance_selected_short {X W : ℕ → ℕ → HField} {N n p c : ℕ}
    (hp : 0 < p) (hn : 0 < n) (per : ∀ v b, W v (b + p) = W v b)
    (source : ∀ q, 0 < q → q < p → q ∣ p → ∃ v < q, ¬ listPeriod (W v) ∣ q)
    (age : carrierList X N 0 c ≠ 0) (coff : ¬ p ∣ c)
    (minW : MinWeight (carrierList X N) W n p) :
    n < p ∧ n < periodLCM (fun v => listPeriod (W v)) n ∧
      2 * periodLCM (fun v => listPeriod (W v)) n ≤ p := by
  let L := periodLCM (fun v => listPeriod (W v)) n
  have Lc : L ∣ c := actual_periodLCM_dvd W n c (fun v hv b => by
    simpa using minW 0 c (Nat.zero_le n) age coff (by simpa using coff) v (by simpa using hv) b)
  have np : n < p := by
    by_contra h
    have e := periodLCM_mono (fun v => listPeriod (W v)) (show p ≤ n by omega)
    rw [final_aligned_entrance_period_stable hp per source] at e
    exact coff (e.trans Lc)
  have Lp : L ∣ p := actual_periodLCM_dvd W n p (fun v _ => per v)
  have grows := periodLCM_growth (fun v => listPeriod (W v))
    (fun v => listPeriod_pos (W v) hp (per v)) (fun v => listPeriod_dvd (W v) (per v)) source
  obtain ⟨a, ha⟩ := Lp
  have a2 : 2 ≤ a := by
    by_contra no
    interval_cases a
    · simp at ha
      omega
    · simp at ha
      exact coff (ha ▸ Lc)
  refine ⟨np, grows n hn np, ?_⟩
  change 2 * L ≤ p
  rw [ha, Nat.mul_comm 2 L]
  exact Nat.mul_le_mul_left L a2

/-- The paid flat angle gives the raw (not changed) array at every fitted
positive grade. At age zero the read is made only off the physical axis. -/
theorem final_aligned_entrance_raw_read {F G : Diagram} {N p n D v b : ℕ}
    (h : Coequal F G N) {φ : PowerSeries HField} (F₀ : ℕ → HField) (hp : 0 < p)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ D → coeff k φ = 0) (vD : v < D) (vn : v ≤ n)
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
  have eq := History.substXY_eq_of_flat φ0 φ1 flat below (i := b + v) (b := N - b) (by omega)
  rw [← eq, substXY_skew φ (ent h.turn.xM) h.turn.ent_skew]
  congr 1
  by_cases zero : v = 0
  · have bp := privateZero zero
    subst v
    exact (fittedCompletion_private F₀ hp base step b (by omega) bp).symm
  · exact (fittedCompletion_agrees F₀ fitPeriod v b (by omega) vn (by omega)).symm

/-- Physical reflection transfers to the actual completion at all fitted
grades. At grade zero the joint endpoints are zero by completion, not
extra raw reads. -/
theorem final_aligned_entrance_reflection {Y : ℕ → ℕ → HField} {N p n v b : ℕ}
    (F₀ : ℕ → HField) (hp : 0 < p) (pN : p ∣ N) (skY : ∀ a b, Y a b = -Y b a)
    (zero : F₀ 0 = 0)
    (fitPeriod : ∀ z a, 0 < z → z ≤ n → z + (a + p) ≤ N →
      oppositeList Y N z (a + p) = oppositeList Y N z a)
    (base : ∀ a < p, ¬ p ∣ a → F₀ a = oppositeList Y N 0 a)
    (step : ∀ a, a + p ≤ N → ¬ p ∣ a →
      oppositeList Y N 0 (a + p) = oppositeList Y N 0 a)
    (vn : v ≤ n) (fit : b + v ≤ N) :
    fittedCompletion Y N p F₀ v b = -fittedCompletion Y N p F₀ v (N - b - v) := by
  have symm : oppositeList Y N v b = -oppositeList Y N v (N - b - v) := by
    unfold oppositeList
    rw [show N - (N - b - v) = b + v by omega, show N - b - v + v = N - b by omega]
    exact skY _ _
  by_cases v0 : v = 0
  · subst v
    by_cases bp : p ∣ b
    · have opp : p ∣ N - b := Nat.dvd_sub pN bp
      simp [fittedCompletion, Nat.mod_eq_zero_of_dvd bp, Nat.mod_eq_zero_of_dvd opp, zero]
    · have op := off_axis_box_reflect pN (b := b) (by omega) bp
      rw [fittedCompletion_private F₀ hp base step b (by omega) bp,
        fittedCompletion_private F₀ hp base step (N - b - 0) (by omega) (by simpa using op)]
      exact symm
  · rw [fittedCompletion_agrees F₀ fitPeriod v b (by omega) vn (by omega),
      fittedCompletion_agrees F₀ fitPeriod v (N - b - v) (by omega) vn (by omega)]
    exact symm

/-- The first positive cost of the *selected* cap is allowed at the same
minimum. The amplitude is an explicit input read from that cap, so there
is no second cap choice hidden in the cost argument. -/
theorem final_aligned_entrance_first_cost {F G P Zs : Diagram} {N p D n u : ℕ}
    (C : CapData F G P Zs N D 0) {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (D0 : 0 < D) (Dp : D < p) (pN : p ∣ N) (u0 : 0 < u) (un : u < n) (nD : n < D)
    (low : ∀ i < D, uA C.pair.left i = uA C.pair.right i)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (flat : ∀ k, 2 ≤ k → k ≤ D → coeff k φ = 0)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (active : substXY φ (ent C.pair.xM) D (N - D + u) ≠ 0)
    (rawLast : ∀ b < N - D, ent C.pair.xM D b = 0)
    (pivot : ent C.pair.xM D (N - D) ≠ 0)
    (amp : ∀ j < D, ent C.pair.xM D (N - D + j) = ent C.pair.xM D (N - D) *
      coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹)) :
    let R := uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹
    coeff u R ≠ 0 ∧ ∃ s, 0 < s ∧ s ≤ u ∧ 2 * s < D ∧
      periodLCM (fun v => listPeriod (W v)) (n - s) ∣ s ∧
      coeff s R ≠ 0 ∧ ∀ j, 0 < j → j < s → coeff j R = 0 := by
  classical
  dsimp only
  let h := C.pair
  let R := uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹
  let K : Coequal P (rotate Zs) D := (cap_input C).1
  have DN : D ≤ N := by have := C.room; omega
  have read (j : ℕ) (j0 : 0 < j) (ju : j ≤ u) :
      substXY φ (ent h.xM) D (N - D + j) = ent h.xM D (N - D + j) := by
    have eq := transverse_entry h (D := D) (m := D) D0 DN j0 low rawLast φ0 φ1
      (fun k h2 hk => flat k h2 (by omega))
    simpa [flat (j + 1) (by omega) (by omega)] using eq
  have top : coeff u R ≠ 0 := fun z => active (by rw [read u u0 le_rfl, amp u (by omega), z, mul_zero])
  have witness : ∃ s, 0 < s ∧ s ≤ u ∧ coeff s R ≠ 0 := ⟨u, u0, le_rfl, top⟩
  let s := Nat.find witness
  obtain ⟨s0, su, nz⟩ := Nat.find_spec witness
  have early (j : ℕ) (j0 : 0 < j) (js : j < s) : coeff j R = 0 := by
    by_contra ne
    exact Nat.find_min witness js ⟨j0, by omega, ne⟩
  have half := final_tiny_coequal_first_half K.left K.right K.span_left K.span_right K.schur s0 early nz
  refine ⟨top, s, s0, su, half, ?_, nz, early⟩
  by_contra bad
  have od : ¬ p ∣ D := Nat.not_dvd_of_pos_of_lt D0 Dp
  have oq : ¬ p ∣ D - s := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have or' := off_axis_box_reflect pN (b := D) DN od
  have os' := off_axis_box_reflect pN (b := D - s) (by omega) oq
  rw [show N - (D - s) = N - D + s by omega] at os'
  have el := final_direct_lag_forbidden_cost (substXY_skew φ (ent h.xM) h.ent_skew) pN periodP
    minimum (r := N - D) (by omega) (by omega) or' os' bad
  have z : substXY φ (ent h.xM) D (N - D + s) = 0 := by
    simpa [carrierList, Nat.sub_sub_self DN] using el
  rw [read s s0 su, amp s (by omega)] at z
  exact nz ((mul_eq_zero.mp z).resolve_left pivot)

/-- The completed age-zero profile supplies the signed primitive cycle
for the actual cap's smaller-mark producer. -/
private theorem entrance_leading_cycle {B : ℕ → HField} {d N : ℕ}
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

/-- The original positive-grade stationary-mate entrance, on the same
exact holder and the same selected minimum, cannot have an aligned
direct marked template of the pitch type supplied by its measured
leading cycle. The surviving smaller template, if produced, is unaligned.
No current-list period at the mover or further cap choice is used. -/
theorem final_aligned_stationary_entrance {F G : Diagram}
    {N m p n u r b c D Q : ℕ}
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
    (u0 : 0 < u) (un : u < n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY φ (ent h.xM)) N u r ≠ 0)
    (age : carrierList (substXY φ (ent h.xM)) N 0 c ≠ 0) (coff : ¬ p ∣ c)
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
    let z := n - u
    MinWeight (carrierList X N) W n p →
    (∀ q, 0 < q → q < p → q ∣ p → ∃ v < q, ¬ listPeriod (W v) ∣ q) →
    (∀ a, W z (a + (N - r)) = W z a) →
    PositiveBox X W N p n u → W z (b + u) ≠ W z b →
    listPeriod (W z) = D →
    ∃ (P Zs : Diagram) (C : CapData F G P Zs N D 0) (s : ℕ),
      D = periodLCM (fun v => listPeriod (W v)) n ∧ N - r = D ∧ n < D ∧
      0 < s ∧ s ≤ u ∧ 2 * s < D ∧ periodLCM (fun v => listPeriod (W v)) (n - s) ∣ s ∧
      (∀ k, 0 < k → k < s → coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0) ∧
      coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0 ∧
      coeff u (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0 ∧
      (FirstMarkBelow N → ∃ f, listPeriod (W 0) ∣ f ∧ 2 ≤ f ∧ f ≤ D / 2 ∧
        f ∣ u ∧ ¬ f ∣ D ∧ CommonTemplate f P (rotate Zs)) ∧
      ∀ f, 2 ≤ f → f ≤ D / 2 → listPeriod (W 0) ∣ f → f ∣ D →
        ¬ CommonTemplate f P (rotate Zs) := by
  dsimp only
  intro minimum source mate positive move current
  let X := substXY φ (ent h.xM)
  let Y := substXY φ (ent h.turn.xM)
  let W := fittedCompletion Y N p F₀
  let z := n - u
  have z0 : 0 < z := by dsimp [z]; omega
  have zn : z ≤ n := Nat.sub_le _ _
  have nz : n = u + z := by dsimp [z]; omega
  have per : ∀ v a, W v (a + p) = W v a := fittedCompletion_periodic Y N p F₀
  have growth := periodLCM_growth (fun v => listPeriod (W v))
    (fun v => listPeriod_pos _ hp (per v)) (fun v => listPeriod_dvd _ (per v)) source
  obtain ⟨np, gn, _⟩ := final_aligned_entrance_selected_short hp (by omega) per source age coff minimum
  have gz := growth z z0 (zn.trans_lt np)
  have two : 2 * D ≤ p := by
    have e := (final_mate_current_period_proper (W := W) (n := n) (u := u)
      hp pN (by omega : r ≤ N) roff (per z) mate).2.2
    rwa [current] at e
  have Dp : D < p := by omega
  obtain ⟨pivot, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  have visible : ∃ a, D + a ≤ N ∧ X D a ≠ 0 := ⟨N - D, by omega, pivot⟩
  obtain ⟨eqL, row, _, _, transverse⟩ :=
    final_independent_actual_lag_transverse h φ W hp pN strict per minimum u0 un
      gz gn fit roff soff active mate positive move D0 DN low visible
  have nD : n < D := by omega
  have hdiv : D ∣ p := by rw [eqL]; exact actual_periodLCM_dvd W n p (fun v _ => per v)
  have flat := final_direct_lag_exact_holder_flat h Nm hp pN Q0 Qm pQ D0 hdiv eqL rawBelow
    firstActive first noWide low ne φ0 φ1 strict minimum
  obtain ⟨P, Zs, C, gauss, _, amp⟩ := final_large_lag_cap_data h D0 DN Dp low ne φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) D0 le_rfl le_rfl DN low φ0 φ1
    (fun i _ hi hiD _ _ => by omega) last
  have rawLast : ∀ q < N - D, ent h.xM D q = 0 := fun q hq => rect.1 D le_rfl q hq
  obtain ⟨top, s, s0, su, half, allowed, firstCap, earlier⟩ :=
    final_aligned_entrance_first_cost C D0 Dp pN u0 un nD low φ0 φ1 flat per minimum transverse
      rawLast gauss.ne_zero amp
  have sD : s < D := by omega
  have zeroProbe : W z u = W z 0 := by
    have zeroFit : r + 0 + n ≤ N := by omega
    simpa only [zero_add] using final_stationary_true_probe hp pN un strict (per z)
      (by omega) roff active mate positive 0 (listPeriod_pos _ hp (per z)) zeroFit
  have actualRead (v : ℕ) (vn : v ≤ n) (a : ℕ) (fit : a + v ≤ N) (off : v = 0 → ¬ p ∣ a) :
      ent h.turn.xM (a + v) (N - a) = -W v a :=
    final_aligned_entrance_raw_read h F₀ hp φ0 φ1 flat (by omega) vn below fitPeriod base step fit off
  have actualOdd (v : ℕ) (vn : v ≤ n) (a : ℕ) (fit : a + v ≤ N) :
      W v a = -W v (N - a - v) :=
    final_aligned_entrance_reflection F₀ hp pN (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew)
      hzero fitPeriod base step vn fit
  let H : Coequal P (rotate Zs) D := (cap_input C).1
  have exclude (f : ℕ) (f2 : 2 ≤ f) (fhalf : f ≤ D / 2) (lead : listPeriod (W 0) ∣ f)
      (fD : f ∣ D) : ¬ CommonTemplate f P (rotate Zs) := by
    intro tpl
    obtain ⟨χ, E, hχ, hχ', real, real', hf, _, _, _⟩ :=
      port_quotient_of_commonTemplate pitch fixed faithful H.left H.right H.schur f2
        (by rw [H.span_left]; exact fhalf) tpl
    let χ' : Chart := ⟨E, χ.ω⟩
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
    apply final_aligned_collar_attached_exit_of_measured_prefix (z := z) C pitch hχ hχ' rfl real real'
      hf aligned pN hdiv two eqL low φ0 φ1 per strict minimum
      z0 s0 su sD allowed earlier firstCap below fu u0 nz nD ?_ ?_ ?_ lead current ?_ ?_ zeroProbe
    · intro v hv a a0 av
      exact actualRead v (by omega) a (by omega)
        (fun _ => Nat.not_dvd_of_pos_of_lt a0 (by omega))
    · intro v hv a av
      exact actualOdd v (by omega) a av
    · intro v v0 vz
      exact growth v v0 (by omega)
    · intro a a0 av
      exact actualRead z zn a av (fun e => (z0.ne' e).elim)
    · intro a av
      exact actualOdd z zn a av
  refine ⟨P, Zs, C, s, eqL, row, nD, s0, su, half, allowed, earlier, firstCap, top, ?_, exclude⟩
  intro smaller
  let d := listPeriod (W 0)
  have dD : d ∣ D := by
    rw [eqL]
    exact period_dvd_periodLCM _ (by omega)
  have ds : d ∣ s := (period_dvd_periodLCM (fun v => listPeriod (W v)) (show 0 < n - s by omega)).trans allowed
  have dle := Nat.le_of_dvd s0 ds
  have hd : 1 < d := by
    obtain ⟨v, v1, bad⟩ := source 1 (by decide) (by omega) (one_dvd _)
    have v0 : v = 0 := by omega
    subst v
    have pd : 0 < d := listPeriod_pos _ hp (per 0)
    by_contra not
    exact bad (show listPeriod (W 0) ∣ 1 by change d ∣ 1; rw [show d = 1 by omega])
  have wzero : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  obtain ⟨B, cyc, nb, eval⟩ := entrance_leading_cycle hd (dD.trans (hdiv.trans pN))
    (by omega) (rfl : listPeriod (W 0) = d) wzero
    (fun a ha => by simpa using actualOdd 0 (Nat.zero_le n) a (by omega))
  obtain ⟨lag, notSame, _⟩ := final_cap_input_lag_of_quotient H.left H.right H.span_left H.span_right
    s0 sD earlier firstCap
  obtain ⟨f, df, f2, fh, fu, tpl⟩ := final_large_lag_chart_from_leading C smaller pitch fixed faithful cyc nb
    dD (by omega) (by omega) (fun k hk => (lag.agree k (hk.trans_le dle)).symm) below
    (fun k k0 kD => by
      have e := actualRead 0 (Nat.zero_le n) k (by omega)
        (fun _ => Nat.not_dvd_of_pos_of_lt k0 (by omega))
      have e' : ent h.turn.xM k (N - k) = -W 0 k := by simpa only [Nat.add_zero] using e
      exact e'.trans (eval k).symm) notSame top
  exact ⟨f, df, f2, fh, fu, fun fD => exclude f f2 fh df fD tpl, tpl⟩

end SkewExistenceAyb.CyclicPass
