/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateAlignedEntrance
import SkewExistenceAyb.CyclicPass.FinalMateGradeThreeUnaligned

/-! What the surviving positive terminal width pays on the actual stationary
cap, and where the first modular pitch comparison no longer fits. -/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewExistenceAyb.Induction SkewExistenceAyb.Layers SkewExistenceAyb.Grids
  SkewExistenceAyb.Coefficient SkewExistenceAyb.Shifted SkewExistenceAyb.ForceInputs
  SkewExistenceAyb.Forces SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff constantCoeff)

/-- In the `K=D` branch there is no earlier positive allowed cap cost.
Indeed at every cost strictly below `u`, the lcm already contains the
current list's period. This argument uses the allowedness of the actual
selected cost, not an assumption that `D` divides the mover. -/
theorem final_unaligned_entrance_cost_eq {W : ℕ → ℕ → HField} {D n u s : ℕ}
    (current : listPeriod (W (n - u)) = D) (s0 : 0 < s) (su : s ≤ u) (sD : s < D) (un : u < n)
    (allowed : periodLCM (fun v => listPeriod (W v)) (n - s) ∣ s) :
    s = u ∧ ∀ k, 0 < k → k < u → ¬ periodLCM (fun v => listPeriod (W v)) (n - k) ∣ k := by
  have forbid (k : ℕ) (k0 : 0 < k) (ku : k < u) (kD : k < D) :
      ¬ periodLCM (fun v => listPeriod (W v)) (n - k) ∣ k := by
    intro ok
    have kp := (period_dvd_periodLCM (fun v => listPeriod (W v)) (show n - u < n - k by omega)).trans ok
    rw [current] at kp
    exact (Nat.not_dvd_of_pos_of_lt k0 kD) kp
  have eq : s = u := by
    by_contra ne
    exact forbid s s0 (by omega) sD allowed
  exact ⟨eq, fun k k0 ku => forbid k k0 ku (by omega)⟩

/-- The real cap quotient supplies the coarse lag and two earlier-lcm
windows at arbitrary positive grade. No reflection is needed outside
the measured earlier grades. The terminal width and remaining private
width are both at least one earlier lcm. -/
theorem final_unaligned_entrance_width {F G P Zs : Diagram} {N D s f z : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    (faithful : FaithfulCompositionStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (s0 : 0 < s) (sD : s < D) (DN : D ∣ N) (fD : ¬ f ∣ D)
    (early : ∀ j, 0 < j → j < s → coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    {W : ℕ → ℕ → HField} (z0 : 0 < z)
    (read : ∀ v < z, ∀ b, 0 < b → b + v < D → ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (odd : ∀ v < z, ∀ b, b + v ≤ N → W v b = -W v (N - b - v))
    (positive : ∀ v < z, 0 < listPeriod (W v))
    (growth : ∀ v, 0 < v → v ≤ z → v < periodLCM (fun k => listPeriod (W k)) v)
    (base : listPeriod (W 0) ∣ f)
    (Ls : periodLCM (fun k => listPeriod (W k)) z ∣ s)
    (LD : periodLCM (fun k => listPeriod (W k)) z ∣ D) :
    let J := span χ.D
    let c := D - J * f
    let L := periodLCM (fun k => listPeriod (W k)) z
    ∃ τ, 0 < τ ∧ s = τ * f ∧ 2 * τ < J ∧ 2 * L + f ≤ J * f ∧
      D = J * f + c ∧ c = χ.ω.width ∧ L ∣ f ∧ L ∣ c ∧ z < L ∧ L ≤ c ∧ c + L ≤ f := by
  dsimp only
  let L := periodLCM (fun k => listPeriod (W k)) z
  have zL : z < L := growth z z0 le_rfl
  have ls := Nat.le_of_dvd s0 Ls
  obtain ⟨τ, τ0, es, ht⟩ := final_unaligned_cap_coarse_lag C pitch faithful hχ hχ' mark chP chZ hf
    s0 sD early top
  obtain ⟨sp, J2, f2, cw⟩ := chart_numbers hχ chP hf
  let H : Coequal P (rotate Zs) D := (cap_input C).1
  have hf' : χ'.period = f := by rw [← hf]; exact congrArg MarkedInner.period mark
  have sp' := (chart_numbers hχ' chZ hf').1
  rw [H.span_left] at sp
  rw [H.span_right, mark] at sp'
  have outer : span χ'.D = span χ.D :=
    Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = span χ.D * f by omega)
  have strip : 2 * L + f ≤ span χ.D * f := by
    have a := Nat.mul_le_mul_right f (show 2 * τ + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← es] at a
    omega
  have cap : 2 * L + f ≤ D := by omega
  let V (v b : ℕ) := if v < z then W v b else 0
  have ev (v : ℕ) (vz : v < z) : V v = W v := by
    funext b
    simp [V, vz]
  have lc (t : ℕ) (tz : t ≤ z) :
      periodLCM (fun k => listPeriod (V k)) t = periodLCM (fun k => listPeriod (W k)) t := by
    apply Nat.dvd_antisymm
    · apply actual_periodLCM_dvd V
      intro k kt b
      rw [ev k (kt.trans_le tz)]
      exact periodic_of_dvd (listPeriod_periodic (W k)) (period_dvd_periodLCM _ kt) b
    · apply actual_periodLCM_dvd W
      intro k kt b
      rw [← ev k (kt.trans_le tz)]
      exact periodic_of_dvd (listPeriod_periodic (V k)) (period_dvd_periodLCM _ kt) b
  have ref : Reflect V N := by
    intro v b hb
    by_cases vz : v < z
    · rw [ev v vz]
      exact odd v vz b hb
    · simp [V, vz]
  have df := final_large_lag_earlier_chart_lcm C pitch hχ hχ' mark chP chZ hf outer
    (by omega : z ≤ s) below units (W := V)
    (fun v vz b b0 hb => by rw [ev v vz]; exact read v vz b b0 hb) ref
    (fun v vz => by rw [ev v vz]; exact positive v vz)
    (fun v v0 vz => by rw [lc v vz.le]; exact growth v v0 vz.le)
    (by rw [ev 0 z0]; exact base) (by rw [lc z le_rfl]; exact LD.trans DN)
    (by rw [lc z le_rfl]; exact cap) (by rw [lc z le_rfl]; exact strip)
  rw [lc z le_rfl] at df
  let c := D - span χ.D * f
  have ec : c = χ.ω.width := by dsimp [c]; omega
  have dc : L ∣ c := Nat.dvd_sub LD (dvd_mul_of_dvd_right df _)
  have c0 : 0 < c := by
    by_contra bad
    have e : D = span χ.D * f := by dsimp [c] at bad; omega
    exact fD (e ▸ dvd_mul_left f _)
  have cL := Nat.le_of_dvd c0 dc
  have rest := Nat.le_of_dvd (show 0 < f - c by omega) (Nat.dvd_sub df dc)
  exact ⟨τ, τ0, es, ht, strip, by omega, ec, df, dc, zL, cL, by omega⟩

/-- The actual zero probe and the neutral strip pay the first pitch step.
Unlike the final wrap, the whole `u` run here fits before the head. -/
private theorem initial_pitch_step {B : ℕ → HField} {T f u z : ℕ}
    (f0 : 0 < f) (z0 : 0 < z) (zf : z < f) (u0 : 0 < u) (fu : f ∣ u) (uz : u + z < T)
    (neutral : ∀ b, 0 < b → b + f + z < T → ¬ f ∣ b + z → B (b + f) = B b)
    (probe : B u = B 0) : B f = B 0 := by
  obtain ⟨k, hk⟩ := fu
  have k0 : 0 < k := by by_contra h; simp [show k = 0 by omega] at hk; omega
  have go : ∀ l < k, B ((l + 1) * f) = B f := by
    intro l
    induction l with
    | zero => simp
    | succ l ih =>
      intro lk
      have le := Nat.mul_le_mul_right f (show l + 2 ≤ k by omega)
      have ef : (l + 2) * f = (l + 1) * f + f := by ring
      rw [ef, Nat.mul_comm k f, ← hk] at le
      have off : ¬ f ∣ (l + 1) * f + z := fun bad =>
        Nat.not_dvd_of_pos_of_lt z0 zf ((Nat.dvd_add_right (dvd_mul_left f _)).mp bad)
      rw [show (l + 1 + 1) * f = (l + 1) * f + f by ring,
        neutral _ (Nat.mul_pos (by omega) f0) (by omega) off, ih (by omega)]
  have e := go (k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega, Nat.mul_comm k f, ← hk, probe] at e
  exact e.symm

/-- Reflection across the *full current cap span*, combined with the
true nongrid strip, fills every pitch step whose two entries fit on
`[0,D-z]`, including the rows in the terminal head. It does not identify
phases shifted by the width of that head when the `D`-cycle wraps. -/
theorem final_unaligned_entrance_fitted_steps {B : ℕ → HField} {D T c f z u L : ℕ}
    (Dt : D = T + c) (T2 : 2 * f ≤ T) (c0 : 0 < c) (cf : c + z < f)
    (z0 : 0 < z) (zL : z < L) (Lf : L ∣ f) (LD : L ∣ D)
    (u0 : 0 < u) (fu : f ∣ u) (uz : u + z < T)
    (odd : ∀ b, b + z ≤ D → B b = -B (D - z - b))
    (neutral : ∀ b, 0 < b → b + f + z < T → ¬ f ∣ b + z → B (b + f) = B b)
    (probe : B u = B 0) : ∀ b, b + f + z ≤ D → B (b + f) = B b := by
  have start := initial_pitch_step (by omega) z0 (by omega) u0 fu uz neutral probe
  intro b fit
  let b' := D - z - f - b
  have toOther (h : B (b' + f) = B b') : B (b + f) = B b := by
    have l := odd (b + f) (by omega)
    have r := odd b (by omega)
    rw [show D - z - (b + f) = b' by dsimp [b']; omega] at l
    rw [show D - z - b = b' + f by dsimp [b']; omega] at r
    rw [l, r, h]
  by_cases b0 : b = 0
  · simpa only [b0, zero_add] using start
  by_cases e : b' = 0
  · exact toOther (by simpa only [e, zero_add] using start)
  have ref (hb : c < b) (off : ¬ f ∣ b' + z) : B (b + f) = B b :=
    toOther (neutral b' (by omega) (by dsimp [b']; omega) off)
  by_cases small : b + f + z < T
  · by_cases off : ¬ f ∣ b + z
    · exact neutral b (by omega) small off
    · have on : f ∣ b + z := not_not.mp off
      have cb : c < b := by
        by_contra h
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega : b + z < f) on
      apply ref cb
      intro on'
      have Lsum := dvd_add (Lf.trans on) (Lf.trans on')
      rw [show b + z + (b' + z) = D - f + z by dsimp [b']; omega] at Lsum
      exact (Nat.not_dvd_of_pos_of_lt z0 zL) ((Nat.dvd_add_right (Nat.dvd_sub LD Lf)).mp Lsum)
  · have crop : b' ≤ c := by dsimp [b']; omega
    exact ref (by dsimp [b'] at *; omega)
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : b' + z < f))

/-- Reduction to the initial pitch window uses only the steps that really
fit, and is not a period assertion on the large circle. -/
theorem final_unaligned_entrance_fitted_reduce {B : ℕ → HField} {D f z : ℕ}
    (f0 : 0 < f) (step : ∀ b, b + f + z ≤ D → B (b + f) = B b)
    {b : ℕ} (fit : b + z ≤ D) : B b = B (b % f) := by
  have run : ∀ k, b % f + f * k + z ≤ D → B (b % f + f * k) = B (b % f) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [Nat.mul_succ, ← Nat.add_assoc] at hk ⊢
      exact (step _ hk).trans (ih (by omega))
  have q := run (b / f) (by rwa [Nat.mod_add_div])
  rwa [Nat.mod_add_div] at q

/-- At the very first pitch step that wraps the `D`-cycle, fitted
translation reduces the comparison to the two *physical* front phases
`c` and `0`, not to the translation of a single private residue. -/
theorem final_unaligned_entrance_first_wrap {B : ℕ → HField} {D f J c z : ℕ}
    (span : D = J * f + c) (J2 : 2 ≤ J) (c0 : 0 < c) (cf : c + z < f)
    (per : ∀ b, B (b + D) = B b)
    (step : ∀ b, b + f + z ≤ D → B (b + f) = B b) :
    (B (D - f + f) = B (D - f)) ↔ B 0 = B c := by
  have big : 2 * f ≤ J * f := Nat.mul_le_mul_right f J2
  have ef : D - f + f = D := Nat.sub_add_cancel (by omega)
  have dx : D - f = (J - 1) * f + c := by rw [Nat.sub_mul, Nat.one_mul]; omega
  have mod' : (D - f) % f = c := by
    rw [dx, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have read := final_unaligned_entrance_fitted_reduce (by omega : 0 < f) step (b := D - f) (by omega)
  rw [mod'] at read
  have e := per 0
  rw [zero_add] at e
  rw [ef, e, read]

/-- Every wrapping start whose two reduced entries still fit is a
width-shift comparison on the initial pitch window. This includes the
literal zero phase and does not invoke either strict collar value. -/
theorem final_unaligned_entrance_wrapped_fitted_run {B : ℕ → HField} {D f J c z a : ℕ}
    (span : D = J * f + c) (J2 : 2 ≤ J)
    (af : a < f) (az : a + z ≤ f)
    (per : ∀ b, B (b + D) = B b)
    (step : ∀ b, b + f + z ≤ D → B (b + f) = B b) :
    (B (D - f + a + f) = B (D - f + a)) ↔ B a = B ((c + a) % f) := by
  have big : 2 * f ≤ J * f := Nat.mul_le_mul_right f J2
  have nf : 0 < f := by omega
  have ef : D - f + a + f = a + D := by omega
  have dx : D - f + a = (J - 1) * f + (c + a) := by rw [Nat.sub_mul, Nat.one_mul]; omega
  have eq : (D - f + a) % f = (c + a) % f := by rw [dx, Nat.add_comm, Nat.add_mul_mod_self_right]
  have left := final_unaligned_entrance_fitted_reduce nf step (b := D - f + a) (by omega)
  rw [eq] at left
  rw [ef, per, left]

/-- Once the fitted prefix has been paid, a full pitch period would need
*both* compatibility of the initial pitch cycle with the width shift and
the short physical crossing collar. Unlike the aligned case, paying
the collar alone does not prove period `f`. -/
theorem final_unaligned_entrance_wrap_reduction {B : ℕ → HField} {D f J c z : ℕ}
    (span : D = J * f + c) (J2 : 2 ≤ J) (cf : c + z < f)
    (per : ∀ b, B (b + D) = B b)
    (step : ∀ b, b + f + z ≤ D → B (b + f) = B b)
    (phase : ∀ q < f, B ((q + c) % f) = B q)
    (collar : ∀ i, 0 < i → i < z → B (D - z + i) = B ((D - z + i) % f)) :
    ∀ b, B (b + f) = B b := by
  have big : 2 * f ≤ D := (Nat.mul_le_mul_right f J2).trans (by omega)
  have f0 : 0 < f := by omega
  have D0 : 0 < D := by omega
  have all (b : ℕ) (bD : b < D) : B b = B (b % f) := by
    by_cases fit : b + z ≤ D
    · exact final_unaligned_entrance_fitted_reduce f0 step fit
    · let i := b - (D - z)
      have eq : b = D - z + i := by dsimp [i]; omega
      rw [eq]
      exact collar i (by dsimp [i]; omega) (by dsimp [i]; omega)
  have modD : D % f = c := by
    rw [span, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have localStep (b : ℕ) (bd : b < D) : B (b + f) = B b := by
    rw [all b bd]
    by_cases fit : b + f < D
    · rw [all _ fit, Nat.add_mod_right]
    · let a := b + f - D
      have ad : a < D := by dsimp [a]; omega
      have eq : b + f = a + D := by dsimp [a]; omega
      have eqMod := congrArg (fun q : ℕ => q % f) eq
      rw [Nat.add_mod_right, Nat.add_mod a D, modD] at eqMod
      rw [eq, per, all a ad, eqMod, phase _ (Nat.mod_lt _ f0)]
  intro b
  have e := periodic_mul per (b / D) (b % D)
  have e' := periodic_mul per (b / D) (b % D + f)
  rw [Nat.mul_comm (b / D) D, Nat.mod_add_div] at e
  rw [Nat.mul_comm (b / D) D, show b % D + f + D * (b / D) = b % D + D * (b / D) + f by ac_rfl,
    Nat.mod_add_div] at e'
  rw [e', e, localStep _ (Nat.mod_lt _ D0)]

/-- Both physical cuts, the incoming address, and the bounded post item
for one actual crossing row of the unaligned chart. -/
def UnalignedTerminalReadFit {F G P Zs : Diagram} {N D : ℕ}
    (C : CapData F G P Zs N D 0) (f c z i : ℕ) : Prop :=
  let a := D - c
  let w := c - 1
  let j := z - i
  ∃ (m : ℕ) (im : i ≤ m + 1) (a0 : 0 < a)
    (before : IsCut F (a - 1)) (last : IsCut F (a + w))
    (center : IsCut F D) (stop : IsCut F (D + 1 + m)),
    m + 1 ≤ c ∧ w + 2 + (i - 1) < f ∧ m + j + 1 < f ∧ a ≤ D - j ∧
    kernelEntry C.pair.left C.pair.span_left (D + i) (D - j) =
      alignedCutResponse (gapMask C.pair.left a0 before last)
        (gapMask C.pair.left (show 0 < D + 1 by omega) (by simpa using center) stop)
        (uS C.pair.left) (rightUnit C.pair.left) j ⟨i - 1, by omega⟩

/-- Uniform physical fit through the terminal head of the selected cap.
The two incoming endpoints are read in its head block, and the real post
item containing the requested output ends no later than the initial head
cut. All inverse-unit degrees used by the loaded read are below `f`.
No neutral post-mask identification is used here. -/
theorem final_unaligned_entrance_terminal_read {F G P Zs : Diagram} {N p n D f z i : ℕ}
    (C : CapData F G P Zs N D 0)
    {χ : Chart} (chart : χ.IsProperLegal) (real : χ.IsChartOf P) (hf : χ.period = f)
    (zc : z < χ.ω.width) (cf : χ.ω.width + z < f) (i0 : 0 < i) (iz : i < z) (in' : i ≤ n)
    {φ : PowerSeries HField} {W : ℕ → ℕ → HField}
    (pN : p ∣ N) (Dp : D ∣ p) (two : 2 * D ≤ p)
    (hD : D = periodLCM (fun v => listPeriod (W v)) n)
    (low : ∀ k < D, uA C.pair.left k = uA C.pair.right k)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (periodP : ∀ v b, W v (b + p) = W v b)
    (strict : ∀ a b, a + b < N → substXY φ (ent C.pair.xM) a b ≠ 0 → p ∣ a ∧ p ∣ b)
    (minimum : MinWeight (carrierList (substXY φ (ent C.pair.xM)) N) W n p)
    (forbid : ∀ k, 0 < k → k ≤ i → ¬ periodLCM (fun v => listPeriod (W v)) (n - k) ∣ k) :
    UnalignedTerminalReadFit C f χ.ω.width z i := by
  dsimp only [UnalignedTerminalReadFit]
  let h := C.pair
  let c := χ.ω.width
  let a := D - c
  let w := c - 1
  let j := z - i
  have PD : span P = D := by simpa using C.capF.span_P
  obtain ⟨sp, J2, _, _⟩ := chart_numbers chart real hf
  rw [PD] at sp
  have tw : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have DN : D < N := by have := C.room; omega
  have pLe : p ≤ N := Nat.le_of_dvd (by omega) pN
  obtain ⟨start, init, end'⟩ := final_unaligned_grade_three_ambient_cuts C.capF chart real hf (by omega)
  obtain ⟨m, im, mc, _, stop, ss, pp⟩ := final_aligned_collar_post_window h pN Dp two
    (by omega) i0 (by omega) in' (by omega) hD low C.lag φ0 φ1 periodP strict minimum forbid
    (by omega) init
  have a0 : 0 < a := by dsimp [a, c]; omega
  have ends : a + w + 1 = D := by dsimp [a, w, c]; omega
  have before : IsCut F (a - 1) := by
    show IsCut F (D - χ.ω.width - 1)
    rwa [show D - χ.ω.width = span χ.D * f by omega]
  have last : IsCut F (a + w) := by rwa [show a + w = D - 1 by omega]
  have center := (final_opposite_log_true_cuts h (by omega : 0 < D) (by omega) (by omega)
    low C.lag φ0 φ1 strict).2.2.1
  refine ⟨m, im, a0, before, last, center, stop, mc, by omega, by omega, by omega, ?_⟩
  have q := final_aligned_collar_cut_read h.left h.span_left a0 ends (show j ≤ w + 1 by omega)
    before last center stop (h.span_left ▸ stop.1) ss pp ⟨i - 1, by omega⟩
  rwa [show D + 1 + (⟨i - 1, by omega⟩ : Fin (m + 1)).val = D + i by change D + 1 + (i - 1) = _; omega] at q

/-- The true front references at the width phase fit and compare by the
nongrid chart motion, even though the next wrapped reference cannot be
inferred from that motion. -/
theorem final_unaligned_entrance_front_reference {F G P Zs : Diagram} {N D f s z i : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs))
    (hf : χ.period = f) (outer : span χ'.D = span χ.D)
    (zc : z < χ.ω.width) (cf : χ.ω.width + z < f) (zs : z < s) (iz : i ≤ z)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left)) :
    let c := χ.ω.width
    ent C.pair.turn.xM (f + c + i) (N - (f + c - z + i)) =
      ent C.pair.turn.xM (c + i) (N - (c - z + i)) := by
  dsimp only
  let c := χ.ω.width
  let b := c - z + i
  let H : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨sp, J2, _, _⟩ := chart_numbers hχ chP hf
  rw [H.span_left] at sp
  have big : 2 * f ≤ span χ.D * f := Nat.mul_le_mul_right f J2
  have off : ¬ f ∣ b + z := Nat.not_dvd_of_pos_of_lt (by dsimp [b,c]; omega) (by dsimp [b,c]; omega)
  have e := final_large_lag_neutral_contact C pitch hχ hχ' mark chP chZ hf outer
    (b := b) (v := z) (by dsimp [b,c]; omega) zs (by dsimp [b,c]; omega) (by dsimp [b,c]; omega)
    off below units
  rwa [show b + f + z = f + c + i by dsimp [b,c]; omega,
    show b + f = f + c - z + i by dsimp [b,c]; omega,
    show b + z = c + i by dsimp [b,c]; omega] at e

/-- The surviving unaligned chart, with its measured data all taken on
the original stationary entrance. The failed full-period test is split
into a phase-width equation and the short crossing collar. -/
structure UnalignedStationaryFit {F G P Zs : Diagram} {N D : ℕ}
    (C : CapData F G P Zs N D 0) (χ χ' : Chart) (W : ℕ → ℕ → HField)
    (n u r z s f τ : ℕ) : Prop where
  legalLeft : χ.IsProperLegal
  legalRight : χ'.IsProperLegal
  leftChart : χ.IsChartOf P
  rightChart : χ'.IsChartOf (rotate Zs)
  sameInner : χ'.ω = χ.ω
  pitch : χ.period = f
  outerSpan : span χ'.D = span χ.D
  leadPitch : listPeriod (W 0) ∣ f
  pitchCost : f ∣ u
  pitchUnaligned : ¬ f ∣ D
  lagLCM : D = periodLCM (fun k => listPeriod (W k)) n
  stationaryRow : N - r = D
  current : listPeriod (W z) = D
  firstCost : s = u
  nonzeroCost : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0
  earlierCostZero : ∀ k, 0 < k → k < s →
    coeff k (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0
  allowed : periodLCM (fun k => listPeriod (W k)) (n - s) ∣ s
  coarseCost : s = τ * f
  coarseHalf : 2 * τ < span χ.D
  capSpan : D = span χ.D * f + χ.ω.width
  earlierPitch : periodLCM (fun k => listPeriod (W k)) z ∣ f
  earlierWidth : periodLCM (fun k => listPeriod (W k)) z ∣ χ.ω.width
  growth : z < periodLCM (fun k => listPeriod (W k)) z
  headRoom : periodLCM (fun k => listPeriod (W k)) z ≤ χ.ω.width
  privateRoom : χ.ω.width + periodLCM (fun k => listPeriod (W k)) z ≤ f
  fittedStep : ∀ b, b + f + z ≤ D → W z (b + f) = W z b
  postHeadCut : IsCut F (D + χ.ω.width)
  postHeadInputs : gapS F (D + 1) (χ.ω.width - 1) = gapS F 1 (χ.ω.width - 1)
  postHeadTests : gapP F (D + 1) (χ.ω.width - 1) = gapP F 1 (χ.ω.width - 1)
  terminalRead : ∀ i, 0 < i → i < z → UnalignedTerminalReadFit C f χ.ω.width z i
  frontReference : ∀ i ≤ z, ent C.pair.turn.xM (f + χ.ω.width + i) (N - (f + χ.ω.width - z + i)) =
    ent C.pair.turn.xM (χ.ω.width + i) (N - (χ.ω.width - z + i))
  firstWrap : (W z (D - f + f) = W z (D - f)) ↔
    ent C.pair.turn.xM z N = ent C.pair.turn.xM (χ.ω.width + z) (N - χ.ω.width)
  remaining : ¬ ((∀ q < f, W z ((q + χ.ω.width) % f) = W z q) ∧
    (∀ i, 0 < i → i < z → W z (D - z + i) = W z ((D - z + i) % f)))

/-- Continue the exact surviving output without selecting a second cap,
cost, minimum, or completion. Every pitch step inside the fitted interval
is paid through the terminal head; the output locates precisely the
remaining comparison when that interval is viewed on the large cycle. -/
theorem final_unaligned_stationary_entrance {F G : Diagram} {N m p n u r b c D Q : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement) (smaller : FirstMarkBelow N)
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
    (base : ∀ b < p, ¬ p ∣ b → F₀ b = oppositeList (substXY φ (ent h.turn.xM)) N 0 b)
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
    ∃ (P Zs : Diagram) (C : CapData F G P Zs N D 0) (χ χ' : Chart) (s f τ : ℕ),
      UnalignedStationaryFit C χ χ' W n u r z s f τ := by
  dsimp only
  intro minimum source mate positive move current
  let W := fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀
  let z := n - u
  have z0 : 0 < z := by dsimp [z]; omega
  have zn : z ≤ n := Nat.sub_le _ _
  obtain ⟨P, Zs, C, s, eqL, row, nD, s0, su, half, allowed, early, top, _, smallerChart, _⟩ :=
    final_aligned_stationary_entrance (b := b) h φ F₀ pitch fixed faithful Nm hp pN Q0 Qm pQ rawBelow
      firstActive first noWide D0 DN low ne φ0 φ1 below strict u0 un fit roff soff active age coff
      hzero fitPeriod base step minimum source mate positive move current
  obtain ⟨f, df, f2, fhalf, fu, fD, tpl⟩ := smallerChart smaller
  let H : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨χ, E, hχ, hχ', real, real', hf, _, _, _⟩ :=
    port_quotient_of_commonTemplate pitch fixed faithful H.left H.right H.schur f2
      (by rw [H.span_left]; exact fhalf) tpl
  let χ' : Chart := ⟨E, χ.ω⟩
  have per : ∀ v a, W v (a + p) = W v a := fittedCompletion_periodic _ _ _ _
  have two : 2 * D ≤ p := by
    have e := (final_mate_current_period_proper (W := W) (n := n) (u := u)
      hp pN (by omega : r ≤ N) roff (per z) mate).2.2
    rwa [current] at e
  have Dp : D < p := by omega
  have divp : D ∣ p := by rw [eqL]; exact actual_periodLCM_dvd W n p (fun v _ => per v)
  have DN' := divp.trans pN
  have pLe := Nat.le_of_dvd (by omega : 0 < N) pN
  have flat := final_direct_lag_exact_holder_flat h Nm hp pN Q0 Qm pQ D0 divp eqL rawBelow
    firstActive first noWide low ne φ0 φ1 strict minimum
  obtain ⟨_, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) D0 le_rfl le_rfl DN low φ0 φ1
    (fun i _ hi hiD _ _ => by omega) last
  obtain ⟨_, _, _, _, _, _, amp⟩ := cap_input C
  have comp := (amp (by simpa using fun a ha => rect.1 D le_rfl a ha)).1
  have sD : s < D := by omega
  have units := final_large_lag_units C sD.le comp early
  have raw (v : ℕ) (vn : v ≤ n) (a : ℕ) (fit : a + v ≤ N) (private0 : v = 0 → ¬ p ∣ a) :
      ent h.turn.xM (a + v) (N - a) = -W v a :=
    final_aligned_entrance_raw_read h F₀ hp φ0 φ1 flat (by omega) vn below fitPeriod base step fit private0
  have rawZ (a : ℕ) (fit : a + z ≤ N) :
      ent h.turn.xM (a + z) (N - a) = -W z a :=
    raw z zn a fit (fun e => (z0.ne' e).elim)
  have odd (v : ℕ) (vn : v ≤ n) (a : ℕ) (fit : a + v ≤ N) : W v a = -W v (N - a - v) :=
    final_aligned_entrance_reflection F₀ hp pN (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew)
      hzero fitPeriod base step vn fit
  have pos (v : ℕ) : 0 < listPeriod (W v) := listPeriod_pos _ hp (per v)
  have growth := periodLCM_growth (fun v => listPeriod (W v)) pos
    (fun v => listPeriod_dvd (W v) (per v)) source
  let L := periodLCM (fun v => listPeriod (W v)) z
  have Ls : L ∣ s := (periodLCM_mono _ (show z ≤ n - s by dsimp [z]; omega)).trans allowed
  have lsLe := Nat.le_of_dvd s0 Ls
  have LD : L ∣ D := by rw [eqL]; exact periodLCM_mono _ zn
  obtain ⟨τ, τ0, coarse, halfJ, stripRoom, sp, wc, Lf, Lc, gz, cL, remL⟩ :=
    final_unaligned_entrance_width C pitch faithful hχ hχ' rfl real real' hf s0 sD DN' fD early top below
      units (W := W) z0
      (fun v vz a a0 fit => raw v (by omega) a (by omega) (fun _ => Nat.not_dvd_of_pos_of_lt a0 (by omega)))
      (fun v vz a fit => odd v (by omega) a fit) (fun v _ => pos v)
      (fun v v0 vz => growth v v0 (by omega)) df Ls LD
  let J := span χ.D
  let w := χ.ω.width
  have spanEq : D = J * f + w := sp.trans (congrArg (J * f + ·) wc)
  rw [wc] at Lc cL remL
  have hw : z < w := by omega
  have pw : w + z < f := by omega
  have outer : span χ'.D = J := by
    have h' := (chart_numbers hχ' real' hf).1
    rw [H.span_right] at h'
    change D = span χ'.D * f + w at h'
    exact Nat.eq_of_mul_eq_mul_right (by omega) (show span χ'.D * f = J * f by omega)
  obtain ⟨su', forbid⟩ := final_unaligned_entrance_cost_eq current s0 su sD un allowed
  have stripCost : 2 * u + f ≤ J * f := by
    have v := Nat.mul_le_mul_right f (show 2 * τ + 1 ≤ J by dsimp [J]; omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← coarse, su'] at v
    exact v
  have uz : u + z < J * f := by omega
  have period : ∀ a, W z (a + D) = W z a := by rw [← current]; exact listPeriod_periodic _
  have reflect := (final_short_direct_cap_reflection DN' (by omega) (by omega : z < D) period
    (fun a fit => odd z zn a fit)).1
  have probe : W z u = W z 0 := by
    have fit0 : r + 0 + n ≤ N := by omega
    simpa only [zero_add] using final_stationary_true_probe hp pN un strict (per z)
      (by omega) roff active mate positive 0 (pos z) fit0
  have neutral (a : ℕ) (a0 : 0 < a) (fit : a + f + z < J * f) (off : ¬ f ∣ a + z) :
      W z (a + f) = W z a := by
    have e := final_large_lag_neutral_contact (v := z) C pitch hχ hχ' rfl real real' hf outer a0
      (by omega) (by omega) (by change a + z + f < J * f; omega) off below units
    rwa [rawZ (a + f) (by omega), rawZ a (by omega), neg_inj] at e
  have J2 := (chart_numbers hχ real hf).2.1
  have big : 2 * f ≤ J * f := Nat.mul_le_mul_right f J2
  have fs := final_unaligned_entrance_fitted_steps spanEq big (by omega : 0 < w) pw z0 gz Lf LD
    u0 fu uz reflect neutral probe
  have wEq := final_unaligned_entrance_first_wrap spanEq J2 (by omega : 0 < w) pw period fs
  have uLarge := Nat.le_of_dvd u0 fu
  have init := (final_unaligned_grade_three_ambient_cuts C.capF hχ real hf (by omega : 0 < w)).2.1
  obtain ⟨m, wm, mw, _, headStop, headS, headP⟩ :=
    final_aligned_collar_post_window (i := w) (c := w) h pN divp two D0 (by omega)
      (by omega) (by omega) (by omega) eqL low ne φ0 φ1 per strict minimum
      (fun k k0 kw => forbid k k0 (by omega)) le_rfl init
  have em : m = w - 1 := by omega
  have fullCut : IsCut F (D + w) := by rwa [show D + w = D + 1 + m by omega]
  refine ⟨P, Zs, C, χ, χ', s, f, τ, ?_⟩
  refine ⟨hχ, hχ', real, real', rfl, hf, outer, df, fu, fD, eqL, row, current, su', top, early, allowed,
    coarse, halfJ, spanEq, Lf, Lc, gz, cL, remL, fs, fullCut, em ▸ headS, em ▸ headP, ?_, ?_, ?_, ?_⟩
  · intro i i0 iz
    exact final_unaligned_entrance_terminal_read C hχ real hf hw pw i0 iz (by omega)
      pN divp two eqL low φ0 φ1 per strict minimum (fun k k0 ki => forbid k k0 (by omega))
  · intro i iz
    exact final_unaligned_entrance_front_reference C pitch hχ hχ' rfl real real' hf outer hw pw
      (by omega) iz below units
  · have r0 : ent h.turn.xM z N = -W z 0 := by simpa only [zero_add, Nat.sub_zero] using rawZ 0 (by omega)
    have rc := rawZ w (by omega)
    rw [wEq, r0, rc, neg_inj]
  · rintro ⟨phase, collar⟩
    have fp := listPeriod_dvd (W z) (final_unaligned_entrance_wrap_reduction spanEq J2 pw period fs phase collar)
    rw [current] at fp
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega : f < D)) fp

end SkewExistenceAyb.CyclicPass
