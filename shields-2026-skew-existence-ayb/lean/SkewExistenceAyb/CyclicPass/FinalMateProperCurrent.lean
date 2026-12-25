/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.CyclicPass.FinalMateUnalignedEntrance

/-! `eq:terminal-weight` at a positive stationary mate with proper current
period. The missing arc and the true first cap cost leave too little
width for either kind of smaller direct chart on that very cap. -/

namespace SkewExistenceAyb.CyclicPass

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Induction
  SkewExistenceAyb.Layers SkewExistenceAyb.Grids SkewExistenceAyb.Coefficient
  SkewExistenceAyb.Shifted
open PowerSeries (coeff constantCoeff)

private theorem twice_of_proper_dvd {K D : ℕ} (div : K ∣ D) (lt : K < D) : 2 * K ≤ D := by
  have gap := Nat.le_of_dvd (show 0 < D - K by omega) (Nat.dvd_sub div (dvd_refl K))
  omega

/-- The strict missing arc places the weight strictly *above* `K` for a
proper current divisor. It also prevents any allowed cap cost before `u`:
if `K` divides such a cost below half the cap, its double is at most
`D-K`, whereas growth and allowedness place its double above `n`. -/
theorem final_proper_current_first_cost {W : ℕ → ℕ → HField} {D K n u z s : ℕ}
    (current : listPeriod (W z) = K) (div : K ∣ D) (proper : K < D)
    (arc : D - n + 1 + Nat.gcd K u < K) (nu : n = u + z) (z0 : 0 < z)
    (growth : ∀ v, 0 < v → v ≤ n → v < periodLCM (fun k => listPeriod (W k)) v)
    (s0 : 0 < s) (su : s ≤ u) (half : 2 * s < D)
    (allowed : periodLCM (fun k => listPeriod (W k)) (n - s) ∣ s) :
    K < n ∧ s = u ∧ z < u ∧
      ∀ t, 0 < t → t < u → ¬ periodLCM (fun k => listPeriod (W k)) (n - t) ∣ t := by
  have twice := twice_of_proper_dvd div proper
  have forbid (t : ℕ) (t0 : 0 < t) (tu : t < u) (tD : 2 * t < D)
      (ok : periodLCM (fun k => listPeriod (W k)) (n - t) ∣ t) : False := by
    have kt := (period_dvd_periodLCM (fun k => listPeriod (W k)) (show z < n - t by omega)).trans ok
    rw [current] at kt
    have gap := Nat.le_of_dvd (show 0 < D - 2 * t by omega)
      (Nat.dvd_sub div (dvd_mul_of_dvd_right kt 2))
    have g := growth (n - t) (by omega) (by omega)
    have le := Nat.le_of_dvd t0 ok
    omega
  have eq : s = u := by by_contra ne; exact forbid s s0 (by omega) half allowed
  subst u
  have zn : n - s = z := by omega
  rw [zn] at allowed
  have gl := growth z z0 (by omega)
  have eu := Nat.le_of_dvd s0 allowed
  exact ⟨by omega, rfl, by omega, fun t t0 ts ok => forbid t t0 ts (by omega) ok⟩

private theorem proper_chart_arithmetic {D K n u z f c J : ℕ}
    (div : K ∣ D) (proper : K < D) (arc : D - n + 1 + Nat.gcd K u < K)
    (nu : n = u + z) (zu : z < u) (zf : z < f) (fu : f ∣ u)
    (spanEq : D = J * f + c) (room : 2 * u + f + c ≤ D) (width : c = 0 ∨ z < c) : False := by
  have two := twice_of_proper_dvd div proper
  have uK : u < K := by omega
  have lt3 : D < 3 * K := by omega
  have eq : D = 2 * K := by
    by_contra ne
    have dv := Nat.dvd_sub div (dvd_mul_left K 2)
    exact (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)) dv
  rcases width with rfl | hc
  · have fd : f ∣ 2 * K := by rw [← eq, spanEq, add_zero]; exact dvd_mul_left f J
    have fg : f ∣ 2 * Nat.gcd K u := by
      rw [← Nat.gcd_mul_left]
      exact Nat.dvd_gcd fd (dvd_mul_of_dvd_right fu 2)
    have le := Nat.le_of_dvd (show 0 < 2 * Nat.gcd K u by
      have k0 : 0 < K := by omega
      have := Nat.gcd_pos_of_pos_left u k0
      omega) fg
    omega
  · omega

/-- Close the proper-current branch on the genuinely attached chart at `D`.
Only the measured earlier-grade reads and their reflection are needed:
there is no transfer across a missing current residue, and `D` is not
replaced by the proper divisor `K`. -/
theorem final_proper_current_attached_chart_exit {F G P Zs : Diagram} {N D K n u z s f : ℕ}
    (C : CapData F G P Zs N D 0) (pitch : PitchStatement) (faithful : FaithfulCompositionStatement)
    {χ χ' : Chart} (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (mark : χ'.ω = χ.ω) (chP : χ.IsChartOf P) (chZ : χ'.IsChartOf (rotate Zs)) (hf : χ.period = f)
    {W : ℕ → ℕ → HField} (current : listPeriod (W z) = K) (div : K ∣ D) (proper : K < D)
    (arc : D - n + 1 + Nat.gcd K u < K) (nu : n = u + z) (z0 : 0 < z) (DN : D ∣ N)
    (eqL : D = periodLCM (fun v => listPeriod (W v)) n)
    (growth : ∀ v, 0 < v → v ≤ n → v < periodLCM (fun k => listPeriod (W k)) v)
    (s0 : 0 < s) (su : s ≤ u) (half : 2 * s < D)
    (allowed : periodLCM (fun k => listPeriod (W k)) (n - s) ∣ s)
    (early : ∀ j, 0 < j → j < s → coeff j (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) = 0)
    (top : coeff s (uS (isConnectedSkew_rotate C.right) * (uS C.left)⁻¹) ≠ 0)
    (below : ∀ a b, a + b < N → ent C.pair.turn.xM a b = 0)
    (units : ∀ k < s, coeff k (wS C.left) = coeff k (wS C.pair.left))
    (read : ∀ v < z, ∀ b, 0 < b → b + v < D → ent C.pair.turn.xM (b + v) (N - b) = -W v b)
    (odd : ∀ v < z, ∀ b, b + v ≤ N → W v b = -W v (N - b - v))
    (positive : ∀ v < z, 0 < listPeriod (W v)) (base : listPeriod (W 0) ∣ f) : False := by
  obtain ⟨_, eq, zu, _⟩ := final_proper_current_first_cost current div proper arc nu z0 growth s0 su half allowed
  subst s
  have uD : u < D := by omega
  have Ls : periodLCM (fun k => listPeriod (W k)) z ∣ u := by
    rwa [show n - u = z by omega] at allowed
  have LD : periodLCM (fun k => listPeriod (W k)) z ∣ D := by rw [eqL]; exact periodLCM_mono _ (by omega)
  have gz (v : ℕ) (v0 : 0 < v) (vz : v ≤ z) := growth v v0 (by omega : v ≤ n)
  obtain ⟨τ, _, cost, coarse⟩ := final_unaligned_cap_coarse_lag C pitch faithful hχ hχ' mark chP chZ hf
    s0 uD early top
  have sp := (chart_numbers hχ chP hf).1
  rw [(cap_input C).1.span_left] at sp
  have fu : f ∣ u := cost ▸ dvd_mul_left f τ
  have room : 2 * u + f + χ.ω.width ≤ D := by
    have e := Nat.mul_le_mul_right f (show 2 * τ + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, ← cost] at e
    omega
  have wc : χ.ω.width < f := (chart_numbers hχ chP hf).2.2.2
  by_cases fd : f ∣ D
  · have w0 : χ.ω.width = 0 := by
      have e := Nat.dvd_sub fd (dvd_mul_left f (span χ.D))
      rw [show D - span χ.D * f = χ.ω.width by omega] at e
      by_contra ne
      exact (Nat.not_dvd_of_pos_of_lt (by omega) wc) e
    have a : span χ.D * f = D := by omega
    have ⟨_, zf⟩ := final_aligned_collar_pitch_bounds C pitch hχ hχ' mark chP chZ hf a DN s0 z0
      early top below units read odd positive gz base Ls LD
    exact proper_chart_arithmetic div proper arc nu zu zf fu sp room (Or.inl w0)
  · obtain ⟨_, _, _, _, _, _, cw, _, _, zg, gc, cf⟩ :=
      final_unaligned_entrance_width C pitch faithful hχ hχ' mark chP chZ hf s0 uD DN fd early top
        below units z0 read odd positive gz base Ls LD
    exact proper_chart_arithmetic div proper arc nu zu (by omega) fu sp room (Or.inr (by omega))

private theorem selected_leading_cycle {B : ℕ → HField} {N : ℕ}
    (large : 1 < listPeriod B) (dN : listPeriod B ∣ N) (bounded : listPeriod B ≤ N)
    (zero : B 0 = 0) (odd : ∀ a ≤ N, B a = -B (N - a)) :
    ∃ C : ZMod (listPeriod B) → HField, ClosingColumn.CapCycle (listPeriod B) 0 0 C ∧ C ≠ 0 ∧
      ∀ a : ℕ, C (a : ZMod (listPeriod B)) = -B a := by
  classical
  let d := listPeriod B
  let _ : NeZero d := ⟨by omega⟩
  let C : ZMod d → HField := fun x => -B x.val
  have eval (a : ℕ) : C (a : ZMod d) = -B a := by
    unfold C
    rw [ZMod.val_natCast]
    have e := periodic_mul (listPeriod_periodic B) (a / d) (a % d)
    rw [Nat.mul_comm (a / d) d, Nat.mod_add_div] at e
    rw [e]
  refine ⟨C, ⟨by omega, ?_, ?_, fun i hi he => by omega⟩, ?_, eval⟩
  · intro x
    rw [Int.cast_zero, zero_sub]
    by_cases e : x = 0
    · simp [e, C, zero]
    · let _ : NeZero x := ⟨e⟩
      have xd := ZMod.val_lt x
      have a := odd x.val (by omega)
      rw [show N - x.val = d - x.val + (N - d) by omega,
        periodic_of_dvd (listPeriod_periodic B) (Nat.dvd_sub dN (dvd_refl d))] at a
      unfold C
      rw [ZMod.val_neg_of_ne_zero, neg_neg, a]
  · intro k per
    apply listPeriod_dvd
    intro a
    have e := per (a : ZMod d)
    rwa [← Nat.cast_add, eval, eval, neg_inj] at e
  · intro eq
    have z (a : ℕ) : B a = 0 := by
      have e := congrFun eq (a : ZMod d)
      rw [eval, Pi.zero_apply, neg_eq_zero] at e
      exact e
    exact (Nat.not_dvd_of_pos_of_lt (by decide) large)
      (listPeriod_dvd B (s := 1) fun a => by rw [z, z])

set_option maxHeartbeats 500000 in
/-- The proper-current stationary branch of `eq:terminal-weight`, at the
original holder and original selected minimum. The attached chart is
produced by the earlier measured leading list on the same cap, using the
smaller-span induction promise. No new minimum or current-list period
at the cost is imposed. -/
theorem final_proper_current_stationary_exit {F G : Diagram}
    {N m p n u r b a D Q : ℕ}
    (h : Coequal F G N) (φ : PowerSeries HField) (F₀ : ℕ → HField)
    (pitch : PitchStatement) (fixed : FixedInnerMarkStatement)
    (faithful : FaithfulCompositionStatement) (smaller : FirstMarkBelow N)
    (Nm : N = m + p) (hp : 0 < p) (pN : p ∣ N)
    (Q0 : 0 < Q) (Qm : Q < m) (pQ : p ∣ Q)
    (rawBelow : VanishesBelow (ent h.xM) N m)
    (firstActive : ent h.xM Q (m - Q) ≠ 0)
    (first : ∀ i < Q, ent h.xM i (m - i) = 0)
    (noWide : ∀ c e, h.Covers Q p c e → e ≤ Q + p)
    (D0 : 0 < D) (DN : D ≤ N) (low : ∀ i < D, uA h.left i = uA h.right i)
    (ne : uA h.left D ≠ uA h.right D)
    (φ0 : constantCoeff φ = 0) (φ1 : coeff 1 φ = 1)
    (below : ∀ i j, i + j < N → ent h.turn.xM i j = 0)
    (strict : ∀ i j, i + j < N → substXY φ (ent h.xM) i j ≠ 0 → p ∣ i ∧ p ∣ j)
    (u0 : 0 < u) (un : u < n)
    (fit : r + u ≤ N) (roff : ¬ p ∣ r) (soff : ¬ p ∣ r + u)
    (active : carrierList (substXY φ (ent h.xM)) N u r ≠ 0)
    (age : carrierList (substXY φ (ent h.xM)) N 0 a ≠ 0) (aoff : ¬ p ∣ a)
    (hzero : F₀ 0 = 0)
    (fitPeriod : ∀ v c, 0 < v → v ≤ n → v + (c + p) ≤ N →
      oppositeList (substXY φ (ent h.turn.xM)) N v (c + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N v c)
    (base : ∀ c < p, ¬ p ∣ c → F₀ c = oppositeList (substXY φ (ent h.turn.xM)) N 0 c)
    (step : ∀ c, c + p ≤ N → ¬ p ∣ c →
      oppositeList (substXY φ (ent h.turn.xM)) N 0 (c + p) =
        oppositeList (substXY φ (ent h.turn.xM)) N 0 c) :
    let X := substXY φ (ent h.xM)
    let W := fittedCompletion (substXY φ (ent h.turn.xM)) N p F₀
    let z := n - u
    MinWeight (carrierList X N) W n p →
    (∀ q, 0 < q → q < p → q ∣ p → ∃ v < q, ¬ listPeriod (W v) ∣ q) →
    (∀ a, W z (a + (N - r)) = W z a) →
    PositiveBox X W N p n u → W z (b + u) ≠ W z b →
    listPeriod (W z) < D → False := by
  dsimp only
  intro minimum source mate positive move proper
  let X := substXY φ (ent h.xM)
  let Y := substXY φ (ent h.turn.xM)
  let W := fittedCompletion Y N p F₀
  let z := n - u
  let K := listPeriod (W z)
  let L := periodLCM (fun v => listPeriod (W v)) n
  have z0 : 0 < z := by dsimp [z]; omega
  have zn : z < n := by dsimp [z]; omega
  have nz : n = u + z := by dsimp [z]; omega
  have per : ∀ v c, W v (c + p) = W v c := fittedCompletion_periodic Y N p F₀
  have pos (v : ℕ) : 0 < listPeriod (W v) := listPeriod_pos _ hp (per v)
  have g := periodLCM_growth (fun v => listPeriod (W v)) pos
    (fun v => listPeriod_dvd _ (per v)) source
  obtain ⟨np, gn, twoL⟩ := final_aligned_entrance_selected_short hp (by omega) per source age aoff minimum
  have growth (v : ℕ) (v0 : 0 < v) (vn : v ≤ n) : v < periodLCM (fun k => listPeriod (W k)) v :=
    g v v0 (vn.trans_lt np)
  have sk := substXY_skew φ (ent h.xM) h.ent_skew
  have gz := growth z z0 zn.le
  have zeroFit := final_independent_zero_fit sk pN per minimum un gz fit roff soff active
  obtain ⟨_, _, _, _, aI⟩ := final_frequency_minimum_arc_bound hp pN un sk strict per minimum
    zeroFit.le roff soff active mate positive move
  have KL : K ∣ L := period_dvd_periodLCM _ zn
  have Kle := Nat.le_of_dvd (show 0 < L by omega) KL
  have lagRows := final_minimum_substituted_lag_rows h φ D0 DN low
  have DI : D ≤ N - r := by
    by_contra e
    exact active (lagRows (N - r) (by omega) _)
  have Dp : D < p := by
    change n < L at gn
    change 2 * L ≤ p at twoL
    change N - n - r + 1 + Nat.gcd K u < K at aI
    omega
  obtain ⟨pv, last⟩ := small_regular_pivot h D0 DN Dp low ne φ0 φ1 strict
  have pivot : ∃ j, D + j ≤ N ∧ X D j ≠ 0 := ⟨N - D, by omega, pv⟩
  obtain ⟨eqL, row, arc⟩ := final_independent_stationary_lag hp pN sk strict per minimum u0 un gz gn
    fit roff soff active mate positive move D0 pivot lagRows
  have nD : n < D := by omega
  have div : K ∣ D := eqL.symm ▸ KL
  have divp : D ∣ p := eqL.symm ▸ actual_periodLCM_dvd W n p (fun v _ => per v)
  have divN := divp.trans pN
  have flat := final_direct_lag_exact_holder_flat h Nm hp pN Q0 Qm pQ D0 divp eqL rawBelow
    firstActive first noWide low ne φ0 φ1 strict minimum
  obtain ⟨P, Zs, C, gauss, comp, amp⟩ := final_large_lag_cap_data h D0 DN Dp low ne φ0 φ1 strict
  have rect := LagMarker.rect_of_subst h (m := D) (r := D) D0 le_rfl le_rfl DN
    low φ0 φ1 (fun i _ hi hiD _ _ => by omega) last
  have rawLast : ∀ j < N - D, ent h.xM D j = 0 := fun j hj => rect.1 D le_rfl j hj
  have transverse : X D (N - D + u) ≠ 0 := by
    simpa [X, carrierList, row, show N - D = r by omega] using active
  obtain ⟨_, s, s0, su, half, allowed, top, early⟩ :=
    final_aligned_entrance_first_cost C D0 Dp pN u0 un nD low φ0 φ1 flat per minimum transverse
      rawLast gauss.ne_zero amp
  have sD : s < D := by omega
  have units := final_large_lag_units C sD.le comp early
  have read (v : ℕ) (vn : v ≤ n) (c : ℕ) (c0 : 0 < c) (cv : c + v < D) :
      ent h.turn.xM (c + v) (N - c) = -W v c :=
    final_aligned_entrance_raw_read h F₀ hp φ0 φ1 flat (by omega) vn below fitPeriod base step
      (by omega) (fun _ => Nat.not_dvd_of_pos_of_lt c0 (by omega))
  have odd (v : ℕ) (vn : v ≤ n) (c : ℕ) (cv : c + v ≤ N) : W v c = -W v (N - c - v) :=
    final_aligned_entrance_reflection F₀ hp pN (substXY_skew φ (ent h.turn.xM) h.turn.ent_skew)
      hzero fitPeriod base step vn cv
  let d := listPeriod (W 0)
  have dD : d ∣ D := eqL.symm ▸ period_dvd_periodLCM _ (by omega : 0 < n)
  have ds : d ∣ s := (period_dvd_periodLCM _ (show 0 < n - s by omega)).trans allowed
  have dle := Nat.le_of_dvd s0 ds
  have hd : 1 < d := by
    obtain ⟨v, hv, bad⟩ := source 1 (by decide) (by omega) (one_dvd p)
    have e : v = 0 := by omega
    subst v
    by_contra h
    exact bad (show d ∣ 1 by rw [show d = 1 by have := pos 0; omega])
  have wz : W 0 0 = 0 := by simp [W, fittedCompletion, hzero]
  obtain ⟨B, cycle, nb, eval⟩ := selected_leading_cycle hd (dD.trans divN) (by omega) wz
    (fun a ha => by simpa using odd 0 (Nat.zero_le n) a (by omega))
  let H : Coequal P (rotate Zs) D := (cap_input C).1
  obtain ⟨lag, notSame, _⟩ := final_cap_input_lag_of_quotient H.left H.right H.span_left H.span_right
    s0 sD early top
  obtain ⟨f, df, f2, fh, _, tpl⟩ := final_large_lag_chart_from_leading C smaller pitch fixed faithful cycle
    nb dD (by omega) sD (fun i hi => (lag.agree i (hi.trans_le dle)).symm) below
    (fun i i0 iD => (by simpa only [Nat.add_zero] using read 0 (Nat.zero_le n) i i0 (by omega) :
      ent h.turn.xM i (N - i) = -W 0 i).trans (eval i).symm) notSame top
  obtain ⟨χ, E, hχ, hχ', real, real', hf, _, _⟩ :=
    port_quotient_of_commonTemplate pitch fixed faithful H.left H.right H.schur f2
      (by rw [H.span_left]; exact fh) tpl
  exact final_proper_current_attached_chart_exit C pitch faithful hχ hχ' rfl real real' hf
    (rfl : listPeriod (W z) = K) div proper arc nz z0 divN eqL growth s0 su half allowed early top below units
    (fun v vz c c0 cv => read v (by omega) c c0 cv) (fun v vz c cv => odd v (by omega) c cv)
    (fun v _ => pos v) df

end SkewExistenceAyb.CyclicPass
