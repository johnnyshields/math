/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedLandingConnectivity

/-! Fitted alternate producers for singular tied safe-grid edges. -/
namespace SkewExistenceAyb.Induction
open Finset

/-- The actual two-multiplier physical equation at complementary distances.
Each of its three exponents is fitted before the identity is used. -/
theorem Guard.tied_distance_equation {X Y : ℕ → ℕ → HField} {m p h r M u v : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (hp : h ∣ p) (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (hu : h ∣ u) (hv : h ∣ v) (up : ¬p ∣ u) (vp : ¬p ∣ v)
    (fit : u+v ≤ m) (room : m+r ≤ M) :
    Guard.layer Y m 0 (m-u) * (X (m-v) (r+v) - X (m-(u+v)) (r+u+v)) +
    Guard.layer Y m 0 (m-v) * (X (m-u) (r+u) - X (m-(u+v)) (r+u+v)) = 0 := by
  have test := G.tied_distance_test hp hr support hu hv up vp fit room
  have eq := G.tied_safe_test_equation pol lower r0 test
  have eu : m+r-(m-u) = r+u := by omega
  have ev : m+r-(m-v) = r+v := by omega
  have ec : m+r-(r+u+v) = m-(u+v) := by omega
  have ed : m+r-(m-(u+v)) = r+u+v := by omega
  simpa only [eu, ev, ec, ed] using eq

/-- The first and shifted squares have the same physical landing.  In the
first, opposite multipliers eliminate that landing; the second retains it. -/
theorem Guard.tied_singular_two_squares {X Y : ℕ → ℕ → HField} {m p t r M k : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p) (hr : ¬t ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (k0 : 0 < k) (offk : ¬p ∣ k*t) (offprev : ¬p ∣ (k-1)*t)
    (fit : t+k*t ≤ m) (room : m+r ≤ M) :
    let C := fun u : ℕ => Guard.layer Y m 0 (m-u)
    let F := fun u : ℕ => X (m-u) (r+u)
    C t * (F (k*t) - F (t+k*t)) + C (k*t) * (F t - F (t+k*t)) = 0 ∧
    C (2*t) * (F ((k-1)*t) - F (t+k*t)) +
      C ((k-1)*t) * (F (2*t) - F (t+k*t)) = 0 := by
  have off1 : ¬p ∣ t := by intro h; have := Nat.le_of_dvd t0 h; omega
  have off2 : ¬p ∣ 2*t := by intro h; have := Nat.le_of_dvd (show 0 < 2*t by omega) h; omega
  have eq1 := G.tied_distance_equation pol lower r0 hp hr support (dvd_refl t)
    (dvd_mul_left t k) off1 offk fit room
  have prev : (k-1)*t+t = k*t := by
    have h := congrArg (fun n : ℕ => n*t) (Nat.sub_add_cancel (show 1 ≤ k by omega))
    simpa only [Nat.add_mul, one_mul] using h
  have equ : 2*t+(k-1)*t = t+k*t := by omega
  have eq2 := G.tied_distance_equation pol lower r0 hp hr support (dvd_mul_left t 2)
    (dvd_mul_left t (k-1)) off2 offprev (by omega : 2*t+(k-1)*t ≤ m) room
  rw [equ] at eq2
  simp only [Nat.add_assoc, equ] at eq1 eq2
  exact ⟨eq1, eq2⟩

/-- The second physical square pays an opposite-multiplier singular landing
when its two earlier endpoints are reachable and its own multiplier sum is
nonzero.  The first square gives only the separate endpoint relation. -/
theorem Guard.tied_opposite_edge_via_shifted_square
    {X Y : ℕ → ℕ → HField} {m p t r M k : ℕ}
    (G : Guard X Y m m 1 p) (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬t ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (k0 : 0 < k) (offk : ¬p ∣ k*t) (offprev : ¬p ∣ (k-1)*t)
    (fit : t+k*t ≤ m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (opposite : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-k*t) = 0)
    (shifted_ne : Guard.layer Y m 0 (m-2*t) +
      Guard.layer Y m 0 (m-(k-1)*t) ≠ 0)
    (previous : TiedSafeReach X Y m r M (m-(k-1)*t)) :
    TiedSafeReach X Y m r M (m-k*t) ∧
      TiedSafeReach X Y m r M (m-(t+k*t)) := by
  have tp : t < p := by omega
  have off1 : ¬p ∣ t := by intro h; have := Nat.le_of_dvd t0 h; omega
  have off2 : ¬p ∣ 2*t := by intro h; have := Nat.le_of_dvd (show 0 < 2*t by omega) h; omega
  have first := G.tied_anchor_reachable hp (dvd_refl t) hr support t0 tp room anchor
  have kstep : t ≤ k*t := by nlinarith
  have double := G.tied_first_double_reachable tp t0 hp hr room (by omega) support anchor
  have prior : (k-1)*t+t = k*t := by
    have h := congrArg (fun n : ℕ => n*t) (Nat.sub_add_cancel (show 1 ≤ k by omega))
    simpa only [Nat.add_mul, one_mul] using h
  have equ : 2*t+(k-1)*t = t+k*t := by omega
  constructor
  · exact G.tied_distance_opposite hp hr support (dvd_refl t) (dvd_mul_left t k)
      off1 offk fit room opposite anchor first
  · have next := G.tied_distance_sum hp hr support (dvd_mul_left t 2) (dvd_mul_left t (k-1))
      off2 offprev (by omega : 2*t+(k-1)*t ≤ m) room shifted_ne double previous
    simpa [equ] using next

/-- When `k*t` is on the old-period lattice, the unsafe leg is avoided.
A fitted square based at the first active probe propagates *back* from the
next safe landing.  The lookahead is an explicit, distinct reachability input. -/
theorem Guard.tied_old_period_edge_from_lookahead
    {X Y : ℕ → ℕ → HField} {m p t r M k : ℕ}
    (G : Guard X Y m m 1 p) (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬t ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (period : p ∣ k*t) (proper : k*t < m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (lookahead : TiedSafeReach X Y m r M (m-(t+(t+k*t)))) :
    TiedSafeReach X Y m r M (m-(t+k*t)) := by
  have tp : t < p := by omega
  have off1 : ¬p ∣ t := by intro h; have := Nat.le_of_dvd t0 h; omega
  have offv : ¬p ∣ t+k*t := by
    intro h
    have d := Nat.dvd_sub h period
    have e : t+k*t-k*t = t := by omega
    exact off1 (e ▸ d)
  have pdiff : p ∣ m-k*t := Nat.dvd_sub G.p_dvd period
  have bound := Nat.le_of_dvd (show 0 < m-k*t by omega) pdiff
  have fit : t+(t+k*t) ≤ m := by omega
  have first := G.tied_anchor_reachable hp (dvd_refl t) hr support t0 tp room anchor
  exact G.tied_distance_back hp hr support (dvd_refl t)
    (dvd_add (dvd_refl t) (dvd_mul_left t k)) off1 offv fit room anchor first lookahead

/-- A complementary reflected probe can pay an old-period singular edge
without lookahead, provided the double-step leading value differs from the
anchor.  Both intermediate sites are produced by fitted physical squares. -/
theorem Guard.tied_period_edge_via_reflected_probe
    {X Y : ℕ → ℕ → HField} {m p t r M K : ℕ}
    (G : Guard X Y m m 1 p) (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬t ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (period : p ∣ K) (K0 : 0 < K) (proper : K < m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (reflected : Guard.layer Y m 0 (m-(K-t)) = -Guard.layer Y m 0 (m-t))
    (separated : Guard.layer Y m 0 (m-2*t) ≠ Guard.layer Y m 0 (m-t)) :
    TiedSafeReach X Y m r M (m-(t+K)) := by
  have tp : t < p := by omega
  have off1 : ¬p ∣ t := by intro h; have := Nat.le_of_dvd t0 h; omega
  have off2 : ¬p ∣ 2*t := by intro h; have := Nat.le_of_dvd (show 0 < 2*t by omega) h; omega
  have pK := Nat.le_of_dvd K0 period
  have offv : ¬p ∣ K-t := by
    intro h
    have d := Nat.dvd_sub period h
    have e : K-(K-t) = t := by omega
    exact off1 (e ▸ d)
  have pdiff : p ∣ m-K := Nat.dvd_sub G.p_dvd period
  have bound := Nat.le_of_dvd (show 0 < m-K by omega) pdiff
  have fitopp : t+(K-t) ≤ m := by omega
  have fitadd : 2*t+(K-t) ≤ m := by omega
  have dv : t ∣ K-t := Nat.dvd_sub (hp.trans period) (dvd_refl t)
  have first := G.tied_anchor_reachable hp (dvd_refl t) hr support t0 tp room anchor
  have double := G.tied_first_double_reachable tp t0 hp hr room (by omega) support anchor
  have rv : TiedSafeReach X Y m r M (m-(K-t)) := by
    apply G.tied_distance_opposite hp hr support (dvd_refl t) dv off1 offv fitopp room
    · rw [reflected, add_neg_cancel]
    · exact anchor
    · exact first
  have nz : Guard.layer Y m 0 (m-2*t) + Guard.layer Y m 0 (m-(K-t)) ≠ 0 := by
    rw [reflected]
    intro eq
    apply separated
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq)
  have out := G.tied_distance_sum hp hr support (dvd_mul_left t 2) dv
    off2 offv fitadd room nz double rv
  have e : 2*t+(K-t) = t+K := by omega
  simpa [e] using out

/-- At a positive fitted old-period multiple, the true leading coefficient
at its reflected probe is the negative of the first actual probe. -/
theorem Profile.tied_reflected_period_probe {X Y : ℕ → ℕ → HField}
    {m p q t d K : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (tp : t < p) (period : p ∣ K) (K0 : 0 < K) (proper : K < m) :
    Guard.layer Y m 0 (m-(K-t)) = -Guard.layer Y m 0 (m-t) := by
  have p0 : 0 < p := by omega
  have pK := Nat.le_of_dvd K0 period
  obtain ⟨L, hL⟩ := period
  have L0 : 0 < L := by
    by_contra h
    have : L = 0 := by omega
    simp [this] at hL
    omega
  have mult : (L-1)*p+p = K := by
    have h := congrArg (fun x : ℕ => x*p) (Nat.sub_add_cancel (show 1 ≤ L by omega))
    simp only [Nat.add_mul, one_mul] at h
    nlinarith [h, hL]
  have e : p-t+(L-1)*p = K-t := by omega
  have shift := P.tied_arbitrary_probe_leading (u := p-t) (k := L-1) (by omega) (by omega)
  have e' : m-(K-t) = m-(p-t)-(L-1)*p := by omega
  rw [e', shift]
  have lift := P.tied_last_period_leading G (x := p-t) (by omega) (by omega)
  have idx : m-p+(p-t) = m-t := by have := G.three; omega
  rw [idx] at lift
  have skew := G.layer_skew (s := 0) (c := p-t) (by have := G.three; omega)
  simp only [Nat.add_zero] at skew
  rw [lift] at skew
  linear_combination skew

/-- A fitted period-edge is paid from the actual profile whenever the
double-step leading value is distinct from the anchor. -/
theorem Guard.tied_period_edge_of_profile
    {X Y : ℕ → ℕ → HField} {m p q t d r M K : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬t ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (period : p ∣ K) (K0 : 0 < K) (proper : K < m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (separated : Guard.layer Y m 0 (m-2*t) ≠ Guard.layer Y m 0 (m-t)) :
    TiedSafeReach X Y m r M (m-(t+K)) :=
  G.tied_period_edge_via_reflected_probe t0 hp tp2 hr support period K0 proper room anchor
    (P.tied_reflected_period_probe G t0 (by omega) period K0 proper) separated

/-- A separated double-step profile gives all safe-grid landings required
by the tied walk, for arbitrary multiples `p/t > 2`. -/
theorem Guard.tied_separated_connectivity {X Y : ℕ → ℕ → HField}
    {m p q t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬t ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (separated : Guard.layer Y m 0 (m-2*t) ≠ Guard.layer Y m 0 (m-t)) :
    ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedSafeReach X Y m r M (m-(t+(i+j)*p)) := by
  intro j j0 jm active i hij
  have p0 : 0 < p := by omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (i+j+1)*p ≤ m := by
    have h := Nat.mul_le_mul_right p (show i+j+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at h
  have pos : 0 < (i+j)*p := Nat.mul_pos (by omega) p0
  have proper : (i+j)*p < m := by nlinarith
  exact G.tied_period_edge_of_profile P t0 hp tp2 hr support
    (dvd_mul_left p (i+j)) pos proper room anchor separated

/-- Under the separated leading profile, all fitted tied probes and active
old sites are paid from the original probe, with no reachability premise. -/
theorem Guard.tied_separated_last_square {X Y : ℕ → ℕ → HField}
    {m p q t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬t ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (separated : Guard.layer Y m 0 (m-2*t) ≠ Guard.layer Y m 0 (m-t))
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p)) :
    ∀ k, k < m/p →
      Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*p) ∧
      (0 < k → X (m-k*p) (k*p) ≠ 0 → X (m-k*p) (r+k*p) = X m r) := by
  have coverage := G.tied_separated_connectivity P t0 hp tp2 hr support room anchor separated
  have tp : t < p := by omega
  have walk := G.tied_probe_walk_of_safe_reach P pol lower r0 hp (dvd_refl t) hr support
    t0 tp room coverage probe
  intro k km
  refine ⟨walk k km, ?_⟩
  intro k0 active
  exact G.tied_last_square_of_safe_reach P pol lower r0 hp (dvd_refl t) hr support
    t0 tp room anchor coverage probe k0 km active

/-- The actual profile reflects any proper leading offset across a fitted
positive old-period multiple. -/
theorem Profile.tied_reflected_period_probe_any {X Y : ℕ → ℕ → HField}
    {m p q t d K u : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (u0 : 0 < u) (up : u < p) (period : p ∣ K) (K0 : 0 < K) (proper : K < m) :
    Guard.layer Y m 0 (m-(K-u)) = -Guard.layer Y m 0 (m-u) := by
  have pK := Nat.le_of_dvd K0 period
  obtain ⟨L, hL⟩ := period
  have L0 : 0 < L := by
    by_contra h
    have : L = 0 := by omega
    simp [this] at hL
    omega
  have mult : (L-1)*p+p = K := by
    have h := congrArg (fun x : ℕ => x*p) (Nat.sub_add_cancel (show 1 ≤ L by omega))
    simp only [Nat.add_mul, one_mul] at h
    nlinarith [h, hL]
  have e : p-u+(L-1)*p = K-u := by omega
  have shift := P.tied_arbitrary_probe_leading (u := p-u) (k := L-1) (by omega) (by omega)
  have e' : m-(K-u) = m-(p-u)-(L-1)*p := by omega
  rw [e', shift]
  have lift := P.tied_last_period_leading G (x := p-u) (by omega) (by omega)
  have idx : m-p+(p-u) = m-u := by have := G.three; omega
  rw [idx] at lift
  have skew := G.layer_skew (s := 0) (c := p-u) (by have := G.three; omega)
  simp only [Nat.add_zero] at skew
  rw [lift] at skew
  linear_combination skew

/-- A fitted first-step addition on a possibly finer leading-support grid. -/
theorem Guard.tied_add_first_on_finer_grid
    {X Y : ℕ → ℕ → HField} {m p h t r M k : ℕ}
    (G : Guard X Y m m 1 p) (tp : t < p) (t0 : 0 < t) (ht : h ∣ t) (hp : t ∣ p)
    (hr : ¬h ∣ r) (room : m+r ≤ M)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (fit : t+k*t ≤ m) (offk : ¬p ∣ k*t)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (sum_ne : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-k*t) ≠ 0)
    (reach : TiedSafeReach X Y m r M (m-k*t)) :
    TiedSafeReach X Y m r M (m-(t+k*t)) := by
  have off : ¬p ∣ t := by
    intro h
    have := Nat.le_of_dvd t0 h
    omega
  have first := G.tied_anchor_reachable (ht.trans hp) ht hr support t0 tp room anchor
  exact G.tied_distance_sum (ht.trans hp) hr support ht (ht.trans (dvd_mul_left t k))
    off offk fit room sum_ne first reach

/-- Any reachable adjacent profile transition pays every fitted period edge.
The two adjacent physical values need not be the first two. -/
theorem Guard.tied_period_edge_of_reachable_transition
    {X Y : ℕ → ℕ → HField} {m p q h t d r M K a : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hp : t ∣ p) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (period : p ∣ K) (K0 : 0 < K) (proper : K < m) (room : m+r ≤ M)
    (a0 : 0 < a) (ap : (a+1)*t < p)
    (transition : Guard.layer Y m 0 (m-(a+1)*t) ≠ Guard.layer Y m 0 (m-a*t))
    (active_a : Guard.layer Y m 0 (m-a*t) ≠ 0)
    (reacha : TiedSafeReach X Y m r M (m-a*t))
    (reachnext : TiedSafeReach X Y m r M (m-(a+1)*t)) :
    TiedSafeReach X Y m r M (m-(t+K)) := by
  have au0 : 0 < a*t := Nat.mul_pos a0 t0
  have aup : a*t < p := by nlinarith
  have next0 : 0 < (a+1)*t := Nat.mul_pos (by omega) t0
  have pK := Nat.le_of_dvd K0 period
  have offa : ¬p ∣ a*t := by intro h; have := Nat.le_of_dvd au0 h; omega
  have offnext : ¬p ∣ (a+1)*t := by intro h; have := Nat.le_of_dvd next0 h; omega
  have offv : ¬p ∣ K-a*t := by
    intro h
    have d := Nat.dvd_sub period h
    have e : K-(K-a*t) = a*t := by omega
    exact offa (e ▸ d)
  have pdiff : p ∣ m-K := Nat.dvd_sub G.p_dvd period
  have bound := Nat.le_of_dvd (show 0 < m-K by omega) pdiff
  have dv : h ∣ K-a*t := Nat.dvd_sub ((ht.trans hp).trans period)
    (ht.trans (dvd_mul_left t a))
  have next_eq : (a+1)*t = a*t+t := by ring
  have fitopp : a*t+(K-a*t) ≤ m := by omega
  have fitadd : (a+1)*t+(K-a*t) ≤ m := by omega
  have reflected := P.tied_reflected_period_probe_any G au0 aup period K0 proper
  have reachv : TiedSafeReach X Y m r M (m-(K-a*t)) := by
    apply G.tied_distance_opposite (ht.trans hp) hr support (ht.trans (dvd_mul_left t a)) dv
      offa offv fitopp room
    · rw [reflected, add_neg_cancel]
    · exact active_a
    · exact reacha
  have nz : Guard.layer Y m 0 (m-(a+1)*t) + Guard.layer Y m 0 (m-(K-a*t)) ≠ 0 := by
    rw [reflected]
    intro eq
    apply transition
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq)
  have out := G.tied_distance_sum (ht.trans hp) hr support (ht.trans (dvd_mul_left t (a+1))) dv
    offnext offv fitadd room nz reachnext reachv
  have e : (a+1)*t+(K-a*t) = t+K := by omega
  simpa [e] using out

/-- The first change in a finite sequence with distinct endpoint values;
all earlier positive entries equal the first. -/
theorem tied_first_profile_change (f : ℕ → HField) {N : ℕ}
    (N3 : 3 ≤ N) (ends : f (N-1) ≠ f 1) :
    ∃ a, 0 < a ∧ a+1 < N ∧ f (a+1) ≠ f a ∧
      ∀ j, 0 < j → j ≤ a → f j = f 1 := by
  have exists_change : ∃ a, 0 < a ∧ a+1 < N ∧ f (a+1) ≠ f a := by
    by_contra no
    have same : ∀ j, 0 < j → j < N → f j = f 1 := by
      intro j
      induction j with
      | zero => omega
      | succ j ih =>
        intro pos lt
        by_cases jz : j = 0
        · simp [jz]
        · have pre : f j = f 1 := ih (by omega) (by omega)
          have step : f (j+1) = f j := by
            by_contra ne
            exact no ⟨j, by omega, by omega, ne⟩
          exact step.trans pre
    exact ends (same (N-1) (by omega) (by omega))
  let a := Nat.find exists_change
  have spec := Nat.find_spec exists_change
  refine ⟨a, spec.1, spec.2.1, spec.2.2, ?_⟩
  intro j j0 ja
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases jz : j = 0
    · simp [jz]
    · have pre : f j = f 1 := ih (by omega) (by omega)
      have step : f (j+1) = f j := by
        by_contra ne
        have notmin := Nat.find_min exists_change (show j < a by omega)
        exact notmin ⟨by omega, by omega, ne⟩
      exact step.trans pre

/-- A first profile transition gives a reachable pair of adjacent proper
sites, using only previously fitted two-multiplier additions. -/
theorem Guard.tied_reachable_first_transition
    {X Y : ℕ → ℕ → HField} {m p h t r M a : ℕ}
    (G : Guard X Y m m 1 p) (t0 : 0 < t) (ht : h ∣ t) (hp : t ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (a0 : 0 < a) (ap : (a+1)*t < p)
    (flat : ∀ j, 0 < j → j ≤ a →
      Guard.layer Y m 0 (m-j*t) = Guard.layer Y m 0 (m-t)) :
    TiedSafeReach X Y m r M (m-a*t) ∧ TiedSafeReach X Y m r M (m-(a+1)*t) := by
  have tp : t < p := by nlinarith
  have pm : p ≤ m := by have := G.three; omega
  have reach : ∀ j, 0 < j → j ≤ a+1 → TiedSafeReach X Y m r M (m-j*t) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro _ bound
      by_cases jz : j = 0
      · simpa [jz] using G.tied_anchor_reachable (ht.trans hp) ht hr support t0 tp room anchor
      · have j0 : 0 < j := by omega
        have ja : j ≤ a := by omega
        have reachj := ih j0 (by omega)
        have jpos : 0 < j*t := Nat.mul_pos j0 t0
        have jlt : j*t < p := by nlinarith
        have off : ¬p ∣ j*t := by intro h; have := Nat.le_of_dvd jpos h; omega
        have fit : t+j*t ≤ m := by nlinarith
        have nz : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-j*t) ≠ 0 := by
          rw [flat j j0 ja]
          intro z
          have z' : (2 : HField) * Guard.layer Y m 0 (m-t) = 0 := by linear_combination z
          exact anchor ((mul_eq_zero.mp z').resolve_left two_ne_zero)
        have out := G.tied_add_first_on_finer_grid tp t0 ht hp hr room support fit off anchor nz reachj
        have e : t+j*t = (j+1)*t := by ring
        simpa [e] using out
  exact ⟨reach a a0 (by omega), reach (a+1) (by omega) (by omega)⟩

/-- The actual skew periodic profile forces a first reachable adjacent
transition, which in turn supplies every fitted period-edge landing. -/
theorem Guard.tied_period_edge_from_first_change
    {X Y : ℕ → ℕ → HField} {m p q h t d r M K : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hp : t ∣ p) (tp2 : 2*t < p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (period : p ∣ K) (K0 : 0 < K) (proper : K < m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    TiedSafeReach X Y m r M (m-(t+K)) := by
  let N := p/t
  have tN : t*N = p := Nat.mul_div_cancel' hp
  have N3 : 3 ≤ N := by nlinarith
  have p0 : 0 < p := by omega
  have pm : p < m := by have := G.three; omega
  have tp : t < p := by omega
  let C : ℕ → HField := fun j => Guard.layer Y m 0 (m-j*t)
  have endIndex : (N-1)*t = p-t := by
    have h := congrArg (fun j : ℕ => j*t) (Nat.sub_add_cancel (show 1 ≤ N by omega))
    simp only [Nat.add_mul, one_mul] at h
    have h2 : (N-1)*t+t = p := by nlinarith [h, tN]
    omega
  have reflection := P.tied_reflected_period_probe_any G t0 tp (K := p) (dvd_refl p) p0 pm
  have endvalue : C (N-1) = -C 1 := by
    simpa only [C, endIndex, one_mul] using reflection
  have ends : C (N-1) ≠ C 1 := by
    intro equal
    have z : (2 : HField) * C 1 = 0 := by linear_combination endvalue - equal
    apply anchor
    simpa only [C, one_mul] using (mul_eq_zero.mp z).resolve_left two_ne_zero
  obtain ⟨a, a0, aN, change, flat⟩ := tied_first_profile_change C N3 ends
  have ap : (a+1)*t < p := by nlinarith [tN]
  have flata : ∀ j, 0 < j → j ≤ a →
      Guard.layer Y m 0 (m-j*t) = Guard.layer Y m 0 (m-t) := by
    intro j j0 ja
    simpa only [C, one_mul] using flat j j0 ja
  obtain ⟨reacha, reachnext⟩ :=
    G.tied_reachable_first_transition t0 ht hp hr support room anchor a0 ap flata
  have active_a : Guard.layer Y m 0 (m-a*t) ≠ 0 := by
    rw [flata a a0 (by omega)]
    exact anchor
  have transition : Guard.layer Y m 0 (m-(a+1)*t) ≠ Guard.layer Y m 0 (m-a*t) := by
    simpa only [C] using change
  exact G.tied_period_edge_of_reachable_transition P t0 ht hp hr support period K0 proper
    room a0 ap transition active_a reacha reachnext

/-- A nonzero first profile value rules out periods `t` and `2t`:
the first contradicts the blank, the second contradicts skewness. -/
theorem Profile.tied_anchor_twice_lt {X Y : ℕ → ℕ → HField}
    {m p q t d : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (hp : t ∣ p)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) : 2*t < p := by
  by_contra h
  have ple : p ≤ 2*t := by omega
  obtain ⟨z, hz⟩ := hp
  have z0 : 0 < z := by
    by_contra hz0
    have : z = 0 := by omega
    simp [this] at hz
    have := G.room
    omega
  have zle : z ≤ 2 := by nlinarith
  interval_cases z
  · have pt : p = t := by simpa using hz
    have mt : t < m := by have := G.three; omega
    have diag : Guard.layer Y m 0 (m-t) = W (m-t : ℕ) := by
      unfold Guard.layer
      rw [ite_eq_left (by omega), Nat.add_zero, P.diag (m-t) (by omega) (by omega)]
    have periodic := P.per ((m-t : ℕ) : ℤ)
    have e : ((m-t : ℕ) : ℤ) + (p : ℤ) = (m : ℤ) := by
      rw [Nat.cast_sub (by omega)]
      omega
    rw [e, P.blank (m : ℤ) le_rfl le_rfl] at periodic
    apply anchor
    rw [diag, ← periodic]
  · have pt : p = 2*t := by nlinarith [hz]
    have lift := P.tied_last_period_leading G (x := t) t0 (by omega)
    have idx : m-p+t = m-t := by have := G.three; omega
    rw [idx] at lift
    have skew := G.layer_skew (s := 0) (c := t) (by have := G.three; omega)
    simp only [Nat.add_zero] at skew
    rw [lift] at skew
    have z : (2 : HField) * Guard.layer Y m 0 (m-t) = 0 := by linear_combination skew
    exact anchor ((mul_eq_zero.mp z).resolve_left two_ne_zero)

/-- Uniform safe-grid coverage on the actual leading support, with no
separation or reachability assumption. -/
theorem Guard.tied_uniform_connectivity
    {X Y : ℕ → ℕ → HField} {m p q h t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hp : t ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedSafeReach X Y m r M (m-(t+(i+j)*p)) := by
  intro j j0 jm active i hij
  have tp2 := P.tied_anchor_twice_lt G t0 hp anchor
  have p0 : 0 < p := by omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (i+j+1)*p ≤ m := by
    have h := Nat.mul_le_mul_right p (show i+j+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at h
  have pos : 0 < (i+j)*p := Nat.mul_pos (by omega) p0
  have proper : (i+j)*p < m := by nlinarith
  exact G.tied_period_edge_from_first_change P t0 ht hp tp2 hr support
    (dvd_mul_left p (i+j)) pos proper room anchor

/-- The symbolic no-positive-history tied last square, under the displayed
guard, grid, gap, physical box, profile and original probe hypotheses. -/
theorem Guard.tied_uniform_last_square
    {X Y : ℕ → ℕ → HField} {m p q h t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (ht : h ∣ t) (hp : t ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p)) :
    ∀ k, k < m/p →
      Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*p) ∧
      (0 < k → X (m-k*p) (k*p) ≠ 0 → X (m-k*p) (r+k*p) = X m r) := by
  have coverage := G.tied_uniform_connectivity P t0 ht hp hr support room anchor
  have tp2 := P.tied_anchor_twice_lt G t0 hp anchor
  have tp : t < p := by omega
  have walk := G.tied_probe_walk_of_safe_reach P pol lower r0 (ht.trans hp) ht hr support
    t0 tp room coverage probe
  intro k km
  refine ⟨walk k km, ?_⟩
  intro k0 active
  exact G.tied_last_square_of_safe_reach P pol lower r0 (ht.trans hp) ht hr support
    t0 tp room anchor coverage probe k0 km active

end SkewExistenceAyb.Induction
