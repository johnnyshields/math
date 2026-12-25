/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedSafeLanding

/-! Fitted physical edges for safe-grid connectivity at a tie. -/
namespace SkewExistenceAyb.Induction
open Finset

/-- A fitted square at complementary distances `u,v`.  Grid divisibility
supplies the third private leg; the old legs are genuinely safe. -/
theorem Guard.tied_distance_test {X Y : ℕ → ℕ → HField} {m p h r M u v : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (hu : h ∣ u) (hv : h ∣ v) (up : ¬p ∣ u) (vp : ¬p ∣ v)
    (fit : u+v ≤ m) (room : m+r ≤ M) :
    TiedSafeTest X Y m r M (m-u) (m-v) (r+u+v) := by
  have off (z : ℕ) (zm : z ≤ m) (nz : ¬p ∣ z) : ¬p ∣ m-z := by
    intro d
    have e := Nat.dvd_sub G.p_dvd d
    rw [Nat.sub_sub_self zm] at e
    exact nz e
  have third : ¬h ∣ r+u+v := by
    intro d
    have huv : h ∣ u+v := dvd_add hu hv
    have e := Nat.dvd_sub d huv
    have he : r+u+v-(u+v) = r := by omega
    exact hr (he ▸ e)
  have olda : X (m-u) (m-(m-u)) = 0 :=
    G.tied_old_off_grid (dvd_refl p) (off u (by omega) up)
  have oldb : X (m-v) (m-(m-v)) = 0 :=
    G.tied_old_off_grid (dvd_refl p) (off v (by omega) vp)
  refine ⟨by omega, by omega, by omega, by omega, by omega, olda, oldb,
    G.tied_old_off_grid hp third, tied_layer_off_grid support third⟩

/-- Two fitted retained nonzero multipliers with nonzero sum carry two
reachable endpoints to their actual common landing. -/
theorem Guard.tied_distance_sum {X Y : ℕ → ℕ → HField} {m p h r M u v : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (hu : h ∣ u) (hv : h ∣ v) (up : ¬p ∣ u) (vp : ¬p ∣ v)
    (fit : u+v ≤ m) (room : m+r ≤ M)
    (nz : Guard.layer Y m 0 (m-u) + Guard.layer Y m 0 (m-v) ≠ 0)
    (reachu : TiedSafeReach X Y m r M (m-u))
    (reachv : TiedSafeReach X Y m r M (m-v)) :
    TiedSafeReach X Y m r M (m-(u+v)) := by
  have T := G.tied_distance_test hp hr support hu hv up vp fit room
  have reach := TiedSafeReach.landing T nz reachu reachv
  simpa [show m+r-(r+u+v) = m-(u+v) by omega] using reach

/-- Opposite nonzero leading multipliers give an endpoint edge, not a
landing edge. -/
theorem Guard.tied_distance_opposite {X Y : ℕ → ℕ → HField} {m p h r M u v : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (hu : h ∣ u) (hv : h ∣ v) (up : ¬p ∣ u) (vp : ¬p ∣ v)
    (fit : u+v ≤ m) (room : m+r ≤ M)
    (op : Guard.layer Y m 0 (m-u) + Guard.layer Y m 0 (m-v) = 0)
    (nz : Guard.layer Y m 0 (m-u) ≠ 0)
    (reachu : TiedSafeReach X Y m r M (m-u)) :
    TiedSafeReach X Y m r M (m-v) :=
  TiedSafeReach.opposite_left (G.tied_distance_test hp hr support hu hv up vp fit room) op nz reachu

/-- A nonzero leading endpoint and a reached landing propagate backwards
to the other endpoint. -/
theorem Guard.tied_distance_back {X Y : ℕ → ℕ → HField} {m p h r M u v : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (hu : h ∣ u) (hv : h ∣ v) (up : ¬p ∣ u) (vp : ¬p ∣ v)
    (fit : u+v ≤ m) (room : m+r ≤ M)
    (nz : Guard.layer Y m 0 (m-u) ≠ 0)
    (reachu : TiedSafeReach X Y m r M (m-u))
    (reachsum : TiedSafeReach X Y m r M (m-(u+v))) :
    TiedSafeReach X Y m r M (m-v) := by
  have T := G.tied_distance_test hp hr support hu hv up vp fit room
  apply TiedSafeReach.right T nz reachu
  simpa [show m+r-(r+u+v) = m-(u+v) by omega] using reachsum

/-- A reached zero-multiplier endpoint is transported through a nonzero
multiplier to the fitted landing. -/
theorem Guard.tied_distance_zero_add {X Y : ℕ → ℕ → HField} {m p h r M u v : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (hu : h ∣ u) (hv : h ∣ v) (up : ¬p ∣ u) (vp : ¬p ∣ v)
    (fit : u+v ≤ m) (room : m+r ≤ M)
    (zero : Guard.layer Y m 0 (m-u) = 0) (nz : Guard.layer Y m 0 (m-v) ≠ 0)
    (reachu : TiedSafeReach X Y m r M (m-u)) :
    TiedSafeReach X Y m r M (m-(u+v)) := by
  have T := G.tied_distance_test hp hr support hu hv up vp fit room
  have reach := TiedSafeReach.zero_right T zero nz reachu
  simpa [show m+r-(r+u+v) = m-(u+v) by omega] using reach

/-- The first two-nonzero-multiplier square reaches the double leading step
for every fitted tied profile, not only the four-phase family. -/
theorem Guard.tied_first_double_reachable {X Y : ℕ → ℕ → HField} {m p t r M : ℕ}
    (G : Guard X Y m m 1 p) (tp : t < p) (t0 : 0 < t) (hp : t ∣ p)
    (hr : ¬t ∣ r) (room : m+r ≤ M) (fit : 2*t ≤ m)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    TiedSafeReach X Y m r M (m-2*t) := by
  have off : ¬p ∣ t := by
    intro h
    have := Nat.le_of_dvd t0 h
    omega
  have first := G.tied_anchor_reachable hp (dvd_refl t) hr support t0 tp room anchor
  have nz : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-t) ≠ 0 := by
    intro z
    have z' : (2 : HField) * Guard.layer Y m 0 (m-t) = 0 := by linear_combination z
    exact anchor ((mul_eq_zero.mp z').resolve_left two_ne_zero)
  have out := G.tied_distance_sum hp hr support (dvd_refl t) (dvd_refl t)
    off off (by omega) room nz first first
  simpa [show t+t = 2*t by omega] using out

/-- A fitted addition of the first active leading step.  If the displayed
sum vanishes, the same square gives only the opposite-endpoint relation;
another fitted producer is then required for the landing. -/
theorem Guard.tied_add_first_reachable {X Y : ℕ → ℕ → HField} {m p t r M k : ℕ}
    (G : Guard X Y m m 1 p) (tp : t < p) (t0 : 0 < t) (hp : t ∣ p)
    (hr : ¬t ∣ r) (room : m+r ≤ M)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (fit : t+k*t ≤ m) (offk : ¬p ∣ k*t)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (sum_ne : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-k*t) ≠ 0)
    (reach : TiedSafeReach X Y m r M (m-k*t)) :
    TiedSafeReach X Y m r M (m-(t+k*t)) := by
  have off : ¬p ∣ t := by
    intro h
    have := Nat.le_of_dvd t0 h
    omega
  have first := G.tied_anchor_reachable hp (dvd_refl t) hr support t0 tp room anchor
  exact G.tied_distance_sum hp hr support (dvd_refl t) (dvd_mul_left t k)
    off offk fit room sum_ne first reach

/-- A coefficient index off the four-phase lattice remains off after
scaling by a positive physical step. -/
theorem tied_four_mul_off {t s : ℕ} (t0 : 0 < t) (off : ¬4 ∣ s) :
    ¬4*t ∣ s*t := by
  intro hd
  obtain ⟨a, ha⟩ := hd
  apply off
  refine ⟨a, ?_⟩
  nlinarith

/-- Uniform safe-grid connectivity when the old period is four leading-grid
steps and the actual leading profile has the natural odd four-phase pattern.
All additions and opposite-endpoint moves have explicit fitted physical tests. -/
theorem Guard.tied_four_phase_connectivity {X Y : ℕ → ℕ → HField}
    {m t r M : ℕ} (G : Guard X Y m m 1 (4*t))
    (t0 : 0 < t) (hr : ¬t ∣ r) (room : m+r ≤ M)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (mid : Guard.layer Y m 0 (m-2*t) = 0)
    (reflected : ∀ n, (4*n+3)*t < m →
      Guard.layer Y m 0 (m-(4*n+3)*t) = -Guard.layer Y m 0 (m-t)) :
    ∀ k, k < m/(4*t) → TiedSafeReach X Y m r M (m-(t+k*(4*t))) := by
  have hp : t ∣ 4*t := by exact dvd_mul_left t 4
  have tp : t < 4*t := by omega
  have first := G.tied_anchor_reachable hp (dvd_refl t) hr support t0 tp room anchor
  have p0 : 0 < 4*t := by omega
  have pN : (4*t)*(m/(4*t)) = m := Nat.mul_div_cancel' G.p_dvd
  have three : 12*t ≤ m := by nlinarith [G.three]
  have off1 : ¬4*t ∣ t := by
    have h := tied_four_mul_off t0 (s := 1) (by norm_num)
    simpa using h
  have off2 : ¬4*t ∣ 2*t := tied_four_mul_off t0 (s := 2) (by norm_num)
  have off3 : ¬4*t ∣ 3*t := tied_four_mul_off t0 (s := 3) (by norm_num)
  have neg3 : Guard.layer Y m 0 (m-3*t) = -Guard.layer Y m 0 (m-t) := by
    simpa using reflected 0 (by nlinarith)
  have r3 : TiedSafeReach X Y m r M (m-3*t) := by
    apply G.tied_distance_opposite hp hr support (dvd_refl t) (dvd_mul_left t 3)
      off1 off3 (by nlinarith) room
    · rw [neg3, add_neg_cancel]
    · exact anchor
    · exact first
  have r2 : TiedSafeReach X Y m r M (m-2*t) := by
    apply G.tied_distance_back hp hr support (dvd_refl t) (dvd_mul_left t 2)
      off1 off2 (by nlinarith) room anchor first
    simpa [show t+2*t = 3*t by omega] using r3
  intro k km
  by_cases kz : k = 0
  · simpa [kz] using first
  have kpos : 0 < k := by omega
  let n := k-1
  have kn : k = n+1 := by dsimp [n]; omega
  have mult : (k+1)*(4*t) ≤ m := by
    have q := Nat.mul_le_mul_right (4*t) (show k+1 ≤ m/(4*t) by omega)
    rwa [mul_comm (m/(4*t)) (4*t), pN] at q
  have vfit : (4*n+3)*t < m := by nlinarith [kn]
  have fitopp : t+(4*n+3)*t ≤ m := by nlinarith [kn]
  have fitadd : 2*t+(4*n+3)*t ≤ m := by nlinarith [kn]
  have offv4 : ¬4 ∣ 4*n+3 := by
    rintro ⟨z, hz⟩
    omega
  have offv : ¬4*t ∣ (4*n+3)*t := tied_four_mul_off t0 offv4
  have negv := reflected n vfit
  have rv : TiedSafeReach X Y m r M (m-(4*n+3)*t) := by
    apply G.tied_distance_opposite hp hr support (dvd_refl t) (dvd_mul_left t (4*n+3))
      off1 offv fitopp room
    · rw [negv, add_neg_cancel]
    · exact anchor
    · exact first
  have nzv : Guard.layer Y m 0 (m-(4*n+3)*t) ≠ 0 := by
    rw [negv]
    exact neg_ne_zero.mpr anchor
  have out := G.tied_distance_zero_add hp hr support (dvd_mul_left t 2)
    (dvd_mul_left t (4*n+3)) off2 offv fitadd room mid nzv r2
  have e : 2*t+(4*n+3)*t = t+k*(4*t) := by nlinarith [kn]
  simpa [e] using out

/-- The actual periodic leading layer repeats across fitted multiples of the
old period, starting from any positive proper offset. -/
theorem Profile.tied_arbitrary_probe_leading {Y : ℕ → ℕ → HField}
    {m p q t d u k : ℕ} {W : ℤ → HField}
    (P : Profile Y m m p q t d W) (u0 : 0 < u) (fit : u+k*p < m) :
    Guard.layer Y m 0 (m-u-k*p) = Guard.layer Y m 0 (m-u) := by
  have diag (j : ℕ) (j0 : 0 < j) (jm : j < m) : Guard.layer Y m 0 j = W j := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, P.diag j j0 jm]
  rw [diag _ (by omega) (by omega), diag _ (by omega) (by omega)]
  have h := P.per.int_mul (-(k : ℤ)) ((m-u : ℕ) : ℤ)
  have e : ((m-u-k*p : ℕ) : ℤ) = (m : ℤ)-u-k*p := by
    rw [Nat.cast_sub (show k*p ≤ m-u by omega), Nat.cast_sub (show u ≤ m by omega)]
    push_cast
    rfl
  rw [e, Nat.cast_sub (show u ≤ m by omega)]
  rw [Nat.cast_sub (show u ≤ m by omega)] at h
  push_cast at h ⊢
  convert h using 1
  all_goals (congr 1; ring)

/-- Every leading coefficient in the first period agrees with its actual
fitted lift in the last period. -/
theorem Profile.tied_last_period_leading {X Y : ℕ → ℕ → HField}
    {m p q t d x : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (x0 : 0 < x) (xp : x < p) :
    Guard.layer Y m 0 x = Guard.layer Y m 0 (m-p+x) := by
  have p0 : 0 < p := by have := G.room; omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have N3 : 3 ≤ m/p := (Nat.le_div_iff_mul_le p0).2 G.three
  have xm : x < m := by have := G.three; omega
  have last0 : 0 < m-p+x := by have := G.three; omega
  have lastm : m-p+x < m := by have := G.three; omega
  have diag (j : ℕ) (j0 : 0 < j) (jm : j < m) : Guard.layer Y m 0 j = W j := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, P.diag j j0 jm]
  rw [diag x x0 xm, diag _ last0 lastm]
  have h := P.per.int_mul (((m/p)-1 : ℕ) : ℤ) (x : ℤ)
  have e : (x : ℤ) + (((m/p)-1 : ℕ) : ℤ)*(p : ℤ) = ((m-p+x : ℕ) : ℤ) := by
    rw [Nat.cast_sub (show 1 ≤ m/p by omega)]
    rw [Nat.cast_add, Nat.cast_sub (show p ≤ m by have := G.three; omega)]
    push_cast
    nlinarith [pN]
  simp only [Int.cast_natCast] at h
  rw [e] at h
  exact h.symm

/-- The reflected and midpoint values of the four-phase leading profile are
forced by its actual period and skewness. -/
theorem Profile.tied_four_phase_values {X Y : ℕ → ℕ → HField}
    {m t q d : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 (4*t)) (P : Profile Y m m (4*t) q t d W)
    (t0 : 0 < t) :
    Guard.layer Y m 0 (m-2*t) = 0 ∧
    (∀ n, (4*n+3)*t < m →
      Guard.layer Y m 0 (m-(4*n+3)*t) = -Guard.layer Y m 0 (m-t)) := by
  have three : 12*t ≤ m := by nlinarith [G.three]
  have e2 : Guard.layer Y m 0 (2*t) = Guard.layer Y m 0 (m-2*t) := by
    have h := P.tied_last_period_leading G (x := 2*t) (by omega) (by omega)
    convert h using 1
    all_goals (congr 1; omega)
  have e3 : Guard.layer Y m 0 (3*t) = Guard.layer Y m 0 (m-t) := by
    have h := P.tied_last_period_leading G (x := 3*t) (by omega) (by omega)
    convert h using 1
    all_goals (congr 1; omega)
  have skew2 := G.layer_skew (s := 0) (c := 2*t) (by omega)
  have mid : Guard.layer Y m 0 (m-2*t) = 0 := by
    simp only [Nat.add_zero] at skew2
    rw [e2] at skew2
    have h : (2 : HField) * Guard.layer Y m 0 (m-2*t) = 0 := by linear_combination skew2
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  refine ⟨mid, ?_⟩
  intro n fit
  have shift := P.tied_arbitrary_probe_leading (u := 3*t) (k := n) (by omega) (by nlinarith)
  have e : m-(4*n+3)*t = m-3*t-n*(4*t) := by
    have h : (4*n+3)*t = 3*t+n*(4*t) := by ring
    omega
  rw [e, shift]
  have skew3 := G.layer_skew (s := 0) (c := 3*t) (by omega)
  simp only [Nat.add_zero] at skew3
  rw [e3] at skew3
  linear_combination skew3

/-- Uniform four-step connectivity from the actual periodic, skew profile;
no additional phase-shape hypothesis is needed. -/
theorem Guard.tied_four_phase_connectivity_of_profile {X Y : ℕ → ℕ → HField}
    {m t q d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 (4*t)) (P : Profile Y m m (4*t) q t d W)
    (t0 : 0 < t) (hr : ¬t ∣ r) (room : m+r ≤ M)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    ∀ k, k < m/(4*t) → TiedSafeReach X Y m r M (m-(t+k*(4*t))) := by
  obtain ⟨mid, reflected⟩ := P.tied_four_phase_values G t0
  exact G.tied_four_phase_connectivity t0 hr room support anchor mid reflected

/-- The complete tied leading walk and last square for the natural family
`p = 4t`, from the actual leading support and original probe alone. -/
theorem Guard.tied_four_phase_last_square {X Y : ℕ → ℕ → HField}
    {m t q d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 (4*t)) (P : Profile Y m m (4*t) q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (hr : ¬t ∣ r) (room : m+r ≤ M)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → t ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-4*t)) :
    ∀ k, k < m/(4*t) →
      Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*(4*t)) ∧
      (0 < k → X (m-k*(4*t)) (k*(4*t)) ≠ 0 →
        X (m-k*(4*t)) (r+k*(4*t)) = X m r) := by
  have all := G.tied_four_phase_connectivity_of_profile P t0 hr room support anchor
  have coverage : ∀ j, 0 < j → j < m/(4*t) → X (m-j*(4*t)) (j*(4*t)) ≠ 0 →
      ∀ i, i+j < m/(4*t) →
        TiedSafeReach X Y m r M (m-(t+(i+j)*(4*t))) := by
    intro j _ _ _ i hij
    exact all (i+j) hij
  have hp : t ∣ 4*t := dvd_mul_left t 4
  have tp : t < 4*t := by omega
  have walk := G.tied_probe_walk_of_safe_reach P pol lower r0 hp (dvd_refl t) hr support
    t0 tp room coverage probe
  intro k km
  refine ⟨walk k km, ?_⟩
  intro k0 active
  exact G.tied_last_square_of_safe_reach P pol lower r0 hp (dvd_refl t) hr support
    t0 tp room anchor coverage probe k0 km active

end SkewExistenceAyb.Induction
