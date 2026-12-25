/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedCyclicWrap

/-! The genuine first positive X-pulse and the tied middle-history terms. -/
namespace SkewExistenceAyb.Induction
open Finset

/-- The first positive nonzero physical `X` slice at age `R` in the box.
This says nothing about higher positive slices. -/
structure TiedFirstXPulse (X : ℕ → ℕ → HField) (m M R : ℕ) : Prop where
  positive : 0 < R
  before : ∀ u, 0 < u → u < R → ∀ i ≤ M, ∀ j ≤ M, i+j = m+u → X i j = 0
  present : ∃ i ≤ M, ∃ j ≤ M, i+j = m+R ∧ X i j ≠ 0

/-- For targets no later than the first pulse, the actual first-pulse
hypothesis does give the X-grade gap in the physical box. -/
theorem TiedFirstXPulse.gap_to_first {X : ℕ → ℕ → HField} {m M R s : ℕ}
    (P : TiedFirstXPulse X m M R) (sR : s ≤ R) :
    ∀ i ≤ M, ∀ j ≤ M, m < i+j → i+j < m+s → X i j = 0 := by
  intro i iM j jM low high
  apply P.before (i+j-m) (by omega) (by omega) i iM j jM
  omega

/-- Under the actual nonzero first pulse, the old global X-gap through
a fitted target is equivalent to the target not exceeding the first pulse. -/
theorem TiedFirstXPulse.target_gap_iff {X : ℕ → ℕ → HField} {m M R s : ℕ}
    (P : TiedFirstXPulse X m M R) (box : m+s ≤ M) :
    (∀ i j, m < i+j → i+j < m+s → X i j = 0) ↔ s ≤ R := by
  constructor
  · intro gap
    by_contra ns
    obtain ⟨i, iM, j, jM, total, nonzero⟩ := P.present
    exact nonzero (gap i j (by rw [total]; have := P.positive; omega) (by rw [total]; omega))
  · intro sR i j low high
    exact P.gap_to_first sR i (by omega) j (by omega) low high

/-- A half of the polarized coefficient, with the exact intermediate
X-grade/Y-age products retained.  Nothing below the target is silently
assigned zero. -/
theorem Guard.tied_half_exact_history {X Y : ℕ → ℕ → HField} {m p s a b c : ℕ}
    (G : Guard X Y m m 1 p) (s0 : 0 < s) (sum : a+b+c = m+m+s) :
    (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e)) =
      (X (m-b) b - X a (m-a)) * Guard.layer Y m s c +
      (∑ u ∈ range (s-1),
        (X (m+(u+1)-b) b - X a (m+(u+1)-a)) * Guard.layer Y m (s-(u+1)) c) +
      (X (m+s-b) b - X a (m+s-a)) * Guard.layer Y m 0 c := by
  rw [G.half_all sum, show s+1 = (1+(s-1))+1 by omega, sum_range_succ,
    sum_range_add]
  simp only [sum_range_one, Nat.add_zero, Nat.sub_zero, Nat.add_comm 1,
    show s-1+1 = s by omega, Nat.sub_self]

/-- The positive earlier Y ages used by the first-pulse calculation are
truly absent on all physical slices through `eta`. -/
structure TiedEarlierYZero (Y : ℕ → ℕ → HField) (m M eta s : ℕ) : Prop where
  before : ∀ v, 0 < v → v < s → v ≤ eta → ∀ i ≤ M, ∀ j ≤ M, i+j = m+v → Y i j = 0

/-- Before the first failure, two-index `h`-support and `eta<h` force the
short positive Y band to vanish on the physical box. -/
theorem TiedEarlierYZero.of_grid {Y : ℕ → ℕ → HField} {m M eta s h : ℕ}
    (hm : h ∣ m) (short : eta < h)
    (grid : ∀ v, 0 < v → v < s → v ≤ eta → ∀ i ≤ M, ∀ j ≤ M,
      i+j = m+v → Y i j ≠ 0 → h ∣ i ∧ h ∣ j) :
    TiedEarlierYZero Y m M eta s := by
  refine ⟨?_⟩
  intro v v0 vs ve i iM j jM sum
  by_contra ne
  obtain ⟨hi, hj⟩ := grid v v0 vs ve i iM j jM sum ne
  have hd : h ∣ m+v := by rw [← sum]; exact dvd_add hi hj
  have hv : h ∣ v := by
    have sub := Nat.dvd_sub hd hm
    simpa using sub
  have bound := Nat.le_of_dvd v0 hv
  omega

/-- The exact middle sum vanishes by the *disjoint* first-X-pulse and
short-earlier-Y-zero ranges.  In particular, X may be nonzero above its first
pulse and below the target age. -/
theorem Guard.tied_middle_history_vanishes {X Y : ℕ → ℕ → HField}
    {m p M R eta s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M) :
    (∑ u ∈ range (s-1),
      (X (m+(u+1)-b) b - X a (m+(u+1)-a)) * Guard.layer Y m (s-(u+1)) c) = 0 := by
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  refine sum_eq_zero fun u hu => ?_
  rw [mem_range] at hu
  by_cases low : u+1 < R
  · have z1 : X (m+(u+1)-b) b = 0 := by
      rcases le_or_gt b (m+(u+1)) with h | h
      · exact pulse.before (u+1) (by omega) low _ (by omega) _ (by omega) (by omega)
      · rw [Nat.sub_eq_zero_of_le h.le]
        exact G.rowX _
    have z2 : X a (m+(u+1)-a) = 0 := by
      rcases le_or_gt a (m+(u+1)) with h | h
      · exact pulse.before (u+1) (by omega) low _ (by omega) _ (by omega) (by omega)
      · rw [Nat.sub_eq_zero_of_le h.le]
        exact row0 _
    rw [z1, z2, sub_self, zero_mul]
  · have vy : 0 < s-(u+1) := by omega
    have vbound : s-(u+1) ≤ eta := by omega
    have yzero : Guard.layer Y m (s-(u+1)) c = 0 := by
      unfold Guard.layer
      split_ifs with fit
      · exact silent.before (s-(u+1)) vy (by omega) vbound c (by omega) _ (by omega) (by omega)
      · rfl
    rw [yzero, mul_zero]

/-- The true first pulse and the short Y-zero band reduce each physical
half to its actual leading and target endpoint terms. -/
theorem Guard.tied_half_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p M R eta s a b c : ℕ} (G : Guard X Y m m 1 p)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (sum : a+b+c = m+m+s) :
    (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e)) =
      (X (m-b) b - X a (m-a)) * Guard.layer Y m s c +
      (X (m+s-b) b - X a (m+s-a)) * Guard.layer Y m 0 c := by
  rw [G.tied_half_exact_history s0 sum, G.tied_middle_history_vanishes pulse silent s0 target box,
    add_zero]

/-- The no-history tied physical square under the manuscript's first pulse
and short earlier-Y-zero band, without an X-gap to the target. -/
theorem Guard.tied_square_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p s M R eta a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (sum : a+b+c = m+m+s)
    (zb : X b (m-b) = 0) (zc : X c (m-c) = 0)
    (priv : Guard.layer Y m 0 c = 0) :
    Guard.layer Y m 0 a * (X b (m+s-b) - X (m+s-c) c) +
    Guard.layer Y m 0 b * (X a (m+s-a) - X (m+s-c) c) =
      -(X a (m-a) * (Guard.layer Y m s b + Guard.layer Y m s c)) := by
  have h := pol a ha b hb c hc
  rw [G.tied_half_of_first_pulse pulse silent s0 target box sum,
    G.tied_half_of_first_pulse pulse silent s0 target box (show b+c+a = m+m+s by omega),
    G.tied_half_of_first_pulse pulse silent s0 target box (show c+a+b = m+m+s by omega)] at h
  have zb' : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (m-c) c = 0 := by rw [G.skX, zc, neg_zero]
  rw [zb', zc', G.skX (m-a) a, zb, zc, priv] at h
  rw [G.skX (m+s-a) a, G.skX c (m+s-c)] at h
  linear_combination -h

/-- A safe tested square satisfies the actual two-multiplier relation
under first-pulse data, with the earlier Y terms cancelled rather than X
silently made zero through the target. -/
theorem Guard.tied_safe_test_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p s M R eta a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (T : TiedSafeTest X Y m s M a b c) :
    Guard.layer Y m 0 a * (X b (m+s-b) - X (m+s-c) (m+s-(m+s-c))) +
      Guard.layer Y m 0 b * (X a (m+s-a) - X (m+s-c) (m+s-(m+s-c))) = 0 := by
  have h := G.tied_square_of_first_pulse pol pulse silent s0 target box
    T.aM T.bM T.cM T.total T.oldb T.oldc T.private0
  rw [T.olda, zero_mul, neg_zero] at h
  simpa [Nat.sub_sub_self T.cfit] using h

/-- Every physical safe-square reach remains valid under the disjoint
first-X-pulse and earlier-Y-zero hypotheses. -/
theorem Guard.tied_reach_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p s M R eta x : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (reach : TiedSafeReach X Y m s M x) : X x (m+s-x) = X m s := by
  induction reach with
  | root => simp
  | @landing a b c T nz ra rb ha hb =>
    have eq := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    rw [ha, hb] at eq
    have z : (Guard.layer Y m 0 a + Guard.layer Y m 0 b) *
        (X m s - X (m+s-c) (m+s-(m+s-c))) = 0 := by linear_combination eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)).symm
  | left T nz rb rc hb hc =>
    have eq := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    rw [hb, hc, sub_self, mul_zero, zero_add] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)
  | right T nz ra rc ha hc =>
    have eq := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    rw [ha, hc, sub_self, mul_zero, add_zero] at eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)
  | @opposite_left a b c T op nz ra ha =>
    have h := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    have eq : Guard.layer Y m 0 a * (X b (m+s-b) - X a (m+s-a)) = 0 := by
      linear_combination h - op * (X a (m+s-a) - X (m+s-c) (m+s-(m+s-c)))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).trans ha
  | @opposite_right a b c T op nz rb hb =>
    have h := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    have eq : Guard.layer Y m 0 a * (X b (m+s-b) - X a (m+s-a)) = 0 := by
      linear_combination h - op * (X a (m+s-a) - X (m+s-c) (m+s-(m+s-c)))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).symm.trans hb
  | zero_left T zero nz rb hb =>
    have eq := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    rw [zero, zero_mul, add_zero, hb] at eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).symm
  | zero_right T zero nz ra ha =>
    have eq := G.tied_safe_test_of_first_pulse pol pulse silent s0 target box T
    rw [zero, zero_mul, zero_add, ha] at eq
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).symm

/-- The actual active tied square with its restored physical safe landing,
under first-pulse data rather than an X-gap to the target. -/
theorem Guard.tied_edge_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p s M R eta a b c : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (am : a ≤ m)
    (cm : c ≤ m+s) (sum : a+b+c = m+m+s)
    (active : X a (m-a) ≠ 0) (zb : X b (m-b) = 0) (zc : X c (m-c) = 0)
    (priv : Guard.layer Y m 0 c = 0) {base : HField} (safe : X (m+s-c) c = base) :
    Guard.layer Y m s (m+s-c) - Guard.layer Y m s b =
      Guard.layer Y m 0 b * (X a (m+s-a) - base) / X a (m-a) := by
  have old := (G.active_guard 0 (by simp) a am).1 active
  have eq := G.tied_square_of_first_pulse pol pulse silent s0 target box ha hb hc sum zb zc priv
  rw [old, zero_mul, zero_add, safe, G.layer_skew cm] at eq
  apply (eq_div_iff active).2
  linear_combination -eq

/-- Fitted physical walk edge from the two actual old shifts under first
pulse and earlier-Y data. -/
theorem Guard.tied_fitted_edge_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p s M R eta t i j : ℕ} (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (fit : t+(i+j)*p ≤ m) (active : X (m-j*p) (j*p) ≠ 0)
    (zb : X (m-t-i*p) (m-(m-t-i*p)) = 0)
    (zc : X (s+t+(i+j)*p) (m-(s+t+(i+j)*p)) = 0)
    (priv : Guard.layer Y m 0 (s+t+(i+j)*p) = 0)
    {base C : HField}
    (safe : X (m-(t+(i+j)*p)) (s+t+(i+j)*p) = base)
    (lead : Guard.layer Y m 0 (m-t-i*p) = C) :
    Guard.layer Y m s (m-t-(i+j)*p) - Guard.layer Y m s (m-t-i*p) =
      C * (X (m-j*p) (s+j*p) - base) / X (m-j*p) (j*p) := by
  have add : (i+j)*p = i*p+j*p := Nat.add_mul i j p
  have jfit : j*p ≤ m := by nlinarith
  have cm : s+t+(i+j)*p ≤ m+s := by omega
  have eq := G.tied_edge_of_first_pulse pol pulse silent s0 target box
    (a := m-j*p) (b := m-t-i*p) (c := s+t+(i+j)*p)
    (by omega) (by omega) (by omega) (by omega) cm (by omega)
    (by simpa [Nat.sub_sub_self jfit] using active) zb zc priv
    (base := base) (by simpa [show m+s-(s+t+(i+j)*p) = m-(t+(i+j)*p) by omega] using safe)
  have ea : m+s-(m-j*p) = s+j*p := by omega
  have ec : m+s-(s+t+(i+j)*p) = m-t-(i+j)*p := by omega
  rw [lead, ea, ec, Nat.sub_sub_self jfit] at eq
  exact eq

/-- The leading-support walk with first-X-pulse and earlier-Y-zero history;
no X-gap through the current target is assumed. -/
theorem Guard.tied_walk_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p q h t d s M R eta : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hs : ¬h ∣ s) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m s (m-t) = Guard.layer Y m s (m-t-p)) :
    ∀ k < m/p, Guard.layer Y m s (m-t) = Guard.layer Y m s (m-t-k*p) := by
  have coverage := G.tied_wrap_connectivity P t0 ht hhp hs support box anchor
  obtain ⟨S, hS, sym, gen, active⟩ := G.tied_actual_support
  have p0 : 0 < p := by have := G.room; omega
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have tp : t < p := by omega
  have hm : 2 ≤ m/p := by
    have := (Nat.le_div_iff_mul_le p0).2 G.three
    omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  let E : ℕ → HField := fun k => Guard.layer Y m s (m-t-k*p)
  let D : ℕ → HField := fun j => Guard.layer Y m 0 (m-t) *
    (X (m-j*p) (s+j*p) - X m s) / X (m-j*p) (j*p)
  have edges : ∀ j ∈ S, ∀ i, i+j < m/p → E (i+j) - E i = D j := by
    intro j hj i hij
    have jp := (hS j hj).1
    have mul : (i+j+1)*p ≤ m := by
      have bound := Nat.mul_le_mul_right p (show i+j+1 ≤ m/p by omega)
      rwa [mul_comm (m/p) p, pN] at bound
    have add : (i+j+1)*p = i*p+j*p+p := by ring
    have fit : t+(i+j)*p ≤ m := by nlinarith
    have ifit : t+i*p < m := by nlinarith
    have off : ¬h ∣ s+t+(i+j)*p := tied_private_age ht hhp hs
    have safe := G.tied_reach_of_first_pulse pol pulse silent s0 target box
      (coverage j jp (hS j hj).2 (active j hj) i hij)
    have safe' : X (m-(t+(i+j)*p)) (s+t+(i+j)*p) = X m s := by
      convert safe using 1
      all_goals (congr 1; omega)
    exact G.tied_fitted_edge_of_first_pulse pol pulse silent s0 target box fit (active j hj)
      (G.tied_probe_old_zero t0 tp (by omega))
      (G.tied_old_off_grid hhp off) (tied_layer_off_grid support off) safe'
      (P.tied_probe_leading t0 ifit)
  intro k hk
  have walk := SkewExistenceAyb.ChangeWords.leading_walk_from_edges hm S hS sym gen E D edges (1 : HField) k hk
  have pe : E 0 = E 1 := by simpa [E] using probe
  rw [pe, sub_self, mul_zero, ← pe] at walk
  have eq : E 0 = E k := sub_eq_zero.mp (by simpa using walk.symm)
  simpa [E] using eq

/-- The tied last square from the actual first-X-pulse, the earlier-Y-zero
band, the original probe and the stated physical support and box data. -/
theorem Guard.tied_last_square_of_first_pulse {X Y : ℕ → ℕ → HField}
    {m p q h t d s M R eta : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (silent : TiedEarlierYZero Y m M eta s)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hs : ¬h ∣ s) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m s (m-t) = Guard.layer Y m s (m-t-p)) :
    ∀ k, k < m/p →
      Guard.layer Y m s (m-t) = Guard.layer Y m s (m-t-k*p) ∧
      (0 < k → X (m-k*p) (k*p) ≠ 0 → X (m-k*p) (s+k*p) = X m s) := by
  have coverage := G.tied_wrap_connectivity P t0 ht hhp hs support box anchor
  have long := G.tied_walk_of_first_pulse P pol pulse silent s0 target box
    t0 ht hhp hs support anchor probe
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have tp : t < p := by omega
  intro k km
  refine ⟨long k km, ?_⟩
  intro k0 active
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (k+1)*p ≤ m := by
    have bound := Nat.mul_le_mul_right p (show k+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at bound
  have fit : t+k*p ≤ m := by nlinarith
  have off : ¬h ∣ s+t+k*p := tied_private_age ht hhp hs
  have safe := G.tied_reach_of_first_pulse pol pulse silent s0 target box
    (coverage k k0 km active 0 (by simpa using km))
  simp only [zero_add] at safe
  have safe' : X (m-(t+k*p)) (s+t+k*p) = X m s := by
    convert safe using 1
    all_goals (congr 1; omega)
  have edge := G.tied_fitted_edge_of_first_pulse pol pulse silent s0 target box (i := 0) (j := k)
    (C := Guard.layer Y m 0 (m-t)) (base := X m s)
    (by simpa using fit) active
    (by simpa using G.tied_probe_old_zero t0 tp (i := 0) (by omega))
    (by simpa using G.tied_old_off_grid hhp off) (by simpa using tied_layer_off_grid support off)
    (by simpa using safe') (by simp)
  simp only [zero_add, zero_mul, Nat.sub_zero, long k km, sub_self] at edge
  have numerator : Guard.layer Y m 0 (m-t) * (X (m-k*p) (s+k*p) - X m s) = 0 :=
    (div_eq_zero_iff).1 edge.symm |>.resolve_right active
  exact sub_eq_zero.mp ((mul_eq_zero.mp numerator).resolve_left anchor)

/-- First-test form: actual two-index Y gridding and the paper's
`eta<h` produce the earlier-Y-zero band rather than assume it. -/
theorem Guard.tied_last_square_of_first_pulse_grid {X Y : ℕ → ℕ → HField}
    {m p q h t d s M R eta : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (pulse : TiedFirstXPulse X m M R) (short : eta < h)
    (grid : ∀ v, 0 < v → v < s → v ≤ eta → ∀ i ≤ M, ∀ j ≤ M,
      i+j = m+v → Y i j ≠ 0 → h ∣ i ∧ h ∣ j)
    (s0 : 0 < s) (target : s ≤ R+eta) (box : m+s ≤ M)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hs : ¬h ∣ s) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m s (m-t) = Guard.layer Y m s (m-t-p)) :
    ∀ k, k < m/p →
      Guard.layer Y m s (m-t) = Guard.layer Y m s (m-t-k*p) ∧
      (0 < k → X (m-k*p) (k*p) ≠ 0 → X (m-k*p) (s+k*p) = X m s) := by
  have silent := TiedEarlierYZero.of_grid (hhp.trans G.p_dvd) short grid
  exact G.tied_last_square_of_first_pulse P pol pulse silent s0 target box
    t0 ht hhp hs support anchor probe

end SkewExistenceAyb.Induction
