/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedLeadingWalk
import SkewExistenceAyb.ChangeWords.TiedLastSquare

/-! Reachability by actual no-positive-history tied physical squares. -/
namespace SkewExistenceAyb.Induction
open Finset

/-- A fitted, genuinely safe physical square; `c` is its third exponent. -/
structure TiedSafeTest (X Y : ℕ → ℕ → HField) (m r M a b c : ℕ) : Prop where
  aM : a ≤ M
  bM : b ≤ M
  cM : c ≤ M
  cfit : c ≤ m+r
  total : a+b+c = m+m+r
  olda : X a (m-a) = 0
  oldb : X b (m-b) = 0
  oldc : X c (m-c) = 0
  private0 : Guard.layer Y m 0 c = 0

/-- The two retained leading multipliers, not either term separately, govern
an actual safe physical square. -/
theorem Guard.tied_safe_test_equation {X Y : ℕ → ℕ → HField} {m p r M a b c : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (T : TiedSafeTest X Y m r M a b c) :
    Guard.layer Y m 0 a * (X b (m+r-b) - X (m+r-c) (m+r-(m+r-c))) +
      Guard.layer Y m 0 b * (X a (m+r-a) - X (m+r-c) (m+r-(m+r-c))) = 0 := by
  have h := G.tied_symbolic_square pol lower r0 T.aM T.bM T.cM T.total T.oldb T.oldc T.private0
  rw [T.olda, zero_mul, neg_zero] at h
  simpa [Nat.sub_sub_self T.cfit] using h

/-- The full safe-grid propagation rules.  A two-multiplier square can
propagate from any two known vertices, and opposite multipliers equate the
two endpoints without assuming anything about the landing. -/
inductive TiedSafeReach (X Y : ℕ → ℕ → HField) (m r M : ℕ) : ℕ → Prop
  | root : TiedSafeReach X Y m r M m
  | landing {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 a + Guard.layer Y m 0 b ≠ 0 →
      TiedSafeReach X Y m r M a → TiedSafeReach X Y m r M b →
      TiedSafeReach X Y m r M (m+r-c)
  | left {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 b ≠ 0 →
      TiedSafeReach X Y m r M b → TiedSafeReach X Y m r M (m+r-c) →
      TiedSafeReach X Y m r M a
  | right {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 a ≠ 0 →
      TiedSafeReach X Y m r M a → TiedSafeReach X Y m r M (m+r-c) →
      TiedSafeReach X Y m r M b
  | opposite_left {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 a + Guard.layer Y m 0 b = 0 → Guard.layer Y m 0 a ≠ 0 →
      TiedSafeReach X Y m r M a → TiedSafeReach X Y m r M b
  | opposite_right {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 a + Guard.layer Y m 0 b = 0 → Guard.layer Y m 0 a ≠ 0 →
      TiedSafeReach X Y m r M b → TiedSafeReach X Y m r M a
  | zero_left {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 b = 0 → Guard.layer Y m 0 a ≠ 0 →
      TiedSafeReach X Y m r M b → TiedSafeReach X Y m r M (m+r-c)
  | zero_right {a b c} : TiedSafeTest X Y m r M a b c →
      Guard.layer Y m 0 a = 0 → Guard.layer Y m 0 b ≠ 0 →
      TiedSafeReach X Y m r M a → TiedSafeReach X Y m r M (m+r-c)

/-- Every site reached by the physical-square rules has the actual value at
`(m,r)`.  No periodic value is assigned to an absent exponent. -/
theorem Guard.tied_reach_value {X Y : ℕ → ℕ → HField} {m p r M x : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (reach : TiedSafeReach X Y m r M x) : X x (m+r-x) = X m r := by
  induction reach with
  | root => simp
  | @landing a b c T nz ra rb ha hb =>
    have h := G.tied_safe_test_equation pol lower r0 T
    rw [ha, hb] at h
    have z : (Guard.layer Y m 0 a + Guard.layer Y m 0 b) *
        (X m r - X (m+r-c) (m+r-(m+r-c))) = 0 := by linear_combination h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nz)).symm
  | left T nz rb rc hb hc =>
    have h := G.tied_safe_test_equation pol lower r0 T
    rw [hb, hc, sub_self, mul_zero, zero_add] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)
  | right T nz ra rc ha hc =>
    have h := G.tied_safe_test_equation pol lower r0 T
    rw [ha, hc, sub_self, mul_zero, add_zero] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)
  | @opposite_left a b c T op nz ra ha =>
    have h := G.tied_safe_test_equation pol lower r0 T
    have eq : Guard.layer Y m 0 a * (X b (m+r-b) - X a (m+r-a)) = 0 := by
      linear_combination h - op * (X a (m+r-a) - X (m+r-c) (m+r-(m+r-c)))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).trans ha
  | @opposite_right a b c T op nz rb hb =>
    have h := G.tied_safe_test_equation pol lower r0 T
    have eq : Guard.layer Y m 0 a * (X b (m+r-b) - X a (m+r-a)) = 0 := by
      linear_combination h - op * (X a (m+r-a) - X (m+r-c) (m+r-(m+r-c)))
    exact (sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left nz)).symm.trans hb
  | zero_left T zero nz rb hb =>
    have h := G.tied_safe_test_equation pol lower r0 T
    rw [zero, zero_mul, add_zero, hb] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)).symm
  | zero_right T zero nz ra ha =>
    have h := G.tied_safe_test_equation pol lower r0 T
    rw [zero, zero_mul, zero_add, ha] at h
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left nz)).symm

/-- Off the actual leading-support grid the old `X` coefficient is zero,
including the padded tail beyond `m`. -/
theorem Guard.tied_old_off_grid {X Y : ℕ → ℕ → HField} {m p h x : ℕ}
    (G : Guard X Y m m 1 p) (hp : h ∣ p) (off : ¬h ∣ x) :
    X x (m-x) = 0 := by
  rcases le_or_gt x m with xm | xm
  · by_contra ne
    exact off (hp.trans (G.supp x xm ne))
  · rw [Nat.sub_eq_zero_of_le xm.le, G.skX, G.rowX, neg_zero]

/-- The actual leading `Y` support supplies private zeros, also in the true
zero tail. -/
theorem tied_layer_off_grid {Y : ℕ → ℕ → HField} {m h x : ℕ}
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j) (off : ¬h ∣ x) :
    Guard.layer Y m 0 x = 0 := by
  unfold Guard.layer
  split_ifs with fit
  · by_contra ne
    exact off (support x (by omega) (by simpa using ne))
  · rfl

/-- A positive age off the grid remains off the grid after any fitted
combination of the leading probe and old period. -/
theorem tied_private_age {h r t p k : ℕ}
    (ht : h ∣ t) (hp : h ∣ p) (hr : ¬h ∣ r) : ¬h ∣ r+t+k*p := by
  intro hsum
  have hv : h ∣ t+k*p := dvd_add ht (dvd_mul_of_dvd_right hp k)
  have hdiff := Nat.dvd_sub hsum hv
  have eq : r+t+k*p-(t+k*p) = r := by omega
  exact hr (eq ▸ hdiff)

/-- The first safe site is actually reached from the reference `(m,r)` by
the manuscript's nonzero leading probe, using its fitted physical square. -/
theorem Guard.tied_anchor_reachable {X Y : ℕ → ℕ → HField}
    {m p h t r M : ℕ} (G : Guard X Y m m 1 p)
    (hp : h ∣ p) (ht : h ∣ t) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (t0 : 0 < t) (tp : t < p) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    TiedSafeReach X Y m r M (m-t) := by
  have p0 : 0 < p := by omega
  have tm : t ≤ m := by have := G.three; omega
  have off : ¬h ∣ r+t := by
    simpa using (tied_private_age (k := 0) ht hp hr)
  have olda : X (m-t) (m-(m-t)) = 0 := by
    simpa using G.tied_probe_old_zero t0 tp (i := 0) (by omega)
  have oldb : X m (m-m) = 0 := by rw [Nat.sub_self, G.skX, G.rowX, neg_zero]
  have T : TiedSafeTest X Y m r M (m-t) m (r+t) := by
    refine ⟨by omega, by omega, by omega, by omega, by omega, olda, oldb,
      G.tied_old_off_grid hp off, tied_layer_off_grid support off⟩
  have zero : Guard.layer Y m 0 m = 0 := G.layer_rows (by right; omega)
  have reach := TiedSafeReach.zero_left T zero anchor (TiedSafeReach.root (X := X) (Y := Y) (m := m) (r := r) (M := M))
  simpa [show m+r-(r+t) = m-t by omega] using reach

/-- The original probe propagates on the actual leading support once the
needed fitted safe-grid vertices are reachable by tested physical squares.
No single-square landing bridge is assumed. -/
theorem Guard.tied_probe_walk_of_safe_reach {X Y : ℕ → ℕ → HField}
    {m p q h t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (hp : h ∣ p) (ht : h ∣ t) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (t0 : 0 < t) (tp : t < p) (room : m+r ≤ M)
    (coverage : ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedSafeReach X Y m r M (m-(t+(i+j)*p)))
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p)) :
    ∀ k < m/p, Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*p) := by
  obtain ⟨S, hS, sym, gen, active⟩ := G.tied_actual_support
  have p0 : 0 < p := by omega
  have hm : 2 ≤ m/p := by
    have := (Nat.le_div_iff_mul_le p0).2 G.three
    omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  let E : ℕ → HField := fun k => Guard.layer Y m r (m-t-k*p)
  let D : ℕ → HField := fun j => Guard.layer Y m 0 (m-t) *
    (X (m-j*p) (r+j*p) - X m r) / X (m-j*p) (j*p)
  have edges : ∀ j ∈ S, ∀ i, i+j < m/p → E (i+j) - E i = D j := by
    intro j hj i hij
    have jp := (hS j hj).1
    have mul : (i+j+1)*p ≤ m := by
      have h := Nat.mul_le_mul_right p (show i+j+1 ≤ m/p by omega)
      rwa [mul_comm (m/p) p, pN] at h
    have add : (i+j+1)*p = i*p+j*p+p := by ring
    have fit : t+(i+j)*p ≤ m := by nlinarith
    have ifit : t+i*p < m := by nlinarith
    have off : ¬h ∣ r+t+(i+j)*p := tied_private_age ht hp hr
    have safe := G.tied_reach_value pol lower r0
      (coverage j jp (hS j hj).2 (active j hj) i hij)
    have safe' : X (m-(t+(i+j)*p)) (r+t+(i+j)*p) = X m r := by
      convert safe using 1
      all_goals (congr 1; omega)
    exact G.tied_fitted_edge pol lower r0 fit (by omega) (by omega) (active j hj)
      (G.tied_probe_old_zero t0 tp (by omega))
      (G.tied_old_off_grid hp off) (tied_layer_off_grid support off) safe'
      (P.tied_probe_leading t0 ifit)
  intro k hk
  have walk := SkewExistenceAyb.ChangeWords.leading_walk_from_edges hm S hS sym gen E D edges (1 : HField) k hk
  have pe : E 0 = E 1 := by simpa [E] using probe
  rw [pe, sub_self, mul_zero, ← pe] at walk
  have eq : E 0 = E k := sub_eq_zero.mp (by simpa using walk.symm)
  simpa [E] using eq

/-- The symbolic physical last-square result from a safe-grid reachability
chain, the original probe and the actual leading-support guard. -/
theorem Guard.tied_last_square_of_safe_reach {X Y : ℕ → ℕ → HField}
    {m p q h t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (hp : h ∣ p) (ht : h ∣ t) (hr : ¬h ∣ r)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (t0 : 0 < t) (tp : t < p) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (coverage : ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedSafeReach X Y m r M (m-(t+(i+j)*p)))
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p))
    {k : ℕ} (k0 : 0 < k) (km : k < m/p) (active : X (m-k*p) (k*p) ≠ 0) :
    X (m-k*p) (r+k*p) = X m r := by
  have long := G.tied_probe_walk_of_safe_reach P pol lower r0 hp ht hr support t0 tp room coverage probe k km
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (k+1)*p ≤ m := by
    have h := Nat.mul_le_mul_right p (show k+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at h
  have fit : t+k*p ≤ m := by nlinarith
  have off : ¬h ∣ r+t+k*p := tied_private_age ht hp hr
  have safe := G.tied_reach_value pol lower r0 (coverage k k0 km active 0 (by simpa using km))
  simp only [zero_add] at safe
  have safe' : X (m-(t+k*p)) (r+t+k*p) = X m r := by
    convert safe using 1
    all_goals (congr 1; omega)
  have edge := G.tied_fitted_edge pol lower r0 (i := 0) (j := k)
    (C := Guard.layer Y m 0 (m-t)) (base := X m r)
    (by simpa using fit) (by simp only [zero_add]; omega) (by omega) active
    (by simpa using G.tied_probe_old_zero t0 tp (i := 0) (by omega))
    (by simpa using G.tied_old_off_grid hp off) (by simpa using tied_layer_off_grid support off)
    (by simpa using safe') (by simp)
  simp only [zero_add, zero_mul, Nat.sub_zero, long, sub_self] at edge
  have numerator : Guard.layer Y m 0 (m-t) * (X (m-k*p) (r+k*p) - X m r) = 0 :=
    (div_eq_zero_iff).1 edge.symm |>.resolve_right active
  exact sub_eq_zero.mp ((mul_eq_zero.mp numerator).resolve_left anchor)

/-- A complete physical reachability chain on the concrete tied grid.
The two-nonzero-multiplier square `(90,42,61)` is essential in this chain. -/
theorem Guard.tied_concrete_reach {X Y : ℕ → ℕ → HField}
    (G : Guard X Y 96 96 1 24)
    (support : ∀ j ≤ 96, Y j (96-j) ≠ 0 → 6 ∣ j)
    (anchor : Guard.layer Y 96 0 90 ≠ 0)
    (c78 : Guard.layer Y 96 0 78 = -Guard.layer Y 96 0 90)
    (c54 : Guard.layer Y 96 0 54 = -Guard.layer Y 96 0 90)
    (c42 : Guard.layer Y 96 0 42 = Guard.layer Y 96 0 90)
    (c84 : Guard.layer Y 96 0 84 = 0) (c60 : Guard.layer Y 96 0 60 = 0)
    (c36 : Guard.layer Y 96 0 36 = 0) :
    ∀ k, 0 < k → k < 96/24 →
      TiedSafeReach X Y 96 1 98 (96-(6+k*24)) := by
  have old (x : ℕ) (xm : x ≤ 96) (off : ¬24 ∣ x) : X x (96-x) = 0 := by
    by_contra ne
    exact off (G.supp x xm ne)
  have test (a b c : ℕ) (am : a ≤ 96) (bm : b ≤ 96) (cm : c ≤ 96)
      (sum : a+b+c = 193) (oa : ¬24 ∣ a) (ob : ¬24 ∣ b) (oc : ¬24 ∣ c)
      (pc : ¬6 ∣ c) : TiedSafeTest X Y 96 1 98 a b c :=
    ⟨by omega, by omega, by omega, by omega, by omega,
      old a am oa, old b bm ob, old c cm oc, tied_layer_off_grid support pc⟩
  have a90 : TiedSafeReach X Y 96 1 98 90 := by
    simpa using G.tied_anchor_reachable (h := 6) (t := 6) (r := 1) (M := 98)
      (by norm_num) (by norm_num) (by norm_num) support (by norm_num) (by norm_num) (by norm_num) anchor
  have s78 := test 90 78 25 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a78 : TiedSafeReach X Y 96 1 98 78 :=
    TiedSafeReach.opposite_left s78 (by rw [c78, add_neg_cancel]) anchor a90
  have s84 := test 90 84 19 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a84 : TiedSafeReach X Y 96 1 98 84 := by
    apply TiedSafeReach.right s84 anchor a90
    simpa using a78
  have s66 := test 78 84 31 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a66 : TiedSafeReach X Y 96 1 98 66 := by
    have nz : Guard.layer Y 96 0 78 ≠ 0 := by rw [c78]; exact neg_ne_zero.mpr anchor
    simpa using TiedSafeReach.zero_left s66 c84 nz a84
  have s54 := test 90 54 49 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a54 : TiedSafeReach X Y 96 1 98 54 :=
    TiedSafeReach.opposite_left s54 (by rw [c54, add_neg_cancel]) anchor a90
  have s60 := test 90 60 43 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a60 : TiedSafeReach X Y 96 1 98 60 := by
    apply TiedSafeReach.right s60 anchor a90
    simpa using a54
  have s42 := test 78 60 55 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a42 : TiedSafeReach X Y 96 1 98 42 := by
    have nz : Guard.layer Y 96 0 78 ≠ 0 := by rw [c78]; exact neg_ne_zero.mpr anchor
    simpa using TiedSafeReach.zero_left s42 c60 nz a60
  have s36 := test 90 42 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have both : Guard.layer Y 96 0 90 + Guard.layer Y 96 0 42 ≠ 0 := by
    rw [c42]
    intro z
    have z' : (2 : HField) * Guard.layer Y 96 0 90 = 0 := by linear_combination z
    exact anchor ((mul_eq_zero.mp z').resolve_left two_ne_zero)
  have a36 : TiedSafeReach X Y 96 1 98 36 := by
    simpa using TiedSafeReach.landing s36 both a90 a42
  have s18 := test 78 36 79 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have a18 : TiedSafeReach X Y 96 1 98 18 := by
    have nz : Guard.layer Y 96 0 78 ≠ 0 := by rw [c78]; exact neg_ne_zero.mpr anchor
    simpa using TiedSafeReach.zero_left s18 c36 nz a36
  intro k k0 km
  have cases : k = 1 ∨ k = 2 ∨ k = 3 := by norm_num at km; omega
  rcases cases with rfl | rfl | rfl <;> norm_num <;> assumption

/-- On the concrete tied instance the physical propagation chain supplies
the coverage needed by the symbolic leading walk. -/
theorem Guard.tied_concrete_from_safe_reach {X Y : ℕ → ℕ → HField}
    {d : ℕ} {W : ℤ → HField} (G : Guard X Y 96 96 1 24)
    (P : Profile Y 96 96 24 6 6 d W)
    (pol : ∀ a ≤ 98, ∀ b ≤ 98, ∀ c ≤ 98,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (support : ∀ j ≤ 96, Y j (96-j) ≠ 0 → 6 ∣ j)
    (anchor : Guard.layer Y 96 0 90 ≠ 0)
    (probe : Guard.layer Y 96 1 90 = Guard.layer Y 96 1 66) :
    ∀ k, 0 < k → k < 96/24 → X (96-k*24) (k*24) ≠ 0 →
      X (96-k*24) (1+k*24) = X 96 1 := by
  obtain ⟨c78, c54, c42, c84, c60, c36, _⟩ := P.tied_grid_values G
  have coverage_all := G.tied_concrete_reach support anchor c78 c54 c42 c84 c60 c36
  have coverage : ∀ j, 0 < j → j < 96/24 → X (96-j*24) (j*24) ≠ 0 →
      ∀ i, i+j < 96/24 → TiedSafeReach X Y 96 1 98 (96-(6+(i+j)*24)) := by
    intro j j0 jm _ i hij
    exact coverage_all (i+j) (by omega) hij
  intro k k0 km active
  exact G.tied_last_square_of_safe_reach P pol (by intro a b h1 h2; omega)
    (by norm_num) (h := 6) (by norm_num) (by norm_num) (by norm_num) support
    (by norm_num) (by norm_num) (by norm_num) anchor coverage probe k0 km active

end SkewExistenceAyb.Induction
