/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.LastSquare

/-! Physical no-positive-history tied squares and their leading-support walk. -/
namespace SkewExistenceAyb.Induction
open Finset

/-- A tied polarized square with a single leading private zero.  Its old
coefficient at `a` is retained; intermediate positive `X` grades vanish. -/
theorem Guard.tied_symbolic_square {X Y : ℕ → ℕ → HField} {m p r M a b c : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ i j, m < i+j → i+j < m+r → X i j = 0) (r0 : 0 < r)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (sum : a+b+c = m+m+r)
    (zb : X b (m-b) = 0) (zc : X c (m-c) = 0)
    (priv : Guard.layer Y m 0 c = 0) :
    Guard.layer Y m 0 a * (X b (m+r-b) - X (m+r-c) c) +
    Guard.layer Y m 0 b * (X a (m+r-a) - X (m+r-c) c) =
      -(X a (m-a) * (Guard.layer Y m r b + Guard.layer Y m r c)) := by
  have row0 : ∀ i, X i 0 = 0 := fun i => by rw [G.skX, G.rowX, neg_zero]
  have mid : ∀ u d, 0 < u → u < r → X (m+u-d) d = 0 ∧ X d (m+u-d) = 0 := by
    intro u d u0 ur
    rcases le_or_gt d (m+u) with h | h
    · exact ⟨lower _ _ (by omega) (by omega), lower _ _ (by omega) (by omega)⟩
    · rw [Nat.sub_eq_zero_of_le h.le]
      exact ⟨G.rowX _, row0 _⟩
  have half : ∀ a' b' c' : ℕ, a'+b'+c'=m+m+r →
      ∑ i ∈ range (b'+1), X a' i * Y (b'-i) c' + ∑ i ∈ range (a'+1), X i b' * Y c' (a'-i) =
      (X (m-b') b' - X a' (m-a')) * Guard.layer Y m r c' +
      (X (m+r-b') b' - X a' (m+r-a')) * Guard.layer Y m 0 c' := by
    intro a' b' c' sum'
    rw [G.half_all sum', show r+1 = r+1 by rfl, sum_range_add]
    have low : ∑ u ∈ range r, (X (m+u-b') b' - X a' (m+u-a')) * Guard.layer Y m (r-u) c' =
        (X (m-b') b' - X a' (m-a')) * Guard.layer Y m r c' := by
      rw [sum_eq_single_of_mem 0 (mem_range.2 r0)]
      · simp only [Nat.add_zero, Nat.sub_zero]
      · intro u hu u0
        rw [mem_range] at hu
        rw [(mid u b' (by omega) hu).1, (mid u a' (by omega) hu).2, sub_zero, zero_mul]
    rw [low]
    simp
  have h := pol a ha b hb c hc
  rw [half a b c sum, half b c a (by omega), half c a b (by omega)] at h
  have zb' : X (m-b) b = 0 := by rw [G.skX, zb, neg_zero]
  have zc' : X (m-c) c = 0 := by rw [G.skX, zc, neg_zero]
  rw [zb', zc', G.skX (m-a) a, zb, zc, priv] at h
  rw [G.skX (m+r-a) a, G.skX c (m+r-c)] at h
  linear_combination -h

/-- A safe landing follows directly from one fitted symbolic physical square
when its other leading multiplier is zero. -/
theorem Guard.tied_symbolic_safe_landing {X Y : ℕ → ℕ → HField} {m p r M a b c : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ i j, m < i+j → i+j < m+r → X i j = 0) (r0 : 0 < r)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (sum : a+b+c = m+m+r)
    (za : X a (m-a) = 0) (zb : X b (m-b) = 0) (zc : X c (m-c) = 0)
    (priv : Guard.layer Y m 0 c = 0) (zero : Guard.layer Y m 0 b = 0)
    (anchor : Guard.layer Y m 0 a ≠ 0) : X b (m+r-b) = X (m+r-c) c := by
  have h := G.tied_symbolic_square pol lower r0 ha hb hc sum zb zc priv
  rw [za, zero, zero_mul, zero_mul, add_zero, neg_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left anchor)

/-- The physical edge at an active old site, after the actual safe landing
has been established.  The active guard supplies the other leading zero. -/
theorem Guard.tied_symbolic_edge {X Y : ℕ → ℕ → HField} {m p r M a b c : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ i j, m < i+j → i+j < m+r → X i j = 0) (r0 : 0 < r)
    (ha : a ≤ M) (hb : b ≤ M) (hc : c ≤ M) (am : a ≤ m)
    (cm : c ≤ m+r) (sum : a+b+c = m+m+r)
    (active : X a (m-a) ≠ 0) (zb : X b (m-b) = 0) (zc : X c (m-c) = 0)
    (priv : Guard.layer Y m 0 c = 0) {base : HField} (safe : X (m+r-c) c = base) :
    Guard.layer Y m r (m+r-c) - Guard.layer Y m r b =
      Guard.layer Y m 0 b * (X a (m+r-a) - base) / X a (m-a) := by
  have old := (G.active_guard 0 (by simp) a am).1 active
  have h := G.tied_symbolic_square pol lower r0 ha hb hc sum zb zc priv
  rw [old, zero_mul, zero_add, safe, G.layer_skew cm] at h
  apply (eq_div_iff active).2
  linear_combination -h

/-- Physical edges for the fitted old shifts `j*p` and `i*p`.  The local
landing equality and leading profile equality are named separately so that
neither is confused with the probe equality to be proved by the walk. -/
theorem Guard.tied_fitted_edge {X Y : ℕ → ℕ → HField} {m p r M t i j : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (fit : t + (i+j)*p ≤ m) (room : r+t+(i+j)*p ≤ M)
    (mM : m ≤ M) (active : X (m-j*p) (j*p) ≠ 0)
    (zb : X (m-t-i*p) (m-(m-t-i*p)) = 0)
    (zc : X (r+t+(i+j)*p) (m-(r+t+(i+j)*p)) = 0)
    (priv : Guard.layer Y m 0 (r+t+(i+j)*p) = 0)
    {base C : HField}
    (safe : X (m-(t+(i+j)*p)) (r+t+(i+j)*p) = base)
    (lead : Guard.layer Y m 0 (m-t-i*p) = C) :
    Guard.layer Y m r (m-t-(i+j)*p) - Guard.layer Y m r (m-t-i*p) =
      C * (X (m-j*p) (r+j*p) - base) / X (m-j*p) (j*p) := by
  have add : (i+j)*p = i*p+j*p := Nat.add_mul i j p
  have jfit : j*p ≤ m := by nlinarith
  have ifit : t+i*p ≤ m := by nlinarith
  have cm : r+t+(i+j)*p ≤ m+r := by omega
  have h := G.tied_symbolic_edge pol lower r0
    (a := m-j*p) (b := m-t-i*p) (c := r+t+(i+j)*p)
    (by omega) (by omega) room (by omega) cm (by omega)
    (by simpa [Nat.sub_sub_self jfit] using active) zb zc priv
    (base := base) (by simpa [show m+r-(r+t+(i+j)*p) = m-(t+(i+j)*p) by omega] using safe)
  have ea : m+r-(m-j*p) = r+j*p := by omega
  have ec : m+r-(r+t+(i+j)*p) = m-t-(i+j)*p := by omega
  rw [lead, ea, ec, Nat.sub_sub_self jfit] at h
  exact h

/-- A fitted physical square witnessing the safe landing at `c`.
`reference` identifies the other actual site with the chosen base. -/
def TiedLandingBridge (X Y : ℕ → ℕ → HField) (m r M c : ℕ) (base : HField) : Prop :=
  ∃ a b, a ≤ M ∧ b ≤ M ∧ c ≤ M ∧ a+b+c = m+m+r ∧
    X a (m-a) = 0 ∧ X b (m-b) = 0 ∧ X c (m-c) = 0 ∧
    Guard.layer Y m 0 c = 0 ∧ Guard.layer Y m 0 b = 0 ∧
    Guard.layer Y m 0 a ≠ 0 ∧ X b (m+r-b) = base

/-- Produce the safe landing from its physical bridge, not from an assumed
walk edge or current-probe equality. -/
theorem Guard.tied_bridge_landing {X Y : ℕ → ℕ → HField} {m p r M c : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    {base : HField} (bridge : TiedLandingBridge X Y m r M c base) :
    X (m+r-c) c = base := by
  obtain ⟨a, b, ha, hb, hc, sum, za, zb, zc, priv, zero, anchor, reference⟩ := bridge
  exact (G.tied_symbolic_safe_landing pol lower r0 ha hb hc sum za zb zc priv zero anchor).symm.trans reference

/-- Conditional symbolic tied walk.  Each edge is extracted from its two
fitted old shifts and a physical bridge for its safe landing.  Generation is
applied only after those edges have been proved. -/
theorem Guard.tied_probe_walk_of_bridges {X Y : ℕ → ℕ → HField} {m p r M t : ℕ}
    (G : Guard X Y m m 1 p)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r) (mM : m ≤ M)
    (S : Finset ℕ) (hS : ∀ j ∈ S, 0 < j ∧ j < m/p)
    (sym : ∀ j ∈ S, m/p-j ∈ S) (gen : Nat.gcd (m/p) (S.gcd id) = 1)
    (active : ∀ j ∈ S, X (m-j*p) (j*p) ≠ 0)
    {base C : HField}
    (placed : ∀ j ∈ S, ∀ i, i+j < m/p →
      t+(i+j)*p ≤ m ∧ r+t+(i+j)*p ≤ M ∧
      X (m-t-i*p) (m-(m-t-i*p)) = 0 ∧
      Guard.layer Y m 0 (m-t-i*p) = C ∧
      TiedLandingBridge X Y m r M (r+t+(i+j)*p) base)
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p)) :
    ∀ k < m/p, Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*p) := by
  have p0 : 0 < p := by have := G.room; omega
  have hm : 2 ≤ m/p := by
    have h := (Nat.le_div_iff_mul_le p0).2 G.three
    omega
  let E : ℕ → HField := fun k => Guard.layer Y m r (m-t-k*p)
  let D : ℕ → HField := fun j => C * (X (m-j*p) (r+j*p) - base) / X (m-j*p) (j*p)
  have edges : ∀ j ∈ S, ∀ i, i+j < m/p → E (i+j) - E i = D j := by
    intro j hj i hij
    obtain ⟨fit, room, zb, lead, bridge⟩ := placed j hj i hij
    have safe := G.tied_bridge_landing pol lower r0 bridge
    have hbridge := bridge
    obtain ⟨a, b, ha, hb, hc, sum, za, zb', zc, priv, zero, anchor, ref⟩ := hbridge
    have safe' : X (m-(t+(i+j)*p)) (r+t+(i+j)*p) = base := by
      convert safe using 1
      all_goals (congr 1; omega)
    exact G.tied_fitted_edge pol lower r0 fit room mM (active j hj) zb zc priv safe' lead
  intro k hk
  have walk := SkewExistenceAyb.ChangeWords.leading_walk_from_edges hm S hS sym gen E D edges (1 : HField) k hk
  have pe : E 0 = E 1 := by simpa [E] using probe
  rw [pe, sub_self, mul_zero, ← pe] at walk
  have eq : E 0 = E k := sub_eq_zero.mp (by simpa using walk.symm)
  simpa [E] using eq

/-- The actual old support, without the non-tie `Data` bundle, is symmetric
and generates the normalized lift cycle. -/
theorem Guard.tied_actual_support {X Y : ℕ → ℕ → HField} {m p : ℕ}
    (G : Guard X Y m m 1 p) :
    ∃ S : Finset ℕ, (∀ j ∈ S, 0 < j ∧ j < m/p) ∧
      (∀ j ∈ S, m/p-j ∈ S) ∧ Nat.gcd (m/p) (S.gcd id) = 1 ∧
      ∀ j ∈ S, X (m-j*p) (j*p) ≠ 0 := by
  classical
  have p0 : 0 < p := by have := G.room; omega
  set N := m/p
  have pN : p*N = m := Nat.mul_div_cancel' G.p_dvd
  set A : ℕ → HField := fun j => X (m-j*p) (m-(m-j*p))
  set S : Finset ℕ := (range N).filter (fun j => 0 < j ∧ A j ≠ 0)
  have mem : ∀ j, j ∈ S ↔ 0 < j ∧ j < N ∧ A j ≠ 0 := fun j => by
    simp only [S, mem_filter, mem_range]
    tauto
  have jp_le : ∀ j, j < N → j*p+p ≤ m := fun j hj => by
    have h := Nat.mul_le_mul_right p (show j+1 ≤ N by omega)
    rw [add_mul, one_mul, mul_comm N p, pN] at h
    exact h
  have sym : ∀ j ∈ S, N-j ∈ S := by
    intro j hj
    rw [mem] at hj ⊢
    obtain ⟨j0, jN, ne⟩ := hj
    refine ⟨by omega, by omega, ?_⟩
    have e : m-(N-j)*p = j*p := by
      rw [Nat.sub_mul, mul_comm N p, pN]
      have := jp_le j jN
      omega
    simp only [A, e]
    rw [G.skX (j*p) (m-j*p)]
    intro z
    apply ne
    simp only [A]
    have z' : X (m-j*p) (j*p) = 0 := neg_eq_zero.mp z
    rw [show m-(m-j*p) = j*p by have := jp_le j jN; omega]
    exact z'
  have gcd : Nat.gcd N (S.gcd id) = 1 := by
    set g := Nat.gcd N (S.gcd id)
    have gN : g ∣ N := Nat.gcd_dvd_left _ _
    have gS : ∀ j ∈ S, g ∣ j := fun j hj =>
      (Nat.gcd_dvd_right _ _).trans (Finset.gcd_dvd (f := id) hj)
    have sub : AddSubgroup.closure {z : ℤ | ∃ x ≤ m, X x (m-x) ≠ 0 ∧ (x : ℤ) = z}
        ≤ AddSubgroup.zmultiples ((g*p : ℕ) : ℤ) := by
      rw [AddSubgroup.closure_le]
      rintro z ⟨x, xm, ne, rfl⟩
      obtain ⟨c, hc⟩ := G.supp x xm ne
      have c0 : 0 < c := Nat.pos_of_ne_zero fun z => by
        rw [z, mul_zero] at hc
        subst hc
        exact ne (G.rowX _)
      have cN : c < N := by
        by_contra h'
        have : m ≤ x := by
          have := Nat.mul_le_mul_left p (show N ≤ c by omega)
          omega
        have : x = m := le_antisymm xm this
        subst this
        exact ne (by rw [Nat.sub_self, G.skX, G.rowX, neg_zero])
      have jin : N-c ∈ S := by
        rw [mem]
        refine ⟨by omega, by omega, ?_⟩
        simp only [A]
        have e : m-(N-c)*p = x := by
          rw [Nat.sub_mul, mul_comm N p, pN, hc, mul_comm]
          omega
        rw [e]
        exact ne
      have gc : g ∣ c := by
        have := Nat.dvd_sub gN (gS _ jin)
        rwa [Nat.sub_sub_self cN.le] at this
      obtain ⟨u, hu⟩ := gc
      change (x : ℤ) ∈ AddSubgroup.zmultiples ((g*p : ℕ) : ℤ)
      rw [AddSubgroup.mem_zmultiples_iff]
      refine ⟨u, ?_⟩
      rw [hc, hu]
      push_cast
      ring
    have pmem : (p : ℤ) ∈ AddSubgroup.zmultiples ((g*p : ℕ) : ℤ) := by
      refine sub ?_
      rw [G.gen]
      exact AddSubgroup.mem_zmultiples _
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 pmem
    have one : (g : ℤ) ∣ 1 := by
      simp only [zsmul_eq_mul] at hk
      push_cast at hk
      have h1 : (p : ℤ)*1 = (p : ℤ)*(k*g) := by linear_combination -hk
      have h := mul_left_cancel₀ (by exact_mod_cast p0.ne' : (p : ℤ) ≠ 0) h1
      exact ⟨k, by linarith⟩
    exact Int.natCast_dvd_natCast.1 (by simpa using one) |> Nat.dvd_one.1
  refine ⟨S, fun j hj => ⟨(mem j).1 hj |>.1, (mem j).1 hj |>.2.1⟩, sym, gcd, ?_⟩
  intro j hj
  have ne := (mem j).1 hj |>.2.2
  simp only [A] at ne
  rw [show m-(m-j*p) = j*p by have := jp_le j ((mem j).1 hj).2.1; omega] at ne
  exact ne

/-- The leading `Y` coefficient is constant at the fitted `p`-spaced
physical probes, by the actual profile rather than a walk assumption. -/
theorem Profile.tied_probe_leading {Y : ℕ → ℕ → HField}
    {m p q t d i : ℕ} {W : ℤ → HField}
    (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (fit : t+i*p < m) :
    Guard.layer Y m 0 (m-t-i*p) = Guard.layer Y m 0 (m-t) := by
  have left : 0 < m-t-i*p := by omega
  have leftm : m-t-i*p < m := by omega
  have right : 0 < m-t := by omega
  have rightm : m-t < m := by omega
  have diag (k : ℕ) (k0 : 0 < k) (km : k < m) : Guard.layer Y m 0 k = W k := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, P.diag k k0 km]
  rw [diag _ left leftm, diag _ right rightm]
  have h := P.per.int_mul (-(i : ℤ)) ((m-t : ℕ) : ℤ)
  have e : ((m-t-i*p : ℕ) : ℤ) = (m : ℤ) - t - i*p := by
    rw [Nat.cast_sub (show i*p ≤ m-t by omega), Nat.cast_sub (show t ≤ m by omega)]
    push_cast
    rfl
  rw [e, Nat.cast_sub (show t ≤ m by omega)]
  rw [Nat.cast_sub (show t ≤ m by omega)] at h
  push_cast at h ⊢
  convert h using 1
  all_goals (congr 1; ring)

/-- The old `X` leading entry at a positive sub-`p` probe is actually zero. -/
theorem Guard.tied_probe_old_zero {X Y : ℕ → ℕ → HField} {m p t i : ℕ}
    (G : Guard X Y m m 1 p) (t0 : 0 < t) (tp : t < p) (fit : t+i*p ≤ m) :
    X (m-t-i*p) (m-(m-t-i*p)) = 0 := by
  by_contra ne
  have h := G.supp (m-t-i*p) (by omega) ne
  have pdiv : p ∣ t+i*p := by
    have d := Nat.dvd_sub G.p_dvd h
    rwa [show m-(m-t-i*p)=t+i*p by omega] at d
  rw [Nat.add_comm] at pdiv
  have pt : p ∣ t := (Nat.dvd_add_right (dvd_mul_left p i)).1 pdiv
  have := Nat.le_of_dvd t0 pt
  omega

/-- On actual old support, the only remaining uniform input is construction
of a physical landing bridge for each fitted edge. -/
theorem Guard.tied_probe_walk {X Y : ℕ → ℕ → HField} {m p q t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (tp : t < p) (room : m+r ≤ M)
    {base : HField}
    (bridges : ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedLandingBridge X Y m r M (r+t+(i+j)*p) base)
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p)) :
    ∀ k < m/p, Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*p) := by
  obtain ⟨S, hS, sym, gen, active⟩ := G.tied_actual_support
  apply G.tied_probe_walk_of_bridges pol lower r0 (by omega) S hS sym gen active
    (base := base) (C := Guard.layer Y m 0 (m-t)) ?_ probe
  intro j hj i hij
  have p0 : 0 < p := by omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (i+j+1)*p ≤ m := by
    have h := Nat.mul_le_mul_right p (show i+j+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at h
  have add : (i+j+1)*p = i*p+j*p+p := by ring
  have fit : t+(i+j)*p ≤ m := by nlinarith
  have ifit : t+i*p < m := by nlinarith [hS j hj |>.1]
  refine ⟨fit, by omega, G.tied_probe_old_zero t0 tp (by omega),
    P.tied_probe_leading t0 ifit, bridges j (hS j hj).1 (hS j hj).2 (active j hj) i hij⟩

/-- The tied last-square conclusion on an actual old active site.  The only
extra uniform obligation beyond the physical data is the landing-bridge family. -/
theorem Guard.tied_last_square_of_bridges {X Y : ℕ → ℕ → HField}
    {m p q t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b + 1), X a e * Y (b - e) c + ∑ e ∈ range (a + 1), X e b * Y c (a - e))
        + (∑ e ∈ range (c + 1), X b e * Y (c - e) a + ∑ e ∈ range (b + 1), X e c * Y a (b - e))
        + (∑ e ∈ range (a + 1), X c e * Y (a - e) b + ∑ e ∈ range (c + 1), X e a * Y b (c - e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (tp : t < p) (room : m+r ≤ M) {base : HField}
    (bridges : ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedLandingBridge X Y m r M (r+t+(i+j)*p) base)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p))
    {k : ℕ} (k0 : 0 < k) (km : k < m/p) (active : X (m-k*p) (k*p) ≠ 0) :
    X (m-k*p) (r+k*p) = base := by
  have long := G.tied_probe_walk P pol lower r0 t0 tp room bridges probe k km
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (k+1)*p ≤ m := by
    have h := Nat.mul_le_mul_right p (show k+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at h
  have fit : t+k*p ≤ m := by nlinarith
  have bridge := bridges k k0 km active 0 (by simpa using km)
  simp only [zero_add] at bridge
  have safe := G.tied_bridge_landing pol lower r0 bridge
  have hbridge := bridge
  obtain ⟨a, b, ha, hb, hc, sum, za, zb', zc, priv, zero, anc, ref⟩ := hbridge
  have safe' : X (m-(t+k*p)) (r+t+k*p) = base := by
    convert safe using 1
    all_goals (congr 1; omega)
  have edge := G.tied_fitted_edge pol lower r0 (i := 0) (j := k)
    (C := Guard.layer Y m 0 (m-t)) (base := base)
    (by simpa using fit) (by simp only [zero_add]; omega) (by omega) active
    (by simpa using G.tied_probe_old_zero t0 tp (i := 0) (by omega))
    (by simpa using zc) (by simpa using priv) (by simpa using safe') (by simp)
  simp only [zero_add, zero_mul, Nat.sub_zero, long, sub_self] at edge
  have numerator : Guard.layer Y m 0 (m-t) * (X (m-k*p) (r+k*p) - base) = 0 :=
    (div_eq_zero_iff).1 edge.symm |>.resolve_right active
  exact sub_eq_zero.mp ((mul_eq_zero.mp numerator).resolve_left anchor)

end SkewExistenceAyb.Induction
