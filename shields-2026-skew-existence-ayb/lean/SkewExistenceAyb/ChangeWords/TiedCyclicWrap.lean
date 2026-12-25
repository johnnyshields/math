/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.TiedSingularEdges

/-! Physical tied safe-grid wrap when the leading step need not divide the old period. -/
namespace SkewExistenceAyb.Induction
open Finset

/-- A fitted addition of the first step, using only divisibility of the old
period and the step by the actual leading-support grid. -/
theorem Guard.tied_wrap_first_add {X Y : ℕ → ℕ → HField} {m p h t r M k : ℕ}
    (G : Guard X Y m m 1 p) (tp : t < p) (t0 : 0 < t) (hhp : h ∣ p) (ht : h ∣ t)
    (hr : ¬h ∣ r) (room : m+r ≤ M)
    (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (fit : t+k*t ≤ m) (offk : ¬p ∣ k*t)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (sum_ne : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-k*t) ≠ 0)
    (reach : TiedSafeReach X Y m r M (m-k*t)) :
    TiedSafeReach X Y m r M (m-(t+k*t)) := by
  have off : ¬p ∣ t := by intro hd; have := Nat.le_of_dvd t0 hd; omega
  have first := G.tied_anchor_reachable hhp ht hr support t0 tp room anchor
  exact G.tied_distance_sum hhp hr support ht (ht.trans (dvd_mul_left t k))
    off offk fit room sum_ne first reach

/-- The first physical profile transition is reached by fitted additions,
without requiring the probe distance to divide the period. -/
theorem Guard.tied_wrap_reachable_transition
    {X Y : ℕ → ℕ → HField} {m p h t r M a : ℕ}
    (G : Guard X Y m m 1 p) (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (a0 : 0 < a) (ap : (a+1)*t < p)
    (flat : ∀ j, 0 < j → j ≤ a → Guard.layer Y m 0 (m-j*t) = Guard.layer Y m 0 (m-t)) :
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
      · simpa [jz] using G.tied_anchor_reachable hhp ht hr support t0 tp room anchor
      · have j0 : 0 < j := by omega
        have ja : j ≤ a := by omega
        have reachj := ih j0 (by omega)
        have jpos : 0 < j*t := Nat.mul_pos j0 t0
        have jlt : j*t < p := by nlinarith
        have off : ¬p ∣ j*t := by intro hd; have := Nat.le_of_dvd jpos hd; omega
        have fit : t+j*t ≤ m := by nlinarith
        have nz : Guard.layer Y m 0 (m-t) + Guard.layer Y m 0 (m-j*t) ≠ 0 := by
          rw [flat j j0 ja]
          intro z
          have z' : (2 : HField) * Guard.layer Y m 0 (m-t) = 0 := by linear_combination z
          exact anchor ((mul_eq_zero.mp z').resolve_left two_ne_zero)
        have out := G.tied_wrap_first_add tp t0 hhp ht hr room support fit off anchor nz reachj
        have e : t+j*t = (j+1)*t := by ring
        simpa [e] using out
  exact ⟨reach a a0 (by omega), reach (a+1) (by omega) (by omega)⟩

/-- The reflected active pair and a second fitted square pay the period
landing from any reached adjacent transition on the actual support grid. -/
theorem Guard.tied_wrap_transition_edge
    {X Y : ℕ → ℕ → HField} {m p q h t d r M K a : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p) (hr : ¬h ∣ r)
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
  have offa : ¬p ∣ a*t := by intro hd; have := Nat.le_of_dvd au0 hd; omega
  have offnext : ¬p ∣ (a+1)*t := by intro hd; have := Nat.le_of_dvd next0 hd; omega
  have offv : ¬p ∣ K-a*t := by
    intro hd
    have div := Nat.dvd_sub period hd
    have e : K-(K-a*t) = a*t := by omega
    exact offa (e ▸ div)
  have pdiff : p ∣ m-K := Nat.dvd_sub G.p_dvd period
  have bound := Nat.le_of_dvd (show 0 < m-K by omega) pdiff
  have dv : h ∣ K-a*t := Nat.dvd_sub (hhp.trans period) (ht.trans (dvd_mul_left t a))
  have next_eq : (a+1)*t = a*t+t := by ring
  have fitopp : a*t+(K-a*t) ≤ m := by omega
  have fitadd : (a+1)*t+(K-a*t) ≤ m := by omega
  have reflected := P.tied_reflected_period_probe_any G au0 aup period K0 proper
  have reachv : TiedSafeReach X Y m r M (m-(K-a*t)) := by
    apply G.tied_distance_opposite hhp hr support (ht.trans (dvd_mul_left t a)) dv
      offa offv fitopp room
    · rw [reflected, add_neg_cancel]
    · exact active_a
    · exact reacha
  have nz : Guard.layer Y m 0 (m-(a+1)*t) + Guard.layer Y m 0 (m-(K-a*t)) ≠ 0 := by
    rw [reflected]
    intro eq
    apply transition
    exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using eq)
  have out := G.tied_distance_sum hhp hr support (ht.trans (dvd_mul_left t (a+1))) dv
    offnext offv fitadd room nz reachnext reachv
  have e : (a+1)*t+(K-a*t) = t+K := by omega
  simpa [e] using out

/-- The profile's own first-support bound and its nonzero anchor force
`2t < p`, without requiring `t ∣ p`. -/
theorem Profile.tied_wrap_anchor_twice_lt {X Y : ℕ → ℕ → HField}
    {m p q t d : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (anchor : Guard.layer Y m 0 (m-t) ≠ 0) : 2*t < p := by
  have p0 : 0 < p := by have := G.room; omega
  have d_le : d ≤ p := Nat.le_of_dvd p0 P.dp
  have bound := P.bound
  have ple : 2*t ≤ p := by omega
  by_contra no
  have pt : p = 2*t := by omega
  have lift := P.tied_last_period_leading G (x := t) t0 (by omega)
  have idx : m-p+t = m-t := by have := G.three; omega
  rw [idx] at lift
  have skew := G.layer_skew (s := 0) (c := t) (by have := G.three; omega)
  simp only [Nat.add_zero] at skew
  rw [lift] at skew
  have z : (2 : HField) * Guard.layer Y m 0 (m-t) = 0 := by linear_combination skew
  exact anchor ((mul_eq_zero.mp z).resolve_left two_ne_zero)

/-- When `t` does not divide `p`, the first monotone block has a genuine
profile transition before the first wrap.  Its last coefficient vanishes:
the reflected remainder is strictly below the first leading support. -/
theorem Guard.tied_nondivisible_period_edge
    {X Y : ℕ → ℕ → HField} {m p q h t d r M K : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p) (nondiv : ¬t ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (period : p ∣ K) (K0 : 0 < K) (proper : K < m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    TiedSafeReach X Y m r M (m-(t+K)) := by
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have tp : t < p := by omega
  have pm : p ≤ m := by have := G.three; omega
  let L := p/t
  let R := p%t
  let N := L+1
  have L2 : 2 ≤ L := (Nat.le_div_iff_mul_le t0).2 (by omega)
  have N3 : 3 ≤ N := by dsimp [N]; omega
  have Rpos : 0 < R := by
    have ne : p%t ≠ 0 := fun eq => nondiv (Nat.dvd_of_mod_eq_zero eq)
    dsimp [R]
    omega
  have Rlt : R < t := Nat.mod_lt _ t0
  have decomp : R+t*L = p := Nat.mod_add_div p t
  have lastadd : L*t+R = p := by nlinarith [decomp]
  have lastIndex : L*t = p-R := by omega
  have Rm : R < m := by omega
  have diag : Guard.layer Y m 0 R = W (R : ℤ) := by
    unfold Guard.layer
    rw [ite_eq_left (by omega), Nat.add_zero, P.diag R Rpos Rm]
  have Rzero : Guard.layer Y m 0 R = 0 := by
    rw [diag, P.low (R : ℤ) (by exact_mod_cast Rpos) (by exact_mod_cast Rlt)]
  have lift := P.tied_last_period_leading G (x := R) Rpos (by omega)
  have idx : m-p+R = m-L*t := by omega
  rw [idx] at lift
  have lastzero : Guard.layer Y m 0 (m-L*t) = 0 := lift.symm.trans Rzero
  let C : ℕ → HField := fun j => Guard.layer Y m 0 (m-j*t)
  have endvalue : C (N-1) = 0 := by
    simpa only [C, N, Nat.add_sub_cancel] using lastzero
  have ends : C (N-1) ≠ C 1 := by
    rw [endvalue]
    exact Ne.symm (by simpa only [C, one_mul] using anchor)
  obtain ⟨a, a0, aN, change, flat⟩ := tied_first_profile_change C N3 ends
  have aL : a+1 ≤ L := by dsimp [N] at aN; omega
  have ap : (a+1)*t < p := by nlinarith [lastadd]
  have flata : ∀ j, 0 < j → j ≤ a →
      Guard.layer Y m 0 (m-j*t) = Guard.layer Y m 0 (m-t) := by
    intro j j0 ja
    simpa only [C, one_mul] using flat j j0 ja
  obtain ⟨reacha, reachnext⟩ :=
    G.tied_wrap_reachable_transition t0 ht hhp hr support room anchor a0 ap flata
  have active_a : Guard.layer Y m 0 (m-a*t) ≠ 0 := by
    rw [flata a a0 (by omega)]
    exact anchor
  have transition : Guard.layer Y m 0 (m-(a+1)*t) ≠ Guard.layer Y m 0 (m-a*t) := by
    simpa only [C] using change
  exact G.tied_wrap_transition_edge P t0 ht hhp hr support period K0 proper
    room a0 ap transition active_a reacha reachnext

/-- The period-edge landing is physically reached in both divisibility
branches; the nondivisible branch uses the fitted reflected-remainder wrap. -/
theorem Guard.tied_all_period_edges
    {X Y : ℕ → ℕ → HField} {m p q h t d r M K : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (period : p ∣ K) (K0 : 0 < K) (proper : K < m) (room : m+r ≤ M)
    (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    TiedSafeReach X Y m r M (m-(t+K)) := by
  by_cases divides : t ∣ p
  · exact G.tied_period_edge_from_first_change P t0 ht divides
      (P.tied_wrap_anchor_twice_lt G t0 anchor) hr support period K0 proper room anchor
  · exact G.tied_nondivisible_period_edge P t0 ht hhp divides hr support
      period K0 proper room anchor

/-- Every actual leading-support walk edge has a fitted, physically
established safe landing, also when `t` does not divide `p`. -/
theorem Guard.tied_wrap_connectivity
    {X Y : ℕ → ℕ → HField} {m p q h t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0) :
    ∀ j, 0 < j → j < m/p → X (m-j*p) (j*p) ≠ 0 →
      ∀ i, i+j < m/p → TiedSafeReach X Y m r M (m-(t+(i+j)*p)) := by
  intro j j0 jm active i hij
  have p0 : 0 < p := by have := G.room; omega
  have pN : p*(m/p) = m := Nat.mul_div_cancel' G.p_dvd
  have mul : (i+j+1)*p ≤ m := by
    have h := Nat.mul_le_mul_right p (show i+j+1 ≤ m/p by omega)
    rwa [mul_comm (m/p) p, pN] at h
  have pos : 0 < (i+j)*p := Nat.mul_pos (by omega) p0
  have proper : (i+j)*p < m := by nlinarith
  exact G.tied_all_period_edges P t0 ht hhp hr support
    (dvd_mul_left p (i+j)) pos proper room anchor

/-- The no-positive-history tied last square under the displayed physical
guard, profile, grid, gap, box and original probe hypotheses; no divisibility
between `t` and `p`, landing or coverage hypothesis is imposed. -/
theorem Guard.tied_wrap_last_square
    {X Y : ℕ → ℕ → HField} {m p q h t d r M : ℕ} {W : ℤ → HField}
    (G : Guard X Y m m 1 p) (P : Profile Y m m p q t d W)
    (pol : ∀ a ≤ M, ∀ b ≤ M, ∀ c ≤ M,
      (∑ e ∈ range (b+1), X a e * Y (b-e) c + ∑ e ∈ range (a+1), X e b * Y c (a-e))
      + (∑ e ∈ range (c+1), X b e * Y (c-e) a + ∑ e ∈ range (b+1), X e c * Y a (b-e))
      + (∑ e ∈ range (a+1), X c e * Y (a-e) b + ∑ e ∈ range (c+1), X e a * Y b (c-e)) = 0)
    (lower : ∀ a b, m < a+b → a+b < m+r → X a b = 0) (r0 : 0 < r)
    (t0 : 0 < t) (ht : h ∣ t) (hhp : h ∣ p)
    (hr : ¬h ∣ r) (support : ∀ j ≤ m, Y j (m-j) ≠ 0 → h ∣ j)
    (room : m+r ≤ M) (anchor : Guard.layer Y m 0 (m-t) ≠ 0)
    (probe : Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-p)) :
    ∀ k, k < m/p →
      Guard.layer Y m r (m-t) = Guard.layer Y m r (m-t-k*p) ∧
      (0 < k → X (m-k*p) (k*p) ≠ 0 → X (m-k*p) (r+k*p) = X m r) := by
  have coverage := G.tied_wrap_connectivity P t0 ht hhp hr support room anchor
  have tp2 := P.tied_wrap_anchor_twice_lt G t0 anchor
  have tp : t < p := by omega
  have walk := G.tied_probe_walk_of_safe_reach P pol lower r0 hhp ht hr support
    t0 tp room coverage probe
  intro k km
  refine ⟨walk k km, ?_⟩
  intro k0 active
  exact G.tied_last_square_of_safe_reach P pol lower r0 hhp ht hr support
    t0 tp room anchor coverage probe k0 km active

end SkewExistenceAyb.Induction
