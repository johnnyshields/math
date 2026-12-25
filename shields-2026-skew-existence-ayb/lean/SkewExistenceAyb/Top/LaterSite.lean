/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Top.Mixed
import SkewExistenceAyb.Algebra.Age

/-!
# The first site later than the divisor

Formalizes `shields-2026-skew-existence-ayb.tex`, `subsec:later-full`, and with it the whole
regular induction of `sec:top` in the case `q ≠ p` (so `q ≥ 2p`):
`TopLists.later_induction` gives, at every grade `0 < r < p`, the vanishing of the regular `x^r`,
the gridding of `x^r`, and the `p`-period of `y^r` on the regular classes and, when `d ∤ r - H`,
on its whole fitted range.
-/

namespace SkewExistenceAyb.Top

open Function Finset

variable {K : Type*} [Field K] [CharZero K] {N p d H q : ℤ} {G : ℤ → K} {x y : ℕ → ℤ → K}

omit [CharZero K] in
/-- Translation along a fiber of an additive map leaves the sum over the fiber unchanged. -/
theorem sum_fiber_sub_eq_zero {A B : Type*} [AddCommGroup A] [Fintype A] [AddCommGroup B]
    [DecidableEq B] (π : A →+ B) (c : B) (f : A → K) {s : A} (hs : π s = 0) :
    ∑ z ∈ univ.filter (fun z => π z = c), (f z - f (z + s)) = 0 := by
  rw [sum_sub_distrib, sub_eq_zero]
  symm
  refine sum_equiv (Equiv.addRight s) (fun z => ?_) fun z _ => rfl
  simp [hs]

/-- A combination of the difference along an orbit and a term invariant along it: both vanish. -/
theorem orbit_eq {A : Type*} [AddCommGroup A] [Finite A] (Y P : A → K) (a : A) {c : K}
    (hc : c ≠ 0) (S : A → Prop) (hS : ∀ z, S z → S (z + a)) (hP : ∀ z, S z → P (z + a) = P z)
    (heq : ∀ z, S z → c * (Y z - Y (z + a)) + P z = 0) {z : A} (hz : S z) : Y (z + a) = Y z := by
  have hn : ∀ n : ℕ, S (z + n • a) ∧ P (z + n • a) = P z ∧
      c * (Y z - Y (z + n • a)) + n * P z = 0 := by
    intro n
    induction n with
    | zero => simp [hz]
    | succ n ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      rw [succ_nsmul, ← add_assoc]
      refine ⟨hS _ h1, (hP _ h1).trans h2, ?_⟩
      have := heq _ h1
      rw [h2] at this
      push_cast
      linear_combination h3 + this
  have h := (hn (addOrderOf a)).2.2
  rw [addOrderOf_nsmul_eq_zero, add_zero, sub_self, mul_zero, zero_add] at h
  have hP0 : P z = 0 :=
    (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 (addOrderOf_pos a).ne')
  have := heq z hz
  rw [hP0, add_zero] at this
  exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hc)).symm

namespace TopLists

omit [Field K] [CharZero K] in
/-- A period `n` on a set of positions stable under `n` reduces a fitted position modulo `n`. -/
theorem _root_.SkewExistenceAyb.Top.TopData.y_emod {v : ℕ} {n : ℤ} (hn : 0 < n) (P : ℤ → Prop)
    (hP : ∀ i m : ℤ, P (i + m * n) ↔ P i)
    (hper : ∀ i, P i → 0 ≤ i → i + n ≤ N → i + n ≤ N + H - v → y v (i + n) = y v i)
    {i : ℤ} (hi : P i) (h0 : 0 ≤ i) (hN : i ≤ N) (hH : i ≤ N + H - v) :
    y v i = y v (i % n) := by
  have key : ∀ m : ℕ, ∀ j, P j → 0 ≤ j → j + m * n ≤ N → j + m * n ≤ N + H - v →
      y v (j + m * n) = y v j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro j hj hj0 h1 h2
      have e : j + ((m + 1 : ℕ) : ℤ) * n = j + m * n + n := by push_cast; ring
      rw [e] at h1 h2 ⊢
      have hm : 0 ≤ (m : ℤ) * n := by positivity
      rw [hper _ ((hP _ _).2 hj) (by omega) h1 h2]
      exact ih j hj hj0 (by omega) (by omega)
  have hq : 0 ≤ i / n := Int.ediv_nonneg h0 hn.le
  have e : i % n + ((i / n).toNat : ℤ) * n = i := by
    rw [Int.toNat_of_nonneg hq]
    exact Int.emod_add_ediv_mul i n
  have hPm : P (i % n) := by
    rw [← hP (i % n) (i / n), Int.emod_add_ediv_mul]
    exact hi
  have := key (i / n).toNat (i % n) hPm (Int.emod_nonneg _ hn.ne') (e.le.trans hN) (e.le.trans hH)
  rwa [e] at this

omit [CharZero K] in
/-- An odd profile without the period `r` changes under `r` at a regular position. -/
theorem exists_change [CharZero K] (T : TopLists N p d H q G x y) {r : ℤ} (hr : ¬d ∣ r) :
    ∃ c : ℤ, ¬d ∣ c ∧ ¬d ∣ H - r - c ∧ G (c + r) ≠ G c := by
  by_contra hcon
  have hd := T.d_pos
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = d := ⟨d.toNat, by omega⟩
  have : NeZero n := ⟨by omega⟩
  -- the increment, on `ℤ / d`
  set D : ZMod n → K := fun z => G (z.val + r) - G z.val with hD
  have hval : ∀ a : ℤ, D a = G (a + r) - G a := fun a => by
    have e : d ∣ ((a : ZMod n).val : ℤ) - a := by
      rw [ZMod.val_intCast, ← hn]
      exact ⟨-(a / n), by rw [Int.emod_def]; ring⟩
    simp only [hD]
    rw [T.G_congr e, T.G_congr (b := ((a : ZMod n).val : ℤ) + r) (c := a + r)
      (by rwa [add_sub_add_right_eq_sub])]
  have hsum : ∑ z, D z = 0 := by
    have h1 : ∀ z : ZMod n, D z = G ((z + (r : ZMod n)).val) - G z.val := fun z => by
      obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
      rw [hval, ← Int.cast_add]
      have e : ∀ b : ℤ, G ((b : ZMod n).val) = G b := fun b => by
        refine T.G_congr ?_
        rw [ZMod.val_intCast, ← hn]
        exact ⟨-(b / n), by rw [Int.emod_def]; ring⟩
      rw [e, e]
    simp only [h1, sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight (r : ZMod n)) _ (fun z => G z.val) fun _ => rfl
  set w : ZMod n := ((H - r : ℤ) : ZMod n) with hw
  have hzero : ∀ z : ZMod n, z ≠ 0 → z ≠ w → D z = 0 := by
    intro z h0 h1
    obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
    rw [hval, sub_eq_zero]
    by_contra h
    refine hcon ⟨a, fun c => h0 ?_, fun c => h1 ?_, h⟩
    · rwa [ZMod.intCast_zmod_eq_zero_iff_dvd, hn]
    · rw [hw, ZMod.intCast_eq_intCast_iff_dvd_sub, hn]
      exact c
  have hsymm : D w = D 0 := by
    have h0 : D 0 = G r - G 0 := by
      have := hval 0
      rwa [Int.cast_zero, zero_add] at this
    have h1 : G (H - r) = -G r := T.G_odd r
    have h2 : G H = -G 0 := by
      have := T.G_odd 0
      rwa [sub_zero] at this
    rw [h0, hw, hval, sub_add_cancel, h1, h2]
    ring
  have h0 : D 0 = 0 := by
    by_cases hw0 : w = 0
    · rwa [Fintype.sum_eq_single 0 fun z hz => hzero z hz (hw0.symm ▸ hz)] at hsum
    · rw [Fintype.sum_eq_add 0 w (Ne.symm hw0) fun z hz => hzero z hz.1 hz.2, hsymm,
        ← two_mul] at hsum
      exact (mul_eq_zero.1 hsum).resolve_left two_ne_zero
  have hall : ∀ z, D z = 0 := fun z => by
    by_cases h1 : z = 0
    · rw [h1, h0]
    by_cases h2 : z = w
    · rw [h2, hsymm, h0]
    exact hzero z h1 h2
  refine hr (T.G_least r fun a => ?_)
  have := hall a
  rwa [hval, sub_eq_zero] at this

/-- Averaging `eq:full-mixed` over a regular class of a cycle on which all the lists up to grade
`r` are periodic: the current term of `x` vanishes. -/
theorem average (T : TopLists N p d H q G x y) (hqp : q ≠ p) {r : ℕ} (hr0 : 0 < r)
    (hrp : (r : ℤ) < p) (hreg : XRegular d x r)
    (hx : ∀ u, 0 < u → u < r → XGrid N p d q x u) (n : ℕ) [NeZero n] (hdn : d ∣ n)
    (hper : ∀ v : ℕ, v ≤ r → 0 < v → ∀ i, ¬d ∣ i → ¬d ∣ H - v - i → 0 ≤ i → i + n ≤ N →
      i + n ≤ N + H - v → y v (i + n) = y v i)
    {a : ℤ} (hda : d ∣ a) (haH : H ≤ a) (hfit : a + n + r ≤ N) (j : ℤ) :
    x r a * (G (j + r) - G j) = 0 := by
  have hd := T.d_pos
  have hH0 := T.H_nonneg
  have ha0 : 0 ≤ a := hH0.trans haH
  by_cases hdr : d ∣ (r : ℤ)
  · rw [T.G_congr (b := j + r) (c := j) (by rwa [add_sub_cancel_left]), sub_self, mul_zero]
  obtain ⟨c, hc1, hc2, hc3⟩ := T.exists_change hdr
  refine mul_eq_zero_of_left ?_ _
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = d := ⟨d.toNat, by omega⟩
  have hmn : m ∣ n := by
    rw [← Int.natCast_dvd_natCast, hm]
    exact hdn
  set π : ZMod n →+ ZMod m := (ZMod.castHom hmn (ZMod m)).toAddMonoidHom with hπ
  have hπint : ∀ b : ℤ, π (b : ZMod n) = (b : ZMod m) := fun b => by
    change ZMod.castHom hmn (ZMod m) (b : ZMod n) = _
    rw [map_intCast]
  have hπ0 : ∀ b : ℤ, d ∣ b → π (b : ZMod n) = 0 := fun b hb => by
    rw [hπint, ZMod.intCast_zmod_eq_zero_iff_dvd, hm]
    exact hb
  have hn0 : (0 : ℤ) < n := Int.natCast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  set Y : ℕ → ZMod n → K := fun v z => y v z.val with hY
  -- every list up to grade `r` is read on the cycle
  have hread : ∀ v : ℕ, v ≤ r → 0 < v → ∀ i, d ∣ i - c ∨ d ∣ i - c - (r - v) → 0 ≤ i →
      i ≤ N → i ≤ N + H - v → (d ∣ (r : ℤ) - v) → y v i = Y v (i : ZMod n) := by
    intro v hv hv0 i hi h0 hN hH hrv
    have hic : d ∣ i - c := by
      rcases hi with h | h
      · exact h
      · have := h.add hrv
        rwa [sub_add_cancel] at this
    have hstab : ∀ b k : ℤ, d ∣ b + k * n - c ↔ d ∣ b - c := fun b k => by
      rw [show b + k * n - c = b - c + k * n by ring]
      exact dvd_add_left (hdn.mul_left k)
    have := TopData.y_emod (N := N) (H := H) (y := y) (v := v) hn0 (fun b => d ∣ b - c) hstab
      (fun b hb h0 h1 h2 => hper v hv hv0 b (fun e => hc1 (by
          have := e.sub hb
          rwa [sub_sub_cancel] at this)) (fun e => hc2 (by
          have := (e.add hb).sub hrv
          rwa [show H - (v : ℤ) - b + (b - c) - (r - v) = H - r - c by ring] at this))
        h0 h1 h2) hic h0 hN hH
    rw [this]
    simp only [hY]
    rw [ZMod.val_intCast]
  set S := univ.filter (fun z : ZMod n => π z = (c : ZMod m)) with hS
  have hcard : (S.card : K) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨(c : ZMod n), ?_⟩)
    simp [hS, hπint]
  -- the equation at each position of the class
  have heq : ∀ z ∈ S, x 0 a * (Y r z - Y r (z + a))
      + ∑ u ∈ Ico 1 r, x u a * (Y (r - u) z - Y (r - u) (z + ((a + u : ℤ) : ZMod n)))
      + x r a * (G (c + r) - G c) = 0 := by
    intro z hz
    have hzv := z.val_lt
    set t : ℤ := (z.val : ℤ) with ht
    have htz : (t : ZMod n) = z := by rw [ht, Int.cast_natCast, ZMod.natCast_zmod_val]
    have htc : d ∣ t - c := by
      have h1 : π (t : ZMod n) = (c : ZMod m) := by rw [htz]; exact (mem_filter.1 hz).2
      rw [hπint, ZMod.intCast_eq_intCast_iff_dvd_sub, hm] at h1
      have := h1.neg_right
      rwa [neg_sub] at this
    have htn : t < n := by omega
    have ht0 : 0 ≤ t := by omega
    have hdt : ¬d ∣ t := fun e => hc1 (by
      have := e.sub htc
      rwa [sub_sub_cancel] at this)
    have hdk : ¬d ∣ N + H - r - a - t := fun e => hc2 (by
      have := ((e.add htc).add hda).sub (T.d_dvd.trans T.p_dvd_N)
      rwa [show N + H - r - a - t + (t - c) + a - N = H - r - c by ring] at this)
    have hm := T.mixed hr0 hrp.le hreg hx hda hdt hdk ha0 (by omega) ht0 (by omega)
      (k := N + H - r - a - t) (by omega) (by omega) (by ring)
    have hcap : ∀ b b', capTerm p q x y r b b' = 0 := fun b b' =>
      ite_eq_right fun h => hqp h.1
    rw [hcap, hcap, add_zero, add_zero] at hm
    have hG : G (t + r) - G t = G (c + r) - G c := by
      rw [T.G_congr (b := t + r) (c := c + r) (by rwa [add_sub_add_right_eq_sub]),
        T.G_congr htc]
    rw [hG] at hm
    have h0 : diff y r t a = Y r z - Y r (z + a) := by
      rw [diff, hread r le_rfl hr0 t (Or.inl htc) ht0 (by omega) (by omega) (by simp),
        htz]
      by_cases hxa : x 0 a = 0
      swap
      · have hpa := T.x_zero a hxa
        rw [hread r le_rfl hr0 (t + a) (Or.inl (by
          rw [show t + a - c = t - c + a by ring]
          exact htc.add hda)) (by omega) (by omega) (by omega) (by simp), Int.cast_add, htz]
      · rw [hread r le_rfl hr0 (t + a) (Or.inl (by
          rw [show t + a - c = t - c + a by ring]
          exact htc.add hda)) (by omega) (by omega) (by omega) (by simp), Int.cast_add, htz]
    have h1 : ∑ u ∈ Ico 1 r, x u a * diff y (r - u) t (a + u)
        = ∑ u ∈ Ico 1 r, x u a * (Y (r - u) z - Y (r - u) (z + ((a + u : ℤ) : ZMod n))) := by
      refine sum_congr rfl fun u hu => ?_
      rw [mem_Ico] at hu
      by_cases hxu : x u a = 0
      · rw [hxu, zero_mul, zero_mul]
      have hdu : d ∣ (u : ℤ) := by
        rcases hx u (by omega) hu.2 a hxu with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · exact absurd h hqp
      have hv : (((r - u : ℕ)) : ℤ) = r - u := by omega
      have hrv : d ∣ (r : ℤ) - ((r - u : ℕ) : ℤ) := by rwa [hv, sub_sub_cancel]
      rw [diff, hread (r - u) (by omega) (by omega) t (Or.inl htc) ht0 (by omega) (by omega) hrv,
        hread (r - u) (by omega) (by omega) (t + (a + u)) (Or.inl (by
          rw [show t + (a + u) - c = t - c + a + u by ring]
          exact (htc.add hda).add hdu)) (by omega) (by omega) (by omega) hrv,
        Int.cast_add t, htz]
    rw [h0, h1] at hm
    exact hm
  have hsum := sum_eq_zero heq
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_comm, sum_const, nsmul_eq_mul] at hsum
  have e0 : ∑ z ∈ S, (Y r z - Y r (z + a)) = 0 :=
    sum_fiber_sub_eq_zero π _ _ (hπ0 a hda)
  have e1 : ∑ u ∈ Ico 1 r, ∑ z ∈ S,
      x u a * (Y (r - u) z - Y (r - u) (z + ((a + u : ℤ) : ZMod n))) = 0 := by
    refine sum_eq_zero fun u hu => ?_
    rw [mem_Ico] at hu
    by_cases hxu : x u a = 0
    · exact sum_eq_zero fun _ _ => by rw [hxu, zero_mul]
    have hdu : d ∣ (u : ℤ) := by
      rcases hx u (by omega) hu.2 a hxu with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd h hqp
    rw [← mul_sum]
    exact mul_eq_zero_of_right _ (sum_fiber_sub_eq_zero π _ _ (hπ0 _ (hda.add hdu)))
  rw [e0, e1, mul_zero, zero_add, zero_add] at hsum
  have := (mul_eq_zero.1 hsum).resolve_left hcard
  exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hc3)

omit [CharZero K] in
/-- The interior active positions and `q` generate `p ℤ`, so a subgroup of `ℤ / q` containing the
former contains `p`. -/
theorem mem_of_interior (T : TopLists N p d H q G x y) {nq : ℕ} (hnq : (nq : ℤ) = q)
    (S : AddSubgroup (ZMod nq))
    (h : ∀ a, q < a → a < N - q → x 0 a ≠ 0 → (a : ZMod nq) ∈ S) : (p : ZMod nq) ∈ S := by
  have hq0 : ((q : ℤ) : ZMod nq) = 0 := by rw [← hnq, Int.cast_natCast, ZMod.natCast_self]
  have hN : ((N : ℤ) : ZMod nq) ∈ S := by
    obtain ⟨a, h1, h2, h3⟩ := T.interior
    have h4 : x 0 (N - a) ≠ 0 := by
      have := T.x_odd 0 a
      rw [Nat.cast_zero, sub_zero] at this
      rw [this]
      exact neg_ne_zero.2 h3
    have := S.add_mem (h a h1 h2 h3) (h (N - a) (by omega) (by omega) h4)
    rwa [← Int.cast_add, add_sub_cancel] at this
  have hsupp : support (x 0) ⊆ S.comap (Int.castAddHom (ZMod nq)) := by
    intro a ha
    rw [mem_support] at ha
    have := T.x_supp 0 a ha
    rw [Nat.cast_zero, sub_zero] at this
    change ((a : ℤ) : ZMod nq) ∈ S
    rcases eq_or_lt_of_le this.1 with e | h1
    · rw [← e, hq0]
      exact S.zero_mem
    rcases eq_or_lt_of_le this.2 with e | h2
    · rw [e, Int.cast_sub, hq0, sub_zero]
      exact hN
    exact h a h1 h2 ha
  have := (AddSubgroup.closure_le _).2 hsupp
  rw [T.x_zero_gen, AddSubgroup.zmultiples_le] at this
  exact this

/-- The anchor and the interior orbits: a list on `ℤ / q` satisfying, at each interior active
position, the difference equation with a term depending only on the class modulo `p`, has period
`p` on the classes where the equation holds. -/
theorem cycle_period (T : TopLists N p d H q G x y) {np nq : ℕ} [NeZero nq]
    (hnp : (np : ℤ) = p) (hnq : (nq : ℤ) = q) (hpq : np ∣ nq) (C : ZMod np → Prop)
    (Y : ZMod nq → K) (Q : ℤ → ZMod np → K)
    (h : ∀ a, q < a → a < N - q → x 0 a ≠ 0 → ∀ z, C (ZMod.castHom hpq (ZMod np) z) →
      x 0 a * (Y z - Y (z + a)) + Q a (ZMod.castHom hpq (ZMod np) z) = 0)
    {z : ZMod nq} (hz : C (ZMod.castHom hpq (ZMod np) z)) : Y (z + p) = Y z := by
  set π := ZMod.castHom hpq (ZMod np) with hπ
  let S : AddSubgroup (ZMod nq) :=
    { carrier := {s | π s = 0 ∧ ∀ z, C (π z) → Y (z + s) = Y z}
      zero_mem' := ⟨map_zero π, fun z _ => by rw [add_zero]⟩
      add_mem' := fun {s t} hs ht => ⟨by rw [map_add, hs.1, ht.1, add_zero], fun z hz => by
        rw [← add_assoc, ht.2 _ (by rwa [map_add, hs.1, add_zero]), hs.2 z hz]⟩
      neg_mem' := fun {s} hs => ⟨by rw [map_neg, hs.1, neg_zero], fun z hz => by
        have := hs.2 (z + -s) (by rwa [map_add, map_neg, hs.1, neg_zero, add_zero])
        rwa [neg_add_cancel_right, eq_comm] at this⟩ }
  refine (T.mem_of_interior hnq S fun a h1 h2 h3 => ?_).2 z hz
  have hπa : π (a : ZMod nq) = 0 := by
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, hnp]
    exact T.x_zero a h3
  refine ⟨hπa, fun w hw => ?_⟩
  refine orbit_eq Y (fun z => Q a (π z)) (a : ZMod nq) h3 (fun z => C (π z)) (fun z hz => ?_)
    (fun z _ => ?_) (fun z hz => h a h1 h2 h3 z hz) hw
  · rwa [map_add, hπa, add_zero]
  · rw [map_add, hπa, add_zero]

end TopLists

end SkewExistenceAyb.Top
