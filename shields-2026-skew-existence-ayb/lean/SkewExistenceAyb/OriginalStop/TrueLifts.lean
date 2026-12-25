/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.OriginalStop.Averages
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# True lifts on the old class in `lem:original-stop`

At a position `i` on `H` modulo `L` the equation `eq:first-full` leaves
`c₀ (Z^r_i - W_r(i))` against the older terms (`eq:first-residual`).  The older terms are removed by
a block average, by the walk of `eq:first-active-walk`, or by the identity at the mirror site.
-/

namespace SkewExistenceAyb.OriginalStop

open Finset SkewExistenceAyb

variable {K : Type*} [Field K]

/-- A sum over one period does not move under a shift. -/
theorem sum_range_shift {f : ℕ → K} {g : ℕ} (per : ∀ k, f (k + g) = f k) (d : ℕ) :
    ∑ k ∈ range g, f (k + d) = ∑ k ∈ range g, f k := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have h1 := sum_range_succ (fun k => f (k + d)) g
    have h2 := sum_range_succ' (fun k => f (k + d)) g
    rw [Nat.add_comm g d, per] at h1
    rw [h1, Nat.zero_add] at h2
    have : ∑ k ∈ range g, f (k + 1 + d) = ∑ k ∈ range g, f (k + d) := (add_right_cancel h2).symm
    rw [← ih, ← this]
    exact sum_congr rfl fun k _ => by rw [show k + (d + 1) = k + 1 + d by omega]

/-- A sum over an interval supported on the multiples of `L`. -/
theorem sum_multiples {f : ℕ → K} {L M N : ℕ} (L0 : 0 < L) (supp : ∀ y < M, f y ≠ 0 → L ∣ y)
    (hN : M ≤ N * L) :
    ∑ y ∈ range M, f y = ∑ A ∈ range N, if A * L < M then f (A * L) else 0 := by
  rw [← sum_filter]
  symm
  refine sum_of_injOn (fun A => A * L) (fun u _ v _ e => Nat.eq_of_mul_eq_mul_right L0 e)
    (fun A hA => ?_) (fun y hy hy' => ?_) (fun A _ => rfl)
  · exact mem_range.2 (mem_filter.1 hA).2
  · by_contra c0
    have hy1 := mem_range.1 hy
    obtain ⟨A, rfl⟩ := supp y hy1 c0
    refine hy' ⟨A, mem_filter.2 ⟨mem_range.2 ?_, by rwa [mul_comm]⟩, mul_comm A L⟩
    by_contra h
    have : N * L ≤ L * A := by
      rw [mul_comm L]
      exact Nat.mul_le_mul_right L (by omega)
    omega

/-- The list `C^w` on the class `j₀` modulo `L`. -/
def cls0 (Y : ℕ → ℕ → K) (n q ℓ P j0 w : ℕ) (u : ZMod P) : K :=
  tabC Y n w ((j0 + u.val * (q * ℓ) : ℕ) : ℤ)

namespace StopData

variable {X Y : ℕ → ℕ → K} {n e a H Q R q ℓ P h j0 : ℕ} {c : ZMod ℓ → K}
  [NeZero ℓ] [NeZero P]

theorem safe_j0 [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) (k : ℕ) :
    Safe q ℓ H ((j0 + k * (q * ℓ) : ℕ) : ℤ) := by
  obtain ⟨-, -, -, -, isafe, -⟩ := D.probe_facts
  have d : ((q * ℓ : ℕ) : ℤ) ∣ (probe q ℓ j0 : ℤ) - ((j0 + k * (q * ℓ) : ℕ) : ℤ) := by
    have e1 : ((q * ℓ : ℕ) : ℤ) ∣ (probe q ℓ j0 : ℤ) - j0 := by
      unfold probe
      split_ifs with h0
      · rw [h0]
        simp
      · simp
    have := dvd_sub e1 (dvd_mul_left ((q * ℓ : ℕ) : ℤ) k)
    rwa [show (probe q ℓ j0 : ℤ) - j0 - k * ((q * ℓ : ℕ) : ℤ)
      = probe q ℓ j0 - ((j0 + k * (q * ℓ) : ℕ) : ℤ) by push_cast; ring] at this
  intro c1
  apply isafe
  have := dvd_add d c1
  rwa [sub_add_sub_cancel] at this

/-- The positions of the class `j₀` shifted by multiples of `L` are read on the cycle. -/
theorem C_cls0 [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ} (hw : w < H + a)
    (off : ¬q ∣ w) (k d : ℕ) (fit : j0 + (k + d) * (q * ℓ) + w ≤ n + e) :
    tabC Y n w ((j0 + (k + d) * (q * ℓ) : ℕ) : ℤ)
      = cls0 Y n q ℓ P j0 w ((k + d : ℕ) : ZMod P) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have w1 : 1 ≤ w := Nat.one_le_iff_ne_zero.2 fun h0 => off (h0 ▸ dvd_zero _)
  unfold cls0
  set u := ((k + d : ℕ) : ZMod P).val with hu
  have hum : u = (k + d) % P := ZMod.val_natCast _ _
  have j0lt := D.j0_lt
  have small : j0 + u * (q * ℓ) ≤ q * (ℓ * P) := by
    have : u + 1 ≤ P := by
      rw [hum]
      exact Nat.mod_lt _ (NeZero.pos P)
    have := Nat.mul_le_mul_right (q * ℓ) this
    rw [add_mul, one_mul] at this
    have e1 : q * (ℓ * P) = P * (q * ℓ) := by ring
    omega
  have := D.a_le
  have := D.a_lt
  have := D.H_pos
  refine D.C_congr w1 hw (by omega) (by exact_mod_cast fit) (by omega) (by omega) ?_
    (D.safe_j0 _) ?_
  · have e1 : (k + d) * (q * ℓ) = u * (q * ℓ) + (k + d) / P * (q * (ℓ * P)) := by
      conv_lhs => rw [← Nat.mod_add_div (k + d) P, ← hum]
      ring
    rw [e1]
    push_cast
    exact ⟨((k + d) / P : ℕ), by push_cast; ring⟩
  · intro c1
    apply off
    have h1 := D.q_L.trans c1
    have h2 : (q : ℤ) ∣ ((j0 + (k + d) * (q * ℓ) : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.2 (dvd_add D.q_j0 ((dvd_mul_right q ℓ).mul_left _))
    have := dvd_sub h1 h2
    rw [add_sub_cancel_right] at this
    exact Int.natCast_dvd_natCast.1 this

/-- **`eq:first-residual`.** -/
theorem residual [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ} (hr : r ≤ R)
    (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w)
    {i : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i < n) (ir : i + a + r ≤ n + e) (ui : ¬Safe q ℓ H i)
    (k : ℕ) (jn : j0 + k * (q * ℓ) ≤ n) (jr : j0 + k * (q * ℓ) + a + r ≤ n + e)
    (jI : ((j0 + k * (q * ℓ) : ℕ) : ℤ) < n - i) :
    c ((j0 / q : ℕ) : ZMod ℓ) * (tabZ X n a r i - cycW X n a q (ℓ * P) r (cls q (ℓ * P) i))
      + ∑ y ∈ range (H + a), tabX X n H y i
        * (tabC Y n (H + a + r - y) ((j0 + k * (q * ℓ) : ℕ) : ℤ)
          - tabC Y n (H + a + r - y) (((j0 + k * (q * ℓ) : ℕ) : ℤ) + i - H + y)) = 0 := by
  classical
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.e_lt
  have := D.e_lt_L
  have := D.a_lt
  have := D.R_lt
  have := D.R_old
  have := D.H_pos
  have := D.H_le
  have hq := D.q_pos
  have j0lt := D.j0_lt
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  set jj := j0 + k * (q * ℓ) with hjj
  set j : ℤ := (jj : ℤ) with hj
  have ui' : ((q * ℓ : ℕ) : ℤ) ∣ i - H := not_not.1 ui
  have qi : (q : ℤ) ∣ i := by
    have := dvd_add (D.q_L.trans ui') D.q_H
    rwa [sub_add_cancel] at this
  have qj : (q : ℤ) ∣ j :=
    Int.natCast_dvd_natCast.2 (dvd_add D.q_j0 ((dvd_mul_right q ℓ).mul_left _))
  have sj : Safe q ℓ H j := D.safe_j0 k
  have jnn : (0 : ℤ) ≤ j := Int.natCast_nonneg _
  have cj : ((j / q : ℤ) : ZMod ℓ) = ((j0 / q : ℕ) : ZMod ℓ) := by
    have : j / q = ((j0 / q : ℕ) : ℤ) + k * ℓ := by
      rw [hj, hjj, Nat.cast_add, Nat.cast_mul, Nat.cast_mul q,
        show (k : ℤ) * (q * ℓ) = q * (k * ℓ) by ring, Int.add_mul_ediv_left _ _ hq',
        Int.natCast_ediv]
    rw [this]
    push_cast
    rw [ZMod.natCast_self, mul_zero, add_zero, ← Int.natCast_ediv, Int.cast_natCast]
  have ci : ((i / q : ℤ) : ZMod ℓ) = (h : ZMod ℓ) := not_not.1 ((D.safe_iff qi).not.1 ui)
  have ch : c (h : ZMod ℓ) = -c 0 := by simpa using D.odd 0
  have gap : ((q * ℓ : ℕ) : ℤ) - j0 ≤ (n : ℤ) - i - j := by
    have L1 : ((q * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - i := by
      have := dvd_sub D.L_nH ui'
      rwa [show (n : ℤ) - H - (i - H) = n - i by ring] at this
    have L2 : ((q * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - i - j + j0 := by
      have e1 : j = (j0 : ℤ) + k * ((q * ℓ : ℕ) : ℤ) := by rw [hj, hjj]; push_cast; ring
      have := dvd_sub L1 (dvd_mul_left ((q * ℓ : ℕ) : ℤ) k)
      rwa [show (n : ℤ) - i - k * ((q * ℓ : ℕ) : ℤ) = n - i - j + j0 by rw [e1]; ring] at this
    have := Int.le_of_dvd (by omega) L2
    omega
  set l : ℤ := n - (a + r) - i - j with hl
  have offl : ¬(q : ℤ) ∣ l := fun c1 => off <| Int.natCast_dvd_natCast.1 <| by
    have := dvd_sub (dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 D.q_n) qi) qj) c1
    rwa [show (n : ℤ) - i - j - l = ((a + r : ℕ) : ℤ) by rw [hl]; push_cast; ring] at this
  have l0 : -(e : ℤ) ≤ l := by omega
  -- the third site is at most `n`
  have l1 : l ≤ n := by
    by_cases h0 : j0 = 0
    · have i00 : 0 ≤ i := by
        by_contra neg
        have C1 : tabC Y n 0 i = 0 := zent_neg_right Y (by simpa using neg)
        have c0 : c 0 ≠ 0 := by
          have := D.c_j0
          rwa [h0, Nat.zero_div, Nat.cast_zero] at this
        rw [D.leading i i0 i1 (by omega) qi (Or.inr (D.h_ne c0)), ci, ch, neg_eq_zero] at C1
        have := D.c_j0
        rw [h0, Nat.zero_div, Nat.cast_zero] at this
        exact this C1
      omega
    · have : q ≤ j0 := Nat.le_of_dvd (by omega) D.q_j0
      omega
  have full := first_full_of_polarized D.X_skew D.Y_skew D.X_low D.Y_low D.pol (a := a) (r := r)
    (i := i) (j := j) (l := l) i0 (by omega) (by omega) (by omega) l0 l1 (by omega)
  have third : ∑ z ∈ range (r + 1),
      tabC Y n z l * (tabZ X n a (r - z) i - tabZ X n a (r - z) (i + l + z)) = 0 :=
    sum_eq_zero fun z hz => by
      have : tabC Y n z l = 0 := by_contra fun c1 =>
        offl (D.C_support (by have := mem_range.1 hz; omega) c1).1
      rw [this, zero_mul]
  simp only [D.old_safe r sj, D.old_safe r (D.safe_of_off offl), add_zero, third] at full
  -- the current expression
  set W := cycW X n a q (ℓ * P) with hW
  have safe := D.safeLifted hr off low
  obtain ⟨per, shift⟩ := D.averages hr off low
  have Bper : ∀ b ∈ bgroup Y n q ℓ P c, ∀ y, W r (y + b) = W r y := fun b hb y =>
    per r le_rfl (by simp) b hb y
  have lamB : lam ℓ P ≤ bgroup Y n q ℓ P c := fun x hx =>
    AddSubgroup.subset_closure (Or.inl hx)
  have iB : cls q (ℓ * P) i ∈ bgroup Y n q ℓ P c := by
    have h1 : cls q (ℓ * P) i - h ∈ lam ℓ P := by
      unfold cls
      rw [show (((i / q : ℤ)) : ZMod (ℓ * P)) - h = ((i / q - h : ℤ) : ZMod (ℓ * P)) by
        push_cast; ring, D.mem_lam, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        Int.cast_natCast, ci, sub_self]
    have := AddSubgroup.add_mem _ (lamB h1) D.unsafe_mem
    rwa [sub_add_cancel] at this
  have C0j : listC Y n q (ℓ * P) c 0 (cls q (ℓ * P) j) = c ((j0 / q : ℕ) : ZMod ℓ) := by
    unfold cls
    rw [D.C0_cycle, cj]
  have jB : cls q (ℓ * P) j ∈ bgroup Y n q ℓ P c := by
    refine AddSubgroup.subset_closure (Or.inr ?_)
    change listC Y n q (ℓ * P) c 0 (cls q (ℓ * P) j) ≠ 0
    rw [C0j]
    exact D.c_j0
  have Wj : W r (cls q (ℓ * P) j) = W r (cls q (ℓ * P) i) := by
    have := Bper _ ((bgroup Y n q ℓ P c).sub_mem jB iB) (cls q (ℓ * P) i)
    rwa [add_sub_cancel] at this
  have key : ∑ z ∈ range (r + 1),
        tabC Y n z i * (tabZ X n a (r - z) j - tabZ X n a (r - z) (j + i + z))
      + ∑ z ∈ range (r + 1),
        tabC Y n z j * (tabZ X n a (r - z) l - tabZ X n a (r - z) (l + j + z))
      = c ((j0 / q : ℕ) : ZMod ℓ) * (tabZ X n a r i - W r (cls q (ℓ * P) i)) := by
    rw [← sum_add_distrib, sum_eq_single 0]
    · -- the leading grade
      have r1 := D.Z_reflect r (i + j)
      have r2 := D.Z_reflect r i
      rw [show (n : ℤ) - a - r - (i + j) = l by omega] at r1
      rw [show (n : ℤ) - a - r - i = l + j by omega] at r2
      simp only [Nat.sub_zero, Nat.cast_zero, add_zero]
      rw [r1, r2, add_comm j i]
      have Zj : tabZ X n a r j = W r (cls q (ℓ * P) j) :=
        safe j (by omega) (by omega) qj sj
      -- the leading value at the site, when the cycle does not vanish at zero
      have Ci : c 0 ≠ 0 → tabC Y n 0 i = c (h : ZMod ℓ) := by
        intro c0
        have i00 : i ≠ 0 := fun i00 => D.h_ne c0 (by rw [← ci, i00, Int.zero_ediv, Int.cast_zero])
        rw [D.leading i i0 i1 i00 qi (Or.inr (D.h_ne c0)), ci]
      have Wij : W r (cls q (ℓ * P) i + cls q (ℓ * P) j) = W r (cls q (ℓ * P) j) := by
        rw [add_comm]
        exact Bper _ iB _
      by_cases j00 : j = 0
      · have h0 : j0 = 0 := by omega
        have c0 : c 0 ≠ 0 := by
          have := D.c_j0
          rwa [h0, Nat.zero_div, Nat.cast_zero] at this
        have C1 : tabC Y n 0 j = 0 := by
          rw [j00]
          unfold tabC zent
          rw [ite_eq_left (by omega)]
          simpa using D.Y_zero n
        rw [C1, Ci c0, ch, Zj, Wj, show i + j = i by omega, h0, Nat.zero_div, Nat.cast_zero]
        ring
      · have Cj : tabC Y n 0 j = c ((j0 / q : ℕ) : ZMod ℓ) := by
          have jlt : j < n := by
            refine lt_of_le_of_ne (by omega) fun e0 => sj ?_
            rw [e0]
            exact D.L_nH
          rw [D.leading j (by omega) jlt j00 qj (Or.inl sj), cj]
        by_cases h0 : j0 = 0
        · have c1 : c ((j0 / q : ℕ) : ZMod ℓ) = c 0 := by rw [h0, Nat.zero_div, Nat.cast_zero]
          have c0 : c 0 ≠ 0 := c1 ▸ D.c_j0
          rw [Ci c0, ch, Cj, Zj, Wj, c1]
          ring
        · have sij : Safe q ℓ H (i + j) := by
            intro c1
            have e1 : j = (j0 : ℤ) + k * ((q * ℓ : ℕ) : ℤ) := by rw [hj, hjj]; push_cast; ring
            have h1 := dvd_sub (dvd_sub c1 ui') (dvd_mul_left ((q * ℓ : ℕ) : ℤ) k)
            rw [show i + j - H - (i - H) - k * ((q * ℓ : ℕ) : ℤ) = j0 by rw [e1]; ring] at h1
            have := Int.le_of_dvd (by omega) h1
            omega
          have Zij : tabZ X n a r (i + j) = W r (cls q (ℓ * P) j) := by
            rw [safe (i + j) (by omega) (by omega) (dvd_add qi qj) sij, D.cls_add qi, ← hW, Wij]
          rw [Cj, Zij, Zj, Wj]
          ring
    · intro z hz hz0
      have hzr := mem_range.1 hz
      have z1 : 1 ≤ z := by omega
      have r1 := D.Z_reflect (r - z) (i + j + z)
      have r2 := D.Z_reflect (r - z) i
      rw [show (n : ℤ) - a - ((r - z : ℕ) : ℤ) - (i + j + z) = l by omega] at r1
      rw [show (n : ℤ) - a - ((r - z : ℕ) : ℤ) - i = l + j + z by omega] at r2
      rw [r1, r2, show j + i + (z : ℤ) = i + j + z by ring]
      by_cases hC : tabC Y n z i = 0 ∧ tabC Y n z j = 0
      · rw [hC.1, hC.2]
        ring
      have q_z : q ∣ z := by
        rcases not_and_or.1 hC with c1 | c1
        · exact (D.C_support (by omega) c1).2
        · exact (D.C_support (by omega) c1).2
      have qz : (q : ℤ) ∣ z := Int.natCast_dvd_natCast.2 q_z
      have dv : q ∣ r - (r - z) := by rwa [show r - (r - z) = z by omega]
      have L1 := low (r - z) (by omega) dv
      have jlt : j < n := by
        refine lt_of_le_of_ne (by omega) fun e0 => sj ?_
        rw [e0]
        exact D.L_nH
      have Zj : tabZ X n a (r - z) j = W (r - z) (cls q (ℓ * P) j) :=
        L1 j (by omega) (by omega) qj (Or.inl sj)
      have Zi : tabZ X n a (r - z) i = W (r - z) (cls q (ℓ * P) i) :=
        L1 i i0 (by omega) qi (Or.inr i1)
      have sij : Safe q ℓ H (i + j + z) := by
        intro c1
        have e1 : j = (j0 : ℤ) + k * ((q * ℓ : ℕ) : ℤ) := by rw [hj, hjj]; push_cast; ring
        have h1 := dvd_sub (dvd_sub c1 ui') (dvd_mul_left ((q * ℓ : ℕ) : ℤ) k)
        rw [show i + j + z - H - (i - H) - k * ((q * ℓ : ℕ) : ℤ) = j0 + z by rw [e1]; ring] at h1
        have := Int.le_of_dvd (by omega) h1
        omega
      have cz : cls q (ℓ * P) z = ((z / q : ℕ) : ZMod (ℓ * P)) := by
        unfold cls
        rw [← Int.natCast_ediv, Int.cast_natCast]
      have Zij : tabZ X n a (r - z) (i + j + z) = W (r - z) (cls q (ℓ * P) i
          + cls q (ℓ * P) j + ((z / q : ℕ) : ZMod (ℓ * P))) := by
        rw [L1 _ (by omega) (by omega) (dvd_add (dvd_add qi qj) qz) (Or.inl sij),
          D.cls_add (dvd_add qi qj), D.cls_add qi, cz]
      have first : tabC Y n z i
          * (tabZ X n a (r - z) j - tabZ X n a (r - z) (i + j + z)) = 0 := by
        by_cases c1 : tabC Y n z i = 0
        · rw [c1, zero_mul]
        by_cases sim : ((q * (ℓ * P) : ℕ) : ℤ) ∣ (n : ℤ) - i ∧
            ((q * (ℓ * P) : ℕ) : ℤ) ∣ i + z
        · -- on a simultaneous pair the shift is trivial on the cycle
          have e0 : cls q (ℓ * P) i + ((z / q : ℕ) : ZMod (ℓ * P)) = 0 := by
            obtain ⟨t, ht⟩ := sim.2
            rw [← cz, ← D.cls_add qi, ht, show ((q * (ℓ * P) : ℕ) : ℤ) * t
              = q * (((ℓ * P : ℕ) : ℤ) * t) by push_cast; ring, D.cls_mul, Int.cast_mul,
              Int.cast_natCast, ZMod.natCast_self, zero_mul]
          rw [Zj, Zij, show cls q (ℓ * P) i + cls q (ℓ * P) j + ((z / q : ℕ) : ZMod (ℓ * P))
            = cls q (ℓ * P) j by rw [add_right_comm, e0, zero_add], sub_self, mul_zero]
        have x0 : listC Y n q (ℓ * P) c z (cls q (ℓ * P) i) ≠ 0 := by
          rw [listC, ite_eq_right (by omega : z ≠ 0),
            ← D.C_rep_grid z1 (by omega) i0 i1 qi sim (by omega)
              (fun h0 => c1 (D.C_axis h0))]
          exact c1
        have := shift z (r - z) (by omega) dv _ x0 (cls q (ℓ * P) j)
        rw [← hW] at this
        rw [Zj, Zij, show cls q (ℓ * P) i + cls q (ℓ * P) j + ((z / q : ℕ) : ZMod (ℓ * P))
          = cls q (ℓ * P) j + (cls q (ℓ * P) i + ((z / q : ℕ) : ZMod (ℓ * P))) by ring, this,
          sub_self, mul_zero]
      have second : tabC Y n z j
          * (tabZ X n a (r - z) i - tabZ X n a (r - z) (i + j + z)) = 0 := by
        by_cases c1 : tabC Y n z j = 0
        · rw [c1, zero_mul]
        have x0 : listC Y n q (ℓ * P) c z (cls q (ℓ * P) j) ≠ 0 := by
          rw [listC, ite_eq_right (by omega : z ≠ 0), ← D.C_rep_grid z1 (by omega) (by omega) jlt qj
            (fun sim => sj (by
              have := dvd_sub D.L_nH (D.L_p.trans sim.1)
              rwa [show (n : ℤ) - H - (n - j) = j - H by ring] at this)) (by omega)
            (fun h0 => c1 (D.C_axis h0))]
          exact c1
        have := shift z (r - z) (by omega) dv _ x0 (cls q (ℓ * P) i)
        rw [← hW] at this
        rw [Zi, Zij, show cls q (ℓ * P) i + cls q (ℓ * P) j + ((z / q : ℕ) : ZMod (ℓ * P))
          = cls q (ℓ * P) i + (cls q (ℓ * P) j + ((z / q : ℕ) : ZMod (ℓ * P))) by ring, this,
          sub_self, mul_zero]
      linear_combination first + second
    · intro h1
      exact absurd (mem_range.2 (by omega)) h1
  linear_combination full - key

/-- **The identity at a grade below the older cut.**  At a mirror site on `H` modulo `L`, with a
safe second site, only the older terms of the site itself remain. -/
theorem old_graded (D : StopData X Y n e a H Q R q ℓ P h j0 c) {w : ℕ} (hw : w < H + a)
    (offw : ¬q ∣ w) {i j : ℤ} (qi : (q : ℤ) ∣ i) (qj : (q : ℤ) ∣ j) (sj : Safe q ℓ H j)
    (i0 : -(e : ℤ) ≤ i) (i1 : i ≤ n) (j0' : -(e : ℤ) ≤ j) (j1 : j ≤ n)
    (l0 : -(e : ℤ) ≤ (n : ℤ) + H - w - i - j) (l1 : (n : ℤ) + H - w - i - j ≤ n) :
    ∑ y ∈ range (w + 1), tabX X n H y i
      * (tabC Y n (w - y) j - tabC Y n (w - y) (j + i - H + y)) = 0 := by
  have := D.a_le
  have := D.H_le
  set l : ℤ := (n : ℤ) + H - w - i - j with hl
  have offl : ¬(q : ℤ) ∣ l := fun c1 => offw <| Int.natCast_dvd_natCast.1 <| by
    have := dvd_sub (dvd_sub (dvd_sub (dvd_add (Int.natCast_dvd_natCast.2 D.q_n) D.q_H) qi) qj) c1
    rwa [show (n : ℤ) + H - i - j - l = w by rw [hl]; ring] at this
  have g := graded_identity (w := w) D.X_skew D.Y_skew D.X_low D.Y_low D.pol (i := i) (j := j)
    (l := l) i0 i1 j0' j1 l0 l1 (by omega)
  dsimp only at g
  have zero : ∀ s : ℤ, Safe q ℓ H s → ∀ y ≤ w, tabX X n H y s = 0 := fun s ss y hy =>
    by_contra fun c1 => D.old_leg_safe (by omega) c1 ss
  have Xj := zero j sj
  have Xl := zero l (D.safe_of_off offl)
  rw [← sum_add_distrib, ← sum_add_distrib] at g
  rw [← sum_range_reflect (fun y => tabX X n H y i
    * (tabC Y n (w - y) j - tabC Y n (w - y) (j + i - H + y))), ← g]
  refine sum_congr rfl fun z hz => ?_
  have hz' := mem_range.1 hz
  have refX : ∀ s t : ℤ, s + t + i = (n : ℤ) + H - w →
      tabX X n H (w - z) (s + i + z) = -tabX X n H (w - z) t := by
    intro s t st
    unfold tabX
    rw [zent_skew D.X_skew]
    congr 2 <;> omega
  have r1 : tabX X n H (w - z) (j + i + z) = -tabX X n H (w - z) l :=
    refX j l (by omega)
  have r2 : tabX X n H (w - z) (l + j + z) = -tabX X n H (w - z) i := by
    unfold tabX
    rw [zent_skew D.X_skew]
    congr 2 <;> omega
  have r3 : tabX X n H (w - z) (i + l + z) = -tabX X n H (w - z) j := by
    unfold tabX
    rw [zent_skew D.X_skew]
    congr 2 <;> omega
  have r4 : tabC Y n z l = -tabC Y n z (j + i - H + ((w - z : ℕ) : ℤ)) := by
    rw [D.C_reflect z l]
    congr 2
    omega
  rw [show w + 1 - 1 - z = w - z by omega, show w - (w - z) = z by omega, r1, r2, r3, r4,
    Xj _ (by omega), Xl _ (by omega)]
  ring

/-- The older terms have zero sum over a block on which the lists are periodic. -/
theorem old_block [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ} (hr : r ≤ R)
    (off : ¬q ∣ a + r) {i : ℤ} (i1 : i < n) (ui : ¬Safe q ℓ H i) (lead : tabX X n H 0 i = 0)
    {g : ℕ} (per : ∀ y < H + a, tabX X n H y i ≠ 0 →
      ∀ u : ZMod P, cls0 Y n q ℓ P j0 (H + a + r - y) (u + g) = cls0 Y n q ℓ P j0 (H + a + r - y) u)
    (fit : ∀ k < g, ((j0 + k * (q * ℓ) : ℕ) : ℤ) < n - i) :
    ∑ k ∈ range g, ∑ y ∈ range (H + a), tabX X n H y i
      * (tabC Y n (H + a + r - y) ((j0 + k * (q * ℓ) : ℕ) : ℤ)
        - tabC Y n (H + a + r - y) (((j0 + k * (q * ℓ) : ℕ) : ℤ) + i - H + y)) = 0 := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.R_old
  have := D.H_le
  have j0lt := D.j0_lt
  rw [sum_comm]
  refine sum_eq_zero fun y hy => ?_
  have hy' := mem_range.1 hy
  by_cases hx : tabX X n H y i = 0
  · exact sum_eq_zero fun k _ => by rw [hx, zero_mul]
  have y0 : y ≠ 0 := by
    rintro rfl
    exact hx lead
  obtain ⟨Ly, sh⟩ := D.old_leg hy' hx ui
  have yL : q * ℓ ≤ y := Nat.le_of_dvd (by omega) Ly
  have Ls : ((q * ℓ : ℕ) : ℤ) ∣ i - H + y :=
    dvd_add (not_not.1 ui) (Int.natCast_dvd_natCast.2 Ly)
  obtain ⟨d, hd⟩ := Ls
  obtain ⟨d, rfl⟩ : ∃ d' : ℕ, (d' : ℤ) = d := by
    refine ⟨d.toNat, Int.toNat_of_nonneg ?_⟩
    have pos : (0 : ℤ) < ((q * ℓ : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos D.q_pos (NeZero.pos ℓ)
    exact nonneg_of_mul_nonneg_right (hd ▸ sh) pos
  set w := H + a + r - y with hw
  have wlt : w < H + a := by omega
  have offw : ¬q ∣ w := fun c1 => off <| by
    have h1 := Nat.dvd_add c1 ((dvd_mul_right q ℓ).trans Ly)
    rw [show w + y = H + (a + r) by omega] at h1
    exact (Nat.dvd_add_right (Int.natCast_dvd_natCast.1 D.q_H)).1 h1
  -- the positions of the block fit
  have Ln : ((q * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - i := by
    have := dvd_sub D.L_nH (not_not.1 ui)
    rwa [show (n : ℤ) - H - (i - H) = n - i by ring] at this
  have room : ∀ k < g, j0 + k * (q * ℓ) + d * (q * ℓ) + w ≤ n + e := by
    intro k hk
    have h1 := fit k hk
    have gap : ((q * ℓ : ℕ) : ℤ) - j0 ≤ (n : ℤ) - i - ((j0 + k * (q * ℓ) : ℕ) : ℤ) := by
      have L2 : ((q * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - i - ((j0 + k * (q * ℓ) : ℕ) : ℤ) + j0 := by
        have := dvd_sub Ln (dvd_mul_left ((q * ℓ : ℕ) : ℤ) k)
        rwa [show (n : ℤ) - i - k * ((q * ℓ : ℕ) : ℤ)
          = n - i - ((j0 + k * (q * ℓ) : ℕ) : ℤ) + j0 by push_cast; ring] at this
      have := Int.le_of_dvd (by omega) L2
      omega
    have e1 : ((d * (q * ℓ) : ℕ) : ℤ) = i - H + y := by
      rw [hd, Nat.cast_mul, mul_comm]
    have key : ((j0 + k * (q * ℓ) + d * (q * ℓ) + w : ℕ) : ℤ) ≤ ((n + e : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add (j0 + k * (q * ℓ)), e1]
      omega
    exact_mod_cast key
  have first : ∀ k < g, tabC Y n w ((j0 + k * (q * ℓ) : ℕ) : ℤ)
      = cls0 Y n q ℓ P j0 w (k : ZMod P) := by
    intro k hk
    have h1 := room k hk
    have := D.C_cls0 wlt offw k 0 (by rw [add_zero]; omega)
    simpa only [add_zero] using this
  have second : ∀ k < g, tabC Y n w (((j0 + k * (q * ℓ) : ℕ) : ℤ) + i - H + y)
      = cls0 Y n q ℓ P j0 w ((k + d : ℕ) : ZMod P) := by
    intro k hk
    have h1 := room k hk
    have e1 : ((j0 + k * (q * ℓ) : ℕ) : ℤ) + i - H + y = ((j0 + (k + d) * (q * ℓ) : ℕ) : ℤ) := by
      have e2 : ((j0 + (k + d) * (q * ℓ) : ℕ) : ℤ)
          = ((j0 + k * (q * ℓ) : ℕ) : ℤ) + ((q * ℓ : ℕ) : ℤ) * d := by push_cast; ring
      rw [e2, ← hd]
      ring
    rw [e1]
    exact D.C_cls0 wlt offw k d (by rw [add_mul]; omega)
  rw [← mul_sum, sum_sub_distrib, sum_congr rfl fun k hk => first k (mem_range.1 hk),
    sum_congr rfl fun k hk => second k (mem_range.1 hk),
    sum_range_shift (f := fun k : ℕ => cls0 Y n q ℓ P j0 w (k : ZMod P)) (g := g)
      (fun k => by rw [Nat.cast_add]; exact per y hy' hx _) d, sub_self, mul_zero]

/-- The average of `eq:first-residual` over a block with periodic older lists. -/
theorem unsafe_of_block [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ}
    (hr : r ≤ R) (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w)
    {i : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i < n) (ir : i + a + r ≤ n + e) (ui : ¬Safe q ℓ H i)
    (lead : tabX X n H 0 i = 0) {g : ℕ} (g0 : 0 < g) (gP : g ≤ P)
    (per : ∀ y < H + a, tabX X n H y i ≠ 0 →
      ∀ u : ZMod P, cls0 Y n q ℓ P j0 (H + a + r - y) (u + g) = cls0 Y n q ℓ P j0 (H + a + r - y) u)
    (fit : ∀ k < g, ((j0 + k * (q * ℓ) : ℕ) : ℤ) < n - i) :
    tabZ X n a r i = cycW X n a q (ℓ * P) r (cls q (ℓ * P) i) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.H_le
  have j0lt := D.j0_lt
  have each : ∀ k ∈ range g,
      c ((j0 / q : ℕ) : ZMod ℓ) * (tabZ X n a r i - cycW X n a q (ℓ * P) r (cls q (ℓ * P) i))
      + ∑ y ∈ range (H + a), tabX X n H y i
        * (tabC Y n (H + a + r - y) ((j0 + k * (q * ℓ) : ℕ) : ℤ)
          - tabC Y n (H + a + r - y) (((j0 + k * (q * ℓ) : ℕ) : ℤ) + i - H + y)) = 0 := by
    intro k hk
    have hk' := mem_range.1 hk
    have small : j0 + k * (q * ℓ) < q * (ℓ * P) := by
      have := Nat.mul_le_mul_right (q * ℓ) (show k + 1 ≤ P by omega)
      rw [add_mul, one_mul] at this
      have e1 : q * (ℓ * P) = P * (q * ℓ) := by ring
      omega
    exact D.residual hr off low i0 i1 ir ui k (by omega) (by omega) (fit k hk')
  have total := sum_eq_zero each
  rw [sum_add_distrib, D.old_block hr off i1 ui lead per fit, add_zero, sum_const, card_range,
    nsmul_eq_mul] at total
  have h1 := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 g0.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left D.c_j0)

/-- A column with no leading entry at the site, and a whole period below `n`. -/
theorem unsafe_inactive [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ}
    (hr : r ≤ R) (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w)
    {i : ℤ} (i0 : -(e : ℤ) ≤ i) (ir : i + a + r ≤ n + e) (ui : ¬Safe q ℓ H i)
    (lead : tabX X n H 0 i = 0) (big : ((q * (ℓ * P) : ℕ) : ℤ) ≤ n - i) :
    tabZ X n a r i = cycW X n a q (ℓ * P) r (cls q (ℓ * P) i) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have j0lt := D.j0_lt
  refine D.unsafe_of_block hr off low i0 (by omega) ir ui lead (g := P) (NeZero.pos P) le_rfl
    (fun y _ _ u => by rw [ZMod.natCast_self, add_zero]) (fun k hk => ?_)
  have := Nat.mul_le_mul_right (q * ℓ) (show k + 1 ≤ P by omega)
  rw [add_mul, one_mul] at this
  have e1 : q * (ℓ * P) = P * (q * ℓ) := by ring
  omega

/-- The site `H`. -/
theorem lift_H [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ}
    (hr : r ≤ R) (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w) :
    tabZ X n a r H = cycW X n a q (ℓ * P) r (cls q (ℓ * P) H) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.R_lt
  have := D.H_le
  have := D.m_big
  refine D.unsafe_inactive hr off low (by omega) (by omega) (fun c1 => c1 (by simp)) ?_ (by omega)
  unfold tabX zent
  split_ifs
  · simpa using D.X_zero (n - H)
  · rfl

/-- **`eq:first-active-walk`.**  The sites with a leading column entry. -/
theorem unsafe_active [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ}
    (hr : r ≤ R) (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w)
    {i : ℤ} (i0 : -(e : ℤ) ≤ i) (i1 : i < n) (ir : i + a + r ≤ n + e) (ui : ¬Safe q ℓ H i)
    (lead : tabX X n H 0 i ≠ 0) :
    tabZ X n a r i = cycW X n a q (ℓ * P) r (cls q (ℓ * P) i) := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.e_lt_L
  have := D.R_lt
  have := D.R_old
  have := D.H_le
  have := D.H_pos
  have := D.m_big
  have j0lt := D.j0_lt
  have Q0 := D.Q_pos
  -- the position of the site in the first column
  have x0 : (H : ℤ) ≤ i := by
    by_contra neg
    exact lead (zent_neg_right X (by push_cast; omega))
  obtain ⟨x, hx⟩ : ∃ x : ℕ, i = H + x := ⟨(i - H).toNat, by omega⟩
  have ax : X (n - H - x) x ≠ 0 := by
    intro c1
    apply lead
    unfold tabX zent
    rw [ite_eq_left (by omega), show (n - i).toNat = n - H - x by omega,
      show (i + ((0 : ℕ) : ℤ) - H).toNat = x by omega]
    exact c1
  have Qx : Q ≤ x := by
    by_contra c1
    exact ax (D.col_low x (by omega))
  have xm : x + Q ≤ n - H := by
    by_contra c1
    apply ax
    rw [D.X_skew, neg_eq_zero]
    have := D.col_low (n - H - x) (by omega)
    rwa [show n - H - (n - H - x) = x by omega] at this
  have aQ : X (n - H - Q) Q ≠ 0 := D.col_Q x ax
  have Lx : q * ℓ ∣ x := by
    refine Int.natCast_dvd_natCast.1 ?_
    have := not_not.1 ui
    rwa [hx, add_sub_cancel_left] at this
  obtain ⟨x', hx'⟩ := Lx
  have LQ : q * ℓ ∣ Q :=
    (mul_dvd_mul_left q (dvd_mul_right ℓ P)).trans D.p_Q
  obtain ⟨Q', hQ'⟩ := LQ
  have PQ : P ∣ Q' := by
    have h1 := D.p_Q
    rw [hQ', show q * (ℓ * P) = q * ℓ * P by ring] at h1
    exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos D.q_pos (NeZero.pos ℓ)) h1
  have Q'0 : 0 < Q' := Nat.pos_of_ne_zero fun h0 => by rw [h0, mul_zero] at hQ'; omega
  set W := cycW X n a q (ℓ * P) with hW
  -- the site `H + Q`
  set i1' : ℤ := H + Q with hi1
  have ui1 : ¬Safe q ℓ H i1' := fun c1 => c1 (by
    rw [hi1, add_sub_cancel_left, hQ']
    exact_mod_cast dvd_mul_right _ _)
  have i1n : i1' < n := by omega
  have i1r : i1' + a + r ≤ n + e := by omega
  have zero1 : tabZ X n a r i1' - W r (cls q (ℓ * P) i1') = 0 := by
    rw [hi1, D.anchor r hr off, D.lift_H hr off low, sub_eq_zero, ← hW]
    congr 1
    rw [D.cls_add D.q_H]
    have : cls q (ℓ * P) Q = 0 := by
      obtain ⟨t, ht⟩ := D.p_Q
      rw [ht, show ((q * (ℓ * P) * t : ℕ) : ℤ) = q * (((ℓ * P : ℕ) : ℤ) * t) by push_cast; ring,
        D.cls_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
    rw [this, add_zero]
  -- the lists on the class
  set c1 := c ((j0 / q : ℕ) : ZMod ℓ) with hc1
  set Δ := tabZ X n a r i - W r (cls q (ℓ * P) i) with hΔ
  set jj : ℕ → ℕ := fun u => j0 + u * (q * ℓ) with hjj
  set f : ℕ → K := fun u => tabC Y n (H + a + r) (jj u : ℤ) with hf
  -- positions of the two walks
  have small : ∀ u v : ℕ, u < v → jj u < v * (q * ℓ) := by
    intro u v huv
    have := Nat.mul_le_mul_right (q * ℓ) (show u + 1 ≤ v by omega)
    rw [add_mul, one_mul] at this
    simp only [hjj]
    omega
  have shiftj : ∀ u v : ℕ, ((jj u : ℕ) : ℤ) + ((v * (q * ℓ) : ℕ) : ℤ) = (jj (u + v) : ℤ) := by
    intro u v
    simp only [hjj]
    push_cast
    ring
  have split : ∀ (s : ℤ) (u : ℕ), ∑ y ∈ range (H + a), tabX X n H y s
        * (tabC Y n (H + a + r - y) (jj u) - tabC Y n (H + a + r - y) ((jj u : ℤ) + s - H + y))
      = tabX X n H 0 s * (f u - tabC Y n (H + a + r) ((jj u : ℤ) + s - H))
        + ∑ y ∈ Ico 1 (H + a), tabX X n H y s
          * (tabC Y n (H + a + r - y) (jj u)
            - tabC Y n (H + a + r - y) ((jj u : ℤ) + s - H + y)) := by
    intro s u
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [Nat.sub_zero, Nat.cast_zero, add_zero, hf]
  -- the walk edges of length `Q`
  have edgeQ : ∀ u < x', f u = f (u + Q') := by
    intro u hu
    have ju := small u x' hu
    have xe : x' * (q * ℓ) = x := by rw [hx']; ring
    have h1 := D.residual hr off low (i := i1') (by omega) i1n i1r ui1 u
      (by simp only [hjj] at ju; omega) (by simp only [hjj] at ju; omega)
      (by simp only [hjj] at ju; omega)
    rw [zero1, mul_zero, zero_add, split i1' u] at h1
    have rest : ∑ y ∈ Ico 1 (H + a), tabX X n H y i1'
        * (tabC Y n (H + a + r - y) (jj u)
          - tabC Y n (H + a + r - y) ((jj u : ℤ) + i1' - H + y)) = 0 := by
      refine sum_eq_zero fun y hy => ?_
      have hy' := mem_Ico.1 hy
      by_cases hX : tabX X n H y i1' = 0
      · rw [hX, zero_mul]
      have entry : tabX X n H y i1' = X (n - H - Q) (Q + y) := by
        unfold tabX zent
        rw [ite_eq_left (by omega), show (n - i1').toNat = n - H - Q by omega,
          show (i1' + y - H).toNat = Q + y by omega]
      have py : q * (ℓ * P) ∣ y := D.col_period y (by omega) hy'.2 (entry ▸ hX)
      have Ly : q * ℓ ∣ y := (mul_dvd_mul_left q (dvd_mul_right ℓ P)).trans py
      obtain ⟨y', hy1⟩ := Ly
      have Py : P ∣ y' := by
        rw [hy1, show q * (ℓ * P) = q * ℓ * P by ring] at py
        exact Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos D.q_pos (NeZero.pos ℓ)) py
      set w := H + a + r - y with hw
      have yL : q * ℓ ≤ y := Nat.le_of_dvd (by omega) (hy1 ▸ dvd_mul_right _ _)
      have wlt : w < H + a := by omega
      have offw : ¬q ∣ w := fun c2 => off <| by
        have h2 := Nat.dvd_add c2 ((dvd_mul_right q _).trans py)
        rw [show w + y = H + (a + r) by omega] at h2
        exact (Nat.dvd_add_right (Int.natCast_dvd_natCast.1 D.q_H)).1 h2
      have e1 : (jj u : ℤ) + i1' - H + y = ((jj (u + (Q' + y')) : ℕ) : ℤ) := by
        rw [← shiftj, hi1, add_mul, show Q' * (q * ℓ) = Q by rw [hQ']; ring,
          show y' * (q * ℓ) = y by rw [hy1]; ring]
        push_cast
        ring
      have e2 : (u + (Q' + y')) * (q * ℓ) = u * (q * ℓ) + Q + y := by
        rw [add_mul, add_mul, show Q' * (q * ℓ) = Q by rw [hQ']; ring,
          show y' * (q * ℓ) = y by rw [hy1]; ring]
        ring
      have fit : j0 + (u + (Q' + y')) * (q * ℓ) + w ≤ n + e := by
        have gap := Nat.mul_le_mul_right (q * ℓ) (show u + 1 ≤ x' by omega)
        rw [add_mul, one_mul] at gap
        rw [e2]
        omega
      have A := D.C_cls0 wlt offw u 0 (by simp only [hjj] at ju; rw [add_zero]; omega)
      rw [add_zero] at A
      have B := D.C_cls0 wlt offw u (Q' + y') fit
      rw [e1]
      change _ * (tabC Y n w ((j0 + u * (q * ℓ) : ℕ) : ℤ)
        - tabC Y n w ((j0 + (u + (Q' + y')) * (q * ℓ) : ℕ) : ℤ)) = 0
      rw [A, B, Nat.cast_add u, (ZMod.natCast_eq_zero_iff _ _).2 (dvd_add PQ Py), add_zero,
        sub_self, mul_zero]
    rw [rest, add_zero] at h1
    have entry : tabX X n H 0 i1' = X (n - H - Q) Q := by
      unfold tabX zent
      rw [ite_eq_left (by omega), show (n - i1').toNat = n - H - Q by omega,
        show (i1' + ((0 : ℕ) : ℤ) - H).toNat = Q by omega]
    have e1 : (jj u : ℤ) + i1' - H = (jj (u + Q') : ℤ) := by
      rw [← shiftj, hi1, show Q' * (q * ℓ) = Q by rw [hQ']; ring]
      ring
    rw [entry, e1] at h1
    exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left aQ)
  -- the sum identity of the walk
  have walk : ∑ u ∈ range Q', (f u - f (u + x')) = 0 := by
    have h1 : ∑ u ∈ range x', (f u - f (Q' + u)) = 0 :=
      sum_eq_zero fun u hu => by rw [add_comm, edgeQ u (mem_range.1 hu), sub_self]
    have h3 := sum_range_add f x' Q'
    have h4 := sum_range_add f Q' x'
    rw [add_comm Q' x', h3] at h4
    have h5 : ∑ u ∈ range Q', f (x' + u) = ∑ u ∈ range Q', f (u + x') :=
      sum_congr rfl fun u _ => by rw [add_comm]
    rw [sum_sub_distrib] at h1 ⊢
    rw [← h5]
    linear_combination h1 - h4
  -- the walk edges of length `x`
  have edgex : ∀ u ∈ range Q', c1 * Δ + tabX X n H 0 i * (f u - f (u + x'))
      + ∑ y ∈ Ico 1 (H + a), tabX X n H y i
        * (tabC Y n (H + a + r - y) (jj u)
          - tabC Y n (H + a + r - y) ((jj u : ℤ) + i - H + y)) = 0 := by
    intro u hu
    have ju := small u Q' (mem_range.1 hu)
    have Qe : Q' * (q * ℓ) = Q := by rw [hQ']; ring
    have h1 := D.residual hr off low i0 i1 ir ui u (by simp only [hjj] at ju; omega)
      (by simp only [hjj] at ju; omega) (by simp only [hjj] at ju; omega)
    have e1 : (jj u : ℤ) + i - H = (jj (u + x') : ℤ) := by
      rw [← shiftj, hx, show x' * (q * ℓ) = x by rw [hx']; ring]
      ring
    rw [split i u, show tabC Y n (H + a + r) ((jj u : ℤ) + i - H) = f (u + x') by rw [e1],
      ← add_assoc] at h1
    exact h1
  -- the older terms have zero sum over the walk
  have rest : ∑ u ∈ range Q', ∑ y ∈ Ico 1 (H + a), tabX X n H y i
      * (tabC Y n (H + a + r - y) (jj u)
        - tabC Y n (H + a + r - y) ((jj u : ℤ) + i - H + y)) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun y hy => ?_
    have hy' := mem_Ico.1 hy
    by_cases hX : tabX X n H y i = 0
    · exact sum_eq_zero fun u _ => by rw [hX, zero_mul]
    obtain ⟨Ly, -⟩ := D.old_leg hy'.2 hX ui
    obtain ⟨y', hy1⟩ := Ly
    set w := H + a + r - y with hw
    have yL : q * ℓ ≤ y := Nat.le_of_dvd (by omega) (hy1 ▸ dvd_mul_right _ _)
    have wlt : w < H + a := by omega
    have offw : ¬q ∣ w := fun c2 => off <| by
      have h2 := Nat.dvd_add c2 ((dvd_mul_right q ℓ).trans (hy1 ▸ dvd_mul_right _ _))
      rw [show w + y = H + (a + r) by omega] at h2
      exact (Nat.dvd_add_right (Int.natCast_dvd_natCast.1 D.q_H)).1 h2
    have room : ∀ u < Q', j0 + (u + (x' + y')) * (q * ℓ) + w ≤ n + e := by
      intro u hu
      have ju := small u Q' hu
      have Qe : Q' * (q * ℓ) = Q := by rw [hQ']; ring
      have e2 : (u + (x' + y')) * (q * ℓ) = u * (q * ℓ) + x + y := by
        rw [add_mul, add_mul, show x' * (q * ℓ) = x by rw [hx']; ring,
          show y' * (q * ℓ) = y by rw [hy1]; ring]
        ring
      have L1 : q * ℓ ∣ n - H - x :=
        Nat.dvd_sub ((mul_dvd_mul_left q (dvd_mul_right ℓ P)).trans D.p_m)
          (hx' ▸ dvd_mul_right _ _)
      -- the block ends a whole modulus below the site
      have gap : jj u + (q * ℓ - j0) ≤ n - H - x := by
        obtain ⟨t, ht⟩ := L1
        have lt : u < t := by
          by_contra c2
          have := Nat.mul_le_mul_left (q * ℓ) (show t ≤ u by omega)
          rw [← ht, mul_comm] at this
          simp only [hjj] at ju
          omega
        have := Nat.mul_le_mul_left (q * ℓ) (show u + 1 ≤ t by omega)
        rw [← ht, mul_add, mul_one, mul_comm (q * ℓ) u] at this
        simp only [hjj]
        omega
      rw [e2]
      simp only [hjj] at gap
      omega
    have first : ∀ u < Q', tabC Y n w (jj u : ℤ) = cls0 Y n q ℓ P j0 w (u : ZMod P) := by
      intro u hu
      have h1 := room u hu
      have := D.C_cls0 wlt offw u 0 (by
        have := Nat.mul_le_mul_right (q * ℓ) (show u ≤ u + (x' + y') by omega)
        rw [add_zero]
        omega)
      simpa only [add_zero] using this
    have second : ∀ u < Q', tabC Y n w ((jj u : ℤ) + i - H + y)
        = cls0 Y n q ℓ P j0 w ((u + (x' + y') : ℕ) : ZMod P) := by
      intro u hu
      have e1 : (jj u : ℤ) + i - H + y = ((jj (u + (x' + y')) : ℕ) : ℤ) := by
        rw [← shiftj, hx, add_mul, show x' * (q * ℓ) = x by rw [hx']; ring,
          show y' * (q * ℓ) = y by rw [hy1]; ring]
        push_cast
        ring
      rw [e1]
      exact D.C_cls0 wlt offw u (x' + y') (room u hu)
    rw [← mul_sum, sum_sub_distrib, sum_congr rfl fun u hu => first u (mem_range.1 hu),
      sum_congr rfl fun u hu => second u (mem_range.1 hu),
      sum_range_shift (f := fun u : ℕ => cls0 Y n q ℓ P j0 w (u : ZMod P)) (g := Q')
        (fun u => by rw [Nat.cast_add, (ZMod.natCast_eq_zero_iff _ _).2 PQ, add_zero]) (x' + y'),
      sub_self, mul_zero]
  have total := sum_eq_zero edgex
  have lead0 : ∑ u ∈ range Q', tabX X n H 0 i * (f u - f (u + x')) = 0 := by
    rw [← mul_sum, walk, mul_zero]
  rw [sum_add_distrib, sum_add_distrib, lead0, add_zero, rest, add_zero, sum_const, card_range,
    nsmul_eq_mul] at total
  have h1 := (mul_eq_zero.1 total).resolve_left (Nat.cast_ne_zero.2 Q'0.ne')
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left D.c_j0)

/-- **The mirror site.**  For a site less than a period below `n`, translation by `n - i` preserves
each older partner. -/
theorem mirror [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ}
    (hr : r ≤ R) (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w)
    {i : ℤ} (i1 : i < n) (ui : ¬Safe q ℓ H i) {I' : ℕ} (hI : (n : ℤ) - i = I' * (q * ℓ : ℕ))
    (IP : I' < P) {y0 : ℕ} (hy0 : y0 < H + a) (hX : tabX X n H y0 i ≠ 0) (y00 : y0 ≠ 0)
    (u : ZMod P) :
    cls0 Y n q ℓ P j0 (H + a + r - y0) (u + I') = cls0 Y n q ℓ P j0 (H + a + r - y0) u := by
  classical
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  have := D.a_le
  have := D.a_lt
  have := D.e_lt
  have := D.e_lt_L
  have := D.R_lt
  have := D.R_old
  have := D.H_le
  have := D.H_pos
  have := D.m_big
  have j0lt := D.j0_lt
  set L := q * ℓ with hL
  have L0 : 0 < L := Nat.mul_pos D.q_pos (NeZero.pos ℓ)
  set p := q * (ℓ * P) with hp
  have pPL : p = P * L := by rw [hp, hL]; ring
  obtain ⟨Ly, sh⟩ := D.old_leg hy0 hX ui
  have yL : L ≤ y0 := Nat.le_of_dvd (by omega) Ly
  obtain ⟨yk, hyk⟩ := Ly
  have I0 : 0 < I' := by
    by_contra c1
    obtain rfl : I' = 0 := by omega
    rw [Nat.cast_zero, zero_mul] at hI
    omega
  have IL : L ≤ I' * L := Nat.le_mul_of_pos_left L I0
  have Ip : I' * L + L ≤ p := by
    have := Nat.mul_le_mul_right L (show I' + 1 ≤ P by omega)
    rw [add_mul, one_mul] at this
    omega
  have hI' : (n : ℤ) - i = ((I' * L : ℕ) : ℤ) := by
    rw [hI, hL]
    push_cast
    ring
  set i' : ℤ := H + ((I' * L : ℕ) : ℤ) - y0 with hi'
  have ui' : ¬Safe q ℓ H i' := by
    refine not_not.2 ?_
    change (L : ℤ) ∣ i' - H
    rw [hi', show (H : ℤ) + ((I' * L : ℕ) : ℤ) - y0 - H = ((I' * L : ℕ) : ℤ) - y0 by ring]
    exact dvd_sub (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _))
      (Int.natCast_dvd_natCast.2 (hyk ▸ dvd_mul_right _ _))
  have qi' : (q : ℤ) ∣ i' := by
    have := dvd_add (D.q_L.trans (not_not.1 ui')) D.q_H
    rwa [sub_add_cancel] at this
  have i'0 : -(e : ℤ) ≤ i' := by omega
  have i'1 : i' < n := by omega
  have i'r : i' + a + r ≤ n + e := by omega
  set T := (H + a + r) / L with hT
  set ρ := (H + a + r) % L with hρ
  have split : ρ + T * L = H + a + r := by
    rw [hρ, hT, mul_comm]
    exact Nat.mod_add_div _ _
  have ρL : ρ < L := Nat.mod_lt _ L0
  have ykT : yk ≤ T := by
    rw [hT, Nat.le_div_iff_mul_le L0, mul_comm, ← hyk]
    omega
  set cA : ℕ → K := fun A => if A * L < H + a then tabX X n H (A * L) i' else 0 with hcA
  set F : ℕ → ZMod P → K := fun B => cls0 Y n q ℓ P j0 (H + a + r - (T - B) * L) with hF
  set s : ℕ → ZMod P := fun A => (((I' : ℤ) + A - yk : ℤ) : ZMod P) with hs
  have eqn : ∀ N ≤ T, ∃ β : K, ∀ u : ZMod P,
      ∑ p ∈ antidiagonal N, cA p.1 * (F p.2 (u + s p.1) - F p.2 u) = β := by
    intro N hN
    set W := H + a + r - (T - N) * L with hW
    have TN : (T - N) * L + N * L = T * L := by
      rw [← add_mul, Nat.sub_add_cancel hN]
    have WN : W = ρ + N * L := by omega
    have eL : (N + 1) * L = N * L + L := by ring
    -- each product as a difference of two entries
    have term : ∀ u : ZMod P, ∀ A ≤ N, cA A * (F (N - A) (u + s A) - F (N - A) u)
        = if A * L < H + a then
            -(tabX X n H (A * L) i'
              * (tabC Y n (W - A * L) ((j0 + u.val * L : ℕ) : ℤ)
                - tabC Y n (W - A * L) (((j0 + u.val * L : ℕ) : ℤ) + i' - H + (A * L : ℕ))))
          else 0 := by
      intro u A hA
      simp only [hcA]
      split_ifs with hAL
      swap
      · rw [zero_mul]
      by_cases hX' : tabX X n H (A * L) i' = 0
      · rw [hX', zero_mul, zero_mul, neg_zero]
      have A0 : A ≠ 0 := by
        rintro rfl
        apply hX'
        rw [zero_mul]
        unfold tabX zent
        split_ifs with c1
        swap
        · rfl
        obtain ⟨c1, c2⟩ := c1
        have lt : (i' + ((0 : ℕ) : ℤ) - H).toNat < Q := by omega
        have := D.col_low _ lt
        rwa [show n - H - (i' + ((0 : ℕ) : ℤ) - H).toNat = (n - i').toNat by omega] at this
      have AL : L ≤ A * L := Nat.le_mul_of_pos_left L (Nat.pos_of_ne_zero A0)
      have ANL : A * L ≤ N * L := Nat.mul_le_mul_right L hA
      set w := W - A * L with hw
      have wF : H + a + r - (T - (N - A)) * L = w := by
        have e1 : (T - (N - A)) * L = (T - N) * L + A * L := by
          rw [← add_mul]
          congr 1
          omega
        omega
      have wlt : w < H + a := by omega
      have NT : N * L ≤ T * L := Nat.mul_le_mul_right L hN
      have offw : ¬q ∣ w := fun c2 => off <| by
        have qT : q ∣ (T - N) * L := (hL ▸ dvd_mul_right q ℓ).mul_left _
        have qA : q ∣ A * L := (hL ▸ dvd_mul_right q ℓ).mul_left _
        have h1 := Nat.dvd_add (Nat.dvd_add c2 qT) qA
        rw [show w + (T - N) * L + A * L = H + (a + r) by omega] at h1
        exact (Nat.dvd_add_right (Int.natCast_dvd_natCast.1 D.q_H)).1 h1
      obtain ⟨-, sh'⟩ := D.old_leg hAL hX' ui'
      -- the shift, in units of `L`
      have eshift : i' - H + ((A * L : ℕ) : ℤ) = ((I' : ℤ) + A - yk) * L := by
        rw [hi', hyk, hL]
        push_cast
        ring
      obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = (I' : ℤ) + A - yk := by
        refine ⟨((I' : ℤ) + A - yk).toNat, Int.toNat_of_nonneg ?_⟩
        exact nonneg_of_mul_nonneg_left (eshift ▸ sh') (by exact_mod_cast L0)
      have uP := ZMod.val_lt u
      have uL : u.val * L + L ≤ p := by
        have := Nat.mul_le_mul_right L (show u.val + 1 ≤ P by omega)
        rw [add_mul, one_mul] at this
        omega
      have dL : (d : ℤ) * L = i' - H + ((A * L : ℕ) : ℤ) := by rw [hd, eshift]
      have fit : j0 + (u.val + d) * L + w ≤ n + e := by
        have key : ((j0 + (u.val + d) * L + w : ℕ) : ℤ) ≤ ((n + e : ℕ) : ℤ) := by
          have e2 : ((j0 + (u.val + d) * L + w : ℕ) : ℤ)
              = (j0 : ℤ) + ((u.val * L : ℕ) : ℤ) + (d : ℤ) * L + (w : ℕ) := by push_cast; ring
          rw [e2, dL]
          omega
        exact_mod_cast key
      have first : tabC Y n w ((j0 + u.val * L : ℕ) : ℤ) = F (N - A) u := by
        have := D.C_cls0 wlt offw u.val 0 (by
          have := Nat.mul_le_mul_right L (show u.val ≤ u.val + d by omega)
          rw [add_zero, ← hL]
          omega)
        rw [add_zero, ZMod.natCast_zmod_val] at this
        simp only [hF, wF]
        exact this
      have second : tabC Y n w (((j0 + u.val * L : ℕ) : ℤ) + i' - H + (A * L : ℕ))
          = F (N - A) (u + s A) := by
        have e2 : ((j0 + u.val * L : ℕ) : ℤ) + i' - H + (A * L : ℕ)
            = ((j0 + (u.val + d) * L : ℕ) : ℤ) := by
          have e3 : ((j0 + (u.val + d) * L : ℕ) : ℤ)
              = ((j0 + u.val * L : ℕ) : ℤ) + (d : ℤ) * L := by push_cast; ring
          rw [e3, dL]
          ring
        have := D.C_cls0 wlt offw u.val d fit
        rw [Nat.cast_add u.val d, ZMod.natCast_zmod_val] at this
        simp only [hF, wF, hs, ← hd, Int.cast_natCast]
        rw [e2]
        exact this
      rw [first, second]
      ring
    have total : ∀ u : ZMod P,
        ∑ p ∈ antidiagonal N, cA p.1 * (F p.2 (u + s p.1) - F p.2 u)
          = -∑ A ∈ range (N + 1), if A * L < H + a then
              tabX X n H (A * L) i'
                * (tabC Y n (W - A * L) ((j0 + u.val * L : ℕ) : ℤ)
                  - tabC Y n (W - A * L) (((j0 + u.val * L : ℕ) : ℤ) + i' - H + (A * L : ℕ)))
            else 0 := by
      intro u
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_neg_distrib]
      refine sum_congr rfl fun A hA => ?_
      rw [term u A (Nat.lt_succ_iff.1 (mem_range.1 hA))]
      split_ifs <;> simp
    -- a product in `L`
    have supp : ∀ (u : ZMod P) (M : ℕ), M ≤ H + a → ∀ y < M, tabX X n H y i'
        * (tabC Y n (W - y) ((j0 + u.val * L : ℕ) : ℤ)
          - tabC Y n (W - y) (((j0 + u.val * L : ℕ) : ℤ) + i' - H + y)) ≠ 0 → L ∣ y := by
      intro u M hM y hy c1
      exact (D.old_leg (by omega) (left_ne_zero_of_mul c1) ui').1
    have uP : ∀ u : ZMod P, u.val * L + L ≤ p := by
      intro u
      have := Nat.mul_le_mul_right L (show u.val + 1 ≤ P from ZMod.val_lt u)
      rw [add_mul, one_mul] at this
      omega
    rcases hN.lt_or_eq with lt | eq
    · -- below the last total only older terms occur
      refine ⟨0, fun u => ?_⟩
      have WT : W + L ≤ H + a + r := by
        have := Nat.mul_le_mul_right L (show N + 1 ≤ T by omega)
        rw [add_mul, one_mul] at this
        omega
      have Wlt : W < H + a := by omega
      have offW : ¬q ∣ W := fun c2 => off <| by
        have qT : q ∣ (T - N) * L := (hL ▸ dvd_mul_right q ℓ).mul_left _
        have h1 := Nat.dvd_add c2 qT
        have NT : N * L ≤ T * L := Nat.mul_le_mul_right L hN
        rw [show W + (T - N) * L = H + (a + r) by omega] at h1
        exact (Nat.dvd_add_right (Int.natCast_dvd_natCast.1 D.q_H)).1 h1
      set j : ℤ := ((j0 + u.val * L : ℕ) : ℤ) with hj
      have qj : (q : ℤ) ∣ j :=
        Int.natCast_dvd_natCast.2 (dvd_add D.q_j0 ((hL ▸ dvd_mul_right q ℓ).mul_left _))
      have sj : Safe q ℓ H j := D.safe_j0 _
      have graded : ∑ y ∈ range (W + 1), tabX X n H y i'
          * (tabC Y n (W - y) j - tabC Y n (W - y) (j + i' - H + y)) = 0 := by
        by_cases all : ∀ y ≤ W, tabX X n H y i' = 0
        · exact sum_eq_zero fun y hy => by
            rw [all y (Nat.lt_succ_iff.1 (mem_range.1 hy)), zero_mul]
        push Not at all
        obtain ⟨y1, y1W, hy1⟩ := all
        obtain ⟨-, sh1⟩ := D.old_leg (show y1 < H + a by omega) hy1 ui'
        have TL : L ≤ (T - N) * L := Nat.le_mul_of_pos_left L (by omega)
        have uu := uP u
        exact D.old_graded Wlt offW qi' qj sj i'0 (by omega) (by omega) (by omega) (by omega)
          (by omega)
      rw [total u, neg_eq_zero]
      rw [sum_multiples L0 (supp u (W + 1) (by omega)) (show W + 1 ≤ (N + 1) * L by omega)]
        at graded
      rw [← graded]
      refine sum_congr rfl fun A hA => ?_
      have hA' := mem_range.1 hA
      have ANL : A * L ≤ N * L := Nat.mul_le_mul_right L (by omega)
      rw [ite_eq_left (show A * L < H + a by omega), ite_eq_left (show A * L < W + 1 by omega)]
    · -- at the last total the current term is constant
      subst eq
      refine ⟨c ((j0 / q : ℕ) : ZMod ℓ)
        * (tabZ X n a r i' - cycW X n a q (ℓ * P) r (cls q (ℓ * P) i')), fun u => ?_⟩
      have W0 : W = H + a + r := by rw [hW, Nat.sub_self, zero_mul, Nat.sub_zero]
      have uu := uP u
      have res := D.residual hr off low i'0 i'1 i'r ui' u.val (by rw [← hL]; omega)
        (by rw [← hL]; omega) (by rw [← hL]; omega)
      rw [← hL] at res
      have eL' : (T + 1) * L = T * L + L := by ring
      have sp := supp u (H + a) le_rfl
      rw [W0] at sp
      rw [sum_multiples L0 sp (show H + a ≤ (T + 1) * L by omega)] at res
      rw [total u, W0]
      linear_combination -res
  -- the product at the leg of the site
  have fin := mul_diff_eq_zero cA s F T eqn (a := yk) (b := T - yk) (by omega) u
  have ey : yk * L = y0 := by rw [hyk, mul_comm]
  have mirrorX : tabX X n H y0 i' = -tabX X n H y0 i := by
    unfold tabX
    rw [zent_skew D.X_skew]
    congr 2 <;> omega
  have c0 : cA yk ≠ 0 := by
    simp only [hcA, ey]
    rw [ite_eq_left hy0, mirrorX]
    exact neg_ne_zero.2 hX
  have h1 := sub_eq_zero.1 ((mul_eq_zero.1 fin).resolve_left c0)
  have es : s yk = (I' : ZMod P) := by
    simp only [hs]
    rw [show (I' : ℤ) + yk - yk = (I' : ℤ) by ring, Int.cast_natCast]
  have eF : F (T - yk) = cls0 Y n q ℓ P j0 (H + a + r - y0) := by
    simp only [hF]
    rw [show T - (T - yk) = yk by omega, ey]
  rwa [es, eF] at h1

/-- **True lifts on the old class**, and with them the true lifts of the whole grid at the grade
`r`. -/
theorem lifted_step [CharZero K] (D : StopData X Y n e a H Q R q ℓ P h j0 c) {r : ℕ}
    (hr : r ≤ R) (off : ¬q ∣ a + r) (low : ∀ w < r, q ∣ r - w → Lifted X n e a H q ℓ P w) :
    Lifted X n e a H q ℓ P r := by
  obtain ⟨qL, Lp, pQ, size, p0⟩ := D.numbers
  intro i i0 ir qi cond
  by_cases si : Safe q ℓ H i
  · exact D.safeLifted hr off low i i0 ir qi si
  have i1 : i < n := cond.resolve_left si
  by_cases lead : tabX X n H 0 i = 0
  swap
  · exact D.unsafe_active hr off low i0 i1 ir si lead
  by_cases big : ((q * (ℓ * P) : ℕ) : ℤ) ≤ n - i
  · exact D.unsafe_inactive hr off low i0 ir si lead big
  -- a site less than a period below `n`
  have Ln : ((q * ℓ : ℕ) : ℤ) ∣ (n : ℤ) - i := by
    have := dvd_sub D.L_nH (not_not.1 si)
    rwa [show (n : ℤ) - H - (i - H) = n - i by ring] at this
  have L0 : 0 < q * ℓ := Nat.mul_pos D.q_pos (NeZero.pos ℓ)
  obtain ⟨I', hI⟩ : ∃ I' : ℕ, (n : ℤ) - i = I' * (q * ℓ : ℕ) := by
    obtain ⟨d, hd⟩ := Ln
    have pos : (0 : ℤ) < ((q * ℓ : ℕ) : ℤ) := by exact_mod_cast L0
    have nn : (0 : ℤ) ≤ ((q * ℓ : ℕ) : ℤ) * d := by
      rw [← hd]
      omega
    have d0 : 0 ≤ d := nonneg_of_mul_nonneg_right nn pos
    exact ⟨d.toNat, by rw [Int.toNat_of_nonneg d0, hd, mul_comm]⟩
  have pPL : q * (ℓ * P) = P * (q * ℓ) := by ring
  have IP : I' < P := by
    by_contra c1
    have := Nat.mul_le_mul_right (q * ℓ) (show P ≤ I' by omega)
    rw [← Nat.cast_mul] at hI
    omega
  have I0 : 0 < I' := by
    by_contra c1
    obtain rfl : I' = 0 := by omega
    rw [Nat.cast_zero, zero_mul] at hI
    omega
  set g := Nat.gcd P I' with hg
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right _ I0
  have gI : g ≤ I' := Nat.le_of_dvd I0 (Nat.gcd_dvd_right _ _)
  refine D.unsafe_of_block hr off low i0 i1 ir si lead (g := g) g0 (by omega) ?_ ?_
  · intro y hy hX u
    have y0 : y ≠ 0 := by
      rintro rfl
      exact hX lead
    have per : Function.Periodic (cls0 Y n q ℓ P j0 (H + a + r - y)) (I' : ZMod P) :=
      fun v => D.mirror hr off low i1 si hI IP hy hX y0 v
    have e1 : ((g : ℕ) : ZMod P) = Nat.gcdB P I' • (I' : ZMod P) := by
      have h1 := congrArg (fun z : ℤ => (z : ZMod P)) (Nat.gcd_eq_gcd_ab P I')
      simp only [Int.cast_natCast, Int.cast_add, Int.cast_mul, ZMod.natCast_self, zero_mul,
        zero_add] at h1
      rw [← hg] at h1
      rw [h1, zsmul_eq_mul, mul_comm]
    rw [e1]
    exact per.zsmul _ u
  · intro k hk
    have h1 := Nat.mul_le_mul_right (q * ℓ) (show k + 1 ≤ I' by omega)
    rw [add_mul, one_mul] at h1
    have := D.j0_lt
    rw [hI, ← Nat.cast_mul]
    exact_mod_cast (show j0 + k * (q * ℓ) < I' * (q * ℓ) by omega)

end StopData

end SkewExistenceAyb.OriginalStop
