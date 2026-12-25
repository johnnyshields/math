/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Offsets.LagSlice
import SkewExistenceAyb.Algebra.CyclicProduct

/-!
# The lag slice: mixed pairs and the step `D = d`

* `LagData.shift_of_rows`: `lem:product` on one class of the grid: if the row of a gridded
  position vanishes on the class at every total of a progression, each earlier cycle has the
  corresponding shift there.
* `LagData.mixed`: a retained coefficient with exactly one exponent on `d` vanishes.
* `LagData.onGrid_base`: the step `D = d` of the decreasing cost bound of `lem:lag-slice`.
-/

namespace SkewExistenceAyb.Offsets

open Finset

variable {K : Type*} [Field K] [CharZero K]

namespace LagData

variable {d b t n : ℕ} {a : ℤ} {D F : ℕ → ℤ → K}

omit [CharZero K] in
/-- A row supported on costs divisible by `p`, summed over those costs. -/
theorem term_sum {p : ℕ} (p0 : 0 < p) (t s : ℕ) (y j : ℤ)
    (supp : ∀ α ≤ s, D α y ≠ 0 → p ∣ α) :
    retainedTerm D F t s y j = ∑ c ∈ range (s / p + 1),
      D (p * c) y * (F (s - p * c) j - F (s - p * c) (j + y + t + ((p * c : ℕ) : ℤ))) := by
  set f : ℕ → K := fun α => D α y * (F (s - α) j - F (s - α) (j + y + t + α)) with hf
  change ∑ α ∈ range (s + 1), f α = ∑ c ∈ range (s / p + 1), f (p * c)
  rw [← sum_image (s := range (s / p + 1)) (g := fun c => p * c) (f := f)
    (fun x _ y _ e => Nat.eq_of_mul_eq_mul_left p0 e)]
  refine (sum_subset (fun α hα => ?_) fun α hα hn => ?_).symm
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hα
    have h1 : p * c ≤ p * (s / p) := Nat.mul_le_mul_left _ (Nat.lt_succ_iff.1 (mem_range.1 hc))
    have h2 := Nat.mul_div_le s p
    exact mem_range.2 (by omega)
  · have αs : α ≤ s := Nat.lt_succ_iff.1 (mem_range.1 hα)
    have z : D α y = 0 := by
      by_contra c
      have e := Nat.mul_div_cancel' (supp α αs c)
      exact hn (mem_image.2 ⟨α / p, mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right αs)), e⟩)
    simp only [hf, z, zero_mul]

/-- **`lem:product` on a class of the grid.**  Let `b = p * q` and `y` on `p`, with the row of
`y` supported on costs divisible by `p`, and let `p` not divide `s`.  If that row vanishes on the
class of `r` at every total `s' ≤ s` with `s' ≡ s`, then each earlier cycle `F (s - α)` with
`D α y ≠ 0` has period `y + t + α` on the class. -/
theorem shift_of_rows (h : LagData d b t n a D F) {p q : ℕ} (hq : b = p * q) (p0 : 0 < p)
    {y r : ℤ} (dy : (p : ℤ) ∣ y) (dt : (p : ℤ) ∣ t) {s : ℕ} (ds : ¬p ∣ s)
    (supp : ∀ α ≤ s, D α y ≠ 0 → p ∣ α)
    (rows : ∀ s' ≤ s, s' % p = s % p → ∀ m < q, retainedTerm D F t s' y (r + p * m) = 0)
    {α : ℕ} (hα : α < s) (ne : D α y ≠ 0) (j : ℤ) (jr : (p : ℤ) ∣ j - r) :
    F (s - α) (j + y + t + α) = F (s - α) j := by
  have q0 : NeZero q := ⟨fun e => by
    have := h.b_pos
    rw [hq, e, mul_zero] at this
    exact lt_irrefl _ this⟩
  have s0pos : 0 < s % p := Nat.pos_of_ne_zero fun e => ds (Nat.dvd_of_mod_eq_zero e)
  set s0 := s % p with hs0
  set T := s / p with hT
  have sT : s0 + p * T = s := Nat.mod_add_div s p
  set e : ℤ := (y + t) / p with he
  have pe : (p : ℤ) * e = y + t := Int.mul_ediv_cancel' (dvd_add dy dt)
  set c : ℕ → K := fun i => D (p * i) y with hc
  set sh : ℕ → ZMod q := fun i => ((e + i : ℤ) : ZMod q) with hsh
  set Fc : ℕ → ZMod q → K := fun i x => F (s0 + p * i) (r + p * x.val) with hFc
  have val : ∀ (v : ℕ) (z : ℤ), F v (r + p * ((z : ZMod q).val : ℤ)) = F v (r + p * z) := by
    intro v z
    refine (h.cycle_congr v ?_).symm
    have ev : ((z : ZMod q).val : ℤ) = z - q * (z / q) := by
      rw [ZMod.val_intCast, Int.emod_def]
    rw [ev, hq]
    exact ⟨z / q, by push_cast; ring⟩
  have self : ∀ x : ZMod q, ((x.val : ℤ) : ZMod q) = x := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have eqn : ∀ N ≤ T, ∃ β, ∀ x, ∑ w ∈ antidiagonal N,
      c w.1 * (Fc w.2 (x + sh w.1) - Fc w.2 x) = β := by
    intro N hN
    refine ⟨0, fun x => ?_⟩
    have mN : p * N ≤ p * T := Nat.mul_le_mul_left _ hN
    have mod' : (s0 + p * N) % p = s0 := by
      rw [Nat.add_mul_mod_self_left, hs0, Nat.mod_mod]
    have div' : (s0 + p * N) / p = N := by
      rw [Nat.add_mul_div_left _ _ p0, Nat.div_eq_of_lt (Nat.mod_lt _ p0), zero_add]
    have z := rows (s0 + p * N) (by omega) mod' x.val (ZMod.val_lt x)
    rw [term_sum p0 t _ y _ fun α hα => supp α (by omega), div'] at z
    rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← neg_eq_zero, ← sum_neg_distrib]
    refine Eq.trans (sum_congr rfl fun i hi => ?_) z
    have iN : i ≤ N := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have m1 : p * i ≤ p * N := Nat.mul_le_mul_left _ iN
    have idx : s0 + p * N - p * i = s0 + p * (N - i) := by
      rw [Nat.mul_sub]; omega
    have moved : Fc (N - i) (x + sh i)
        = F (s0 + p * (N - i)) (r + p * (x.val : ℤ) + y + t + ((p * i : ℕ) : ℤ)) := by
      have ex : x + sh i = (((x.val : ℤ) + (e + i) : ℤ) : ZMod q) := by
        rw [Int.cast_add, self]
      simp only [hFc]
      rw [ex, val]
      congr 1
      push_cast
      linear_combination pe
    simp only [hc, moved, idx]
    simp only [hFc]
    ring
  have m2 : p * (α / p) = α := Nat.mul_div_cancel' (supp α hα.le ne)
  have aT : α / p ≤ T := Nat.div_le_div_right hα.le
  set x0 : ℤ := (j - r) / p with hx0
  have px : (p : ℤ) * x0 = j - r := Int.mul_ediv_cancel' jr
  have key := mul_diff_eq_zero (G := ZMod q) c sh Fc T eqn (a := α / p) (b := T - α / p)
    (by omega) (x0 : ZMod q)
  have c0 : c (α / p) ≠ 0 := by simpa only [hc, m2] using ne
  have key' := sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left c0)
  have idx : s0 + p * (T - α / p) = s - α := by
    rw [Nat.mul_sub, m2]
    have : p * (α / p) ≤ p * T := Nat.mul_le_mul_left _ aT
    omega
  have ex : (x0 : ZMod q) + sh (α / p) = ((x0 + (e + (α / p : ℕ)) : ℤ) : ZMod q) := by
    simp only [hsh]
    push_cast
    ring
  have α' : (p : ℤ) * ((α / p : ℕ) : ℤ) = α := by exact_mod_cast m2
  simp only [hFc, idx] at key'
  rw [ex, val, val] at key'
  rw [show r + p * (x0 + (e + ((α / p : ℕ) : ℤ))) = j + y + t + α by
    linear_combination px + pe + α', show r + p * x0 = j by linear_combination px] at key'
  exact key'

omit [CharZero K] in
/-- A shift `I` of a cycle on the class of `r` mod `p`, together with its period `b`, gives the
period `gcd b I` there. -/
theorem class_gcd (h : LagData d b t n a D F) {p I : ℕ} (p0 : 0 < p) (pb : p ∣ b) (pI : p ∣ I)
    (u : ℕ) (r : ℤ) (per : ∀ j : ℤ, (p : ℤ) ∣ j - r → F u (j + I) = F u j) :
    Function.Periodic (fun w : ℤ => F u (r + p * w)) ((Nat.gcd b I / p : ℕ) : ℤ) := by
  set g := Nat.gcd b I with hg
  have dg : p ∣ g := Nat.dvd_gcd pb pI
  have eg : (p : ℤ) * (g / p : ℕ) = g := by exact_mod_cast Nat.mul_div_cancel' dg
  have eb : (p : ℤ) * (b / p : ℕ) = b := by exact_mod_cast Nat.mul_div_cancel' pb
  have eI : (p : ℤ) * (I / p : ℕ) = I := by exact_mod_cast Nat.mul_div_cancel' pI
  set φ : ℤ → K := fun w => F u (r + p * w) with hφ
  have perI : Function.Periodic φ ((I / p : ℕ) : ℤ) := by
    intro v
    have := per (r + p * v) (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _)
    simp only [hφ]
    rw [← this]
    congr 1
    linear_combination eI
  have perb : Function.Periodic φ ((b / p : ℕ) : ℤ) := by
    intro v
    refine h.cycle_congr _ ?_
    rw [show r + p * (v + ((b / p : ℕ) : ℤ)) - (r + p * v) = b by linear_combination eb]
  have bez : ((g / p : ℕ) : ℤ)
      = Nat.gcdA b I * ((b / p : ℕ) : ℤ) + Nat.gcdB b I * ((I / p : ℕ) : ℤ) := by
    have e := Nat.gcd_eq_gcd_ab b I
    rw [← hg] at e
    have p0' : (p : ℤ) ≠ 0 := by exact_mod_cast p0.ne'
    refine mul_left_cancel₀ p0' ?_
    linear_combination eg + e - Nat.gcdA b I * eb - Nat.gcdB b I * eI
  rw [bez]
  exact (perb.int_mul _).add_period (perI.int_mul _)

/-- **The mean over a class.**  A mixed coefficient vanishes if the earlier cycles have period `g`
on every moving class and the third position has room `g`. -/
theorem mixed_of_period (h : LagData d b t n a D F) {s : ℕ} (s0 : 0 < s) (sb : s + d ≤ b)
    (lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i) {x : ℤ} (dx : (d : ℤ) ∣ x)
    (ds : ¬(d : ℤ) ∣ s) {g : ℕ} (g0 : 0 < g) (dg : d ∣ g) (gb : g ≤ b)
    (room : (g : ℤ) ≤ (n : ℤ) - x - t - s)
    (per : D s x ≠ 0 → ∀ r : ℤ, 1 ≤ a + r → a + r ≤ d → ¬(d : ℤ) ∣ r → ¬(d : ℤ) ∣ a + s + r →
      ∀ α < s, D α x ≠ 0 → ∀ u : ℤ,
        F (s - α) (r + d * (u + (g / d : ℕ))) = F (s - α) (r + d * u)) :
    D s x = 0 := by
  by_contra ne
  have nn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.d_n
  have tt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.d_t
  have d0 : (0 : ℤ) < d := by exact_mod_cast h.d_pos
  have al := h.a_lt
  have ag := h.a_gt
  have room4 : (t : ℤ) + 4 * b ≤ n := by exact_mod_cast h.room
  have db' : (d : ℤ) ≤ b := by exact_mod_cast Nat.le_of_dvd h.b_pos h.d_b
  have gb' : (g : ℤ) ≤ b := by exact_mod_cast gb
  obtain ⟨x1, x2⟩ := h.window s x ne
  have xoff := (h.retained s x ne).1
  have agree : F 0 (0 + s) - F 0 0 = F 0 (-a - s + s) - F 0 (-a - s) := by
    rw [zero_add, show -a - (s : ℤ) + s = -a by ring, h.lead_odd (-a), h.lead_odd (-a - s),
      show -a - -a = 0 by ring, show -a - (-a - (s : ℤ)) = s by ring]
    ring
  obtain ⟨j0, moved, j1, j2⟩ := h.exists_moved (p := s) ds 0 (-a - s) agree
  obtain ⟨r, rr, rlo, rhi⟩ : ∃ r : ℤ, (d : ℤ) ∣ r - j0 ∧ 1 ≤ a + r ∧ a + r ≤ d := by
    refine ⟨(a + j0 - 1) % d + 1 - a, ⟨-((a + j0 - 1) / d), ?_⟩, ?_, ?_⟩
    · rw [Int.emod_def]; ring
    · have := Int.emod_nonneg (a + j0 - 1) d0.ne'
      omega
    · have := Int.emod_lt_of_pos (a + j0 - 1) d0
      omega
  have roff : ¬(d : ℤ) ∣ r := fun c => j1 (by
    rw [sub_zero]; have := dvd_sub c rr; rwa [sub_sub_cancel] at this)
  have rk : ¬(d : ℤ) ∣ a + s + r := fun c => j2 (by
    have := dvd_sub c rr
    rwa [show a + s + r - (r - j0) = j0 - (-a - s) by ring] at this)
  have gd : (d : ℤ) * (g / d : ℕ) = g := by exact_mod_cast Nat.mul_div_cancel' dg
  -- the equation at every representative of the class
  have eqn : ∀ m ∈ range (g / d), retainedTerm D F t s x (r + d * m) = 0 := by
    intro m hm
    have hm' := mem_range.1 hm
    have mb : (d : ℤ) * m + d ≤ g := by
      have : d * (m + 1) ≤ d * (g / d) := Nat.mul_le_mul_left _ hm'
      rw [Nat.mul_div_cancel' dg, mul_add, mul_one] at this
      exact_mod_cast this
    have md : (0 : ℤ) ≤ d * m := by positivity
    have joff : ¬(d : ℤ) ∣ r + d * m := fun c => roff (by
      have := dvd_sub c (dvd_mul_right (d : ℤ) m); rwa [add_sub_cancel_right] at this)
    have jr : ¬(d : ℤ) ∣ a + s + (r + d * m) := fun c => rk (by
      have := dvd_sub c (dvd_mul_right (d : ℤ) m)
      rwa [show a + s + (r + d * m) - d * m = a + s + r by ring] at this)
    have koff : ¬(d : ℤ) ∣ (n : ℤ) - a - t - s - x - (r + d * m) := fun c => jr (by
      have := dvd_sub (dvd_sub (dvd_sub nn tt) dx) c
      rwa [show (n : ℤ) - t - x - (n - a - t - s - x - (r + d * m)) = a + s + (r + d * m) by
        ring] at this)
    have k0 : (n : ℤ) - a - t - s - x - (r + d * m) ≠ 0 := fun c => koff (c ▸ dvd_zero _)
    refine h.row_eq_zero s0 sb lower dx (by omega) (by omega) xoff joff jr (by omega) (by omega)
      (by omega) (by omega)
  have total := sum_eq_zero eqn
  unfold retainedTerm at total
  rw [sum_comm, sum_range_succ, sum_eq_zero, zero_add, Nat.sub_self] at total
  swap
  · intro α hα
    by_cases z : D α x = 0
    · simp [z]
    have gr := lower α (mem_range.1 hα) x z
    have dα : (d : ℤ) ∣ α := by
      have := dvd_sub gr.2 gr.1
      rwa [add_sub_cancel_left] at this
    rw [← mul_sum, sum_sub_distrib]
    set w : ℤ := (x + t + α) / d with hw
    have dw : (d : ℤ) * w = x + t + α := Int.mul_ediv_cancel' (dvd_add (dvd_add dx tt) dα)
    have := class_sum_shift (d := 1) (b := g / d) (one_dvd _)
      (Nat.div_pos (Nat.le_of_dvd g0 dg) h.d_pos) (fun u => F (s - α) (r + d * u))
      (per ne r rlo rhi roff rk α (mem_range.1 hα) z) 0 w (by simp)
    simp only [Nat.div_one, Nat.cast_one, one_mul, zero_add] at this
    have eq : ∑ m ∈ range (g / d), F (s - α) (r + d * m + x + t + α)
        = ∑ m ∈ range (g / d), F (s - α) (r + d * m) := by
      refine Eq.trans (sum_congr rfl fun m _ => ?_) this
      congr 1
      linear_combination -dw
    rw [eq, sub_self, mul_zero]
  have term : ∀ m ∈ range (g / d),
      D s x * (F 0 (r + d * m) - F 0 (r + d * m + x + t + s))
        = D s x * (F 0 j0 - F 0 (j0 + s)) := by
    intro m _
    have e1 : F 0 (r + d * m) = F 0 j0 := h.lead_congr (by
      rw [show r + d * (m : ℤ) - j0 = (r - j0) + d * m by ring]
      exact dvd_add rr (dvd_mul_right _ _))
    have e2 : F 0 (r + d * m + x + t + s) = F 0 (j0 + s) := h.lead_congr (by
      rw [show r + d * (m : ℤ) + x + t + s - (j0 + s) = (r - j0) + d * m + x + t by ring]
      exact dvd_add (dvd_add (dvd_add rr (dvd_mul_right _ _)) dx) tt)
    rw [e1, e2]
  rw [sum_congr rfl term, sum_const, card_range, nsmul_eq_mul] at total
  have q0 : (g / d : ℕ) ≠ 0 := (Nat.div_pos (Nat.le_of_dvd g0 dg) h.d_pos).ne'
  rcases mul_eq_zero.1 total with c | c
  · exact q0 (Nat.cast_eq_zero.1 c)
  · exact ne ((mul_eq_zero.1 c).resolve_right (sub_ne_zero.2 moved.symm))

/-- **The mixed pairs with room**: `n - x - t - s ≥ b`. -/
theorem mixed_long (h : LagData d b t n a D F) {s : ℕ} (s0 : 0 < s) (sb : s + d ≤ b)
    (lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i) {x : ℤ} (dx : (d : ℤ) ∣ x)
    (ds : ¬(d : ℤ) ∣ s) (room : (b : ℤ) ≤ (n : ℤ) - x - t - s) : D s x = 0 := by
  refine h.mixed_of_period s0 sb lower dx ds h.b_pos h.d_b le_rfl room
    fun _ r _ _ _ _ α _ _ u => h.cycle_congr _ ?_
  have bd : (d : ℤ) * (b / d : ℕ) = b := by exact_mod_cast Nat.mul_div_cancel' h.d_b
  rw [show r + d * (u + ((b / d : ℕ) : ℤ)) - (r + d * u) = b by linear_combination bd]

/-- **The mixed pairs**: one exponent on `d`, `d` not dividing the cost. -/
theorem mixed (h : LagData d b t n a D F) {s : ℕ} (s0 : 0 < s) (sb : s + d ≤ b)
    (lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i) {x : ℤ} (dx : (d : ℤ) ∣ x)
    (ds : ¬(d : ℤ) ∣ s) : D s x = 0 := by
  by_cases room : (b : ℤ) ≤ (n : ℤ) - x - t - s
  · exact h.mixed_long s0 sb lower dx ds room
  rw [not_le] at room
  by_contra ne
  have nn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.d_n
  have tt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.d_t
  have al := h.a_lt
  have ag := h.a_gt
  have room4 : (t : ℤ) + 4 * b ≤ n := by exact_mod_cast h.room
  have db' : (d : ℤ) ≤ b := by exact_mod_cast Nat.le_of_dvd h.b_pos h.d_b
  have b0 := h.b_pos
  have bn : (b : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.b_n
  have bt : (b : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.b_t
  have dsN : ¬d ∣ s := fun c => ds (Int.natCast_dvd_natCast.2 c)
  obtain ⟨x1, x2⟩ := h.window s x ne
  have xoff := (h.retained s x ne).1
  set I : ℕ := ((n : ℤ) - x).toNat with hI
  have Ic : (I : ℤ) = n - x := by omega
  set g := Nat.gcd b I with hg
  have gB : g ∣ b := Nat.gcd_dvd_left _ _
  have gI : g ∣ I := Nat.gcd_dvd_right _ _
  have dI : d ∣ I := Int.natCast_dvd_natCast.1 (by rw [Ic]; exact dvd_sub nn dx)
  have dg : d ∣ g := Nat.dvd_gcd h.d_b dI
  have g0 : 0 < g := Nat.gcd_pos_of_pos_left _ b0
  have Ine : (n : ℤ) - x - t - b ≠ 0 := fun c => xoff (by
    rw [show x = (n : ℤ) - t - b by omega]
    exact dvd_sub (dvd_sub bn bt) dvd_rfl)
  have gle : (g : ℤ) ≤ n - x - t - b := by
    refine Int.le_of_dvd (by omega) ?_
    rw [← Ic]
    exact dvd_sub (dvd_sub (Int.natCast_dvd_natCast.2 gI)
      (Int.natCast_dvd_natCast.2 (gB.trans h.b_t))) (Int.natCast_dvd_natCast.2 gB)
  refine ne (h.mixed_of_period s0 sb lower dx ds g0 dg (Nat.le_of_dvd b0 gB) (by omega) ?_)
  intro _ r rlo rhi roff rk α hα zα u
  -- the partner coefficient
  have gr := lower α hα x zα
  have dα : (d : ℤ) ∣ α := by
    have := dvd_sub gr.2 gr.1
    rwa [add_sub_cancel_left] at this
  set y := (n : ℤ) - t - α - x with hy
  have zy : D α y ≠ 0 := fun c => zα (by rw [h.skew α x, ← hy, c, neg_zero])
  have dy : (d : ℤ) ∣ y := dvd_sub (dvd_sub (dvd_sub nn tt) dα) dx
  obtain ⟨y1, y2⟩ := h.window α y zy
  have yoff := (h.retained α y zy).1
  have supp : ∀ α' ≤ s, D α' y ≠ 0 → d ∣ α' := by
    intro α' hα' c
    rcases lt_or_eq_of_le hα' with lt | rfl
    · have gr' := lower α' lt y c
      have := dvd_sub gr'.2 gr'.1
      rw [add_sub_cancel_left] at this
      exact Int.natCast_dvd_natCast.1 this
    · exact absurd (h.mixed_long s0 sb lower dy ds (by omega)) c
  have bq : b = d * (b / d) := (Nat.mul_div_cancel' h.d_b).symm
  have rows : ∀ s' ≤ s, s' % d = s % d → ∀ m < b / d,
      retainedTerm D F t s' y (r + d * m) = 0 := by
    intro s' hs' mod' m hm
    have ds' : ¬d ∣ s' := fun c => dsN (Nat.dvd_of_mod_eq_zero (by
      rw [← mod']; exact Nat.mod_eq_zero_of_dvd c))
    have s'0 : 0 < s' := Nat.pos_of_ne_zero fun e => ds' (by rw [e]; exact dvd_zero _)
    have ss : (d : ℤ) ∣ (s : ℤ) - s' := Nat.modEq_iff_dvd.1 mod'
    have mb : (d : ℤ) * m + d ≤ b := by
      have : d * (m + 1) ≤ d * (b / d) := Nat.mul_le_mul_left _ hm
      rw [Nat.mul_div_cancel' h.d_b, mul_add, mul_one] at this
      exact_mod_cast this
    have md : (0 : ℤ) ≤ d * m := by positivity
    have joff : ¬(d : ℤ) ∣ r + d * m := fun c => roff (by
      have := dvd_sub c (dvd_mul_right (d : ℤ) m); rwa [add_sub_cancel_right] at this)
    have jr : ¬(d : ℤ) ∣ a + s' + (r + d * m) := fun c => rk (by
      have := dvd_sub (dvd_add c ss) (dvd_mul_right (d : ℤ) m)
      rwa [show a + s' + (r + d * m) + (s - s') - d * m = a + s + r by ring] at this)
    refine h.row_eq_zero s'0 (by omega) (fun α'' hα'' => lower α'' (by omega)) dy (by omega)
      (by omega) yoff joff jr (by omega) (by omega) (by omega) (by omega)
  -- the period `I` on the class, and `b`, give the period `g`
  refine h.class_gcd h.d_pos h.d_b dI (s - α) r (fun j jr => ?_) u
  have := h.shift_of_rows bq h.d_pos dy tt dsN supp rows hα zy j jr
  rw [← this]
  congr 1
  rw [hy]
  linear_combination Ic

/-- **The cost induction at the least step** (`lem:lag-slice`, `D = d`): every retained
coefficient of cost at most `b - d` has both exponents on `d`. -/
theorem onGrid_base (h : LagData d b t n a D F) :
    ∀ s, s + d ≤ b → ∀ x, D s x ≠ 0 → OnGrid d s x := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro sb x ne
    by_cases s0 : s = 0
    · subst s0
      have := h.zero x ne
      exact ⟨this, by simpa using this⟩
    have s0' : 0 < s := Nat.pos_of_ne_zero s0
    have lower : ∀ α < s, ∀ i, D α i ≠ 0 → OnGrid d α i := fun α hα i c =>
      ih α hα (by omega) i c
    have mixed : ∀ y : ℤ, (d : ℤ) ∣ y → ¬(d : ℤ) ∣ s → D s y = 0 := fun y dy ds =>
      h.mixed s0' sb lower dy ds
    have nn : (d : ℤ) ∣ n := Int.natCast_dvd_natCast.2 h.d_n
    have tt : (d : ℤ) ∣ t := Int.natCast_dvd_natCast.2 h.d_t
    by_cases dx : (d : ℤ) ∣ x
    · refine ⟨dx, ?_⟩
      by_contra c
      exact ne (mixed x dx fun ds => c (dvd_add dx ds))
    by_cases dxs : (d : ℤ) ∣ x + s
    · have ds : ¬(d : ℤ) ∣ s := fun c => dx (by
        have := dvd_sub dxs c
        rwa [add_sub_cancel_right] at this)
      have dy : (d : ℤ) ∣ (n : ℤ) - t - s - x := by
        have := dvd_sub (dvd_sub nn tt) dxs
        rwa [show (n : ℤ) - t - (x + s) = n - t - s - x by ring] at this
      exact absurd (by rw [h.skew s x, mixed _ dy ds, neg_zero]) ne
    · exact absurd (h.regular s0' sb lower x dx dxs) ne

end LagData

/-! ## Nonzero instances -/

/-- The retained coefficient of the instances: cost zero, exponents `12` and `36`. -/
def lagCoeff (α : ℕ) (i : ℤ) : ℚ :=
  if α = 0 then (if i = 12 then 1 else if i = 36 then -1 else 0) else 0

theorem lagCoeff_supp {α : ℕ} {i : ℤ} (c : lagCoeff α i ≠ 0) : α = 0 ∧ (i = 12 ∨ i = 36) := by
  unfold lagCoeff at c
  split_ifs at c with h1 h2 h3
  · exact ⟨h1, Or.inl h2⟩
  · exact ⟨h1, Or.inr h3⟩
  all_goals exact absurd rfl c

/-- The hypotheses hold with `d = 4`, `b = 8`, `t = 16`, `n = 64`, the coefficient `lagCoeff`,
and any leading list `L` of least period `4` with the stated oddness and blanks, all positive
cycles being zero. -/
theorem lagData_of_lead (a : ℤ) (ha : -4 < a) (ha' : a < 4) (L : ℤ → ℚ)
    (per : ∀ x, L (x + 4) = L x) (least : ∀ p : ℤ, (∀ x, L (x + p) = L x) → (4 : ℤ) ∣ p)
    (odd : ∀ x, L x = -L (-a - x)) (blank : ∀ x, 0 ≤ x → x ≤ -a → L x = 0) :
    LagData 4 8 16 64 a lagCoeff (fun v x => if v = 0 then L x else 0) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by simpa using ha, by simpa using ha', fun α i c => ?_, fun α i c => ?_, fun α i
    => ?_,
    fun v x => ?_, fun x => ?_, fun p hp => ?_, fun v x => ?_, fun x x0 x1 => ?_, fun i c => ?_,
    fun s s0 _ i j k _ _ _ _ => ?_⟩
  · obtain ⟨rfl, rfl | rfl⟩ := lagCoeff_supp c <;> norm_num
  · obtain ⟨rfl, rfl | rfl⟩ := lagCoeff_supp c <;> norm_num
  · unfold lagCoeff
    by_cases h0 : α = 0
    swap
    · simp [h0]
    subst h0
    simp only [ite_true, Nat.cast_zero, sub_zero]
    have e1 : (((64 : ℕ) : ℤ) - ((16 : ℕ) : ℤ) - i = 12) ↔ i = 36 := by push_cast; omega
    have e2 : (((64 : ℕ) : ℤ) - ((16 : ℕ) : ℤ) - i = 36) ↔ i = 12 := by push_cast; omega
    simp only [e1, e2]
    split_ifs <;> first | omega | norm_num
  · split_ifs
    · have : Function.Periodic L 4 := per
      simpa using this.nat_mul 2 x
    · rfl
  · simpa using per x
  · exact_mod_cast least p (by simpa using hp)
  · split_ifs with h0
    · subst h0
      simpa using odd x
    · simp
  · simpa using blank x x0 x1
  · obtain ⟨-, rfl | rfl⟩ := lagCoeff_supp c <;> norm_num
  · have zero : ∀ i j : ℤ,
        retainedTerm lagCoeff (fun v x => if v = 0 then L x else 0) 16 s i j = 0 := by
      intro i j
      refine sum_eq_zero fun α _ => ?_
      by_cases h0 : α = 0
      · subst h0
        simp only [Nat.sub_zero, ite_eq_right s0.ne', sub_self, mul_zero]
      · simp only [lagCoeff, ite_eq_right h0, zero_mul]
    rw [zero, zero, zero, add_zero, add_zero]

/-- The leading list on `ℤ/4` with value `1` at the class of `u`, `-1` at the class of `3`. -/
def lagList (u x : ℤ) : ℚ := if x % 4 = u then 1 else if x % 4 = 3 then -1 else 0

theorem lagList_per (u x m : ℤ) : lagList u (x + 4 * m) = lagList u x := by
  unfold lagList
  rw [Int.add_mul_emod_self_left]

theorem lagList_least (u : ℤ) (u0 : 0 ≤ u) (u3 : u < 3) (p : ℤ)
    (hp : ∀ x, lagList u (x + p) = lagList u x) : (4 : ℤ) ∣ p := by
  have h0 := hp u
  unfold lagList at h0
  have e : u % 4 = u := by omega
  rw [ite_eq_left e] at h0
  split_ifs at h0 <;> first | omega | norm_num at h0

/-- **Non-vacuity at a positive center**, `a = 1`: a nonzero retained coefficient.  Its positive
cycles and higher coefficients are zero. -/
theorem lagData_witness :
    LagData 4 8 16 64 1 lagCoeff (fun v x => if v = 0 then lagList 0 x else 0) ∧
      lagCoeff 0 12 ≠ 0 := by
  refine ⟨lagData_of_lead 1 (by norm_num) (by norm_num) (lagList 0)
    (fun x => by simpa using lagList_per 0 x 1) (lagList_least 0 (by norm_num) (by norm_num))
    (fun x => ?_) (fun x _ _ => by omega), by simp [lagCoeff]⟩
  unfold lagList
  have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
  rcases this with c | c | c | c
  · rw [show (-((1 : ℤ)) - x) % 4 = 3 by omega, c]; norm_num
  · rw [show (-((1 : ℤ)) - x) % 4 = 2 by omega, c]; norm_num
  · rw [show (-((1 : ℤ)) - x) % 4 = 1 by omega, c]; norm_num
  · rw [show (-((1 : ℤ)) - x) % 4 = 0 by omega, c]; norm_num

/-- **Non-vacuity at a negative center**, `a = -1`, with its blanks at `0` and `1`. -/
theorem lagData_witness_neg :
    LagData 4 8 16 64 (-1) lagCoeff (fun v x => if v = 0 then lagList 2 x else 0) ∧
      lagCoeff 0 12 ≠ 0 := by
  refine ⟨lagData_of_lead (-1) (by norm_num) (by norm_num) (lagList 2)
    (fun x => by simpa using lagList_per 2 x 1) (lagList_least 2 (by norm_num) (by norm_num))
    (fun x => ?_) (fun x x0 x1 => ?_), by simp [lagCoeff]⟩
  · unfold lagList
    have : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
    rcases this with c | c | c | c
    · rw [show (-(-1 : ℤ) - x) % 4 = 1 by omega, c]; norm_num
    · rw [show (-(-1 : ℤ) - x) % 4 = 0 by omega, c]; norm_num
    · rw [show (-(-1 : ℤ) - x) % 4 = 3 by omega, c]; norm_num
    · rw [show (-(-1 : ℤ) - x) % 4 = 2 by omega, c]; norm_num
  · have : x = 0 ∨ x = 1 := by omega
    rcases this with rfl | rfl <;> simp [lagList]

end SkewExistenceAyb.Offsets
