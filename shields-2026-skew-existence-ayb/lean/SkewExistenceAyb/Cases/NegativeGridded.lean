/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cases.NegativeBlank

/-!
# The gridded positions beyond the slice and the two blanks (`subsec:negative-ages`)

The gridded list `T^w` of `eq:long-negative` is carried below its first range by
`eq:negative-square` at the first support site.  Below `l` its grades are then constant, the
missing mate makes them vanish at the sites `l ∣ r + z`, and together with `Data.blank_mate` this
gives the two blanks and the `l`-period of the profiles on their whole window.
-/

namespace SkewExistenceAyb.Induction

open Finset Function

namespace Data

variable {X Y : ℕ → ℕ → HField} {m n p q l r t M : ℕ}

/-- The class on the cycle of the gridded position `n - b`. -/
def cls (n q l b : ℕ) : ZMod (q / l) := ((((n : ℤ) - b) / l : ℤ))

/-- **`eq:long-negative`, the whole range**: at a grade `w < q` with `l ∤ r + w`, the entry at
total `m + r + w` with first index `b ∈ l ℤ`, `max(w, 1) ≤ b ≤ M`, is read on the cycle.  The
indices `b > m` lie below the range of `Per`; there `eq:negative-square` at the first support site
has no term with a layer at `b`. -/
theorem gridded_value (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) :
    ∀ w < q, ¬l ∣ r + w → ∀ b, l ∣ b → 0 < b → w ≤ b → b ≤ M →
      X b (m + r + w - b) = F X m n q l r w (cls n q l b) := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have mM := D.mM
  have tn := D.tn
  have eta := D.eta
  have nm := D.guard.nm
  have room := D.room
  have qt := D.qt
  have lq' := Nat.le_of_dvd q0 lq
  intro w
  induction w using Nat.strong_induction_on with
  | _ w ihw =>
  intro wq hw b
  induction b using Nat.strong_induction_on with
  | _ b ihb =>
  intro lb b0 wb bM
  have lble := Nat.le_of_dvd b0 lb
  rcases le_or_gt b m with bm | mb
  · have per := (G w wq hw).1 ((n : ℤ) - b)
      (dvd_sub (by exact_mod_cast ln) (by exact_mod_cast lb)) (by omega) (by omega) (by omega)
    unfold cls
    rw [← per]
    unfold T
    rw [show ((n : ℤ) - ((n : ℤ) - b)).toNat = b by omega,
      show (((m - n : ℕ) : ℤ) + r + w + ((n : ℤ) - b)).toNat = m + r + w - b by omega]
  obtain ⟨V0, -, qt'⟩ := D.V0_lift
  obtain ⟨c, hc⟩ : ∃ c, c = m + r + w + t - b := ⟨_, rfl⟩
  have la : l ∣ n - t := Nat.dvd_sub ln lt
  have lc : ¬l ∣ c := fun d => by
    have h1 : l ∣ c + b := Nat.dvd_add d lb
    rw [show c + b = m + t + (r + w) by omega] at h1
    exact hw ((Nat.dvd_add_right (Nat.dvd_add lm lt)).1 h1)
  have key := D.guard.negative_square (w := w) (M := M) (a := n - t) (b := b) (c := c) D.gcd
    D.pol D.lower wq (by omega) bM (by omega) (by omega) lc
    (Or.inl ⟨D.old q0 V0, by
      rw [Nat.sub_eq_zero_of_le mb.le, D.guard.skX, D.guard.rowX, neg_zero]⟩)
  have far : ∀ s ∈ range (w + 1), Guard.layer Y n s b = 0 := fun s hs => by
    rw [mem_range] at hs
    exact V_far (by omega)
  have key' : ∑ s ∈ range (w + 1), V Y n s (n - t)
      * (X b (m + r + (w - s) - b) - X (m + r + (w - s) - c) c) = 0 := by
    rw [← key]
    refine sum_congr rfl fun s hs => ?_
    rw [far s hs, zero_mul, add_zero]
  have step : ∀ s, l ∣ s → t + s ≤ b →
      cls n q l (b - t - s) = cls n q l b + (((t + s) / l : ℕ) : ZMod (q / l)) := by
    intro s ls sb
    unfold cls
    have d : (l : ℤ) ∣ ((t + s : ℕ) : ℤ) := by exact_mod_cast Nat.dvd_add lt ls
    rw [show (n : ℤ) - ((b - t - s : ℕ) : ℤ) = ((n : ℤ) - b) + ((t + s : ℕ) : ℤ) by omega,
      Int.add_ediv_of_dvd_right d]
    rw [Int.cast_add, ← Int.natCast_ediv, Int.cast_natCast]
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_zero (s := Ico (0 + 1) (w + 1))
    (fun s hs => ?_), add_zero] at key'
  · have z := sub_eq_zero.1 ((mul_eq_zero.1 key').resolve_left V0)
    rw [Nat.sub_zero] at z
    rw [z, show m + r + w - c = b - t by omega, show c = m + r + w - (b - t) by omega,
      ihb (b - t) (by omega) (Nat.dvd_sub lb lt) (by omega) (by omega) (by omega)]
    have e := step 0 (dvd_zero _) (by omega)
    rw [Nat.sub_zero, Nat.add_zero] at e
    have zero : ((t / l : ℕ) : ZMod (q / l)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      exact Nat.div_dvd_div lq qt'
    rw [e, zero, add_zero]
  · rw [mem_Ico] at hs
    by_cases z : V Y n s (n - t) = 0
    · rw [z, zero_mul]
    have ls := (D.toNegative.cost la (by omega) z).1
    have lws : ¬l ∣ r + (w - s) := fun d => by
      have := Nat.dvd_add d ls
      rw [show r + (w - s) + s = r + w by omega] at this
      exact hw this
    have inv := (G w wq hw).2 (n - t) (by omega) la s (by omega) (by omega) z
    have e : sig n q l s (n - t) = (((t + s) / l : ℕ) : ZMod (q / l)) := by
      unfold sig
      rw [show ((n + s : ℕ) : ℤ) - ((n - t : ℕ) : ℤ) = ((t + s : ℕ) : ℤ) by omega,
        ← Int.natCast_ediv, Int.cast_natCast]
    rw [e] at inv
    rw [show m + r + (w - s) - c = b - t - s by omega,
      show c = m + r + (w - s) - (b - t - s) by omega,
      ihw (w - s) (by omega) (by omega) lws b lb b0 (by omega) bM,
      ihw (w - s) (by omega) (by omega) lws (b - t - s) (Nat.dvd_sub (Nat.dvd_sub lb lt) ls)
        (by omega) (by omega) (by omega),
      step s ls (by omega), inv, sub_self, mul_zero]

/-- **The gridded grades below `l` have period `l`**: `T^v` is constant on the cycle, the pairs of
`Y` at positive cost generating `l ℤ` together with `q`. -/
theorem gridded_const (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) {v : ℕ} (vl : v < l) (lv : ¬l ∣ r + v)
    (g : ZMod (q / l)) : F X m n q l r v g = F X m n q l r v 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have nm := D.guard.nm
  let K : AddSubgroup ℤ := (periodGroup X m n q l r v).comap (Int.castAddHom (ZMod (q / l)))
  obtain ⟨d, hd⟩ := Int.subgroup_cyclic K
  rw [← AddSubgroup.zmultiples_eq_closure, ← Int.zmultiples_natAbs] at hd
  have mem : ∀ k : ℕ, (k : ZMod (q / l)) ∈ periodGroup X m n q l r v → d.natAbs ∣ k := by
    intro k hk
    have : (k : ℤ) ∈ K := by
      change (((k : ℤ)) : ZMod (q / l)) ∈ periodGroup X m n q l r v
      rwa [Int.cast_natCast]
    rw [hd, Int.mem_zmultiples_iff] at this
    exact_mod_cast this
  have dq : d.natAbs ∣ q / l := mem _ (by rw [ZMod.natCast_self]; exact zero_mem _)
  have kq : l * d.natAbs ∣ q := by
    have := Nat.mul_dvd_mul_left l dq
    rwa [Nat.mul_div_cancel' lq] at this
  have pairs : ∀ s, 1 ≤ s → s < q → ∀ I J, I + J = n + s → Y I J ≠ 0 → l * d.natAbs ∣ J := by
    intro s s1 sq I J ij ne
    obtain ⟨lI, lJ⟩ := D.gcd.grid s sq I J ij ne
    have ls : l ∣ s := by
      have h := Nat.dvd_add lI lJ
      rw [ij] at h
      exact (Nat.dvd_add_right ln).1 h
    have sle : s + l ≤ q := by
      have := Nat.le_of_dvd (by omega) (Nat.dvd_sub lq ls)
      omega
    have vs : ¬l ∣ r + (v + s) := fun h => by
      rw [← Nat.add_assoc] at h
      exact lv ((Nat.dvd_add_left ls).1 h)
    have nz : V Y n s I ≠ 0 := by
      unfold V Guard.layer
      rw [ite_eq_left (by omega), show n + s - I = J by omega]
      exact ne
    have inv := (G (v + s) (by omega) vs).2 I (by omega) lI s s1 (by omega) nz
    rw [show v + s - s = v by omega] at inv
    have e : sig n q l s I = ((J / l : ℕ) : ZMod (q / l)) := by
      unfold sig
      rw [show ((n + s : ℕ) : ℤ) - (I : ℤ) = (J : ℤ) by omega, ← Int.natCast_ediv,
        Int.cast_natCast]
    rw [e] at inv
    have := Nat.mul_dvd_mul_left l (mem _ inv)
    rwa [Nat.mul_div_cancel' lJ] at this
  have gcd : NegativeGcd Y n p q (l * d.natAbs) := by
    refine ⟨kq, kq.trans D.qp, kq.trans D.qn, fun s sq I J ij ne => ?_⟩
    rcases Nat.eq_zero_or_pos s with rfl | s0
    · rw [Nat.add_zero] at ij
      have qI := D.leadq I (by rwa [show n - I = J by omega])
      refine ⟨kq.trans qI, kq.trans ?_⟩
      rw [show J = n - I by omega]
      exact Nat.dvd_sub D.qn qI
    · refine ⟨pairs s s0 sq J I (by omega) ?_, pairs s s0 sq I J ij ne⟩
      rw [D.guard.skY]
      exact neg_ne_zero.2 ne
  have one : d.natAbs = 1 := by
    have h := D.greatest _ gcd
    have : l * d.natAbs ∣ l * 1 := by rwa [Nat.mul_one]
    exact Nat.dvd_one.1 (Nat.dvd_of_mul_dvd_mul_left l0 this)
  have all : g ∈ periodGroup X m n q l r v := by
    have : (g.val : ℤ) ∈ K := by
      rw [hd, one]
      exact Int.mem_zmultiples_iff.2 (one_dvd _)
    change (((g.val : ℤ)) : ZMod (q / l)) ∈ periodGroup X m n q l r v at this
    rwa [Int.cast_natCast, ZMod.natCast_zmod_val] at this
  have := all 0
  rwa [zero_add] at this

/-- The gridded entries of a grade `v < l` with `l ∤ r + v` are all equal. -/
theorem gridded_eq (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) {v b : ℕ} (vl : v < l) (lv : ¬l ∣ r + v)
    (lb : l ∣ b) (b0 : 0 < b) (bM : b ≤ M) :
    X b (m + r + v - b) = F X m n q l r v 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, -⟩ := D.facts
  have := Nat.le_of_dvd b0 lb
  have := Nat.le_of_dvd q0 lq
  rw [D.gridded_value G v (by omega) lv b lb b0 (by omega) bM]
  exact D.gridded_const G vl lv _

/-- **The blank `(r+v, c]`** (`subsec:negative-ages`), every `v < z ≤ η`: with `c = M - m` and
`η = c - r`, the profile entry at first index `r + z` vanishes, `r + z` inside the window. -/
theorem blank (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) {v z : ℕ} (v0 : 0 < v) (vl : v < l)
    (vz : v < z) (zM : m + r + z ≤ M) (rm : r + z ≤ m) : X (r + z) (m + v - z) = 0 := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, inst, qH, qp, three, Ht⟩ := D.facts
  have mM := D.mM
  have eta := D.eta
  have lq' := Nat.le_of_dvd q0 lq
  have tn := D.tn
  have nm := D.guard.nm
  have qt := D.qt
  have room := D.room
  by_cases lz : l ∣ r + z
  · have lv : ¬l ∣ r + v := fun d => by
      have h := Nat.dvd_sub lz d
      rw [show r + z - (r + v) = z - v by omega] at h
      have := Nat.le_of_dvd (by omega) h
      omega
    have h1 := D.gridded_eq G vl lv lz (by omega) (by omega)
    have h2 := D.gridded_eq G vl lv (b := m + r + z) (by
      rw [Nat.add_assoc]; exact Nat.dvd_add lm lz) (by omega) zM
    rw [show m + r + v - (m + r + z) = 0 by omega, D.guard.skX, D.guard.rowX, neg_zero] at h2
    rw [← h2, show m + r + v - (r + z) = m + v - z by omega] at h1
    exact h1
  · have := D.blank_mate v0 vl vz zM lz (J := m - z) (by omega) (by omega) (by
      rw [show ((m - z : ℕ) : ℤ) + z = m by omega]
      exact_mod_cast lm)
    rwa [show m + r - (m - z) = r + z by omega, show m - z + v = m + v - z by omega] at this

/-- **The blank `[v-η, -1]`**, the skew mirror of `blank`, at its representative modulo `m`. -/
theorem blank_skew (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) {v z : ℕ} (v0 : 0 < v) (vl : v < l)
    (vz : v < z) (zM : m + r + z ≤ M) (rm : r + z ≤ m) : X (m + v - z) (r + z) = 0 := by
  rw [D.guard.skX, D.blank G v0 vl vz zM rm, neg_zero]

/-- **The `l`-period of the profiles** (`subsec:negative-ages`), on the window `[v, m]` of first
indices, omitting only the simultaneous `l`-pairs at `l ∣ r + v`. -/
theorem profile_period (D : Data X Y m n p q l r t M)
    (G : ∀ w < q, ¬l ∣ r + w → Good X Y m n q l r M w) {v I I' : ℕ} (v0 : 0 < v) (vl : v < l)
    (vI : v ≤ I) (Im : I ≤ m) (vI' : v ≤ I') (Im' : I' ≤ m) (dv : (l : ℤ) ∣ (I' : ℤ) - I)
    (omit' : l ∣ r + v → ¬l ∣ I) : X I (m + r + v - I) = X I' (m + r + v - I') := by
  obtain ⟨l0, q0, p0, ln, lm, lp, lq, lt, -⟩ := D.facts
  have mM := D.mM
  have lm' : (l : ℤ) ∣ (m : ℤ) := by exact_mod_cast lm
  have tr : l ∣ I ↔ l ∣ I' := by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
    exact (dvd_iff_dvd_of_dvd_sub dv).symm
  by_cases lI : l ∣ I
  · have lv : ¬l ∣ r + v := fun d => omit' d lI
    rw [D.gridded_eq G vl lv lI (by omega) (by omega),
      D.gridded_eq G vl lv (tr.1 lI) (by omega) (by omega)]
  have lI' : ¬l ∣ I' := fun d => lI (tr.2 d)
  have trK : l ∣ m + r + v - I ↔ l ∣ m + r + v - I' := by
    rw [← Int.natCast_dvd_natCast, ← Int.natCast_dvd_natCast]
    refine dvd_iff_dvd_of_dvd_sub ?_
    rwa [show ((m + r + v - I : ℕ) : ℤ) - ((m + r + v - I' : ℕ) : ℤ) = (I' : ℤ) - I by omega]
  by_cases lK : l ∣ m + r + v - I
  · have lv : ¬l ∣ r + v := fun d => by
      have h := Nat.dvd_sub (Nat.dvd_add lm d) lK
      rw [show m + (r + v) - (m + r + v - I) = I by omega] at h
      exact lI h
    have mirror : ∀ i, v ≤ i → i ≤ m → l ∣ m + r + v - i →
        X i (m + r + v - i) = -F X m n q l r v 0 := by
      intro i vi im li
      have h := D.gridded_eq G vl lv li (by omega) (by omega)
      rw [show m + r + v - (m + r + v - i) = i by omega] at h
      rw [D.guard.skX, h]
    rw [mirror I vI Im lK, mirror I' vI' Im' (trK.1 lK)]
  have := D.period (v := v) (J := m + r - I) (J' := m + r - I') vl (by omega) (by omega)
    (by omega) (by omega)
    (by
      rw [show ((m + r - I' : ℕ) : ℤ) - ((m + r - I : ℕ) : ℤ) = -((I' : ℤ) - I) by omega]
      exact dv.neg_right)
    (by
      intro d
      rw [show ((m + r - I : ℕ) : ℤ) - r = (m : ℤ) - I by omega] at d
      have := dvd_sub lm' d
      rw [sub_sub_cancel] at this
      exact lI (by exact_mod_cast this))
    (by rwa [show m + r - I + v = m + r + v - I by omega])
  rw [show m + r - (m + r - I') = I' by omega, show m + r - I' + v = m + r + v - I' by omega,
    show m + r - (m + r - I) = I by omega, show m + r - I + v = m + r + v - I by omega] at this
  exact this.symm

end Data

end SkewExistenceAyb.Induction
