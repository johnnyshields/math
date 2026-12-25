/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ForceInputs.PostSplit

/-!
# The prior transfer in `subsec:charge-derivative`

At a grade in the zero run, the post sum is the increment at the first post site. The
visible shifts preserve each finer class. Once the open losses have been paid, averaging
on the finer classes and then the coarser class restores the remaining omitted address.
-/

namespace SkewExistenceAyb.DescLoad

open Finset SkewExistenceAyb.Slab SkewExistenceAyb.ForceInputs

variable {K : Type*} [Field K] {b : ℕ} [NeZero b]

/-- At a tested grade in the zero run, all post terms except the first vanish. At the first
nonzero offset the same holds if that offset is a period of the leading list. -/
theorem postPart_of_zero_run {Q : ℕ → ZMod b → K} {w : ℕ → K} {d c e T i : ℕ}
    (lists : SlabLists b d c e Q) (wT : w T ≠ 0) (dT : d ∣ T)
    (zero : ∀ j, 0 < j → j < i → w (T + j) = 0)
    (last : w (T + i) = 0 ∨ d ∣ i) (h : ZMod b) :
    postPart Q w T i h = delta Q T i h := by
  unfold postPart
  rw [sum_eq_single_of_mem 0 (mem_range.2 (by omega))]
  · simp [wT]
  · intro j hj hj0
    rw [mem_range] at hj
    rcases lt_or_eq_of_le (show j ≤ i by omega) with hj' | rfl
    · simp [zero j (by omega) hj']
    · rcases last with hzero | di
      · simp [hzero]
      · have mem : ((T + j : ℕ) : ZMod b) ∈ Slab.H b d :=
          (mem_H_nat lists.d_dvd _).2 (dvd_add dT di)
        rw [Nat.sub_self, delta, lists.lead_mem mem, sub_self, mul_zero]

variable [CharZero K]

/-- If the visible sum on each finer class has mean zero, a constant post increment vanishes
on every fully paid class. One unpaid finer class on a coarser orbit is then restored by
summing the increments on that orbit. -/
theorem prior_increment {z D : ℕ} (zD : z ∣ D) (f E : ZMod b → K) {x step : ZMod b}
    (hs : step ∈ Slab.H b z)
    (constant : ∀ y ∈ cls z x, ∀ t ∈ cls D y, f (t + step) - f t = f (y + step) - f y)
    (mean : ∀ y, ∑ t ∈ cls D y, E t = 0)
    (lost : ∀ y ∈ cls z x, ∀ t ∈ cls z x, E y + (f (y + step) - f y) ≠ 0 →
      E t + (f (t + step) - f t) ≠ 0 → y - t ∈ Slab.H b D) :
    f (x + step) = f x := by
  classical
  have incl : Slab.H b D ≤ Slab.H b z := H_mono zD
  let inc (y : ZMod b) := f (y + step) - f y
  have lift : ∀ y ∈ cls z x, cls D y ⊆ cls z x := by
    intro y hy t ht
    have h := add_mem (incl (mem_cls.1 ht)) (mem_cls.1 hy)
    apply mem_cls.2
    convert h using 1
    ring
  have paid : ∀ y ∈ cls z x, (∀ t ∈ cls D y, E t + inc t = 0) → inc y = 0 := by
    intro y hy eqn
    have h : ∑ t ∈ cls D y, (E t + inc t) = 0 := sum_eq_zero eqn
    rw [sum_add_distrib, mean, zero_add, sum_congr rfl (constant y hy), sum_const,
      nsmul_eq_mul] at h
    exact (mul_eq_zero.1 h).resolve_left (card_cls_ne_zero D y)
  have hx : x ∈ cls z x := mem_cls.2 (by rw [sub_self]; exact zero_mem _)
  by_cases good : ∀ t ∈ cls D x, E t + inc t = 0
  · exact sub_eq_zero.1 (paid x hx good)
  push Not at good
  obtain ⟨u, hu, hu'⟩ := good
  have off : ∀ y ∈ cls z x, y ∉ cls D x → inc y = 0 := by
    intro y hy hyD
    apply paid y hy
    intro t ht
    by_contra ne
    apply hyD
    apply mem_cls.2
    have h := add_mem (sub_mem (lost t (lift y hy ht) u (lift x hx hu) ne hu')
      (mem_cls.1 ht)) (mem_cls.1 hu)
    convert h using 1
    ring
  have total : ∑ t ∈ cls z x, inc t = 0 := by
    simp only [inc, sum_sub_distrib, sum_cls_shift hs, sub_self]
  rw [← sum_subset (lift x hx) off, sum_congr rfl (constant x hx), sum_const,
    nsmul_eq_mul] at total
  exact sub_eq_zero.1 ((mul_eq_zero.1 total).resolve_left (card_cls_ne_zero D x))

omit [NeZero b] in
/-- Two distinct lost addresses in an interval shorter than `D` cannot belong to one `D`-class. -/
private theorem loss_eq_of_same_class {D lo hi l l' : ℕ} (Db : D ∣ b) (short : hi ≤ lo + D)
    (hl : lo ≤ l ∧ l < hi) (hl' : lo ≤ l' ∧ l' < hi)
    (same : -(l : ZMod b) - -(l' : ZMod b) ∈ Slab.H b D) : l = l' := by
  have c : -(l : ZMod b) - -(l' : ZMod b) = (((l' : ℤ) - l : ℤ) : ZMod b) := by
    push_cast
    ring
  rw [c, mem_H Db] at same
  have := Int.eq_zero_of_abs_lt_dvd same (by rw [abs_lt]; omega)
  omega

omit [NeZero b] in
/-- One unpaid address in a finer class with a zero visible contribution is restored by its mean.
At least one other representative has to fit. -/
private theorem restore_visible_zero {S : Finset (ZMod b)} {E F : ZMod b → K}
    {x : ZMod b} (hx : x ∈ S) (long : 1 < S.card)
    (const : ∀ y ∈ S, F y = F x) (mean : ∑ y ∈ S, E y = 0)
    (hole : E x = 0) (others : ∀ y ∈ S, y ≠ x → E y + F y = 0) : E x + F x = 0 := by
  classical
  have m : ∑ y ∈ S.erase x, (E y + F y) = 0 := by
    refine sum_eq_zero fun y hy => others y (mem_erase.1 hy).2 (mem_erase.1 hy).1
  rw [sum_add_distrib, sum_erase_eq_sub hx, mean, hole, sub_zero, zero_add,
    sum_congr rfl (fun y hy => const y (mem_erase.1 hy).2), sum_const, nsmul_eq_mul] at m
  have card : 0 < (S.erase x).card := by rw [card_erase_of_mem hx]; omega
  rw [hole, zero_add]
  exact (mul_eq_zero.1 m).resolve_left (Nat.cast_ne_zero.2 card.ne')

/-- If all failures of the column equation are in the open arc, the paid visible losses leave
at most the one exceptional address. A class must contain at least two actual representatives. -/
theorem lossClass_of_visible_zero {z D lo hi : ℕ} (zD : z ∣ D) (Db : D ∣ b) (Db' : D < b)
    {x edge : ZMod b} (short : hi ≤ lo + D) {E F : ZMod b → K}
    (constant : ∀ y ∈ cls z x, ∀ t ∈ cls D y, F t = F y)
    (mean : ∀ y, ∑ t ∈ cls D y, E t = 0)
    (arc : ∀ y ∈ cls z x, E y + F y ≠ 0 → ∃ l, (lo ≤ l ∧ l < hi) ∧ y = -(l : ZMod b))
    (visible_zero : ∀ y ∈ cls z x, y ≠ edge → E y + F y ≠ 0 → E y = 0) :
    ∀ y ∈ cls z x, ∀ t ∈ cls z x, E y + F y ≠ 0 → E t + F t ≠ 0 → y - t ∈ Slab.H b D := by
  classical
  have eq_edge : ∀ y ∈ cls z x, E y + F y ≠ 0 → y = edge := by
    intro y hy ne
    by_contra yh
    have hyD : y ∈ cls D y := mem_cls.2 (by rw [sub_self]; exact zero_mem _)
    have y2 : y + (D : ZMod b) ∈ cls D y := mem_cls.2 (by
      rw [add_sub_cancel_left]; exact AddSubgroup.mem_zmultiples _)
    have D0 : 0 < D := Nat.pos_of_dvd_of_pos Db (Nat.pos_of_ne_zero (NeZero.ne b))
    have distinct : y ≠ y + (D : ZMod b) := by
      intro h
      have Dzero : (D : ZMod b) = 0 := by rw [← add_right_inj y, add_zero]; exact h.symm
      exact (not_le_of_gt Db') (Nat.le_of_dvd D0 ((ZMod.natCast_eq_zero_iff D b).1 Dzero))
    have card : 1 < (cls D y).card := one_lt_card.2 ⟨y, hyD, y + D, y2, distinct⟩
    refine ne (restore_visible_zero hyD card (constant y hy) (mean y)
      (visible_zero y hy yh ne) fun t ht hty => ?_)
    by_contra hbad
    have htz : t ∈ cls z x := by
      apply mem_cls.2
      have h := add_mem (H_mono zD (mem_cls.1 ht)) (mem_cls.1 hy)
      convert h using 1
      ring
    obtain ⟨l, hl, el⟩ := arc y hy ne
    obtain ⟨l', hl', el'⟩ := arc t htz hbad
    have eq : l' = l := loss_eq_of_same_class Db short hl' hl (by
      simpa only [el, el'] using (mem_cls.1 ht))
    exact hty (by rw [el, el', eq])
  intro y hy t ht hy' ht'
  rw [eq_edge y hy hy', eq_edge t ht ht', sub_self]
  exact zero_mem _

/-- **The private step in `subsec:charge-derivative`**. Failures of `eq:post-split` are
confined to the lost arc. The visible losses need to be paid only at addresses met by a
tested class, except at the one surviving address. The shift at the post site induces `z`
modulo the already measured subgroup. -/
theorem prior_period_off_grid {Q : ℕ → ZMod b → K} {w : ℕ → K} {d c e T i z D n : ℕ}
    {J : Finset ℕ} {A R : ℕ → ℕ} (lists : SlabLists b d c e Q)
    (zD : z ∣ D) (Db : D ∣ b) (Db' : D < b) (zT : z ∣ T)
    (shift : (z : ZMod b) - T ∈ Slab.H b D)
    (dz : d ∣ z) (iD : i < D) (wT : w T ≠ 0)
    (zero : ∀ j, 0 < j → j < i → w (T + j) = 0)
    (last : w (T + i) = 0 ∨ d ∣ i) (period : Preserves c e D Q (D : ZMod b))
    (visible : ∀ l ∈ J, w (A l) ≠ 0 → (A l : ZMod b) ∈ Slab.H b D)
    {x : ZMod b} (privateOut : x + i ∉ Slab.H b z)
    (short : n + i ≤ e + 1 + D)
    (lost : ∀ y ∈ cls z x, visiblePart Q w J A R T n i y + postPart Q w T i y ≠ 0 →
      ∃ l, e < l ∧ l < n + i ∧ y = -(l : ZMod b))
    (paid : ∀ l, e < l → l < n + i → l ≠ n + e → (i : ZMod b) - l ∉ Slab.H b z →
      visiblePart Q w J A R T n i (-(l : ZMod b)) = 0) :
    Q i (x + z) = Q i x := by
  let r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b)
  have zmem : (T : ZMod b) ∈ Slab.H b z := (mem_H_nat (zD.trans Db) T).2 zT
  have adm : ∀ y ∈ cls z x, ¬((D : ℤ) ∣ (c : ℤ) - e + i ∧ y - r ∈ Slab.H b D) := by
    rintro y hy ⟨di, yr⟩
    have zri : (z : ℤ) ∣ (c : ℤ) - e + i :=
      (Int.natCast_dvd_natCast.2 zD).trans di
    obtain ⟨k, hk⟩ := zri
    have hri : r + i ∈ Slab.H b z := by
      refine AddSubgroup.mem_zmultiples_iff.2 ⟨k, ?_⟩
      have eq := congrArg (Int.cast : ℤ → ZMod b) hk
      push_cast at eq
      simpa [r, zsmul_eq_mul, mul_comm] using eq.symm
    apply privateOut
    have h := sub_mem (add_mem hri (H_mono zD yr)) (mem_cls.1 hy)
    convert h using 1
    ring
  have close : ∀ y ∈ cls z x, y + (T : ZMod b) ∈ cls z x := by
    intro y hy
    apply mem_cls.2
    have h := add_mem (mem_cls.1 hy) zmem
    convert h using 1
    ring
  have const : ∀ y ∈ cls z x, ∀ t ∈ cls D y,
      Q i (t + T) - Q i t = Q i (y + T) - Q i y := by
    intro y hy t ht
    have per := period.of_mem dvd_rfl (mem_cls.1 ht)
    have one := per i iD y (adm y hy)
    have two := per i iD (y + T) (adm (y + T) (close y hy))
    rw [add_sub_cancel] at one
    rw [show y + T + (t - y) = t + T by ring] at two
    rw [one, two]
  have mean : ∀ y, ∑ t ∈ cls D y, visiblePart Q w J A R T n i t = 0 := by
    intro y
    unfold visiblePart
    rw [sum_comm]
    refine sum_eq_zero fun l hl => ?_
    rw [← mul_sum]
    by_cases wl : w (A l) = 0
    · simp [wl]
    unfold delta
    rw [sum_sub_distrib, sum_cls_shift (visible l hl wl), sub_self, mul_zero]
  have localEq := postPart_of_zero_run lists wT (dz.trans zT) zero last
  have arc (y : ZMod b) (hy : y ∈ cls z x)
      (bad : visiblePart Q w J A R T n i y + (Q i (y + T) - Q i y) ≠ 0) :
      ∃ l, (e + 1 ≤ l ∧ l < n + i) ∧ y = -(l : ZMod b) := by
    obtain ⟨l, el, hi, eq⟩ := lost y hy (by rwa [localEq, delta])
    exact ⟨l, ⟨el, hi⟩, eq⟩
  have oneClass := lossClass_of_visible_zero zD Db Db' (edge := -((n + e : ℕ) : ZMod b))
    short const mean arc (fun y hy notEdge bad => by
      obtain ⟨l, ⟨el, hi⟩, rfl⟩ := arc y hy bad
      refine paid l el hi (fun e => notEdge (by rw [e])) fun tested => privateOut ?_
      have h := sub_mem tested (mem_cls.1 hy)
      convert h using 1
      ring)
  have step := prior_increment zD (Q i) (visiblePart Q w J A R T n i) zmem const mean oneClass
  have hx : x ∈ cls z x := mem_cls.2 (by rw [sub_self]; exact zero_mem _)
  have h := (period.of_mem dvd_rfl shift) i iD (x + T) (adm _ (close x hx))
  rw [show x + T + ((z : ZMod b) - T) = x + z by ring, step] at h
  exact h

open SkewExistenceAyb.ClosingColumn in
omit [CharZero K] in
/-- The column directions give the failure arc of `eq:post-split`. The quiet row pays the
center direction, and the output exclusion cannot occur on the tested private class. -/
theorem post_failure_in_arc {Q : ℕ → ZMod b → K} {w : ℕ → K} {d c e i z D n a : ℕ}
    {J : Finset ℕ} {A R : ℕ → ℕ} (lists : SlabLists b d c e Q)
    (site : PostSite w c n J A R) (hec : e ≤ c) (hex : e < a) (ca : c = a + c % D)
    (below : c % D + n + i < D) (top : c + n + i < b) (fit : e + (c % D + n + i) < b)
    (dirs : ColumnDirections b c e D a Q w) (ends : closingSum Q w (c + n + i) (-(e : ZMod b)) = 0)
    (quiet : closingSum Q w (c + n + i) ((c - e : ℕ) : ZMod b) = 0)
    (zb : z ∣ b) (zT : z ∣ c + n) {x : ZMod b} (privateOut : x + i ∉ Slab.H b z)
    (y : ZMod b) (hy : y ∈ cls z x)
    (bad : visiblePart Q w J A R (c + n) n i y + postPart Q w (c + n) i y ≠ 0) :
    ∃ l, e < l ∧ l < n + i ∧ y = -(l : ZMod b) := by
  by_contra no
  have arc : ∀ l : ℕ, e < l → l < n + i → y ≠ -(l : ZMod b) :=
    fun l el li eq => no ⟨l, el, li, eq⟩
  have out : y + ((c + n + i : ℕ) : ZMod b) ≠ 0 := by
    intro zero
    apply privateOut
    have zm := (mem_H_nat zb (c + n)).2 zT
    have p : -(y - x + ((c + n : ℕ) : ZMod b)) ∈ Slab.H b z :=
      neg_mem (add_mem (mem_cls.1 hy) zm)
    convert p using 1
    rw [Nat.cast_add] at zero
    linear_combination zero
  by_cases center : y = ((c - e : ℕ) : ZMod b)
  · apply bad
    rw [center]
    rw [closingSum_post_split site] at quiet
    exact (mul_eq_zero.1 quiet).resolve_left site.nonzero
  exact bad (visible_add_post_eq_zero site lists hec hex ca below top fit dirs ends center out arc)

omit [NeZero b] [CharZero K] in
/-- Reflection transfers the private-output step to the other side of the same list.
The two sites must be genuine reflection pairs at this grade. -/
theorem prior_period_of_reflection {f : ZMod b → K} {x r step : ZMod b}
    (atStart : f (r - (x + step)) = -f (x + step))
    (atEnd : f (r - x) = -f x)
    (other : f (r - (x + step) + step) = f (r - (x + step))) :
    f (x + step) = f x := by
  have add : r - (x + step) + step = r - x := by ring
  rw [add, atEnd, atStart] at other
  exact neg_injective other.symm

omit [NeZero b] [CharZero K] in
/-- The private-output result and actual skew reflection give the full profile step away
from the simultaneous class. No value is assigned to that class. -/
theorem prior_period {Q : ℕ → ZMod b → K} {d c e i z : ℕ}
    (lists : SlabLists b d c e Q) (ipos : 0 < i) (ib : i < b)
    (zb : z ∣ b)
    (priv : ∀ x : ZMod b, x + i ∉ Slab.H b z → Q i (x + z) = Q i x)
    {x : ZMod b}
    (fit : ¬((z : ℤ) ∣ (c : ℤ) - e + i ∧
      x - (((c : ℤ) - e : ℤ) : ZMod b) ∈ Slab.H b z)) :
    Q i (x + z) = Q i x := by
  let r : ZMod b := (((c : ℤ) - e : ℤ) : ZMod b)
  by_cases xpriv : x + i ∉ Slab.H b z
  · exact priv x xpriv
  push Not at xpriv
  have mz : (z : ZMod b) ∈ Slab.H b z := AddSubgroup.mem_zmultiples _
  have zri_of_mem (he : r + i ∈ Slab.H b z) : (z : ℤ) ∣ (c : ℤ) - e + i := by
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 he
    have hcast : r + (i : ZMod b) = (z : ZMod b) * (k : ZMod b) := by
      simpa only [zsmul_eq_mul, mul_comm] using hk.symm
    have zero : ((((c : ℤ) - e + i) - (z : ℤ) * k : ℤ) : ZMod b) = 0 := by
      simpa only [r, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_natCast] using
        sub_eq_zero.mpr hcast
    have hz := dvd_add ((Int.natCast_dvd_natCast.2 zb).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 zero)) (dvd_mul_right (z : ℤ) k)
    rwa [sub_add_cancel] at hz
  have rpriv : r - i - (x + z) + i ∉ Slab.H b z := by
    intro h
    have rm : r - x ∈ Slab.H b z := by
      have := add_mem h mz
      convert this using 1
      ring
    have zri : r + i ∈ Slab.H b z := by
      have := add_mem rm xpriv
      convert this using 1
      ring
    exact fit ⟨zri_of_mem zri, by simpa only [neg_sub] using neg_mem rm⟩
  have notOmitted (y : ZMod b) (hy : y - x ∈ Slab.H b z) :
      ¬((((c : ℤ) - e + i : ℤ) : ZMod b) = 0 ∧ y = r) := by
    rintro ⟨ri, rfl⟩
    have zri := (Int.natCast_dvd_natCast.2 zb).trans
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ri)
    exact fit ⟨zri, by simpa only [neg_sub] using neg_mem hy⟩
  refine prior_period_of_reflection (r := r - (i : ZMod b))
    (lists.skew i (x + z) ipos ib (notOmitted _ (by simpa using mz)))
    (lists.skew i x ipos ib (notOmitted _ (by rw [sub_self]; exact zero_mem _))) ?_
  exact priv _ rpriv

omit [Field K] [NeZero b] [CharZero K] in
/-- Converting a step of the measured profile to the actual two-index difference on the
fitted ranges. No value on the simultaneous omitted class is inferred. -/
theorem entry_shift_of_profile (Y : ℕ → ℕ → K) (Q : ℕ → ZMod b → K) {e i m t z : ℕ}
    (et : e ≤ t)
    (first : Y m t = Q i ((t - e : ℕ) : ZMod b))
    (second : Y (m + z) (t + z) = Q i ((t + z - e : ℕ) : ZMod b))
    (step : Q i (((t - e : ℕ) : ZMod b) + z) = Q i ((t - e : ℕ) : ZMod b)) :
    Y (m + z) (t + z) = Y m t := by
  rw [second, first, show t + z - e = t - e + z by omega, Nat.cast_add, step]

end SkewExistenceAyb.DescLoad
