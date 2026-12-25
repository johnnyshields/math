/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Changes.NextComponent

/-!
# The first failure on each side

`eq:unknown-mean`, the step of the unknown list, its cyclic completion, the cyclic equation of the
completed profiles, and `eq:mixed-excess`.

The sites are residues modulo the period `n` (the paper's `p`), on which the two new lists and the
older partners have their periods at private sites.  The step `g` divides `n` and the base length;
a site is private when its image in `ZMod g` is not zero.  The known list has age `b` and the
cyclic profile `P`, of least period `g`, odd about `-b`; the unknown list `F` has age `a`.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset

variable {K : Type*} [Field K] {n g : ℕ} [NeZero n] [NeZero g]

/-- The sites of `ZMod n` over the zero class of `ZMod g`. -/
def grid (h : g ∣ n) : Finset (ZMod n) := univ.filter fun t => ZMod.castHom h (ZMod g) t = 0

/-- The mean of `F` over the class of `j`. -/
def classMean (h : g ∣ n) (F : ZMod n → K) (j : ZMod n) : K :=
  (#(grid h) : K)⁻¹ * ∑ t ∈ grid h, F (j + t)

variable (h : g ∣ n)

omit [NeZero g] in
theorem mem_grid {t : ZMod n} : t ∈ grid h ↔ ZMod.castHom h (ZMod g) t = 0 := by
  simp only [grid, mem_filter, mem_univ, true_and]

omit [NeZero g] in
theorem sum_grid_shift {M : Type*} [AddCommMonoid M] (f : ZMod n → M) {d : ZMod n}
    (hd : ZMod.castHom h (ZMod g) d = 0) :
    ∑ t ∈ grid h, f (t + d) = ∑ t ∈ grid h, f t :=
  sum_equiv (Equiv.addRight d) (fun t => by
    simp only [Equiv.coe_addRight, mem_grid, map_add, hd, add_zero]) (fun _ _ => rfl)

omit [NeZero g] in
theorem sum_grid_neg {M : Type*} [AddCommMonoid M] (f : ZMod n → M) :
    ∑ t ∈ grid h, f (-t) = ∑ t ∈ grid h, f t :=
  sum_equiv (Equiv.neg (ZMod n)) (fun t => by
    simp only [Equiv.neg_apply, mem_grid, map_neg, neg_eq_zero]) (fun _ _ => rfl)

omit [NeZero g] in
theorem card_grid_ne_zero [CharZero K] : (#(grid h) : K) ≠ 0 :=
  Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨0, (mem_grid h).2 (map_zero _)⟩)

omit [NeZero g] in
theorem classMean_congr (F : ZMod n → K) {j j' : ZMod n}
    (e : ZMod.castHom h (ZMod g) j = ZMod.castHom h (ZMod g) j') :
    classMean h F j = classMean h F j' := by
  unfold classMean
  congr 1
  rw [← sum_grid_shift h (fun t => F (j' + t)) (d := j - j') (by rw [map_sub, e, sub_self])]
  exact sum_congr rfl fun t _ => by congr 1; ring

omit [NeZero g] in
/-- The older differences on a leg have zero mean over a private class: the coefficients are
gridded and every partner has the period `n`. -/
theorem older_mean {ι : Type*} (S : Finset ι) (coef v : ι → ZMod n → K) (e : ι → ZMod n)
    (grade : ∀ u ∈ S, ∀ x, coef u x ≠ 0 →
      ZMod.castHom h (ZMod g) x = 0 ∧ ZMod.castHom h (ZMod g) (e u) = 0) (i j : ZMod n) :
    ∑ t ∈ grid h, ∑ u ∈ S, coef u i * (v u (j + t) - v u (j + t + (i + e u))) = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun u hu => ?_
  by_cases h0 : coef u i = 0
  · simp [h0]
  obtain ⟨hi, he⟩ := grade u hu i h0
  have sh := sum_grid_shift h (fun t => v u (j + t)) (d := i + e u)
    (by rw [map_add, hi, he, add_zero])
  rw [← mul_sum, sum_sub_distrib, ← sh, sub_eq_zero.2, mul_zero]
  exact sum_congr rfl fun t _ => by congr 1; ring

omit [NeZero g] in
/-- **`eq:unknown-mean`.**  `O i j` is the older sum on the leg `i` with the partner `j`; on
private partners it is the only one present, and its mean over the class of `j` is zero. -/
theorem unknown_mean [CharZero K] (F Q : ZMod n → K) (O : ZMod n → ZMod n → K) (c : ZMod n)
    (P : ZMod g → K)
    (mean : ∀ i j, ZMod.castHom h (ZMod g) j ≠ 0 → ∑ t ∈ grid h, O i (j + t) = 0)
    (known : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → Q x = P (ZMod.castHom h (ZMod g) x))
    (eqn : ∀ i j l, i + j + l = c → ZMod.castHom h (ZMod g) j ≠ 0 →
      ZMod.castHom h (ZMod g) l ≠ 0 →
      O i j + (F i * (Q j + Q l) + F j * (Q l + Q i) + F l * (Q i + Q j)) = 0)
    {i j l : ZMod n} (sum : i + j + l = c) (pj : ZMod.castHom h (ZMod g) j ≠ 0)
    (pl : ZMod.castHom h (ZMod g) l ≠ 0) :
    F i * (P (ZMod.castHom h (ZMod g) j) + P (ZMod.castHom h (ZMod g) l))
      + classMean h F j * (P (ZMod.castHom h (ZMod g) l) + Q i)
      + classMean h F l * (Q i + P (ZMod.castHom h (ZMod g) j)) = 0 := by
  set π := ZMod.castHom h (ZMod g) with hπ
  have key : ∀ t ∈ grid h, O i (j + t) + (F i * (P (π j) + P (π l))
      + F (j + t) * (P (π l) + Q i) + F (l + -t) * (Q i + P (π j))) = 0 := by
    intro t ht
    have ht0 : π t = 0 := (mem_grid h).1 ht
    have a : π (j + t) = π j := by rw [map_add, ht0, add_zero]
    have b : π (l + -t) = π l := by rw [map_add, map_neg, ht0, neg_zero, add_zero]
    have := eqn i (j + t) (l + -t) (by rw [← sum]; ring) (a ▸ pj) (b ▸ pl)
    rwa [known (j + t) (a ▸ pj), known (l + -t) (b ▸ pl), a, b] at this
  have total := sum_eq_zero key
  simp only [sum_add_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at total
  rw [mean i j pj, zero_add, sum_grid_neg h (fun t => F (l + t))] at total
  have c0 : (#(grid h) : K) ≠ 0 := card_grid_ne_zero h
  unfold classMean
  field_simp
  linear_combination total

omit [NeZero g] in
/-- At a simultaneous site of the known list the two other means are opposite. -/
theorem means_opposite (F : ZMod n → K) {M a b i j l : ZMod n}
    (odd : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F (M - a - x))
    (sum : i + j + l = M - a - b) (pl : ZMod.castHom h (ZMod g) l ≠ 0)
    (sim : ZMod.castHom h (ZMod g) i + ZMod.castHom h (ZMod g) b = 0) :
    classMean h F j + classMean h F l = 0 := by
  set π := ZMod.castHom h (ZMod g) with hπ
  have hd : π (b + i) = 0 := by rw [map_add, add_comm]; exact sim
  have e : ∑ t ∈ grid h, F (l + t) = -∑ t ∈ grid h, F (j + t) := by
    have step : ∀ t ∈ grid h, F (l + t) = -F (j + (-t + (b + i))) := by
      intro t ht
      have ht0 : π t = 0 := (mem_grid h).1 ht
      rw [odd (l + t) (by rw [map_add, ht0, add_zero]; exact pl)]
      congr 2
      linear_combination -sum
    rw [sum_congr rfl step, sum_neg_distrib, sum_grid_neg h (fun t => F (j + (t + (b + i)))),
      sum_grid_shift h (fun t => F (j + t)) hd]
  unfold classMean
  rw [e]
  ring

omit [NeZero g] in
/-- `eq:unknown-mean` with the cyclic value of the known list on the third leg, at every site,
when its exceptional sites are simultaneous ones. -/
theorem unknown_mean_cyclic [CharZero K] (F Q : ZMod n → K) (O : ZMod n → ZMod n → K)
    {M a b : ZMod n} (_hM : ZMod.castHom h (ZMod g) M = 0) (P : ZMod g → K)
    (mean : ∀ i j, ZMod.castHom h (ZMod g) j ≠ 0 → ∑ t ∈ grid h, O i (j + t) = 0)
    (odd : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F (M - a - x))
    (known : ∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧
        ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) b = 0) →
      Q x = P (ZMod.castHom h (ZMod g) x))
    (eqn : ∀ i j l, i + j + l = M - a - b → ZMod.castHom h (ZMod g) j ≠ 0 →
      ZMod.castHom h (ZMod g) l ≠ 0 →
      O i j + (F i * (Q j + Q l) + F j * (Q l + Q i) + F l * (Q i + Q j)) = 0)
    {i j l : ZMod n} (sum : i + j + l = M - a - b) (pj : ZMod.castHom h (ZMod g) j ≠ 0)
    (pl : ZMod.castHom h (ZMod g) l ≠ 0) :
    F i * (P (ZMod.castHom h (ZMod g) j) + P (ZMod.castHom h (ZMod g) l))
      + classMean h F j * (P (ZMod.castHom h (ZMod g) l) + P (ZMod.castHom h (ZMod g) i))
      + classMean h F l * (P (ZMod.castHom h (ZMod g) i) + P (ZMod.castHom h (ZMod g) j))
      = 0 := by
  have E := unknown_mean h F Q O _ P mean (fun x px => known x fun c => px c.1) eqn sum pj pl
  by_cases ex : ZMod.castHom h (ZMod g) i = 0 ∧
      ZMod.castHom h (ZMod g) i + ZMod.castHom h (ZMod g) b = 0
  · have opp := means_opposite h F odd sum pl ex.2
    linear_combination E
      + (P (ZMod.castHom h (ZMod g) i) - Q i) * opp
  · rwa [known i ex] at E

/-- The increments of an odd list of least period `g` do not all vanish on the admissible sites:
the two omitted ones coincide and the sum is zero. -/
theorem exists_increment [CharZero K] {P : ZMod g → K} {b : ZMod g}
    (odd : ∀ y, P y = -P (-b - y)) (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0)
    {s : ZMod g} (s0 : s ≠ 0) : ∃ y, y ≠ 0 ∧ y ≠ -b - s ∧ P y - P (y + s) ≠ 0 := by
  classical
  by_contra none
  push Not at none
  set D : ZMod g → K := fun y => P y - P (y + s) with hD
  have twin : D (-b - s) = D 0 := by
    have e1 := odd (-b - s)
    have e2 := odd (-b)
    rw [show -b - (-b - s) = 0 + s by ring] at e1
    rw [show -b - -b = (0 : ZMod g) by ring] at e2
    simp only [hD]
    rw [show -b - s + s = -b by ring, e1, e2]
    ring
  have total : ∑ y, D y = 0 := by
    simp only [hD, sum_sub_distrib]
    rw [sub_eq_zero]
    exact (Equiv.sum_comp (Equiv.addRight s) P).symm
  have supp : ∀ y ∉ ({0, -b - s} : Finset (ZMod g)), D y = 0 := by
    intro y hy
    simp only [mem_insert, mem_singleton, not_or] at hy
    exact none y hy.1 hy.2
  rw [← sum_subset (subset_univ _) (fun y _ hy => supp y hy)] at total
  have D0 : D 0 = 0 := by
    by_cases e : (0 : ZMod g) = -b - s
    · rwa [← e, insert_eq_of_mem (mem_singleton_self _), sum_singleton] at total
    · rw [sum_pair e, twin, ← two_mul] at total
      exact (mul_eq_zero.1 total).resolve_left two_ne_zero
  have all : ∀ y, D y = 0 := by
    intro y
    by_cases h0 : y = 0
    · rwa [h0]
    by_cases h1 : y = -b - s
    · rwa [h1, twin]
    exact none y h0 h1
  exact s0 (least s fun y => (sub_eq_zero.1 (all y)).symm)

/-- **The step of the unknown list** off `g ∣ i + a`: two lifts at a distance on `g` agree. -/
theorem unknown_step_off [CharZero K] (F Q : ZMod n → K) (O : ZMod n → ZMod n → K)
    {M a b : ZMod n} (hM : ZMod.castHom h (ZMod g) M = 0) (P : ZMod g → K)
    (mean : ∀ i j, ZMod.castHom h (ZMod g) j ≠ 0 → ∑ t ∈ grid h, O i (j + t) = 0)
    (odd : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F (M - a - x))
    (Podd : ∀ y, P y = -P (-ZMod.castHom h (ZMod g) b - y))
    (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0)
    (known : ∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧
        ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) b = 0) →
      Q x = P (ZMod.castHom h (ZMod g) x))
    (eqn : ∀ i j l, i + j + l = M - a - b → ZMod.castHom h (ZMod g) j ≠ 0 →
      ZMod.castHom h (ZMod g) l ≠ 0 →
      O i j + (F i * (Q j + Q l) + F j * (Q l + Q i) + F l * (Q i + Q j)) = 0)
    {i i' : ZMod n} (e : ZMod.castHom h (ZMod g) i = ZMod.castHom h (ZMod g) i')
    (off : ZMod.castHom h (ZMod g) i + ZMod.castHom h (ZMod g) a ≠ 0) : F i = F i' := by
  set π := ZMod.castHom h (ZMod g) with hπ
  obtain ⟨y, y0, y1, incr⟩ := exists_increment Podd least (s := π a + π i)
    (by rwa [add_comm])
  obtain ⟨j, hj⟩ := ZMod.ringHom_surjective π y
  have pj : π j ≠ 0 := hj ▸ y0
  set l := M - a - b - i - j with hl
  set l' := M - a - b - i' - j with hl'
  have pl : π l = -π a - π b - π i - y := by
    rw [hl]
    simp only [map_sub, hM, hj]
    ring
  have pl' : π l' = π l := by
    rw [pl, hl']
    simp only [map_sub, hM, hj, e]
    ring
  have l0 : π l ≠ 0 := by
    intro c
    apply y1
    rw [pl] at c
    linear_combination -c
  have E := unknown_mean_cyclic h F Q O hM P mean odd known eqn (i := i) (j := j) (l := l)
    (by rw [hl]; ring) pj l0
  have E' := unknown_mean_cyclic h F Q O hM P mean odd known eqn (i := i') (j := j) (l := l')
    (by rw [hl']; ring) pj (pl' ▸ l0)
  rw [← hπ] at E E'
  rw [← e, pl', classMean_congr h F (show π l' = π l from pl')] at E'
  have mult : P (π j) + P (π l) = P y - P (y + (π a + π i)) := by
    have := Podd (π l)
    rw [show -π b - π l = y + (π a + π i) by rw [pl]; ring] at this
    rw [this, hj]
    ring
  have z : (F i - F i') * (P (π j) + P (π l)) = 0 := by linear_combination E - E'
  rw [mult] at z
  exact sub_eq_zero.1 ((mul_eq_zero.1 z).resolve_right incr)

/-- **The `g`-step of the unknown list**, on every class except the simultaneous one. -/
theorem unknown_step [CharZero K] (F Q : ZMod n → K) (O : ZMod n → ZMod n → K)
    {M a b : ZMod n} (hM : ZMod.castHom h (ZMod g) M = 0) (P : ZMod g → K)
    (mean : ∀ i j, ZMod.castHom h (ZMod g) j ≠ 0 → ∑ t ∈ grid h, O i (j + t) = 0)
    (odd : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F (M - a - x))
    (Podd : ∀ y, P y = -P (-ZMod.castHom h (ZMod g) b - y))
    (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0)
    (known : ∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧
        ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) b = 0) →
      Q x = P (ZMod.castHom h (ZMod g) x))
    (eqn : ∀ i j l, i + j + l = M - a - b → ZMod.castHom h (ZMod g) j ≠ 0 →
      ZMod.castHom h (ZMod g) l ≠ 0 →
      O i j + (F i * (Q j + Q l) + F j * (Q l + Q i) + F l * (Q i + Q j)) = 0)
    {i i' : ZMod n} (e : ZMod.castHom h (ZMod g) i = ZMod.castHom h (ZMod g) i')
    (ns : ¬(ZMod.castHom h (ZMod g) i = 0 ∧
      ZMod.castHom h (ZMod g) i + ZMod.castHom h (ZMod g) a = 0)) : F i = F i' := by
  by_cases off : ZMod.castHom h (ZMod g) i + ZMod.castHom h (ZMod g) a ≠ 0
  · exact unknown_step_off h F Q O hM P mean odd Podd least known eqn e off
  rw [not_not] at off
  have pi : ZMod.castHom h (ZMod g) i ≠ 0 := fun c => ns ⟨c, off⟩
  rw [odd i pi, odd i' (e ▸ pi), neg_inj]
  refine unknown_step_off h F Q O hM P mean odd Podd least known eqn ?_ ?_
  · simp only [map_sub, e]
  · simp only [map_sub, hM]
    intro c
    exact pi (by linear_combination -c)

/-- The symmetrized cyclic expression of two profiles. -/
def cyc {R : Type*} [CommRing R] (F P : R → K) (x y z : R) : K :=
  F x * (P y + P z) + F y * (P z + P x) + F z * (P x + P y)

/-- **The completed profiles.**  The unknown list is its cyclic profile `Fc` off the simultaneous
class, where `Fc` is zero; `Fc` is odd about `-a`, and `Fc`, `P` satisfy the cyclic equation on
every triple of total `-a - b`, the missing orbit included. -/
theorem unknown_completion [CharZero K] (F Q : ZMod n → K) (O : ZMod n → ZMod n → K)
    {M a b : ZMod n} (hM : ZMod.castHom h (ZMod g) M = 0) (P : ZMod g → K)
    (mean : ∀ i j, ZMod.castHom h (ZMod g) j ≠ 0 → ∑ t ∈ grid h, O i (j + t) = 0)
    (odd : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F (M - a - x))
    (Podd : ∀ y, P y = -P (-ZMod.castHom h (ZMod g) b - y))
    (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0)
    (known : ∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧
        ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) b = 0) →
      Q x = P (ZMod.castHom h (ZMod g) x))
    (eqn : ∀ i j l, i + j + l = M - a - b → ZMod.castHom h (ZMod g) j ≠ 0 →
      ZMod.castHom h (ZMod g) l ≠ 0 →
      O i j + (F i * (Q j + Q l) + F j * (Q l + Q i) + F l * (Q i + Q j)) = 0) :
    ∃ Fc : ZMod g → K,
      (∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧
          ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) a = 0) →
        F x = Fc (ZMod.castHom h (ZMod g) x)) ∧
      (∀ y, Fc y = -Fc (-ZMod.castHom h (ZMod g) a - y)) ∧
      ∀ x y z, x + y + z = -ZMod.castHom h (ZMod g) a - ZMod.castHom h (ZMod g) b →
        cyc Fc P x y z = 0 := by
  classical
  set π := ZMod.castHom h (ZMod g) with hπ
  choose lift hlift using ZMod.ringHom_surjective π
  set Fc : ZMod g → K := fun y => if y = 0 ∧ y + π a = 0 then 0 else F (lift y) with hFc
  have val : ∀ x, ¬(π x = 0 ∧ π x + π a = 0) → F x = Fc (π x) := by
    intro x ns
    rw [hFc]
    simp only [ite_eq_right ns]
    exact unknown_step h F Q O hM P mean odd Podd least known eqn (hlift (π x)).symm ns
  have priv : ∀ x, π x ≠ 0 → F x = Fc (π x) := fun x px => val x fun c => px c.1
  have Fodd : ∀ y, Fc y = -Fc (-π a - y) := by
    have one : ∀ y, y ≠ 0 → Fc y = -Fc (-π a - y) := by
      intro y y0
      obtain ⟨x, rfl⟩ := ZMod.ringHom_surjective π y
      have r : π (M - a - x) = -π a - π x := by simp only [map_sub, hM]; ring
      rw [← priv x y0, ← r, ← val (M - a - x), ← odd x y0]
      rintro ⟨_, c⟩
      rw [r] at c
      exact y0 (by linear_combination -c)
    intro y
    by_cases y0 : y ≠ 0
    · exact one y y0
    rw [not_not] at y0
    subst y0
    by_cases a0 : -π a - 0 ≠ 0
    · rw [one _ a0, sub_sub_cancel, neg_neg]
    rw [not_not, sub_zero, neg_eq_zero] at a0
    simp [hFc, a0]
  have mean_val : ∀ x, π x ≠ 0 → classMean h F x = Fc (π x) := by
    intro x px
    unfold classMean
    rw [sum_congr rfl fun t ht => show F (x + t) = Fc (π x) by
      have a' : π (x + t) = π x := by rw [map_add, (mem_grid h).1 ht, add_zero]
      rw [priv (x + t) (a' ▸ px), a']]
    rw [sum_const, nsmul_eq_mul, inv_mul_cancel_left₀ (card_grid_ne_zero h)]
  have two : ∀ x y z, x + y + z = -π a - π b → y ≠ 0 → z ≠ 0 → cyc Fc P x y z = 0 := by
    intro x y z sum y0 z0
    obtain ⟨i, rfl⟩ := ZMod.ringHom_surjective π x
    obtain ⟨j, rfl⟩ := ZMod.ringHom_surjective π y
    set l := M - a - b - i - j with hl
    have pl : π l = z := by
      rw [hl]
      simp only [map_sub, hM]
      linear_combination -sum
    subst pl
    have E := unknown_mean_cyclic h F Q O hM P mean odd known eqn (i := i) (j := j) (l := l)
      (by rw [hl]; ring) y0 z0
    rw [← hπ, mean_val j y0, mean_val l z0] at E
    have first : F i * (P (π j) + P (π l)) = Fc (π i) * (P (π j) + P (π l)) := by
      by_cases ex : π i = 0 ∧ π i + π a = 0
      · have a0 : π a = 0 := by linear_combination ex.2 - ex.1
        have mult : P (π j) + P (π l) = 0 := by
          have := Podd (π l)
          rw [show -π b - π l = π j by linear_combination -sum + ex.1 + a0] at this
          rw [this]
          ring
        rw [mult, mul_zero, mul_zero]
      · rw [val i ex]
    unfold cyc
    linear_combination E - first
  have rot : ∀ x y z, cyc Fc P x y z = cyc Fc P y z x := fun x y z => by
    unfold cyc
    ring
  have off : ∀ x y z, x + y + z = -π a - π b →
      ¬((x = 0 ∧ y = 0) ∨ (y = 0 ∧ z = 0) ∨ (z = 0 ∧ x = 0)) → cyc Fc P x y z = 0 := by
    intro x y z sum n2
    by_cases x0 : x = 0
    · exact two x y z sum (fun c => n2 (Or.inl ⟨x0, c⟩)) (fun c => n2 (Or.inr (Or.inr ⟨c, x0⟩)))
    by_cases y0 : y = 0
    · rw [rot]
      exact two y z x (by rw [← sum]; ring) (fun c => n2 (Or.inr (Or.inl ⟨y0, c⟩))) x0
    rw [rot, rot]
    exact two z x y (by rw [← sum]; ring) x0 y0
  have sumzero : ∀ (f : ZMod g → K) (c : ZMod g), (∀ y, f y = -f (c - y)) → ∑ y, f y = 0 := by
    intro f c o
    have e : ∑ y, f y = -∑ y, f y := by
      conv_lhs => rw [sum_congr rfl fun y _ => o y]
      rw [sum_neg_distrib, neg_inj]
      exact Equiv.sum_comp (Equiv.subLeft c) f
    have : (2 : K) * ∑ y, f y = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have missing : cyc Fc P 0 0 (-π a - π b) = 0 :=
    Changes.missing_orbit Fc P (sumzero Fc _ Fodd) (sumzero P _ Podd) _ off
  refine ⟨Fc, val, Fodd, fun x y z sum => ?_⟩
  by_cases n2 : (x = 0 ∧ y = 0) ∨ (y = 0 ∧ z = 0) ∨ (z = 0 ∧ x = 0)
  · rcases n2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [zero_add, zero_add] at sum
      rw [sum]
      exact missing
    · rw [add_zero, add_zero] at sum
      rw [rot, sum]
      exact missing
    · rw [zero_add, add_zero] at sum
      rw [rot, rot, sum]
      exact missing
  · exact off x y z sum n2

omit [NeZero n] [NeZero g] in
/-- **`eq:mixed-excess`.**  `D` is the current coefficient of age `a₂` on a grid leg, supported on
the sites whose pair has a grid leg; the known list has age `a₁` and profile `P`.  On two private
partners the current contribution is the increment of `P`: a private mixed leg meets two opposite
levels. -/
theorem mixed_excess (D Q : ZMod n → K) {M a₁ a₂ : ZMod n} (P : ZMod g → K)
    (hM : ZMod.castHom h (ZMod g) M = 0)
    (Podd : ∀ y, P y = -P (-ZMod.castHom h (ZMod g) a₁ - y))
    (supp : ∀ x, D x ≠ 0 →
      ZMod.castHom h (ZMod g) x = 0 ∨ ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) a₂ = 0)
    (known : ∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧
        ZMod.castHom h (ZMod g) x + ZMod.castHom h (ZMod g) a₁ = 0) →
      Q x = P (ZMod.castHom h (ZMod g) x))
    {i j l : ZMod n} (sum : i + j + l = M - a₁ - a₂) (pi : ZMod.castHom h (ZMod g) i = 0)
    (pj : ZMod.castHom h (ZMod g) j ≠ 0) (pl : ZMod.castHom h (ZMod g) l ≠ 0) :
    D i * (Q j + Q l) + D j * (Q l + Q i) + D l * (Q i + Q j)
      = D i * (P (ZMod.castHom h (ZMod g) j)
          - P (ZMod.castHom h (ZMod g) j + ZMod.castHom h (ZMod g) a₂)) := by
  set π := ZMod.castHom h (ZMod g) with hπ
  have s : π j + π l = -π a₁ - π a₂ := by
    have := congrArg π sum
    simp only [map_add, map_sub, hM, pi] at this
    linear_combination this
  have flip : ∀ y y' : ZMod g, y + y' = -π a₁ → P y + P y' = 0 := by
    intro y y' e
    have := Podd y
    rw [show -π a₁ - y = y' by linear_combination -e] at this
    rw [this]
    ring
  have mixed : ∀ x y : ZMod n, π x ≠ 0 → π y ≠ 0 → π x + π y = -π a₁ - π a₂ →
      D x * (Q y + Q i) = 0 := by
    intro x y px py sxy
    by_cases h0 : D x = 0
    · rw [h0, zero_mul]
    have rx : π x + π a₂ = 0 := (supp x h0).resolve_left px
    have ry : π y = -π a₁ := by linear_combination sxy - rx
    have a0 : π a₁ ≠ 0 := fun c => py (by rw [ry, c, neg_zero])
    rw [known y (fun c => py c.1), known i (fun c => a0 (by linear_combination c.2 - c.1)),
      flip _ _ (by rw [ry, pi, add_zero]), mul_zero]
  have h1 := mixed j l pj pl s
  have h2 : D l * (Q i + Q j) = 0 := by
    rw [add_comm (Q i)]
    exact mixed l j pl pj (by rw [add_comm]; exact s)
  rw [h1, h2, add_zero, add_zero, known j (fun c => pj c.1), known l (fun c => pl c.1)]
  congr 1
  have := Podd (π l)
  rw [show -π a₁ - π l = π j + π a₂ by linear_combination -s] at this
  rw [this, sub_eq_add_neg]

end SkewExistenceAyb.ChangeWords
