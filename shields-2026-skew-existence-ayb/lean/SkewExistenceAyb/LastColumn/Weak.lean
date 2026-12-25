/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Flags
import SkewExistenceAyb.Boundary.SortedTerm
import SkewExistenceAyb.Boundary.Items

/-!
# Weak masks, stops and weak inverses

A weak mask on `[0, n]`: inputs `S` and prohibited outputs `P` of equal number, every initial
segment having at least as many inputs as tests (`subsec:proper`).  Its square of the heat is
invertible; the padded inverse is the weak inverse.  A stop is a position where inputs and tests
balance; at a stop the weak inverse is block lower triangular, so the inverse of the mask cut at
the stop is the cut of the inverse.
-/

namespace SkewExistenceAyb.LastColumn

open Finset Matrix SkewGluing

variable {n : ℕ}

/-- A weak mask: inputs `S`, tests `P`. -/
structure WeakMask (n : ℕ) where
  /-- The inputs. -/
  S : Finset (Fin (n + 1))
  /-- The prohibited outputs. -/
  P : Finset (Fin (n + 1))
  /-- As many inputs as tests in all. -/
  card_eq : S.card = P.card
  /-- Every initial segment has at least as many inputs as tests. -/
  weak : ∀ k, (P.filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card

namespace WeakMask

variable (W : WeakMask n)

/-- A stop: inputs and tests balance through `k`. -/
def IsStop (k : Fin (n + 1)) : Prop := (W.S.filter (· ≤ k)).card = (W.P.filter (· ≤ k)).card

instance (k : Fin (n + 1)) : Decidable (W.IsStop k) := by unfold IsStop; infer_instance

theorem isStop_last : W.IsStop (Fin.last n) := by
  unfold IsStop
  rw [filter_true_of_mem fun x _ => Fin.le_last x, filter_true_of_mem fun x _ => Fin.le_last x,
    W.card_eq]

/-- The mask cut at a stop. -/
def cut (k : Fin (n + 1)) (hk : W.IsStop k) : WeakMask n where
  S := W.S.filter (· ≤ k)
  P := W.P.filter (· ≤ k)
  card_eq := hk
  weak j := by
    have e : ∀ s : Finset (Fin (n + 1)), (s.filter (· ≤ k)).filter (· ≤ j)
        = s.filter (· ≤ min j k) := by
      intro s
      rw [filter_filter]
      exact filter_congr fun x _ => by rw [le_min_iff, and_comm]
    rw [e, e]
    exact W.weak _

/-- The first stop from `w` on: the end of the last whole touched by `w`. -/
def stopFrom (w : Fin (n + 1)) : Fin (n + 1) :=
  (univ.filter fun k => w ≤ k ∧ W.IsStop k).min'
    ⟨Fin.last n, mem_filter.2 ⟨mem_univ _, Fin.le_last w, W.isStop_last⟩⟩

theorem stopFrom_spec (w : Fin (n + 1)) : w ≤ W.stopFrom w ∧ W.IsStop (W.stopFrom w) := by
  have h : W.stopFrom w ∈ univ.filter fun k => w ≤ k ∧ W.IsStop k := min'_mem _ _
  exact (mem_filter.1 h).2

/-! ### The weak square -/

private noncomputable def heatMatrix (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) HField :=
  Matrix.of fun p s => algebraMap Lambda HField (hh ((p.val : ℤ) - s.val))

/-- The heat matrix of `[0, n]`. -/
noncomputable def heatSquare (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) HField := heatMatrix n

theorem heatSquare_apply (p s : Fin (n + 1)) :
    heatSquare n p s = algebraMap Lambda HField (hh ((p.val : ℤ) - s.val)) := rfl

theorem heatSquare_lower (p s : Fin (n + 1)) (h : p < s) : heatSquare n p s = 0 := by
  rw [heatSquare_apply, hh_of_neg (by have : p.val < s.val := h; omega), map_zero]

/-- The inputs in increasing order. -/
def input : Fin W.P.card → Fin (n + 1) := fun i => W.S.orderEmbOfFin W.card_eq i

/-- The tests in increasing order. -/
def test : Fin W.P.card → Fin (n + 1) := fun i => W.P.orderEmbOfFin rfl i

/-- The `i`-th input does not come after the `i`-th test. -/
theorem input_le_test (i : Fin W.P.card) : W.input i ≤ W.test i := by
  by_contra h
  rw [not_le] at h
  have h1 : (W.S.filter (· ≤ W.test i)).card ≤ i.val := by
    have sub : W.S.filter (· ≤ W.test i) ⊆ (Finset.Iio i).image W.input := by
      intro x hx
      obtain ⟨hxS, hx⟩ := mem_filter.1 hx
      have : x ∈ Set.range (W.S.orderEmbOfFin W.card_eq) := by
        rw [range_orderEmbOfFin]
        exact hxS
      obtain ⟨j, rfl⟩ := this
      refine mem_image.2 ⟨j, mem_Iio.2 ?_, rfl⟩
      by_contra hji
      exact absurd (lt_of_lt_of_le h
        ((W.S.orderEmbOfFin W.card_eq).monotone (not_lt.1 hji))) (not_lt.2 hx)
    refine (card_le_card sub).trans (card_image_le.trans ?_)
    simp
  have h2 : i.val + 1 ≤ (W.P.filter (· ≤ W.test i)).card := by
    have sub : (Finset.Iic i).image W.test ⊆ W.P.filter (· ≤ W.test i) := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact mem_filter.2 ⟨W.P.orderEmbOfFin_mem rfl j,
        (W.P.orderEmbOfFin rfl).monotone (mem_Iic.1 hj)⟩
    have inj : Function.Injective W.test := (W.P.orderEmbOfFin rfl).injective
    have := card_le_card sub
    rwa [card_image_of_injective _ inj, Fin.card_Iic] at this
  have := W.weak (W.test i)
  omega

/-- **The weak square is invertible**: its sorted term has coefficient one. -/
theorem det_square_ne_zero :
    ((heatSquare n).submatrix W.test W.input).det ≠ 0 := by
  have e : (heatSquare n).submatrix W.test W.input
      = (Matrix.of fun i j : Fin W.P.card =>
          hh (((W.test i).val : ℤ) - (W.input j).val)).map (algebraMap Lambda HField) := rfl
  rw [e, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Ne,
    map_eq_zero_iff _ (IsFractionRing.injective Lambda HField)]
  have inS : StrictMono fun i => (W.input i).val := fun a b h =>
    (W.S.orderEmbOfFin W.card_eq).strictMono h
  have inP : StrictMono fun i => (W.test i).val := fun a b h =>
    (W.P.orderEmbOfFin rfl).strictMono h
  exact jtDet_ne_zero inP inS fun i => W.input_le_test i

/-- **The weak inverse**, padded with zeros. -/
noncomputable def inverse : Matrix (Fin (n + 1)) (Fin (n + 1)) HField :=
  Matrix.of fun x y => ∑ i : Fin W.P.card, ∑ j : Fin W.P.card,
    if W.input i = x ∧ W.test j = y then
      ((heatSquare n).submatrix W.test W.input)⁻¹ i j else 0

private theorem input_injective : Function.Injective W.input :=
  (W.S.orderEmbOfFin W.card_eq).injective

private theorem test_injective : Function.Injective W.test := (W.P.orderEmbOfFin rfl).injective

private theorem image_input : univ.image W.input = W.S := image_orderEmbOfFin_univ _ _

private theorem image_test : univ.image W.test = W.P := image_orderEmbOfFin_univ _ _

private theorem inverse_apply (i j : Fin W.P.card) :
    W.inverse (W.input i) (W.test j) = ((heatSquare n).submatrix W.test W.input)⁻¹ i j := by
  rw [inverse, of_apply, sum_eq_single i, sum_eq_single j]
  · rw [ite_eq_left ⟨rfl, rfl⟩]
  · exact fun b _ hb => ite_eq_right fun h => hb (W.test_injective h.2)
  · exact fun h => absurd (mem_univ _) h
  · exact fun a _ ha => sum_eq_zero fun b _ => ite_eq_right fun h => ha (W.input_injective h.1)
  · exact fun h => absurd (mem_univ _) h

theorem isPaddedInverse : IsPaddedInverse (heatSquare n) W.S W.P W.inverse := by
  set M := (heatSquare n).submatrix W.test W.input with hM
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.2 W.det_square_ne_zero
  have support : ∀ x y, W.inverse x y ≠ 0 → x ∈ W.S ∧ y ∈ W.P := by
    intro x y h
    rw [inverse, of_apply] at h
    obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hi
    split_ifs at hj with c
    · exact ⟨c.1 ▸ W.S.orderEmbOfFin_mem W.card_eq i, c.2 ▸ W.P.orderEmbOfFin_mem rfl j⟩
    · exact absurd rfl hj
  refine ⟨support, fun x hx x' hx' => ?_, fun y hy y' hy' => ?_⟩
  · rw [← image_input W] at hx hx'
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    obtain ⟨i', -, rfl⟩ := mem_image.1 hx'
    have e : (W.inverse * heatSquare n) (W.input i) (W.input i') = (M⁻¹ * M) i i' := by
      rw [mul_apply, mul_apply, ← sum_subset (subset_univ (univ.image W.test)) fun y _ hy => by
        rw [show W.inverse (W.input i) y = 0 from by_contra fun c =>
          hy ((image_test W).symm ▸ (support _ _ c).2), zero_mul],
        sum_image W.test_injective.injOn]
      exact sum_congr rfl fun j _ => by rw [inverse_apply]; rfl
    rw [e, nonsing_inv_mul _ hdet, one_apply]
    simp only [W.input_injective.eq_iff]
  · rw [← image_test W] at hy hy'
    obtain ⟨j, -, rfl⟩ := mem_image.1 hy
    obtain ⟨j', -, rfl⟩ := mem_image.1 hy'
    have e : (heatSquare n * W.inverse) (W.test j) (W.test j') = (M * M⁻¹) j j' := by
      rw [mul_apply, mul_apply, ← sum_subset (subset_univ (univ.image W.input)) fun x _ hx => by
        rw [show W.inverse x (W.test j') = 0 from by_contra fun c =>
          hx ((image_input W).symm ▸ (support _ _ c).1), mul_zero],
        sum_image W.input_injective.injOn]
      exact sum_congr rfl fun i _ => by rw [inverse_apply]; rfl
    rw [e, mul_nonsing_inv _ hdet, one_apply]
    simp only [W.test_injective.eq_iff]

/-- A padded inverse of a weak mask is its weak inverse. -/
theorem eq_inverse {L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    (hL : IsPaddedInverse (heatSquare n) W.S W.P L) : L = W.inverse := by
  have hW := W.isPaddedInverse
  have e1 : L * heatSquare n * W.inverse = W.inverse := by
    ext x y
    rw [mul_apply]
    by_cases hy : y ∈ W.P
    swap
    · rw [show W.inverse x y = 0 from by_contra fun c => hy (hW.support _ _ c).2]
      exact sum_eq_zero fun z _ => by
        rw [show W.inverse z y = 0 from by_contra fun c => hy (hW.support _ _ c).2, mul_zero]
    by_cases hx : x ∈ W.S
    swap
    · rw [show W.inverse x y = 0 from by_contra fun c => hx (hW.support _ _ c).1]
      refine sum_eq_zero fun z _ => ?_
      rw [show (L * heatSquare n) x z = 0 from by
        rw [mul_apply]
        exact sum_eq_zero fun p _ => by
          rw [show L x p = 0 from by_contra fun c => hx (hL.support _ _ c).1, zero_mul],
        zero_mul]
    rw [sum_eq_single x]
    · rw [hL.left x hx x hx, ite_eq_left rfl, one_mul]
    · intro z _ hz
      by_cases hzS : z ∈ W.S
      · rw [hL.left x hx z hzS, ite_eq_right hz.symm, zero_mul]
      · rw [show W.inverse z y = 0 from by_contra fun c => hzS (hW.support _ _ c).1, mul_zero]
    · exact fun h => absurd (mem_univ _) h
  have e2 : L * (heatSquare n * W.inverse) = L := by
    ext x y
    rw [mul_apply]
    by_cases hy : y ∈ W.P
    swap
    · rw [show L x y = 0 from by_contra fun c => hy (hL.support _ _ c).2]
      refine sum_eq_zero fun p _ => ?_
      rw [show (heatSquare n * W.inverse) p y = 0 from by
        rw [mul_apply]
        exact sum_eq_zero fun z _ => by
          rw [show W.inverse z y = 0 from by_contra fun c => hy (hW.support _ _ c).2, mul_zero],
        mul_zero]
    rw [sum_eq_single y]
    · rw [hW.right y hy y hy, ite_eq_left rfl, mul_one]
    · intro p _ hp
      by_cases hpP : p ∈ W.P
      · rw [hW.right p hpP y hy, ite_eq_right hp, mul_zero]
      · rw [show L x p = 0 from by_contra fun c => hpP (hL.support _ _ c).2, zero_mul]
    · exact fun h => absurd (mem_univ _) h
  rw [← e2, ← Matrix.mul_assoc, e1]

/-- **Stops.**  The weak inverse of the mask cut at a stop is the cut of the weak inverse. -/
theorem inverse_cut (k : Fin (n + 1)) (hk : W.IsStop k) (x y : Fin (n + 1)) (hx : x ≤ k)
    (hy : y ≤ k) : (W.cut k hk).inverse x y = W.inverse x y := by
  have hW := W.isPaddedInverse
  have hC := (W.cut k hk).isPaddedInverse
  set C := (W.cut k hk).inverse with hCdef
  have memS : ∀ z, z ∈ (W.cut k hk).S ↔ z ∈ W.S ∧ z ≤ k := fun z => mem_filter
  have memP : ∀ z, z ∈ (W.cut k hk).P ↔ z ∈ W.P ∧ z ≤ k := fun z => mem_filter
  by_cases hxS : x ∈ W.S
  swap
  · rw [show C x y = 0 from by_contra fun c => hxS ((memS _).1 (hC.support _ _ c).1).1,
      show W.inverse x y = 0 from by_contra fun c => hxS (hW.support _ _ c).1]
  by_cases hyP : y ∈ W.P
  swap
  · rw [show C x y = 0 from by_contra fun c => hyP ((memP _).1 (hC.support _ _ c).2).1,
      show W.inverse x y = 0 from by_contra fun c => hyP (hW.support _ _ c).2]
  have hxC : x ∈ (W.cut k hk).S := (memS x).2 ⟨hxS, hx⟩
  have hyC : y ∈ (W.cut k hk).P := (memP y).2 ⟨hyP, hy⟩
  -- multiply the right identity of `W` at the column `y` by the cut inverse on the left
  have key : ∀ p ∈ (W.cut k hk).P,
      ∑ z ∈ (W.cut k hk).S, heatSquare n p z * W.inverse z y = if p = y then 1 else 0 := by
    intro p hp
    obtain ⟨hpP, hpk⟩ := (memP p).1 hp
    have h := hW.right p hpP y hyP
    rw [mul_apply, ← sum_subset (subset_univ (W.cut k hk).S)] at h
    · exact h
    intro z _ hz
    by_cases hzS : z ∈ W.S
    · have : k < z := not_le.1 fun h => hz ((memS z).2 ⟨hzS, h⟩)
      rw [heatSquare_lower p z (lt_of_le_of_lt hpk this), zero_mul]
    · rw [show W.inverse z y = 0 from by_contra fun c => hzS (hW.support _ _ c).1, mul_zero]
  have h1 : ∑ p ∈ (W.cut k hk).P, C x p * ∑ z ∈ (W.cut k hk).S, heatSquare n p z * W.inverse z y
      = C x y := by
    rw [sum_congr rfl fun p hp => by rw [key p hp]]
    simp [hyC]
  have h2 : ∑ p ∈ (W.cut k hk).P, C x p * ∑ z ∈ (W.cut k hk).S, heatSquare n p z * W.inverse z y
      = W.inverse x y := by
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    have : ∀ z ∈ (W.cut k hk).S, ∑ p ∈ (W.cut k hk).P, C x p * heatSquare n p z * W.inverse z y
        = if x = z then W.inverse z y else 0 := by
      intro z hz
      have h := hC.left x hxC z hz
      rw [mul_apply, ← sum_subset (subset_univ (W.cut k hk).P) fun p _ hp => by
        rw [show C x p = 0 from by_contra fun c => hp (hC.support _ _ c).2, zero_mul]] at h
      rw [← sum_mul, h, ite_mul, one_mul, zero_mul]
    rw [sum_congr rfl this]
    simp [hxC]
  exact h1.symm.trans h2

/-! ### A check on a small instance -/

/-- Inputs `0, 1`, tests `1, 2` on `[0, 2]`: one whole, with no stop before the end. -/
def small : WeakMask 2 where
  S := {0, 1}
  P := {1, 2}
  card_eq := rfl
  weak := by decide

example : ¬small.IsStop 0 ∧ ¬small.IsStop 1 ∧ small.IsStop 2 ∧ small.stopFrom 0 = 2 := by
  decide

/-- Two wholes `(0 | 1)` and `(2 | 3)`: a stop at `1`. -/
def smallTwo : WeakMask 3 where
  S := {0, 2}
  P := {1, 3}
  card_eq := rfl
  weak := by decide

example : ¬smallTwo.IsStop 0 ∧ smallTwo.IsStop 1 ∧ smallTwo.stopFrom 0 = 1 := by decide

end WeakMask

/-! ### The masks on `[0, c]` (`subsec:deficient`)

A position in `S` carries the label `Y`, a position outside `P` carries the label `X`. -/

/-- An initial mask `U`: both labels at zero, and the square omitting the head input is weak. -/
structure InitialMask (c : ℕ) where
  /-- The inputs. -/
  S : Finset (Fin (c + 1))
  /-- The tests. -/
  P : Finset (Fin (c + 1))
  head_input : (0 : Fin (c + 1)) ∈ S
  head_test : (0 : Fin (c + 1)) ∉ P
  card_eq : (S.erase 0).card = P.card
  weak : ∀ k, (P.filter (· ≤ k)).card ≤ ((S.erase 0).filter (· ≤ k)).card

/-- A terminal mask `L`: both labels absent at `c`, and the square omitting the last test is
weak. -/
structure TerminalMask (c : ℕ) where
  /-- The inputs. -/
  S : Finset (Fin (c + 1))
  /-- The tests. -/
  P : Finset (Fin (c + 1))
  last_test : Fin.last c ∈ P
  last_input : Fin.last c ∉ S
  card_eq : S.card = (P.erase (Fin.last c)).card
  weak : ∀ k, ((P.erase (Fin.last c)).filter (· ≤ k)).card ≤ (S.filter (· ≤ k)).card

/-- The invertible square of an initial mask. -/
def InitialMask.square {c : ℕ} (U : InitialMask c) : WeakMask c :=
  ⟨U.S.erase 0, U.P, U.card_eq, U.weak⟩

/-- The invertible square of a terminal mask. -/
def TerminalMask.square {c : ℕ} (L : TerminalMask c) : WeakMask c :=
  ⟨L.S, L.P.erase (Fin.last c), L.card_eq, L.weak⟩

/-- Excess one. -/
theorem InitialMask.excess {c : ℕ} (U : InitialMask c) : U.S.card = U.P.card + 1 := by
  rw [← U.card_eq, card_erase_add_one U.head_input]

/-- Deficiency one. -/
theorem TerminalMask.deficiency {c : ℕ} (L : TerminalMask c) : L.P.card = L.S.card + 1 := by
  rw [L.card_eq, card_erase_add_one L.last_test]

/-- The smallest instances. -/
example : InitialMask 1 := ⟨{0, 1}, {1}, by decide, by decide, rfl, by decide⟩

example : TerminalMask 1 := ⟨{0}, {0, 1}, by decide, by decide, rfl, by decide⟩

end SkewExistenceAyb.LastColumn
