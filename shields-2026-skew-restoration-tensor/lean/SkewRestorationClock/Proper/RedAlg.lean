/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Proper/RedAlg.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.SignedStep1
import Mathlib.RepresentationTheory.Maschke

/-!
# Convolution on the `q`-cycle

Abstract algebra for the means of the induction of `lem:red-supply`: lists on `ℤ/q` with the
convolution product `cv`, identified with the group algebra `K[ℤ/q]` (`lst_mul`).  In characteristic
zero this algebra is reduced (Maschke), so `cv f f = 0` forces `f = 0` (`cv_self_eq_zero`): this is the
statement that Fourier supports are determined by convolution orthogonality.

`sum_ysym_plane`: for lists of total sum zero, the sum of the symmetrized product `𝒴(f, g)` over the
residue plane `i + j = u` is `2 (f ⋆ g)(u)`.

Sorry-free.
-/

namespace SkewRestorationClock.Proper

open AddMonoidAlgebra

variable {K : Type*} [Field K] {q : ℕ} [NeZero q]

/-- The convolution of two lists on `ℤ/q`. -/
def cv (f g : ZMod q → K) (u : ZMod q) : K := ∑ i, f i * g (u - i)

/-- A list on `ℤ/q` as an element of the group algebra. -/
noncomputable def lst (f : ZMod q → K) : AddMonoidAlgebra K (ZMod q) :=
  AddMonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm f)

theorem coeff_lst (f : ZMod q → K) (r : ZMod q) : (lst f).coeff r = f r := rfl

theorem lst_inj {f g : ZMod q → K} (h : lst f = lst g) : f = g := by
  funext r
  rw [← coeff_lst f r, ← coeff_lst g r, h]

theorem lst_mul (f g : ZMod q → K) : lst f * lst g = lst (cv f g) := by
  classical
  apply AddMonoidAlgebra.coeff_inj.1
  ext u
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  have h1 : ∀ h : ZMod q, (lst g).coeff (-h + u) = g (u - h) := fun h => by
    rw [neg_add_eq_sub]; rfl
  simp only [coeff_lst, h1]
  rfl

theorem lst_zero : lst (0 : ZMod q → K) = 0 := by
  apply AddMonoidAlgebra.coeff_inj.1
  ext r
  rfl

theorem cv_comm (f g : ZMod q → K) : cv f g = cv g f := by
  apply lst_inj
  rw [← lst_mul, ← lst_mul, mul_comm]

theorem sum_sub_left (f : ZMod q → K) (u : ZMod q) : ∑ i, f (u - i) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.subLeft u) _ _ (fun _ => rfl)

/-- The symmetrized product `𝒴(f, g)` at three arguments. -/
def ysymG (f g : ZMod q → K) (i j l : ZMod q) : K :=
  f i * (g j + g l) + f j * (g i + g l) + f l * (g i + g j)

/-- **The sum of `𝒴(f, g)` over the residue plane `i + j = u` is `2 (f ⋆ g)(u)`** for lists of
total sum zero (the third argument `l` is fixed). -/
theorem sum_ysym_plane (f g : ZMod q → K) (hf : ∑ i, f i = 0) (hg : ∑ i, g i = 0)
    (u l : ZMod q) : ∑ i, ysymG f g i (u - i) l = 2 * cv f g u := by
  have e : ∀ i, ysymG f g i (u - i) l =
      f i * g (u - i) + f i * g l + f (u - i) * g i + f (u - i) * g l + f l * g i +
        f l * g (u - i) := by
    intro i; unfold ysymG; ring
  simp only [e, Finset.sum_add_distrib]
  have h1 : ∑ i, f i * g (u - i) = cv f g u := rfl
  have h2 : ∑ i, f i * g l = 0 := by rw [← Finset.sum_mul, hf, zero_mul]
  have h3 : ∑ i, f (u - i) * g i = cv f g u := by
    rw [cv_comm f g]
    unfold cv
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h4 : ∑ i, f (u - i) * g l = 0 := by
    rw [← Finset.sum_mul, sum_sub_left, hf, zero_mul]
  have h5 : ∑ i, f l * g i = 0 := by rw [← Finset.mul_sum, hg, mul_zero]
  have h6 : ∑ i, f l * g (u - i) = 0 := by
    rw [← Finset.mul_sum, sum_sub_left, hg, mul_zero]
  rw [h1, h2, h3, h4, h5, h6]
  ring

section Reduced

variable [CharZero K]

theorem cv_self_eq_zero (f : ZMod q → K) (h : cv f f = 0) : f = 0 := by
  have hq : NeZero (Nat.card (ZMod q) : K) := ⟨by
    rw [Nat.card_zmod]; exact Nat.cast_ne_zero.2 (NeZero.ne q)⟩
  have h1 : lst f * lst f = 0 := by rw [lst_mul, h, lst_zero]
  have h2 : lst f = 0 := by
    have : IsReduced (AddMonoidAlgebra K (ZMod q)) := inferInstance
    exact IsReduced.eq_zero _ ⟨2, by rw [sq, h1]⟩
  exact lst_inj (h2.trans lst_zero.symm)

/-- `a * b * b = 0 → a * b = 0` for convolutions: the algebra is reduced. -/
theorem cv_cancel (a b : ZMod q → K) (h : cv (cv a b) b = 0) : cv a b = 0 := by
  have hq : NeZero (Nat.card (ZMod q) : K) := ⟨by
    rw [Nat.card_zmod]; exact Nat.cast_ne_zero.2 (NeZero.ne q)⟩
  have h0 : lst (cv a b) = lst a * lst b := (lst_mul a b).symm
  have h1 : (lst a * lst b) * lst b = 0 := by
    rw [← h0, lst_mul, h, lst_zero]
  have h2 : lst a * lst b = 0 := by
    have : IsReduced (AddMonoidAlgebra K (ZMod q)) := inferInstance
    refine IsReduced.eq_zero _ ⟨2, ?_⟩
    calc (lst a * lst b) ^ 2 = lst a * ((lst a * lst b) * lst b) := by ring
      _ = 0 := by rw [h1, mul_zero]
  exact lst_inj (h0.trans (h2.trans lst_zero.symm))

end Reduced

end SkewRestorationClock.Proper
