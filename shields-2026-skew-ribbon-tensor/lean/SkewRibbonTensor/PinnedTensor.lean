/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.PinnedEntry

/-! Mixed derivative and leading diagonal of the pinned tensor (`lem:mixed`, `prop:diagonal`). -/

open scoped Matrix

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial Matrix

/-! ### Orientation masks, shifts, and second-order dual numbers -/

/-- Diagonal mask `diag(c_{i + d ℓ})` of column `i` in cut set `S` over `GridRing`. -/
noncomputable def colMask (d m : ℕ) (S : Finset ℕ) (i : ℕ) : Fin m → GridRing :=
  fun ℓ => if i + d * ℓ.val ∈ S then 1 else 0

/-- First comparison `(S₁, S₂)` for triple `(u, v, r)` oriented so `C_v = 1`. -/
def orientFirst (N d v : ℕ) (γ : ZMod d → ℤ) (F G' : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if γ (v : ZMod d) = 1 then (F, G') else (revCuts N G', revCuts N F)

/-- Second comparison `(S̄₁, S̄₂)` for triple `(u, v, r)` oriented so `C̄_v = 0`. -/
def orientSecond (N d v : ℕ) (γ : ZMod d → ℤ) (F G' : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if γ (v : ZMod d) = 1 then (revCuts N G', revCuts N F) else (F, G')

/-- Shift by `t^j` in `Trunc m A`. -/
def tShift {m : ℕ} {A : Type*} [CommRing A] (j : ℕ) (f : Trunc m A) : Trunc m A :=
  fun ℓ => if h : j ≤ ℓ.val then f ⟨ℓ.val - j, by omega⟩ else 0

private theorem tMul_left_comm {m : ℕ} {A : Type*} [CommRing A] (f g h : Trunc m A) :
    tMul f (tMul g h) = tMul g (tMul f h) := by
  rw [← tMul_assoc, tMul_comm f g, tMul_assoc]

private theorem tMul_zero {m : ℕ} {A : Type*} [CommRing A] (f : Trunc m A) :
    tMul f 0 = 0 := by
  funext i
  simp [tMul]

private theorem zero_tMul {m : ℕ} {A : Type*} [CommRing A] (f : Trunc m A) :
    tMul 0 f = 0 := (tMul_comm _ _).trans (tMul_zero f)

private theorem tShift_eq_tMul {m : ℕ} {A : Type*} [CommRing A] (j : ℕ) (f : Trunc m A) :
    tShift j f = tMul (tShift j (tOne : Trunc m A)) f := by
  funext ℓ
  simp only [tShift, tMul, tOne]
  by_cases hjℓ : j ≤ ℓ.val
  · rw [dite_eq_left hjℓ]
    symm
    refine (Finset.sum_eq_single (⟨ℓ.val - j, by omega⟩ : Fin m) ?_ ?_).trans ?_
    · intro a _ ha
      by_cases haℓ : a.val ≤ ℓ.val
      · rw [dite_eq_left haℓ]
        by_cases hj : j ≤ ℓ.val - a.val
        · rw [dite_eq_left hj, ite_eq_right (fun h => ha (Fin.ext (by dsimp only; omega))),
            zero_mul]
        · rw [dite_eq_right hj, zero_mul]
      · rw [dite_eq_right haℓ]
    · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dite_eq_left (by dsimp only; omega), dite_eq_left (by dsimp only; omega),
        ite_eq_left (by dsimp only; omega), one_mul]
  · rw [dite_eq_right hjℓ]
    symm
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases haℓ : a.val ≤ ℓ.val
    · rw [dite_eq_left haℓ, dite_eq_right (by omega), zero_mul]
    · rw [dite_eq_right haℓ]

private theorem tMul_tShift {m : ℕ} {A : Type*} [CommRing A] (j : ℕ) (g f : Trunc m A) :
    tMul g (tShift j f) = tShift j (tMul g f) := by
  rw [tShift_eq_tMul, ← tMul_assoc, tMul_comm g (tShift j tOne), tMul_assoc, ← tShift_eq_tMul]

private theorem tShift_tMul {m : ℕ} {A : Type*} [CommRing A] (j : ℕ) (f g : Trunc m A) :
    tMul (tShift j f) g = tShift j (tMul f g) := by
  rw [tMul_comm, tMul_tShift, tMul_comm]

private theorem tShift_add {m : ℕ} {A : Type*} [CommRing A] (j : ℕ) (f g : Trunc m A) :
    tShift j (f + g) = tShift j f + tShift j g := by
  rw [tShift_eq_tMul j (f + g), tMul_add, ← tShift_eq_tMul, ← tShift_eq_tMul]

/-- Second-order dual numbers `A[ε, δ] / (ε², δ²)` tracking mixed partial derivatives. -/
@[ext]
structure Dual2 (A : Type*) where
  /-- Constant coefficient. -/
  c0 : A
  /-- Coefficient of `ε`. -/
  c1 : A
  /-- Coefficient of `δ`. -/
  c2 : A
  /-- Coefficient of `εδ`. -/
  c12 : A

section Dual2Ring

variable {A : Type*} [CommRing A]

instance : Zero (Dual2 A) := ⟨⟨0, 0, 0, 0⟩⟩
instance : One (Dual2 A) := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add (Dual2 A) :=
  ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1, x.c2 + y.c2, x.c12 + y.c12⟩⟩
instance : Neg (Dual2 A) := ⟨fun x => ⟨-x.c0, -x.c1, -x.c2, -x.c12⟩⟩
instance : Sub (Dual2 A) :=
  ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1, x.c2 - y.c2, x.c12 - y.c12⟩⟩
instance : Mul (Dual2 A) :=
  ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0, x.c0 * y.c2 + x.c2 * y.c0,
    x.c0 * y.c12 + x.c1 * y.c2 + x.c2 * y.c1 + x.c12 * y.c0⟩⟩

@[simp] theorem dual2_zero_c0 : (0 : Dual2 A).c0 = 0 := rfl
@[simp] theorem dual2_zero_c1 : (0 : Dual2 A).c1 = 0 := rfl
@[simp] theorem dual2_zero_c2 : (0 : Dual2 A).c2 = 0 := rfl
@[simp] theorem dual2_zero_c12 : (0 : Dual2 A).c12 = 0 := rfl
@[simp] theorem dual2_one_c0 : (1 : Dual2 A).c0 = 1 := rfl
@[simp] theorem dual2_one_c1 : (1 : Dual2 A).c1 = 0 := rfl
@[simp] theorem dual2_one_c2 : (1 : Dual2 A).c2 = 0 := rfl
@[simp] theorem dual2_one_c12 : (1 : Dual2 A).c12 = 0 := rfl
@[simp] theorem dual2_add_c0 (x y : Dual2 A) : (x + y).c0 = x.c0 + y.c0 := rfl
@[simp] theorem dual2_add_c1 (x y : Dual2 A) : (x + y).c1 = x.c1 + y.c1 := rfl
@[simp] theorem dual2_add_c2 (x y : Dual2 A) : (x + y).c2 = x.c2 + y.c2 := rfl
@[simp] theorem dual2_add_c12 (x y : Dual2 A) : (x + y).c12 = x.c12 + y.c12 := rfl
@[simp] theorem dual2_neg_c0 (x : Dual2 A) : (-x).c0 = -x.c0 := rfl
@[simp] theorem dual2_neg_c1 (x : Dual2 A) : (-x).c1 = -x.c1 := rfl
@[simp] theorem dual2_neg_c2 (x : Dual2 A) : (-x).c2 = -x.c2 := rfl
@[simp] theorem dual2_neg_c12 (x : Dual2 A) : (-x).c12 = -x.c12 := rfl
@[simp] theorem dual2_sub_c0 (x y : Dual2 A) : (x - y).c0 = x.c0 - y.c0 := rfl
@[simp] theorem dual2_sub_c1 (x y : Dual2 A) : (x - y).c1 = x.c1 - y.c1 := rfl
@[simp] theorem dual2_sub_c2 (x y : Dual2 A) : (x - y).c2 = x.c2 - y.c2 := rfl
@[simp] theorem dual2_sub_c12 (x y : Dual2 A) : (x - y).c12 = x.c12 - y.c12 := rfl
@[simp] theorem dual2_mul_c0 (x y : Dual2 A) : (x * y).c0 = x.c0 * y.c0 := rfl
@[simp] theorem dual2_mul_c1 (x y : Dual2 A) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl
@[simp] theorem dual2_mul_c2 (x y : Dual2 A) : (x * y).c2 = x.c0 * y.c2 + x.c2 * y.c0 := rfl
@[simp] theorem dual2_mul_c12 (x y : Dual2 A) :
    (x * y).c12 = x.c0 * y.c12 + x.c1 * y.c2 + x.c2 * y.c1 + x.c12 * y.c0 := rfl

instance : NatCast (Dual2 A) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩
instance : IntCast (Dual2 A) := ⟨fun n => ⟨n, 0, 0, 0⟩⟩

instance : CommRing (Dual2 A) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  natCast_zero := by apply Dual2.ext <;> simp [NatCast.natCast]
  natCast_succ _ := by apply Dual2.ext <;> simp [NatCast.natCast]
  intCast_ofNat n := by
    change (⟨((Int.ofNat n : ℤ) : A), 0, 0, 0⟩ : Dual2 A) = ⟨(n : A), 0, 0, 0⟩
    simp
  intCast_negSucc n := by
    change (⟨((Int.negSucc n : ℤ) : A), 0, 0, 0⟩ : Dual2 A) =
      -⟨((n + 1 : ℕ) : A), 0, 0, 0⟩
    apply Dual2.ext <;> simp [Int.cast_negSucc, add_comm]
  add_assoc _ _ _ := by apply Dual2.ext <;> simp [add_assoc]
  zero_add _ := by apply Dual2.ext <;> simp
  add_zero _ := by apply Dual2.ext <;> simp
  neg_add_cancel _ := by apply Dual2.ext <;> simp
  add_comm _ _ := by apply Dual2.ext <;> simp [add_comm]
  sub_eq_add_neg _ _ := by apply Dual2.ext <;> simp [sub_eq_add_neg]
  left_distrib _ _ _ := by apply Dual2.ext <;> simp <;> ring
  right_distrib _ _ _ := by apply Dual2.ext <;> simp <;> ring
  zero_mul _ := by apply Dual2.ext <;> simp
  mul_zero _ := by apply Dual2.ext <;> simp
  mul_assoc _ _ _ := by apply Dual2.ext <;> simp <;> ring
  one_mul _ := by apply Dual2.ext <;> simp
  mul_one _ := by apply Dual2.ext <;> simp
  mul_comm _ _ := by apply Dual2.ext <;> simp <;> ring

@[simp] theorem dual2_intCast_c0 (n : ℤ) : (n : Dual2 A).c0 = (n : A) := rfl
@[simp] theorem dual2_intCast_c1 (n : ℤ) : (n : Dual2 A).c1 = 0 := rfl
@[simp] theorem dual2_intCast_c2 (n : ℤ) : (n : Dual2 A).c2 = 0 := rfl
@[simp] theorem dual2_intCast_c12 (n : ℤ) : (n : Dual2 A).c12 = 0 := rfl

private def dual2Proj0 : Dual2 A →+* A where
  toFun := Dual2.c0; map_one' := rfl; map_mul' _ _ := rfl; map_zero' := rfl; map_add' _ _ := rfl

@[simp] theorem dual2_sum_c0 {ι : Type*} (s : Finset ι) (f : ι → Dual2 A) :
    (∑ i ∈ s, f i).c0 = ∑ i ∈ s, (f i).c0 :=
  map_sum (dual2Proj0 : Dual2 A →+* A) f s

@[simp] theorem dual2_sum_c1 {ι : Type*} (s : Finset ι) (f : ι → Dual2 A) :
    (∑ i ∈ s, f i).c1 = ∑ i ∈ s, (f i).c1 :=
  map_sum (AddMonoidHom.mk ⟨Dual2.c1, rfl⟩ fun _ _ => rfl) f s

@[simp] theorem dual2_sum_c2 {ι : Type*} (s : Finset ι) (f : ι → Dual2 A) :
    (∑ i ∈ s, f i).c2 = ∑ i ∈ s, (f i).c2 :=
  map_sum (AddMonoidHom.mk ⟨Dual2.c2, rfl⟩ fun _ _ => rfl) f s

@[simp] theorem dual2_sum_c12 {ι : Type*} (s : Finset ι) (f : ι → Dual2 A) :
    (∑ i ∈ s, f i).c12 = ∑ i ∈ s, (f i).c12 :=
  map_sum (AddMonoidHom.mk ⟨Dual2.c12, rfl⟩ fun _ _ => rfl) f s

end Dual2Ring

private noncomputable def evalDual (d m : ℕ) (x y : ℕ+) : Lam →+* Dual2 GridRing :=
  MvPolynomial.eval₂Hom (Int.castRingHom (Dual2 GridRing)) (fun k : ℕ+ =>
    ⟨if d ∣ (k : ℕ) ∧ (k : ℕ) / d < m then MvPolynomial.X ((k : ℕ) / d) else 0,
     if k = x then -1 else 0, if k = y then -1 else 0, 0⟩)

private theorem evalDual_eq (d m : ℕ) (x y : ℕ+) (p : Lam) :
    evalDual d m x y p = ⟨evalGrid d m p, -evalGrid d m (MvPolynomial.pderiv x p),
      -evalGrid d m (MvPolynomial.pderiv y p),
      evalGrid d m (MvPolynomial.pderiv y (MvPolynomial.pderiv x p))⟩ := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hC : (MvPolynomial.C a : Lam) = (a : Lam) := (eq_intCast MvPolynomial.C) a
    have h1 : MvPolynomial.pderiv x (a : Lam) = 0 := by
      rw [← hC, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    have h2 : MvPolynomial.pderiv y (a : Lam) = 0 := by
      rw [← hC, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap]
    rw [hC, map_intCast]
    apply Dual2.ext <;> simp [h1, h2]
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    apply Dual2.ext <;> simp <;> ring
  | mul_X p k hp =>
    have hgX : evalGrid d m (MvPolynomial.X k) =
        if d ∣ (k : ℕ) ∧ (k : ℕ) / d < m then MvPolynomial.X ((k : ℕ) / d) else 0 := by
      rw [evalGrid, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    have hkx : MvPolynomial.pderiv x (MvPolynomial.X k : Lam) = if k = x then 1 else 0 := by
      by_cases h : k = x
      · subst h; rw [ite_eq_left rfl, MvPolynomial.pderiv_X_self]
      · rw [ite_eq_right h, MvPolynomial.pderiv_X_of_ne h]
    have hky : MvPolynomial.pderiv y (MvPolynomial.X k : Lam) = if k = y then 1 else 0 := by
      by_cases h : k = y
      · subst h; rw [ite_eq_left rfl, MvPolynomial.pderiv_X_self]
      · rw [ite_eq_right h, MvPolynomial.pderiv_X_of_ne h]
    have hpdx : MvPolynomial.pderiv x (p * MvPolynomial.X k) =
        MvPolynomial.pderiv x p * MvPolynomial.X k + p * (if k = x then 1 else 0) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hkx]; ring
    have hpdy : MvPolynomial.pderiv y (p * MvPolynomial.X k) =
        MvPolynomial.pderiv y p * MvPolynomial.X k + p * (if k = y then 1 else 0) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hky]; ring
    have hpdxy : MvPolynomial.pderiv y (MvPolynomial.pderiv x (p * MvPolynomial.X k)) =
        MvPolynomial.pderiv y (MvPolynomial.pderiv x p) * MvPolynomial.X k +
          MvPolynomial.pderiv x p * (if k = y then 1 else 0) +
          MvPolynomial.pderiv y p * (if k = x then 1 else 0) := by
      rw [hpdx, map_add, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hky,
        Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      have hc : MvPolynomial.pderiv y (if k = x then (1 : Lam) else 0) = 0 := by
        split_ifs <;> simp
      rw [hc]; ring
    rw [map_mul, hp, evalDual, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, ← hgX]
    apply Dual2.ext
    · exact (map_mul (evalGrid d m) p (MvPolynomial.X k)).symm
    · simp only [dual2_mul_c1, hpdx, map_add, map_mul]
      by_cases hx : k = x <;> simp [hx]
    · simp only [dual2_mul_c2, hpdy, map_add, map_mul]
      by_cases hy : k = y <;> simp [hy]
    · simp only [dual2_mul_c12, hpdxy, map_add, map_mul]
      by_cases hx : k = x <;> by_cases hy : k = y <;> simp [hx, hy] <;> ring

private theorem uSeries_map_hom {B C : Type*} [CommRing B] [CommRing C] (φ : B →+* C)
    {h : ℕ → B} {g : ℕ → C} (hh : ∀ l, 0 < l → φ (h l) = g l) (S : Finset ℕ) (i : ℕ) :
    φ (uSeries h S i) = uSeries g S i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [uSeries_zero]
    · by_cases hiS : i ∈ S
      · rw [uSeries_of_mem h hi0 hiS, uSeries_of_mem g hi0 hiS, map_neg, map_sum]
        exact congrArg Neg.neg (Finset.sum_congr rfl fun l hl => by
          have hl' := Finset.mem_Ioc.mp hl
          rw [map_mul, hh l hl'.1, ih (i - l) (by omega)])
      · rw [uSeries_of_notMem h hi0 hiS, uSeries_of_notMem g hi0 hiS, map_zero]

private theorem sum_mod_mul_of_add {d m r₁ r₂ r : ℕ} (hd : 0 < d) (hr₁ : r₁ < d)
    (hadd : r₁ + r₂ = r) (hr : r < d) (f g : ℕ → GridRing)
    (hf : ∀ i, i < d * m → i % d ≠ r₁ → f i = 0)
    (F G : Trunc m GridRing)
    (hF : ∀ a : Fin m, F a = f (r₁ + d * a.val))
    (hG : ∀ a : Fin m, G a = g (r₂ + d * a.val)) (ℓ : Fin m) :
    ∑ a ∈ Finset.range (r + d * ℓ.val + 1), f a * g (r + d * ℓ.val - a) = tMul F G ℓ := by
  have hrℓ : r + d * ℓ.val < d * m := by
    have := Nat.mul_le_mul_left d ℓ.isLt; rw [Nat.mul_succ] at this; omega
  have hflt : ∑ a ∈ Finset.range (r + d * ℓ.val + 1), f a * g (r + d * ℓ.val - a) =
      ∑ a ∈ (Finset.range (r + d * ℓ.val + 1)).filter (fun a => a % d = r₁),
        f a * g (r + d * ℓ.val - a) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun a ha => by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      by_cases hm : a % d = r₁
      · simp [hm]
      · simp [hm, hf a (by omega) hm]
  rw [hflt, tMul, show (∑ j : Fin m, (if h : j.val ≤ ℓ.val then
        F ⟨ℓ.val - j.val, by omega⟩ * G j else 0)) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val ≤ ℓ.val),
        F ⟨ℓ.val - j.val, by omega⟩ * G j by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> rfl]
  have hq_le : ∀ a, a ≤ r + d * ℓ.val → a / d ≤ ℓ.val := fun a ha => by
    by_contra hgt; have := Nat.mul_le_mul_left d (by omega : ℓ.val + 1 ≤ a / d)
    have := Nat.div_add_mod a d; rw [Nat.mul_succ] at *; omega
  refine Finset.sum_bij (fun a _ => (⟨ℓ.val - a / d,
    (Nat.sub_le _ _).trans_lt ℓ.isLt⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro a _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Nat.sub_le _ _
  · intro a₁ h₁ a₂ h₂ heq
    have h1m := (Finset.mem_filter.mp h₁).2; have h2m := (Finset.mem_filter.mp h₂).2
    have hq1 := hq_le a₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h₁).1))
    have hq2 := hq_le a₂ (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp h₂).1))
    have hd1 := Nat.div_add_mod a₁ d; have hd2 := Nat.div_add_mod a₂ d
    have hval : ℓ.val - a₁ / d = ℓ.val - a₂ / d := congrArg Fin.val heq
    have hquot : a₁ / d = a₂ / d := by
      rw [← Nat.sub_sub_self hq1, ← Nat.sub_sub_self hq2, hval]
    rw [h1m, hquot, ← h2m] at hd1
    exact hd1.symm.trans hd2
  · intro j hj
    have hjℓ := (Finset.mem_filter.mp hj).2
    refine ⟨r₁ + d * (ℓ.val - j.val), Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Nat.mul_le_mul_left d (Nat.sub_le ℓ.val j.val); omega), by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr₁]⟩, ?_⟩
    ext; dsimp only; rw [Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hr₁, zero_add]; omega
  · intro a ha
    have hmod : a % d = r₁ := (Finset.mem_filter.mp ha).2
    have hq := hq_le a (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ha).1))
    have hdiv := Nat.div_add_mod a d
    have ha_eq : a = r₁ + d * (a / d) := by omega
    have hsub : r + d * ℓ.val - a = r₂ + d * (ℓ.val - a / d) := by
      have hdl : d * ℓ.val = d * (a / d) + d * (ℓ.val - a / d) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hq]
      omega
    rw [hF, hG, hsub]
    dsimp only
    rw [Nat.sub_sub_self hq]
    exact congrArg (fun b => f b * g (r₂ + d * (ℓ.val - a / d))) ha_eq

private noncomputable def hDual (d m u v j : ℕ) (i : ℕ) : Dual2 GridRing :=
  ⟨if i = 0 then 1 else if d ∣ i ∧ i / d < m then MvPolynomial.X (i / d) else 0,
   if i = v + d * j then -1 else 0, if i = u then -1 else 0, 0⟩

private theorem hDual_zero {d m u v j : ℕ} (hu : 0 < u) (hv : 0 < v) :
    hDual d m u v j 0 = 1 := by
  apply Dual2.ext <;> simp [hDual] <;> omega

private theorem evalDual_hgen {d m u v j : ℕ} (hu : 0 < u) (hv : 0 < v) (i : ℕ) :
    evalDual d m (Nat.toPNat (v + d * j) (by omega)) (Nat.toPNat u hu) (hgen i) =
      hDual d m u v j i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · rw [hgen_zero, map_one, hDual_zero hu hv]
  · have h : hgen i = MvPolynomial.X (Nat.toPNat i hi) := by
      simp only [hgen, hi, dite_true]; rfl
    have hx : i.toPNat hi = (v + d * j).toPNat (by omega) ↔ i = v + d * j :=
      ⟨congrArg PNat.val, fun he => PNat.coe_injective he⟩
    have hy : i.toPNat hi = u.toPNat hu ↔ i = u :=
      ⟨congrArg PNat.val, fun he => PNat.coe_injective he⟩
    rw [h, evalDual, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X]
    exact Dual2.ext (by simp only [hDual, ite_eq_right hi.ne']; rfl)
      (by simp only [hDual, hx]) (by simp only [hDual, hy]) rfl

private theorem evalDual_uSeries {d m u v j : ℕ} (hu : 0 < u) (hv : 0 < v) (S : Finset ℕ)
    (i : ℕ) :
    evalDual d m (Nat.toPNat (v + d * j) (by omega)) (Nat.toPNat u hu) (uSeries hgen S i) =
      uSeries (hDual d m u v j) S i :=
  uSeries_map_hom _ (fun l _ => evalDual_hgen hu hv l) S i

private theorem hDual_c0_zero {d m u v j : ℕ} (l : ℕ) (hnd : ¬ d ∣ l) :
    (hDual d m u v j l).c0 = 0 := by
  have hl0 : l ≠ 0 := fun h => by subst h; exact hnd (dvd_zero d)
  simp [hDual, hl0, hnd]

private theorem hDual_c0_grid {d m u v j : ℕ} (hd : 0 < d) (k : ℕ) (hk : k < m) :
    (hDual d m u v j (d * k)).c0 = sampleH m ⟨k, hk⟩ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp [hDual, sampleH]
  · simp [hDual, sampleH, hk0.ne', (Nat.mul_pos hd hk0).ne', dvd_mul_right,
      Nat.mul_div_cancel_left _ hd, hk]

private theorem uSeries_hDual_mod {d m u v r j : ℕ} (hu0 : 0 < u)
    (hv0 : 0 < v) (huv : u + v = r) (hrd : r < d) (S : Finset ℕ) :
    ∀ i, i < d * m →
      (i % d ≠ 0 → (uSeries (hDual d m u v j) S i).c0 = 0) ∧
      (i % d ≠ v → (uSeries (hDual d m u v j) S i).c1 = 0) ∧
      (i % d ≠ u → (uSeries (hDual d m u v j) S i).c2 = 0) ∧
      (i % d ≠ r → (uSeries (hDual d m u v j) S i).c12 = 0) := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro him
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp [uSeries_zero]
    · by_cases hiS : i ∈ S
      · rw [uSeries_of_mem (hDual d m u v j) hi0 hiS]
        have hsum0 : ∀ l ∈ Finset.Ioc 0 i,
            (i % d ≠ 0 → (hDual d m u v j l * uSeries (hDual d m u v j) S (i - l)).c0 = 0) ∧
            (i % d ≠ v → (hDual d m u v j l * uSeries (hDual d m u v j) S (i - l)).c1 = 0) ∧
            (i % d ≠ u → (hDual d m u v j l * uSeries (hDual d m u v j) S (i - l)).c2 = 0) ∧
            (i % d ≠ r →
              (hDual d m u v j l * uSeries (hDual d m u v j) S (i - l)).c12 = 0) := by
          intro l hl
          have hlIoc := Finset.mem_Ioc.mp hl
          have ih' := ih (i - l) (by omega) (by omega)
          have hsub_mod : ∀ a, d ∣ l → (i - l) % d = a → i % d = a := fun a ⟨q, hq⟩ ha => by
            rw [show i = (i - l) + d * q by omega, Nat.add_mul_mod_self_left, ha]
          have hz0 : ∀ {z : GridRing} (a : ℕ), ((i - l) % d ≠ a → z = 0) → i % d ≠ a →
              (hDual d m u v j l).c0 * z = 0 := fun a hz hm => by
            by_cases hdl : d ∣ l
            · rw [hz (fun h => hm (hsub_mod a hdl h)), mul_zero]
            · rw [hDual_c0_zero l hdl, zero_mul]
          have hE_mul : ∀ {z : GridRing} (a : ℕ), v + a < d → ((i - l) % d ≠ a → z = 0) →
              i % d ≠ v + a → (hDual d m u v j l).c1 * z = 0 := fun a hva hz hm => by
            by_cases hle : l = v + d * j
            · rw [hz (fun ha => hm (by
                rw [show i = (i - l) + (v + d * j) by omega, Nat.add_mod, ha,
                  Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : v < d),
                  Nat.add_comm a v, Nat.mod_eq_of_lt hva])), mul_zero]
            · simp [hDual, hle]
          have hD_mul : ∀ {z : GridRing} (a : ℕ), u + a < d → ((i - l) % d ≠ a → z = 0) →
              i % d ≠ u + a → (hDual d m u v j l).c2 * z = 0 := fun a hua hz hm => by
            by_cases hlu : l = u
            · rw [hz (fun ha => hm (by
                rw [show i = (i - l) + u by omega, Nat.add_mod, ha,
                  Nat.mod_eq_of_lt (by omega : u < d), Nat.add_comm a u,
                  Nat.mod_eq_of_lt hua])), mul_zero]
            · simp [hDual, hlu]
          refine ⟨fun hm => by rw [dual2_mul_c0]; exact hz0 0 ih'.1 hm,
            fun hm => by
              rw [dual2_mul_c1, hz0 v ih'.2.1 hm,
                hE_mul 0 (by omega) ih'.1 (by simpa using hm), add_zero],
            fun hm => by
              rw [dual2_mul_c2, hz0 u ih'.2.2.1 hm,
                hD_mul 0 (by omega) ih'.1 (by simpa using hm), add_zero],
            fun hm => by
              rw [dual2_mul_c12, hz0 r ih'.2.2.2 hm,
                hE_mul u (by omega) ih'.2.2.1 (by rwa [add_comm v u, huv]),
                hD_mul v (by omega) ih'.2.1 (by rwa [huv]),
                show (hDual d m u v j l).c12 = 0 from rfl]; ring⟩
        refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · rw [dual2_neg_c0, dual2_sum_c0, neg_eq_zero]
          exact Finset.sum_eq_zero fun l hl => (hsum0 l hl).1 h
        · rw [dual2_neg_c1, dual2_sum_c1, neg_eq_zero]
          exact Finset.sum_eq_zero fun l hl => (hsum0 l hl).2.1 h
        · rw [dual2_neg_c2, dual2_sum_c2, neg_eq_zero]
          exact Finset.sum_eq_zero fun l hl => (hsum0 l hl).2.2.1 h
        · rw [dual2_neg_c12, dual2_sum_c12, neg_eq_zero]
          exact Finset.sum_eq_zero fun l hl => (hsum0 l hl).2.2.2 h
      · rw [uSeries_of_notMem (hDual d m u v j) hi0 hiS]; simp

private theorem uSeries_hDual_c0 {d m u v j : ℕ} (hd : 0 < d) (S : Finset ℕ) (ℓ : Fin m) :
    (uSeries (hDual d m u v j) S (d * ℓ.val)).c0 = sampleU m (sampleCuts d m S) ℓ := by
  rw [show (uSeries (hDual d m u v j) S (d * ℓ.val)).c0 =
      dual2Proj0 (uSeries (hDual d m u v j) S (d * ℓ.val)) from rfl,
    uSeries_map_hom dual2Proj0 (h := hDual d m u v j)
      (g := fun l => (hDual d m u v j l).c0) (fun _ _ => rfl) S (d * ℓ.val)]
  refine uSeries_grid_eq_sampleU hd rfl (fun l => (hDual d m u v j l).c0) ?_ ?_ S ℓ.isLt
  · intro k hk0 hkm
    have h := hDual_c0_grid (u := u) (v := v) (j := j) hd k hkm
    simp only [sampleH, hk0.ne', ite_false] at h; exact h
  · intro i _ hnd; exact hDual_c0_zero i hnd

private noncomputable def uEps (d m u v j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (uSeries (hDual d m u v j) S (v + d * ℓ.val)).c1
private noncomputable def vEps (d m u v j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (vSeries (hDual d m u v j) S (v + d * ℓ.val)).c1
private noncomputable def uDel (d m u v j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (uSeries (hDual d m u v j) S (u + d * ℓ.val)).c2
private noncomputable def vDel (d m u v j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (vSeries (hDual d m u v j) S (u + d * ℓ.val)).c2
private noncomputable def uEpsDel (d m u v r j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (uSeries (hDual d m u v j) S (r + d * ℓ.val)).c12
private noncomputable def vEpsDel (d m u v r j : ℕ) (S : Finset ℕ) : Trunc m GridRing :=
  fun ℓ => (vSeries (hDual d m u v j) S (r + d * ℓ.val)).c12

private theorem vSeries_hDual_eq {d m u v j : ℕ} (hu : 0 < u) (hv : 0 < v)
    (S : Finset ℕ) (i : ℕ) :
    vSeries (hDual d m u v j) S i =
      ∑ l ∈ Finset.range (i + 1), hDual d m u v j l * uSeries (hDual d m u v j) S (i - l) :=
  Finset.sum_congr rfl fun l _ => by
    by_cases hl0 : l = 0
    · subst hl0
      rw [ite_eq_left rfl, hDual_zero hu hv]
    · rw [ite_eq_right hl0]

private theorem sum_h0_mul_of_mod {d m r₀ : ℕ} (hd : 0 < d) (hr₀ : r₀ < d)
    (h0 : ℕ → GridRing) (hh0_zero : ∀ l, l < d * m → ¬ d ∣ l → h0 l = 0)
    (hh0_grid : ∀ k (hk : k < m), h0 (d * k) = sampleH m ⟨k, hk⟩)
    (f : ℕ → GridRing)
    (g : Trunc m GridRing) (hg : ∀ a : Fin m, g a = f (r₀ + d * a.val)) (ℓ : Fin m) :
    ∑ l ∈ Finset.range (r₀ + d * ℓ.val + 1), h0 l * f (r₀ + d * ℓ.val - l) =
      tMul (sampleH m) g ℓ :=
  sum_mod_mul_of_add hd hd (zero_add r₀) hr₀ h0 f
    (fun i hi hm => hh0_zero i hi (fun hdvd => hm (Nat.mod_eq_zero_of_dvd hdvd)))
    (sampleH m) g (fun a => by rw [zero_add, hh0_grid a.val a.isLt]) hg ℓ

private theorem sum_neg_one_at {n a : ℕ} (ha : a ≤ n) (ind f : ℕ → GridRing)
    (hind : ∀ l, ind l = if l = a then -1 else 0) :
    ∑ l ∈ Finset.range (n + 1), ind l * f (n - l) = -f (n - a) := by
  rw [Finset.sum_eq_single a]
  · rw [hind, ite_eq_left rfl, neg_mul, one_mul]
  · intro l _ hl
    rw [hind, ite_eq_right hl, zero_mul]
  · intro h
    exact (h (Finset.mem_range.mpr (Nat.lt_succ_of_le ha))).elim

private theorem sum_shift_neg_one {d m r₀ r₁ r₂ j : ℕ} (hr₀ : r₀ < d)
    (hsub_r : r₁ ≤ r₀) (hadd_r : r₁ + r₂ = r₀) (ind : ℕ → GridRing)
    (hind : ∀ l, ind l = if l = r₁ + d * j then -1 else 0)
    (f : ℕ → GridRing) (g : Trunc m GridRing) (hg : ∀ a : Fin m, g a = f (r₂ + d * a.val))
    (ℓ : Fin m) :
    ∑ l ∈ Finset.range (r₀ + d * ℓ.val + 1), ind l * f (r₀ + d * ℓ.val - l) =
      -tShift j g ℓ := by
  by_cases hjℓ : j ≤ ℓ.val
  · have ha : r₁ + d * j ≤ r₀ + d * ℓ.val := by
      have := Nat.mul_le_mul_left d hjℓ
      omega
    have hsub : r₀ + d * ℓ.val - (r₁ + d * j) = r₂ + d * (ℓ.val - j) := by
      have : d * ℓ.val = d * j + d * (ℓ.val - j) := by rw [← Nat.mul_add, Nat.add_sub_of_le hjℓ]
      omega
    rw [sum_neg_one_at ha ind f hind, hsub, tShift, dite_eq_left hjℓ, hg]
  · have hz : ∀ l ∈ Finset.range (r₀ + d * ℓ.val + 1),
        ind l * f (r₀ + d * ℓ.val - l) = 0 := fun l hl => by
      have := Finset.mem_range.mp hl
      have hlt := Nat.mul_le_mul_left d (by omega : ℓ.val + 1 ≤ j); rw [Nat.mul_succ] at hlt
      rw [hind, ite_eq_right (by omega), zero_mul]
    rw [Finset.sum_eq_zero hz]; simp [tShift, hjℓ]

private theorem vEps_eq {d m u v r j : ℕ} (hd : 0 < d) (hu0 : 0 < u) (hv0 : 0 < v)
    (huv : u + v = r) (hrd : r < d) (S : Finset ℕ) :
    vEps d m u v j S =
      tMul (sampleH m) (uEps d m u v j S) - tShift j (sampleU m (sampleCuts d m S)) := by
  funext ℓ
  simp only [vEps, vSeries_hDual_eq hu0 hv0, dual2_sum_c1, dual2_mul_c1, Finset.sum_add_distrib,
    Pi.sub_apply]
  rw [sum_h0_mul_of_mod hd (by omega : v < d) (fun l => (hDual d m u v j l).c0)
      (fun l _ hnd => hDual_c0_zero l hnd) (fun k hk => hDual_c0_grid hd k hk)
      (fun l => (uSeries (hDual d m u v j) S l).c1) (uEps d m u v j S) (fun _ => rfl) ℓ,
    sum_shift_neg_one (by omega : v < d) le_rfl (add_zero v)
      (fun l => (hDual d m u v j l).c1) (fun _ => rfl)
      (fun l => (uSeries (hDual d m u v j) S l).c0) (sampleU m (sampleCuts d m S))
      (fun a => by rw [zero_add, uSeries_hDual_c0 hd S a]) ℓ, sub_eq_add_neg]

private theorem vDel_eq {d m u v r j : ℕ} (hd : 0 < d) (hu0 : 0 < u) (hv0 : 0 < v)
    (huv : u + v = r) (hrd : r < d) (S : Finset ℕ) :
    vDel d m u v j S = tMul (sampleH m) (uDel d m u v j S) - sampleU m (sampleCuts d m S) := by
  funext ℓ
  simp only [vDel, vSeries_hDual_eq hu0 hv0, dual2_sum_c2, dual2_mul_c2, Finset.sum_add_distrib,
    Pi.sub_apply]
  rw [sum_h0_mul_of_mod hd (by omega : u < d) (fun l => (hDual d m u v j l).c0)
      (fun l _ hnd => hDual_c0_zero l hnd) (fun k hk => hDual_c0_grid hd k hk)
      (fun l => (uSeries (hDual d m u v j) S l).c2) (uDel d m u v j S) (fun _ => rfl) ℓ,
    sum_neg_one_at (Nat.le_add_right u (d * ℓ.val)) (fun l => (hDual d m u v j l).c2)
      (fun l => (uSeries (hDual d m u v j) S l).c0) (fun _ => rfl),
    Nat.add_sub_cancel_left, uSeries_hDual_c0 hd S ℓ, sub_eq_add_neg]

private theorem vEpsDel_eq {d m u v r j : ℕ} (hd : 0 < d) (hu0 : 0 < u) (hv0 : 0 < v)
    (huv : u + v = r) (hrd : r < d) (S : Finset ℕ) :
    vEpsDel d m u v r j S =
      tMul (sampleH m) (uEpsDel d m u v r j S) - tShift j (uDel d m u v j S) -
        uEps d m u v j S := by
  funext ℓ
  simp only [vEpsDel, vSeries_hDual_eq hu0 hv0, dual2_sum_c12, dual2_mul_c12,
    Finset.sum_add_distrib, Pi.sub_apply]
  have hz : ∑ l ∈ Finset.range (r + d * ℓ.val + 1),
      (hDual d m u v j l).c12 * (uSeries (hDual d m u v j) S (r + d * ℓ.val - l)).c0 = 0 :=
    Finset.sum_eq_zero fun l _ => zero_mul _
  rw [sum_h0_mul_of_mod hd hrd (fun l => (hDual d m u v j l).c0)
      (fun l _ hnd => hDual_c0_zero l hnd) (fun k hk => hDual_c0_grid hd k hk)
      (fun l => (uSeries (hDual d m u v j) S l).c12) (uEpsDel d m u v r j S) (fun _ => rfl) ℓ,
    sum_shift_neg_one hrd (by omega) (by omega : v + u = r)
      (fun l => (hDual d m u v j l).c1) (fun _ => rfl)
      (fun l => (uSeries (hDual d m u v j) S l).c2) (uDel d m u v j S) (fun _ => rfl) ℓ,
    sum_neg_one_at (by omega : u ≤ r + d * ℓ.val) (fun l => (hDual d m u v j l).c2)
      (fun l => (uSeries (hDual d m u v j) S l).c1) (fun _ => rfl),
    show r + d * ℓ.val - u = v + d * ℓ.val by omega, hz, add_zero]
  simp only [uEps, sub_eq_add_neg]

private theorem tInv_sampleV {m : ℕ} (P : Finset ℕ) :
    tInv (sampleV m P) 1 = tMul (tInv (sampleU m P) 1) (sampleX m) := by
  symm
  refine tInv_unique (sampleV m P) _ 1 (fun hm => by rw [sampleV_zero P hm, one_mul]) ?_
  rw [sampleV]
  calc
    tMul (tMul (sampleH m) (sampleU m P)) (tMul (tInv (sampleU m P) 1) (sampleX m)) =
        tMul (tMul (sampleH m) (sampleX m)) (tMul (tInv (sampleU m P) 1) (sampleU m P)) := by
      simp only [tMul_left_comm, tMul_comm]
    _ = tOne := by
      rw [sampleH_mul_sampleX, one_tMul,
        tInv_tMul _ _ (fun hm => by rw [sampleU_zero P hm, one_mul])]

private theorem tMul_tInv_sampleV_mul_H {m : ℕ} (P : Finset ℕ) (f : Trunc m GridRing) :
    tMul (tInv (sampleV m P) 1) (tMul (sampleH m) f) = tMul (tInv (sampleU m P) 1) f := by
  rw [tInv_sampleV, tMul_assoc, ← tMul_assoc (sampleX m), sampleX_mul_sampleH, one_tMul]

private theorem tMul_tInv_sampleV_mul_U {m : ℕ} (P : Finset ℕ) :
    tMul (tInv (sampleV m P) 1) (sampleU m P) = sampleX m := by
  rw [tInv_sampleV, tMul_comm (tInv (sampleU m P) 1) (sampleX m), tMul_assoc,
    tInv_tMul _ _ (fun hm => by rw [sampleU_zero P hm, one_mul]), tMul_one]

private theorem colMask_mask_eqs {d m r₀ : ℕ} (S : Finset ℕ)
    (uV vV : Trunc m GridRing)
    (hu : ∀ ℓ : Fin m, r₀ + d * ℓ.val ∉ S → uV ℓ = 0)
    (hv : ∀ ℓ : Fin m, r₀ + d * ℓ.val ∈ S → vV ℓ = 0) :
    uV = Matrix.diagonal (colMask d m S r₀) *ᵥ (uV - vV) ∧
    vV = -(Matrix.diagonal (fun i => 1 - colMask d m S r₀ i) *ᵥ (uV - vV)) ∧
    Matrix.diagonal (fun i => 1 - colMask d m S r₀ i) *ᵥ uV = 0 ∧
    Matrix.diagonal (colMask d m S r₀) *ᵥ vV = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext ℓ <;>
    simp only [Matrix.mulVec_diagonal, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] <;>
    by_cases hmem : r₀ + d * ℓ.val ∈ S <;>
    simp [colMask, hmem, hu, hv]

private theorem uEps_of_all_mem {d m u v r j : ℕ} (hd : 0 < d)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v = r) (hrd : r < d) {S : Finset ℕ}
    (hmem : ∀ ℓ : Fin m, v + d * ℓ.val ∈ S) :
    uEps d m u v j S = tMul (tShift j (sampleX m)) (sampleU m (sampleCuts d m S)) := by
  have hv0' : vEps d m u v j S = 0 := by
    funext ℓ
    simp only [vEps, Pi.zero_apply]
    rw [vSeries_of_mem _ (by omega : 0 < v + d * ℓ.val) (hmem ℓ), dual2_zero_c1]
  have hve := (sub_eq_zero.mp ((vEps_eq (m := m) (j := j) hd hu0 hv0 huv hrd S).symm.trans hv0'))
  calc uEps d m u v j S = tMul (tMul (sampleX m) (sampleH m)) (uEps d m u v j S) := by
        rw [sampleX_mul_sampleH, one_tMul]
    _ = tMul (sampleX m) (tShift j (sampleU m (sampleCuts d m S))) := by rw [tMul_assoc, hve]
    _ = tMul (tShift j (sampleX m)) (sampleU m (sampleCuts d m S)) := by
        rw [tMul_tShift, tShift_tMul]

private theorem uEps_of_all_notMem {d m u v j : ℕ} (hv0 : 0 < v) {S : Finset ℕ}
    (hnot : ∀ ℓ : Fin m, v + d * ℓ.val ∉ S) : uEps d m u v j S = 0 := by
  funext ℓ
  simp only [uEps, Pi.zero_apply]
  rw [uSeries_of_notMem _ (by omega : 0 < v + d * ℓ.val) (hnot ℓ), dual2_zero_c1]

private theorem uDel_coord {d m u v r j : ℕ} (hd : 0 < d) (hu0 : 0 < u) (hv0 : 0 < v)
    (huv : u + v = r) (hrd : r < d) (S : Finset ℕ) :
    let P := sampleCuts d m S
    tMul (tInv (sampleU m P) 1) (uDel d m u v j S) -
      tMul (tInv (sampleV m P) 1) (vDel d m u v j S) = sampleX m := by
  intro P
  rw [vDel_eq hd hu0 hv0 huv hrd S, tMul_sub, tMul_tInv_sampleV_mul_H P,
    tMul_tInv_sampleV_mul_U P]
  abel

private theorem uDel_solve {d m u v r j : ℕ} (hd : 0 < d)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v = r) (hrd : r < d) (S : Finset ℕ) :
    let P := sampleCuts d m S
    tMul (tInv (sampleU m P) 1) (uDel d m u v j S) =
      projPi (sampleU m P) (sampleV m P) (colMask d m S u) *ᵥ sampleX m := by
  intro P
  have ⟨hδU, hδV, _, _⟩ := colMask_mask_eqs (d := d) (r₀ := u) S
    (uDel d m u v j S) (vDel d m u v j S)
    (fun ℓ h => by simp [uDel, uSeries_of_notMem _ (by omega : 0 < u + d * ℓ.val) h])
    (fun ℓ h => by simp [vDel, vSeries_of_mem _ (by omega : 0 < u + d * ℓ.val) h])
  exact (linearized_boundary_solve _ _ _ _ _ _ (sampleX m) hδU hδV
    (uDel_coord (j := j) hd hu0 hv0 huv hrd S)).2.2

private theorem uDel_pair {d m u v r j : ℕ} (hd : 0 < d)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v = r) (hrd : r < d) {S₁ S₂ : Finset ℕ}
    (hmask : colMask d m S₁ u = colMask d m S₂ u) :
    let P := sampleCuts d m S₁; let Q := sampleCuts d m S₂
    let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q
    uDel d m u v j S₂ = tMul (matT U V R (colMask d m S₁ u) *ᵥ sampleX m) U +
      tMul R (uDel d m u v j S₁) := by
  intro P Q U V R
  set Cu := colMask d m S₁ u; set δU := uDel d m u v j S₁; set δV := vDel d m u v j S₁
  set δU' := uDel d m u v j S₂; set δV' := vDel d m u v j S₂
  set δR := tMul (δU' - tMul R δU) (tInv U 1)
  have ⟨hδU, hδV, _, _⟩ := colMask_mask_eqs (d := d) (r₀ := u) S₁ δU δV
    (fun ℓ h => by simp [δU, uDel, uSeries_of_notMem _ (by omega : 0 < u + d * ℓ.val) h])
    (fun ℓ h => by simp [δV, vDel, vSeries_of_mem _ (by omega : 0 < u + d * ℓ.val) h])
  have ⟨hδU'0, hδV'0, _, _⟩ := colMask_mask_eqs (d := d) (r₀ := u) S₂ δU' δV'
    (fun ℓ h => by simp [δU', uDel, uSeries_of_notMem _ (by omega : 0 < u + d * ℓ.val) h])
    (fun ℓ h => by simp [δV', vDel, vSeries_of_mem _ (by omega : 0 < u + d * ℓ.val) h])
  rw [← hmask] at hδU'0 hδV'0
  have hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = sampleX m :=
    uDel_coord (j := j) hd hu0 hv0 huv hrd S₁
  have hδU' : δU' = tMul δR U + tMul R δU := by
    change δU' = tMul (tMul (δU' - tMul R δU) (tInv U 1)) U + tMul R δU
    rw [tMul_assoc, tInv_tMul U 1 (fun hm' => one_mul _ |>.trans (sampleU_zero P hm')), tMul_one]
    abel
  have hδV' : δV' = tMul δR V + tMul R δV := by
    have hUQ : sampleU m Q = tMul R U := (sampleR_mul_sampleU P Q).symm
    have hV : V = tMul (sampleH m) U := rfl
    rw [show δV' = tMul (sampleH m) δU' - sampleU m Q from vDel_eq hd hu0 hv0 huv hrd S₂,
      show δV = tMul (sampleH m) δU - U from vDel_eq hd hu0 hv0 huv hrd S₁, hδU', hUQ, hV]
    simp only [tMul_add, tMul_sub, tMul_left_comm (sampleH m) δR, tMul_left_comm (sampleH m) R]
    abel
  have hvar := linearized_quotient_variation_of_masked U V R Cu
    (fun hm' => sampleU_zero P hm') (fun hm' => sampleV_zero P hm')
    (fun i => by unfold Cu colMask; split_ifs <;> simp)
    δU δV (δU - δV) (sampleX m) δR δU' δV' (δU' - δV') hδU hδV hX hδU' hδV' hδU'0 hδV'0
  change δU' = _
  rw [hδU', hvar]

private theorem matL_solve_deltaR {m : ℕ} (U V R : Trunc m GridRing) (C : Fin m → GridRing)
    (hU0 : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV0 : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) (δU δV X_in δR δU' δV' extraU extraV : Trunc m GridRing)
    (hδU : δU = Matrix.diagonal C *ᵥ (δU - δV))
    (hδV : δV = -(Matrix.diagonal (fun i => 1 - C i) *ᵥ (δU - δV)))
    (hX : tMul (tInv U 1) δU - tMul (tInv V 1) δV = X_in)
    (hmaskU' : Matrix.diagonal (fun i => 1 - C i) *ᵥ δU' = 0)
    (hmaskV' : Matrix.diagonal C *ᵥ δV' = 0)
    (hδU' : δU' = tMul δR U + tMul R δU + tMul extraU U)
    (hδV' : δV' = tMul δR V + tMul R δV + tMul extraV V) :
    δR = matT U V R C *ᵥ X_in - (1 - projPi U V C) *ᵥ extraU - projPi U V C *ᵥ extraV := by
  have ⟨_, hZ, _⟩ := linearized_boundary_solve U V C δU δV (δU - δV) X_in hδU hδV hX
  have heqU : (Matrix.diagonal (fun i => 1 - C i) * mulMat U) *ᵥ δR =
      -(Matrix.diagonal (fun i => 1 - C i) * mulMat R * Matrix.diagonal C) *ᵥ (δU - δV) -
        (Matrix.diagonal (fun i => 1 - C i) * mulMat U) *ᵥ extraU := by
    have h0 := hmaskU'
    rw [hδU', tMul_comm δR U, tMul_comm extraU U, ← mulMat_mulVec, ← mulMat_mulVec,
      ← mulMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hδU, Matrix.mulVec_mulVec] at h0
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq h0), Matrix.neg_mulVec]
    abel
  have heqV : (Matrix.diagonal C * mulMat V) *ᵥ δR =
      (Matrix.diagonal C * mulMat R * Matrix.diagonal (fun i => 1 - C i)) *ᵥ (δU - δV) -
        (Matrix.diagonal C * mulMat V) *ᵥ extraV := by
    have h0 := hmaskV'
    rw [hδV', tMul_comm δR V, tMul_comm extraV V, ← mulMat_mulVec, ← mulMat_mulVec,
      ← mulMat_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hδV, Matrix.mulVec_neg,
      Matrix.mulVec_mulVec] at h0
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq h0)]
    abel
  have hDc' : Matrix.diagonal (fun i => 1 - C i) = 1 - Matrix.diagonal C := by
    funext i j
    simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  have hL : matL U V C *ᵥ δR = comm (Matrix.diagonal C) (mulMat R) *ᵥ (δU - δV) -
      (Matrix.diagonal (fun i => 1 - C i) * mulMat U) *ᵥ extraU -
      (Matrix.diagonal C * mulMat V) *ᵥ extraV := by
    rw [matL, Matrix.add_mulVec, heqV, heqU]; simp only [Matrix.neg_mulVec]
    have hcomm : Matrix.diagonal C * mulMat R * Matrix.diagonal (fun i => 1 - C i) -
        Matrix.diagonal (fun i => 1 - C i) * mulMat R * Matrix.diagonal C =
        comm (Matrix.diagonal C) (mulMat R) := by
      rw [hDc', Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        sub_sub_sub_cancel_right]; rfl
    rw [← hcomm, Matrix.sub_mulVec]; ring
  calc δR = invUnitri (matL U V C) *ᵥ (matL U V C *ᵥ δR) := by
        rw [Matrix.mulVec_mulVec, invUnitri_mul (isUnitri_matL U V C hU0 hV0), Matrix.one_mulVec]
    _ = (invUnitri (matL U V C) * comm (Matrix.diagonal C) (mulMat R) * invUnitri (coordN U V C)) *ᵥ
          X_in - (invUnitri (matL U V C) * Matrix.diagonal (fun i => 1 - C i) * mulMat U) *ᵥ
          extraU - (invUnitri (matL U V C) * Matrix.diagonal C * mulMat V) *ᵥ extraV := by
        simp only [hL, Matrix.mulVec_sub, hZ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
    _ = matT U V R C *ᵥ X_in - (1 - projPi U V C) *ᵥ extraU - projPi U V C *ᵥ extraV := by
        rw [← matT_eq_invUnitri_mul_comm_mul_invUnitri U V R C hU0 hV0 hC,
          invUnitri_matL_mul_one_sub_diag_mul_U U V C hU0 hV0 hC,
          invUnitri_matL_mul_diag_mul_V U V C hU0 hV0 hC]

private theorem uEpsDel_pair {d m u v r j : ℕ} (hd : 0 < d)
    (hu0 : 0 < u) (hv0 : 0 < v) (huv : u + v = r) (hrd : r < d) {S₁ S₂ : Finset ℕ}
    (hmask_u : colMask d m S₁ u = colMask d m S₂ u)
    (hmask_r : colMask d m S₁ r = colMask d m S₂ r) (first : Bool)
    (hv_cond : if first then
        (∀ ℓ : Fin m, v + d * ℓ.val ∈ S₁) ∧ (∀ ℓ : Fin m, v + d * ℓ.val ∈ S₂)
      else (∀ ℓ : Fin m, v + d * ℓ.val ∉ S₁) ∧ (∀ ℓ : Fin m, v + d * ℓ.val ∉ S₂)) :
    let P := sampleCuts d m S₁; let Q := sampleCuts d m S₂
    let U := sampleU m P; let V := sampleV m P; let R := sampleR m P Q; let X := sampleX m
    let Tu := matT U V R (colMask d m S₁ u); let Tr := matT U V R (colMask d m S₁ r)
    let Piu := projPi U V (colMask d m S₁ u); let Pir := projPi U V (colMask d m S₁ r)
    let w := tShift j X
    uEpsDel d m u v r j S₂ = if first then
        tMul R (uEpsDel d m u v r j S₁) + tMul (tMul w (Tu *ᵥ X)) U +
          tMul (Tr *ᵥ tMul w ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul w (Tu *ᵥ X)) U
      else
        tMul R (uEpsDel d m u v r j S₁) +
          tMul (Tr *ᵥ tMul w (Piu *ᵥ X) + Pir *ᵥ tMul w (Tu *ᵥ X)) U := by
  intro P Q U V R X Tu Tr Piu Pir w
  have hr0 : 0 < r := by omega
  have hU0 : ∀ hm' : 0 < m, U ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero P hm'
  have hV0 : ∀ hm' : 0 < m, V ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero P hm'
  have hCr : ∀ i : Fin m, colMask d m S₁ r i * colMask d m S₁ r i = colMask d m S₁ r i :=
    fun i => by unfold colMask; split_ifs <;> simp
  set δU := uEpsDel d m u v r j S₁; set δV := vEpsDel d m u v r j S₁
  set δU' := uEpsDel d m u v r j S₂; set δV' := vEpsDel d m u v r j S₂
  have ⟨hδU, hδV, _, _⟩ := colMask_mask_eqs (d := d) (r₀ := r) S₁ δU δV
    (fun ℓ h => by simp [δU, uEpsDel, uSeries_of_notMem _ (by omega : 0 < r + d * ℓ.val) h])
    (fun ℓ h => by simp [δV, vEpsDel, vSeries_of_mem _ (by omega : 0 < r + d * ℓ.val) h])
  have ⟨_, _, hmask_U'0, hmask_V'0⟩ := colMask_mask_eqs (d := d) (r₀ := r) S₂ δU' δV'
    (fun ℓ h => by simp [δU', uEpsDel, uSeries_of_notMem _ (by omega : 0 < r + d * ℓ.val) h])
    (fun ℓ h => by simp [δV', vEpsDel, vSeries_of_mem _ (by omega : 0 < r + d * ℓ.val) h])
  have hmask_U' : Matrix.diagonal (fun i => 1 - colMask d m S₁ r i) *ᵥ δU' = 0 := by
    rwa [← hmask_r] at hmask_U'0
  have hmask_V' : Matrix.diagonal (colMask d m S₁ r) *ᵥ δV' = 0 := by
    rwa [← hmask_r] at hmask_V'0
  let D := uDel d m u v j S₁
  let D' := uDel d m u v j S₂
  let E := uEps d m u v j S₁
  let E' := uEps d m u v j S₂
  let q := tMul w (Tu *ᵥ X)
  have hV : V = tMul (sampleH m) U := rfl
  have hδV_def : δV = tMul (sampleH m) δU - tShift j D - E := vEpsDel_eq hd hu0 hv0 huv hrd S₁
  have hδV'_def : δV' = tMul (sampleH m) δU' - tShift j D' - E' := vEpsDel_eq hd hu0 hv0 huv hrd S₂
  have huDel_p : D' = tMul (Tu *ᵥ X) U + tMul R D := uDel_pair hd hu0 hv0 huv hrd hmask_u
  have hDelShift : tShift j D' = tMul q V + tMul R (tShift j D) := by
    have hq : tMul q V = tShift j (tMul (Tu *ᵥ X) U) := by
      calc tMul q V = tMul (sampleH m) (tMul w (tMul (Tu *ᵥ X) U)) := by
            simp only [q, hV, tMul_assoc, tMul_comm, tMul_left_comm]
        _ = tShift j (tMul (Tu *ᵥ X) U) := by
            have hHw : tMul (sampleH m) w = tShift j tOne := by
              change tMul (sampleH m) (tShift j (sampleX m)) = _
              rw [tMul_tShift, sampleH_mul_sampleX]
            rw [← tMul_assoc (sampleH m) w, hHw, ← tShift_eq_tMul]
    rw [huDel_p, tShift_add, ← hq, tMul_tShift]
  have hE : E' = tMul R E := by
    cases first
    · simp only [Bool.false_eq_true, ↓reduceIte] at hv_cond
      have h₁ : E = 0 := uEps_of_all_notMem hv0 hv_cond.1
      have h₂ : E' = 0 := uEps_of_all_notMem hv0 hv_cond.2
      rw [h₁, h₂, tMul_zero]
    · simp only [↓reduceIte] at hv_cond
      have h₁ : E = tMul w U := uEps_of_all_mem hd hu0 hv0 huv hrd hv_cond.1
      have h₂ : E' = tMul w (sampleU m Q) := uEps_of_all_mem hd hu0 hv0 huv hrd hv_cond.2
      have hUQ : sampleU m Q = tMul R U := (sampleR_mul_sampleU P Q).symm
      rw [h₁, h₂, hUQ, tMul_left_comm w R]
  have hD : tMul (tInv V 1) (tShift j D) = tMul w (Piu *ᵥ X) := by
    have hi : tInv V 1 = tMul (tInv U 1) X := tInv_sampleV P
    have hp : tMul (tInv U 1) D = Piu *ᵥ X := uDel_solve hd hu0 hv0 huv hrd S₁
    have hwD : tMul X (tShift j D) = tMul w D :=
      (tMul_tShift j X D).trans (tShift_tMul j X D).symm
    rw [hi, tMul_assoc, hwD, tMul_left_comm (tInv U 1) w, hp]
  have hcoord : tMul (tInv U 1) δU - tMul (tInv V 1) δV =
      tMul w (Piu *ᵥ X) + tMul (tInv V 1) E := by
    have hH := tMul_tInv_sampleV_mul_H P δU
    change tMul (tInv V 1) (tMul (sampleH m) δU) = tMul (tInv U 1) δU at hH
    rw [hδV_def, tMul_sub, tMul_sub, hH, hD]
    abel
  have hUtransport (a : Trunc m GridRing) :
      ∃ δR, δU' = tMul δR U + tMul R δU + tMul a U := by
    refine ⟨tMul (δU' - tMul R δU - tMul a U) (tInv U 1), ?_⟩
    rw [tMul_assoc, tInv_tMul U 1 (fun hm' => by rw [hU0 hm', one_mul]), tMul_one]
    abel
  have hVtransport (a b δR : Trunc m GridRing) (hab : a - q = b)
      (he : δU' = tMul δR U + tMul R δU + tMul a U) :
      δV' = tMul δR V + tMul R δV + tMul b V := by
    calc δV' = tMul δR V + tMul R δV + (tMul a V - tMul q V) := by
          rw [hδV'_def, he, hDelShift, hE, hδV_def, hV]
          simp only [tMul_add, tMul_sub, tMul_left_comm (sampleH m) δR,
            tMul_left_comm (sampleH m) R, tMul_left_comm (sampleH m) a]
          abel
      _ = _ := by rw [← sub_tMul, hab]
  cases first
  · simp only [Bool.false_eq_true, ↓reduceIte] at hv_cond ⊢
    have hE₀ : E = 0 := uEps_of_all_notMem hv0 hv_cond.1
    have hX_eq : tMul (tInv U 1) δU - tMul (tInv V 1) δV = tMul w (Piu *ᵥ X) := by
      rw [hcoord, hE₀, tMul_zero, add_zero]
    obtain ⟨δR, he⟩ := hUtransport 0
    have hs := matL_solve_deltaR U V R (colMask d m S₁ r) hU0 hV0 hCr δU δV _ δR δU' δV'
      0 (-q) hδU hδV hX_eq hmask_U' hmask_V' he (hVtransport 0 (-q) δR (zero_sub q) he)
    rw [Matrix.mulVec_zero, sub_zero, Matrix.mulVec_neg, sub_neg_eq_add] at hs
    change δU' = _
    rw [he, hs, zero_tMul, add_zero]
    abel
  · simp only [↓reduceIte] at hv_cond ⊢
    have hE₁ : E = tMul w U := uEps_of_all_mem hd hu0 hv0 huv hrd hv_cond.1
    have hVU : tMul (tInv V 1) U = X := tMul_tInv_sampleV_mul_U P
    have hX_eq : tMul (tInv U 1) δU - tMul (tInv V 1) δV = tMul w ((1 + Piu) *ᵥ X) := by
      rw [hcoord, hE₁, tMul_left_comm (tInv V 1) w, hVU, Matrix.add_mulVec, Matrix.one_mulVec,
        tMul_add]
      abel
    obtain ⟨δR, he⟩ := hUtransport q
    have hs := matL_solve_deltaR U V R (colMask d m S₁ r) hU0 hV0 hCr δU δV _ δR δU' δV'
      q 0 hδU hδV hX_eq hmask_U' hmask_V' he (hVtransport q 0 δR (sub_self q) he)
    rw [Matrix.mulVec_zero, sub_zero] at hs
    change δU' = _
    rw [he, hs]
    abel

private theorem mem_revCuts_iff {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) (ℓ : Fin m)
    {S : Finset ℕ} (hS : IsCutSet N S) :
    (i + d * ℓ.val ∈ revCuts N S) ↔ ((d - i) + d * (m - 1 - ℓ.val) ∈ S) := by
  have hsub : N - (i + d * ℓ.val) = (d - i) + d * (m - 1 - ℓ.val) ∧ i + d * ℓ.val < N := by
    rw [hprof.N_eq]; have hm1 : 1 ≤ m := by have := hprof.three_m; omega
    have h1 := Nat.mul_le_mul_left d ℓ.isLt; rw [Nat.mul_succ] at h1
    have hdm : d * m = d + d * (m - 1) := by
      calc d * m = d * (1 + (m - 1)) := by congr 1; omega
        _ = d + d * (m - 1) := by ring
    have hdl : d * (m - 1 - ℓ.val) + d * ℓ.val = d * (m - 1) := by
      rw [← Nat.mul_add]; congr 1; omega
    omega
  simp only [revCuts, Finset.mem_image]
  exact ⟨fun ⟨x, hxS, hxi⟩ => by
      have := Finset.mem_Ioo.mp (hS hxS)
      rwa [show (d - i) + d * (m - 1 - ℓ.val) = x by omega],
    fun hmem => ⟨_, hmem, by omega⟩⟩

private theorem colMask_apply {d m : ℕ} (S : Finset ℕ) (i : ℕ) (ℓ : Fin m) :
    colMask d m S i ℓ = (colBit d S i ℓ.val : GridRing) := by
  by_cases h : i + d * ℓ.val ∈ S <;> simp [colMask, colBit, cutBit, h]

private theorem colBit_revCuts {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (ℓ : Fin m) {S : Finset ℕ} (hS : IsCutSet N S) :
    colBit d (revCuts N S) i ℓ.val = colBit d S (d - i) (m - 1 - ℓ.val) := by
  simp only [colBit, cutBit, mem_revCuts_iff hprof hi0 hid ℓ hS]

private theorem colBit_rev_pair {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) (ℓ : Fin m) :
    colBit d (revCuts N G') i ℓ.val = colBit d (revCuts N F) i ℓ.val := by
  rw [colBit_revCuts hprof hi0 hid ℓ hprof.hG', colBit_revCuts hprof hi0 hid ℓ hprof.hF]
  exact (hprof.colBit_eq (by omega : 0 < d - i) (by omega : d - i < d)
    (by have := ℓ.isLt; omega : m - 1 - ℓ.val < m)).symm

private theorem colMask_eq_of_offGrid {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    colMask d m F i = colMask d m G' i := by
  funext ℓ
  simp only [colMask_apply, hprof.colBit_eq hi0 hid ℓ.isLt]

private theorem colMask_rev_eq {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d) :
    colMask d m (revCuts N G') i = colMask d m (revCuts N F) i := by
  funext ℓ
  simp only [colMask_apply, colBit_rev_pair hprof hi0 hid ℓ]

private theorem orient_R_eq {N d m p v : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G') :
    let P := sampleCuts d m (orientFirst N d v γ F G').1
    let Q := sampleCuts d m (orientFirst N d v γ F G').2
    let Pb := sampleCuts d m (orientSecond N d v γ F G').1
    let Qb := sampleCuts d m (orientSecond N d v γ F G').2
    sampleR m P Q = sampleR m (sampleCuts d m F) (sampleCuts d m G') ∧
      sampleR m Pb Qb = sampleR m P Q := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hrev := sampleR_eq_rev hd hm hprof.N_eq hprof.hF hprof.hG' hall
  by_cases h1 : γ (v : ZMod d) = 1
  · constructor
    · simp only [orientFirst, h1, ite_true]
    · simpa only [orientFirst, orientSecond, h1, ite_true,
        sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF]
        using hrev.symm
  · constructor
    · simpa only [orientFirst, h1, ite_false,
        sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF]
        using hrev.symm
    · simpa only [orientFirst, orientSecond, h1, ite_false,
        sampleCuts_revCuts hprof.N_eq hprof.hG', sampleCuts_revCuts hprof.N_eq hprof.hF] using hrev

private theorem gamma_active_sign {N d m p i : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hi : γ (i : ZMod d) ≠ 0) :
    γ (i : ZMod d) = 1 ∨ γ (i : ZMod d) = -1 := by
  rcases hprof.γ_vals (i : ZMod d) with h | h | h
  · exact Or.inr h
  · exact (hi h).elim
  · exact Or.inl h

private theorem orient_active_bits {N d m p v i : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hi0 : 0 < i) (hid : i < d)
    (hγv : γ (v : ZMod d) ≠ 0) (hiv : γ (i : ZMod d) = γ (v : ZMod d)) (ℓ : Fin m) :
    colBit d (orientFirst N d v γ F G').1 i ℓ.val = 1 ∧
    colBit d (orientFirst N d v γ F G').2 i ℓ.val = 1 ∧
    colBit d (orientSecond N d v γ F G').1 i ℓ.val = 0 ∧
    colBit d (orientSecond N d v γ F G').2 i ℓ.val = 0 := by
  have hfg := hprof.colBit_eq hi0 hid ℓ.isLt
  have hfgRev := colBit_rev_pair hprof hi0 hid ℓ
  have hr := hprof.colBit_rev hi0 hid ℓ.isLt
  rw [← colBit_revCuts hprof hi0 hid ℓ hprof.hF, hiv] at hr
  rcases hprof.γ_vals (v : ZMod d) with h | h | h
  · have hne : γ (v : ZMod d) ≠ 1 := by omega
    have hf := (hprof.active_colBit hi0 hid ℓ.isLt).2 (hiv.trans h)
    have hRev : colBit d (revCuts N F) i ℓ.val = 1 := by omega
    simpa only [orientFirst, orientSecond, hne, ite_false] using
      And.intro (hfgRev.trans hRev) (And.intro hRev (And.intro hf (hfg.symm.trans hf)))
  · exact (hγv h).elim
  · have hf := (hprof.active_colBit hi0 hid ℓ.isLt).1 (hiv.trans h)
    have hRev : colBit d (revCuts N F) i ℓ.val = 0 := by omega
    simpa only [orientFirst, orientSecond, h, ite_true] using
      And.intro hf (And.intro (hfg.symm.trans hf) (And.intro (hfgRev.trans hRev) hRev))

private theorem orient_mem_v {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hchoice : IsTripleChoice d γ u v r) :
    (∀ ℓ : Fin m, v + d * ℓ.val ∈ (orientFirst N d v γ F G').1) ∧
    (∀ ℓ : Fin m, v + d * ℓ.val ∈ (orientFirst N d v γ F G').2) ∧
    (∀ ℓ : Fin m, v + d * ℓ.val ∉ (orientSecond N d v γ F G').1) ∧
    (∀ ℓ : Fin m, v + d * ℓ.val ∉ (orientSecond N d v γ F G').2) := by
  have hvd : v < d := by have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
  have hbits := orient_active_bits hprof hchoice.2.1 hvd hchoice.2.2.2.2.1 rfl
  have hmem (S : Finset ℕ) (ℓ : Fin m) : colBit d S v ℓ.val = 1 ↔ v + d * ℓ.val ∈ S := by
    by_cases h : v + d * ℓ.val ∈ S <;> simp [colBit, cutBit, h]
  have hnot (S : Finset ℕ) (ℓ : Fin m) : colBit d S v ℓ.val = 0 ↔ v + d * ℓ.val ∉ S := by
    by_cases h : v + d * ℓ.val ∈ S <;> simp [colBit, cutBit, h]
  exact ⟨fun ℓ => (hmem _ ℓ).mp (hbits ℓ).1, fun ℓ => (hmem _ ℓ).mp (hbits ℓ).2.1,
    fun ℓ => (hnot _ ℓ).mp (hbits ℓ).2.2.1, fun ℓ => (hnot _ ℓ).mp (hbits ℓ).2.2.2⟩

/-! ### Mixed derivative identity (`lem:mixed`, `eq:mixed`) -/

set_option maxHeartbeats 600000 in
-- The polynomial coefficient expansion elaborates alongside both oriented boundary systems.
/-- `lem:mixed`, `eq:mixed`: column `j` of the pinned matrix `J^{(r)}` expressed via the
first- and second-comparison response operators `T_u, \bar T_u, T_r, \bar T_r` and projections. -/
theorem lem_mixed {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (j : Fin m) :
    let P := sampleCuts d m (orientFirst N d v γ F G').1
    let Q := sampleCuts d m (orientFirst N d v γ F G').2
    let Pb := sampleCuts d m (orientSecond N d v γ F G').1
    let U := sampleU m P; let V := sampleV m P; let Ub := sampleU m Pb; let Vb := sampleV m Pb
    let R := sampleR m P Q; let X := sampleX m
    let Cu := colMask d m (orientFirst N d v γ F G').1 u
    let Cbu := colMask d m (orientSecond N d v γ F G').1 u
    let Cr := colMask d m (orientFirst N d v γ F G').1 r
    let Cbr := colMask d m (orientSecond N d v γ F G').1 r
    let Tu := matT U V R Cu; let Tbu := matT Ub Vb R Cbu
    let Tr := matT U V R Cr; let Tbr := matT Ub Vb R Cbr
    let Piu := projPi U V Cu; let Pibu := projPi Ub Vb Cbu
    let Pir := projPi U V Cr; let Pibr := projPi Ub Vb Cbr
    let w := tShift j.val X
    let Theta := Tr *ᵥ tMul w ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul w (Tu *ᵥ X)
    let Thetab := Tbr *ᵥ tMul w (Pibu *ᵥ X) + Pibr *ᵥ tMul w (Tbu *ᵥ X)
    (fun ℓ : Fin m => pinnedMatrix N d m u v r γ F G' ℓ j) =
      -tMul (tMul U Ub) (Theta - Thetab + tMul w ((Tu - Tbu) *ᵥ X)) := by
  intro P Q Pb U V Ub Vb R X Cu Cbu Cr Cbr Tu Tbu Tr Tbr Piu Pibu Pir Pibr w Theta Thetab
  have hN := hprof.N_eq; have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hNpos : 0 < N := by rw [hN]; exact Nat.mul_pos hd hm
  have hu0 := hchoice.1; have hv0 := hchoice.2.1
  have huv := hchoice.2.2.1; have hrd := hchoice.2.2.2.1
  have hud : u < d := by omega
  have hr0 : 0 < r := by omega
  set S₁ := (orientFirst N d v γ F G').1; set S₂ := (orientFirst N d v γ F G').2
  set S₁b := (orientSecond N d v γ F G').1; set S₂b := (orientSecond N d v γ F G').2
  set Qb := sampleCuts d m S₂b
  have hγv := gamma_active_sign hprof hchoice.2.2.2.2.1
  have hR_rev : sampleR m Pb Qb = R := (orient_R_eq hprof hall).2
  have hmask_pair : ∀ i, 0 < i → i < d →
      colMask d m S₁ i = colMask d m S₂ i ∧ colMask d m S₁b i = colMask d m S₂b i :=
    fun i hi0 hid => by
      rcases hγv with h | h
      · simp only [S₁, S₂, S₁b, S₂b, orientFirst, orientSecond, h, ite_true]
        exact ⟨colMask_eq_of_offGrid hprof hi0 hid, colMask_rev_eq hprof hi0 hid⟩
      · have hne : γ (v : ZMod d) ≠ 1 := by rw [h]; norm_num
        simp only [S₁, S₂, S₁b, S₂b, orientFirst, orientSecond, hne, ite_false]
        exact ⟨colMask_rev_eq hprof hi0 hid, colMask_eq_of_offGrid hprof hi0 hid⟩
  have ⟨hv1, hv2, hv1b, hv2b⟩ := orient_mem_v hprof hchoice
  have hED1 := uEpsDel_pair (j := j.val) hd hu0 hv0 huv hrd
    (hmask_pair u hu0 hud).1 (hmask_pair r hr0 hrd).1 true ⟨hv1, hv2⟩
  have hED2 := uEpsDel_pair (j := j.val) hd hu0 hv0 huv hrd
    (hmask_pair u hu0 hud).2 (hmask_pair r hr0 hrd).2 false ⟨hv1b, hv2b⟩
  simp only [↓reduceIte, Bool.false_eq_true] at hED1 hED2
  rw [hR_rev] at hED2
  have huD2 : uDel d m u v j.val S₂b = tMul (Tbu *ᵥ X) Ub + tMul R (uDel d m u v j.val S₁b) := by
    have h : uDel d m u v j.val S₂b =
        tMul (matT Ub Vb (sampleR m Pb Qb) Cbu *ᵥ X) Ub +
          tMul (sampleR m Pb Qb) (uDel d m u v j.val S₁b) :=
      uDel_pair hd hu0 hv0 huv hrd (hmask_pair u hu0 hud).2
    rwa [hR_rev] at h
  have huE1 : uEps d m u v j.val S₁ = tMul w U := uEps_of_all_mem hd hu0 hv0 huv hrd hv1
  have huE2 : uEps d m u v j.val S₂ = tMul w (sampleU m Q) :=
    uEps_of_all_mem hd hu0 hv0 huv hrd hv2
  have huE1b : uEps d m u v j.val S₁b = 0 := uEps_of_all_notMem hv0 hv1b
  have huE2b : uEps d m u v j.val S₂b = 0 := uEps_of_all_notMem hv0 hv2b
  have hUQ : sampleU m Q = tMul R U := (sampleR_mul_sampleU P Q).symm
  have hUbQb : sampleU m Qb = tMul R Ub := by rw [← hR_rev]; exact (sampleR_mul_sampleU Pb Qb).symm
  funext ℓ
  have hrem0 : 0 < N - r - d * ℓ.val := by
    rw [hN]; have := Nat.mul_le_mul_left d ℓ.isLt; rw [Nat.mul_succ] at this; omega
  have hv0' : 0 < v + d * j.val := by omega
  have hNsub : N - (N - r - d * ℓ.val) = r + d * ℓ.val := by omega
  have hp_eq : pinnedMatrix N d m u v r γ F G' ℓ j = (γ (v : ZMod d) : GridRing) *
      (evalDual d m (Nat.toPNat (v + d * j.val) hv0') (Nat.toPNat u hu0)
        (MvPolynomial.pderiv (Nat.toPNat (N - r - d * ℓ.val) hrem0)
          (signedChi N F - signedChi N G'))).c12 := by
    simp only [pinnedMatrix, Matrix.of_apply, pinnedEntry, deltaChi,
      pderivNat_intCast_mul, map_mul, map_intCast]
    rw [evalDual_eq]
    simp only [pderivNat, dite_eq_left hrem0, dite_eq_left hu0, dite_eq_left hv0']
    rw [pderiv_comm_lam (Nat.toPNat (N - r - d * ℓ.val) hrem0) (Nat.toPNat u hu0),
      pderiv_comm_lam (Nat.toPNat (N - r - d * ℓ.val) hrem0) (Nat.toPNat (v + d * j.val) hv0')]
  have hgrad (S : Finset ℕ) (hS : IsCutSet N S) :
      MvPolynomial.pderiv ((N - r - d * ℓ.val).toPNat hrem0) (signedChi N S) =
        ∑ a ∈ Finset.range (r + d * ℓ.val + 1),
          uSeries hgen S a * uSeries hgen (revCuts N S) (r + d * ℓ.val - a) := by
    have h := pderiv_signedChi_eq_uSeries_mul hNpos hS hrem0 (by omega)
    rw [hNsub] at h
    exact h
  rw [hp_eq, map_sub, hgrad F hprof.hF, hgrad G' hprof.hG', map_sub, map_sum, map_sum]
  set h := hDual d m u v j.val
  have hsum_eval : ∀ (A B : Finset ℕ),
      (∑ a ∈ Finset.range (r + d * ℓ.val + 1),
        evalDual d m (Nat.toPNat (v + d * j.val) hv0') (Nat.toPNat u hu0)
          (uSeries hgen A a * uSeries hgen B (r + d * ℓ.val - a))) =
      ∑ a ∈ Finset.range (r + d * ℓ.val + 1), uSeries h A a * uSeries h B (r + d * ℓ.val - a) :=
    fun A B => Finset.sum_congr rfl fun _ _ => by
      rw [map_mul, evalDual_uSeries hu0 hv0, evalDual_uSeries hu0 hv0]
  rw [hsum_eval F (revCuts N F), hsum_eval G' (revCuts N G'), dual2_sub_c12,
    dual2_sum_c12, dual2_sum_c12]
  have horient_sum :
      (γ (v : ZMod d) : GridRing) *
        ((∑ a ∈ Finset.range (r + d * ℓ.val + 1),
            (uSeries h F a * uSeries h (revCuts N F) (r + d * ℓ.val - a)).c12) -
          ∑ a ∈ Finset.range (r + d * ℓ.val + 1),
            (uSeries h G' a * uSeries h (revCuts N G') (r + d * ℓ.val - a)).c12) =
      (∑ a ∈ Finset.range (r + d * ℓ.val + 1),
          (uSeries h S₁ a * uSeries h S₂b (r + d * ℓ.val - a)).c12) -
        ∑ a ∈ Finset.range (r + d * ℓ.val + 1),
          (uSeries h S₂ a * uSeries h S₁b (r + d * ℓ.val - a)).c12 := by
    rcases hγv with h1 | h1
    · simp [S₁, S₂, S₁b, S₂b, orientFirst, orientSecond, h1]
    · simp only [S₁, S₂, S₁b, S₂b, orientFirst, orientSecond, h1, show (-1 : ℤ) ≠ 1 by decide,
        ite_false, Int.cast_neg, Int.cast_one]
      have hrefl : ∀ (A B : Finset ℕ),
          ∑ a ∈ Finset.range (r + d * ℓ.val + 1),
            (uSeries h A a * uSeries h B (r + d * ℓ.val - a)).c12 =
          ∑ a ∈ Finset.range (r + d * ℓ.val + 1),
            (uSeries h B a * uSeries h A (r + d * ℓ.val - a)).c12 := fun A B => by
        refine Finset.sum_bij (fun a _ => r + d * ℓ.val - a)
          (fun a ha => Finset.mem_range.mpr (by have := Finset.mem_range.mp ha; omega))
          (fun a₁ h₁ a₂ h₂ heq => by
            have := Finset.mem_range.mp h₁; have := Finset.mem_range.mp h₂; omega)
          (fun b hb => ⟨r + d * ℓ.val - b,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le _ _)),
            Nat.sub_sub_self (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))⟩)
          (fun a ha => by
            have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
            rw [Nat.sub_sub_self ha', mul_comm])
      rw [hrefl G' (revCuts N G'), hrefl F (revCuts N F)]; ring
  have hexpand : ∀ (A B : Finset ℕ),
      ∑ a ∈ Finset.range (r + d * ℓ.val + 1),
        (uSeries h A a * uSeries h B (r + d * ℓ.val - a)).c12 =
      (tMul (sampleU m (sampleCuts d m A)) (uEpsDel d m u v r j.val B) +
        tMul (uEps d m u v j.val A) (uDel d m u v j.val B) +
        tMul (uDel d m u v j.val A) (uEps d m u v j.val B) +
        tMul (uEpsDel d m u v r j.val A) (sampleU m (sampleCuts d m B))) ℓ := fun A B => by
    have hmA := fun i hi => uSeries_hDual_mod (m := m) (j := j.val) hu0 hv0 huv hrd A i hi
    simp only [dual2_mul_c12, Finset.sum_add_distrib, Pi.add_apply]
    rw [sum_mod_mul_of_add hd hd (zero_add r) hrd
        (fun a => (uSeries h A a).c0) (fun a => (uSeries h B a).c12)
        (fun i hi hm' => (hmA i hi).1 hm')
        (sampleU m (sampleCuts d m A)) (uEpsDel d m u v r j.val B)
        (fun a => by rw [zero_add]; exact (uSeries_hDual_c0 hd A a).symm) (fun _ => rfl) ℓ,
      sum_mod_mul_of_add hd (by omega : v < d) (by omega : v + u = r) hrd
        (fun a => (uSeries h A a).c1) (fun a => (uSeries h B a).c2)
        (fun i hi hm' => (hmA i hi).2.1 hm')
        (uEps d m u v j.val A) (uDel d m u v j.val B) (fun _ => rfl) (fun _ => rfl) ℓ,
      sum_mod_mul_of_add hd hud huv hrd
        (fun a => (uSeries h A a).c2) (fun a => (uSeries h B a).c1)
        (fun i hi hm' => (hmA i hi).2.2.1 hm')
        (uDel d m u v j.val A) (uEps d m u v j.val B) (fun _ => rfl) (fun _ => rfl) ℓ,
      sum_mod_mul_of_add hd hrd (add_zero r) hrd
        (fun a => (uSeries h A a).c12) (fun a => (uSeries h B a).c0)
        (fun i hi hm' => (hmA i hi).2.2.2 hm')
        (uEpsDel d m u v r j.val A) (sampleU m (sampleCuts d m B))
        (fun _ => rfl) (fun a => by rw [zero_add]; exact (uSeries_hDual_c0 hd B a).symm) ℓ]
  rw [horient_sum, hexpand S₁ S₂b, hexpand S₂ S₁b]
  have hfinal :
      (tMul U (uEpsDel d m u v r j.val S₂b) +
          tMul (uEps d m u v j.val S₁) (uDel d m u v j.val S₂b) +
          tMul (uDel d m u v j.val S₁) (uEps d m u v j.val S₂b) +
          tMul (uEpsDel d m u v r j.val S₁) (sampleU m Qb)) -
        (tMul (sampleU m Q) (uEpsDel d m u v r j.val S₁b) +
          tMul (uEps d m u v j.val S₂) (uDel d m u v j.val S₁b) +
          tMul (uDel d m u v j.val S₂) (uEps d m u v j.val S₁b) +
          tMul (uEpsDel d m u v r j.val S₂) Ub) =
      -tMul (tMul U Ub) (Theta - Thetab + tMul w ((Tu - Tbu) *ᵥ X)) := by
    have hE : uEpsDel d m u v r j.val S₂ =
        tMul R (uEpsDel d m u v r j.val S₁) + tMul (tMul w (Tu *ᵥ X)) U + tMul Theta U :=
      hED1
    have hEb : uEpsDel d m u v r j.val S₂b =
        tMul R (uEpsDel d m u v r j.val S₁b) + tMul Thetab Ub :=
      hED2
    rw [hE, hEb, huD2, huE1, huE2, huE1b, huE2b, hUQ, hUbQb]
    simp only [Matrix.sub_mulVec, tMul_zero, add_zero, tMul_add, tMul_sub,
      tMul_assoc, tMul_comm, tMul_left_comm]
    abel
  simpa only [Pi.sub_apply] using congrFun hfinal ℓ

/-! ### First changing diagonal (`prop:diagonal`, `eq:diagonal`) -/

/-- A truncated series vanishes below index `s`: `v ℓ = 0` for `ℓ < s`. -/
def VecVanishesBelow {m : ℕ} {A : Type*} [CommRing A] (v : Trunc m A) (s : ℕ) : Prop :=
  ∀ ℓ : Fin m, ℓ.val < s → v ℓ = 0

private theorem vanishesBelow_zero_of_isLowerTri {m : ℕ} {A : Type*} [CommRing A]
    {M : Matrix (Fin m) (Fin m) A} (h : IsLowerTri M) : VanishesBelow M 0 :=
  fun i j hij => h i j (by simpa using hij)

private theorem vecVanishesBelow_mulVec {m : ℕ} {A : Type*} [CommRing A]
    {M : Matrix (Fin m) (Fin m) A} {v : Trunc m A} {k s : ℕ}
    (hM : VanishesBelow M k) (hv : VecVanishesBelow v s) :
    VecVanishesBelow (M *ᵥ v) (s + k) ∧ ∀ hsk : s + k < m,
      (M *ᵥ v) ⟨s + k, hsk⟩ = M ⟨s + k, hsk⟩ ⟨s, by omega⟩ * v ⟨s, by omega⟩ := by
  constructor
  · intro ℓ hℓ
    rw [Matrix.mulVec, dotProduct]
    exact Finset.sum_eq_zero fun a _ => by
      by_cases has : a.val < s
      · rw [hv a has, mul_zero]
      · rw [hM ℓ a (by omega), zero_mul]
  · intro hsk
    rw [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_single (⟨s, by omega⟩ : Fin m)
    · intro a _ ha
      have : a.val ≠ s := fun h => ha (Fin.ext h)
      by_cases has : a.val < s
      · rw [hv a has, mul_zero]
      · rw [hM ⟨s + k, hsk⟩ a (by dsimp only; omega), zero_mul]
    · intro h
      exact (h (Finset.mem_univ _)).elim

private theorem vecVanishesBelow_tMul {m : ℕ} {A : Type*} [CommRing A]
    {f g : Trunc m A} {r s : ℕ} (hf : VecVanishesBelow f r) (hg : VecVanishesBelow g s) :
    VecVanishesBelow (tMul f g) (r + s) ∧ ∀ hrs : r + s < m,
      tMul f g ⟨r + s, hrs⟩ = f ⟨r, by omega⟩ * g ⟨s, by omega⟩ := by
  constructor
  · intro ℓ hℓ
    unfold tMul
    exact Finset.sum_eq_zero fun a _ => by
      by_cases haℓ : a.val ≤ ℓ.val
      · rw [dite_eq_left haℓ]
        by_cases has : a.val < s
        · rw [hg a has, mul_zero]
        · rw [hf ⟨ℓ.val - a.val, by omega⟩ (by dsimp only; omega), zero_mul]
      · rw [dite_eq_right haℓ]
  · intro hrs
    unfold tMul
    rw [Finset.sum_eq_single (⟨s, by omega⟩ : Fin m)]
    · simp [Nat.le_add_left s r]
    · intro a _ ha
      have : a.val ≠ s := fun h => ha (Fin.ext h)
      by_cases haℓ : a.val ≤ r + s
      · rw [dite_eq_left haℓ]
        by_cases has : a.val < s
        · rw [hg a has, mul_zero]
        · rw [hf ⟨r + s - a.val, by omega⟩ (by dsimp only; omega), zero_mul]
      · rw [dite_eq_right haℓ]
    · intro h
      exact (h (Finset.mem_univ _)).elim

private theorem vecVanishesBelow_tShift {m : ℕ} {A : Type*} [CommRing A] (j : ℕ)
    {v : Trunc m A} {s : ℕ} (hv : VecVanishesBelow v s) :
    VecVanishesBelow (tShift j v) (j + s) ∧
      ∀ hjs : j + s < m, tShift j v ⟨j + s, hjs⟩ = v ⟨s, by omega⟩ := by
  refine ⟨fun ℓ hℓ => ?_, fun hjs => ?_⟩
  · unfold tShift
    by_cases hj : j ≤ ℓ.val
    · rw [dite_eq_left hj]; exact hv ⟨ℓ.val - j, by omega⟩ (by dsimp only; omega)
    · rw [dite_eq_right hj]
  · unfold tShift; rw [dite_eq_left (Nat.le_add_right j s)]; congr 1; ext; simp

private theorem colMask_neutral_eq {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) {i : ℕ} (hi0 : 0 < i) (hid : i < d)
    (hγi : γ (i : ZMod d) = 0) : colMask d m F i = colMask d m (revCuts N G') i := by
  funext ℓ
  have hrev := hprof.colBit_rev hi0 hid ℓ.isLt
  rw [← colBit_revCuts hprof hi0 hid ℓ hprof.hF,
    ← colBit_rev_pair hprof hi0 hid ℓ, hγi, sub_eq_zero] at hrev
  simp only [colMask_apply, hrev]

private theorem orient_colMask_neutral {N d m p v : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ)
    {i : ℕ} (hi0 : 0 < i) (hid : i < d) (hγi : γ (i : ZMod d) = 0) :
    colMask d m (orientFirst N d v γ F G').1 i = colMask d m F i ∧
    colMask d m (orientSecond N d v γ F G').1 i = colMask d m F i := by
  have hne := colMask_neutral_eq hprof hi0 hid hγi
  by_cases hv : γ (v : ZMod d) = 1
  · exact ⟨by simp only [orientFirst, hv, ite_true],
      by simpa only [orientSecond, hv, ite_true] using hne.symm⟩
  · exact ⟨by simpa only [orientFirst, hv, ite_false] using hne.symm,
      by simp only [orientSecond, hv, ite_false]⟩

private theorem colMask_active_orient {N d m p u v r : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hchoice : IsTripleChoice d γ u v r)
    (huv_act : γ (u : ZMod d) = γ (v : ZMod d)) :
    colMask d m (orientFirst N d v γ F G').1 u = (fun _ => 1) ∧
    colMask d m (orientSecond N d v γ F G').1 u = (fun _ => 0) := by
  have hud : u < d := by have := hchoice.2.2.1; have := hchoice.2.2.2.1; omega
  have hbits := orient_active_bits hprof hchoice.1 hud hchoice.2.2.2.2.1 huv_act
  constructor <;> funext ℓ
  · rw [colMask_apply, (hbits ℓ).1, Int.cast_one]
  · rw [colMask_apply, (hbits ℓ).2.2.1, Int.cast_zero]

private theorem matT_leading_apply {m j k : ℕ} (U V R : Trunc m GridRing) (C : Fin m → GridRing)
    (hU : ∀ hm : 0 < m, U ⟨0, hm⟩ = 1) (hV : ∀ hm : 0 < m, V ⟨0, hm⟩ = 1)
    (hC : ∀ i, C i * C i = C i) (hK : VanishesBelow (comm (Matrix.diagonal C) (mulMat R)) k)
    (hjk : j + k < m) :
    matT U V R C ⟨j + k, hjk⟩ ⟨j, by omega⟩ =
      R ⟨k, by omega⟩ * (C ⟨j + k, hjk⟩ - C ⟨j, by omega⟩) := by
  exact (matT_leadingDiag_of_comm U V R C hU hV hC hK
    (i := ⟨j + k, hjk⟩) (j := ⟨j, by omega⟩) rfl).trans (diag_comm_mulMat_diag C R hjk)

set_option maxHeartbeats 600000 in
-- Elaborating the five leading coefficients in the two oriented systems exceeds the default.
/-- `prop:diagonal`, `eq:diagonal`: when `R_h * δ_i(j, h) = 0` for all `0 < h < k` and off-grid
columns `0 < i < d` (in particular when `k` is the first supported change), every subdiagonal of
`J^{(r)}` of displacement `< k` vanishes, and the `k`-th subdiagonal is `-R_k Λ_{r, k, j}`. -/
theorem prop_diagonal {N d m p u v r k : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hall : AllGridEq N d F G')
    (hchoice : IsTripleChoice d γ u v r) (hγr : γ (r : ZMod d) = 0)
    (hbelow : ∀ h : ℕ, 0 < h → h < k →
      ∀ i, 0 < i → i < d → ∀ j (hj : j + h < m),
        sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨h, by omega⟩ *
          (colDelta d F i j h : GridRing) = 0) :
    VanishesBelow (pinnedMatrix N d m u v r γ F G') k ∧
      ∀ j : ℕ, ∀ hjk : j + k < m,
        pinnedMatrix N d m u v r γ F G' ⟨j + k, hjk⟩ ⟨j, by omega⟩ =
          -sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨k, by omega⟩ *
            MvPolynomial.C (selector d γ F u r k j : ℚ) := by
  have hm : 0 < m := by have := hprof.three_m; omega
  have hu0 := hchoice.1; have huv := hchoice.2.2.1; have hrd := hchoice.2.2.2.1
  have hud : u < d := by omega
  have hr0 : 0 < r := by omega
  set S₁ := (orientFirst N d v γ F G').1; set S₂ := (orientFirst N d v γ F G').2
  set S₁b := (orientSecond N d v γ F G').1
  set P := sampleCuts d m S₁; set Q := sampleCuts d m S₂; set Pb := sampleCuts d m S₁b
  set U := sampleU m P; set V := sampleV m P; set Ub := sampleU m Pb; set Vb := sampleV m Pb
  set R := sampleR m P Q; set X := sampleX m
  set Cu := colMask d m S₁ u; set Cbu := colMask d m S₁b u
  set Cr := colMask d m S₁ r; set Cbr := colMask d m S₁b r
  set Tu := matT U V R Cu; set Tbu := matT Ub Vb R Cbu
  set Tr := matT U V R Cr; set Tbr := matT Ub Vb R Cbr
  set Piu := projPi U V Cu; set Pibu := projPi Ub Vb Cbu
  set Pir := projPi U V Cr; set Pibr := projPi Ub Vb Cbr
  have hU0 : ∀ hm' : 0 < m, U ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero P hm'
  have hV0 : ∀ hm' : 0 < m, V ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero P hm'
  have hUb0 : ∀ hm' : 0 < m, Ub ⟨0, hm'⟩ = 1 := fun hm' => sampleU_zero Pb hm'
  have hVb0 : ∀ hm' : 0 < m, Vb ⟨0, hm'⟩ = 1 := fun hm' => sampleV_zero Pb hm'
  have hIdem : ∀ S i (ℓ : Fin m), colMask d m S i ℓ * colMask d m S i ℓ = colMask d m S i ℓ :=
    fun _ _ _ => by unfold colMask; split_ifs <;> simp
  have hR_eq : R = sampleR m (sampleCuts d m F) (sampleCuts d m G') := (orient_R_eq hprof hall).1
  have hCr_eq : Cr = colMask d m F r ∧ Cbr = colMask d m F r :=
    orient_colMask_neutral (v := v) hprof hr0 hrd hγr
  have hCr_same : Cr = Cbr := hCr_eq.1.trans hCr_eq.2.symm
  have hC_diff_r : ∀ a b : Fin m,
      Cr a - Cr b = (colBit d F r a.val - colBit d F r b.val : GridRing) := fun a b => by
    rw [hCr_eq.1]; simp only [colMask, colBit, cutBit]; split_ifs <;> norm_num
  have hC_diff_u : ∀ a b : Fin m,
      (Cu a - Cu b = (colBit d F u a.val - colBit d F u b.val : GridRing)) ∧
      (Cbu a - Cbu b = (colBit d F u a.val - colBit d F u b.val : GridRing)) := fun a b => by
    rcases hchoice.2.2.2.2.2 with hu0' | huv'
    · have hCu_eq : Cu = colMask d m F u ∧ Cbu = colMask d m F u :=
        orient_colMask_neutral (v := v) hprof hu0 hud hu0'
      rw [hCu_eq.1, hCu_eq.2]; simp only [colMask, colBit, cutBit]
      constructor <;> split_ifs <;> norm_num
    · obtain ⟨(h1 : Cu = fun _ => 1), (h2 : Cbu = fun _ => 0)⟩ :=
        colMask_active_orient hprof hchoice huv'
      have hγu := gamma_active_sign (i := u) hprof (by rw [huv']; exact hchoice.2.2.2.2.1)
      have hF0 : (colBit d F u a.val - colBit d F u b.val : GridRing) = 0 := by
        rcases hγu with hu1 | hu1
        · rw [(hprof.active_colBit hu0 hud a.isLt).1 hu1,
            (hprof.active_colBit hu0 hud b.isLt).1 hu1]; norm_num
        · rw [(hprof.active_colBit hu0 hud a.isLt).2 hu1,
            (hprof.active_colBit hu0 hud b.isLt).2 hu1]; norm_num
      simp only [h1, h2, sub_self, hF0, and_self]
  have hcomm_van (i : ℕ) (hi : 0 < i) (hid : i < d) (C : Fin m → GridRing)
      (hC : ∀ a b : Fin m, C a - C b = (colBit d F i a.val - colBit d F i b.val : GridRing)) :
      VanishesBelow (comm (Matrix.diagonal C) (mulMat R)) k := by
    intro a b hab
    rw [diag_comm_mulMat]
    by_cases hba : b.val ≤ a.val
    · rw [dite_eq_left hba]
      by_cases heq : a = b
      · simp [heq]
      · have hne : a.val ≠ b.val := fun e => heq (Fin.ext e)
        have hadd : b.val + (a.val - b.val) = a.val := Nat.add_sub_of_le hba
        have hh := hbelow (a.val - b.val) (by omega) (by omega) i hi hid b.val
          (by rw [hadd]; exact a.isLt)
        simpa only [colDelta, hadd, Int.cast_sub, hC a b, hR_eq] using hh
    · rw [dite_eq_right hba]
  have hK_Cr := hcomm_van r hr0 hrd Cr hC_diff_r
  have hK_Cbr : VanishesBelow (comm (Matrix.diagonal Cbr) (mulMat R)) k := by
    rw [← hCr_same]; exact hK_Cr
  have hK_Cu := hcomm_van u hu0 hud Cu (fun a b => (hC_diff_u a b).1)
  have hK_Cbu := hcomm_van u hu0 hud Cbu (fun a b => (hC_diff_u a b).2)
  have hTr_van : VanishesBelow Tr k :=
    matT_vanishesBelow_of_comm U V R Cr hU0 hV0 (hIdem S₁ r) hK_Cr
  have hTbr_van : VanishesBelow Tbr k :=
    matT_vanishesBelow_of_comm Ub Vb R Cbr hUb0 hVb0 (hIdem S₁b r) hK_Cbr
  have hTu_van : VanishesBelow Tu k :=
    matT_vanishesBelow_of_comm U V R Cu hU0 hV0 (hIdem S₁ u) hK_Cu
  have hTbu_van : VanishesBelow Tbu k :=
    matT_vanishesBelow_of_comm Ub Vb R Cbu hUb0 hVb0 (hIdem S₁b u) hK_Cbu
  have hX0 : X ⟨0, hm⟩ = 1 := tInv_zero hm (sampleH m) 1
  have hPi_tri : ∀ (U₀ V₀ : Trunc m GridRing) (C₀ : Fin m → GridRing),
      IsLowerTri (projPi U₀ V₀ C₀) := fun _ _ _ =>
    isLowerTri_mul (isLowerTri_mul (isLowerTri_mulMat _) (isLowerTri_diagonal _))
      (isUnitri_invUnitri _).1
  have hvb0 : ∀ (v₀ : Trunc m GridRing), VecVanishesBelow v₀ 0 :=
    fun _ _ h => absurd h (Nat.not_lt_zero _)
  have hcol_analysis : ∀ j : Fin m,
      let w := tShift j.val X
      let Z := Tr *ᵥ tMul w ((1 + Piu) *ᵥ X) - (1 - Pir) *ᵥ tMul w (Tu *ᵥ X) -
        (Tbr *ᵥ tMul w (Pibu *ᵥ X) + Pibr *ᵥ tMul w (Tbu *ᵥ X)) + tMul w ((Tu - Tbu) *ᵥ X)
      VecVanishesBelow Z (j.val + k) ∧ ∀ hjk : j.val + k < m, Z ⟨j.val + k, hjk⟩ =
        sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨k, by omega⟩ *
          MvPolynomial.C (selector d γ F u r k j.val : ℚ) := by
    intro j w Z
    have hw_van : VecVanishesBelow w j.val :=
      (vecVanishesBelow_tShift j.val (hvb0 X)).1
    have hw_at : w j = 1 := by
      simpa only [Nat.add_zero, hX0] using (vecVanishesBelow_tShift j.val (hvb0 X)).2 j.isLt
    have h1Piu_at : ((1 + Piu) *ᵥ X) ⟨0, hm⟩ = 1 + Cu ⟨0, hm⟩ := by
      have h := (vecVanishesBelow_mulVec (vanishesBelow_zero_of_isLowerTri
        (isLowerTri_add isLowerTri_one (hPi_tri U V Cu))) (hvb0 X)).2 hm
      simp only [Matrix.add_apply, Matrix.one_apply, ite_true, projPi_diag, hX0, mul_one] at h
      exact h
    have hPibu_at : (Pibu *ᵥ X) ⟨0, hm⟩ = Cbu ⟨0, hm⟩ := by
      have h := (vecVanishesBelow_mulVec (vanishesBelow_zero_of_isLowerTri
        (hPi_tri Ub Vb Cbu)) (hvb0 X)).2 hm
      simp only [projPi_diag, hX0, mul_one] at h; exact h
    have hw1Piu := vecVanishesBelow_tMul hw_van (hvb0 ((1 + Piu) *ᵥ X))
    have hwPibu := vecVanishesBelow_tMul hw_van (hvb0 (Pibu *ᵥ X))
    have hTuX := vecVanishesBelow_mulVec hTu_van (hvb0 X)
    have hTbuX := vecVanishesBelow_mulVec hTbu_van (hvb0 X)
    have hwTu := vecVanishesBelow_tMul hw_van hTuX.1
    have hwTbu := vecVanishesBelow_tMul hw_van hTbuX.1
    have hDiff : VecVanishesBelow ((Tu - Tbu) *ᵥ X) (0 + k) := fun ℓ hℓ => by
      rw [Matrix.sub_mulVec, Pi.sub_apply, hTuX.1 ℓ hℓ, hTbuX.1 ℓ hℓ, sub_self]
    have hwDiff := vecVanishesBelow_tMul hw_van hDiff
    have hTr_term := vecVanishesBelow_mulVec hTr_van hw1Piu.1
    have hTbr_term := vecVanishesBelow_mulVec hTbr_van hwPibu.1
    have hPitr : IsLowerTri (1 - Pir) := isLowerTri_sub isLowerTri_one (hPi_tri U V Cr)
    have hPibt : IsLowerTri Pibr := hPi_tri Ub Vb Cbr
    have h1Pir_term := vecVanishesBelow_mulVec (vanishesBelow_zero_of_isLowerTri hPitr) hwTu.1
    have hPibr_term := vecVanishesBelow_mulVec (vanishesBelow_zero_of_isLowerTri hPibt) hwTbu.1
    constructor
    · simp only [Nat.zero_add, Nat.add_zero] at hTr_term hTbr_term h1Pir_term hPibr_term hwDiff
      intro ℓ hℓ
      simp only [Z, Pi.add_apply, Pi.sub_apply, hTr_term.1 ℓ hℓ, hTbr_term.1 ℓ hℓ,
        h1Pir_term.1 ℓ hℓ, hPibr_term.1 ℓ hℓ, hwDiff.1 ℓ hℓ]
      ring
    · intro hjk
      have hk_m : k < m := (Nat.le_add_left k j.val).trans_lt hjk
      have hT1 := hTr_term.2 (by omega : j.val + 0 + k < m)
      have hT2 := hTbr_term.2 (by omega : j.val + 0 + k < m)
      have hT3 := h1Pir_term.2 (by omega : j.val + (0 + k) + 0 < m)
      have hT4 := hPibr_term.2 (by omega : j.val + (0 + k) + 0 < m)
      have hT5 := hwDiff.2 (by omega : j.val + (0 + k) < m)
      have hw1 := hw1Piu.2 (by omega : j.val + 0 < m)
      have hw2 := hwPibu.2 (by omega : j.val + 0 < m)
      have hw3 := hwTu.2 (by omega : j.val + (0 + k) < m)
      have hw4 := hwTbu.2 (by omega : j.val + (0 + k) < m)
      have hTu_k := hTuX.2 (by omega : 0 + k < m)
      have hTbu_k := hTbuX.2 (by omega : 0 + k < m)
      simp only [Nat.add_zero, Nat.zero_add] at hT1 hT2 hT3 hT4 hT5 hw1 hw2 hw3 hw4 hTu_k hTbu_k
      have hfinj : (⟨j.val, by omega⟩ : Fin m) = j := Fin.ext rfl
      rw [hfinj, hw_at, one_mul] at hw1 hw2 hw3 hw4 hT5
      rw [h1Piu_at] at hw1; rw [hPibu_at] at hw2; rw [hfinj] at hT1 hT2
      rw [hw1] at hT1; rw [hw2] at hT2
      rw [hw3, hTu_k, hX0, mul_one] at hT3; rw [hw4, hTbu_k, hX0, mul_one] at hT4
      simp only [Matrix.sub_mulVec, Pi.sub_apply, hTu_k, hTbu_k, hX0, mul_one] at hT5
      have hTr_d : Tr ⟨j.val + k, hjk⟩ j = R ⟨k, hk_m⟩ * (Cr ⟨j.val + k, hjk⟩ - Cr j) :=
        matT_leading_apply U V R Cr hU0 hV0 (hIdem S₁ r) hK_Cr hjk
      have hTbr_d : Tbr ⟨j.val + k, hjk⟩ j = R ⟨k, hk_m⟩ * (Cbr ⟨j.val + k, hjk⟩ - Cbr j) :=
        matT_leading_apply Ub Vb R Cbr hUb0 hVb0 (hIdem S₁b r) hK_Cbr hjk
      have hk0 : 0 + k < m := by simpa only [Nat.zero_add] using hk_m
      have hTu_d : Tu ⟨k, hk_m⟩ ⟨0, hm⟩ = R ⟨k, hk_m⟩ * (Cu ⟨k, hk_m⟩ - Cu ⟨0, hm⟩) := by
        simpa only [Nat.zero_add] using
          matT_leading_apply (j := 0) U V R Cu hU0 hV0 (hIdem S₁ u) hK_Cu hk0
      have hTbu_d : Tbu ⟨k, hk_m⟩ ⟨0, hm⟩ = R ⟨k, hk_m⟩ * (Cbu ⟨k, hk_m⟩ - Cbu ⟨0, hm⟩) := by
        simpa only [Nat.zero_add] using
          matT_leading_apply (j := 0) Ub Vb R Cbu hUb0 hVb0 (hIdem S₁b u) hK_Cbu hk0
      have hCu_abs : 1 + Cu ⟨0, hm⟩ - Cbu ⟨0, hm⟩ = ((1 + |γ (u : ZMod d)| : ℤ) : GridRing) := by
        rcases hchoice.2.2.2.2.2 with hu0' | huv'
        · have hCu_eq : Cu = colMask d m F u ∧ Cbu = colMask d m F u :=
            orient_colMask_neutral (v := v) hprof hu0 hud hu0'
          have hsame : Cu = Cbu := hCu_eq.1.trans hCu_eq.2.symm
          rw [hsame, hu0', abs_zero]; norm_num
        · obtain ⟨(h1 : Cu = fun _ => 1), (h2 : Cbu = fun _ => 0)⟩ :=
            colMask_active_orient hprof hchoice huv'
          have hγu : |γ (u : ZMod d)| = 1 := by
            rw [huv']
            rcases gamma_active_sign hprof hchoice.2.2.2.2.1 with h | h <;> simp [h]
          rw [congrFun h1 ⟨0, hm⟩, congrFun h2 ⟨0, hm⟩, hγu]; norm_num
      have hCr_del : Cr ⟨j.val + k, hjk⟩ - Cr j = (colDelta d F r j.val k : GridRing) := by
        rw [hC_diff_r ⟨j.val + k, hjk⟩ j]; simp only [colDelta, Int.cast_sub]
      have hCu_del : Cu ⟨k, hk_m⟩ - Cu ⟨0, hm⟩ = (colDelta d F u 0 k : GridRing) ∧
          Cbu ⟨k, hk_m⟩ - Cbu ⟨0, hm⟩ = (colDelta d F u 0 k : GridRing) := by
        have h := hC_diff_u ⟨k, hk_m⟩ ⟨0, hm⟩
        simp only [colDelta, zero_add, Int.cast_sub]; exact h
      simp only [Z, Pi.add_apply, Pi.sub_apply]
      rw [hT1, hT2, hT3, hT4, Matrix.sub_mulVec, hT5, hTr_d, hTbr_d, hTu_d, hTbu_d,
        show (1 - Pir) ⟨j.val + k, hjk⟩ ⟨j.val + k, hjk⟩ = 1 - Cr ⟨j.val + k, hjk⟩ by
          rw [Matrix.sub_apply, Matrix.one_apply_eq]
          exact congrArg (fun a : GridRing => 1 - a) (projPi_diag U V Cr _),
        show Pibr ⟨j.val + k, hjk⟩ ⟨j.val + k, hjk⟩ = Cbr ⟨j.val + k, hjk⟩ from
          projPi_diag Ub Vb Cbr _,
        ← hCr_same, hCr_del, hCu_del.1, hCu_del.2, hR_eq]
      set Rk := sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨k, hk_m⟩
      set dr : GridRing := (colDelta d F r j.val k : GridRing)
      set du : GridRing := (colDelta d F u 0 k : GridRing)
      have h1 :
          Rk * dr * (1 + Cu ⟨0, hm⟩) - (1 - Cr ⟨j.val + k, hjk⟩) * (Rk * du) -
            (Rk * dr * Cbu ⟨0, hm⟩ + Cr ⟨j.val + k, hjk⟩ * (Rk * du)) + (Rk * du - Rk * du) =
            Rk * ((1 + Cu ⟨0, hm⟩ - Cbu ⟨0, hm⟩) * dr - du) := by ring
      have hsel : ((1 + |γ (u : ZMod d)| : ℤ) : GridRing) * dr - du =
          MvPolynomial.C (selector d γ F u r k j.val : ℚ) := by
        rw [map_intCast (MvPolynomial.C : ℚ →+* GridRing)]
        simp only [dr, du, selector, Int.cast_sub, Int.cast_mul]
      rw [h1, hCu_abs, hsel]
  have hUUb0 : tMul U Ub ⟨0, hm⟩ = 1 := by rw [tMul_zero_apply hm, hU0 hm, hUb0 hm, mul_one]
  refine ⟨fun ℓ j hlt => ?_, fun j hjk => ?_⟩
  · have hm' := congrFun (lem_mixed hprof hall hchoice j) ℓ
    rw [hm', Pi.neg_apply, neg_eq_zero]
    exact (vecVanishesBelow_tMul (hvb0 (tMul U Ub)) (hcol_analysis j).1).1 ℓ (by omega)
  · have hm' := congrFun (lem_mixed hprof hall hchoice ⟨j, by omega⟩) ⟨j + k, hjk⟩
    rw [hm', Pi.neg_apply]
    have ht := (vecVanishesBelow_tMul (hvb0 (tMul U Ub)) (hcol_analysis ⟨j, by omega⟩).1).2
      (by omega : 0 + (j + k) < m)
    simp only [Nat.zero_add] at ht
    rw [ht, hUUb0, one_mul, (hcol_analysis ⟨j, by omega⟩).2 hjk, neg_mul]

end SkewRibbonTensor
