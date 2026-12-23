/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Algebra.DualNumber
import SkewRibbonTensor.FirstColumn.PrefixOps

/-!
# Square-zero coefficients for three marked gaps

The eight slots of three iterated dual-number extensions give the geometric prefix
resolvents and the normalized quotient for a three-mark perturbation of `subsec:lift`.
-/

open scoped Matrix

namespace SkewRibbonTensor.FirstColumn

open SkewRibbonTensor Finset MvPolynomial

/-- The coefficient ring for three independent square-zero markers `u`, `v`, `ε`. -/
abbrev LiftJet := DualNumber (DualNumber (DualNumber ℚ))

namespace LiftJet

private abbrev dualRing (R : Type*) [CommRing R] : CommRing (DualNumber R) :=
  TrivSqZeroExt.commRing

-- Resolve each ring layer once, rather than repeatedly searching for its bimodule instances.
private instance firstRing : CommRing (DualNumber ℚ) := dualRing ℚ
private instance secondRing : CommRing (DualNumber (DualNumber ℚ)) := dualRing _
instance liftRing : CommRing LiftJet := dualRing _

private abbrev ringMul (R : Type*) (h : CommRing R) : Mul R :=
  letI := h
  inferInstance

-- Prefer the established operation to another search through the nested bimodule instances.
instance (priority := high) : Mul LiftJet := ringMul LiftJet liftRing
instance (priority := high) : SMul LiftJet LiftJet := ⟨(· * ·)⟩

private def pair {R : Type*} (x y : R) : DualNumber R := (x, y)

@[simp] private theorem pair_fst {R : Type*} (x y : R) : (pair x y).fst = x := rfl
@[simp] private theorem pair_snd {R : Type*} (x y : R) : (pair x y).snd = y := rfl

private theorem fst_ite {R : Type*} (p : Prop) [Decidable p] (x y : DualNumber R) :
    (if p then x else y).fst = if p then x.fst else y.fst := by split_ifs <;> rfl

private theorem snd_ite {R : Type*} (p : Prop) [Decidable p] (x y : DualNumber R) :
    (if p then x else y).snd = if p then x.snd else y.snd := by split_ifs <;> rfl

/-- Pack coefficients in the order `1, u, v, uv, ε, uε, vε, uvε`. -/
def pack (a b c d e f g h : ℚ) : LiftJet :=
  pair (pair (pair a b) (pair c d)) (pair (pair e f) (pair g h))

/-- Coefficient of `uvε`. -/
def mixed (x : LiftJet) : ℚ := x.snd.snd.snd

@[simp] theorem mixed_pack (a b c d e f g h : ℚ) : (pack a b c d e f g h).mixed = h := rfl
@[simp] theorem mixed_sub (x y : LiftJet) : (x - y).mixed = x.mixed - y.mixed := rfl

@[simp] theorem intCast_pack (z : ℤ) : (z : LiftJet) = pack (z : ℚ) 0 0 0 0 0 0 0 := rfl

@[simp] theorem pack_zero : pack 0 0 0 0 0 0 0 0 = 0 := rfl
@[simp] theorem pack_one : pack 1 0 0 0 0 0 0 0 = 1 := rfl

private def u : LiftJet := pack 0 1 0 0 0 0 0 0
private def v : LiftJet := pack 0 0 1 0 0 0 0 0
private def ε : LiftJet := pack 0 0 0 0 1 0 0 0

private def constants : ℚ →+* LiftJet where
  toFun x := pack x 0 0 0 0 0 0 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp [pack]
  map_mul' _ _ := by
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
      simp [pack]

@[simp] private theorem mixed_constants (p : ℚ) : (constants p).mixed = 0 := rfl

private def mark (a b c k : ℕ) : LiftJet :=
  (if k = a then u else 0) + (if k = b then v else 0) + (if k = c then ε else 0)

/-- Specialize the three gap lengths to the three marked variables, adding coincident labels. -/
noncomputable def eval (a b c : ℕ) : GridRing →+* LiftJet :=
  MvPolynomial.eval₂Hom constants (mark a b c)

/-- Truncated gap series with only the three marked inputs. -/
def input (m a b c : ℕ) : Trunc m LiftJet := fun i => mark a b c i.val

@[simp] theorem input_zero {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 0 < m) : input m a b c ⟨0, hm⟩ = 0 := by
  simp [input, mark, ha.ne, hb.ne, hc.ne]

theorem eval_gridSeries {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (fun i => eval a b c (gridSeries m i)) = input m a b c := by
  funext i
  by_cases hi : i.val = 0
  · simp [gridSeries, hi, input, mark, ha.ne, hb.ne, hc.ne]
  · rw [gridSeries, ite_eq_right hi, eval, MvPolynomial.eval₂Hom_X']
    rfl

private def order : ℕ → LiftJet → Prop
  | 0, _ => True
  | 1, x => x.fst.fst.fst = 0
  | 2, x => x.fst.fst.fst = 0 ∧ x.fst.fst.snd = 0 ∧ x.fst.snd.fst = 0 ∧ x.snd.fst.fst = 0
  | 3, x => x.fst.fst.fst = 0 ∧ x.fst.fst.snd = 0 ∧ x.fst.snd.fst = 0 ∧ x.snd.fst.fst = 0 ∧
      x.fst.snd.snd = 0 ∧ x.snd.fst.snd = 0 ∧ x.snd.snd.fst = 0
  | _, x => x = 0

private theorem order_zero (d : ℕ) : order d 0 := by
  rcases d with _ | _ | _ | _ | d <;> simp [order]

private theorem order_mono {a b : ℕ} {x : LiftJet} (hab : a ≤ b) (h : order b x) : order a x := by
  rcases a with _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;> simp_all [order]
  all_goals omega

private theorem order_add {d : ℕ} {x y : LiftJet} (hx : order d x) (hy : order d y) :
    order d (x + y) := by
  rcases d with _ | _ | _ | _ | d <;> simp_all [order]

private theorem order_mul {a b : ℕ} {x y : LiftJet} (hx : order a x) (hy : order b y) :
    order (a + b) (x * y) := by
  rcases a with _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | b <;>
    simp_all only [order, zero_add, Nat.reduceAdd, zero_mul, mul_zero, TrivSqZeroExt.fst_mul,
      DualNumber.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, and_true]
  all_goals
    apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> simp_all

private theorem order_sum {ι : Type*} {d : ℕ} (S : Finset ι) (f : ι → LiftJet)
    (hf : ∀ i ∈ S, order d (f i)) : order d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using order_zero d
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact order_add (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem order_prod {ι : Type*} (S : Finset ι) (f : ι → LiftJet) (d : ι → ℕ)
    (hf : ∀ i ∈ S, order (d i) (f i)) : order (∑ i ∈ S, d i) (∏ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [order]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact order_mul (hf i (Finset.mem_insert_self i S))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem mark_order (a b c k : ℕ) : order 1 (mark a b c k) := by
  unfold mark
  simp [order, u, v, ε, pack, fst_ite]

private theorem mark_prod_large {a b c : ℕ} (μ : ℕ →₀ ℕ) (hμ : 4 ≤ μ.degree) :
    (∏ t ∈ μ.support, mark a b c t ^ μ t) = 0 := by
  have hpows (t d : ℕ) : order d (mark a b c t ^ d) := by
    induction d with
    | zero => exact trivial
    | succ d ih => rw [pow_succ]; exact order_mul ih (mark_order a b c t)
  have hord := order_prod μ.support (fun t => mark a b c t ^ μ t) μ (fun t _ => hpows t (μ t))
  rw [← Finsupp.degree_apply] at hord
  exact order_mono (a := 4) hμ hord

/-- The mixed coefficient vanishes after specialization to eligible gap lengths. -/
theorem eval_prefixDiff_mixed_zero {m a b c : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B)
    (hna : ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ a)
    (hnb : ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ b)
    (hnc : ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q → (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      HasCyclicPeriod m A h → HasCyclicPeriod m B h → ¬ h ∣ c) (r : Fin m) :
    (eval a b c (prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
      (intMask Qb) (intMask A) (intMask B) r)).mixed = 0 := by
  set p := prefixDiff (gridSeries m) (intMask P) (intMask Q) (intMask Pb)
    (intMask Qb) (intMask A) (intMask B) r
  rw [p.as_sum, map_sum]
  simp only [mixed, TrivSqZeroExt.snd_sum]
  refine Finset.sum_eq_zero fun μ _ => ?_
  change (eval a b c (monomial μ (p.coeff μ))).mixed = 0
  have hprod : eval a b c (monomial μ (p.coeff μ)) =
      constants (p.coeff μ) * ∏ t ∈ μ.support, (mark a b c t) ^ μ t := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp only [map_pow, eval, eval₂Hom_C, eval₂Hom_X']
  rw [hprod]
  by_cases hlarge : 4 ≤ μ.degree
  · have hz := mark_prod_large (a := a) (b := b) (c := c) μ hlarge
    rw [hz, mul_zero]
    rfl
  by_cases h0 : μ.degree = 0
  · have hμ := (Finsupp.degree_eq_zero_iff μ).mp h0
    subst μ
    simp only [Finsupp.support_zero, Finset.prod_empty, mul_one, mixed_constants]
  · by_cases h1 : μ.degree = 1
    · rw [H.h_deg1 r μ h1, map_zero, zero_mul]; rfl
    · by_cases h2 : μ.degree = 2
      · rw [H.h_deg2 r μ h2, map_zero, zero_mul]; rfl
      · have h3 : μ.degree = 3 := by omega
        rcases H.mode with ⟨_, _, _, _, hfull⟩ |
            ⟨h, hh0, hhm, hp, hq, hgrid, _, ha, hb, hres⟩
        · rw [hfull r μ h3, map_zero, zero_mul]; rfl
        · by_cases hs : ∀ t ∈ μ.support, ¬ h ∣ t
          · rw [hres r μ h3 hs, map_zero, zero_mul]; rfl
          · push Not at hs
            obtain ⟨t, ht, hdiv⟩ := hs
            have hta : t ≠ a := fun e => hna h hh0 hhm hgrid (e ▸ hdiv)
            have htb : t ≠ b := fun e => hnb h hh0 hhm hgrid (e ▸ hdiv)
            have htc : t ≠ c := fun e => hnc h hh0 hhm hp hq hgrid ha hb (e ▸ hdiv)
            have hz : (mark a b c t) ^ μ t = 0 := by
              rw [show mark a b c t = 0 by simp [mark, hta, htb, htc],
                zero_pow (Finsupp.mem_support_iff.mp ht)]
            rw [Finset.prod_eq_zero ht hz, mul_zero]; rfl

/-- The prefix identity still has zero mixed coefficient in the square-zero specialization. -/
theorem prefixDiff_input_mixed_zero {m a b c : ℕ} {P Q Pb Qb A B : Fin m → ℤ}
    (H : RestrictedPrefixHyp m P Q Pb Qb A B) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hna : ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ a)
    (hnb : ∀ h : ℕ, 0 < h → h ∣ m → (∀ i : Fin m, h ∣ i.val → P i = Q i) → ¬ h ∣ b)
    (hnc : ∀ h : ℕ, 0 < h → h ∣ m → Pb = P → Qb = Q → (∀ i : Fin m, h ∣ i.val → P i = Q i) →
      HasCyclicPeriod m A h → HasCyclicPeriod m B h → ¬ h ∣ c) (r : Fin m) :
    (prefixDiff (input m a b c) (fun i => (P i : LiftJet)) (fun i => (Q i : LiftJet))
      (fun i => (Pb i : LiftJet)) (fun i => (Qb i : LiftJet))
      (fun i => (A i : LiftJet)) (fun i => (B i : LiftJet)) r).mixed = 0 := by
  have h := map_prefixDiff (eval a b c) (y := gridSeries m) (fun hm => by simp [gridSeries])
    (P := intMask P) (Q := intMask Q) (Pb := intMask Pb) (Qb := intMask Qb)
    (A := intMask A) (B := intMask B)
    (fun _ => by simp [intMask, H.hP0]) (fun _ => by simp [intMask, H.hQ0])
    (fun _ => by simp [intMask, H.hPb0]) (fun _ => by simp [intMask, H.hQb0])
  rw [eval_gridSeries ha hb hc] at h
  simp only [intMask, map_intCast, intCast_pack] at h ⊢
  rw [← congrFun h r]
  exact eval_prefixDiff_mixed_zero H hna hnb hnc r

private theorem order_matMul {m a b : ℕ} {M N : Matrix (Fin m) (Fin m) LiftJet}
    (hM : ∀ i j, order a (M i j)) (hN : ∀ i j, order b (N i j)) (i j : Fin m) :
    order (a + b) ((M * N) i j) := by
  rw [Matrix.mul_apply]
  exact order_sum _ _ fun k _ => order_mul (hM i k) (hN k j)

private theorem matrix_fourth_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) LiftJet}
    (hM : ∀ i j, order 1 (M i j)) : M * M * M * M = 0 := by
  apply Matrix.ext
  exact order_matMul (order_matMul (order_matMul hM hM) hM) hM

private theorem input_mulMat_order (m a b c : ℕ) (i j : Fin m) :
    order 1 (mulMat (input m a b c) i j) := by
  rw [mulMat_apply]
  split_ifs
  · exact mark_order _ _ _ _
  · exact order_zero 1

private theorem invUnitri_one_sub_fourth_zero {R : Type*} [CommRing R] {m : ℕ}
    {M : Matrix (Fin m) (Fin m) R} (hU : IsUnitri (1 - M)) (hM : M * M * M * M = 0) :
    invUnitri (1 - M) = 1 + M + M * M + M * M * M := by
  symm
  apply invUnitri_unique hU
  calc (1 - M) * (1 + M + M * M + M * M * M) = 1 - M * M * M * M := by noncomm_ring
    _ = 1 := by rw [hM, sub_zero]

/-- The unmasked resolvent terminates after three marked steps. -/
theorem opX_input {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f : Trunc m LiftJet) :
    opX (input m a b c) *ᵥ f = f + mulMat (input m a b c) *ᵥ
      (f + mulMat (input m a b c) *ᵥ (f + mulMat (input m a b c) *ᵥ f)) := by
  rw [opX, invUnitri_one_sub_fourth_zero (isUnitri_one_sub_mulMat (input_zero ha hb hc))
    (matrix_fourth_zero (input_mulMat_order m a b c))]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_add]
  abel

/-- The masked resolvent terminates after three marked steps. -/
theorem opD_input {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (C : Fin m → ℤ) (f : Trunc m LiftJet) :
    opD (input m a b c) (fun r => (C r : LiftJet)) *ᵥ f =
      let df := Matrix.diagonal (fun r => (C r : LiftJet)) *ᵥ f
      let step := fun w =>
        Matrix.diagonal (fun r => (C r : LiftJet)) *ᵥ (mulMat (input m a b c) *ᵥ w)
      df + step (df + step (df + step df)) := by
  have hMC : ∀ i j, order 1 ((Matrix.diagonal (fun r => (C r : LiftJet)) *
      mulMat (input m a b c)) i j) := by
    intro i j
    exact order_matMul (a := 0) (M := Matrix.diagonal (fun r => (C r : LiftJet)))
      (fun _ _ => trivial) (input_mulMat_order m a b c) i j
  rw [opD, invUnitri_one_sub_fourth_zero (isUnitri_one_sub_diag_mulMat (input_zero ha hb hc) _)
    (matrix_fourth_zero hMC)]
  simp only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_add]
  abel

private theorem tInv_one_add_of_order {m : ℕ} (hm : 0 < m) (w : Trunc m LiftJet)
    (hw0 : w ⟨0, hm⟩ = 0) (hw : ∀ r, order 1 (w r)) :
    tInv (tOne + w) 1 = tOne - w + tMul w w - tMul w (tMul w w) := by
  symm
  apply tInv_unique _ _ 1 (fun _ => by simp [Pi.add_apply, tOne, hw0])
  have hM : ∀ i j, order 1 (mulMat w i j) := by
    intro i j
    rw [mulMat_apply]
    split_ifs
    · exact hw _
    · exact order_zero 1
  have h4 : tMul (tMul (tMul w w) w) w = 0 := by
    apply mulMat_injective hm
    rw [mulMat_zero, ← mulMat_mul, ← mulMat_mul, ← mulMat_mul]
    exact matrix_fourth_zero hM
  rw [add_tMul, one_tMul, tMul_sub, tMul_add, tMul_sub, tMul_one]
  simp only [← tMul_assoc, h4]
  abel

private def spike (m d : ℕ) (x : LiftJet) : Trunc m LiftJet :=
  (x • (basisVec m d : Trunc m LiftJet) : Trunc m LiftJet)

private theorem spike_apply {m d : ℕ} (x : LiftJet) (r : Fin m) :
    spike m d x r = if r.val = d then x else 0 := by
  by_cases h : r.val = d <;> simp [spike, basisVec, h, smul_eq_mul]

private theorem tMul_spike {m a b : ℕ} (x y : LiftJet) :
    tMul (spike m a x) (spike m b y) = spike m (a + b) (x * y) := by
  by_cases hab : a + b < m
  · simp only [spike, smul_tMul, tMul_smul, tMul_basisVec hab, smul_smul, mul_comm y x]
  · funext r
    have hr : r.val ≠ a + b := fun h => hab (h ▸ r.isLt)
    rw [spike_apply, ite_eq_right hr]
    simp only [tMul, spike_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val ≤ r.val
    · rw [dite_eq_left hi]
      by_cases hb : i.val = b
      · have ha : r.val - i.val ≠ a := by omega
        simp [ha]
      · simp [hb]
    · rw [dite_eq_right hi]

/-- The eight marked monomials in their rows, retaining each label even when rows coincide. -/
def basis8 (m a b c : ℕ) (f0 fa fb fab fc fac fbc fabc : ℚ) : Trunc m LiftJet :=
  spike m 0 (pack f0 0 0 0 0 0 0 0) + spike m a (pack 0 fa 0 0 0 0 0 0) +
    spike m b (pack 0 0 fb 0 0 0 0 0) + spike m (a + b) (pack 0 0 0 fab 0 0 0 0) +
    spike m c (pack 0 0 0 0 fc 0 0 0) + spike m (a + c) (pack 0 0 0 0 0 fac 0 0) +
    spike m (b + c) (pack 0 0 0 0 0 0 fbc 0) + spike m (a + b + c) (pack 0 0 0 0 0 0 0 fabc)

theorem basis8_apply {m a b c : ℕ} (f0 fa fb fab fc fac fbc fabc : ℚ) (r : Fin m) :
    basis8 m a b c f0 fa fb fab fc fac fbc fabc r =
      pack (if r.val = 0 then f0 else 0) (if r.val = a then fa else 0)
        (if r.val = b then fb else 0) (if r.val = a + b then fab else 0)
        (if r.val = c then fc else 0) (if r.val = a + c then fac else 0)
        (if r.val = b + c then fbc else 0) (if r.val = a + b + c then fabc else 0) := by
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [basis8, spike_apply, pack, fst_ite, snd_ite]

theorem input_eq_basis8 (m a b c : ℕ) : input m a b c = basis8 m a b c 0 1 1 0 1 0 0 0 := by
  funext r
  rw [basis8_apply]
  unfold input mark
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [u, v, ε, pack, fst_ite, snd_ite]

theorem tOne_eq_basis8 (m a b c : ℕ) :
    (tOne : Trunc m LiftJet) = basis8 m a b c 1 0 0 0 0 0 0 0 := by
  funext r
  simp only [basis8_apply, tOne, ite_self]
  split_ifs <;> simp

theorem basis8_add (m a b c : ℕ) (f0 fa fb fab fc fac fbc fabc g0 ga gb gab gc gac gbc gabc : ℚ) :
    basis8 m a b c f0 fa fb fab fc fac fbc fabc + basis8 m a b c g0 ga gb gab gc gac gbc gabc =
      basis8 m a b c (f0 + g0) (fa + ga) (fb + gb) (fab + gab)
        (fc + gc) (fac + gac) (fbc + gbc) (fabc + gabc) := by
  funext r
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [Pi.add_apply, basis8_apply, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, pack,
      pair_fst, pair_snd] <;> split_ifs <;> simp

theorem basis8_sub (m a b c : ℕ) (f0 fa fb fab fc fac fbc fabc g0 ga gb gab gc gac gbc gabc : ℚ) :
    basis8 m a b c f0 fa fb fab fc fac fbc fabc - basis8 m a b c g0 ga gb gab gc gac gbc gabc =
      basis8 m a b c (f0 - g0) (fa - ga) (fb - gb) (fab - gab)
        (fc - gc) (fac - gac) (fbc - gbc) (fabc - gabc) := by
  funext r
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [Pi.sub_apply, basis8_apply, TrivSqZeroExt.fst_sub, TrivSqZeroExt.snd_sub, pack,
      pair_fst, pair_snd] <;> split_ifs <;> simp

theorem diagonal_basis8 {m a b c : ℕ} (habc : a + b + c < m) (M : Fin m → ℤ)
    (f0 fa fb fab fc fac fbc fabc : ℚ) :
    Matrix.diagonal (fun i => (M i : LiftJet)) *ᵥ basis8 m a b c f0 fa fb fab fc fac fbc fabc =
      basis8 m a b c ((M ⟨0, by omega⟩ : ℚ) * f0) ((M ⟨a, by omega⟩ : ℚ) * fa)
        ((M ⟨b, by omega⟩ : ℚ) * fb) ((M ⟨a + b, by omega⟩ : ℚ) * fab)
        ((M ⟨c, by omega⟩ : ℚ) * fc) ((M ⟨a + c, by omega⟩ : ℚ) * fac)
        ((M ⟨b + c, by omega⟩ : ℚ) * fbc) ((M ⟨a + b + c, habc⟩ : ℚ) * fabc) := by
  funext r
  have factor (d : ℕ) (hd : d < m) (x : ℚ) :
      (M r : ℚ) * (if r.val = d then x else 0) =
        if r.val = d then (M ⟨d, hd⟩ : ℚ) * x else 0 := by
    by_cases h : r.val = d
    · subst d
      simp
    · rw [ite_eq_right h, ite_eq_right h, mul_zero]
  rw [Matrix.mulVec_diagonal, basis8_apply, basis8_apply, intCast_pack]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp only [pack, pair_fst, pair_snd, TrivSqZeroExt.fst_mul, DualNumber.snd_mul,
      TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, zero_mul, add_zero] <;>
    exact factor _ _ _

set_option maxHeartbeats 800000 in
-- Distribute the 64 pairs of sparse monomials before projecting onto their eight slots.
theorem tMul_basis8 (m a b c : ℕ) (f0 fa fb fab fc fac fbc fabc g0 ga gb gab gc gac gbc gabc : ℚ) :
    tMul (basis8 m a b c f0 fa fb fab fc fac fbc fabc)
      (basis8 m a b c g0 ga gb gab gc gac gbc gabc) =
        basis8 m a b c (f0 * g0) (f0 * ga + fa * g0) (f0 * gb + fb * g0)
          (f0 * gab + fa * gb + fb * ga + fab * g0)
          (f0 * gc + fc * g0) (f0 * gac + fa * gc + fc * ga + fac * g0)
          (f0 * gbc + fb * gc + fc * gb + fbc * g0)
          (f0 * gabc + fa * gbc + fb * gac + fab * gc +
            fc * gab + fac * gb + fbc * ga + fabc * g0) := by
  funext r
  rw [basis8_apply]
  simp only [basis8, add_tMul, tMul_add, tMul_spike, Pi.add_apply, spike_apply]
  apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;> apply TrivSqZeroExt.ext <;>
    simp [pack, fst_ite, snd_ite, Nat.add_comm, Nat.add_left_comm] <;>
    split_ifs <;> ring

theorem input_mulVec_basis8 (m a b c : ℕ) (f0 fa fb fab fc fac fbc fabc : ℚ) :
    mulMat (input m a b c) *ᵥ basis8 m a b c f0 fa fb fab fc fac fbc fabc =
      basis8 m a b c 0 f0 f0 (fa + fb) f0 (fa + fc) (fb + fc) (fab + fac + fbc) := by
  rw [mulMat_mulVec, input_eq_basis8, tMul_basis8]
  congr 1 <;> ring

theorem opX_input_basis8 {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (f0 fa fb fab fc fac fbc fabc : ℚ) :
    opX (input m a b c) *ᵥ basis8 m a b c f0 fa fb fab fc fac fbc fabc =
      basis8 m a b c f0 (fa + f0) (fb + f0) (fab + fa + fb + 2 * f0)
        (fc + f0) (fac + fa + fc + 2 * f0) (fbc + fb + fc + 2 * f0)
        (fabc + fab + fac + fbc + 2 * (fa + fb + fc) + 6 * f0) := by
  rw [opX_input ha hb hc]
  simp only [input_mulVec_basis8, basis8_add]
  congr 1 <;> ring

theorem opD_input_basis8 {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c < m) (D : Fin m → ℤ) (f0 fa fb fab fc fac fbc fabc : ℚ) :
    opD (input m a b c) (fun i => (D i : LiftJet)) *ᵥ basis8 m a b c f0 fa fb fab fc fac fbc fabc =
      let z0 := (D ⟨0, by omega⟩ : ℚ) * f0
      let za := (D ⟨a, by omega⟩ : ℚ) * (fa + z0)
      let zb := (D ⟨b, by omega⟩ : ℚ) * (fb + z0)
      let zc := (D ⟨c, by omega⟩ : ℚ) * (fc + z0)
      let zab := (D ⟨a + b, by omega⟩ : ℚ) * (fab + za + zb)
      let zac := (D ⟨a + c, by omega⟩ : ℚ) * (fac + za + zc)
      let zbc := (D ⟨b + c, by omega⟩ : ℚ) * (fbc + zb + zc)
      basis8 m a b c z0 za zb zab zc zac zbc
        ((D ⟨a + b + c, h⟩ : ℚ) * (fabc + zab + zac + zbc)) := by
  rw [opD_input ha hb hc]
  simp only [input_mulVec_basis8, diagonal_basis8 h, basis8_add, mul_zero, add_zero]
  congr 1 <;> ring

/-- Sample only the eight rows reached by the three marked gaps. -/
theorem prefixU_input_basis8 {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a + b + c < m) (D : Fin m → ℤ) (hD0 : D ⟨0, by omega⟩ = 1) :
    prefixU (input m a b c) (fun r => (D r : LiftJet)) =
      let za : ℚ := D ⟨a, by omega⟩
      let zb : ℚ := D ⟨b, by omega⟩
      let zc : ℚ := D ⟨c, by omega⟩
      let zab := (D ⟨a + b, by omega⟩ : ℚ) * (za + zb)
      let zac := (D ⟨a + c, by omega⟩ : ℚ) * (za + zc)
      let zbc := (D ⟨b + c, by omega⟩ : ℚ) * (zb + zc)
      basis8 m a b c 1 za zb zab zc zac zbc
        ((D ⟨a + b + c, h⟩ : ℚ) * (zab + zac + zbc)) := by
  rw [prefixU, tOne_eq_basis8 m a b c, opD_input_basis8 ha hb hc h]
  simp only [hD0, Int.cast_one, mul_one, zero_add]

theorem tInv_basis8 {m a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hm : 0 < m)
    (fa fb fab fc fac fbc fabc : ℚ) :
    tInv (basis8 m a b c 1 fa fb fab fc fac fbc fabc) 1 =
      basis8 m a b c 1 (-fa) (-fb) (2 * fa * fb - fab) (-fc)
        (2 * fa * fc - fac) (2 * fb * fc - fbc)
        (2 * (fa * fbc + fb * fac + fc * fab) - 6 * fa * fb * fc - fabc) := by
  have hsplit : basis8 m a b c 1 fa fb fab fc fac fbc fabc =
      tOne + basis8 m a b c 0 fa fb fab fc fac fbc fabc := by
    rw [tOne_eq_basis8 m a b c, basis8_add]
    simp only [add_zero, zero_add]
  rw [hsplit]
  have hw0 : basis8 m a b c 0 fa fb fab fc fac fbc fabc ⟨0, hm⟩ = 0 := by
    simp only [basis8_apply, ite_self, ite_eq_right ha.ne, ite_eq_right hb.ne,
      ite_eq_right hc.ne, ite_eq_right (by omega : 0 ≠ a + b), ite_eq_right (by omega : 0 ≠ a + c),
      ite_eq_right (by omega : 0 ≠ b + c), ite_eq_right (by omega : 0 ≠ a + b + c), pack_zero]
  rw [tInv_one_add_of_order hm _ hw0 (fun r => by simp [basis8_apply, order, pack]),
    tOne_eq_basis8 m a b c]
  simp only [tMul_basis8, basis8_sub, basis8_add, zero_mul, mul_zero, zero_add, add_zero]
  congr 1 <;> ring

end LiftJet

end SkewRibbonTensor.FirstColumn
