/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Boundary.Kernel
import SkewExistenceAyb.CoreA.WholeForce
import SkewExistenceAyb.LastColumn.Weak

/-!
# `lem:whole-force`: the computation on the bottom pair

`L₁, L₂` are the weak inverses of the two gaps of the bottom pair (padded after their stops), `u`
the initial unit padded from `z` on, `f` the force `eq:post-row` at date `z`,
`H_i = (e_w^T M_{1/u} - η e_0^T) L_i`, `B = H_2 - H_1`, `ψ = (L_2 - L_1) f`.

* `force_separation_from`: unit triangularity of the force over the letters below a cutoff.
* `dM_paddedInverse`: the derivative of a padded inverse.
* `postRow_suffix_eq`: from `B f = 0` the two rows agree on the columns from `z` on.
* `postRow_suffix_identity`: `eq:suffix`.
* `support_below_of_suffix`: the downward substitution in `eq:suffix`.
* `postRow_eq_of_data`: the two rows agree, from the facts which the paper obtains from the
  openings and the stops of the two gaps.

`lem:whole-force` itself is not proved: `postRow_eq_of_data` takes as hypotheses that the two rows
end before column `2z`, that the products of `eq:suffix` vanish from `δ` on, that the earlier
compensated rows vanish, the completion-rank minimality with its visible entries, and the
alternative at row zero.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

/-- **Unit triangularity of the force above a cutoff `b`.**  A row over the letters below `b`,
paired with the force of date `a` to a value over the letters below `b`, vanishes in the columns
`l` with `b ≤ a + l`. -/
theorem force_separation_from {a b m : ℕ} (ha : 0 < a) (hab : a ≤ b) (u : PowerSeries HField)
    (u0 : coeff 0 u = 1) (hu : ∀ k < a, coeff k u ∈ lettersBefore b) (R : Fin m → HField)
    (hR : ∀ l, R l ∈ lettersBefore b)
    (h : ∑ l, R l * postForce u a l ∈ lettersBefore b) :
    ∀ l : Fin m, b ≤ a + l.val → R l = 0 := by
  by_contra hne
  push Not at hne
  obtain ⟨l0, hl0, hR0⟩ := hne
  obtain ⟨t, ht, max⟩ := (univ.filter fun l : Fin m => b ≤ a + l.val ∧ R l ≠ 0).exists_max_image
    (fun l => l.val) ⟨l0, mem_filter.2 ⟨mem_univ _, hl0, hR0⟩⟩
  obtain ⟨-, hbt, hRt⟩ := mem_filter.1 ht
  set ℓ : ℕ+ := ⟨a + t.val, by omega⟩ with hℓ
  have hℓv : (ℓ : ℕ) = a + t.val := rfl
  have Rd : ∀ l, dh ℓ (R l) = 0 := fun l => hR l ℓ (by omega)
  have fd : ∀ l : Fin m, dh ℓ (R l * postForce u a l) = if l = t then R t else 0 := by
    intro l
    have d : dh ℓ (postForce u a l) = ∑ k ∈ range a,
        (if a + l.val - k = a + t.val then coeff k u else 0) := by
      rw [postForce, dh_sum]
      refine sum_congr rfl fun k hk => ?_
      rw [dh_mul, dh_hK, hu k (mem_range.1 hk) ℓ (by omega), mul_zero, add_zero, hℓv,
        ite_mul, one_mul, zero_mul]
    rw [dh_mul, Rd, zero_mul, zero_add, d]
    split_ifs with hl
    · rw [hl, sum_eq_single 0]
      · rw [ite_eq_left (by omega), u0, mul_one]
      · exact fun k hk hk0 => ite_eq_right (by have := mem_range.1 hk; omega)
      · exact fun h => absurd (mem_range.2 ha) h
    · have hlt : l.val ≠ t.val := fun e => hl (Fin.ext e)
      by_cases h1 : l.val < t.val
      · rw [sum_eq_zero fun k _ => ite_eq_right (by omega), mul_zero]
      · have hz : R l = 0 := by
          by_contra hz
          have hmem : l ∈ univ.filter fun l : Fin m => b ≤ a + l.val ∧ R l ≠ 0 :=
            mem_filter.2 ⟨mem_univ _, by omega, hz⟩
          have h2 : l.val ≤ t.val := max l hmem
          omega
        rw [hz, zero_mul]
  have e := h ℓ (by omega)
  rw [dh_sum, sum_congr rfl fun l _ => fd l, sum_ite_eq' univ t, ite_eq_left (mem_univ _)] at e
  exact hRt e

/-! ### The derivative of a weak inverse -/

/-- **The derivative of a padded inverse** of the heat square. -/
theorem dM_paddedInverse {T L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S P : Finset (Fin (n + 1))} (h : IsPaddedInverse T S P L) (ℓ : ℕ+) :
    dM ℓ L = -(L * dM ℓ T * L) := by
  have supp : ∀ x y, ¬(x ∈ S ∧ y ∈ P) → L x y = 0 := fun x y c =>
    by_contra fun d => c (h.support _ _ d)
  have dsupp : ∀ x y, ¬(x ∈ S ∧ y ∈ P) → dM ℓ L x y = 0 := fun x y c =>
    dM_eq_zero_of_apply ℓ (supp x y c)
  have LT0 : ∀ x y, x ∉ S → (L * T) x y = 0 := by
    intro x y hx
    rw [mul_apply]
    exact sum_eq_zero fun p _ => by rw [supp x p fun c => hx c.1, zero_mul]
  have TL0 : ∀ x y, y ∉ P → (T * L) x y = 0 := by
    intro x y hy
    rw [mul_apply]
    exact sum_eq_zero fun p _ => by rw [supp p y fun c => hy c.2, mul_zero]
  have left : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) HField, (∀ x y, x ∉ S → A x y = 0) →
      L * T * A = A := by
    intro A hA
    ext x y
    rw [mul_apply]
    by_cases hx : x ∈ S
    · rw [sum_eq_single x]
      · rw [h.left x hx x hx, ite_eq_left rfl, one_mul]
      · intro p _ hp
        by_cases hpS : p ∈ S
        · rw [h.left x hx p hpS, ite_eq_right hp.symm, zero_mul]
        · rw [hA p y hpS, mul_zero]
      · exact fun c => absurd (mem_univ _) c
    · rw [hA x y hx]
      exact sum_eq_zero fun p _ => by rw [LT0 x p hx, zero_mul]
  have right : ∀ A : Matrix (Fin (n + 1)) (Fin (n + 1)) HField, (∀ x y, y ∉ P → A x y = 0) →
      A * (T * L) = A := by
    intro A hA
    ext x y
    rw [mul_apply]
    by_cases hy : y ∈ P
    · rw [sum_eq_single y]
      · rw [h.right y hy y hy, ite_eq_left rfl, mul_one]
      · intro p _ hp
        by_cases hpP : p ∈ P
        · rw [h.right p hpP y hy, ite_eq_right hp, mul_zero]
        · rw [hA x p hpP, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    · rw [hA x y hy]
      exact sum_eq_zero fun p _ => by rw [TL0 p y hy, mul_zero]
  have LTL : L * T * L = L := left L fun x y hx => supp x y fun c => hx c.1
  have d := congrArg (dM ℓ) LTL
  rw [dM_mul, dM_mul, Matrix.add_mul] at d
  have e1 : dM ℓ L * T * L = dM ℓ L := by
    rw [Matrix.mul_assoc]
    exact right _ fun x y hy => dsupp x y fun c => hy c.2
  have e2 : L * T * dM ℓ L = dM ℓ L := left _ fun x y hx => dsupp x y fun c => hx c.1
  rw [e1, e2] at d
  have : dM ℓ L + L * dM ℓ T * L = 0 := by
    have := congrArg (fun X => X - dM ℓ L) d
    simpa only [add_sub_cancel_right, sub_self] using this
  exact eq_neg_of_add_eq_zero_left this

/-- The heat square is the lower Toeplitz matrix of the complete functions. -/
theorem heatSquare_eq_toep : heatSquare n = toep n hS := by
  ext p s
  rw [heatSquare_apply, toep, of_apply, hS, PowerSeries.coeff_mk]
  split_ifs with h
  · have h' : s.val ≤ p.val := h
    rw [hK, hh, ite_eq_right (by omega)]
    congr 2
    omega
  · have h' : p.val < s.val := by
      rw [Fin.le_def] at h
      omega
    rw [hh_of_neg (by omega), map_zero]

private theorem toep_X_pow (ℓ : ℕ) (p q : Fin (n + 1)) :
    toep n (PowerSeries.X ^ ℓ) p q = if p.val = q.val + ℓ then 1 else 0 := by
  rw [toep, of_apply, PowerSeries.coeff_X_pow]
  by_cases h : q ≤ p
  · have h' : q.val ≤ p.val := h
    rw [ite_eq_left h]
    exact if_congr (by omega) rfl rfl
  · rw [ite_eq_right h, ite_eq_right]
    rw [Fin.le_def] at h
    omega

/-! ### The derivative of a post row -/

/-- The letters of the unit and of `η` do not reach `h_ℓ`: `∂_{h_ℓ} H = -H Z^ℓ L`. -/
private theorem dh_postRow {L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S P : Finset (Fin (n + 1))} (h : IsPaddedInverse (heatSquare n) S P L)
    (u : PowerSeries HField) (w : Fin (n + 1)) (η : HField) (ℓ : ℕ+)
    (hu : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0) (hη : dh ℓ η = 0) (y : Fin (n + 1)) :
    dh ℓ (postRow u L w η y)
      = -∑ q, (∑ p, postRow u L w η p * toep n (PowerSeries.X ^ (ℓ : ℕ)) p q) * L q y := by
  set E := toep n (PowerSeries.X ^ (ℓ : ℕ)) with hE
  have dL : ∀ x, dh ℓ (L x y) = -(L * E * L) x y := by
    intro x
    have := congrFun (congrFun (dM_paddedInverse h ℓ) x) y
    rw [heatSquare_eq_toep, dM_toep_hS] at this
    simpa only [dM, map_apply, Matrix.neg_apply] using this
  have dt : ∀ x, dh ℓ (toep n u⁻¹ w x) = 0 := by
    intro x
    rw [toep, of_apply]
    split_ifs
    · exact hu _ (Nat.sub_le _ _)
    · exact dh_zero ℓ
  have prod : ∀ x, ∑ q, (∑ p, L x p * E p q) * L q y = (L * E * L) x y := fun x => rfl
  have expand : ∀ p, postRow u L w η p = (toep n u⁻¹ * L) w p - η * L 0 p := fun _ => rfl
  have lhs : dh ℓ (postRow u L w η y)
      = -((toep n u⁻¹ * (L * E * L)) w y - η * (L * E * L) 0 y) := by
    have e1 : dh ℓ ((toep n u⁻¹ * L) w y) = -(toep n u⁻¹ * (L * E * L)) w y := by
      rw [mul_apply, mul_apply, dh_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun x _ => by rw [dh_mul, dt, zero_mul, zero_add, dL, mul_neg]
    rw [expand, sub_eq_add_neg, dh_add, dh_neg, dh_mul, hη, zero_mul, zero_add, e1, dL]
    ring
  rw [lhs]
  congr 1
  have row : (fun p => postRow u L w η p) = (toep n u⁻¹ * L) w - η • L 0 := rfl
  change _ = (((fun p => postRow u L w η p) ᵥ* E) ᵥ* L) y
  rw [row, vecMul_vecMul, sub_vecMul, smul_vecMul]
  have a : ((toep n u⁻¹ * L) w) ᵥ* (E * L) = (toep n u⁻¹ * (L * E * L)) w := by
    have : toep n u⁻¹ * (L * E * L) = (toep n u⁻¹ * L) * (E * L) := by
      simp only [Matrix.mul_assoc]
    rw [this]
    rfl
  have b : L 0 ᵥ* (E * L) = (L * E * L) 0 := by
    rw [Matrix.mul_assoc]
    rfl
  rw [a, b]
  rfl

/-! ### The bottom pair -/

section Bottom

variable {L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField} {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}

/-- **The two rows agree on the columns from `z` on.**  Both rows end before column `2z`, the
unit uses letters below `z`, and `B f = 0`. -/
theorem postRow_suffix_eq (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂) {z : ℕ} (z0 : 0 < z)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ k < z, coeff k u ∈ lettersBefore z)
    (w : Fin (n + 1)) (η : HField)
    (hinv : ∀ k ≤ w.val, coeff k u⁻¹ ∈ lettersBefore (2 * z))
    (hη : η ∈ lettersBefore (2 * z))
    (end₁ : ∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u L₁ w η l = 0)
    (end₂ : ∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u L₂ w η l = 0)
    (scalar : ∑ l, (postRow u L₂ w η l - postRow u L₁ w η l) * postForce u z l = 0)
    (l : Fin (n + 1)) (hl : z ≤ l.val) : postRow u L₂ w η l = postRow u L₁ w η l := by
  have low : ∀ (S P : Finset (Fin (n + 1))) (L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField),
      IsPaddedInverse (heatSquare n) S P L →
      (∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u L w η l = 0) →
      ∀ y, postRow u L w η y ∈ lettersBefore (2 * z) := by
    intro S P L h e y ℓ hℓ
    rw [dh_postRow h u w η ℓ (fun k hk => hinv k hk ℓ hℓ) (hη ℓ hℓ), neg_eq_zero]
    refine sum_eq_zero fun q _ => ?_
    rw [sum_eq_zero fun p _ => ?_, zero_mul]
    rw [toep_X_pow]
    split_ifs with c
    · rw [e p (by omega), zero_mul]
    · rw [mul_zero]
  have := force_separation_from z0 (by omega : z ≤ 2 * z) u u0
    (fun k hk => lettersBefore_mono (by omega) (hu k hk))
    (fun l => postRow u L₂ w η l - postRow u L₁ w η l)
    (fun y => (lettersBefore (2 * z)).sub_mem (low _ _ _ h₂ end₂ y) (low _ _ _ h₁ end₁ y))
    (by rw [scalar]; exact (lettersBefore (2 * z)).zero_mem) l (by omega)
  exact sub_eq_zero.1 this

/-- The derivative `∂_{h_{z+t}}` of the force is the column `t` of the multiplication matrix of
the padded unit. -/
theorem dh_postForce {z t : ℕ} (u : PowerSeries HField)
    (hu : ∀ k < z, coeff k u ∈ lettersBefore z) (ℓ : ℕ+) (hℓ : (ℓ : ℕ) = z + t) (l : Fin (n + 1))
    (s : Fin (n + 1)) (hs : s.val = t) :
    dh ℓ (postForce u z l) = toep n (PowerSeries.trunc z u : PowerSeries HField) l s := by
  have d : dh ℓ (postForce u z l) = ∑ k ∈ range z,
      (if z + l.val - k = z + t then coeff k u else 0) := by
    rw [postForce, dh_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [dh_mul, dh_hK, hu k (mem_range.1 hk) ℓ (by omega), mul_zero, add_zero, hℓ,
      ite_mul, one_mul, zero_mul]
  rw [d, toep, of_apply, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  by_cases h : s ≤ l
  · have h' : t ≤ l.val := hs ▸ h
    rw [ite_eq_left h]
    split_ifs with c
    · rw [sum_eq_single (l.val - s.val)]
      · rw [ite_eq_left (by omega)]
      · exact fun k hk hk' => ite_eq_right (by have := mem_range.1 hk; omega)
      · exact fun c' => absurd (mem_range.2 c) c'
    · exact sum_eq_zero fun k hk => ite_eq_right (by have := mem_range.1 hk; omega)
  · rw [ite_eq_right h]
    rw [Fin.le_def] at h
    exact sum_eq_zero fun k hk => ite_eq_right (by have := mem_range.1 hk; omega)

/-- **`eq:suffix`.**  With `B = H_2 - H_1`, `C_l = H_1(z+l)` and `ψ = (L_2 - L_1) f`, at a tested
letter `h_{z+t}`, `t ≥ δ`: `(B M_U)_t = ∑_{q} C_{t+q} ψ_q`. -/
theorem postRow_suffix_identity (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂) {z δ t : ℕ} (z0 : 0 < z)
    (u : PowerSeries HField) (hu : ∀ k < z, coeff k u ∈ lettersBefore z)
    (w : Fin (n + 1)) (η : HField)
    (hinv : ∀ k ≤ w.val, coeff k u⁻¹ ∈ lettersBefore z)
    (hη : η ∈ lettersBefore (z + δ)) (hδ : δ ≤ t) (s : Fin (n + 1)) (hs : s.val = t)
    (common : ∀ l : Fin (n + 1), z ≤ l.val → postRow u L₂ w η l = postRow u L₁ w η l)
    (scalar : ∑ l, (postRow u L₂ w η l - postRow u L₁ w η l) * postForce u z l = 0) :
    ∑ l, (postRow u L₂ w η l - postRow u L₁ w η l)
        * toep n (PowerSeries.trunc z u : PowerSeries HField) l s
      = ∑ q : Fin (n + 1), (∑ p : Fin (n + 1),
          if p.val = q.val + (z + t) then postRow u L₁ w η p else 0)
        * ((L₂ - L₁) *ᵥ fun l => postForce u z l) q := by
  set ℓ : ℕ+ := ⟨z + t, by omega⟩ with hℓ
  have hℓv : (ℓ : ℕ) = z + t := rfl
  set f : Fin (n + 1) → HField := fun l => postForce u z l with hf
  set H₁ : Fin (n + 1) → HField := fun y => postRow u L₁ w η y with hH₁
  set H₂ : Fin (n + 1) → HField := fun y => postRow u L₂ w η y with hH₂
  set E := toep n (PowerSeries.X ^ (ℓ : ℕ)) with hE
  have ηd : dh ℓ η = 0 := hη ℓ (by omega)
  have ud : ∀ k ≤ w.val, dh ℓ (coeff k u⁻¹) = 0 := fun k hk => hinv k hk ℓ (by omega)
  have d₁ : ∀ y, dh ℓ (H₁ y) = -((H₁ ᵥ* E) ᵥ* L₁) y := fun y => dh_postRow h₁ u w η ℓ ud ηd y
  have d₂ : ∀ y, dh ℓ (H₂ y) = -((H₂ ᵥ* E) ᵥ* L₂) y := fun y => dh_postRow h₂ u w η ℓ ud ηd y
  -- the two rows give the same row after the shift by `z + t`
  have shift : H₂ ᵥ* E = H₁ ᵥ* E := by
    funext q
    change ∑ p, H₂ p * E p q = ∑ p, H₁ p * E p q
    refine sum_congr rfl fun p _ => ?_
    rw [hE, toep_X_pow]
    split_ifs with c
    · rw [show H₂ p = H₁ p from common p (by omega)]
    · rw [mul_zero, mul_zero]
  have d0 := congrArg (dh ℓ) scalar
  rw [dh_sum, dh_zero] at d0
  have term : ∀ l, dh ℓ ((H₂ l - H₁ l) * f l)
      = (((H₁ ᵥ* E) ᵥ* L₁) l - ((H₁ ᵥ* E) ᵥ* L₂) l) * f l
        + (H₂ l - H₁ l) * toep n (PowerSeries.trunc z u : PowerSeries HField) l s := by
    intro l
    rw [dh_mul, sub_eq_add_neg (H₂ l), dh_add, dh_neg, d₁, d₂, shift,
      dh_postForce u hu ℓ hℓv l s hs]
    ring
  rw [sum_congr rfl fun l _ => term l, sum_add_distrib] at d0
  have first : ∑ l, (((H₁ ᵥ* E) ᵥ* L₁) l - ((H₁ ᵥ* E) ᵥ* L₂) l) * f l
      = -((H₁ ᵥ* E) ⬝ᵥ ((L₂ - L₁) *ᵥ f)) := by
    change (((H₁ ᵥ* E) ᵥ* L₁) - ((H₁ ᵥ* E) ᵥ* L₂)) ⬝ᵥ f = _
    rw [sub_dotProduct, sub_mulVec, dotProduct_sub, neg_sub]
    simp only [dotProduct_mulVec]
  rw [first, neg_add_eq_zero] at d0
  refine d0.symm.trans (sum_congr rfl fun q _ => ?_)
  congr 1
  change ∑ p, H₁ p * E p q = _
  refine sum_congr rfl fun p _ => ?_
  rw [hE, toep_X_pow, hℓv, mul_ite, mul_one, mul_zero]

end Bottom

/-! ### The downward substitution -/

/-- **The downward substitution in `eq:suffix`.**  If the right side vanishes at every `t ≥ δ`,
a row supported before column `z` is supported before `δ`. -/
theorem support_below_of_suffix {K : Type*} [Field K] {U : PowerSeries K} (U0 : coeff 0 U = 1)
    (B : Fin (n + 1) → K) {δ z : ℕ} (supp : ∀ l : Fin (n + 1), z ≤ l.val → B l = 0)
    (eq : ∀ s : Fin (n + 1), δ ≤ s.val → s.val < z →
      ∑ l : Fin (n + 1), B l * (if s ≤ l then coeff (l.val - s.val) U else 0) = 0) :
    ∀ l : Fin (n + 1), δ ≤ l.val → B l = 0 := by
  intro l hl
  induction hm : n + 1 - l.val using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    rcases le_or_gt z l.val with hz | hz
    · exact supp l hz
    have e := eq l hl hz
    rw [sum_eq_single l] at e
    · rwa [ite_eq_left le_rfl, Nat.sub_self, U0, mul_one] at e
    · intro p _ hp
      split_ifs with c
      · have c' : l.val ≤ p.val := c
        have : p.val ≠ l.val := fun d => hp (Fin.ext d)
        rw [ih (n + 1 - p.val) (by omega) p (by omega) rfl, zero_mul]
      · rw [mul_zero]
    · exact fun c => absurd (mem_univ _) c

/-! ### The two rows of the bottom pair -/

/-- **The bottom step of `lem:whole-force`.**  Besides the scalar equation `B f = 0`, the
hypotheses are those facts of the paper's proof which use the openings and stops of the two gaps:

* `end₁`, `end₂`: both rows end before column `2z`;
* `products`: the terms of `eq:suffix` vanish from `δ` on;
* `rows`: the earlier compensated rows `1, …, δ - 1` of `B_* = M_{1/u}(L_2 - L_1)` vanish;
* `minimal`, `visible`: `B_*` has minimal rank among its completions (`lem:visible`), and a
  visible entry of a row `≥ δ` lies in a column `≥ δ`;
* `zeroth`: `ψ_0 ≠ 0`, or row zero of `B_*` vanishes. -/
theorem postRow_eq_of_data {L₁ L₂ : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂) {z δ : ℕ} (z0 : 0 < z)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ k < z, coeff k u ∈ lettersBefore z)
    (w : Fin (n + 1)) (η : HField)
    (hinv : ∀ k ≤ w.val, coeff k u⁻¹ ∈ lettersBefore z)
    (hη : η ∈ lettersBefore (z + δ)) (hδ : δ < z)
    (end₁ : ∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u L₁ w η l = 0)
    (end₂ : ∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u L₂ w η l = 0)
    (scalar : ∑ l, (postRow u L₂ w η l - postRow u L₁ w η l) * postForce u z l = 0)
    (products : ∀ t, δ ≤ t → t < z → ∀ p q : Fin (n + 1), p.val = q.val + (z + t) →
      postRow u L₁ w η p * ((L₂ - L₁) *ᵥ fun l => postForce u z l) q = 0)
    (V : Fin (n + 1) → Fin (n + 1) → Prop)
    (minimal : ∀ W : Matrix (Fin (n + 1)) (Fin (n + 1)) HField,
      (∀ i j, V i j → W i j = (toep n u⁻¹ * (L₂ - L₁)) i j) →
        (toep n u⁻¹ * (L₂ - L₁)).rank ≤ W.rank)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ → (toep n u⁻¹ * (L₂ - L₁)) i = 0)
    (visible : ∀ i j : Fin (n + 1), δ ≤ i.val → V i j → δ ≤ j.val)
    (zeroth : ((L₂ - L₁) *ᵥ fun l => postForce u z l) 0 ≠ 0
      ∨ (toep n u⁻¹ * (L₂ - L₁)) 0 = 0) :
    postRow u L₁ w η = postRow u L₂ w η := by
  set f : Fin (n + 1) → HField := fun l => postForce u z l with hf
  set B : Fin (n + 1) → HField := fun l => postRow u L₂ w η l - postRow u L₁ w η l with hB
  set Z := toep n u⁻¹ * (L₂ - L₁) with hZ
  have common : ∀ l : Fin (n + 1), z ≤ l.val → postRow u L₂ w η l = postRow u L₁ w η l :=
    fun l hl => postRow_suffix_eq h₁ h₂ z0 u u0 hu w η
      (fun k hk => lettersBefore_mono (by omega) (hinv k hk))
      (lettersBefore_mono (by omega) hη) end₁ end₂ scalar l hl
  have supp : ∀ l : Fin (n + 1), δ ≤ l.val → B l = 0 := by
    have U0 : coeff 0 (PowerSeries.trunc z u : PowerSeries HField) = 1 := by
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc, ite_eq_left z0, u0]
    refine support_below_of_suffix (z := z) U0 B
      (fun l hl => by rw [hB]; exact sub_eq_zero.2 (common l hl)) fun s hs hsz => ?_
    have e := postRow_suffix_identity h₁ h₂ z0 u hu w η hinv hη hs s rfl common scalar
    refine e.trans (sum_eq_zero fun q _ => ?_)
    rw [sum_mul]
    refine sum_eq_zero fun p _ => ?_
    split_ifs with c
    · exact products _ hs hsz p q c
    · rw [zero_mul]
  have row0 : ∀ j, (toep n u⁻¹ : Matrix _ _ HField) 0 j = if j = 0 then 1 else 0 := by
    intro j
    rw [toep, of_apply]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [ite_eq_left le_rfl, ite_eq_left rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    · rw [ite_eq_right (by rwa [Fin.le_zero_iff]), ite_eq_right hj]
  have Z0 : Z 0 = (L₂ - L₁) 0 := by
    funext j
    rw [hZ, mul_apply, sum_eq_single 0]
    · rw [row0, ite_eq_left rfl, one_mul]
    · exact fun b _ hb => by rw [row0, ite_eq_right hb, zero_mul]
    · exact fun c => absurd (mem_univ _) c
  have Bdef : (fun j => Z w j - η * Z 0 j) = B := by
    funext j
    have e : (toep n u⁻¹ : Matrix _ _ HField) * (L₂ - L₁)
        = toep n u⁻¹ * L₂ - toep n u⁻¹ * L₁ := Matrix.mul_sub _ _ _
    have e2 : Z 0 j = L₂ 0 j - L₁ 0 j := by rw [Z0]; rfl
    rw [e2, hB, hZ, e, Matrix.sub_apply]
    simp only [postRow]
    ring
  obtain ⟨c, hc⟩ := mem_span_of_visible_minimal Z V minimal δ rows visible w η fun j hj => by
    have := supp j hj
    rwa [← Bdef] at this
  rw [Bdef] at hc
  have B0 : B = 0 := by
    rcases zeroth with h0 | h0
    · have : c * ((L₂ - L₁) *ᵥ f) 0 = 0 := by
        have e : B ⬝ᵥ f = 0 := scalar
        rw [hc, smul_dotProduct, smul_eq_mul, Z0] at e
        exact e
      rw [hc, (mul_eq_zero.1 this).resolve_right h0, zero_smul]
    · rw [hc, h0, smul_zero]
  funext l
  exact (sub_eq_zero.1 (congrFun B0 l)).symm

/-- The hypotheses of `postRow_eq_of_data` are consistent: equal weak inverses, `z` beyond the
window. -/
example {S P : Finset (Fin (n + 1))} {L : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    (h : IsPaddedInverse (heatSquare n) S P L) (w : Fin (n + 1)) :
    postRow 1 L w 0 = postRow 1 L w 0 := by
  have one : ∀ (b k : ℕ), coeff k (1 : PowerSeries HField) ∈ lettersBefore b := by
    intro b k
    rw [PowerSeries.coeff_one]
    split_ifs
    exacts [(lettersBefore b).one_mem, (lettersBefore b).zero_mem]
  have inv1 : (1 : PowerSeries HField)⁻¹ = 1 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp), one_mul]
  refine postRow_eq_of_data h h (z := n + 1) (δ := 0) (Nat.succ_pos n) 1 (by simp)
    (fun k _ => one _ k) w 0 (fun k _ => by rw [inv1]; exact one _ k)
    (lettersBefore (n + 1 + 0)).zero_mem (Nat.succ_pos n) (fun l hl => by omega)
    (fun l hl => by omega) (by simp) (fun t _ _ p q _ => by simp) (fun _ _ => False)
    (fun W _ => by simp) (fun _ _ hi => by omega) (fun _ _ _ c => c.elim)
    (Or.inr (by rw [sub_self, Matrix.mul_zero]; rfl))

end SkewExistenceAyb.Forces
