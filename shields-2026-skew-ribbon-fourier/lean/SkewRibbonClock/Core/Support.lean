/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/Support.lean (the mixed-derivative route to the profile, repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.Mixed
import SkewRibbonClock.Core.SignedSupport
import SkewRibbonClock.Core.ZModSubgroup

/-!
# Signs of the two differences

Formalizes `shields-2026-skew-ribbon-clock.tex`, sections `sec:boundary` and `sec:support`
(the oddness and disjointness of the supports of `α`, `β`, and the sum rule
`1 = f_b β_{a+b} + f_a α_{a+b}`).
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset MvPolynomial

section Pointwise

variable {N : ℕ} {F H : Finset ℕ}

theorem alpha_cases (F H : Finset ℕ) (k : ℕ) :
    alpha F H k = 0 ∨ alpha F H k = 1 ∨ alpha F H k = -1 := by
  have h1 := sgn_cases F k
  have h2 := sgn_cases H k
  unfold alpha
  omega

theorem beta_cases (N : ℕ) (F H : Finset ℕ) (k : ℕ) :
    beta N F H k = 0 ∨ beta N F H k = 1 ∨ beta N F H k = -1 := by
  have h1 := sgn_cases F k
  have h2 := sgn_cases (revCuts N H) k
  unfold beta
  omega

/-- `α` is odd on the proper positions. -/
theorem alpha_odd (hc : Consistent N F H) {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    alpha F H (N - k) = -alpha F H k := by
  have lin := linear_rel hc hk hkN
  rw [sgn_rev N F hk hkN.le, sgn_rev N H hk hkN.le] at lin
  have h1 := sgn_cases F k
  have h2 := sgn_cases H k
  have h3 := sgn_cases F (N - k)
  have h4 := sgn_cases H (N - k)
  unfold alpha
  omega

/-- `β` is odd on the proper positions. -/
theorem beta_odd (hc : Consistent N F H) {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    beta N F H (N - k) = -beta N F H k := by
  have lin := linear_rel hc hk hkN
  rw [sgn_rev N F hk hkN.le, sgn_rev N H hk hkN.le] at lin
  have h1 := sgn_cases F k
  have h2 := sgn_cases H (N - k)
  have h3 := sgn_cases F (N - k)
  have h4 := sgn_cases H k
  unfold beta
  rw [sgn_rev N H hk hkN.le, sgn_rev N H (by omega) (by omega), show N - (N - k) = k by omega]
  omega

/-- The supports `A` of `α` and `B` of `β` are disjoint on the proper positions. -/
theorem alpha_eq_zero_or_beta_eq_zero (hc : Consistent N F H) {k : ℕ} (hk : 0 < k)
    (hkN : k < N) : alpha F H k = 0 ∨ beta N F H k = 0 := by
  have lin := linear_rel hc hk hkN
  have h1 := sgn_cases F k
  have h2 := sgn_cases H k
  have h3 := sgn_cases (revCuts N F) k
  have h4 := sgn_cases (revCuts N H) k
  unfold alpha beta
  omega

/-- On `A`, `α_k = f_k`. -/
theorem alpha_eq_sgn {k : ℕ} (h : alpha F H k ≠ 0) : alpha F H k = sgn F k := by
  have h1 := sgn_cases F k
  have h2 := sgn_cases H k
  unfold alpha at *
  omega

/-- On `B`, `β_k = f_k`. -/
theorem beta_eq_sgn {k : ℕ} (h : beta N F H k ≠ 0) : beta N F H k = sgn F k := by
  have h1 := sgn_cases F k
  have h2 := sgn_cases (revCuts N H) k
  unfold beta at *
  omega

/-- A neutral proper position: all four signs agree. -/
theorem neutral_signs (hc : Consistent N F H) {k : ℕ} (hk : 0 < k) (hkN : k < N)
    (ha : alpha F H k = 0) (hb : beta N F H k = 0) :
    sgn F k = sgn H k ∧ sgn F k = sgn (revCuts N H) k ∧ sgn F k = sgn (revCuts N F) k := by
  have lin := linear_rel hc hk hkN
  have h1 := sgn_cases F k
  have h2 := sgn_cases H k
  have h3 := sgn_cases (revCuts N F) k
  have h4 := sgn_cases (revCuts N H) k
  unfold alpha beta at *
  omega

end Pointwise

section Derivative

variable {N : ℕ} {F H : Finset ℕ}

theorem sqf_weight (J : Finset ℕ) : (sqf J).sum (fun i e => i * e) = sig J := by
  unfold Finsupp.sum sig
  rw [show (sqf J).support = J from Finset.ext fun x => mem_support_sqf]
  exact Finset.sum_congr rfl fun i hi => by rw [sqf_apply, if_pos hi]; simp

/-- A nonzero mixed coefficient of `zp F W i` at `J` has weight `i = σ(J)`. -/
theorem eq_sig_of_mcoef_ne (F W : Finset ℕ) {i : ℕ} {J : Finset ℕ} (h : mcoef (zp F W i) J ≠ 0) :
    i = sig J := by
  have := zp_weight F W i h
  rw [sqf_weight] at this
  exact this.symm

/-- The Leibniz rule for a two-element index set. -/
theorem mcoef_mul_pair (P Q : VRing) {a b : ℕ} (hab : a ≠ b) :
    mcoef (P * Q) {a, b} = mcoef P ∅ * mcoef Q {a, b} + mcoef P {a} * mcoef Q {b}
      + mcoef P {b} * mcoef Q {a} + mcoef P {a, b} * mcoef Q ∅ := by
  have hps : ({b} : Finset ℕ).powerset = {∅, {b}} := by
    ext J
    simp [Finset.subset_singleton_iff]
  have hsd : ({a, b} : Finset ℕ) \ {a} = {b} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · exact absurd rfl h
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, fun h => hab h.symm⟩
  have hsd' : ({a, b} : Finset ℕ) \ {b} = {a} := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, h⟩
      · rfl
      · exact absurd rfl h
    · rintro rfl; exact ⟨Or.inl rfl, hab⟩
  rw [mcoef_mul, show ({a, b} : Finset ℕ) = insert a {b} from rfl,
    Finset.sum_powerset_insert (by simpa using hab), hps,
    Finset.sum_pair (by simp [Finset.ext_iff]), Finset.sum_pair (by simp [Finset.ext_iff])]
  simp only [Finset.insert_empty, Finset.sdiff_empty, Finset.sdiff_self]
  rw [show insert a ({b} : Finset ℕ) = {a, b} from rfl, hsd', hsd]
  ring

theorem sig_singleton (k : ℕ) : sig {k} = k := by simp [sig]

theorem mcoef_zp_single_of_ne (F W : Finset ℕ) {i k : ℕ} (h : i ≠ k) :
    mcoef (zp F W i) {k} = 0 := by
  by_contra hne
  have := eq_sig_of_mcoef_ne F W hne
  rw [sig_singleton] at this
  exact h this

theorem alpha_ne_zero_iff {k : ℕ} : alpha F H k ≠ 0 ↔ sgn F k ≠ sgn H k := by
  have h1 := sgn_cases F k
  have h2 := sgn_cases H k
  unfold alpha
  omega

theorem beta_ne_zero_iff {k : ℕ} : beta N F H k ≠ 0 ↔ sgn F k ≠ sgn (revCuts N H) k := by
  have h1 := sgn_cases F k
  have h2 := sgn_cases (revCuts N H) k
  unfold beta
  omega

/-- The mixed derivative of `(XY)_{a+b}` in `v_a, v_b`. -/
theorem mcoef_zxy_pair (N : ℕ) (F H : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    mcoef (zxy N F H (a + b)) {a, b} =
      mcoef (zp F H a) {a} * mcoef (zp F (revCuts N H) b) {b}
        + mcoef (zp F H b) {b} * mcoef (zp F (revCuts N H) a) {a} := by
  unfold zxy
  rw [mcoef_sum]
  have key : ∀ i ∈ Finset.Ioo 0 (a + b),
      mcoef (zp F H i * zp F (revCuts N H) (a + b - i)) {a, b} =
        (if i = a then mcoef (zp F H a) {a} * mcoef (zp F (revCuts N H) b) {b} else 0)
        + (if i = b then mcoef (zp F H b) {b} * mcoef (zp F (revCuts N H) a) {a} else 0) := by
    intro i hi
    have hi' := Finset.mem_Ioo.mp hi
    rw [mcoef_mul_pair _ _ hab, mcoef_zp_empty F H hi'.1,
      mcoef_zp_empty F _ (by omega : 0 < a + b - i)]
    by_cases hia : i = a
    · subst hia
      have hne : i ≠ b := fun h => hab (by omega)
      rw [mcoef_zp_single_of_ne F H hne, if_pos rfl, if_neg hne,
        show i + b - i = b by omega]
      simp
    · by_cases hib : i = b
      · subst hib
        rw [mcoef_zp_single_of_ne F H hia, if_neg hia, if_pos rfl,
          show a + i - i = a by omega]
        simp
      · rw [mcoef_zp_single_of_ne F H hia, mcoef_zp_single_of_ne F H hib, if_neg hia,
          if_neg hib]
        simp
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_Ioo.mpr ⟨ha, by omega⟩), if_pos (Finset.mem_Ioo.mpr ⟨hb, by omega⟩)]

/-- Differentiating `eq:mixed` in `v_a, v_b` at zero, for `a ∈ A`, `b ∈ B`, `a + b < N`:
`f_b β_{a+b} + f_a α_{a+b} = 1`. -/
theorem pair_rel (hc : Consistent N F H) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < N)
    (hA : alpha F H a ≠ 0) (hB : beta N F H b ≠ 0) :
    sgn F b * beta N F H (a + b) + sgn F a * alpha F H (a + b) = 1 := by
  have hne : a ≠ b := by
    rintro rfl
    rcases alpha_eq_zero_or_beta_eq_zero hc ha (by omega) with h | h
    · exact hA h
    · exact hB h
  have hbA : alpha F H b = 0 := by
    rcases alpha_eq_zero_or_beta_eq_zero hc hb (by omega) with h | h
    · exact h
    · exact absurd h hB
  have haB : beta N F H a = 0 := by
    rcases alpha_eq_zero_or_beta_eq_zero hc ha (by omega) with h | h
    · exact absurd h hA
    · exact h
  have hmix := mixed_eq hc (k := a + b) (by omega) hab
  have h := congrArg (fun P => mcoef P {a, b}) hmix
  rw [mcoef_zxy_pair N F H ha hb hne, mcoef_zp_single F _ ha, mcoef_zp_single F _ hb,
    mcoef_zp_single F _ ha, mcoef_zp_single F _ hb, mcoef_sum] at h
  have hA' := alpha_ne_zero_iff.mp hA
  have hB' := beta_ne_zero_iff.mp hB
  have hbA' : ¬ sgn F b ≠ sgn H b := fun h' => alpha_ne_zero_iff.mpr h' hbA
  have haB' : ¬ sgn F a ≠ sgn (revCuts N H) a := fun h' => beta_ne_zero_iff.mpr h' haB
  have hterm : ∀ j ∈ Finset.Ioo 0 (a + b),
      mcoef (X j * ((if sgn F j ≠ sgn (revCuts N F) (a + b) then zxy N F H (a + b - j) else 0)
          + C (sgn F j * beta N F H (a + b)) * zp F H (a + b - j)
          + C (sgn F j * alpha F H (a + b)) * zp F (revCuts N H) (a + b - j))) {a, b}
      = if j ∈ ({a, b} : Finset ℕ) then
          mcoef ((if sgn F j ≠ sgn (revCuts N F) (a + b) then zxy N F H (a + b - j) else 0)
          + C (sgn F j * beta N F H (a + b)) * zp F H (a + b - j)
          + C (sgn F j * alpha F H (a + b)) * zp F (revCuts N H) (a + b - j))
            (({a, b} : Finset ℕ).erase j) else 0 := fun j _ => mcoef_X_mul _ _ _
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
    Finset.inter_eq_right.mpr (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact Finset.mem_Ioo.mpr ⟨by omega, by omega⟩),
    Finset.sum_pair hne] at h
  have he1 : ({a, b} : Finset ℕ).erase a = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, rfl | rfl⟩
      · exact absurd rfl h1
      · rfl
    · rintro rfl; exact ⟨fun h' => hne h'.symm, Or.inr rfl⟩
  have he2 : ({a, b} : Finset ℕ).erase b = {a} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨h1, rfl | rfl⟩
      · rfl
      · exact absurd rfl h1
    · rintro rfl; exact ⟨hne, Or.inl rfl⟩
  rw [he1, he2, show a + b - a = b by omega, show a + b - b = a by omega] at h
  simp only [mcoef_add, mcoef_C_mul, mcoef_zp_single F _ ha,
    mcoef_zp_single F _ hb, hA', hB', hbA', haB', ne_eq, if_false, if_true,
    not_false_eq_true] at h
  have hz : ∀ (c : Prop) [Decidable c] (m : ℕ),
      mcoef (if c then zxy N F H m else 0) {m} = 0 := by
    intro c _ m
    split_ifs
    · exact mcoef_zxy_single N F H m
    · exact mcoef_zero _
  rw [hz, hz] at h
  linarith

/-- `a ∈ A`, `b ∈ B`, `a + b < N`: the sum lies in `A` with the sign of `a`, or in `B` with the
sign of `b`. -/
theorem pair_sum (hc : Consistent N F H) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : a + b < N)
    (hA : alpha F H a ≠ 0) (hB : beta N F H b ≠ 0) :
    alpha F H (a + b) = alpha F H a ∨ beta N F H (a + b) = beta N F H b := by
  have h := pair_rel hc ha hb hab hA hB
  have hab' := alpha_eq_zero_or_beta_eq_zero hc (k := a + b) (by omega) hab
  rw [alpha_eq_sgn hA, beta_eq_sgn hB]
  rcases sgn_cases F a with h1 | h1 <;> rcases sgn_cases F b with h2 | h2 <;>
    rw [h1, h2] at h ⊢ <;> rcases hab' with h3 | h3 <;> rw [h3] at h ⊢ <;> omega

end Derivative

section Cyclic

variable {N : ℕ} {F H : Finset ℕ}

/-- `α` on `ℤ/N`, extended by zero at zero. -/
def alphaZ (N : ℕ) (F H : Finset ℕ) (x : ZMod N) : ℤ :=
  if x.val = 0 then 0 else alpha F H x.val

/-- `β` on `ℤ/N`, extended by zero at zero. -/
def betaZ (N : ℕ) (F H : Finset ℕ) (x : ZMod N) : ℤ :=
  if x.val = 0 then 0 else beta N F H x.val

theorem alphaZ_zero : alphaZ N F H 0 = 0 := by simp [alphaZ]

theorem betaZ_zero : betaZ N F H 0 = 0 := by simp [betaZ]

theorem alphaZ_cases (x : ZMod N) :
    alphaZ N F H x = 0 ∨ alphaZ N F H x = 1 ∨ alphaZ N F H x = -1 := by
  unfold alphaZ
  split_ifs
  · exact Or.inl rfl
  · exact alpha_cases F H _

theorem betaZ_cases (x : ZMod N) :
    betaZ N F H x = 0 ∨ betaZ N F H x = 1 ∨ betaZ N F H x = -1 := by
  unfold betaZ
  split_ifs
  · exact Or.inl rfl
  · exact beta_cases N F H _

theorem alphaZ_natCast {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    alphaZ N F H (k : ZMod N) = alpha F H k := by
  unfold alphaZ
  rw [ZMod.val_natCast_of_lt hkN, if_neg hk.ne']

theorem betaZ_natCast {k : ℕ} (hk : 0 < k) (hkN : k < N) :
    betaZ N F H (k : ZMod N) = beta N F H k := by
  unfold betaZ
  rw [ZMod.val_natCast_of_lt hkN, if_neg hk.ne']

variable [NeZero N]

theorem alphaZ_neg (hc : Consistent N F H) (x : ZMod N) :
    alphaZ N F H (-x) = -alphaZ N F H x := by
  by_cases hx : x = 0
  · subst hx; simp [alphaZ_zero]
  · have hv : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    have hlt := ZMod.val_lt x
    have hn : (-x).val = N - x.val := by rw [ZMod.neg_val, if_neg hx]
    unfold alphaZ
    rw [hn, if_neg (by omega), if_neg hv.ne']
    exact alpha_odd hc hv hlt

theorem betaZ_neg (hc : Consistent N F H) (x : ZMod N) :
    betaZ N F H (-x) = -betaZ N F H x := by
  by_cases hx : x = 0
  · subst hx; simp [betaZ_zero]
  · have hv : 0 < x.val := Nat.pos_of_ne_zero (fun h => hx ((ZMod.val_eq_zero x).mp h))
    have hlt := ZMod.val_lt x
    have hn : (-x).val = N - x.val := by rw [ZMod.neg_val, if_neg hx]
    unfold betaZ
    rw [hn, if_neg (by omega), if_neg hv.ne']
    exact beta_odd hc hv hlt

theorem alphaZ_eq_zero_or_betaZ_eq_zero (hc : Consistent N F H) (x : ZMod N) :
    alphaZ N F H x = 0 ∨ betaZ N F H x = 0 := by
  by_cases h0 : x.val = 0
  · left; simp [alphaZ, h0]
  · have hlt := ZMod.val_lt x
    unfold alphaZ betaZ
    rw [if_neg h0, if_neg h0]
    exact alpha_eq_zero_or_beta_eq_zero hc (Nat.pos_of_ne_zero h0) hlt

omit [NeZero N] in
/-- The sum rule of `sec:support` on `ℤ/N`, for `a + b < N` as integers. -/
theorem sum_rule_lt (hc : Consistent N F H) {x y : ZMod N} (hx : alphaZ N F H x ≠ 0)
    (hy : betaZ N F H y ≠ 0) (hlt : x.val + y.val < N) :
    alphaZ N F H (x + y) = alphaZ N F H x ∨ betaZ N F H (x + y) = betaZ N F H y := by
  have hx0 : x.val ≠ 0 := fun h => hx (by simp [alphaZ, h])
  have hy0 : y.val ≠ 0 := fun h => hy (by simp [betaZ, h])
  have hv : (x + y).val = x.val + y.val := ZMod.val_add_of_lt hlt
  have hA : alpha F H x.val ≠ 0 := by simpa [alphaZ, hx0] using hx
  have hB : beta N F H y.val ≠ 0 := by simpa [betaZ, hy0] using hy
  have := pair_sum hc (Nat.pos_of_ne_zero hx0) (Nat.pos_of_ne_zero hy0) hlt hA hB
  unfold alphaZ betaZ
  have h1 : ¬ x.val + y.val = 0 := by omega
  simp only [hv, h1, hx0, hy0, if_false]
  exact this

/-- The sum rule of `sec:support` on `ℤ/N`: for `a ∈ A`, `b ∈ B`, the sum `a + b` lies in `A`
with the sign of `a` or in `B` with the sign of `b`. -/
theorem sum_rule (hc : Consistent N F H) {x y : ZMod N} (hx : alphaZ N F H x ≠ 0)
    (hy : betaZ N F H y ≠ 0) :
    alphaZ N F H (x + y) = alphaZ N F H x ∨ betaZ N F H (x + y) = betaZ N F H y := by
  have hx0 : x.val ≠ 0 := fun h => hx (by simp [alphaZ, h])
  have hy0 : y.val ≠ 0 := fun h => hy (by simp [betaZ, h])
  have hxN := ZMod.val_lt x
  have hyN := ZMod.val_lt y
  by_cases hlt : x.val + y.val < N
  · exact sum_rule_lt hc hx hy hlt
  · have hge : N ≤ x.val + y.val := by omega
    have hv : (x + y).val = x.val + y.val - N := by
      have := ZMod.val_add_val_of_le hge
      omega
    by_cases hxy : x + y = 0
    · exfalso
      have hyx : y = -x := eq_neg_of_add_eq_zero_right hxy
      have h1 := alphaZ_neg hc x
      rw [← hyx] at h1
      rcases alphaZ_eq_zero_or_betaZ_eq_zero hc y with h2 | h2
      · exact hx (by omega)
      · exact hy h2
    · have hne : x.val + y.val ≠ N := by
        intro heq
        apply hxy
        rw [← ZMod.val_eq_zero, hv]
        omega
      have hnx : (-x).val = N - x.val := by
        rw [ZMod.neg_val, if_neg (fun h => hx0 ((ZMod.val_eq_zero x).mpr h))]
      have hny : (-y).val = N - y.val := by
        rw [ZMod.neg_val, if_neg (fun h => hy0 ((ZMod.val_eq_zero y).mpr h))]
      have hx' : alphaZ N F H (-x) ≠ 0 := by rw [alphaZ_neg hc]; omega
      have hy' : betaZ N F H (-y) ≠ 0 := by rw [betaZ_neg hc]; omega
      have := sum_rule_lt hc hx' hy' (by rw [hnx, hny]; omega)
      rw [← neg_add, alphaZ_neg hc, alphaZ_neg hc, betaZ_neg hc, betaZ_neg hc] at this
      omega
end Cyclic

section Abstract

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Membership in a signed copy of the level set `{f = 1}` of an odd function. -/
theorem mem_signedImage_level {f : G → ℤ} (hodd : ∀ x, f (-x) = -f x) {η : ℤ}
    (hη : η = 1 ∨ η = -1) (z : G) :
    z ∈ signedImage η (Finset.univ.filter fun x => f x = 1) ↔ f z = η := by
  rcases hη with rfl | rfl
  · rw [mem_signedImage_one]; simp
  · rw [mem_signedImage_neg]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hodd]; omega

omit [DecidableEq G] in
/-- The abstract form of the support argument: two odd `{0, ±1}`-valued functions on a finite
abelian group with disjoint supports and the sum rule of `sec:support` have nonempty supports
only if one of the level sets `{α = 1}`, `{β = 1}` generates a proper subgroup
(`lem:signed-support`). -/
theorem closure_ne_top_of_sum_rule (α β : G → ℤ)
    (hαβ : ∀ x, α x = 0 ∨ β x = 0)
    (hαo : ∀ x, α (-x) = -α x) (hβo : ∀ x, β (-x) = -β x)
    (hsum : ∀ x y, α x ≠ 0 → β y ≠ 0 → α (x + y) = α x ∨ β (x + y) = β y)
    (hα : ∀ x, α x = 0 ∨ α x = 1 ∨ α x = -1) (hβ : ∀ x, β x = 0 ∨ β x = 1 ∨ β x = -1)
    (hA : ∃ x, α x ≠ 0) (hB : ∃ x, β x ≠ 0) :
    AddSubgroup.closure ((Finset.univ.filter fun x => α x = 1 : Finset G) : Set G) ≠ ⊤ ∨
      AddSubgroup.closure ((Finset.univ.filter fun x => β x = 1 : Finset G) : Set G) ≠ ⊤ := by
  classical
  have hα0 : α 0 = 0 := by have := hαo 0; simp at this; omega
  have hβ0 : β 0 = 0 := by have := hβo 0; simp at this; omega
  have hsmul : ∀ (f : G → ℤ), (∀ x, f (-x) = -f x) → ∀ {η : ℤ}, (η = 1 ∨ η = -1) →
      ∀ x, f x = 1 → f (η • x) = η := by
    intro f hf η hη x hx
    rcases hη with rfl | rfl
    · simpa using hx
    · simp [hf, hx]
  refine signed_support ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨x, hx⟩ := hA
    rcases hα x with h | h | h
    · exact absurd h hx
    · exact ⟨x, by simp [h]⟩
    · exact ⟨-x, by simp [hαo, h]⟩
  · obtain ⟨x, hx⟩ := hB
    rcases hβ x with h | h | h
    · exact absurd h hx
    · exact ⟨x, by simp [h]⟩
    · exact ⟨-x, by simp [hβo, h]⟩
  · simp [hα0]
  · simp [hβ0]
  · rw [Finset.disjoint_left]
    intro z hz hz'
    rw [mem_signedImage_level hαo (Or.inr rfl)] at hz'
    simp at hz
    omega
  · rw [Finset.disjoint_left]
    intro z hz hz'
    rw [mem_signedImage_level hβo (Or.inr rfl)] at hz'
    simp at hz
    omega
  · intro η θ hη hθ
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [mem_signedImage_level hαo hη] at hz
    rw [mem_signedImage_level hβo hθ] at hz'
    rcases hαβ z with h | h <;> rcases hη with rfl | rfl <;> rcases hθ with rfl | rfl <;> omega
  · intro η θ hη hθ x hx y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    have h1 := hsmul α hαo hη x hx
    have h2 := hsmul β hβo hθ y hy
    have hne1 : α (η • x) ≠ 0 := by rw [h1]; rcases hη with rfl | rfl <;> simp
    have hne2 : β (θ • y) ≠ 0 := by rw [h2]; rcases hθ with rfl | rfl <;> simp
    rw [Finset.mem_union, mem_signedImage_level hαo hη, mem_signedImage_level hβo hθ]
    rcases hsum _ _ hne1 hne2 with h | h
    · left; rw [h, h1]
    · right; rw [h, h2]

omit [DecidableEq G] in
/-- `closure_ne_top_of_sum_rule` inside a subgroup `K` containing both supports: one of the level
sets does not generate `K`. -/
theorem closure_ne_of_sum_rule (K : AddSubgroup G) (α β : G → ℤ)
    (hαβ : ∀ x, α x = 0 ∨ β x = 0)
    (hαo : ∀ x, α (-x) = -α x) (hβo : ∀ x, β (-x) = -β x)
    (hsum : ∀ x y, α x ≠ 0 → β y ≠ 0 → α (x + y) = α x ∨ β (x + y) = β y)
    (hα : ∀ x, α x = 0 ∨ α x = 1 ∨ α x = -1) (hβ : ∀ x, β x = 0 ∨ β x = 1 ∨ β x = -1)
    (hαK : ∀ x, α x ≠ 0 → x ∈ K) (hβK : ∀ x, β x ≠ 0 → x ∈ K)
    (hA : ∃ x, α x ≠ 0) (hB : ∃ x, β x ≠ 0) :
    AddSubgroup.closure ((Finset.univ.filter fun x => α x = 1 : Finset G) : Set G) ≠ K ∨
      AddSubgroup.closure ((Finset.univ.filter fun x => β x = 1 : Finset G) : Set G) ≠ K := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨hP, hQ⟩ := hcon
  have key := closure_ne_top_of_sum_rule (G := K) (fun x => α x.1) (fun x => β x.1)
    (fun x => hαβ x.1) (fun x => hαo x.1) (fun x => hβo x.1)
    (fun x y hx hy => hsum x.1 y.1 hx hy) (fun x => hα x.1) (fun x => hβ x.1)
    (by obtain ⟨x, hx⟩ := hA; exact ⟨⟨x, hαK x hx⟩, hx⟩)
    (by obtain ⟨x, hx⟩ := hB; exact ⟨⟨x, hβK x hx⟩, hx⟩)
  rcases key with h | h
  · apply h
    have e : ((Finset.univ.filter fun x : K => α x.1 = 1 : Finset K) : Set K) =
        ((↑) : K → G) ⁻¹' ((Finset.univ.filter fun x => α x = 1 : Finset G) : Set G) := by
      ext x; simp
    rw [e]
    exact closure_preimage_eq_top K _ hP
  · apply h
    have e : ((Finset.univ.filter fun x : K => β x.1 = 1 : Finset K) : Set K) =
        ((↑) : K → G) ⁻¹' ((Finset.univ.filter fun x => β x = 1 : Finset G) : Set G) := by
      ext x; simp
    rw [e]
    exact closure_preimage_eq_top K _ hQ

end Abstract

section Subgroup

variable {N : ℕ} {F H : Finset ℕ} [NeZero N]

/-- The level set `P = {α = 1}` in `ℤ/N`. -/
def PZ (N : ℕ) [NeZero N] (F H : Finset ℕ) : Finset (ZMod N) :=
  Finset.univ.filter fun x => alphaZ N F H x = 1

/-- The level set `Q = {β = 1}` in `ℤ/N`. -/
def QZ (N : ℕ) [NeZero N] (F H : Finset ℕ) : Finset (ZMod N) :=
  Finset.univ.filter fun x => betaZ N F H x = 1

/-- `lem:signed-support` applied to the pair `(α, β)` of a consistent pair of ribbons: if both
differences are nonzero, one of the level sets `{α = 1}`, `{β = 1}` generates a proper subgroup of
`ℤ/N`. -/
theorem closure_ne_top (hc : Consistent N F H) (hA : ∃ x, alphaZ N F H x ≠ 0)
    (hB : ∃ x, betaZ N F H x ≠ 0) :
    AddSubgroup.closure (PZ N F H : Set (ZMod N)) ≠ ⊤ ∨
      AddSubgroup.closure (QZ N F H : Set (ZMod N)) ≠ ⊤ :=
  closure_ne_top_of_sum_rule (alphaZ N F H) (betaZ N F H)
    (alphaZ_eq_zero_or_betaZ_eq_zero hc) (alphaZ_neg hc) (betaZ_neg hc)
    (fun _ _ hx hy => sum_rule hc hx hy) alphaZ_cases betaZ_cases hA hB

end Subgroup

end SkewRibbonClock
