/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib

/-!
# A charged sum of ages

The finite calculation of `subsec:charged-sum` (`app:cutoffs`, towards `prop:short-history`).
`ChargedSum M A W V` records the standing conditions together with `eq:charged-sum` and
`eq:charged-partner`; the last index is `L = M - 1`.

* `charged_sum_eq_zero`: if `λ` is the least active index, the active indices have greatest common
  divisor one, and either `λ > 1` or some `2 ≤ i ≤ M - 2` is active, then `V = W = 0`.
-/

namespace SkewExistenceAyb

variable {K : Type*} [Field K]

/-- The hypotheses of `subsec:charged-sum`: `A` is skew about `M / 2` with `A 0 = 0`, `W 0 = 0`,
`V` is skew about `(M - 1) / 2`, `eq:charged-sum` holds for `i, j < M - 1`, `i + j ≤ M - 1`, and
`eq:charged-partner` for `1 ≤ i < M - 1`. -/
structure ChargedSum (M : ℕ) (A W V : ℕ → K) : Prop where
  A_zero : A 0 = 0
  A_skew : ∀ i ≤ M, A (M - i) = -A i
  W_zero : W 0 = 0
  V_skew : ∀ i ≤ M - 1, V (M - 1 - i) = -V i
  sum : ∀ i j, i < M - 1 → j < M - 1 → i + j ≤ M - 1 →
    (A i + A j) * W (i + j) = A i * W j + A j * W i - if i + j = M - 2 then V i + V j else 0
  partner : ∀ i, 1 ≤ i → i < M - 1 → A i * (V 0 - V i) = A (i + 1) * (V 0 + V i)

namespace ChargedSum

variable {M : ℕ} {A W V : ℕ → K} (h : ChargedSum M A W V)

include h

/-- A split at a date other than the charged one. -/
theorem split {i j n : ℕ} (hn : i + j = n) (hi : i < M - 1) (hj : j < M - 1) (hle : n ≤ M - 1)
    (hne : n ≠ M - 2) : (A i + A j) * W n = A i * W j + A j * W i := by
  subst hn
  rw [h.sum i j hi hj hle, ite_eq_right hne, sub_zero]

/-- A split against an inactive age carries the value of `W` upward. -/
theorem shift {t j n : ℕ} (hn : t + j = n) (ht : t < M - 1) (hj : j < M - 1) (hle : n ≤ M - 1)
    (hne : n ≠ M - 2) (hAt : A t ≠ 0) (hAj : A j = 0) : W n = W j := by
  have e := h.split hn ht hj hle hne
  rw [hAj, add_zero, zero_mul, add_zero] at e
  exact mul_left_cancel₀ hAt e

/-- Splitting off zero: an active age below the last two dates has `W = 0`. -/
theorem W_eq_zero_of_active {j : ℕ} (hj : j + 2 < M) (hA : A j ≠ 0) : W j = 0 := by
  have e := h.split (i := 0) (j := j) (n := j) (zero_add _) (by omega) (by omega) (by omega)
    (by omega)
  rw [h.A_zero, h.W_zero, zero_add, zero_mul, mul_zero, add_zero] at e
  exact (mul_eq_zero.1 e).resolve_left hA

/-- A nonzero level of `W` propagates upward by every fitting active shift. -/
theorem level_step {t j : ℕ} (ht : A t ≠ 0) (hfit : j + t + 2 < M) (hW : W j ≠ 0) :
    W (j + t) = W j := by
  have hAj : A j = 0 := by
    by_contra hA
    exact hW (h.W_eq_zero_of_active (by omega) hA)
  exact h.shift (t := t) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) ht hAj

/-- If `W` vanishes then so does `V`. -/
theorem V_eq_zero [CharZero K] (hM : 2 ≤ M) (hW : ∀ i ≤ M - 1, W i = 0) :
    ∀ i ≤ M - 1, V i = 0 := by
  have step : ∀ i, i < M - 1 → V (i + 1) = V i := by
    intro i hi
    have e := h.sum i (M - 2 - i) hi (by omega) (by omega)
    rw [ite_eq_left (show i + (M - 2 - i) = M - 2 by omega), hW _ (by omega), hW _ (by omega),
      hW _ (by omega), mul_zero, mul_zero, mul_zero, add_zero, zero_sub] at e
    have r : V (M - 2 - i) = -V (i + 1) := by
      have := h.V_skew (i + 1) (by omega)
      rwa [show M - 1 - (i + 1) = M - 2 - i by omega] at this
    rw [r] at e
    linear_combination -e
  have const : ∀ i ≤ M - 1, V i = V 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      rw [step i (by omega), ih (by omega)]
  have h0 : V 0 = 0 := by
    have e := h.V_skew 0 (by omega)
    rw [Nat.sub_zero, const _ le_rfl] at e
    have : (2 : K) * V 0 = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  intro i hi
  rw [const i hi, h0]

/-- The end of the argument for `λ > 1`: once `W` vanishes off the charged date, it vanishes there
and so does `V`. -/
theorem end_of_lag [CharZero K] {lam : ℕ} (hlam : 1 < lam) (h2 : 2 * lam < M) (hA : A lam ≠ 0)
    (hlow : ∀ i, 0 < i → i < lam → A i = 0)
    (hW : ∀ i, i + 2 < M → W i = 0) : W (M - 2) = 0 := by
  have hA1 : A 1 = 0 := hlow 1 one_pos hlam
  set w := W (M - 2) with hw
  have charged : ∀ i ≤ M - 2, V (i + 1) = V i + (A i - A (i + 2)) * w := by
    intro i hi
    have e := h.sum i (M - 2 - i) (by omega) (by omega) (by omega)
    rw [ite_eq_left (show i + (M - 2 - i) = M - 2 by omega),
      show i + (M - 2 - i) = M - 2 by omega] at e
    have z1 : A i * W (M - 2 - i) = 0 := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [h.A_zero, zero_mul]
      · rw [hW (M - 2 - i) (by omega), mul_zero]
    have z2 : A (M - 2 - i) * W i = 0 := by
      rcases hi.eq_or_lt with rfl | hlt
      · rw [Nat.sub_self, h.A_zero, zero_mul]
      · rw [hW i (by omega), mul_zero]
    have rA : A (M - 2 - i) = -A (i + 2) := by
      have := h.A_skew (i + 2) (by omega)
      rwa [show M - (i + 2) = M - 2 - i by omega] at this
    have rV : V (M - 2 - i) = -V (i + 1) := by
      have := h.V_skew (i + 1) (by omega)
      rwa [show M - 1 - (i + 1) = M - 2 - i by omega] at this
    rw [z1, z2, rA, rV, ← hw] at e
    linear_combination -e
  have form : ∀ i ≤ M - 1, V i = V 0 - (A i + A (i + 1)) * w := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [zero_add, h.A_zero, hA1, add_zero, zero_mul, sub_zero]
    | succ i ih =>
      intro hi
      rw [charged i (by omega), ih (by omega)]
      ring
  have h0 : V 0 = 0 := by
    have e := h.V_skew 0 (by omega)
    rw [Nat.sub_zero, form _ le_rfl, show M - 1 + 1 = M by omega] at e
    have r1 : A (M - 1) = 0 := by rw [h.A_skew 1 (by omega), hA1, neg_zero]
    have r2 : A M = 0 := by
      have := h.A_skew 0 (by omega)
      rwa [Nat.sub_zero, h.A_zero, neg_zero] at this
    rw [r1, r2, add_zero, zero_mul, sub_zero] at e
    have : (2 : K) * V 0 = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have p := h.partner (lam - 1) (by omega) (by omega)
  rw [show lam - 1 + 1 = lam by omega, hlow (lam - 1) (by omega) (by omega), zero_mul, h0,
    zero_add] at p
  have v0 : V (lam - 1) = 0 := (mul_eq_zero.1 p.symm).resolve_left hA
  rw [form (lam - 1) (by omega), show lam - 1 + 1 = lam by omega,
    hlow (lam - 1) (by omega) (by omega), h0, zero_add, zero_sub, neg_eq_zero] at v0
  exact (mul_eq_zero.1 v0).resolve_left hA

end ChargedSum

/-- A self-map of the classes modulo `m` given by a shift which preserves every nonzero level of a
list preserves the list. -/
private theorem shift_invariant {m : ℕ} [NeZero m] (f : ZMod m → K) (s : ZMod m)
    (hf : ∀ x, f x ≠ 0 → f (x + s) = f x) : ∀ x, f (x + s) = f x := by
  classical
  intro x
  by_cases hx : f x ≠ 0
  · exact hf x hx
  rw [not_ne_iff] at hx
  rw [hx]
  by_contra hc
  set T := Finset.univ.filter fun y : ZMod m => f y = f (x + s) with hT
  have sub : T.image (· + s) ⊆ T := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hz
    rw [hT, Finset.mem_filter] at hy ⊢
    exact ⟨Finset.mem_univ _, (hf y (hy.2 ▸ hc)).trans hy.2⟩
  have eq : T.image (· + s) = T :=
    Finset.eq_of_subset_of_card_le sub
      (Finset.card_image_of_injective _ (add_left_injective s)).ge
  have : x + s ∈ T.image (· + s) := by
    rw [eq, hT, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, rfl⟩
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 this
  rw [add_right_cancel e, hT, Finset.mem_filter, hx] at hy
  exact hc hy.2.symm

omit [Field K] in
/-- A list on the classes modulo `m` invariant under a set of shifts with greatest common divisor
one is constant. -/
private theorem const_of_gcd_one {m : ℕ} [NeZero m] (f : ZMod m → K) (S : ℕ → Prop)
    (hS : ∀ t, S t → ∀ x, f (x + t) = f x) (hgcd : ∀ d : ℕ, (∀ t, S t → d ∣ t) → d = 1) :
    ∀ x, f x = f 0 := by
  let G : AddSubgroup ℤ :=
    { carrier := {n | ∀ x : ZMod m, f (x + n) = f x}
      zero_mem' := fun x => by rw [Int.cast_zero, add_zero]
      add_mem' := fun {a b} ha hb x => by
        rw [Int.cast_add, ← add_assoc, hb, ha]
      neg_mem' := fun {a} ha x => by
        have := ha (x + ((-a : ℤ) : ZMod m))
        rw [Int.cast_neg, neg_add_cancel_right] at this
        rw [Int.cast_neg]
        exact this.symm }
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic G
  have hdiv : ∀ t, S t → g.natAbs ∣ t := by
    intro t ht
    have : (t : ℤ) ∈ G := fun x => by
      rw [Int.cast_natCast]
      exact hS t ht x
    rw [hg, AddSubgroup.mem_closure_singleton] at this
    obtain ⟨k, hk⟩ := this
    have : g ∣ (t : ℤ) := ⟨k, by rw [← hk, smul_eq_mul, mul_comm]⟩
    exact Int.natAbs_dvd_natAbs.2 this
  have g1 : g.natAbs = 1 := hgcd _ hdiv
  have one : (1 : ℤ) ∈ G := by
    rw [hg, AddSubgroup.mem_closure_singleton]
    rcases Int.natAbs_eq g with e | e <;> rw [g1] at e
    · exact ⟨1, by rw [e]; rfl⟩
    · exact ⟨-1, by rw [e]; rfl⟩
  intro x
  have all : ∀ k : ℕ, f (k : ZMod m) = f 0 := by
    intro k
    induction k with
    | zero => rw [Nat.cast_zero]
    | succ k ih =>
      have := one (k : ZMod m)
      rw [Int.cast_one] at this
      rw [Nat.cast_succ, this, ih]
  have := all x.val
  rwa [ZMod.natCast_zmod_val] at this

namespace ChargedSum

variable {M : ℕ} {A W V : ℕ → K} (h : ChargedSum M A W V)

include h

/-- The case `λ > 1`, `A (λ + 1) = 0`. -/
theorem lag_gap [CharZero K] {lam : ℕ} (hlam : 1 < lam) (h2 : 2 * lam < M) (hA : A lam ≠ 0)
    (hlow : ∀ i, 0 < i → i < lam → A i = 0) (hgap : A (lam + 1) = 0)
    (hgcd : ∀ d : ℕ, (∀ i < M, A i ≠ 0 → d ∣ i) → d = 1) :
    (∀ i, i + 2 < M → W i = 0) ∧ W (M - 1) = 0 := by
  classical
  have low0 : ∀ i < lam, A i = 0 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    exacts [h.A_zero, hlow i h0 hi]
  have high : ∀ i < M, M - lam < i → A i = 0 := by
    intro i hi hi'
    have := h.A_skew (M - i) (by omega)
    rwa [show M - (M - i) = i by omega, low0 (M - i) (by omega), neg_zero] at this
  have top : A (M - lam) = -A lam := h.A_skew lam (by omega)
  have htop : A (M - lam) ≠ 0 := by rwa [top, neg_ne_zero]
  have gap' : A (M - lam - 1) = 0 := by
    have := h.A_skew (lam + 1) (by omega)
    rwa [show M - (lam + 1) = M - lam - 1 by omega, hgap, neg_zero] at this
  -- the first active age with a value other than `A lam`
  have ex : ∃ t, t < M ∧ A t ≠ 0 ∧ A t ≠ A lam := by
    refine ⟨M - lam, by omega, htop, fun e => hA ?_⟩
    rw [top] at e
    have : (2 : K) * A lam = 0 := by linear_combination -e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  obtain ⟨t, ⟨htM, htA, htne⟩, htmin⟩ :
      ∃ t, (t < M ∧ A t ≠ 0 ∧ A t ≠ A lam) ∧
        ∀ j < t, ¬(j < M ∧ A j ≠ 0 ∧ A j ≠ A lam) :=
    ⟨Nat.find ex, Nat.find_spec ex, fun j hj => Nat.find_min ex hj⟩
  have htl : lam + 2 ≤ t := by
    by_contra hc
    rcases lt_trichotomy t lam with c | c | c
    · exact htA (low0 t c)
    · exact htne (by rw [c])
    · exact htA (by rw [show t = lam + 1 by omega, hgap])
  have htu : t ≤ M - lam := by
    by_contra hc
    exact htA (high t htM (by omega))
  set p := M - t with hp
  have hpA : A p = -A t := h.A_skew t (by omega)
  have hpne : A p ≠ 0 := by rwa [hpA, neg_ne_zero]
  have hpl : lam ≤ p := by omega
  have hpu : p + lam + 2 ≤ M := by omega
  have hWp : W p = 0 := h.W_eq_zero_of_active (by omega) hpne
  -- the step `p` is a period through `M - 3`
  have per : ∀ j, j + p + 2 < M → W (j + p) = W j := by
    intro j hj
    by_cases hAj : A j = 0
    · exact h.shift (t := p) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega)
        hpne hAj
    · have hWj : W j = 0 := h.W_eq_zero_of_active (by omega) hAj
      have ej : A j = A lam := by
        by_contra c
        exact htmin j (by omega) ⟨by omega, hAj, c⟩
      have e := h.split (i := j) (j := p) (n := j + p) rfl (by omega) (by omega) (by omega)
        (by omega)
      rw [hWj, hWp, mul_zero, mul_zero, add_zero, ej, hpA, ← sub_eq_add_neg] at e
      rw [hWj]
      exact (mul_eq_zero.1 e).resolve_left (sub_ne_zero.2 htne.symm)
  have permul : ∀ k j, j + k * p + 2 < M → W (j + k * p) = W j := by
    intro k
    induction k with
    | zero => intro j _; rw [zero_mul, add_zero]
    | succ k ih =>
      intro j hj
      rw [Nat.succ_mul, ← Nat.add_assoc] at hj ⊢
      rw [per _ (by omega), ih j (by omega)]
  have permod : ∀ j, j + 2 < M → W j = W (j % p) := by
    intro j hj
    have e := Nat.mod_add_div' j p
    have := permul (j / p) (j % p) (by omega)
    rwa [e] at this
  -- the step `lam` is a period through `M - 3`
  have : NeZero p := ⟨by omega⟩
  have inv : ∀ x : ZMod p, W (x + (lam : ZMod p)).val = W x.val := by
    refine shift_invariant (fun x : ZMod p => W x.val) _ fun x hx => ?_
    have hv := ZMod.val_lt x
    have e : (x + (lam : ZMod p)).val = (x.val + lam) % p := by
      rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
    change W (x + (lam : ZMod p)).val = W x.val
    rw [e, ← permod _ (by omega)]
    exact h.level_step hA (by omega) hx
  have perl : ∀ j, j + lam + 2 < M → W (j + lam) = W j := by
    intro j hj
    have := inv (j : ZMod p)
    rw [← Nat.cast_add, ZMod.val_natCast, ZMod.val_natCast, ← permod _ (by omega),
      ← permod _ (by omega)] at this
    exact this
  have perlmod : ∀ j, j + 2 < M → W j = W (j % lam) := by
    intro j hj
    have main : ∀ k r, r + k * lam + 2 < M → W (r + k * lam) = W r := by
      intro k
      induction k with
      | zero => intro r _; rw [zero_mul, add_zero]
      | succ k ih =>
        intro r hr
        rw [Nat.succ_mul, ← Nat.add_assoc] at hr ⊢
        rw [perl _ (by omega), ih r (by omega)]
    have e := Nat.mod_add_div' j lam
    have := main (j / lam) (j % lam) (by omega)
    rwa [e] at this
  -- the two clean splits at the last date
  have L1 : W (M - 1) = W (M - lam - 1) :=
    h.shift (t := lam) (j := M - lam - 1) (by omega) (by omega) (by omega) le_rfl (by omega) hA gap'
  have L2 : W (M - 1) = W (lam - 1) :=
    h.shift (t := M - lam) (j := lam - 1) (by omega) (by omega) (by omega) le_rfl (by omega) htop
      (low0 _ (by omega))
  -- the cycle of length `lam`
  have : NeZero lam := ⟨by omega⟩
  let f : ZMod lam → K := fun x => W x.val
  have fcast : ∀ j, j + 2 < M → f (j : ZMod lam) = W j := by
    intro j hj
    change W (j : ZMod lam).val = W j
    rw [ZMod.val_natCast, ← perlmod j hj]
  have short : ∀ s, A s ≠ 0 → s + lam + 2 ≤ M → ∀ x : ZMod lam, f (x + s) = f x := by
    intro s hs hsM
    refine shift_invariant f _ fun x hx => ?_
    have hv := ZMod.val_lt x
    have e : x + (s : ZMod lam) = ((x.val + s : ℕ) : ZMod lam) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val]
    rw [e, fcast _ (by omega)]
    exact h.level_step hs (by omega) hx
  have last : ∀ x : ZMod lam, f (x + (M - lam : ℕ)) = f x := by
    have edge : ∀ x : ZMod lam, x.val ≠ lam - 2 → f (x + (M - lam : ℕ)) = f x := by
      intro x hx
      have hv := ZMod.val_lt x
      have e : x + ((M - lam : ℕ) : ZMod lam) = ((x.val + (M - lam) : ℕ) : ZMod lam) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val]
      rw [e]
      rcases lt_or_ge x.val (lam - 2) with c | c
      · rw [fcast _ (by omega)]
        exact h.shift (t := M - lam) (j := x.val) (by omega) (by omega) (by omega) (by omega)
          (by omega) htop (low0 _ hv)
      · have xv : x.val = lam - 1 := by omega
        have e2 : ((x.val + (M - lam) : ℕ) : ZMod lam) = ((M - lam - 1 : ℕ) : ZMod lam) := by
          rw [show x.val + (M - lam) = M - lam - 1 + lam by omega, Nat.cast_add,
            ZMod.natCast_self, add_zero]
        rw [e2, fcast _ (by omega), ← L1, L2]
        change W (lam - 1) = W x.val
        rw [xv]
    intro x
    by_cases hx : x.val = lam - 2
    swap
    · exact edge x hx
    have total : ∑ y : ZMod lam, (f (y + (M - lam : ℕ)) - f y) = 0 := by
      rw [Finset.sum_sub_distrib, sub_eq_zero]
      exact Equiv.sum_comp (Equiv.addRight ((M - lam : ℕ) : ZMod lam)) f
    rw [Finset.sum_eq_single x] at total
    · exact sub_eq_zero.1 total
    · intro y _ hy
      rw [edge y fun c => hy (ZMod.val_injective lam (by omega)), sub_self]
    · exact fun c => absurd (Finset.mem_univ x) c
  have act : ∀ s, (s < M ∧ A s ≠ 0) → ∀ x : ZMod lam, f (x + s) = f x := by
    rintro s ⟨hsM, hs⟩
    by_cases c : s + lam + 2 ≤ M
    · exact short s hs c
    have : s = M - lam := by
      by_contra c'
      rcases lt_or_ge (M - lam) s with c'' | c''
      · exact hs (high s hsM c'')
      · exact hs (by rw [show s = M - lam - 1 by omega, gap'])
    rw [this]
    exact last
  have const := const_of_gcd_one f (fun s => s < M ∧ A s ≠ 0) act
    (fun d hd => hgcd d fun i hi hAi => hd i ⟨hi, hAi⟩)
  have f0 : f 0 = 0 := by
    change W (0 : ZMod lam).val = 0
    rw [ZMod.val_zero, h.W_zero]
  have zero : ∀ j, j + 2 < M → W j = 0 := fun j hj => by
    rw [← fcast j hj, const, f0]
  exact ⟨zero, by rw [L2, zero _ (by omega)]⟩

/-- The case `λ > 1`, `A (λ + 1) ≠ 0`, `M ≥ 2λ + 2`. -/
theorem lag_long [CharZero K] {lam : ℕ} (hlam : 1 < lam) (h2 : 2 * lam + 2 ≤ M) (hA : A lam ≠ 0)
    (hlow : ∀ i, 0 < i → i < lam → A i = 0) (hnext : A (lam + 1) ≠ 0) :
    (∀ i, i + 2 < M → W i = 0) ∧ W (M - 1) = 0 := by
  classical
  have low0 : ∀ i < lam, A i = 0 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    exacts [h.A_zero, hlow i h0 hi]
  have top : A (M - lam) = -A lam := h.A_skew lam (by omega)
  have htop : A (M - lam) ≠ 0 := by rwa [top, neg_ne_zero]
  have htop' : A (M - lam - 1) ≠ 0 := by
    have := h.A_skew (lam + 1) (by omega)
    rw [show M - (lam + 1) = M - lam - 1 by omega] at this
    rwa [this, neg_ne_zero]
  have low : ∀ j, j + 2 ≤ lam → W j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact h.W_zero
    | succ j ih =>
      intro hj
      have e1 : W (M - lam + j) = W j :=
        h.shift (t := M - lam) (j := j) rfl (by omega) (by omega) (by omega) (by omega) htop
          (low0 _ (by omega))
      have e2 : W (M - lam + j) = W (j + 1) :=
        h.shift (t := M - lam - 1) (j := j + 1) (by omega) (by omega) (by omega) (by omega)
          (by omega) htop' (low0 _ (by omega))
      rw [← e2, e1, ih (by omega)]
  have wl : W (lam - 1) = 0 := by
    have e1 : W (2 * lam - 1) = W (lam - 1) :=
      h.shift (t := lam) (j := lam - 1) (by omega) (by omega) (by omega) (by omega) (by omega) hA
        (low0 _ (by omega))
    have e2 : W (2 * lam - 1) = W (lam - 2) :=
      h.shift (t := lam + 1) (j := lam - 2) (by omega) (by omega) (by omega) (by omega)
        (by omega) hnext (low0 _ (by omega))
    rw [← e1, e2, low _ (by omega)]
  have low' : ∀ j < lam, W j = 0 := fun j hj => by
    by_cases c : j + 2 ≤ lam
    · exact low j c
    · rw [show j = lam - 1 by omega, wl]
  have WL : W (M - 1) = 0 := by
    rw [h.shift (t := M - lam) (j := lam - 1) (n := M - 1) (by omega) (by omega) (by omega) le_rfl
      (by omega) htop (low0 _ (by omega)), wl]
  refine ⟨fun j => ?_, WL⟩
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    by_contra hW
    have hjl : lam < j := by
      by_contra c
      rcases (not_lt.1 c).eq_or_lt with c' | c'
      · exact hW (c' ▸ h.W_eq_zero_of_active (by omega) (c' ▸ hA))
      · exact hW (low' j c')
    have zero : ∀ i < j, W i = 0 := fun i hi => ih i hi (by omega)
    have hAj : A j = 0 := by
      by_contra c
      exact hW (h.W_eq_zero_of_active hj c)
    have opp : ∀ i, 0 < i → i < j → A i + A (j - i) = 0 := by
      intro i hi hij
      have e := h.split (i := i) (j := j - i) (n := j) (by omega) (by omega) (by omega) (by omega)
        (by omega)
      rw [zero (j - i) (by omega), zero i hij, mul_zero, mul_zero, add_zero] at e
      exact (mul_eq_zero.1 e).resolve_right hW
    have hAj1 : A (j - 1) = 0 := by
      have := opp 1 one_pos (by omega)
      rwa [hlow 1 one_pos hlam, zero_add] at this
    have hju : j + lam + 2 ≤ M := by
      by_contra c
      rcases lt_trichotomy j (M - lam) with c' | c' | c'
      · exact htop' (by rw [show M - lam - 1 = j by omega, hAj])
      · exact htop (c' ▸ hAj)
      rcases (show M - lam + 1 ≤ j from c').eq_or_lt with c'' | c''
      · exact htop (by rw [show M - lam = j - 1 by omega, hAj1])
      · have e : W j = W (j - (M - lam)) :=
          h.shift (t := M - lam) (j := j - (M - lam)) (by omega) (by omega) (by omega) (by omega)
            (by omega) htop (low0 _ (by omega))
        exact hW (e.trans (low' _ (by omega)))
    rcases hju.eq_or_lt with c | c
    · have e : W (M - 1) = W j :=
        h.shift (t := lam + 1) (j := j) (by omega) (by omega) (by omega) le_rfl (by omega) hnext hAj
      exact hW (e.symm.trans WL)
    · have e1 : W (j + lam) = W j :=
        h.shift (t := lam) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) hA hAj
      have e2 : W (j + lam) = W (j - 1) :=
        h.shift (t := lam + 1) (j := j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
          hnext hAj1
      exact hW (by rw [← e1, e2, zero _ (by omega)])

/-- The case `M = 2λ + 1`, `λ > 1`. -/
theorem lag_short [CharZero K] {lam : ℕ} (hlam : 1 < lam) (h2 : M = 2 * lam + 1) (hA : A lam ≠ 0)
    (hlow : ∀ i, 0 < i → i < lam → A i = 0) : ∀ i ≤ M - 1, W i = 0 := by
  have low0 : ∀ i < lam, A i = 0 := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | h0
    exacts [h.A_zero, hlow i h0 hi]
  have high : ∀ i < M, lam + 1 < i → A i = 0 := by
    intro i hi hi'
    have := h.A_skew (M - i) (by omega)
    rwa [show M - (M - i) = i by omega, low0 (M - i) (by omega), neg_zero] at this
  have next : A (lam + 1) = -A lam := by
    have := h.A_skew lam (by omega)
    rwa [show M - lam = lam + 1 by omega] at this
  have htop : A (lam + 1) ≠ 0 := by rwa [next, neg_ne_zero]
  have low : ∀ j, j + 2 ≤ lam → W j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact h.W_zero
    | succ j ih =>
      intro hj
      have e1 : W (lam + 1 + j) = W j :=
        h.shift (t := lam + 1) (j := j) rfl (by omega) (by omega) (by omega) (by omega) htop
          (low0 _ (by omega))
      have e2 : W (lam + 1 + j) = W (j + 1) :=
        h.shift (t := lam) (j := j + 1) (by omega) (by omega) (by omega) (by omega) (by omega) hA
          (low0 _ (by omega))
      rw [← e2, e1, ih (by omega)]
  have mid : ∀ j, lam ≤ j → j + 2 ≤ 2 * lam → W j = 0 := by
    intro j hj hj'
    rw [h.shift (t := lam) (j := j - lam) (n := j) (by omega) (by omega) (by omega) (by omega)
      (by omega) hA (low0 _ (by omega)), low _ (by omega)]
  have V0 : V 0 = 0 := by
    have p := h.partner lam (by omega) (by omega)
    rw [next] at p
    have : (2 : K) * A lam * V 0 = 0 := by linear_combination p
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hA)
  have V1 : V (lam - 1) = 0 := by
    have p := h.partner (lam - 1) (by omega) (by omega)
    rw [show lam - 1 + 1 = lam by omega, low0 (lam - 1) (by omega), zero_mul, V0, zero_add] at p
    exact (mul_eq_zero.1 p.symm).resolve_left hA
  have rV : ∀ i ≤ 2 * lam, V (2 * lam - i) = -V i := fun i hi => by
    have := h.V_skew i (by omega)
    rwa [show M - 1 - i = 2 * lam - i by omega] at this
  have chain : ∀ j, j + 2 ≤ lam → V j = 0 := by
    intro j
    induction j with
    | zero => intro _; exact V0
    | succ j ih =>
      intro hj
      have e := h.sum j (2 * lam - 1 - j) (by omega) (by omega) (by omega)
      rw [ite_eq_left (show j + (2 * lam - 1 - j) = M - 2 by omega), low0 j (by omega),
        high (2 * lam - 1 - j) (by omega) (by omega), add_zero, zero_mul, zero_mul, zero_mul,
        add_zero, zero_sub, ih (by omega), zero_add, eq_comm, neg_eq_zero,
        show 2 * lam - 1 - j = 2 * lam - (j + 1) by omega, rV _ (by omega), neg_eq_zero] at e
      exact e
  have Vl : V lam = 0 := by
    have e := rV lam (by omega)
    rw [show 2 * lam - lam = lam by omega] at e
    have : (2 : K) * V lam = 0 := by linear_combination e
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have Wtop : W (2 * lam - 1) = 0 := by
    have e := h.sum (lam - 2) (lam + 1) (by omega) (by omega) (by omega)
    have v : V (lam + 1) = 0 := by
      have := rV (lam - 1) (by omega)
      rwa [show 2 * lam - (lam - 1) = lam + 1 by omega, V1, neg_zero] at this
    rw [ite_eq_left (show lam - 2 + (lam + 1) = M - 2 by omega),
      show lam - 2 + (lam + 1) = 2 * lam - 1 by omega, low0 (lam - 2) (by omega),
      chain (lam - 2) (by omega), v, low (lam - 2) (by omega)] at e
    have e' : A (lam + 1) * W (2 * lam - 1) = 0 := by linear_combination e
    exact (mul_eq_zero.1 e').resolve_left htop
  have Wl : W (lam - 1) = 0 := by
    have e := h.sum (lam - 1) lam (by omega) (by omega) (by omega)
    rw [ite_eq_left (show lam - 1 + lam = M - 2 by omega),
      show lam - 1 + lam = 2 * lam - 1 by omega, low0 (lam - 1) (by omega), Wtop, V1, Vl,
      mul_zero, zero_mul, zero_add, add_zero, sub_zero] at e
    exact (mul_eq_zero.1 e.symm).resolve_left hA
  have WL : W (2 * lam) = 0 := by
    rw [h.shift (t := lam + 1) (j := lam - 1) (n := 2 * lam) (by omega) (by omega) (by omega)
      (by omega) (by omega) htop (low0 _ (by omega)), Wl]
  intro i hi
  rcases lt_or_ge i lam with c | c
  · by_cases c' : i + 2 ≤ lam
    · exact low i c'
    · rw [show i = lam - 1 by omega, Wl]
  by_cases c' : i + 2 ≤ 2 * lam
  · exact mid i c c'
  rcases eq_or_ne i (2 * lam - 1) with c'' | c''
  · rw [c'', Wtop]
  · rw [show i = 2 * lam by omega, WL]

/-- The case `λ = 1` with an active age in `[2, M - 2]`. -/
theorem lag_one [CharZero K] (hA : A 1 ≠ 0) (hint : ∃ i, 2 ≤ i ∧ i + 2 ≤ M ∧ A i ≠ 0) :
    ∀ i ≤ M - 1, W i = 0 := by
  classical
  obtain ⟨s, hs2, hsM, hsA⟩ := hint
  have hM : 4 ≤ M := by omega
  have W1 : W 1 = 0 := h.W_eq_zero_of_active (by omega) hA
  have W2 : 2 < M - 2 → W 2 = 0 := by
    intro c
    have e := h.split (i := 1) (j := 1) (n := 2) rfl (by omega) (by omega) (by omega) (by omega)
    rw [W1, mul_zero, add_zero] at e
    refine (mul_eq_zero.1 e).resolve_left fun c' => hA ?_
    have : (2 : K) * A 1 = 0 := by linear_combination c'
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have low : ∀ j, j + 2 < M → W j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      by_contra hW
      have j3 : 3 ≤ j := by
        by_contra c
        interval_cases j
        · exact hW h.W_zero
        · exact hW W1
        · exact hW (W2 (by omega))
      have zero : ∀ i < j, W i = 0 := fun i hi => ih i hi (by omega)
      have hAj : A j = 0 := by
        by_contra c
        exact hW (h.W_eq_zero_of_active hj c)
      have opp : ∀ i, 0 < i → i < j → A (j - i) = -A i := by
        intro i hi hij
        have e := h.split (i := i) (j := j - i) (n := j) (by omega) (by omega) (by omega)
          (by omega) (by omega)
        rw [zero (j - i) (by omega), zero i hij, mul_zero, mul_zero, add_zero] at e
        have := (mul_eq_zero.1 e).resolve_right hW
        linear_combination this
      by_cases cj : j + 3 < M
      · have step : W (j + 1) = W j :=
          h.shift (t := 1) (j := j) (by omega) (by omega) (by omega) (by omega) (by omega) hA hAj
        have same : ∀ t, 2 ≤ t → t < j → A t = A (t - 1) := by
          intro t t2 tj
          have e := h.split (i := t) (j := j + 1 - t) (n := j + 1) (by omega) (by omega)
            (by omega) (by omega) (by omega)
          rw [zero (j + 1 - t) (by omega), zero t tj, mul_zero, mul_zero, add_zero, step] at e
          have := (mul_eq_zero.1 e).resolve_right hW
          have o := opp (t - 1) (by omega) (by omega)
          rw [show j - (t - 1) = j + 1 - t by omega] at o
          rw [o] at this
          linear_combination this
        have const : ∀ t, 1 ≤ t → t < j → A t = A 1 := by
          intro t
          induction t with
          | zero => intro c; omega
          | succ t it =>
            intro _ tj
            rcases Nat.eq_zero_or_pos t with rfl | t0
            · rfl
            rw [same (t + 1) (by omega) tj, Nat.add_sub_cancel, it t0 (by omega)]
        have o := opp 1 one_pos (by omega)
        rw [const (j - 1) (by omega) (by omega)] at o
        have : (2 : K) * A 1 = 0 := by linear_combination o
        exact hA ((mul_eq_zero.1 this).resolve_left two_ne_zero)
      have jM : j = M - 3 := by omega
      have A3 : A 3 = 0 := by
        have := h.A_skew j (by omega)
        rwa [show M - j = 3 by omega, hAj, neg_zero] at this
      have per : ∀ t, 0 < t → t + 3 < M → A (t + 3) = A t := by
        intro t t0 tM
        have s1 := h.A_skew (t + 3) (by omega)
        rw [show M - (t + 3) = j - t by omega, opp t t0 (by omega)] at s1
        exact (neg_injective s1).symm
      have permul : ∀ k r, 0 < r → r + 3 * k < M → A (r + 3 * k) = A r := by
        intro k
        induction k with
        | zero => intro r _ _; rfl
        | succ k ik =>
          intro r r0 hr
          rw [Nat.mul_succ, ← Nat.add_assoc, per _ (by omega) (by omega), ik r r0 (by omega)]
      have last : A (M - 1) = -A 1 := h.A_skew 1 (by omega)
      have M3 : M % 3 = 0 := by
        have c3 : M % 3 = 0 ∨ M % 3 = 1 ∨ M % 3 = 2 := by omega
        rcases c3 with c | c | c
        · exact c
        · have e := permul ((M - 4) / 3) 3 (by omega) (by omega)
          rw [show 3 + 3 * ((M - 4) / 3) = M - 1 by omega, A3, last, neg_eq_zero] at e
          exact absurd e hA
        · have e := permul ((M - 2) / 3) 1 one_pos (by omega)
          rw [show 1 + 3 * ((M - 2) / 3) = M - 1 by omega, last] at e
          have : (2 : K) * A 1 = 0 := by linear_combination -e
          exact absurd ((mul_eq_zero.1 this).resolve_left two_ne_zero) hA
      have M6 : 6 ≤ M := by omega
      have A2 : A 2 = -A 1 := by
        have e := permul ((M - 3) / 3) 2 (by omega) (by omega)
        rw [show 2 + 3 * ((M - 3) / 3) = M - 1 by omega, last] at e
        exact e.symm
      have V0 : V 0 = 0 := by
        have p := h.partner 1 le_rfl (by omega)
        rw [show (1 : ℕ) + 1 = 2 from rfl, A2] at p
        have : (2 : K) * A 1 * V 0 = 0 := by linear_combination p
        exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hA)
      have V2 : V 2 = 0 := by
        have p := h.partner 2 (by omega) (by omega)
        rw [show (2 : ℕ) + 1 = 3 from rfl, A3, zero_mul, A2, V0, zero_sub, neg_mul_neg] at p
        exact (mul_eq_zero.1 p).resolve_left hA
      have AM2 : A (M - 2) = A 1 := by rw [h.A_skew 2 (by omega), A2, neg_neg]
      have AM3 : A (M - 3) = 0 := by rw [h.A_skew 3 (by omega), A3, neg_zero]
      have eL1 : (2 : K) * W (M - 1) = W (M - 2) := by
        have e := h.split (i := 1) (j := M - 2) (n := M - 1) (by omega) (by omega) (by omega)
          le_rfl (by omega)
        rw [AM2, W1, mul_zero, add_zero] at e
        refine mul_left_cancel₀ hA ?_
        linear_combination e
      have eL2 : W (M - 1) = W (M - 3) :=
        h.shift (t := 2) (j := M - 3) (by omega) (by omega) (by omega) le_rfl (by omega)
          (by rwa [A2, neg_ne_zero]) AM3
      have eV1 : A 1 * W (M - 2) = V 1 := by
        have e := h.sum 0 (M - 2) (by omega) (by omega) (by omega)
        have v : V (M - 2) = -V 1 := by
          have := h.V_skew 1 (by omega)
          rwa [show M - 1 - 1 = M - 2 by omega] at this
        rw [ite_eq_left (show 0 + (M - 2) = M - 2 by omega), zero_add, h.A_zero, h.W_zero, AM2,
          V0, v] at e
        linear_combination e
      have eV2 : V 1 = A 1 * (W (M - 3) - W (M - 2)) := by
        have e := h.sum 1 (M - 3) (by omega) (by omega) (by omega)
        have v : V (M - 3) = 0 := by
          have := h.V_skew 2 (by omega)
          rwa [show M - 1 - 2 = M - 3 by omega, V2, neg_zero] at this
        rw [ite_eq_left (show 1 + (M - 3) = M - 2 by omega),
          show 1 + (M - 3) = M - 2 by omega, AM3, W1, v] at e
        linear_combination e
      have rel : W (M - 3) - W (M - 2) = W (M - 2) :=
        mul_left_cancel₀ hA (by rw [← eV2, eV1])
      have : (3 : K) * W (M - 3) = 0 := by
        linear_combination -rel + 2 * eL1 - 4 * eL2
      exact hW (jM ▸ (mul_eq_zero.1 this).resolve_left three_ne_zero)
  have WL : W (M - 1) = 0 := by
    by_contra hW
    have same : ∀ t, 2 ≤ t → t + 3 ≤ M → A (t + 1) = A t := by
      intro t t2 tM
      have e := h.split (i := t) (j := M - 1 - t) (n := M - 1) (by omega) (by omega) (by omega)
        le_rfl (by omega)
      rw [low (M - 1 - t) (by omega), low t (by omega), mul_zero, mul_zero, add_zero] at e
      have := (mul_eq_zero.1 e).resolve_right hW
      have s1 := h.A_skew (t + 1) (by omega)
      rw [show M - (t + 1) = M - 1 - t by omega] at s1
      rw [s1] at this
      linear_combination -this
    have const : ∀ t, 2 ≤ t → t + 2 ≤ M → A t = A 2 := by
      intro t
      induction t with
      | zero => intro c; omega
      | succ t it =>
        intro t2 tM
        rcases (show 1 ≤ t by omega).eq_or_lt with rfl | t1
        · rfl
        rw [same t (by omega) (by omega), it (by omega) (by omega)]
    have e := h.A_skew 2 (by omega)
    rw [const (M - 2) (by omega) (by omega)] at e
    have : (2 : K) * A 2 = 0 := by linear_combination e
    have A2 := (mul_eq_zero.1 this).resolve_left two_ne_zero
    exact hsA ((const s hs2 hsM).trans A2)
  have WL1 : W (M - 2) = 0 := by
    have e := h.split (i := 1) (j := M - 2) (n := M - 1) (by omega) (by omega) (by omega) le_rfl
      (by omega)
    rw [WL, W1, mul_zero, mul_zero, add_zero, eq_comm] at e
    exact (mul_eq_zero.1 e).resolve_left hA
  intro i hi
  by_cases c : i + 2 < M
  · exact low i c
  rcases eq_or_ne i (M - 2) with c' | c'
  · rw [c', WL1]
  · rw [show i = M - 1 by omega, WL]

end ChargedSum

/-- **The charged sum of ages** (`subsec:charged-sum`).  Let `lam` be the least active age of `A`,
let the active ages have greatest common divisor one, and suppose that either `lam > 1` or some age
in `[2, M - 2]` is active.  Then `eq:charged-sum` and `eq:charged-partner` force `W = V = 0` on
`[0, M - 1]`. -/
theorem charged_sum_eq_zero [CharZero K] {M : ℕ} {A W V : ℕ → K} (h : ChargedSum M A W V)
    {lam : ℕ} (hlam : 0 < lam) (hlamM : lam < M) (hA : A lam ≠ 0)
    (hlow : ∀ i, 0 < i → i < lam → A i = 0)
    (hgcd : ∀ d : ℕ, (∀ i < M, A i ≠ 0 → d ∣ i) → d = 1)
    (hint : lam = 1 → ∃ i, 2 ≤ i ∧ i + 2 ≤ M ∧ A i ≠ 0) :
    (∀ i ≤ M - 1, W i = 0) ∧ ∀ i ≤ M - 1, V i = 0 := by
  have hM : 2 ≤ M := by omega
  suffices hW : ∀ i ≤ M - 1, W i = 0 from ⟨hW, h.V_eq_zero hM hW⟩
  rcases (show 1 ≤ lam by omega).eq_or_lt with c | c
  · exact h.lag_one (c ▸ hA) (hint c.symm)
  -- the least active age lies below the middle
  have h2 : 2 * lam < M := by
    have top : A (M - lam) = -A lam := h.A_skew lam (by omega)
    have htop : A (M - lam) ≠ 0 := by rwa [top, neg_ne_zero]
    rcases lt_trichotomy (M - lam) lam with c' | c' | c'
    · exact absurd (hlow _ (by omega) c') htop
    · rw [c'] at top
      have : (2 : K) * A lam = 0 := by linear_combination top
      exact absurd ((mul_eq_zero.1 this).resolve_left two_ne_zero) hA
    · omega
  have finish : ((∀ i, i + 2 < M → W i = 0) ∧ W (M - 1) = 0) → ∀ i ≤ M - 1, W i = 0 := by
    rintro ⟨h1, hL⟩ i hi
    by_cases c' : i + 2 < M
    · exact h1 i c'
    rcases eq_or_ne i (M - 2) with c'' | c''
    · rw [c'']
      exact h.end_of_lag c h2 hA hlow h1
    · rw [show i = M - 1 by omega, hL]
  by_cases hgap : A (lam + 1) = 0
  · exact finish (h.lag_gap c h2 hA hlow hgap hgcd)
  by_cases hlen : 2 * lam + 2 ≤ M
  · exact finish (h.lag_long c hlen hA hlow hgap)
  exact h.lag_short c (by omega) hA hlow

end SkewExistenceAyb
