/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.Equation

/-!
# `subsec:lag-row`: the terminal costs

At total `R s + k`, `k = n + v`, `v < s`, with `N = R s + γ`, the post pairs `(I, R s + u - I)`,
`γ < u ≤ v`, are not on the grid.  `eq:polarized` is the sum over its three exponents of a leg
term; each leg term is the direct sum of the scores, present on a grid exponent only, less the
charge `eq:cost-charge`
`λ_I(x) = ∑_{γ<u≤v} C^u(I) (f_{v-u}(x) - f_{v-u}(x + I - u))`.
Charges which vanish through a grade make each counted shift preserve the earlier cycles, and the
counted pairs at the first cost give the period `g` of `eq:charged-window`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.Boxes

variable {F B : Diagram} {N m n : ℕ} {h : Coequal F B N} {X Y : ℕ → ℕ → HField}

/-- The leg term of `eq:polarized` at the exponent `z`, the other two being `b` and `c`. -/
noncomputable def legTerm (X Y : ℕ → ℕ → HField) (z b c : ℕ) : HField :=
  ∑ q ∈ range (b + 1), X z q * Y (b - q) c + ∑ q ∈ range (c + 1), X z q * Y (c - q) b

/-- **`eq:polarized` by legs.** -/
theorem legTerm_sum (H : ArrayFacts N m n (ent h.xM) X Y) {a b c : ℕ} (ha : a ≤ N) (hb : b ≤ N)
    (hc : c ≤ N) : legTerm X Y a b c + legTerm X Y b c a + legTerm X Y c a b = 0 := by
  have mate : ∀ x y z : ℕ, ∑ q ∈ range (x + 1), X q y * Y z (x - q)
      = ∑ q ∈ range (x + 1), X y q * Y (x - q) z := fun x y z =>
    sum_congr rfl fun q _ => by rw [H.X_skew q, H.Y_skew z]; ring
  have p := H.polarized a ha b hb c hc
  unfold polTerm at p
  rw [mate a b c, mate b c a, mate c a b] at p
  unfold legTerm
  linear_combination p

/-- The cycle of grade `j`, indexed by the first exponent, zero at a negative exponent. -/
noncomputable def cycleY (Y : ℕ → ℕ → HField) (n j : ℕ) (x : ℤ) : HField :=
  atZ Y x ((n : ℤ) + j - x)

theorem cycleY_skew (H : ArrayFacts N m n (ent h.xM) X Y) (j : ℕ) (x : ℤ) :
    cycleY Y n j ((n : ℤ) + j - x) = -cycleY Y n j x := by
  unfold cycleY atZ
  rw [show (n : ℤ) + j - ((n : ℤ) + j - x) = x by ring]
  by_cases c : 0 ≤ x ∧ 0 ≤ (n : ℤ) + j - x
  · rw [ite_eq_left c, ite_eq_left c.symm, H.Y_skew]
  · rw [ite_eq_right c, ite_eq_right fun d => c d.symm, neg_zero]

/-- `C^u(I) = X_{I, R s + u - I}`. -/
noncomputable def postCoeff (X : ℕ → ℕ → HField) (R s u I : ℕ) : HField :=
  if I ≤ R * s + u then X I (R * s + u - I) else 0

/-- **The charge `eq:cost-charge`** of the leg `I` against the argument `x`. -/
noncomputable def charge (X Y : ℕ → ℕ → HField) (n R s γ v I : ℕ) (x : ℤ) : HField :=
  ∑ u ∈ Ioc γ v, postCoeff X R s u I
    * (cycleY Y n (v - u) x - cycleY Y n (v - u) (x + I - R * s - u))

/-- One convolution of a leg at `I`, split at the total `R s + γ`. -/
private theorem post_split (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v I L c : ℕ}
    (total : I + L + c = R * s + (n + v)) :
    ∑ q ∈ range (L + 1), X I q * Y (L - q) c
      = ∑ q ∈ range (L + 1), (if I + q ≤ R * s + γ then X I q * Y (L - q) c else 0)
        + ∑ u ∈ Ioc γ v, postCoeff X R s u I
          * cycleY Y n (v - u) ((L : ℤ) + I - R * s - u) := by
  have split : ∀ q, X I q * Y (L - q) c
      = (if I + q ≤ R * s + γ then X I q * Y (L - q) c else 0)
        + (if R * s + γ < I + q then X I q * Y (L - q) c else 0) := fun q => by
    by_cases d : I + q ≤ R * s + γ
    · rw [ite_eq_left d, ite_eq_right (by omega), add_zero]
    · rw [ite_eq_right d, ite_eq_left (by omega), zero_add]
  rw [sum_congr rfl fun q _ => split q, sum_add_distrib]
  congr 1
  -- the post terms, read on their costs
  have value : ∀ u ∈ Ioc γ v, postCoeff X R s u I * cycleY Y n (v - u) ((L : ℤ) + I - R * s - u)
      = if I ≤ R * s + u ∧ R * s + u - I ≤ L then
          X I (R * s + u - I) * Y (L - (R * s + u - I)) c else 0 := by
    intro u hu
    have um := mem_Ioc.1 hu
    unfold postCoeff
    by_cases d : I ≤ R * s + u
    swap
    · rw [ite_eq_right d, zero_mul, ite_eq_right fun e => d e.1]
    rw [ite_eq_left d]
    have cast : ((R * s : ℕ) : ℤ) = R * s := Nat.cast_mul _ _
    unfold cycleY atZ
    by_cases e : R * s + u - I ≤ L
    · have z : (n : ℤ) + ((v - u : ℕ) : ℤ) - ((L : ℤ) + I - R * s - u) = c := by omega
      rw [z, ite_eq_left (show 0 ≤ (L : ℤ) + I - R * s - u ∧ 0 ≤ (c : ℤ) by omega),
        ite_eq_left (show I ≤ R * s + u ∧ R * s + u - I ≤ L from ⟨d, e⟩)]
      congr 2
      omega
    · rw [ite_eq_right (show ¬(I ≤ R * s + u ∧ R * s + u - I ≤ L) from fun f => e f.2),
        ite_eq_right (show ¬(0 ≤ (L : ℤ) + I - R * s - u
          ∧ 0 ≤ (n : ℤ) + ((v - u : ℕ) : ℤ) - ((L : ℤ) + I - R * s - u)) by omega), mul_zero]
  rw [sum_congr rfl value, ← sum_filter, ← sum_filter]
  symm
  refine sum_of_injOn (fun u => R * s + u - I) (fun a ha b hb e => ?_) (fun u hu => ?_)
    (fun q hq hq' => ?_) (fun u _ => rfl)
  · have ca := (mem_filter.1 ha).2.1
    have cb := (mem_filter.1 hb).2.1
    have e' : R * s + a - I = R * s + b - I := e
    omega
  · have um := mem_Ioc.1 (mem_filter.1 hu).1
    have cu := (mem_filter.1 hu).2
    refine mem_coe.2 (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_of_le cu.2), ?_⟩)
    change R * s + γ < I + (R * s + u - I)
    omega
  · by_contra ne
    obtain ⟨qr, big⟩ := mem_filter.1 hq
    have qL : q ≤ L := Nat.lt_succ_iff.1 (mem_range.1 qr)
    have low : n ≤ L - q + c := by
      by_contra d
      exact ne (by rw [H.Y_below _ _ (by omega), mul_zero])
    refine hq' ⟨I + q - R * s, mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩,
      by omega, by omega⟩), ?_⟩
    change R * s + (I + q - R * s) - I = q
    omega

/-- **A leg term is its direct part less its charge.**  The direct part collects the pairs of total
at most `N = R s + γ`. -/
theorem legTerm_eq (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v I b c : ℕ}
    (total : I + b + c = R * s + (n + v)) :
    legTerm X Y I b c
      = (∑ q ∈ range (b + 1), (if I + q ≤ R * s + γ then X I q * Y (b - q) c else 0)
          + ∑ q ∈ range (c + 1), (if I + q ≤ R * s + γ then X I q * Y (c - q) b else 0))
        - charge X Y n R s γ v I b := by
  have second : ∀ u ∈ Ioc γ v, cycleY Y n (v - u) ((c : ℤ) + I - R * s - u)
      = -cycleY Y n (v - u) b := by
    intro u hu
    have um := mem_Ioc.1 hu
    rw [← cycleY_skew H]
    congr 1
    have : ((v - u : ℕ) : ℤ) = v - u := Nat.cast_sub um.2
    have t : (I : ℤ) + b + c = R * s + (n + v) := by exact_mod_cast total
    linear_combination t - this
  unfold legTerm charge
  rw [post_split H (γ := γ) (L := b) (c := c) total,
    post_split H (γ := γ) (L := c) (c := b) (show I + c + b = R * s + (n + v) by
      rw [add_right_comm]; exact total),
    sum_congr rfl (fun u hu => by rw [second u hu] : ∀ u ∈ Ioc γ v,
      postCoeff X R s u I * cycleY Y n (v - u) ((c : ℤ) + I - R * s - u)
        = postCoeff X R s u I * -cycleY Y n (v - u) b)]
  simp only [mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib]
  ring

/-- **A private leg has no direct part**: with `X` on `s ℤ²` through total `N`, the leg term at
`I ∉ s ℤ` is `-λ_I`. -/
theorem legTerm_private (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v I b c : ℕ}
    (total : I + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u') (priv : ¬s ∣ I) :
    legTerm X Y I b c = -charge X Y n R s γ v I b := by
  have z : ∀ q, ∀ y : HField, (if I + q ≤ R * s + γ then X I q * y else 0) = 0 := by
    intro q y
    split_ifs with d
    · rw [show X I q = 0 from by_contra fun ne => priv (grid I q d ne).1, zero_mul]
    · rfl
  rw [legTerm_eq H (γ := γ) total]
  simp only [z, sum_const_zero, add_zero, zero_sub]

/-- **Three private legs**: the three charges sum to zero. -/
theorem charge_sum_private (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v a b c : ℕ}
    (total : a + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pa : ¬s ∣ a) (pb : ¬s ∣ b) (pc : ¬s ∣ c) (aN : a ≤ N) (bN : b ≤ N) (cN : c ≤ N) :
    charge X Y n R s γ v a b + charge X Y n R s γ v b c + charge X Y n R s γ v c a = 0 := by
  have e := legTerm_sum H aN bN cN
  rw [legTerm_private H total grid pa,
    legTerm_private H (show b + c + a = R * s + (n + v) by omega) grid pb,
    legTerm_private H (show c + a + b = R * s + (n + v) by omega) grid pc] at e
  linear_combination -e

/-- **The terminal test at a grid argument** (`eq:short-mixed` before the joint term is read):
the direct part at `y s` less the three charges vanishes. -/
theorem terminal_equation (H : ArrayFacts N m n (ent h.xM) X Y) {R s γ v y b c : ℕ}
    (total : y * s + b + c = R * s + (n + v))
    (grid : ∀ u u', u + u' ≤ R * s + γ → X u u' ≠ 0 → s ∣ u ∧ s ∣ u')
    (pb : ¬s ∣ b) (pc : ¬s ∣ c) (yN : y * s ≤ N) (bN : b ≤ N) (cN : c ≤ N) :
    (∑ q ∈ range (b + 1), (if y * s + q ≤ R * s + γ then X (y * s) q * Y (b - q) c else 0)
        + ∑ q ∈ range (c + 1), (if y * s + q ≤ R * s + γ then X (y * s) q * Y (c - q) b else 0))
      = charge X Y n R s γ v (y * s) b + charge X Y n R s γ v b c
        + charge X Y n R s γ v c (y * s : ℕ) := by
  have e := legTerm_sum H yN bN cN
  rw [legTerm_eq H (γ := γ) total,
    legTerm_private H (show b + c + y * s = R * s + (n + v) by omega) grid pb,
    legTerm_private H (show c + y * s + b = R * s + (n + v) by omega) grid pc] at e
  linear_combination e

/-! ### The shifts preserved by vanishing charges -/

section Cycles

variable {K : Type*} [Field K] [CharZero K] {s : ℕ} [NeZero s]

/-- **Vanishing charges preserve.**  `f b` the completed cycles on `ℤ/s`, `C u` the post
coefficients of the leg `I`, zero through `γ`.  If the charges vanish at every grade through `V`,
the shift `I - u` preserves `f b` wherever `C u ≠ 0` and `u + b ≤ V`. -/
theorem charge_preserves (C : ℕ → K) (f : ℕ → ZMod s → K) (I γ V : ℕ)
    (low : ∀ u ≤ γ, C u = 0)
    (zero : ∀ v ≤ V, ∀ x, ∑ u ∈ Ioc γ v, C u * (f (v - u) x - f (v - u) (x + I - u)) = 0)
    {u b : ℕ} (ub : u + b ≤ V) (x : ZMod s) : C u * (f b (x + ((I : ZMod s) - u)) - f b x) = 0 := by
  refine mul_diff_eq_zero C (fun u => (I : ZMod s) - u) f V (fun v vV => ⟨0, fun y => ?_⟩) ub x
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have e : ∑ u ∈ range (v + 1), C u * (f (v - u) (y + ((I : ZMod s) - u)) - f (v - u) y)
      = ∑ u ∈ Ioc γ v, C u * (f (v - u) (y + ((I : ZMod s) - u)) - f (v - u) y) := by
    refine (sum_subset (fun u hu => ?_) fun u hu nu => ?_).symm
    · exact mem_range.2 (Nat.lt_succ_of_le (mem_Ioc.1 hu).2)
    · have : u ≤ γ := by
        by_contra c
        exact nu (mem_Ioc.2 ⟨by omega, Nat.lt_succ_iff.1 (mem_range.1 hu)⟩)
      rw [low u this, zero_mul]
  rw [e, ← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun u _ => ?_) (zero v vV y)
  rw [show y + ((I : ZMod s) - u) = y + I - u by ring]
  ring

/-- **The divisor of the counted pairs.**  `g` divides `s` and the two endpoints `I`,
`R s + κ - I` of a counted pair at cost `κ < s`: then `g ∣ κ` and `κ + g ≤ s`. -/
theorem counted_divisor {g R s' κ I : ℕ} (gs : g ∣ s') (gI : g ∣ I) (gJ : g ∣ R * s' + κ - I)
    (Ile : I ≤ R * s' + κ) (κs : κ < s') : g ∣ κ ∧ κ + g ≤ s' := by
  have gsum : g ∣ R * s' + κ := by
    have := Nat.dvd_add gI gJ
    rwa [Nat.add_sub_cancel' Ile] at this
  have gκ : g ∣ κ := (Nat.dvd_add_right (gs.mul_left R)).1 gsum
  refine ⟨gκ, ?_⟩
  have := Nat.le_of_dvd (by omega) (Nat.dvd_sub gs gκ)
  omega

/-- **The period of the window.**  If the charges of a counted leg `I` and of its mate vanish
through the grade `V`, with nonzero coefficient at the cost `κ`, then every `f b`,
`κ + b ≤ V`, is preserved by `I`. -/
theorem counted_period (C C' : ℕ → K) (f : ℕ → ZMod s → K) {R I J γ V κ : ℕ}
    (mates : I + J = R * s + κ) (low : ∀ u ≤ γ, C u = 0) (low' : ∀ u ≤ γ, C' u = 0)
    (zero : ∀ v ≤ V, ∀ x, ∑ u ∈ Ioc γ v, C u * (f (v - u) x - f (v - u) (x + I - u)) = 0)
    (zero' : ∀ v ≤ V, ∀ x, ∑ u ∈ Ioc γ v, C' u * (f (v - u) x - f (v - u) (x + J - u)) = 0)
    (ne : C κ ≠ 0) (ne' : C' κ ≠ 0) {b : ℕ} (bV : κ + b ≤ V) :
    Function.Periodic (f b) (I : ZMod s) := by
  have p : Function.Periodic (f b) ((I : ZMod s) - κ) := fun x =>
    sub_eq_zero.1 ((mul_eq_zero.1 (charge_preserves C f I γ V low zero bV x)).resolve_left ne)
  have p' : Function.Periodic (f b) ((J : ZMod s) - κ) := fun x =>
    sub_eq_zero.1 ((mul_eq_zero.1 (charge_preserves C' f J γ V low' zero' bV x)).resolve_left ne')
  have m : (I : ZMod s) + J = κ := by
    rw [← Nat.cast_add, mates, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have pk : Function.Periodic (f b) (κ : ZMod s) := by
    have := (p.add_period p').neg
    rwa [show -((I : ZMod s) - κ + ((J : ZMod s) - κ)) = κ by linear_combination -m] at this
  have := p.add_period pk
  rwa [sub_add_cancel] at this

end Cycles

end SkewExistenceAyb.History
