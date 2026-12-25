/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Algebra.Flags

/-!
# `subsec:two-jump-raw`: one compensated row of two slabs

Two slabs with the same heat have weak inverses `L₁, L₂`.  A compensated row is a row `a` of the
common left multiplier times `L_k` times the right multiplier `B_k`.  If the two earlier masks
agree, both compensated rows end by column `J` and agree on the visible columns `i ≤ q`, and the
right multipliers agree on the leading block through `J`, then the whole rows agree.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix

variable {K : Type*} [Field K] {m : ℕ}

/-- A row times a lower unitriangular matrix vanishes from `i` on only if the row does, provided
the product vanishes on the columns `q ≥ i` of an interval that bounds the row. -/
theorem row_vanish_of_lower (B : Matrix (Fin m) (Fin m) K) (lower : ∀ p q, p < q → B p q = 0)
    (diag : ∀ p, B p p = 1) (r : Fin m → K) (i J : ℕ) (hr : ∀ q : Fin m, J < q.val → r q = 0)
    (h : ∀ q : Fin m, i ≤ q.val → q.val ≤ J → (r ᵥ* B) q = 0) :
    ∀ q : Fin m, i ≤ q.val → r q = 0 := by
  intro q hq
  induction hn : m - q.val using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    rcases lt_or_ge J q.val with hJ | hJ
    · exact hr q hJ
    have e : (r ᵥ* B) q = r q := by
      change ∑ p, r p * B p q = r q
      rw [sum_eq_single q]
      · rw [diag, mul_one]
      · intro p _ hp
        rcases lt_or_gt_of_ne hp with h1 | h1
        · rw [lower p q h1, mul_zero]
        · have h2 : q.val < p.val := h1
          rw [ih (m - p.val) (by omega) p (by omega) rfl, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    rw [← e, h q hq hJ]

/-- **The one-row argument.**  `T` is the heat square, `L₁, L₂` the padded weak inverses of two
slabs, `a` the row of the common left multiplier, `B₁, B₂` the two right multipliers.  `i` is the
first visible column of the row and `J` its last column. -/
theorem compensated_row_eq {T L₁ L₂ B₁ B₂ : Matrix (Fin m) (Fin m) K}
    {S₁ P₁ S₂ P₂ : Finset (Fin m)}
    (hT : ∀ p s, p < s → T p s = 0)
    (h₁ : IsPaddedInverse T S₁ P₁ L₁) (h₂ : IsPaddedInverse T S₂ P₂ L₂)
    (a : Fin m → K) (i J : ℕ)
    (hS : ∀ s : Fin m, s.val < i → (s ∈ S₁ ↔ s ∈ S₂))
    (hP : ∀ p : Fin m, p.val < i → (p ∈ P₁ ↔ p ∈ P₂))
    (B1 : ∀ p q, p < q → B₁ p q = 0) (D1 : ∀ p, B₁ p p = 1)
    (B2 : ∀ p q, p < q → B₂ p q = 0) (D2 : ∀ p, B₂ p p = 1)
    (hB : ∀ p q : Fin m, p.val ≤ J → q.val ≤ J → B₁ p q = B₂ p q)
    (last₁ : ∀ q : Fin m, J < q.val → (a ᵥ* L₁ ᵥ* B₁) q = 0)
    (last₂ : ∀ q : Fin m, J < q.val → (a ᵥ* L₂ ᵥ* B₂) q = 0)
    (visible : ∀ q : Fin m, i ≤ q.val → q.val ≤ J →
      (a ᵥ* L₁ ᵥ* B₁) q = (a ᵥ* L₂ ᵥ* B₂) q) :
    a ᵥ* L₁ ᵥ* B₁ = a ᵥ* L₂ ᵥ* B₂ := by
  set r₁ := a ᵥ* L₁ with hr₁
  set r₂ := a ᵥ* L₂ with hr₂
  have bound : ∀ (r : Fin m → K) (B : Matrix (Fin m) (Fin m) K), (∀ p q, p < q → B p q = 0) →
      (∀ p, B p p = 1) → (∀ q : Fin m, J < q.val → (r ᵥ* B) q = 0) →
      ∀ q : Fin m, J < q.val → r q = 0 := by
    intro r B hl hd h q hq
    refine row_vanish_of_lower B hl hd r (J + 1) m (fun p hp => absurd p.isLt (by omega))
      (fun p hp _ => h p (by omega)) q (by omega)
  have z₁ := bound r₁ B₁ B1 D1 last₁
  have z₂ := bound r₂ B₂ B2 D2 last₂
  set d := r₁ - r₂ with hd
  have dJ : ∀ q : Fin m, J < q.val → d q = 0 := fun q hq => by
    rw [hd, Pi.sub_apply, z₁ q hq, z₂ q hq, sub_zero]
  have dvis : ∀ q : Fin m, i ≤ q.val → d q = 0 := by
    refine row_vanish_of_lower B₁ B1 D1 d i J dJ fun q hq hqJ => ?_
    have e : (r₂ ᵥ* B₁) q = (r₂ ᵥ* B₂) q := by
      change ∑ p, r₂ p * B₁ p q = ∑ p, r₂ p * B₂ p q
      refine sum_congr rfl fun p _ => ?_
      rcases lt_or_ge J p.val with h | h
      · rw [z₂ p h, zero_mul, zero_mul]
      · rw [hB p q h hqJ]
    rw [hd, sub_vecMul, Pi.sub_apply, e, visible q hq hqJ, sub_self]
  -- the difference is supported on the earlier common tests
  have supp : ∀ (S P : Finset (Fin m)) (L : Matrix (Fin m) (Fin m) K),
      IsPaddedInverse T S P L → ∀ y, y ∉ P → (a ᵥ* L) y = 0 := by
    intro S P L h y hy
    change ∑ x, a x * L x y = 0
    refine sum_eq_zero fun x _ => ?_
    change a x * L x y = 0
    rw [show L x y = 0 from by_contra fun c => hy (h.support _ _ c).2, mul_zero]
  have dP₁ : ∀ y, y ∉ P₁ → d y = 0 := by
    intro y hy
    rcases lt_or_ge y.val i with h | h
    · have hy₂ : y ∉ P₂ := fun c => hy ((hP y h).2 c)
      have e₁ : r₁ y = 0 := supp _ _ _ h₁ y hy
      have e₂ : r₂ y = 0 := supp _ _ _ h₂ y hy₂
      rw [hd, Pi.sub_apply, e₁, e₂, sub_zero]
    · exact dvis y h
  -- its heat vanishes on the inputs
  have inputs : ∀ (S P : Finset (Fin m)) (L : Matrix (Fin m) (Fin m) K),
      IsPaddedInverse T S P L → ∀ s ∈ S, (a ᵥ* L ᵥ* T) s = a s := by
    intro S P L h s hs
    rw [vecMul_vecMul]
    change ∑ x, a x * (L * T) x s = a s
    rw [sum_eq_single s]
    · rw [h.left s hs s hs, ite_eq_left rfl, mul_one]
    · intro x _ hx
      by_cases hxS : x ∈ S
      · rw [h.left x hxS s hs, ite_eq_right hx, mul_zero]
      · rw [show (L * T) x s = 0 from by
          rw [mul_apply]
          exact sum_eq_zero fun p _ => by
            rw [show L x p = 0 from by_contra fun c => hxS (h.support _ _ c).1, zero_mul],
          mul_zero]
    · exact fun c => absurd (mem_univ _) c
  have dT : ∀ s ∈ S₁, (d ᵥ* T) s = 0 := by
    intro s hs
    rcases lt_or_ge s.val i with h | h
    · rw [hd, sub_vecMul, Pi.sub_apply, inputs _ _ _ h₁ s hs, inputs _ _ _ h₂ s ((hS s h).1 hs),
        sub_self]
    · change ∑ p, d p * T p s = 0
      refine sum_eq_zero fun p _ => ?_
      rcases lt_or_ge p.val i with hp | hp
      · rw [hT p s (show p.val < s.val by omega), mul_zero]
      · rw [dvis p hp, zero_mul]
  have zero : d = 0 := by
    have e1 : (d ᵥ* T) ᵥ* L₁ = 0 := by
      funext y
      change ∑ s, (d ᵥ* T) s * L₁ s y = 0
      refine sum_eq_zero fun s _ => ?_
      by_cases hs : s ∈ S₁
      · rw [dT s hs, zero_mul]
      · rw [show L₁ s y = 0 from by_contra fun c => hs (h₁.support _ _ c).1, mul_zero]
    funext y
    by_cases hy : y ∈ P₁
    swap
    · exact dP₁ y hy
    have e2 : (d ᵥ* (T * L₁)) y = d y := by
      change ∑ p, d p * (T * L₁) p y = d y
      rw [sum_eq_single y]
      · rw [h₁.right y hy y hy, ite_eq_left rfl, mul_one]
      · intro p _ hp
        by_cases hpP : p ∈ P₁
        · rw [h₁.right p hpP y hy, ite_eq_right hp, mul_zero]
        · rw [dP₁ p hpP, zero_mul]
      · exact fun c => absurd (mem_univ _) c
    rw [← e2, ← vecMul_vecMul, e1]
  rw [sub_eq_zero.1 zero] at last₁ visible ⊢
  funext q
  rcases lt_or_ge J q.val with h | h
  · rw [last₁ q h, last₂ q h]
  change ∑ p, r₂ p * B₁ p q = ∑ p, r₂ p * B₂ p q
  refine sum_congr rfl fun p _ => ?_
  rcases lt_or_ge J p.val with h' | h'
  · rw [z₂ p h', zero_mul, zero_mul]
  · rw [hB p q h' h]

end SkewExistenceAyb.Forces
