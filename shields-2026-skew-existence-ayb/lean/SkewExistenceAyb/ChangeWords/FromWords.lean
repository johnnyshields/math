/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.ChangeWords.Histories
import SkewExistenceAyb.Grids.CyclicSeparation

/-!
# The first failure from two words, and the next cyclic component

`completion_of_words` takes the tables of two connected diagrams with equal cell Schur functions,
so that the skew reflection and the cyclic identity of `completion_of_histories` hold.
`next_component_of_completion` applies `lem:cyclic-separation` to the completed profiles, as in
`subsec:next-component`.
-/

namespace SkewExistenceAyb.ChangeWords

open Finset SkewGluing

variable {n g : ℕ} [NeZero n] [NeZero g]

/-- **The first failure on each side, from the words.**  `F₀`, `G₀` are connected with equal cell
Schur functions, `φ` is a common change of variable, the changed differences of the two headings
have least totals at least `mX`, `mY`, and `M₀` is a base length up to the span.  The remaining
hypotheses are those of `completion_of_histories` on the two chronological tables. -/
theorem completion_of_words {F₀ G₀ : Diagram} {N M₀ mX mY : ℕ} (co : Coequal F₀ G₀ N)
    {φ : PowerSeries HField} (hφ : PowerSeries.constantCoeff φ = 0) (hM₀ : M₀ ≤ N)
    (lowX : ∀ i j, i + j < mX → substXY φ (ent co.xM) i j = 0)
    (lowY : ∀ i j, i + j < mY → substXY φ (ent co.turn.xM) i j = 0)
    (h : g ∣ n) {α β HX B lo hi : ℤ} (ha : -((M₀ : ℤ) - mX) ≤ α) (hb : -((M₀ : ℤ) - mY) ≤ β)
    (hM : g ∣ M₀) (fit0 : (M₀ : ℤ) - N ≤ lo) (fit1 : hi ≤ M₀)
    (lo1 : lo ≤ HX) (lo2 : lo ≤ B + 1) (lo3 : lo ≤ M₀ - (α + β) - (HX + n - 1) - (B + n))
    (hi1 : HX + n - 1 ≤ hi) (hi2 : B + n ≤ hi) (hi3 : M₀ - (α + β) - HX - (B + 1) ≤ hi)
    (gridU : ∀ u < α, ∀ x, chronTab (substXY φ (ent co.xM)) M₀ u x ≠ 0 →
      (g : ℤ) ∣ x ∧ (g : ℤ) ∣ u)
    (gridV : ∀ v < β, ∀ x, chronTab (substXY φ (ent co.turn.xM)) M₀ v x ≠ 0 →
      (g : ℤ) ∣ x ∧ (g : ℤ) ∣ v)
    (F : ZMod n → HField) (Uc Vc : ℤ → ZMod n → HField) (P : ZMod g → HField)
    (valF : ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬((g : ℤ) ∣ x ∧ (g : ℤ) ∣ x + α) →
      chronTab (substXY φ (ent co.xM)) M₀ α x = F x)
    (valP : ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬((g : ℤ) ∣ x ∧ (g : ℤ) ∣ x + β) →
      chronTab (substXY φ (ent co.turn.xM)) M₀ β x = P x)
    (valU : ∀ w, α < w → ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬(g : ℤ) ∣ x →
      chronTab (substXY φ (ent co.xM)) M₀ w x = Uc w x)
    (valV : ∀ w, β < w → ∀ x : ℤ, lo ≤ x → x ≤ hi → ¬(g : ℤ) ∣ x →
      chronTab (substXY φ (ent co.turn.xM)) M₀ w x = Vc w x)
    (oddU : ∀ w x, ZMod.castHom h (ZMod g) x ≠ 0 → Uc w x = -Uc w (((M₀ : ℤ) - w : ℤ) - x))
    (oddV : ∀ w x, ZMod.castHom h (ZMod g) x ≠ 0 → Vc w x = -Vc w (((M₀ : ℤ) - w : ℤ) - x))
    (oddF : ∀ x, ZMod.castHom h (ZMod g) x ≠ 0 → F x = -F ((M₀ : ZMod n) - (α : ZMod n) - x))
    (Podd : ∀ y, P y = -P (-(β : ZMod g) - y))
    (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0) :
    ∃ Fc : ZMod g → HField,
      (∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧ ZMod.castHom h (ZMod g) x + (α : ZMod g) = 0) →
        F x = Fc (ZMod.castHom h (ZMod g) x)) ∧
      (∀ y, Fc y = -Fc (-(α : ZMod g) - y)) ∧
      ∀ x y z, x + y + z = -(α : ZMod g) - (β : ZMod g) → cyc Fc P x y z = 0 := by
  have sX := substXY_skew φ co.ent_skew
  have sY := substXY_skew φ co.turn.ent_skew
  have base : ((M₀ : ℕ) : ZMod n) = ((M₀ : ℤ) : ZMod n) := (Int.cast_natCast M₀).symm
  refine completion_of_histories h _ _ (M₀ := (M₀ : ℤ)) (hU := (M₀ : ℤ) - mX)
    (hV := (M₀ : ℤ) - mY) ha hb (Int.natCast_dvd_natCast.2 hM) lo1 lo2 lo3 hi1 hi2 hi3
    (chronTab_reflect sX M₀) (chronTab_reflect sY M₀) ?_ gridU gridV F Uc Vc P valF valP valU
    valV oddU oddV (by rwa [← base]) Podd least
  intro i j l il ih jl jh ll lh sum
  exact pairSum_cyclic sX sY hM₀ lowX lowY
    (fun a ha b hb c hc => polarized_subst hφ (ent co.xM) (ent co.turn.xM)
      (fun a ha b hb c hc => co.polarized ha hb hc) ha hb hc)
    (fit0.trans il) (ih.trans fit1) (fit0.trans jl) (jh.trans fit1) (fit0.trans ll)
    (lh.trans fit1) sum

omit [NeZero n] in
/-- **The next cyclic component, from the completion.**  The known profile `P` has age `r` and
least period `g`, the completed list `Fc` age `β`; `F` is the list of age `β` on the sites mod
`n`, not zero at a private site and with the blank `[-c, -β-1]`.  Then the least period `k` of
`Fc` is a proper nonunit divisor of `g` dividing `r`, off whose multiples `P` agrees with its
average over the lifts, with `eq:whole-second` and `eq:excess-blank` at `σ = β - r`,
`η = c - r`.  The separation is applied in the coordinates of the completion; translating by
`r` afterwards changes nothing, `r` being a period of `Fc`. -/
theorem next_component_of_completion {K : Type*} [Field K] [CharZero K] (h : g ∣ n)
    (F : ZMod n → K) (Fc P : ZMod g → K) (r β c : ℤ) (ηnn : r ≤ c) (βc : β ≤ c)
    (val : ∀ x, ¬(ZMod.castHom h (ZMod g) x = 0 ∧ ZMod.castHom h (ZMod g) x + (β : ZMod g) = 0) →
      F x = Fc (ZMod.castHom h (ZMod g) x))
    (odd : ∀ y, Fc y = -Fc (-(β : ZMod g) - y))
    (eqn : ∀ x y z, x + y + z = -(β : ZMod g) - (r : ZMod g) → cyc Fc P x y z = 0)
    (Podd : ∀ y, P y = -P (-(r : ZMod g) - y))
    (least : ∀ s, (∀ y, P (y + s) = P y) → s = 0)
    (nz : ∃ x, ZMod.castHom h (ZMod g) x ≠ 0 ∧ F x ≠ 0)
    (blank : ∀ z : ℤ, -c ≤ z → z ≤ -β - 1 → F z = 0) :
    ∃ k : ℕ, 1 < k ∧ k < g ∧ k ∣ g ∧ (k : ℤ) ∣ r ∧
      (∀ p, Function.Periodic Fc p ↔ (k : ZMod g) ∣ p) ∧
      (∀ x, ¬(k : ZMod g) ∣ x →
        ((g / k : ℕ) : K) * P x = ∑ j ∈ range (g / k), P (x + j * k)) ∧
      c - β < k ∧ (0 < r → 0 < β ∧ c - r < β) ∧
      -(g : ℤ) < β - r ∧ β - r ≤ c - r ∧
      (∀ x, Fc (-((β - r : ℤ) : ZMod g) - x) = -Fc x) ∧
      Changes.Blank Fc (-(c - r)) (-(β - r) - 1) ∧ Changes.Blank Fc 1 (c - r - (β - r)) := by
  have Fc0 : Fc ≠ 0 := by
    obtain ⟨x, px, ne⟩ := nz
    intro z
    exact ne (by rw [val x fun c => px c.1, z, Pi.zero_apply])
  have Fcblank : Changes.Blank Fc (-c) (-β - 1) := by
    intro z z0 z1
    by_cases sim : (z : ZMod g) = 0 ∧ (z : ZMod g) + (β : ZMod g) = 0
    · have e := odd 0
      have β0 : (β : ZMod g) = 0 := by linear_combination sim.2 - sim.1
      rw [β0, neg_zero, sub_zero] at e
      have two : (2 : K) * Fc 0 = 0 := by linear_combination e
      rw [sim.1]
      exact (mul_eq_zero.1 two).resolve_left two_ne_zero
    · have := val (z : ZMod n) (by rwa [map_intCast])
      rw [map_intCast, blank z z0 z1] at this
      exact this.symm
  obtain ⟨k, k1, klt, kg, kq, per, avg⟩ := cyclic_separation Fc P (-(β : ZMod g)) (-(r : ZMod g))
    (fun x => by rw [odd x, neg_neg]) (fun x => by rw [Podd x, neg_neg]) Fc0
    (fun i j l sum => eqn i j l (by rw [sum]; ring)) least
  have k0 : 0 < k := by omega
  have kr : (k : ℤ) ∣ r := (Changes.dvd_intCast_iff kg r).1 (dvd_neg.1 kq)
  have Cper : Function.Periodic Fc (k : ZMod g) := (per _).2 dvd_rfl
  have reach : c - β < k := by
    by_contra d
    exact Fc0 (Changes.eq_zero_of_blank k0 Cper (a := -c) (by omega) Fcblank)
  have shift : ∀ x, Fc (x + (r : ZMod g)) = Fc x := by
    intro x
    obtain ⟨t, ht⟩ := kr
    have e : (r : ZMod g) = ((t : ℤ) : ZMod g) * (k : ZMod g) := by
      rw [ht]
      push_cast
      ring
    rw [e]
    exact Cper.int_mul t x
  have klg : (k : ℤ) < g := by exact_mod_cast klt
  have rk : 0 < r → (k : ℤ) ≤ r := fun r0 => Int.le_of_dvd r0 kr
  refine ⟨k, k1, klt, kg, kr, per, avg, reach, fun r0 => ?_, by omega, by omega, fun x => ?_,
    fun x x0 x1 => ?_, fun x x0 x1 => ?_⟩
  · have := rk r0
    omega
  · rw [show -((β - r : ℤ) : ZMod g) - x = -(β : ZMod g) - x + (r : ZMod g) by push_cast; ring,
      shift, odd x, neg_neg]
  · have := Fcblank (x - r) (by omega) (by omega)
    rw [← shift, Int.cast_sub, sub_add_cancel] at this
    exact this
  · have z := Fcblank (-β - x) (by omega) (by omega)
    have e := odd (x : ZMod g)
    rw [Int.cast_sub, Int.cast_neg] at z
    rw [z, neg_zero] at e
    exact e

end SkewExistenceAyb.ChangeWords
