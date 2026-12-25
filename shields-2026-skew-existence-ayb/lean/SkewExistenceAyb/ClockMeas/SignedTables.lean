/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Terminal
import SkewExistenceAyb.ClockMeas.RemainingSite

/-!
# The signed lists from the chronological tables

`subsec:signed-measure` of `shields-2026-skew-existence-ayb.tex`, higher case.  With the ages
`α = a`, `β = a - δ` the lists of `eq:signed-data` are `x_i^u = U^{α+u}_{i-α}` and
`y_i^s = V^{β+s}_{i-α}`.  The full equation at one total, a vanishing third leg and the
individual positive shifts give `eq:two-safe` with the older sums; `constant_on_class` then gives
the period of `y^c`.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset

variable {K : Type*} [Field K] {U V : ℤ → ℤ → K} {M₀ N : ℕ} {hU hV : ℤ} {α β c : ℕ}

/-- `x_i^u` of `eq:signed-data`. -/
def signedX (U : ℤ → ℤ → K) (α u : ℕ) (i : ℤ) : K := U (α + u : ℕ) (i - α)

/-- `y_i^s` of `eq:signed-data`. -/
def signedY (V : ℤ → ℤ → K) (α β s : ℕ) (i : ℤ) : K := V (β + s : ℕ) (i - α)

/-- The older sums at three positions of `eq:signed-data`. -/
def signedOld (U V : ℤ → ℤ → K) (hU hV : ℤ) (α β c : ℕ) (i j l : ℤ) : K :=
  olderSum U V hU hV (α + β + c : ℕ) α β (i - α) (j - α) (l - α)

/-- **The equation on two tested arguments** of `eq:signed-new`: when the third leg carries no
new coefficient and every positive shift acts individually, only the grade zero remains next to
the older sums. -/
theorem signed_equation (P : ChronPair U V M₀ N hU hV) (hα : -hU ≤ α) (hβ : -hV ≤ β)
    {i j l : ℤ} (sum : i + j + l = M₀ + α + ((α : ℤ) - β) - c)
    (hi : (M₀ : ℤ) - N ≤ i - α) (hi' : i - α ≤ M₀) (hj : (M₀ : ℤ) - N ≤ j - α)
    (hj' : j - α ≤ M₀) (hl : (M₀ : ℤ) - N ≤ l - α) (hl' : l - α ≤ M₀)
    (third : ∀ u ≤ c, signedX U α u l = 0)
    (left : ∀ u, 0 < u → u ≤ c →
      signedX U α u i * (signedY V α β (c - u) (i + j + u) - signedY V α β (c - u) j) = 0)
    (right : ∀ u, 0 < u → u ≤ c →
      signedX U α u j * (signedY V α β (c - u) (i + j + u) - signedY V α β (c - u) i) = 0) :
    signedX U α 0 i * (signedY V α β c j - signedY V α β c (i + j))
      + signedX U α 0 j * (signedY V α β c i - signedY V α β c (i + j))
      + signedOld U V hU hV α β c i j l = 0 := by
  have e := P.terminal_equation (γ := α) (a := β) (c := c) hα hβ (i := i - α) (j := j - α)
    (l := l - α) hi hi' hj hj' hl hl' (by omega)
  simp only at e
  have land : ∀ v : ℕ, i - α + (j - α) + α + v = i + j + v - α := fun v => by ring
  simp only [land] at e
  have z : ∑ v ∈ range (c + 1), U (α + v : ℕ) (l - α)
      * (V (β + (c - v) : ℕ) (i - α) + V (β + (c - v) : ℕ) (j - α)) = 0 := by
    refine sum_eq_zero fun v hv => ?_
    have := mem_range.mp hv
    have t := third v (by omega)
    unfold signedX at t
    rw [t, zero_mul]
  rw [z, sub_zero, sum_eq_single 0] at e
  · simp only [Nat.cast_zero, add_zero, Nat.sub_zero] at e
    unfold signedX signedY signedOld
    simp only [add_zero]
    linear_combination -e
  · intro v hv v0
    have := mem_range.mp hv
    have a := left v (by omega) (by omega)
    have b := right v (by omega) (by omega)
    unfold signedX signedY at a b
    rw [a, b, add_zero]
  · exact fun h => absurd (mem_range.mpr (by omega)) h

/-- The representative in `[α, α + p)` of a class mod `p`. -/
def signedRep {p : ℕ} (α : ℕ) (q : ZMod p) : ℤ := α + (q - α).val

/-- The third position of two representatives. -/
def signedThird {p : ℕ} (M₀ α β c : ℕ) (q q' : ZMod p) : ℤ :=
  M₀ + α + ((α : ℤ) - β) - c - signedRep α q - signedRep α q'

/-- **`eq:two-safe` on the classes mod `p`**, with the older sums. -/
theorem signed_equation_cyclic {p : ℕ} [NeZero p] (P : ChronPair U V M₀ N hU hV) (hα : -hU ≤ α)
    (hβ : -hV ≤ β) (pM : p ≤ M₀) (fit : α + β + c + 2 * p ≤ N) {q q' : ZMod p}
    (land : signedY V α β c (signedRep α q + signedRep α q')
      = signedY V α β c (signedRep α (q + q')))
    (third : ∀ u ≤ c, signedX U α u (signedThird M₀ α β c q q') = 0)
    (left : ∀ u, 0 < u → u ≤ c → signedX U α u (signedRep α q)
      * (signedY V α β (c - u) (signedRep α q + signedRep α q' + u)
        - signedY V α β (c - u) (signedRep α q')) = 0)
    (right : ∀ u, 0 < u → u ≤ c → signedX U α u (signedRep α q')
      * (signedY V α β (c - u) (signedRep α q + signedRep α q' + u)
        - signedY V α β (c - u) (signedRep α q)) = 0) :
    signedX U α 0 (signedRep α q)
        * (signedY V α β c (signedRep α q') - signedY V α β c (signedRep α (q + q')))
      + signedX U α 0 (signedRep α q')
        * (signedY V α β c (signedRep α q) - signedY V α β c (signedRep α (q + q')))
      + signedOld U V hU hV α β c (signedRep α q) (signedRep α q')
          (signedThird M₀ α β c q q') = 0 := by
  have b := ZMod.val_lt (q - (α : ZMod p))
  have b' := ZMod.val_lt (q' - (α : ZMod p))
  have N0 := P.le
  rw [← land]
  refine signed_equation P hα hβ (by unfold signedThird; ring) ?_ ?_ ?_ ?_ ?_ ?_ third left right
  all_goals (simp only [signedThird, signedRep]; omega)

/-- **The period of `y^c` from the tables.**  `Γ` is the class of positions mod `p` being
tested; the third leg of two of its positions carries no new coefficient.  `S` is the safe part
of `Γ`.  The older sums vanish on safe pairs; at an unsafe class of the group generated by the
active safe shifts they have zero total over a set `J` of partners, of one of the two kinds of
`remaining_site_opposite` and `remaining_site_constant`.  Then `y^c` is constant on that group. -/
theorem signed_constant [CharZero K] {p : ℕ} [NeZero p] (P : ChronPair U V M₀ N hU hV)
    (hα : -hU ≤ α) (hβ : -hV ≤ β) (pM : p ≤ M₀) (fit : α + β + c + 2 * p ≤ N)
    {Γ : AddSubgroup (ZMod p)} {f E : Γ → K}
    (hf : ∀ q : Γ, f q = signedX U α 0 (signedRep α (q : ZMod p)))
    (hE : ∀ q : Γ, E q = signedY V α β c (signedRep α (q : ZMod p)))
    {S : Set Γ} (h0 : (0 : Γ) ∈ S)
    (land : ∀ q q' : Γ, signedY V α β c (signedRep α (q : ZMod p) + signedRep α (q' : ZMod p))
      = E (q + q'))
    (third : ∀ q q' : Γ, ∀ u ≤ c,
      signedX U α u (signedThird M₀ α β c (q : ZMod p) (q' : ZMod p)) = 0)
    (shifts : ∀ q q' : Γ, ∀ u, 0 < u → u ≤ c → signedX U α u (signedRep α (q : ZMod p))
      * (signedY V α β (c - u) (signedRep α (q : ZMod p) + signedRep α (q' : ZMod p) + u)
        - signedY V α β (c - u) (signedRep α (q' : ZMod p))) = 0)
    (old : ∀ q ∈ S, ∀ q' ∈ S, signedOld U V hU hV α β c (signedRep α (q : ZMod p))
      (signedRep α (q' : ZMod p)) (signedThird M₀ α β c (q : ZMod p) (q' : ZMod p)) = 0)
    (hland : ∀ q ∈ S, ∀ q' ∈ S, q + q' ∉ S → f q + f q' = 0)
    (rest : ∀ i ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}, i ∉ S →
      ∃ J : Finset Γ, J.Nonempty ∧
        (∀ j ∈ J, j ∈ S ∧ j ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}) ∧
        ∑ j ∈ J, signedOld U V hU hV α β c (signedRep α (i : ZMod p)) (signedRep α (j : ZMod p))
          (signedThird M₀ α β c (i : ZMod p) (j : ZMod p)) = 0 ∧
        ((f i ≠ 0 ∧ ∀ j ∈ J, f j = -f i) ∨
          ∃ lev : K, lev ≠ 0 ∧ (∀ j ∈ J, f j = lev) ∧
            ∀ j ∈ J, i + j ∈ S ∧ i + j ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}))
    {q : Γ} (hq : q ∈ AddSubgroup.closure {a | a ∈ S ∧ f a ≠ 0}) : E q = E 0 := by
  have eq : ∀ q q' : Γ, f q • (E q' - E (q + q')) + f q' • (E q - E (q + q'))
      + signedOld U V hU hV α β c (signedRep α (q : ZMod p)) (signedRep α (q' : ZMod p))
        (signedThird M₀ α β c (q : ZMod p) (q' : ZMod p)) = 0 := fun q q' => by
    have l := land q q'
    rw [hE, AddSubgroup.coe_add] at l
    have := signed_equation_cyclic P hα hβ pM fit (q := (q : ZMod p)) (q' := (q' : ZMod p)) l
      (third q q') (shifts q q') (fun u u0 uc => by
        have := shifts q' q u u0 uc
        rwa [add_comm (signedRep α (q' : ZMod p))] at this)
    simpa only [smul_eq_mul, hf, hE, AddSubgroup.coe_add] using this
  refine constant_on_class (S := S) (fun x hx y hy => ?_) hland h0 (fun i hi iS safe => ?_) hq
  · have e := eq x y
    rwa [old x hx y hy, add_zero] at e
  · obtain ⟨J, ne, mem, mean, kind⟩ := rest i hi iS
    have heq := fun j (_ : j ∈ J) => eq i j
    have sv : ∀ j ∈ J, E j = E 0 := fun j hj => safe j (mem j hj).1 (mem j hj).2
    rcases kind with ⟨fi, opp⟩ | ⟨lev, lev0, val, sums⟩
    · exact remaining_site_opposite ne fi sv opp heq mean
    · exact remaining_site_constant ne lev0 sv (fun j hj => safe _ (sums j hj).1 (sums j hj).2)
        val heq mean

end SkewExistenceAyb.ClockMeas
