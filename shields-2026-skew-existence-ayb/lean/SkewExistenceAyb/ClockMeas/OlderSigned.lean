/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.Older
import SkewExistenceAyb.ClockMeas.SignedTables

/-!
# The older-term tests for the signed lists

The tests on the older sums in `subsec:signed-measure` of
`shields-2026-skew-existence-ayb.tex`, from the grids of the tables below the two ages: they
vanish at three positions off the preceding step `h`, and with two positions off `h` only the leg
of the third remains, whose means vanish by `older_mean`.
-/

namespace SkewExistenceAyb.ClockMeas

open Finset

variable {K : Type*} [Field K] {U V : ℤ → ℤ → K} {hU hV : ℤ} {α β c h : ℕ}

/-- **Only the leg of the first position remains** when the other two are off `h`. -/
theorem signedOld_eq_leg (gU : OlderGrid U α h) (gV : OlderGrid V β h) {i j l : ℤ}
    (hj : ¬(h : ℤ) ∣ j - α) (hl : ¬(h : ℤ) ∣ l - α) :
    signedOld U V hU hV α β c i j l
      = firstOld U V hU hV (α + β + c : ℕ) α (i - α) (j - α)
        + secondOld U V hU hV (α + β + c : ℕ) α β (i - α) (j - α) := by
  unfold signedOld olderSum
  rw [older_leg_eq_zero gU gV hj, older_leg_eq_zero gU gV hl, add_zero, add_zero]

/-- **The older sums vanish at three positions off `h`.** -/
theorem signedOld_eq_zero (gU : OlderGrid U α h) (gV : OlderGrid V β h) {i j l : ℤ}
    (hi : ¬(h : ℤ) ∣ i - α) (hj : ¬(h : ℤ) ∣ j - α) (hl : ¬(h : ℤ) ∣ l - α) :
    signedOld U V hU hV α β c i j l = 0 := by
  rw [signedOld_eq_leg gU gV hj hl, older_leg_eq_zero gU gV hi]

/-- **The older sums have zero mean** over partners `j - α = y₀ + siteRep b (y + k - g)`, `k`
in a subgroup containing the multiples of `h`, when the partners and the third positions are off
`h`. -/
theorem signedOld_mean {b d q R y0 : ℕ} [NeZero q] (hb : 0 < b) (hh : h = b * d) (hd : d ∣ q)
    (gU : OlderGrid U α h) (gV : OlderGrid V β h) {i : ℤ} (hi : 0 < i - α)
    (hip : i - α ≤ (b * q : ℕ)) (hy0 : y0 ≤ b * q) (hR : 3 * (b * q) + α + β ≤ R)
    (perV : ∀ u, -hU ≤ u → u < (α : ℤ) →
      PeriodReg (V ((α + β + c : ℕ) - u)) ((α + β + c : ℕ) - u) (b * q) h R)
    (perU : ∀ v, -hV ≤ v → v < (β : ℤ) →
      PeriodReg (U ((α + β + c : ℕ) - v)) ((α + β + c : ℕ) - v) (b * q) h R)
    (negU : ∀ u w, w + u < 0 → U u w = 0) (negV : ∀ v w, w + v < 0 → V v w = 0)
    (g : ZMod q) (M : AddSubgroup (ZMod q)) [Fintype M]
    (hM : AddSubgroup.zmultiples (d : ZMod q) ≤ M) (y : ZMod q) (l : M → ℤ)
    (off : ∀ k : M, ¬(h : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g))
    (offl : ∀ k : M, ¬(h : ℤ) ∣ l k - α)
    (third : (h : ℤ) ∣ i - α → ∀ k : M,
      ¬(h : ℤ) ∣ y0 + siteRep b (y + (k : ZMod q) - g) + (α + β + c : ℕ)) :
    ∑ k : M, signedOld U V hU hV α β c i
      (y0 + siteRep b (y + (k : ZMod q) - g) + α) (l k) = 0 := by
  have e : ∀ k : M, signedOld U V hU hV α β c i (y0 + siteRep b (y + (k : ZMod q) - g) + α) (l k)
      = firstOld U V hU hV (α + β + c : ℕ) α (i - α) (y0 + siteRep b (y + (k : ZMod q) - g))
        + secondOld U V hU hV (α + β + c : ℕ) α β (i - α)
          (y0 + siteRep b (y + (k : ZMod q) - g)) := fun k => by
    rw [signedOld_eq_leg gU gV (by rw [add_sub_cancel_right]; exact off k) (offl k),
      add_sub_cancel_right]
  rw [sum_congr rfl fun k _ => e k]
  exact older_mean hb hh hd gU gV hi hip hy0 hR perV perU negU negV g M hM y off third

end SkewExistenceAyb.ClockMeas
