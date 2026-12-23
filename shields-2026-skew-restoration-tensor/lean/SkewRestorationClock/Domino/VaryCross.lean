/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryCross.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.CeilSym

/-!
# Regular individual levels vanish across a `q`-boundary

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "In the
neutral period an upper entry crossing a `q`-boundary vanishes unless simultaneous: translate its
row by multiples of `q` to the missing end of its diagonal."

`level_zero_of_cross`: if the signed level of reach `t` is regular and the input `y` has
`y % q < t` (the entry `(y - t, y)` crosses the `q`-boundary at `y - y % q`), then the level vanishes
at `y` unless `y` is simultaneous.  `cross_zero_of_allRegular`: for each of the four individual
matrices of a lift context with every individual upper level regular, the `t = 0` entry `(x, y)`,
`x < y`, with `y % q < y - x` vanishes unless `y ≡ w` and `x ≡ 0 (mod q)`.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q w : ℕ}

/-- **A regular level of reach `t` vanishes at a nonsimultaneous input with `y % q < t`.** -/
theorem level_zero_of_cross (hqp : q ∣ p) (hq : 0 < q) (hp : 0 < p)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {t : ℕ} (hreg : RegularLevel q w M (-(t : ℤ)))
    (y : ℕ) (hy : y % q < t) (hns : ¬ Simultaneous q w (-(t : ℤ)) y) :
    sLevel M (-(t : ℤ)) y = 0 := by
  have hqp' : q ≤ p := Nat.le_of_dvd hp hqp
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hyq : y < q
    · rw [Nat.mod_eq_of_lt hyq] at hy
      exact sLevel_zero_of_neg M (by omega) (by omega)
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + q := ⟨y - q, by omega⟩
      have hns' : ¬ Simultaneous q w (-(t : ℤ)) y' := by
        intro hs
        apply hns
        obtain ⟨h1, h2⟩ := hs
        refine ⟨?_, ?_⟩
        · have : ((y' + q : ℕ) : ℤ) = y' + q := by push_cast; ring
          rw [this]
          exact (h1.add_right _).trans (by simp [Int.ModEq])
        · have : ((y' + q : ℕ) : ℤ) = y' + q := by push_cast; ring
          rw [this]
          have h3 : ((y' : ℤ) + q + -(t : ℤ)) = ((y' : ℤ) + -(t : ℤ)) + q := by ring
          rw [h3]
          exact (h2.add_right _).trans (by simp [Int.ModEq])
      have hy' : y' % q < t := by rw [Nat.add_mod_right] at hy; exact hy
      rw [hreg y' hns']
      exact ih y' (by omega) hy' hns'

/-- **Crossing entries vanish.**  In a lift context whose individual upper levels are all regular,
the `t = 0` entry `(x, y)`, `x < y < p`, of each of the four individual matrices vanishes if
`(x, y]` contains a multiple of `q` and `(x, y)` is not simultaneous. -/
theorem cross_zero_of_allRegular {S₁ S₂ S₃ S₄ : AnyStrip LambdaField p jtSeries}
    (hO : AllIndividualRegular p w q S₁ S₂ S₃ S₄)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hM : M ∈ fourOps S₁ S₂ S₃ S₄)
    (hqp : q ∣ p) (hq : 0 < q) (x y : Fin p) (hxy : (x : ℕ) < y)
    (hcross : (y : ℕ) % q < (y : ℕ) - x)
    (hns : ¬ ((y : ℤ) ≡ w [ZMOD q] ∧ (x : ℤ) ≡ 0 [ZMOD q])) : constM M x y = 0 := by
  have hp : 0 < p := by have := y.2; omega
  have hreg := hO M hM ((y : ℕ) - x) (by have := y.2; omega)
  have hz := level_zero_of_cross hqp hq hp hreg (y : ℕ) hcross (by
    rintro ⟨h1, h2⟩
    apply hns
    refine ⟨h1, ?_⟩
    have : ((y : ℕ) : ℤ) + -(((y : ℕ) - x : ℕ) : ℤ) = x := by
      push_cast [Nat.cast_sub hxy.le]; ring
    rw [this] at h2
    exact h2)
  have hlev := sLevel_neg M (a := (y : ℕ) - x) (i := (y : ℕ)) (by omega) y.2
  have hx : (⟨(y : ℕ) - ((y : ℕ) - x), by omega⟩ : Fin p) = x := Fin.ext (by simp; omega)
  rw [hlev, hx] at hz
  exact hz

end SkewRestorationClock.Domino
