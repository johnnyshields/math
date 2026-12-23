/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2JointDeltaWitness

/-!
# `lem:joint-transfer`: a nonzero `A` at the datum with `κ_0 ≠ 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`).  At the datum `(24, 3, 3, 6, 0, 0, 6, -5, 17, 12)` of
`Joint/KappaCounterexample` (`h < g`, `T ≢ w`, `κ_0 = -2` on the class of `T`), `kappaA` is a
nonzero list satisfying every field of `JointBlue` (`kappaBlueA`): `A_0 = (5, -5, 0, 0, 0, 0)` and
`A_1 = (-2, 0, 2, 0, 0, 0)` repeated with period `6`, `A_a = 0` for `a ≥ 2`.  The table is a
vector of the `26`-dimensional solution space computed by
`Compensation/scripts/joint_a_witness.py`.

* `kappaA_lift_ne`: `A_0` is not constant on the class of `w` (`A_0(3) ≠ A_0(0)`), so the conclusion
  of `GriddedLift` is an identity between nonzero terms.
* `kappa_griddedLift_nonzero`: `JointBlue.griddedLift_all` at `kappaA`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

/-- Integer table of `A a r`, `0 ≤ a ≤ 17`, `0 ≤ r < 24`. -/
def kappaATab : List (List ℤ) :=
  [[5, -5, 0, 0, 0, 0, 5, -5, 0, 0, 0, 0, 5, -5, 0, 0, 0, 0, 5, -5, 0, 0, 0, 0],
  [-2, 0, 2, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 2, 0, 0, 0, -2, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  ]

def kappaAv (a r : ℕ) : ℤ := (kappaATab.getD a []).getD r 0

noncomputable def kappaA : ℕ → ℤ → LambdaField :=
  fun a y => ((kappaAv a (y % 24).toNat : ℤ) : LambdaField)

theorem kappaAval (a : ℕ) (y : ℤ) (n : ℕ) (hn : y % 24 = n) :
    kappaA a y = ((kappaAv a n : ℤ) : LambdaField) := by
  simp [kappaA, hn]

theorem kappaAv_ge (a : ℕ) (ha : 18 ≤ a) (n : ℕ) : kappaAv a n = 0 := by
  have : kappaATab.getD a [] = [] := by
    apply List.getD_eq_default
    have : kappaATab.length = 18 := by decide +kernel
    omega
  unfold kappaAv
  rw [this]
  simp

theorem kappaAKeySkew : ∀ a : ℕ, a < 18 → ∀ n : ℕ, n < 24 → ∀ m : ℕ, m < 24 →
    (n + m + 5) % 24 = a → kappaAv a n = - kappaAv a m := by
  decide +kernel

theorem kappaAKeyLow : ∀ a : ℕ, a < 18 → ∀ n : ℕ, n < 24 → (n : ℤ) < -5 + a → kappaAv a n = 0 := by
  decide +kernel

theorem kappaAKeyHigh : ∀ a : ℕ, a < 18 → 1 ≤ a → ∀ n : ℕ, n < 24 →
    ¬ ((n : ℤ) % 3 = 0 ∧ ((n : ℤ) - a + 5) % 3 = 0) →
    kappaAv a ((n + 6) % 24) = kappaAv a n := by
  decide +kernel

theorem kappaAKeyEq : ∀ i : ℕ, i < 13 → ∀ j : ℕ, j < 24 → ∀ k : ℕ, k < 24 →
    (i + j + k + 5) % 24 = 0 →
    ∑ a ∈ Finset.range (17 + 1), (kappaTv a i * (kappaAv a j + kappaAv a k) +
      kappaTv a j * (kappaAv a i + kappaAv a k) +
      kappaTv a k * (kappaAv a i + kappaAv a j)) = 0 := by
  decide +kernel

/-- **A nonzero `A` admitted by `JointBlue` at the datum with `κ_0 ≠ 0`.** -/
theorem kappaBlueA : JointBlue 24 3 3 6 0 0 6 (-5) 17 12 kappaF kappaA where
  base := kappaBase
  Aper := by
    intro a y
    obtain ⟨n, hn, hy⟩ := kappaRed y
    simp only [Nat.cast_ofNat]
    rw [kappaAval a y n hy, kappaAval a (y + 24) n (by omega)]
  Alow := by
    intro a y hy
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    simp only [Nat.cast_ofNat] at hy
    rw [kappaAval a y n hyn]
    by_cases ha : a < 18
    · rw [kappaAKeyLow a ha n hn (by omega)]; simp
    · rw [kappaAv_ge a (by omega) n]; simp
  Avan := by
    intro a ha y
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    rw [kappaAval a y n hyn, kappaAv_ge a (by push_cast at ha; omega) n]; simp
  Askew := by
    intro a y z hyz
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    obtain ⟨m, hm, hzm⟩ := kappaRed z
    rw [kappaAval a y n hyn, kappaAval a z m hzm]
    by_cases ha : a < 18
    · unfold Int.ModEq at hyz
      rw [kappaAKeySkew a ha n hn m hm (by omega)]
      push_cast; ring
    · rw [kappaAv_ge a (by omega) n, kappaAv_ge a (by omega) m]; simp
  Ahigh := by
    intro a h1 ha y hy
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    simp only [Nat.cast_ofNat]
    rw [kappaAval a y n hyn, kappaAval a (y + 6) ((n + 6) % 24) (by omega)]
    have hnot : ¬ ((n : ℤ) % 3 = 0 ∧ ((n : ℤ) - a + 5) % 3 = 0) := by
      rintro ⟨h2, h3⟩
      apply hy
      unfold SimEnd Int.ModEq
      omega
    rw [kappaAKeyHigh a (by omega) h1 n hn hnot]
  Aeq := by
    intro i j k hi0 hiL hip hs
    obtain ⟨ni, hni, hin⟩ := kappaRed i
    obtain ⟨nj, hnj, hjn⟩ := kappaRed j
    obtain ⟨nk, hnk, hkn⟩ := kappaRed k
    unfold Int.ModEq at hs
    simp only [Nat.cast_ofNat, Nat.cast_zero] at hs hiL hip
    have hni13 : ni < 13 := by omega
    have key := kappaAKeyEq ni hni13 nj hnj nk hnk (by omega)
    have : ∑ a ∈ Finset.range (17 + 1), ysymZ (kappaF a) (kappaA a) i j k =
        (((∑ a ∈ Finset.range (17 + 1), (kappaTv a ni * (kappaAv a nj + kappaAv a nk) +
          kappaTv a nj * (kappaAv a ni + kappaAv a nk) +
          kappaTv a nk * (kappaAv a ni + kappaAv a nj)) : ℤ)) : LambdaField) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      unfold ysymZ
      rw [kappaFval a i ni hin, kappaFval a j nj hjn, kappaFval a k nk hkn,
        kappaAval a i ni hin, kappaAval a j nj hjn, kappaAval a k nk hkn]
    rw [this, key]
    simp

/-- `A_0` is not constant on the class of `w`. -/
theorem kappaA_lift_ne [CharZero LambdaField] : kappaA 0 3 ≠ kappaA 0 0 := by
  rw [kappaAval 0 3 3 (by norm_num), kappaAval 0 0 0 (by norm_num)]
  have h3 : kappaAv 0 3 = 0 := by decide +kernel
  have h0 : kappaAv 0 0 = 5 := by decide +kernel
  rw [h3, h0]
  norm_num

/-- `JointBlue.griddedLift_all` at the nonzero list `kappaA`. -/
theorem kappa_griddedLift_nonzero [CharZero LambdaField] :
    GriddedLift 24 3 0 (-5) 17 kappaF kappaA :=
  JointBlue.griddedLift_all kappaBlueA (by norm_num) (by simp [Int.ModEq])

end SkewRestorationClock.Joint
