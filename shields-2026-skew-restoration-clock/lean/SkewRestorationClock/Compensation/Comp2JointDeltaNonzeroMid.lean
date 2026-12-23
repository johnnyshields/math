/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Compensation.Comp2JointDeltaNonzero

/-!
# `lem:joint-transfer`: a nonzero `A` for the `S` test at the datum with `κ_0 ≠ 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`).  At the datum `(24, 3, 3, 6, 0, 0, 6, -5, 17, 12)` of
`Joint/KappaCounterexample` (`h < g`, `T ≢ w`, `κ_0 = -2` on the class of `T`), `kappaSA` is a
nonzero list satisfying every field of `JointMid0` with `Rhs = 0` (`kappaMid0A`):
`A_1 = (8, 8, 8, 0, 8, 0)` and `A_7 = (0, 0, 0, 5, 0, 5)` repeated with period `6`, every other
level `0`.  The table is a vector of the `36`-dimensional solution space (the `A` columns, with
`Rhs` free) computed by `Compensation/scripts/joint_a_witness.py mid0`; its `Rhs` columns are zero.

* `kappaSA_lift_ne`: `A_1` is not constant on the class of `w`, so the conclusion of `GriddedLift`
  is an identity between nonzero terms.
* `kappa_griddedLift_nonzero_mid`: `JointMid0.griddedLift_all` at `kappaSA`.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

/-- Integer table of `A a r`, `0 ≤ a ≤ 17`, `0 ≤ r < 24`. -/
def kappaSATab : List (List ℤ) :=
  [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [8, 8, 8, 0, 8, 0, 8, 8, 8, 0, 8, 0, 8, 8, 8, 0, 8, 0, 8, 8, 8, 0, 8, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 5, 0, 0, 0, 5, 0, 5],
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

def kappaSAv (a r : ℕ) : ℤ := (kappaSATab.getD a []).getD r 0

noncomputable def kappaSA : ℕ → ℤ → LambdaField :=
  fun a y => ((kappaSAv a (y % 24).toNat : ℤ) : LambdaField)

theorem kappaSAval (a : ℕ) (y : ℤ) (n : ℕ) (hn : y % 24 = n) :
    kappaSA a y = ((kappaSAv a n : ℤ) : LambdaField) := by
  simp [kappaSA, hn]

theorem kappaSAv_ge (a : ℕ) (ha : 18 ≤ a) (n : ℕ) : kappaSAv a n = 0 := by
  have : kappaSATab.getD a [] = [] := by
    apply List.getD_eq_default
    have : kappaSATab.length = 18 := by decide +kernel
    omega
  unfold kappaSAv
  rw [this]
  simp

theorem kappaSAKeySymm : ∀ a : ℕ, a < 18 → ∀ n : ℕ, n < 24 → ∀ m : ℕ, m < 24 →
    (n + m + 5) % 24 = a → kappaSAv a n = kappaSAv a m := by
  decide +kernel

theorem kappaSAKeyLow : ∀ a : ℕ, a < 18 → ∀ n : ℕ, n < 24 → (n : ℤ) < -5 + a →
    kappaSAv a n = 0 := by
  decide +kernel

theorem kappaSAKeyHigh : ∀ a : ℕ, a < 18 → 1 ≤ a → ∀ n : ℕ, n < 24 →
    ¬ ((n : ℤ) % 3 = 0 ∧ ((n : ℤ) - a + 5) % 3 = 0) →
    kappaSAv a ((n + 6) % 24) = kappaSAv a n := by
  decide +kernel

theorem kappaSAKeyEq : ∀ i : ℕ, i < 13 → ∀ j : ℕ, j < 24 → ∀ k : ℕ, k < 24 →
    (i + j + k + 5) % 24 = 0 →
    ∑ a ∈ Finset.range (17 + 1), (kappaTv a i * (kappaSAv a j - kappaSAv a k) +
      kappaTv a j * (kappaSAv a i - kappaSAv a k) -
      kappaTv a k * (kappaSAv a i - kappaSAv a j)) = 0 := by
  decide +kernel

/-- **A nonzero `A` admitted by `JointMid0` (with `Rhs = 0`) at the datum with `κ_0 ≠ 0`.** -/
theorem kappaMid0A :
    JointMid0 24 3 3 6 0 0 6 (-5) 17 12 kappaF kappaSA (fun _ _ => 0) where
  base := kappaBase
  Aper := by
    intro a y
    obtain ⟨n, hn, hy⟩ := kappaRed y
    simp only [Nat.cast_ofNat]
    rw [kappaSAval a y n hy, kappaSAval a (y + 24) n (by omega)]
  Alow := by
    intro a y hy
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    simp only [Nat.cast_ofNat] at hy
    rw [kappaSAval a y n hyn]
    by_cases ha : a < 18
    · rw [kappaSAKeyLow a ha n hn (by omega)]; simp
    · rw [kappaSAv_ge a (by omega) n]; simp
  Avan := by
    intro a ha y
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    rw [kappaSAval a y n hyn, kappaSAv_ge a (by push_cast at ha; omega) n]; simp
  Asymm := by
    intro a y z hyz
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    obtain ⟨m, hm, hzm⟩ := kappaRed z
    rw [kappaSAval a y n hyn, kappaSAval a z m hzm]
    by_cases ha : a < 18
    · unfold Int.ModEq at hyz
      rw [kappaSAKeySymm a ha n hn m hm (by omega)]
    · rw [kappaSAv_ge a (by omega) n, kappaSAv_ge a (by omega) m]
  Ahigh := by
    intro a h1 ha y hy
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    simp only [Nat.cast_ofNat]
    rw [kappaSAval a y n hyn, kappaSAval a (y + 6) ((n + 6) % 24) (by omega)]
    have hnot : ¬ ((n : ℤ) % 3 = 0 ∧ ((n : ℤ) - a + 5) % 3 = 0) := by
      rintro ⟨h2, h3⟩
      apply hy
      unfold SimEnd Int.ModEq
      omega
    rw [kappaSAKeyHigh a (by omega) h1 n hn hnot]
  Rper := by simp
  Rreg := by simp
  Aeq := by
    intro i j k hi0 hiL hip hs
    obtain ⟨ni, hni, hin⟩ := kappaRed i
    obtain ⟨nj, hnj, hjn⟩ := kappaRed j
    obtain ⟨nk, hnk, hkn⟩ := kappaRed k
    unfold Int.ModEq at hs
    simp only [Nat.cast_ofNat, Nat.cast_zero] at hs hiL hip
    have hni13 : ni < 13 := by omega
    have key := kappaSAKeyEq ni hni13 nj hnj nk hnk (by omega)
    have : ∑ a ∈ Finset.range (17 + 1),
        (kappaF a i * (kappaSA a j - kappaSA a k) + kappaF a j * (kappaSA a i - kappaSA a k) -
          kappaF a k * (kappaSA a i - kappaSA a j)) =
        (((∑ a ∈ Finset.range (17 + 1), (kappaTv a ni * (kappaSAv a nj - kappaSAv a nk) +
          kappaTv a nj * (kappaSAv a ni - kappaSAv a nk) -
          kappaTv a nk * (kappaSAv a ni - kappaSAv a nj)) : ℤ)) : LambdaField) := by
      push_cast
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [kappaFval a i ni hin, kappaFval a j nj hjn, kappaFval a k nk hkn,
        kappaSAval a i ni hin, kappaSAval a j nj hjn, kappaSAval a k nk hkn]
    rw [this, key]
    simp

/-- `A_1` is not constant on the class of `w`. -/
theorem kappaSA_lift_ne [CharZero LambdaField] : kappaSA 1 3 ≠ kappaSA 1 0 := by
  rw [kappaSAval 1 3 3 (by norm_num), kappaSAval 1 0 0 (by norm_num)]
  have h3 : kappaSAv 1 3 = 0 := by decide +kernel
  have h0 : kappaSAv 1 0 = 8 := by decide +kernel
  rw [h3, h0]
  norm_num

/-- `JointMid0.griddedLift_all` at the nonzero list `kappaSA`. -/
theorem kappa_griddedLift_nonzero_mid [CharZero LambdaField] :
    GriddedLift 24 3 0 (-5) 17 kappaF kappaSA :=
  JointMid0.griddedLift_all kappaMid0A (by norm_num) (by simp [Int.ModEq])

end SkewRestorationClock.Joint
