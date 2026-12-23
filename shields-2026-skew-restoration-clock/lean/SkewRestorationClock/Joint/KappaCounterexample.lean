/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Joint.XKappa
import SkewRestorationClock.Joint.IncMid0

/-!
# `lem:joint-transfer`: `JointBlueKappa` and `JointMid0Kappa` are false as stated

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:joint-transfer`).  Recorded negative result: the statements `JointBlueKappa` (`Joint/XKappa`)
and `JointMid0Kappa` (`Joint/IncMid0`), "`κ_0 = 0` for every datum with `T ≢ w (mod g)`", are
refuted by one explicit datum.

The datum is `(p, q, g, D, w, h, x, T, L, U) = (24, 3, 3, 6, 0, 0, 6, -5, 17, 12)` with the
`p`-periodic list `F a r`, `0 ≤ a ≤ 17`, `0 ≤ r < 24`, given by the table `kappaTab` (and `0` for
`a ≥ 18`).

* `kappaBase`: every field of `JointBase` holds.
* `kappaBlue`, `kappaMid0`: `JointBlue` and `JointMid0` accept `A = 0` (and `Rhs = 0`), since their
  `A`-fields are homogeneous linear.  Hence both `κ_0` statements are statements about
  `JointBase` data alone.
* `kappaVal`: `mbar 24 3 (F 0) 1 = -2`, for the class `1 ≡ T (mod 3)`, with `T ≢ w (mod 3)`.
* `not_jointBlueKappa`, `not_jointMid0Kappa`.

`JointBase` alone therefore does not force `κ_0 = 0`; the cases proved elsewhere (`g ≤ h`,
`kappa_zero`) are the ones its fields do cover.

Sorry-free.
-/

namespace SkewRestorationClock.Joint

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries
  SkewRestorationClock.Proper SkewRestorationClock.Domino

/-- Integer table of `F a r`, `0 ≤ a ≤ 17`, `0 ≤ r < 24`. -/
def kappaTab : List (List ℤ) :=
  [[0, -2, 2, 0, -2, 2, -3, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 3, -2, 2, 0, -2, 2],
  [-5, 0, 5, -5, 0, 5, -5, 0, 5, -5, 0, 5, -5, 0, 5, -5, 0, 5, -5, 0, 5, -5, 0, 5],
  [-2, 2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0, -2, 2, 0],
  [-7, -4, 4, -8, -4, 4, -8, -4, 4, -8, -4, 4, 8, -4, 4, 8, -4, 4, 8, -4, 4, 7, -4, 4],
  [-2, 0, 2, -2, 0, 2, -2, 0, 2, -2, 0, 2, -2, 0, 2, -2, 0, 2, -2, 0, 2, -2, 0, 2],
  [-8, 8, 0, -8, 8, 0, -8, 8, 0, -8, 8, 0, -8, 8, 0, -8, 8, 0, -8, 8, 0, -8, 8, 0],
  [-7, -1, 1, -7, -1, 1, -1, -1, 1, 0, -1, 1, 1, -1, 1, 7, -1, 1, 7, -1, 1, 0, -1, 1],
  [-8, 0, 8, -8, 0, 8, -8, 0, 8, -8, 0, 8, -8, 0, 8, -8, 0, 8, -8, 0, 8, -8, 0, 8],
  [-5, 5, 0, -5, 5, 0, -5, 5, 0, -5, 5, 0, -5, 5, 0, -5, 5, 0, -5, 5, 0, -5, 5, 0],
  [-6, -1, 1, -2, -1, 1, -4, -1, 1, 4, -1, 1, 2, -1, 1, 6, -1, 1, -1, -1, 1, 1, -1, 1],
  [-1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
  [-9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0],
  [-7, -7, 7, -1, -7, 7, 0, -7, 7, 1, -7, 7, 7, -7, 7, -4, -7, 7, 0, -7, 7, 4, -7, 7],
  [-1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1],
  [-9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0, -9, 9, 0],
  [-8, -4, 4, -4, -4, 4, 4, -4, 4, 8, -4, 4, -9, -4, 4, -8, -4, 4, 8, -4, 4, 9, -4, 4],
  [-6, 0, 6, -6, 0, 6, -6, 0, 6, -6, 0, 6, -6, 0, 6, -6, 0, 6, -6, 0, 6, -6, 0, 6],
  [-4, 4, 0, -4, 4, 0, -4, 4, 0, -4, 4, 0, -4, 4, 0, -4, 4, 0, -4, 4, 0, -4, 4, 0]
  ]

def kappaTv (a r : ℕ) : ℤ := (kappaTab.getD a []).getD r 0

noncomputable def kappaF : ℕ → ℤ → LambdaField :=
  fun a y => ((kappaTv a (y % 24).toNat : ℤ) : LambdaField)

theorem kappaRed (y : ℤ) : ∃ n : ℕ, n < 24 ∧ y % 24 = n := ⟨(y % 24).toNat, by omega, by omega⟩

theorem kappaFval (a : ℕ) (y : ℤ) (n : ℕ) (hn : y % 24 = n) :
    kappaF a y = ((kappaTv a n : ℤ) : LambdaField) := by
  simp [kappaF, hn]

theorem kappaRowsOk :
    kappaTab.length = 18 ∧ ∀ i < 18, (kappaTab.getD i []).length = 24 := by decide +kernel

theorem kappaKeySkew : ∀ a : ℕ, a < 18 → ∀ n : ℕ, n < 24 → ∀ m : ℕ, m < 24 →
    (n + m + a) % 24 = 0 → kappaTv a n = - kappaTv a m := by
  decide +kernel

theorem kappaKeyReg : ∀ a : ℕ, a < 18 → ∀ n : ℕ, n < 24 →
    ¬ ((n : ℤ) % 3 = 0 ∧ ((n : ℤ) + a) % 3 = 0) →
    kappaTv a ((n + 3) % 24) = kappaTv a n := by decide +kernel

theorem kappaKeyNz : kappaTv 0 6 = -3 := by decide +kernel
theorem kappaKeyZero3 : kappaTv 0 3 = 0 := by decide +kernel

def kappaSset : Finset ℕ := (Finset.Ioo 0 24).filter fun n => 3 ∣ n ∧ kappaTv 0 n ≠ 0

theorem kappakappaSsetGcd : (insert 24 kappaSset).gcd id = 6 := by decide +kernel

theorem kappaBase : JointBase 24 3 3 6 0 0 6 (-5) 17 12 kappaF where
  hp := by norm_num
  hq := by norm_num
  hqg := by norm_num
  hgD := by norm_num
  hDp := by norm_num
  hqD := by norm_num
  hwp := by norm_num
  hhw := by simp [Int.ModEq]
  hx := by norm_num
  hxh := by norm_num
  hL := by norm_num
  hTD := by norm_num
  hLU := by norm_num
  hLℓ := by norm_num
  hLg := by norm_num
  Fper := by
    intro a y
    obtain ⟨n, hn, hy⟩ := kappaRed y
    simp only [Nat.cast_ofNat]
    rw [kappaFval a y n hy, kappaFval a (y + 24) n (by omega)]
  Freg := by
    intro a ha y hy
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    simp only [Nat.cast_ofNat]
    rw [kappaFval a y n hyn, kappaFval a (y + 3) ((n + 3) % 24) (by omega)]
    have hnot : ¬ ((n : ℤ) % 3 = 0 ∧ ((n : ℤ) + a) % 3 = 0) := by
      rintro ⟨h1, h2⟩
      apply hy
      unfold SimEnd Int.ModEq
      omega
    rw [kappaKeyReg a (by omega) n hn hnot]
  Fskew := by
    intro a ha y z hyz
    obtain ⟨n, hn, hyn⟩ := kappaRed y
    obtain ⟨m, hm, hzm⟩ := kappaRed z
    rw [kappaFval a y n hyn, kappaFval a z m hzm]
    unfold Int.ModEq at hyz
    rw [kappaKeySkew a (by omega) n hn m hm (by omega)]
    push_cast; ring
  Flow := by
    intro a y hy
    have : 0 ≤ y % 24 := by omega
    omega
  hθx := by
    refine ⟨by norm_num, ?_⟩
    rw [kappaFval 0 _ 6 (by norm_num)]
    simp [kappaKeyNz]
  hθmin := by
    intro n hn0 hn6 hq
    obtain rfl : n = 3 := by omega
    rw [kappaFval 0 _ 3 (by norm_num)]
    simp [kappaKeyZero3]
  hshift := by
    intro n _ hn _ _
    omega
  hgen := by
    classical
    have hS : ((Finset.Ioo 0 24).filter fun n : ℕ =>
        3 ∣ n ∧ kappaF 0 (((0 : ℕ) : ℤ) + n) ≠ 0) = kappaSset := by
      ext n
      simp only [Finset.mem_filter, kappaSset]
      refine and_congr_right fun hn => and_congr_right fun _ => ?_
      have hn24 : n < 24 := (Finset.mem_Ioo.1 hn).2
      rw [kappaFval 0 _ n (by omega)]
      simp
    rw [hS]
    exact kappakappaSsetGcd

/-- `A = 0` is admitted by `JointBlue`. -/
theorem kappaBlue : JointBlue 24 3 3 6 0 0 6 (-5) 17 12 kappaF (fun _ _ => 0) where
  base := kappaBase
  Aper := by simp
  Alow := by simp
  Avan := by simp
  Askew := by simp
  Ahigh := by simp
  Aeq := by simp [ysymZ]

theorem kappaMid0 : JointMid0 24 3 3 6 0 0 6 (-5) 17 12 kappaF (fun _ _ => 0) (fun _ _ => 0) where
  base := kappaBase
  Aper := by simp
  Alow := by simp
  Avan := by simp
  Asymm := by simp
  Ahigh := by simp
  Rper := by simp
  Rreg := by simp
  Aeq := by simp

theorem kappaVal : mbar 24 3 (kappaF 0) 1 = ((-2 : ℤ) : LambdaField) := by
  have hs : ∑ t ∈ Finset.range 8, kappaF 0 (1 + (t : ℤ) * 3)
      = ((-16 : ℤ) : LambdaField) := by
    have : ∑ t ∈ Finset.range 8, kappaF 0 (1 + (t : ℤ) * 3)
        = (((∑ t ∈ Finset.range 8, kappaTv 0 ((1 + (t : ℤ) * 3) % 24).toNat : ℤ)) :
          LambdaField) := by
      push_cast [kappaF]
      rfl
    rw [this]
    have h16 : (∑ t ∈ Finset.range 8, kappaTv 0 ((1 + (t : ℤ) * 3) % 24).toNat : ℤ) = -16 := by
      decide +kernel
    rw [h16]
  unfold mbar
  rw [show ((24 : ℕ) / (3 : ℕ)) = 8 by norm_num]
  simp only [Nat.cast_ofNat]
  rw [hs]
  push_cast
  norm_num

theorem not_jointBlueKappa : ¬ JointBlueKappa := by
  intro h
  have := h 24 3 3 6 0 0 6 (-5) 17 12 kappaF (fun _ _ => 0) kappaBlue (by decide) 1 (by decide)
  rw [kappaVal] at this
  norm_num at this

theorem not_jointMid0Kappa : ¬ JointMid0Kappa := by
  intro h
  have := h 24 3 3 6 0 0 6 (-5) 17 12 kappaF (fun _ _ => 0) (fun _ _ => 0) kappaMid0 (by decide) 1
    (by decide)
  rw [kappaVal] at this
  norm_num at this

end SkewRestorationClock.Joint
