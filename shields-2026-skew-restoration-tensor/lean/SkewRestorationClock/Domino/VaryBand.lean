/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryBand.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryGap
import SkewRestorationClock.Domino.VaryCross

/-!
# Regular individual levels give the gap band structure at `t = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two actual caps» (`lem:smaller`): "In the
neutral period an upper entry crossing a `q`-boundary vanishes unless simultaneous: translate its row
by multiples of `q` to the missing end of its diagonal.  A nonsimultaneous entry crossing the end of
an `a`-head also vanishes by translating to the cut after `w`."

For an individual operator `M` of a lift context whose signed levels `-t`, `0 ≤ t < p`, are all
regular, and whose `t = 0` matrix `N = constM M` has the cut after `w` (`N x y = 0` for
`x ≤ w < y`), with `a = w % q`:

* `entry_shift`: `N (x + q) (y + q) = N x y` for an upper entry that is not simultaneous;
* `entry_headcut`: `N x y = 0` for `x`, `y` in one band with `x % q ≤ a < y % q`;
* `gap_of_regular`: `GapIsolated q a N` and `GapShift q a N`.

`cut_gauge`: the cut after `w` survives multiplication by lower triangular matrices.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p : ℕ}

/-- The cut after `w` of `L` survives lower triangular gauges on both sides. -/
theorem cut_gauge {K : Type*} [Field K] {A L B : Matrix (Fin p) (Fin p) K} (hA : IsLower A)
    (hB : IsLower B) {w : ℕ} (hL : ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → L x y = 0)
    (x y : Fin p) (hx : (x : ℕ) ≤ w) (hy : w < (y : ℕ)) : (A * L * B) x y = 0 := by
  by_contra h
  obtain ⟨x', y', hx', hy', hne⟩ :=
    SkewRestorationClock.Ribbon.proj_entry_exists A L B hA hB x y h
  refine hne (hL x' y' ?_ ?_)
  · have := Fin.le_def.mp hx'; omega
  · have := Fin.le_def.mp hy'; omega

theorem zmod_iff_mod {q a b : ℕ} : (a : ℤ) ≡ (b : ℤ) [ZMOD q] ↔ a % q = b % q :=
  Int.natCast_modEq_iff

variable {q w : ℕ}

/-- **Entries repeat under translation by `q`** unless simultaneous. -/
theorem entry_shift {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ))) (x y : ℕ) (hxy : x ≤ y)
    (hyq : y + q < p) (hns : ¬ (y % q = w % q ∧ x % q = 0)) :
    constM M ⟨x + q, by omega⟩ ⟨y + q, hyq⟩ = constM M ⟨x, by omega⟩ ⟨y, by omega⟩ := by
  have hyp : y < p := by omega
  have hr := hreg (y - x) (by omega) y (by
    rintro ⟨h1, h2⟩
    apply hns
    refine ⟨zmod_iff_mod.mp h1, ?_⟩
    have : ((y : ℤ) + -((y - x : ℕ) : ℤ)) = (x : ℤ) := by push_cast [Nat.cast_sub hxy]; ring
    rw [this] at h2
    have := zmod_iff_mod.mp (show ((x : ℕ) : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD q] by simpa using h2)
    simpa using this)
  have e1 := sLevel_neg M (a := y - x) (i := y + q) (by omega) hyq
  have e2 := sLevel_neg M (a := y - x) (i := y) (by omega) hyp
  have h1 : (⟨y + q - (y - x), by omega⟩ : Fin p) = ⟨x + q, by omega⟩ := Fin.ext (by simp; omega)
  have h2 : (⟨y - (y - x), by omega⟩ : Fin p) = ⟨x, by omega⟩ := Fin.ext (by simp; omega)
  rw [e1, h1, e2, h2] at hr
  exact hr

theorem ent_mk {K : Type*} [Field K] {n : ℕ} (X : Matrix (Fin n) (Fin n) K) {x y : ℕ} (hx : x < n)
    (hy : y < n) : ent X x y = X ⟨x, hx⟩ ⟨y, hy⟩ := by
  simp [ent, hx, hy]

theorem ent_shift {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ))) (x y : ℕ) (hxy : x ≤ y)
    (hyq : y + q < p) (hns : ¬ (y % q = w % q ∧ x % q = 0)) :
    ent (constM M) (x + q) (y + q) = ent (constM M) x y := by
  rw [ent_mk _ (by omega) hyq, ent_mk _ (by omega) (by omega)]
  exact entry_shift hreg x y hxy hyq hns

/-- Iterated translation. -/
theorem ent_shift_iter {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ))) (x y : ℕ) (hxy : x ≤ y)
    (hns : ¬ (y % q = w % q ∧ x % q = 0)) :
    ∀ j : ℕ, y + j * q < p → ent (constM M) (x + j * q) (y + j * q) = ent (constM M) x y := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj' : y + j * q < p := by nlinarith
    have e1 : x + (j + 1) * q = (x + j * q) + q := by ring
    have e2 : y + (j + 1) * q = (y + j * q) + q := by ring
    rw [e1, e2, ← ih hj']
    have hyq : (y + j * q) + q < p := by rw [← e2]; exact hj
    have hns' : ¬ ((y + j * q) % q = w % q ∧ (x + j * q) % q = 0) := by
      simpa [Nat.add_mul_mod_self_right] using hns
    exact ent_shift hreg (x + j * q) (y + j * q) (by nlinarith) hyq hns'

/-- **An upper entry crossing a `q`-boundary vanishes unless simultaneous** (for one operator). -/
theorem cross_zero_single {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ))) (hqp : q ∣ p) (hq : 0 < q)
    (x y : Fin p) (hxy : (x : ℕ) < y) (hcross : (y : ℕ) % q < (y : ℕ) - x)
    (hns : ¬ ((y : ℤ) ≡ w [ZMOD q] ∧ (x : ℤ) ≡ 0 [ZMOD q])) : constM M x y = 0 := by
  have hp : 0 < p := by have := y.2; omega
  have hz := level_zero_of_cross hqp hq hp (hreg ((y : ℕ) - x) (by have := y.2; omega))
    (y : ℕ) hcross (by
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

/-- **The cut after the end of an `a`-head**: an entry in one band with `x % q ≤ a < y % q`
vanishes, by translation to the cut after `w`. -/
theorem ent_headcut {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hq : 0 < q) (hqp : q ∣ p)
    (hw : w < p) (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ)))
    (hcut : ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → constM M x y = 0)
    (x y : ℕ) (hb : x / q = y / q) (hx : x % q ≤ w % q) (hy : w % q < y % q) (hyp : y < p) :
    ent (constM M) x y = 0 := by
  obtain ⟨m, hm⟩ := hqp
  have hxd : q * (x / q) + x % q = x := Nat.div_add_mod x q
  have hyd : q * (y / q) + y % q = y := Nat.div_add_mod y q
  have hwd : q * (w / q) + w % q = w := Nat.div_add_mod w q
  have hxl : x % q < q := Nat.mod_lt _ hq
  have hyl : y % q < q := Nat.mod_lt _ hq
  have hk : w / q < m := by
    rw [Nat.div_lt_iff_lt_mul hq]; rw [hm] at hw; linarith
  have hkp : q * (w / q) + y % q < p := by
    have : q * (w / q + 1) ≤ q * m := Nat.mul_le_mul_left q hk
    have e : q * (w / q + 1) = q * (w / q) + q := by ring
    rw [hm]; omega
  have hcut0 : ent (constM M) (q * (w / q) + x % q) (q * (w / q) + y % q) = 0 := by
    rw [ent_mk _ (by omega) hkp]
    exact hcut _ _ (by simp only; omega) (by simp only; omega)
  have hns : ¬ ((q * (w / q) + y % q) % q = w % q ∧ (q * (w / q) + x % q) % q = 0) := by
    rintro ⟨h1, -⟩
    rw [Nat.mul_add_mod] at h1
    rw [Nat.mod_eq_of_lt hyl] at h1
    omega
  have hyd' : q * (x / q) + y % q = y := by rw [hb]; exact hyd
  rcases le_total (x / q) (w / q) with hle | hle
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have hqj : q * (w / q) = q * (x / q) + j * q := by rw [hj]; ring
    have h1 := ent_shift_iter hreg x y (by omega) (by
      rintro ⟨h1, -⟩
      have : y % q = w % q := h1
      omega) j (by omega)
    have e1 : x + j * q = q * (w / q) + x % q := by omega
    have e2 : y + j * q = q * (w / q) + y % q := by omega
    rw [e1, e2, hcut0] at h1
    exact h1.symm
  · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le hle
    have hqj : q * (x / q) = q * (w / q) + j * q := by rw [hj]; ring
    have e1 : (q * (w / q) + x % q) + j * q = x := by omega
    have e2 : (q * (w / q) + y % q) + j * q = y := by omega
    have h1 := ent_shift_iter hreg (q * (w / q) + x % q) (q * (w / q) + y % q) (by omega) hns j
      (by rw [e2]; exact hyp)
    rw [e1, e2] at h1
    rw [h1, hcut0]

/-- **Regular individual levels with the head cut give the gap band structure.** -/
theorem gap_of_regular {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hq : 0 < q) (hqp : q ∣ p)
    (hw : w < p) (hreg : ∀ a, a < p → RegularLevel q w M (-(a : ℤ)))
    (hcut : ∀ x y : Fin p, (x : ℕ) ≤ w → w < (y : ℕ) → constM M x y = 0) :
    GapIsolated q (w % q) (constM M) ∧ GapShift q (w % q) (constM M) := by
  constructor
  · intro x y hxy hyp hgap hne
    have hxd : q * (x / q) + x % q = x := Nat.div_add_mod x q
    have hyd : q * (y / q) + y % q = y := Nat.div_add_mod y q
    have hxl : x % q < q := Nat.mod_lt _ hq
    have hyl : y % q < q := Nat.mod_lt _ hq
    by_cases hb : x / q = y / q
    · refine ⟨hb, ?_⟩
      rw [hb] at hxd
      have hxy' : x % q ≤ y % q := by omega
      by_cases hgx : w % q < x % q
      · exact ⟨hgx, by omega⟩
      · have hgy : w % q < y % q := by
          rcases hgap with h | h
          · exact absurd h hgx
          · exact h
        exact absurd (ent_headcut hq hqp hw hreg hcut x y hb (not_lt.mp hgx) hgy hyp) hne
    · exfalso
      have hlt : x / q < y / q := by
        rcases lt_or_gt_of_ne hb with h | h
        · exact h
        · exfalso
          have h1 : q * (y / q + 1) ≤ q * (x / q) := Nat.mul_le_mul_left q h
          have e : q * (y / q + 1) = q * (y / q) + q := by ring
          omega
      have hxyl : x < y := by
        have h1 : q * (x / q + 1) ≤ q * (y / q) := Nat.mul_le_mul_left q hlt
        have e : q * (x / q + 1) = q * (x / q) + q := by ring
        omega
      have hcr : y % q < y - x := by
        have h1 : q * (x / q + 1) ≤ q * (y / q) := Nat.mul_le_mul_left q hlt
        have e : q * (x / q + 1) = q * (x / q) + q := by ring
        omega
      apply hne
      rw [ent_mk _ (by omega) hyp]
      refine cross_zero_single hreg hqp hq ⟨x, by omega⟩ ⟨y, hyp⟩ hxyl hcr ?_
      rintro ⟨h1, h2⟩
      have h1' : y % q = w % q := zmod_iff_mod.mp h1
      have h2' : x % q = 0 := by
        have := zmod_iff_mod.mp (show ((x : ℕ) : ℤ) ≡ ((0 : ℕ) : ℤ) [ZMOD q] by simpa using h2)
        simpa using this
      rcases hgap with h | h <;> omega
  · intro x y hxy hyq hb hgx
    exact ent_shift hreg x y hxy hyq (by rintro ⟨-, h⟩; omega)

end SkewRestorationClock.Domino
