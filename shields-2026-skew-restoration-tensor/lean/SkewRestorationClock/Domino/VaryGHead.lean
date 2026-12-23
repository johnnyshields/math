/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/VaryGHead.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Domino.VaryHeadWords
import SkewRestorationClock.Domino.SmallerGrid

/-!
# Off-grid rows of period `q`: the block structure and the flag comparison

Formalizes `shields-2026-skew-restoration-clock.tex`, «Individual entries and the smaller pitch»
(`lem:smaller`): "In the neutral period each row \(0<i<g\) has zero entries on columns \(\ge g\):
translation by \(p-g\) takes such an entry across the period cut. ...  For \(r=kg+i\), \(0<i<g\),
test this row with the preceding positive local rows on those columns.  They repeat the initial rows
and vanish beyond the block. ...  Extra preceding rows in a translate can only remove an increment."

For an operator `M` with `RowPeriodic q M` (the upper row lists on the rows off the `q`-grid have
period `q`, with their missing-end zeros) and `q ∣ p`:

* `cross_zero_offgrid`: an entry in an off-grid row that crosses a multiple of `q` vanishes;
* `head_struct_offgrid`: the off-grid rows `q j + x`, `0 < x < q`, of the block starting at `q j`
  repeat the rows `x` of the initial block and vanish beyond the block;
* `head_flags_offgrid`: for `0 < ρ < q` and `i' % q = ρ`, the northeast rank flags at `i'` of the
  neutral matrix are below those at `ρ` of its initial window (row `0` removed).

No regularity at the simultaneous residue and no entry of a row on the `q`-grid is used.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Finset Matrix

variable {p q : ℕ}

/-- **A level of reach `t` vanishes at an off-grid input with `y % q < t`**, when it has period `q`
at the inputs whose output is off the `q`-grid. -/
theorem level_zero_of_cross_offgrid (hqp : q ∣ p) (hq : 0 < q) (hp : 0 < p)
    {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} {t : ℕ}
    (hper : ∀ i : ℕ, ¬ (q : ℤ) ∣ ((i : ℤ) - t) →
      sLevel M (-(t : ℤ)) (i + q) = sLevel M (-(t : ℤ)) i)
    (y : ℕ) (hy : y % q < t) (hoff : ¬ (q : ℤ) ∣ ((y : ℤ) - t)) :
    sLevel M (-(t : ℤ)) y = 0 := by
  have hqp' : q ≤ p := Nat.le_of_dvd hp hqp
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    by_cases hyq : y < q
    · rw [Nat.mod_eq_of_lt hyq] at hy
      exact sLevel_zero_of_neg M (by omega) (by omega)
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + q := ⟨y - q, by omega⟩
      have hoff' : ¬ (q : ℤ) ∣ ((y' : ℤ) - t) := by
        intro h
        apply hoff
        have e : ((y' + q : ℕ) : ℤ) - t = ((y' : ℤ) - t) + q := by push_cast; ring
        rw [e]
        exact dvd_add h dvd_rfl
      have hy' : y' % q < t := by rw [Nat.add_mod_right] at hy; exact hy
      rw [hper y' hoff']
      exact ih y' (by omega) hy' hoff'

/-- **Entries of an off-grid row repeat under translation by `q`.** -/
theorem entry_shift_offgrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hper : RowPeriodic q M)
    (x y : ℕ) (hxy : x ≤ y) (hyq : y + q < p) (hx : x % q ≠ 0) :
    constM M ⟨x + q, by omega⟩ ⟨y + q, hyq⟩ = constM M ⟨x, by omega⟩ ⟨y, by omega⟩ := by
  have hyp : y < p := by omega
  have hr := hper (y - x) (by omega) y (by
    intro h
    apply hx
    have e : ((y : ℤ) - ((y - x : ℕ) : ℤ)) = (x : ℤ) := by push_cast [Nat.cast_sub hxy]; ring
    rw [e] at h
    exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h))
  have e1 := sLevel_neg M (a := y - x) (i := y + q) (by omega) hyq
  have e2 := sLevel_neg M (a := y - x) (i := y) (by omega) hyp
  have h1 : (⟨y + q - (y - x), by omega⟩ : Fin p) = ⟨x + q, by omega⟩ := Fin.ext (by simp; omega)
  have h2 : (⟨y - (y - x), by omega⟩ : Fin p) = ⟨x, by omega⟩ := Fin.ext (by simp; omega)
  rw [e1, h1, e2, h2] at hr
  exact hr

theorem ent_shift_offgrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hper : RowPeriodic q M)
    (x y : ℕ) (hxy : x ≤ y) (hyq : y + q < p) (hx : x % q ≠ 0) :
    ent (constM M) (x + q) (y + q) = ent (constM M) x y := by
  rw [ent_mk _ (by omega) hyq, ent_mk _ (by omega) (by omega)]
  exact entry_shift_offgrid hper x y hxy hyq hx

/-- Iterated translation of an off-grid row. -/
theorem ent_shift_iter_offgrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧}
    (hper : RowPeriodic q M) (x y : ℕ) (hxy : x ≤ y) (hx : x % q ≠ 0) :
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
    have hx' : (x + j * q) % q ≠ 0 := by simpa [Nat.add_mul_mod_self_right] using hx
    exact ent_shift_offgrid hper (x + j * q) (y + j * q) (by nlinarith) hyq hx'

/-- **An upper entry of an off-grid row crossing a `q`-boundary vanishes.** -/
theorem cross_zero_offgrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hper : RowPeriodic q M)
    (hqp : q ∣ p) (hq : 0 < q) (x y : Fin p) (hxy : (x : ℕ) < y)
    (hcross : (y : ℕ) % q < (y : ℕ) - x) (hx : (x : ℕ) % q ≠ 0) : constM M x y = 0 := by
  have hp : 0 < p := by have := y.2; omega
  have hz := level_zero_of_cross_offgrid hqp hq hp (t := (y : ℕ) - x)
    (fun i hi => hper ((y : ℕ) - x) (by have := y.2; omega) i hi) (y : ℕ) hcross (by
      intro h
      apply hx
      have e : ((y : ℕ) : ℤ) - (((y : ℕ) - x : ℕ) : ℤ) = x := by
        push_cast [Nat.cast_sub hxy.le]; ring
      rw [e] at h
      exact Nat.mod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mp h))
  have hlev := sLevel_neg M (a := (y : ℕ) - x) (i := (y : ℕ)) (by omega) y.2
  have hx' : (⟨(y : ℕ) - ((y : ℕ) - x), by omega⟩ : Fin p) = x := Fin.ext (by simp; omega)
  rw [hlev, hx'] at hz
  exact hz

/-- **The off-grid rows of a block repeat the initial rows and vanish beyond the block.** -/
theorem head_struct_offgrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hq : 0 < q)
    (hqp : q ∣ p) (hper : RowPeriodic q M) (j : ℕ) (hjn : q * j + q ≤ p) :
    (∀ x y, 1 ≤ x → x ≤ y → y ≤ q - 1 →
      ent (constM M) (q * j + x) (q * j + y) = ent (constM M) x y) ∧
    (∀ x y, 1 ≤ x → x ≤ q - 1 → q * j + (q - 1) < y → y < p →
      ent (constM M) (q * j + x) y = 0) := by
  constructor
  · intro x y hx1 hxy hya
    have hx : x % q ≠ 0 := by
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    have hjq : j * q = q * j := Nat.mul_comm j q
    have := ent_shift_iter_offgrid hper x y hxy hx j (by omega)
    rw [Nat.mul_comm q j, Nat.add_comm (j * q) x, Nat.add_comm (j * q) y]
    exact this
  · intro x y hx1 hxa hy hyp
    have hge : q * j + q ≤ y := by omega
    have hxn : q * j + x < p := by omega
    rw [ent_mk _ hxn hyp]
    refine cross_zero_offgrid hper hqp hq ⟨q * j + x, hxn⟩ ⟨y, hyp⟩ (by simp only; omega) ?_ ?_
    · simp only
      have h1 := Nat.mod_add_div y q
      have h2 : q * (y / q) ≥ q * j + q := by
        have : j + 1 ≤ y / q := by
          have e : (j + 1) * q = q * j + q := by ring
          rw [Nat.le_div_iff_mul_le hq, e]; omega
        have := Nat.mul_le_mul_left q this
        rw [Nat.mul_add, Nat.mul_one] at this
        exact this
      have h3 := Nat.mod_lt y hq
      omega
    · simp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
      omega

/-- **Flags at a later block are below the flags at the initial block**, for an operator whose
off-grid upper rows have period `q`. -/
theorem head_flags_offgrid {M : Matrix (Fin p) (Fin p) LambdaField⟦X⟧} (hq : 0 < q)
    (hqp : q ∣ p) (hper : RowPeriodic q M) (ρ i' : ℕ) (hρ1 : 1 ≤ ρ) (hρq : ρ < q)
    (hρp : ρ < p) (hi' : i' < p) (hmod : i' % q = ρ) :
    (RowInPrev (zeroRow0 (constM M)) ⟨ρ, hρp⟩ → RowInPrev (constM M) ⟨i', hi'⟩) ∧
    (RowInPrev (zeroRow0 (constM M)) ⟨ρ, hρp⟩ → RowInPrev (zeroRow0 (constM M)) ⟨i', hi'⟩) ∧
    (ColInNext (constM M) ⟨i', hi'⟩ → ColInNext (zeroRow0 (constM M)) ⟨ρ, hρp⟩) ∧
    (ColInNext (zeroRow0 (constM M)) ⟨i', hi'⟩ → ColInNext (zeroRow0 (constM M)) ⟨ρ, hρp⟩) := by
  have hdm : q * (i' / q) + ρ = i' := by rw [← hmod]; exact Nat.div_add_mod i' q
  have hjn : q * (i' / q) + q ≤ p := band_end hq rfl hqp hi'
  obtain ⟨hloc, hzero⟩ := head_struct_offgrid hq hqp hper (i' / q) hjn
  have hbn : q * (i' / q) + (q - 1) < p := by omega
  have hZ0 : ∀ y, ent (zeroRow0 (constM M)) 0 y = 0 := fun y => by rw [ent_zeroRow0]; simp
  have hρa : ρ ≤ q - 1 := by omega
  have hlocN : ∀ x y, 1 ≤ x → x ≤ y → y ≤ q - 1 →
      ent (constM M) (q * (i' / q) + x) (q * (i' / q) + y) = ent (zeroRow0 (constM M)) x y := by
    intro x y h1 h2 h3
    rw [ent_zeroRow0, if_neg (by omega)]
    exact hloc x y h1 h2 h3
  have hzeroN : ∀ x y, 1 ≤ x → x ≤ q - 1 → q * (i' / q) + (q - 1) < y →
      ent (constM M) (q * (i' / q) + x) y = 0 := by
    intro x y h1 h2 h3
    by_cases hyp : y < p
    · exact hzero x y h1 h2 h3 hyp
    · simp only [ent]
      rw [dif_neg (by omega)]
  have hlocZ : ∀ x y, 1 ≤ x → x ≤ y → y ≤ q - 1 →
      ent (zeroRow0 (constM M)) (q * (i' / q) + x) (q * (i' / q) + y) =
        ent (zeroRow0 (constM M)) x y := by
    intro x y h1 h2 h3
    rw [ent_zeroRow0, ent_zeroRow0, if_neg (by omega), if_neg (by omega)]
    exact hloc x y h1 h2 h3
  have hzeroZ : ∀ x y, 1 ≤ x → x ≤ q - 1 → q * (i' / q) + (q - 1) < y →
      ent (zeroRow0 (constM M)) (q * (i' / q) + x) y = 0 := by
    intro x y h1 h2 h3
    rw [ent_zeroRow0, if_neg (by omega)]
    exact hzeroN x y h1 h2 h3
  have e : q * (i' / q) + ρ = i' := hdm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := rowN_head_up hρ1 hρa hZ0 hlocN hzeroN hbn ((rowInPrev_iff_rowN _ _).mp h)
    rw [e] at this
    exact (rowInPrev_iff_rowN _ _).mpr this
  · have := rowN_head_up hρ1 hρa hZ0 hlocZ hzeroZ hbn ((rowInPrev_iff_rowN _ _).mp h)
    rw [e] at this
    exact (rowInPrev_iff_rowN _ _).mpr this
  · have h' : ColN (constM M) i' := (colInNext_iff_colN _ _).mp h
    rw [← e] at h'
    exact (colInNext_iff_colN _ _).mpr (colN_head_up hρ1 hρa hZ0 hlocN hzeroN hbn h')
  · have h' : ColN (zeroRow0 (constM M)) i' := (colInNext_iff_colN _ _).mp h
    rw [← e] at h'
    exact (colInNext_iff_colN _ _).mpr (colN_head_up hρ1 hρa hZ0 hlocZ hzeroZ hbn h')

end SkewRestorationClock.Domino
