/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.CyclicSeparation
import SkewExistenceAyb.Algebra.Age

/-!
# An initial period equal to the carrier divisor

`shields-2026-skew-existence-ayb.tex`, `subsec:unreduced-first` (`d = p`, `H < p`).

* `carrier_completion_zero`: the cyclic completion of a carrier grade `r > H` vanishes, by
  `lem:cyclic-separation` and the lag zeros.
* `singular_ages_top`, `singular_ages_full`: the singular step at `Q = p` and at `Q > p`, from
  the age equation `eq:full-ages`.

The production of the completion, of its cyclic identity and of the age equation from the board
is not formalized here.
-/

namespace SkewExistenceAyb.OneShort

open Finset Function

variable {K : Type*} [Field K] [CharZero K]

/-- **The cyclic completion vanishes** (`subsec:unreduced-first`).  On the cycle of length `p`
let the completion `A` be odd about `t`, the leading list `B` odd about `H` with least period
`p`, and the cyclic identity hold.  If `0 < H < t` and `A` vanishes at the positions
`1, …, t - 1`, then `A = 0`. -/
theorem carrier_completion_zero {p H t : ℕ} [NeZero p] (H0 : 0 < H) (Ht : H < t)
    (A B : ZMod p → K) (hA : ∀ x, A (t - x) = -A x) (hB : ∀ x, B (H - x) = -B x)
    (hcyc : ∀ i j k, i + j + k = (t : ZMod p) + H →
      A i * (B j + B k) + A j * (B k + B i) + A k * (B i + B j) = 0)
    (least : ∀ s, Periodic B s → s = 0)
    (lag : ∀ i : ℕ, 0 < i → i < t → A i = 0) : A = 0 := by
  by_contra A0
  obtain ⟨h, h1, -, hd, hq, per, -⟩ := cyclic_separation A B t H hA hB A0 hcyc least
  have hH : h ∣ H := by
    obtain ⟨c, hc⟩ := hq
    have := congrArg (ZMod.castHom hd (ZMod h)) hc
    rw [map_mul, map_natCast, map_natCast, ZMod.natCast_self, zero_mul] at this
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  have hle : h ≤ H := Nat.le_of_dvd H0 hH
  have periodic : Periodic A (h : ZMod p) := (per _).2 dvd_rfl
  refine A0 (funext fun x => ?_)
  -- a representative of `x` in `1, …, h`
  set r := (x.val + (h - 1)) % h + 1 with hr
  set c := (x.val + (h - 1)) / h with hc
  have hmod := Nat.div_add_mod (x.val + (h - 1)) h
  rw [← hc] at hmod
  have rle : r ≤ h := Nat.mod_lt _ (by omega)
  have e : x.val + h = r + h * c := by omega
  have cast : x + (h : ZMod p) = (r : ZMod p) + c * (h : ZMod p) := by
    have := congrArg (fun a : ℕ => (a : ZMod p)) e
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_rightInverse x] at this
    rw [this, mul_comm]
  have := periodic x
  rw [cast, periodic.nat_mul c r] at this
  rw [← this, Pi.zero_apply]
  exact lag r (by omega) (by omega)

/-- The hypotheses of `carrier_completion_zero` hold with a nonzero leading list. -/
theorem carrier_completion_zero_witness :
    ∃ B : ZMod 3 → ℚ, B ≠ 0 ∧ (∀ x, B ((1 : ℕ) - x) = -B x) ∧
      (∀ s, Periodic B s → s = 0) := by
  refine ⟨fun i => if i = 0 then 1 else if i = 1 then -1 else 0, fun c => ?_, fun x => ?_,
    fun s hs => ?_⟩
  · have := congrFun c 0
    simp at this
  · fin_cases x <;> simp +decide
  · have := hs 0
    fin_cases s
    · rfl
    · exact absurd this (by simp +decide)
    · exact absurd this (by simp +decide)

/-- **The singular step at `Q = p`** (`subsec:unreduced-first`): the last age is omitted as an
argument, the leading age `1` is active, and `W` vanishes below `M`. -/
theorem singular_ages_top {M : ℕ} (hM : 3 ≤ M) {A W : ℕ → K} (hA0 : A 0 = 0) (hW0 : W 0 = 0)
    (hskew : ∀ i, 0 < i → i < M → A (M - i) = -A i) (hA1 : A 1 ≠ 0)
    (heq : ∀ i j, i + 2 ≤ M → j + 2 ≤ M → i + j < M →
      (A i + A j) * W (i + j) = A i * W j + A j * W i) :
    ∀ i, i < M → W i = 0 :=
  age_eq_zero_of_skew hM hA0 hW0 hskew hA1 heq

omit [CharZero K] in
/-- **The singular step at `Q > p`**: the whole age interval is available. -/
theorem singular_ages_full {M : ℕ} (hM : 3 ≤ M) {A W : ℕ → K} (hA0 : A 0 = 0) (hW0 : W 0 = 0)
    (hsymm : ∀ i, 0 < i → i < M → A i ≠ 0 → A (M - i) ≠ 0)
    (hgen : AddSubgroup.closure {z : ZMod M | ∃ i, i < M ∧ A i ≠ 0 ∧ (i : ZMod M) = z} = ⊤)
    (heq : ∀ i j, i + j < M → (A i + A j) * W (i + j) = A i * W j + A j * W i) :
    ∀ i, i < M → W i = 0 :=
  age_eq_zero hM hA0 hW0 hsymm hgen heq

end SkewExistenceAyb.OneShort
