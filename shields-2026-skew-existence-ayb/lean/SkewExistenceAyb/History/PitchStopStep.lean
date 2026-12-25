/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Clocks.CenterAux
import SkewExistenceAyb.History.PitchMotion

/-!
# `subsec:lag-row`: `d ∣ f` and the stop at a divisor of the pitch

At outputs below `s + f` the outer term of the opposed log is neutral, so the log rows move by `f`
at every output below `s`, on the pitch included.  The leading cycle of `[Y]`, of least period `d`,
then translates by `f` at the classes `0 < x < d`, so `d ∣ f`, and the restricted growth from `d`
stops at a divisor of `f`.
-/

namespace SkewExistenceAyb.History

open Finset SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes SkewExistenceAyb.Clocks
open PowerSeries (coeff constantCoeff)

variable {F G : Diagram} {N : ℕ}

/-- **The log rows move at every output below `s`.**  `neutral` says that below `s + f` the
opposed log rows of the pair are those of the comparison with equal outers. -/
theorem move_of_neutral {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {χ : Chart} {f s : ℕ} (hχ : χ.IsProperLegal) (chA : χ.IsChartOf A) (hf : χ.period = f)
    (reach : s + f ≤ span χ.D * f)
    (neutral : ∀ i < s + f, logRow hA (isConnectedSkew_rotate hB) i
      = logRow (hχ.2.2.2.isConnectedSkew_compose hχ.1)
          ((MarkedInner.isLegal_rotate hχ.2.2.2).isConnectedSkew_compose hχ.1) i)
    {x : ℕ} (x0 : 0 < x) (xs : x < s) (j j' : ℕ+) (jj : (j' : ℕ) = j + f) :
    dh j' (logRow hA (isConnectedSkew_rotate hB) (x + f))
      = dh j (logRow hA (isConnectedSkew_rotate hB) x) := by
  obtain ⟨-, -, f2, -⟩ := chart_numbers hχ chA hf
  rw [neutral x (by omega), neutral (x + f) (by omega)]
  have e := CenterAux.diag_row hχ.2.2.2 hf f2 hχ.2.2.1 hχ.1 x0 1 (by rw [one_mul]; omega) j j'
    (by rw [one_mul]; exact jj)
  simpa only [one_mul] using e

/-- **`d ∣ f` and the stop.**  `Yc` is the completed cycle of `[Y]` of period `s`; its grade `0`
is the leading cycle, of least period `d ∣ s`; grades below `f` are stable at the step `f`.
`translate` is the translation of the leading entries at `0 < x < d`.  Then `d ∣ f`, and the
restricted growth from `d` stops at a step `b` with `d ∣ b ∣ f`. -/
theorem stop_of_translation {Y : ℕ → ℕ → HField} {Yc : ℕ → ℤ → HField} {s n e d f : ℕ}
    (d0 : 0 < d) (ds : d ∣ s) (s0 : 0 < s) (fs : f ∣ s)
    (periodic : ∀ v x, Yc v (x + s) = Yc v x)
    (leadPeriod : ∀ x, Yc 0 (x + d) = Yc 0 x)
    (least : ∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → d ∣ u)
    (agree : ∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
      Yc v x = Y x (n + v - x))
    (stable : Stable Yc n f)
    (translate : ∀ x : ℕ, 0 < x → x < d → Y (x + f) (n - x - f) = Y x (n - x)) :
    d ∣ f ∧ ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Yc n b ∧
      ∀ q, 0 < q → d ∣ q → Closed Yc n q → b ∣ q := by
  have f0 : 0 < f := Nat.pos_of_dvd_of_pos fs s0
  have : NeZero d := ⟨by omega⟩
  have dle : d ≤ s := Nat.le_of_dvd s0 ds
  have per : Function.Periodic (Yc 0) (d : ℤ) := leadPeriod
  have cast : ∀ (x : ZMod d) (y : ℤ), (y : ZMod d) = x → Yc 0 (x.val : ℕ) = Yc 0 y := by
    intro x y xy
    have : (d : ℤ) ∣ y - (x.val : ℕ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [xy, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨k, hk⟩ := this
    have e : y = ((x.val : ℕ) : ℤ) + k * d := by linear_combination hk
    rw [e]
    exact (per.int_mul k _).symm
  have df : d ∣ f := by
    refine dvd_pitch_of_leading (fun x : ZMod d => Yc 0 (x.val : ℕ)) (fun u hu => ?_)
      fun x x0 => ?_
    · refine least u fun y => ?_
      have := hu (y : ZMod d)
      dsimp only at this
      rwa [cast _ (y + u) (by push_cast; rfl), cast _ y rfl] at this
    · have xd : x.val < d := ZMod.val_lt x
      have xp : 0 < x.val := Nat.pos_of_ne_zero fun c => x0 ((ZMod.val_eq_zero x).1 c)
      have shift : Yc 0 ((x + f).val : ℕ) = Yc 0 ((x.val + f : ℕ) : ℤ) :=
        cast _ _ (by rw [Int.cast_natCast, Nat.cast_add, ZMod.natCast_zmod_val])
      change Yc 0 ((x + f).val : ℕ) = Yc 0 (x.val : ℕ)
      have fle : f ≤ s := Nat.le_of_dvd s0 fs
      rw [shift, agree 0 f0 (x.val + f) (by omega) (by omega),
        agree 0 f0 x.val (by omega) (by omega), Nat.add_zero, ← Nat.sub_sub]
      exact translate x.val xp xd
  exact ⟨df, stopped_step_dvd_pitch d0 s0 ds periodic f0 df stable⟩

/-- **`subsec:lag-row`, the branch `f ≤ κ`, to the stop.**  With the pair's charts, the transfer
of the opposed log rows and the neutrality of its outer term, the leading cycle of least period
`d` has `d ∣ f`, and the restricted growth stops at a divisor of `f`. -/
theorem pitch_stop (h : Coequal F G N) {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) {χ χ' : Chart} {f : ℕ} (hχ : χ.IsProperLegal)
    (hχ' : χ'.IsProperLegal) (hω : χ'.ω = χ.ω) (chA : χ.IsChartOf A) (chB : χ'.IsChartOf B)
    (hf : χ.period = f) (spanD : span χ'.D = span χ.D) {s n e d : ℕ} (d0 : 0 < d) (ds : d ∣ s)
    (s0 : 0 < s) (fs : f ∣ s) (NR : N = n + e) (large : 3 * s ≤ n)
    (reach : s + 2 * f ≤ span χ.D * f)
    (transfer : ∀ i < s + 2 * f, logRow h.left (isConnectedSkew_rotate h.right) i
      = logRow hA (isConnectedSkew_rotate hB) i)
    (neutral : ∀ i < s + f, logRow hA (isConnectedSkew_rotate hB) i
      = logRow (hχ.2.2.2.isConnectedSkew_compose hχ.1)
          ((MarkedInner.isLegal_rotate hχ.2.2.2).isConnectedSkew_compose hχ.1) i)
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    (flat : ∀ t, 2 ≤ t → t ≤ f → coeff t Ψ = 0)
    (below : ∀ i b, i + b < n → ent h.turn.xM i b = 0)
    {Y : ℕ → ℕ → HField} (hY : ∀ i b, Y i b = substXY Ψ (ent h.turn.xM) i b)
    {Yc : ℕ → ℤ → HField} (periodic : ∀ v x, Yc v (x + s) = Yc v x)
    (skew : ∀ v x, Yc v ((n : ℤ) + v - x) = -Yc v x)
    (agree : ∀ v < f, ∀ x : ℕ, 1 + (v - e) ≤ x → x < 1 + (v - e) + s + f →
      Yc v x = Y x (n + v - x))
    (leadPeriod : ∀ x, Yc 0 (x + d) = Yc 0 x)
    (least : ∀ u : ℕ, (∀ x, Yc 0 (x + u) = Yc 0 x) → d ∣ u) :
    d ∣ f ∧ ∃ b, 0 < b ∧ d ∣ b ∧ b ∣ f ∧ Stable Yc n b ∧
      ∀ q, 0 < q → d ∣ q → Closed Yc n q → b ∣ q := by
  have f0 : 0 < f := Nat.pos_of_dvd_of_pos fs s0
  have fle : f ≤ s := Nat.le_of_dvd s0 fs
  have dle : d ≤ s := Nat.le_of_dvd s0 ds
  have stable : Stable Yc n f :=
    stable_of_translation large s0 fs periodic skew agree fun v vf x x0 xf vx xs =>
      pitch_translation h hA hB hχ hχ' hω chA chB hf spanD NR large fle reach transfer h0 h1 flat
        below hY vf x0 xf vx xs
  refine stop_of_translation d0 ds s0 fs periodic leadPeriod least agree stable
    fun x x0 xd => ?_
  have := translation_of_move h (f := f) (x := x) (v := 0) NR h0 h1 flat below hY f0 x0
    (by omega) (by omega) fun j j' jj => by
      rw [transfer x (by omega), transfer (x + f) (by omega)]
      exact move_of_neutral hA hB hχ chA hf (by omega) neutral x0 (by omega) j j' jj
  simpa only [Nat.add_zero] using this

end SkewExistenceAyb.History
