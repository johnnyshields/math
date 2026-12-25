/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.Unconditional
import SkewExistenceAyb.Clocks.CapPeriod

/-!
# `lem:cap-period` on the log rows of the two words

The cycle of `lem:cap-period` tied to the words: its values are the leading derivatives of the log
rows of the comparison of `A` with the turn of `B`.  From this the opposed lag below `d` is
proved, the motion of the pitch and `eq:coarse-leading` become statements about log rows, and
`lem:maximal` and the statements of the companion paper are taken from the tree.
-/

namespace SkewExistenceAyb

open Finset SkewGluing SkewExistenceAyb.Induction SkewExistenceAyb.ClosingColumn
open PowerSeries (coeff)

/-- The log row `i` of the comparison of `A` with `T`: `[z^i] log (U_T / U_A)`. -/
noncomputable def logRow {A T : Diagram} (hA : IsConnectedSkew A) (hT : IsConnectedSkew T)
    (i : ℕ) : HField :=
  (coeff i (zlog hT) - coeff i (zlog hA)) / i

/-- Inputs agreeing through `i` give a zero log row `i`. -/
theorem logRow_eq_zero {A T : Diagram} (hA : IsConnectedSkew A) (hT : IsConnectedSkew T)
    {i : ℕ} (h : ∀ j ≤ i, uA hT j = uA hA j) : logRow hA hT i = 0 := by
  have eqn : ∀ {X : Diagram} (hX : IsConnectedSkew X),
      zlog hX * uS hX = PowerSeries.X * PowerSeries.derivative (uS hX) := by
    intro X hX
    have u0 : PowerSeries.constantCoeff (uS hX) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, uS, PowerSeries.coeff_mk, uA_zero]
      exact one_ne_zero
    rw [zlog, mul_assoc, PowerSeries.inv_mul_cancel _ u0, mul_one]
  have cu : ∀ {X : Diagram} (hX : IsConnectedSkew X) (k : ℕ), coeff k (uS hX) = uA hX k :=
    fun hX k => by rw [uS, PowerSeries.coeff_mk]
  have der : ∀ {X : Diagram} (hX : IsConnectedSkew X) (k : ℕ),
      coeff k (PowerSeries.X * PowerSeries.derivative (uS hX)) = k * uA hX k := by
    intro X hX k
    cases k with
    | zero => simp
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, cu]
      push_cast
      ring
  have agree : ∀ k ≤ i, coeff k (zlog hT) = coeff k (zlog hA) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro ki
      have e : coeff k (zlog hT * uS hT) = coeff k (zlog hA * uS hA) := by
        rw [eqn hT, eqn hA, der hT, der hA, h k ki]
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ, sum_range_succ] at e
      have rest : ∑ x ∈ range k, coeff x (zlog hT) * coeff (k - x) (uS hT)
          = ∑ x ∈ range k, coeff x (zlog hA) * coeff (k - x) (uS hA) := by
        refine sum_congr rfl fun x hx => ?_
        rw [mem_range] at hx
        rw [ih x hx (by omega), cu, cu, h (k - x) (by omega)]
      rw [rest] at e
      simpa [cu, uA_zero, Nat.sub_self] using add_left_cancel e
  rw [logRow, agree i le_rfl, sub_self, zero_div]

/-- A nonzero cycle odd about `r₀` has a nonzero value at a residue in `(0, d)`. -/
theorem exists_ne_zero_pos {K : Type*} [Field K] [CharZero K] {d : ℕ} [NeZero d] {r₀ : ℤ}
    {b : ZMod d → K} (odd : ∀ s, b (r₀ - s) = -b s) (nz : b ≠ 0) :
    ∃ i : ℕ, 0 < i ∧ i < d ∧ b i ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have off : ∀ s : ZMod d, s ≠ 0 → b s = 0 := fun s hs => by
    have := hcon s.val (Nat.pos_of_ne_zero fun c => hs ((ZMod.val_eq_zero s).1 c))
      (ZMod.val_lt s)
    rwa [ZMod.natCast_zmod_val] at this
  have half : ∀ x : K, x = -x → x = 0 := fun x hx => by
    have : (2 : K) * x = 0 := by linear_combination hx
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  have b0 : b 0 = 0 := by
    have o := odd 0
    rw [sub_zero] at o
    by_cases hr : (r₀ : ZMod d) = 0
    · exact half _ (by rwa [hr] at o)
    rw [off _ hr] at o
    exact neg_eq_zero.1 o.symm
  refine nz (funext fun s => ?_)
  by_cases hs : s = 0
  · rw [hs, b0]
    rfl
  · exact off s hs

/-- The data of `lem:cap-period` on the words, with the three remaining inputs. -/
structure CapRows {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (N d e : ℕ) (r₀ : ℤ) (b : ZMod d → HField) : Prop where
  /-- `thm:first-mark` at all smaller spans. -/
  smaller : FirstMarkBelow N
  /-- The inputs of the two words agree through `d - 1`. -/
  agree : ∀ i < d, uA hA i = uA hB i
  /-- The span holds two periods. -/
  long : 2 * d ≤ span A
  /-- The repeated cycle is not zero. -/
  nonzero : b ≠ 0
  /-- On the proper positions the derivative of the log row `i` at input `i + e` is the cycle. -/
  lead : ∀ i, 0 < i → i + e < span A →
    dh (i + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) i) = b (i : ZMod d)
  /-- The strip and period-motion identities of the companion paper on the log rows: a shift by a
  common pitch `f` of output and input preserves the raw derivative off `f` below `J f`. -/
  motion : ∀ (χ χ' : Chart) (f : ℕ), χ.IsProperLegal → χ'.IsProperLegal → χ'.ω = χ.ω →
    χ.IsChartOf A → χ'.IsChartOf B → χ.period = f → ∀ i, 0 < i → ¬ f ∣ i →
    i + e + f < span χ.D * f →
    dh (i + f + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) (i + f))
      = dh (i + e).toPNat' (logRow hA (isConnectedSkew_rotate hB) i)
  /-- `eq:coarse-leading`: at a proper divisor `f` of `d`, a derivation in the outer letters
  takes the log row `m` of the outers to a nonzero multiple of the sampled value. -/
  coarse : ∀ (χ χ' : Chart) (f : ℕ) (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal),
    χ'.ω = χ.ω → χ.IsChartOf A → χ'.IsChartOf B → χ.period = f → f ∣ d → f ≠ d →
    2 * d + f ≤ span χ.D * f → (f : ℤ) ∣ r₀ → ∀ m, 0 < m → m * f < d →
    ∃ (D : HField → HField) (α : HField), D 0 = 0 ∧ α ≠ 0 ∧
      D (logRow hχ.1 (isConnectedSkew_rotate hχ'.1) m) = α * b ((m * f : ℕ) : ZMod d)

/-- The inputs of `cap_period` from the data on the words.  The opposed lag below `d` is proved
here; `lem:maximal` and the statements of the companion paper are those of the tree. -/
theorem CapRows.inputs {A B : Diagram} {hA : IsConnectedSkew A} {hB : IsConnectedSkew B}
    {N d e : ℕ} {r₀ : ℤ} {b : ZMod d → HField} (D : CapRows hA hB N d e r₀ b)
    (cyc : CapCycle d e r₀ b) :
    CapInputs hA hB N d e r₀ b := by
  have d0 : 0 < d := lt_of_le_of_lt (Nat.zero_le _) cyc.e_lt
  have : NeZero d := ⟨d0.ne'⟩
  have long := D.long
  have elt := cyc.e_lt
  refine
    { maximal := fun h => Cited.maximal h
      smaller := D.smaller
      pitch := Cited.pitch
      faithful := Cited.faithfulComposition
      agree := D.agree
      opposed := ?_
      moves := fun χ χ' f hχ hχ' hω chA chB hf i i0 fi fit => ?_
      coarse := fun χ χ' f hχ hχ' hω chA chB hf fd fne size fr m m0 mf hm => ?_ }
  · obtain ⟨i, i0, id, hi⟩ := exists_ne_zero_pos cyc.odd D.nonzero
    by_contra hcon
    push Not at hcon
    refine hi ?_
    rw [← D.lead i i0 (by omega), logRow_eq_zero hA (isConnectedSkew_rotate hB)
      (fun j hj => hcon j (by omega)), dh_zero]
  · have Jf : span χ.D * f ≤ span A := by
      obtain ⟨sA, -⟩ := chart_numbers hχ chA hf
      have : ((span χ.D * f : ℕ) : ℤ) ≤ (span A : ℤ) := by
        push_cast at sA ⊢
        omega
      exact_mod_cast this
    have m := D.motion χ χ' f hχ hχ' hω chA chB hf i i0 fi fit
    rw [D.lead (i + f) (by omega) (by omega), D.lead i i0 (by omega), Nat.cast_add] at m
    exact m
  · obtain ⟨Dv, α, Dz, α0, eq⟩ := D.coarse χ χ' f hχ hχ' hω chA chB hf fd fne size fr m m0 mf
    by_contra hcon
    push Not at hcon
    rw [logRow_eq_zero hχ.1 (isConnectedSkew_rotate hχ'.1) (fun j hj => hcon j hj), Dz] at eq
    exact (mul_ne_zero α0 hm) eq.symm

/-- **`lem:cap-period` on the words.** -/
theorem cap_period_rows {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (co : cellSchur A = cellSchur B) {N d e : ℕ} {r₀ : ℤ} {b : ZMod d → HField}
    (hN : span A < N) (cyc : CapCycle d e r₀ b) (D : CapRows hA hB N d e r₀ b) :
    IsTranslate A B ∨ ∃ f : ℕ, d ∣ f ∧ 2 ≤ f ∧ f ≤ span A / 2 ∧ CommonTemplate f A B ∧
      LagLt hA (isConnectedSkew_rotate hB) f :=
  cap_period hA hB co hN cyc (D.inputs cyc)

/-- **At a prime period `eq:coarse-leading` is not needed**: a proper divisor of `d` is `1`,
which is not the pitch of a chart. -/
theorem coarse_of_prime {A B : Diagram} {d : ℕ} (hd : d.Prime) {r₀ : ℤ} {b : ZMod d → HField}
    (χ χ' : Chart) (f : ℕ) (hχ : χ.IsProperLegal) (hχ' : χ'.IsProperLegal)
    (_ : χ'.ω = χ.ω) (chA : χ.IsChartOf A) (_ : χ'.IsChartOf B) (hf : χ.period = f)
    (fd : f ∣ d) (fne : f ≠ d) (_ : 2 * d + f ≤ span χ.D * f) (_ : (f : ℤ) ∣ r₀) (m : ℕ)
    (_ : 0 < m) (_ : m * f < d) :
    ∃ (D : HField → HField) (α : HField), D 0 = 0 ∧ α ≠ 0 ∧
      D (logRow hχ.1 (isConnectedSkew_rotate hχ'.1) m) = α * b ((m * f : ℕ) : ZMod d) := by
  obtain ⟨-, -, f2, -⟩ := chart_numbers hχ chA hf
  rcases hd.eq_one_or_self_of_dvd f fd with h | h
  · omega
  · exact absurd h fne

end SkewExistenceAyb
