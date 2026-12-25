/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Cited.Unconditional
import SkewExistenceAyb.Cited.PortQuotient
import SkewExistenceAyb.History.CenteredRows

/-!
# `subsec:lag-row`: the maximal pitch of the centered pair

The centered pair has lag `s` in its own reading and opposed lag below `s`.  By `lem:maximal` its
largest pitch `f` is then taken in the direct reading and divides `s`, and by
`lem:port-quotient` the ratio of its inputs is a series in `z ^ f` through the true terminal.
Hence the rows before the first counted cost vanish below `f`.
-/

namespace SkewExistenceAyb.History

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb SkewExistenceAyb.Induction
  SkewExistenceAyb.Boxes
open PowerSeries (coeff constantCoeff)

/-- **The pitch and the ratio of the centered pair.** -/
theorem pitch_of_lags {M s : ℕ} {A B : Diagram} (h : IsNonrotationPair A B)
    (hM : span A ≤ M) (hF : FirstMarkBelow M)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A)
    (low : ∀ i < s, uA h.right i = uA h.left i) (ne : uA h.right s ≠ uA h.left s)
    (opposed : ∃ τ < s, uA (isConnectedSkew_rotate h.right) τ ≠ uA h.left τ) :
    ∃ (f : ℕ) (f0 : f ≠ 0), 2 ≤ f ∧ f ∣ s ∧ f ≤ span A / 2 ∧
      (∃ χ χ' : Chart, χ.IsProperLegal ∧ χ'.IsProperLegal ∧ χ'.ω = χ.ω ∧ χ.IsChartOf A ∧
        χ'.IsChartOf B ∧ χ.period = f ∧ span χ'.D = span χ.D) ∧
      ∃ S : PowerSeries HField, ∀ k ≤ span A,
        coeff k (uS h.right * (uS h.left)⁻¹) = coeff k (PowerSeries.expand f f0 S) := by
  classical
  obtain ⟨T, hT, f, mate, f2, fhalf, template, -, lag, dvd, -⟩ := Cited.maximal h hM hF hχ
  have f0 : f ≠ 0 := by omega
  -- the first difference against the turn
  have ex : ∃ τ, uA (isConnectedSkew_rotate h.right) τ ≠ uA h.left τ :=
    ⟨opposed.choose, opposed.choose_spec.2⟩
  set τ := Nat.find ex with hτ
  have τs : τ < s := lt_of_le_of_lt (Nat.find_le opposed.choose_spec.2) opposed.choose_spec.1
  have τne := Nat.find_spec ex
  have τlow : ∀ j < τ, uA (isConnectedSkew_rotate h.right) j = uA h.left j := fun j hj =>
    not_not.1 (Nat.find_min ex hj)
  have τ0 : τ ≠ 0 := fun c => τne (by rw [← hτ, c, uA_zero, uA_zero])
  -- the mate is the direct one
  have direct : T = B := by
    rcases mate with e | e
    · exact e
    exfalso
    subst e
    have fτ : f ∣ τ := dvd τ τne τlow
    have fle : f ≤ τ := Nat.le_of_dvd (Nat.pos_of_ne_zero τ0) fτ
    obtain ⟨i, i_f, d⟩ := lag
    have back : uA (isConnectedSkew_rotate hT) = uA h.right := by
      refine uA_congr _ _ (by rw [span_rotate, span_rotate]) fun k hk => ?_
      rw [span_rotate, span_rotate] at hk
      have r : span (rotate B) = span B := span_rotate
      rw [wordX_rotate (isConnectedSkew_rotate h.right) (by rw [r]; exact hk),
        wordY_rotate (isConnectedSkew_rotate h.right) (by rw [r]; exact hk), r,
        wordX_rotate h.right (Nat.sub_le _ _), wordY_rotate h.right (Nat.sub_le _ _),
        Nat.sub_sub_self hk]
      exact ⟨rfl, rfl⟩
    rw [back] at d
    exact d (low i (by omega))
  subst direct
  have fs : f ∣ s := dvd s ne low
  obtain ⟨χ, E, hχ, hχ', chA, chB, per, schur, S, -, ratio, -⟩ :=
    Cited.portQuotientTemplate h.left hT h.coequal f2 fhalf template
  exact ⟨f, f0, f2, fs, fhalf,
    ⟨χ, ⟨E, χ.ω⟩, hχ, hχ', rfl, chA, chB, per,
      (coequal_invariants hχ.1 hχ'.1 schur).1.symm⟩, S, ratio⟩

variable {F G : Diagram} {N : ℕ}

/-- **The rows before the first counted cost from the centered pair.**  `(A, B)` is the centered
pair, with lag `s` and opposed lag below `s`; `transfer` is the agreement of the two log
differences below `2 s`.  The rows `s + i`, `0 < i < min κ f`, vanish. -/
theorem first_rows_vanish_of_centered_pair (h : Coequal F G N) {R s γ κ M : ℕ} (large : 3 ≤ R)
    (γs : γ < s) (NR : N = R * s + γ) (κs : κ ≤ s)
    (low : ∀ i < s, uA h.left i = uA h.right i)
    {A B : Diagram} (P : IsNonrotationPair A B) (hM : span A ≤ M) (hF : FirstMarkBelow M)
    (hχ : ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf A) (width : 2 * s ≤ span A)
    (lowP : ∀ i < s, uA P.right i = uA P.left i) (neP : uA P.right s ≠ uA P.left s)
    (opposed : ∃ τ < s, uA (isConnectedSkew_rotate P.right) τ ≠ uA P.left τ)
    (transfer : ∀ k < 2 * s, coeff k (zlog h.right) - coeff k (zlog h.left)
      = coeff k (zlog P.right) - coeff k (zlog P.left))
    {Ψ : PowerSeries HField} (h0 : constantCoeff Ψ = 0) (h1 : coeff 1 Ψ = 1)
    {X : ℕ → ℕ → HField} (hX : ∀ a c, X a c = substXY Ψ (ent h.xM) a c)
    (grid : ∀ a c, a + c ≤ N → X a c ≠ 0 → s ∣ a ∧ s ∣ c)
    (input : X s ((R - 1) * s) ≠ 0)
    (counted : ∀ i, γ < i → i < κ → X (s + i) ((R - 1) * s) = 0) :
    ∃ f, 2 ≤ f ∧ f ∣ s ∧
      ∀ i, 0 < i → i < min κ f → coeff (i + 1) Ψ = 0 ∧ ∀ a ≤ N, X (s + i) a = 0 := by
  obtain ⟨f, f0, f2, fs, -, -, S, ratio⟩ := pitch_of_lags P hM hF hχ lowP neP opposed
  have s0 : 0 < s := by omega
  have fle : f ≤ s := Nat.le_of_dvd s0 fs
  have Rs : 3 * s ≤ R * s := Nat.mul_le_mul_right s large
  refine ⟨f, f2, fs, rows_of_physical_rows h large γs NR (min_le_left κ f) κs low h0 h1 hX grid
    input counted fun i i0 ib a aN => ?_⟩
  refine (h.row_eq_zero_iff (by omega) (by omega)).2 (sub_eq_zero.1 ?_) a aN
  rw [transfer _ (by omega), sub_eq_zero]
  exact zlog_coeff_of_ratio P.left P.right (b := s + i + 1) f0 S
    (fun k hk => ratio k (by omega)) (by omega) fun d =>
      Nat.not_dvd_of_pos_of_lt i0 (by omega) ((Nat.dvd_add_right fs).1 d)

end SkewExistenceAyb.History
