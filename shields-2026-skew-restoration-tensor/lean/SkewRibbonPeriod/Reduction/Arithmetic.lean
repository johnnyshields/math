-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/Arithmetic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/Arithmetic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/Arithmetic.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.ChartScore
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Arithmetic of the reduction of the original comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Reduction of the original comparison"
(`sec:reduction`; `prop:aligned-reconstruction`, `cor:integer-exit`, `prop:line-entry`,
`lem:regroup`, `cor:nonline-outer-exit`, `prop:coprime-exit`, `thm:reduction`, `eq:hard-domain`).

The span law and score comparison of the divisible exit, the divisibility consequences of the
row-layer comparison in the line-entry and coprime exits, the period and weight bookkeeping of the
regrouping, the span bound of the aligned reference, the mark exhaustion of the ordered table, and
the passage from the surviving gcd data to `eq:hard-domain`.  The diagram-theoretic content of each
step (actual charts, transport, gluing) is not formalized here.

Sorry-free.

**Differs from the paper's route.**  Each numerical step is proved from its displayed equalities
alone, with the row-layer and gap relations taken as hypotheses on integers.
-/

namespace SkewRibbonPeriod

/-! ### Aligned reconstruction and the divisible exit -/

/-- Span of the aligned reference: the composition `J₀ ∘ U` has outer span `k + b`, inner period
`q` and width `u`, so its span is the period-`p` inner span `p + w` (`eq:aligned-reference`). -/
theorem aligned_reference_span {p q k b u w : ℕ} (hp : p = k * q) (hw : w = b * q + u) :
    composedSpan q (k + b) u = innerSpan p w := by
  subst hp hw
  unfold composedSpan innerSpan
  ring

/-- The aligned reference has at least two outer diagonals. -/
theorem aligned_reference_outer_ge {k b : ℕ} (hk : 2 ≤ k) : 2 ≤ k + b := by omega

/-- Counting diagonals at divisible periods: `pM + w = qJ + u` with `p = kq`, `w = bq + u`
forces `J = kM + b`. -/
theorem aligned_outer_count {p q k b u w M J : ℕ} (hq : 0 < q) (hp : p = k * q)
    (hw : w = b * q + u) (hN : p * M + w = q * J + u) : J = k * M + b := by
  subst hp hw
  have h : q * (k * M + b) = q * J := by nlinarith
  exact (Nat.eq_of_mul_eq_mul_left hq h).symm

/-- Final numerical step of `cor:integer-exit`: the period-`q` chart on `F` has score `(u, q + u)`,
strictly below the source score `(bq + u, p + bq + u)`. -/
theorem integer_exit_score_lt {p q k b u w : ℕ} (hq : 0 < q) (hk : 2 ≤ k) (hp : p = k * q)
    (hw : w = b * q + u) : score q u < score p w := by
  rw [score_lt_iff]
  subst hp hw
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · right
    refine ⟨by simp, ?_⟩
    nlinarith
  · left
    nlinarith

/-! ### Row-layer comparisons -/

/-- Row-layer comparison at a common gcd in `prop:line-entry`(iii): with `P = A g`, `Q = B g`,
`gcd(A, B) = 1`, the relations `v = Q h + t` and `P r + v = Q s + t` give `B ∣ r`. -/
theorem row_length_dvd {A B g r h s t v : ℕ} (hg : 0 < g) (hAB : Nat.Coprime A B)
    (hv : v = B * g * h + t) (hr : A * g * r + v = B * g * s + t) : B ∣ r := by
  have h1 : A * g * r = B * g * s - B * g * h := by omega
  have h2 : A * r = B * (s - h) := by
    have : g * (A * r) = g * (B * (s - h)) := by
      rw [Nat.mul_sub]
      have e1 : g * (A * r) = A * g * r := by ring
      have e2 : g * (B * s) = B * g * s := by ring
      have e3 : g * (B * h) = B * g * h := by ring
      rw [Nat.mul_sub, e1, e2, e3]
      exact h1
    exact Nat.eq_of_mul_eq_mul_left hg this
  have : B ∣ A * r := ⟨s - h, h2⟩
  exact (Nat.Coprime.dvd_of_dvd_mul_left hAB.symm this)

/-- Column comparison in `prop:line-entry`: `v = Q h + t` and `P + v = Q s + t` force `Q ∣ P`. -/
theorem col_period_dvd {P Q h s t v : ℕ} (hv : v = Q * h + t) (hr : P + v = Q * s + t) :
    Q ∣ P := ⟨s - h, by rw [Nat.mul_sub]; omega⟩

/-- With ratio `A / B`, `gcd (A, B) = 1`, `B ≥ 2`, the divisibility `Q ∣ P` is impossible. -/
theorem col_period_not_dvd {A B g : ℕ} (hg : 0 < g) (hAB : Nat.Coprime A B) (hB : 2 ≤ B) :
    ¬ B * g ∣ A * g := by
  intro h
  have h1 : B ∣ A := (Nat.mul_dvd_mul_iff_right hg).1 h
  have : B ∣ Nat.gcd A B := Nat.dvd_gcd h1 dvd_rfl
  rw [hAB] at this
  have := Nat.le_of_dvd one_pos this
  omega

/-- Coprime exit, row comparison: `w = q h + u` and `p r + w = q s + u` with `gcd (p, q) = 1`
force `q ∣ r`. -/
theorem coprime_row_dvd {p q r h s u w : ℕ} (hpq : Nat.Coprime p q)
    (hw : w = q * h + u) (hr : p * r + w = q * s + u) : q ∣ r := by
  have h2 : p * r = q * (s - h) := by rw [Nat.mul_sub]; omega
  have : q ∣ p * r := ⟨s - h, h2⟩
  exact Nat.Coprime.dvd_of_dvd_mul_left hpq.symm this

/-! ### Regrouping and the nonline outer exit -/

/-- Period of the regrouped chart: `B p = A q` when `p = A g` and `q = B g`
(`lem:regroup`, `cor:nonline-outer-exit`). -/
theorem regroup_period {A B g p q : ℕ} (hp : p = A * g) (hq : q = B * g) : B * p = A * q := by
  subst hp hq
  ring

/-- Weight of the regrouped outer: `M = B |D₁|` for a divisible factorization of the outer. -/
theorem regroup_weight {B M D₁ : ℕ} (h : M = D₁ * B) : M = B * D₁ := by
  rw [h]; ring

/-- Span bound of the aligned reference in `cor:nonline-outer-exit`: for `Bp = Aq`, `A > B ≥ 2`,
the reference outer span `A + ⌊w/q⌋` is at least `A ≥ 3`. -/
theorem nonline_exit_span_ge {A B q w : ℕ} (hAB : B < A) (hB : 2 ≤ B) :
    3 ≤ A ∧ A ≤ A + w / q := ⟨by omega, Nat.le_add_right _ _⟩

/-- The floor of the width over the period is the aligned excess `b` when `w = b q + u`, `u < q`. -/
theorem width_div_period {q b u w : ℕ} (hw : w = b * q + u) (hu : u < q) : w / q = b := by
  subst hw
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < q), Nat.div_eq_of_lt hu]
  simp

/-! ### The ordered table and the hard domain -/

/-- Kind of an original mark. -/
inductive MarkKind
  | empty
  | coincident
  | distinct
  deriving DecidableEq

/-- The mark stages of `tab:reduction` are exhaustive and ordered: two empty; exactly one empty;
two coincident; exactly one coincident (both positive); both distinct. -/
theorem marks_exhaust (a b : MarkKind) :
    (a = .empty ∧ b = .empty) ∨ (¬ (a = .empty ∧ b = .empty) ∧ (a = .empty ∨ b = .empty)) ∨
    (a = .coincident ∧ b = .coincident) ∨
    (a ≠ .empty ∧ b ≠ .empty ∧ ¬ (a = .coincident ∧ b = .coincident) ∧
      (a = .coincident ∨ b = .coincident)) ∨
    (a = .distinct ∧ b = .distinct) := by
  cases a <;> cases b <;> simp

/-- After the divisible and coprime exits, the gcd data of `eq:hard-domain`: `p = A g`, `q = B g`,
`A > B ≥ 2`, `gcd (A, B) = 1`; and if `g ∤ N`, then `N = L g + c` with `0 < c < g`. -/
theorem hard_domain_of_gcd {p q N : ℕ} (hq : 0 < q) (hpq : q < p) (hdvd : ¬ q ∣ p)
    (hN : ¬ Nat.gcd p q ∣ N) :
    ∃ A B g L c : ℕ, p = A * g ∧ q = B * g ∧ B < A ∧ 2 ≤ B ∧ Nat.Coprime A B ∧
      N = L * g + c ∧ 0 < c ∧ c < g := by
  set g := Nat.gcd p q with hgdef
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  obtain ⟨A, hA⟩ := Nat.gcd_dvd_left p q
  obtain ⟨B, hB⟩ := Nat.gcd_dvd_right p q
  rw [← hgdef] at hA hB
  have hcopg := Nat.coprime_div_gcd_div_gcd (m := p) (n := q) hg
  rw [← hgdef] at hcopg
  clear_value g
  have hcopAB : Nat.Coprime A B := by
    have hA' : p / g = A := by rw [hA]; exact Nat.mul_div_cancel_left _ hg
    have hB' : q / g = B := by rw [hB]; exact Nat.mul_div_cancel_left _ hg
    rwa [hA', hB'] at hcopg
  have hBA : B < A := by
    by_contra h
    push Not at h
    have : g * A ≤ g * B := Nat.mul_le_mul_left _ h
    omega
  have hB2 : 2 ≤ B := by
    by_contra h
    have hB0 : B ≠ 0 := by rintro rfl; simp at hB; omega
    have hB1 : B = 1 := by omega
    subst hB1
    exact hdvd ⟨A, by rw [hA, hB]; ring⟩
  refine ⟨A, B, g, N / g, N % g, by rw [hA]; ring, by rw [hB]; ring, hBA, hB2, hcopAB, ?_, ?_, ?_⟩
  · have := Nat.div_add_mod N g
    linarith
  · exact Nat.pos_of_ne_zero fun h => hN (Nat.dvd_of_mod_eq_zero h)
  · exact Nat.mod_lt _ hg

end SkewRibbonPeriod
