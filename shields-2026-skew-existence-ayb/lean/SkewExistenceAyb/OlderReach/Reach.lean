/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.History.ForceStop

/-!
# `lem:older-reach`: its statement, and the positions at a deeper stop

The conclusion of the lemma is that the older-layer terms in the remaining tests of
`prop:closing-column` and `lem:force-stop` are accounted for by the same equations.  In the column
lists these are `eq:column-sum` on `eq:column-direction`, the two end sums and the quiet-row
extension, together with the comparisons of `lem:force-stop` on the words.  The notation `(d, e)`
of `ColumnData` is `(h, η)` here.

`OlderReachStatement` is relative to two predicates which are not defined here: `Older` stands for
the hypotheses of the lemma on the two words (`eq:higher-data`, the restricted growth to `b`, the
end placements, inheritance, trivial tangent, upper comparisons, internal refinement,
`eq:active-column` and the tie or end-strip conditions), and `Comparisons` for those of
`lem:force-stop`.  It is not proved.  For an arbitrary instance of the predicates it need not hold.
-/

namespace SkewExistenceAyb.OlderReach

open SkewExistenceAyb.Slab SkewExistenceAyb.LastColumn SkewExistenceAyb.ClosingColumn
open SkewExistenceAyb.History

variable {K : Type*} [Field K] [CharZero K]

/-- **The statement of `lem:older-reach`**, relative to `Older` and `Comparisons`: for `2h ≤ c`,
given the growth rule and `eq:nested-intervals`, the older layers leave `eq:column-sum`, the two
end sums, the quiet-row extension and the comparisons of `lem:force-stop` in force. -/
def OlderReachStatement (K : Type*) [Field K]
    (Older Comparisons : (C : ColumnData) → (ℕ → ZMod C.b → K) → (ℕ → K) → Prop) : Prop :=
  ∀ (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K), 2 * C.d ≤ C.c → Older C Q w →
    SlabLists C.b C.d C.c C.e Q →
    (∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) → NestedRows C w →
    ColumnEquations C Q w ∧ Comparisons C Q w

variable {Older Comparisons : (C : ColumnData) → (ℕ → ZMod C.b → K) → (ℕ → K) → Prop}

omit [CharZero K] in
/-- **No free right gain with older layers**, from `lem:older-reach` and `lem:force-stop`. -/
theorem noFreeGain_of_older (reach : OlderReachStatement K Older Comparisons)
    (stop : ForceStopStatement K Comparisons) (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K)
    (wide : 2 * C.d ≤ C.c) (older : Older C Q w) (lists : SlabLists C.b C.d C.c C.e Q)
    (steps : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (nested : NestedRows C w) :
    NoFreeGain C.c w := by
  obtain ⟨E, cmp⟩ := reach C Q w wide older lists steps nested
  exact stop C Q w E cmp

omit [CharZero K] in
/-- **The consumer form**: a conclusion `Chart` which `prop:closing-column` draws from the column
equations and the absence of a free gain holds with older layers. -/
theorem chart_of_older (reach : OlderReachStatement K Older Comparisons)
    (stop : ForceStopStatement K Comparisons)
    {Chart : (C : ColumnData) → (ℕ → ZMod C.b → K) → (ℕ → K) → Prop}
    (closing : ∀ C Q w, Older C Q w → ColumnEquations C Q w → NoFreeGain C.c w → Chart C Q w)
    (C : ColumnData) (Q : ℕ → ZMod C.b → K) (w : ℕ → K) (wide : 2 * C.d ≤ C.c)
    (older : Older C Q w) (lists : SlabLists C.b C.d C.c C.e Q)
    (steps : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) (nested : NestedRows C w) :
    Chart C Q w := by
  obtain ⟨E, cmp⟩ := reach C Q w wide older lists steps nested
  exact closing C Q w older E (stop C Q w E cmp)

/-- The conclusion of the statement is satisfiable: it holds for the zero column, on any lists of
the growth rule, when the comparisons are empty. -/
example (C : ColumnData) {Q : ℕ → ZMod C.b → K} (lists : SlabLists C.b C.d C.c C.e Q)
    (steps : ∀ i ≤ C.k, IsSucc C.c C.e Q (C.t i) (C.t (i + 1))) :
    ColumnEquations C Q 0 ∧ True := ⟨columnEquations_zero C lists steps, trivial⟩

/-- `A_i + t_i` does not decrease along the chain of sources, and is at most `b`. -/
theorem site_add_le (C : ColumnData) {i j : ℕ} (ij : i ≤ j) (jk : j ≤ C.k) :
    C.site (C.t i) + C.t i ≤ C.site (C.t j) + C.t j ∧ C.site (C.t j) + C.t j ≤ C.b ∧
      C.rem (C.t i) ≤ C.rem (C.t j) ∧
      C.rem (C.t j) + C.t i ≤ C.rem (C.t i) + C.t j := by
  have step : ∀ x y : ℕ, x ∣ y → 0 < y →
      C.rem x ≤ C.rem y ∧ C.rem y + x ≤ C.rem x + y := by
    intro x y xy y0
    have x0 : 0 < x := Nat.pos_of_dvd_of_pos xy y0
    have e : C.rem y % x = C.rem x := Nat.mod_mod_of_dvd _ xy
    have d := Nat.mod_add_div (C.rem y) x
    rw [e] at d
    have ry : C.rem y < y := Nat.mod_lt C.c y0
    have lt : x * (C.rem y / x) < y := by omega
    obtain ⟨n, rfl⟩ := xy
    have := Nat.mul_le_mul_left x (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left lt))
    rw [Nat.mul_succ] at this
    exact ⟨by omega, by omega⟩
  have pos : 0 < C.t j := C.t_pos (by omega)
  obtain ⟨r1, r2⟩ := step _ _ (C.t_dvd ij (by omega)) pos
  have ci : C.rem (C.t i) ≤ C.c := Nat.mod_le _ _
  have cj : C.rem (C.t j) ≤ C.c := Nat.mod_le _ _
  have le : C.site (C.t j) + C.t j ≤ C.b := by
    have lt : C.site (C.t j) < C.b := lt_of_le_of_lt (Nat.sub_le _ _) C.c_lt
    have := Nat.le_of_dvd (by omega)
      (Nat.dvd_sub (C.t_dvd_b (i := j) (by omega)) (C.site_dvd (C.t j)))
    omega
  refine ⟨?_, le, r1, r2⟩
  unfold ColumnData.site
  omega

/-- **The positions at a deeper stop** `D = t_j` (the last part of the proof of
`lem:older-reach`): with `R = c mod D`, `a = n₀ + R`, a missing angle `-l`, `η < l < n₀ + i`,
`i < D - a`, and `X₀ = c + n₀ + i - l`, the outputs satisfy `c < X₀ < A_j + D ≤ A_k + t_k ≤ b`
and `0 < X₀ - A_ν < t_k` for `j ≤ ν ≤ k`, and `0 < l - η < D - R`. -/
theorem deep_stop_bounds (C : ColumnData) {j ν n₀ i l : ℕ} (jν : j ≤ ν) (νk : ν ≤ C.k)
    (el : C.e < l) (ln : l < n₀ + i) (iD : i + (n₀ + C.rem (C.t j)) < C.t j) :
    let X₀ := C.c + n₀ + i - l
    C.c < X₀ ∧ X₀ < C.site (C.t j) + C.t j ∧
      C.site (C.t j) + C.t j ≤ C.site (C.t C.k) + C.t C.k ∧ C.site (C.t C.k) + C.t C.k ≤ C.b ∧
      C.site (C.t ν) < X₀ ∧ X₀ - C.site (C.t ν) < C.t C.k ∧
      0 < l - C.e ∧ l - C.e < C.t j - C.rem (C.t j) := by
  intro X₀
  have X : X₀ = C.c + n₀ + i - l := rfl
  obtain ⟨m1, mb, -, -⟩ := site_add_le C (jν.trans νk) le_rfl
  obtain ⟨-, -, rν, rν'⟩ := site_add_le C jν νk
  have tν : C.t ν ≤ C.t C.k := by
    rcases eq_or_lt_of_le νk with h | h
    · rw [h]
    · exact (C.t_strictMono h (by omega)).le
  have cj : C.rem (C.t j) ≤ C.c := Nat.mod_le _ _
  have cν : C.rem (C.t ν) ≤ C.c := Nat.mod_le _ _
  have νt : C.rem (C.t ν) < C.t ν := Nat.mod_lt _ (C.t_pos (by omega))
  have sj : C.site (C.t j) = C.c - C.rem (C.t j) := rfl
  have sν : C.site (C.t ν) = C.c - C.rem (C.t ν) := rfl
  refine ⟨by omega, by omega, m1, mb, by omega, by omega, by omega, by omega⟩

end SkewExistenceAyb.OlderReach
