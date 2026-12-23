/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinFreeForm.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersFree
import SkewRestorationClock.Windows.BordersWinAssemble
import SkewRestorationClock.Grid.PrefixKernel

/-!
# The end inputs below `p` are free of the top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): the inputs below `p` are built from the letters `h_k`, `k < p`,
while `f` involves `h_s` with `s ≥ p`, so congruences modulo `f` below `p` are identities.

* `unitU_free_cut`: for a profile `Q` and a position `t ≤ span Q + 1` at which the proper flags
  balance, the coefficients of `U_Q` below `t` are quotients of polynomials in `h_k`, `k < t`
  (`borderU_free`, with the prefix minor nonzero by `Grid.bd_below_ne_zero`).
* `unitU_free_full`: the cut at `span Q`, always balanced: a child board of span `s` has inputs
  built from `h_k`, `k < s`.
* `Setting.freeFormC_of_cuts`: `FreeFormC`, from `p ≤ s`, `p ≤ span P₂` and the balance of the
  proper flags of the mate and of its half-turn at `p`.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

section Profile

variable {n : ℕ}

theorem bd_profile_ne_zero (P : Profile n) : bd toep (profRows P) (profCols P) ≠ 0 := by
  rw [bd_profile_proper]
  exact det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono Fin.strictMono_succ)
    (P.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) (fun i => P.zeta_le_xi_succ i)

theorem mem_posSet_row (Q : Profile n) (ρ : ℕ) :
    ρ ∈ posSet (Finset.univ.image (Prof.properRow Q)) ↔ ρ ∈ profRows Q := by
  rw [mem_profRows_iff]
  unfold posSet
  simp only [Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, j, hj⟩
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨j, hj⟩
    refine ⟨by rw [← hj]; exact (Prof.properRow Q j).2, j, Fin.ext hj⟩

theorem mem_posSet_col (Q : Profile n) (ρ : ℕ) :
    ρ ∈ posSet (Finset.univ.image (Prof.properCol Q)) ↔ ρ ∈ profCols Q := by
  rw [mem_profCols_iff]
  unfold posSet
  simp only [Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, j, hj⟩
    exact ⟨j, by rw [hj]⟩
  · rintro ⟨j, hj⟩
    refine ⟨by rw [← hj]; exact (Prof.properCol Q j).2, j, Fin.ext hj⟩

/-- **The coefficients of `U_Q` below a balanced position `t` are free of the letters `h_k`,
`k ≥ t`.** -/
theorem unitU_free_cut (Q : Profile n) {t : ℕ} (ht : t ≤ Prof.span Q + 1)
    (hbal : Bal (profRows Q) (profCols Q) t) {j : ℕ} (hj : j < t) :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ x ∈ a.vars, (x : ℕ) < t) ∧ (∀ x ∈ b.vars, (x : ℕ) < t) ∧
      coeff j (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) *
          algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a := by
  have hL := Prof.isPaddedInverse_properPaddedInverse Q
  have hcard : (below (profRows Q) t).card = (below (profCols Q) t).card := hbal
  have hne : bd toep (below (profRows Q) t) (below (profCols Q) t) ≠ 0 :=
    Grid.bd_below_ne_zero (by rw [profRows_card, profCols_card]) hbal (bd_profile_ne_zero Q)
  obtain ⟨a, b, hb, ha, hb', h⟩ := borderU_free hL (Prof.properPadded_zero_notMem Q) ht
    (below (profRows Q) t) (below (profCols Q) t)
    (fun ρ => by rw [mem_posSet_row]; simp [below, and_comm]) 
    (fun c => by rw [mem_posSet_col]; simp [below, and_comm]) hcard hne hj
  refine ⟨a, b, hb, ha, hb', ?_⟩
  rw [← h, borderU_eq_unitU]
  rfl

theorem bal_span (Q : Profile n) : Bal (profRows Q) (profCols Q) (Prof.span Q) := by
  unfold Bal below
  rw [Finset.filter_true_of_mem (fun x hx => rows_lt_span Q hx),
    Finset.filter_true_of_mem (fun x hx => cols_lt_span Q hx), profRows_card, profCols_card]

/-- **A whole board has inputs built from the letters below its span.** -/
theorem unitU_free_full (Q : Profile n) {j : ℕ} (hj : j < Prof.span Q) :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ x ∈ a.vars, (x : ℕ) < Prof.span Q) ∧
      (∀ x ∈ b.vars, (x : ℕ) < Prof.span Q) ∧
      coeff j (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) *
          algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a :=
  unitU_free_cut Q (by omega) (bal_span Q) hj

end Profile

theorem free_diff {x y : LambdaField} {t : ℕ}
    (hx : ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < t) ∧ (∀ v ∈ b.vars, (v : ℕ) < t) ∧
      x * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a)
    (hy : ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < t) ∧ (∀ v ∈ b.vars, (v : ℕ) < t) ∧
      y * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a) :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < t) ∧ (∀ v ∈ b.vars, (v : ℕ) < t) ∧
      (x - y) * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a := by
  obtain ⟨a1, b1, hb1, ha1, hb1', h1⟩ := hx
  obtain ⟨a2, b2, hb2, ha2, hb2', h2⟩ := hy
  refine ⟨a1 * b2 - a2 * b1, b1 * b2, mul_ne_zero hb1 hb2, ?_, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_union.1 (MvPolynomial.vars_sub_subset _ hv) with h | h <;>
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ h) with h' | h' <;>
    first | exact ha1 v h' | exact hb2' v h' | exact ha2 v h' | exact hb1' v h'
  · intro v hv
    rcases Finset.mem_union.1 (MvPolynomial.vars_mul _ _ hv) with h' | h' <;>
    first | exact hb1' v h' | exact hb2' v h'
  · rw [map_mul, map_sub, map_mul, map_mul, ← h1, ← h2]
    ring

theorem free_diff_self {x : LambdaField} {t : ℕ} :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < t) ∧ (∀ v ∈ b.vars, (v : ℕ) < t) ∧
      (x - x) * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a :=
  ⟨0, 1, one_ne_zero, by simp, by simp, by simp⟩

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

theorem fwd_free (hps : p ≤ s) (hpP : p ≤ Prof.span P₂) (hcutF : Bal (profRows P₂) (profCols P₂) p)
    {k : ℕ} (hk : k ≤ S.O₂.r) {m : ℕ} (hm : m < p) :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < s) ∧ (∀ v ∈ b.vars, (v : ℕ) < s) ∧
      coeff m (S.fwd k) * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_cut P₂ (t := p) (by omega) hcutF hm
    refine ⟨a, b, hb, fun v hv => lt_of_lt_of_le (ha v hv) hps,
      fun v hv => lt_of_lt_of_le (hb' v hv) hps, ?_⟩
    rw [S.coeff_fwd_parent hm]; exact h
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < S.O₂.r := by omega
    have hsp : Prof.span (compProfile (S.O₂.flags.comp i hi)) = s := by
      rw [span_compProfile]
      have := S.O₂.e_eq i hi
      omega
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_full (compProfile (S.O₂.flags.comp i hi))
      (j := m) (by omega)
    rw [hsp] at ha hb'
    refine ⟨a, b, hb, ha, hb', ?_⟩
    rw [S.coeff_fwd_child hi hm]; exact h

theorem turn_free (hps : p ≤ s) (hpP : p ≤ Prof.span P₂)
    (hcutT : Bal (profRows P₂.rotate) (profCols P₂.rotate) p)
    {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ S.O₂.r + 1) {m : ℕ} (hm : m < p) :
    ∃ a b : Lambda, b ≠ 0 ∧ (∀ v ∈ a.vars, (v : ℕ) < s) ∧ (∀ v ∈ b.vars, (v : ℕ) < s) ∧
      coeff m (S.turn k) * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a := by
  have hrot : Prof.span P₂.rotate = Prof.span P₂ := Domino.span_rotate_eq P₂
  by_cases hkr : k = S.O₂.r + 1
  · subst hkr
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_cut P₂.rotate (t := p) (by omega) hcutT hm
    refine ⟨a, b, hb, fun v hv => lt_of_lt_of_le (ha v hv) hps,
      fun v hv => lt_of_lt_of_le (hb' v hv) hps, ?_⟩
    rw [S.coeff_turn_parent hm]; exact h
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < S.O₂.r := by omega
    have hsp : Prof.span (compProfile (S.O₂.flags.comp i hi)).rotate = s := by
      rw [Domino.span_rotate_eq, span_compProfile]
      have := S.O₂.e_eq i hi
      omega
    obtain ⟨a, b, hb, ha, hb', h⟩ := unitU_free_full (compProfile (S.O₂.flags.comp i hi)).rotate
      (j := m) (by omega)
    rw [hsp] at ha hb'
    refine ⟨a, b, hb, ha, hb', ?_⟩
    rw [S.coeff_turn_child hi hm]; exact h

/-- **`FreeFormC`**: the differences of the end inputs below `p` have a numerator free of `h_s`,
given `p ≤ s`, `p ≤ span P₂` and the balance of the proper flags of the mate and of its half-turn
at `p`. -/
theorem freeFormC_of_cuts (hps : p ≤ s) (hpP : p ≤ Prof.span P₂)
    (hcutF : Bal (profRows P₂) (profCols P₂) p)
    (hcutT : Bal (profRows P₂.rotate) (profCols P₂.rotate) p) : S.FreeFormC := by
  have hs' : ∀ a : Lambda, (∀ v ∈ a.vars, (v : ℕ) < s) → s.toPNat' ∉ a.vars := fun a ha hv => by
    have := ha _ hv
    rw [Nat.toPNat'_coe, if_pos S.hs] at this
    omega
  refine ⟨fun i hi m hm => ?_, fun i hi1 hir m hm => ?_⟩
  · obtain ⟨a, b, hb, ha, hb', h⟩ := free_diff (S.fwd_free hps hpP hcutF hi hm)
      (S.fwd_free hps hpP hcutF (Nat.zero_le _) hm)
    exact ⟨a, b, hb, hs' a ha, h⟩
  · obtain ⟨a, b, hb, ha, hb', h⟩ := free_diff (S.turn_free hps hpP hcutT hi1 hir hm)
      (S.turn_free hps hpP hcutT le_rfl (by have := S.O₂.r_pos; omega) hm)
    exact ⟨a, b, hb, hs' a ha, h⟩

end Setting

end SkewRestorationClock.Windows
