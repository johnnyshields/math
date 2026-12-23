/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinPhase.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Windows.BordersWinFinal
import SkewRestorationClock.Windows.Lemma

/-!
# The large intervals open on the pitch grid and close at phase `w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, first clause): "All large intervals on `H` open on the pitch grid and close at
phase `w`."

For a `Setting`, the node `k` (the parent for `k = 0`, the occurrence `k - 1` for `1 ≤ k ≤ r`)
opens at the position `a k` of the mate, `a 0 = 0`.  From the matching of the borders
(`Setting.matchingC`, itself from `eq:borders`): `p ∣ a k`, the span `s` of every child is
`t p + w`, and so is the span of the parent.  `Setting.placedCell k` is the diagram `cellOf k`
placed with its least content `a k` diagonals after that of `H = P₂.cells`, and
`Setting.opensOnGridClosesAtPhase` is `OpensOnGridClosesAtPhase p w H (placedCell k)`.

The hypothesis `w ≤ s` is the only input beyond the setting.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

namespace Setting

variable (S : Setting p w s f P₁ P₂)

include S

/-- Every opening of the mate is a multiple of `p`. -/
theorem opens_on_grid (hmatch : S.MatchingC) {k : ℕ} (hk : k ≤ S.O₂.r) :
    ∃ j : ℕ, S.O₂.a k = j * p := by
  obtain ⟨c, hc⟩ := hmatch.2.2 k hk
  have hp := S.hp
  have h0 : 0 ≤ c := by
    have : (0 : ℤ) ≤ (S.O₂.a k : ℤ) := by positivity
    rw [hc] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hp)
  refine ⟨c.toNat, ?_⟩
  have : (S.O₂.a k : ℤ) = ((c.toNat * p : ℕ) : ℤ) := by
    rw [hc]; push_cast; rw [Int.toNat_of_nonneg h0]; ring
  exact_mod_cast this

/-- The span `s` of the prime is `t p + w`. -/
theorem span_phase (hws : w ≤ s) : ∃ t : ℕ, s = t * p + w := by
  obtain ⟨c, hc⟩ := S.hsw
  have hp := S.hp
  have h0 : 0 ≤ c := by
    have : (0 : ℤ) ≤ (s : ℤ) - w := by omega
    rw [hc] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hp)
  refine ⟨c.toNat, ?_⟩
  have : (s : ℤ) = ((c.toNat * p + w : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg h0]; linarith
  exact_mod_cast this

/-- The span of the parent is `t p + w`. -/
theorem parent_phase (hmatch : S.MatchingC) (hws : w ≤ s) :
    ∃ t : ℕ, Prof.span P₂ = t * p + w := by
  obtain ⟨j, hj, hjs⟩ := span_of_match hmatch.2.1 (i := S.O₂.r) (le_refl _)
  have h1 := S.hsrc j hj
  have hN : S.O₂.e S.O₂.r = Prof.span P₂ := S.O₂.flags.e_last
  have hr := S.O₂.r_pos
  have h2 : S.O₂.e (S.O₂.r - 1) = S.O₂.a S.O₂.r + s := by
    have := S.O₂.e_eq (S.O₂.r - 1) (by omega)
    rwa [show S.O₂.r - 1 + 1 = S.O₂.r by omega] at this
  have h3 : S.O₂.e (S.O₂.r - 1) < S.O₂.e S.O₂.r :=
    S.O₂.flags.e_lt (show S.O₂.r - 1 < S.O₂.r by omega) le_rfl
  have hge1 : S.O₁.mate.a j ≤ S.O₁.mate.e j := (S.O₁.mate.a_lt_e hj).le
  obtain ⟨c, hc⟩ := hmatch.2.2 S.O₂.r (le_refl _)
  have hjs' : (S.O₁.e j : ℤ) - S.O₁.a j = (S.O₂.e S.O₂.r : ℤ) - S.O₂.a S.O₂.r := by
    have := congrArg (fun x : ℕ => (x : ℤ)) hjs
    have h4 : S.O₂.mate.a S.O₂.r ≤ S.O₂.mate.e S.O₂.r := (S.O₂.mate.a_lt_e (le_refl _)).le
    simp only [Nat.cast_sub hge1, Nat.cast_sub h4] at this
    exact this
  obtain ⟨d, hd⟩ := h1
  have hp := S.hp
  have hdiv : (Prof.span P₂ : ℤ) - w = p * (c + d) := by
    have : (S.O₂.e S.O₂.r : ℤ) = Prof.span P₂ := by exact_mod_cast hN
    linarith
  have h0 : 0 ≤ c + d := by
    have : (0 : ℤ) ≤ (Prof.span P₂ : ℤ) - w := by omega
    rw [hdiv] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hp)
  refine ⟨(c + d).toNat, ?_⟩
  have : (Prof.span P₂ : ℤ) = (((c + d).toNat * p + w : ℕ) : ℤ) := by
    push_cast; rw [Int.toNat_of_nonneg h0]; linarith
  exact_mod_cast this

/-- The diagram of the node `k`, placed `a k` diagonals after the least content of `H = P₂.cells`. -/
noncomputable def placedCell (k : ℕ) : Diagram :=
  translate (0, (S.O₂.a k : ℤ)) (S.cellOf k)

theorem span_cellOf (k : ℕ) (hk : k ≤ S.O₂.r) :
    span (S.cellOf k) = if k = 0 then Prof.span P₂ else s := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [if_pos rfl]; exact Prof.span_cells
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < S.O₂.r := by omega
    rw [if_neg (by omega : i + 1 ≠ 0)]
    have h1 : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [cellOf, dif_pos hi]
    rw [h1, Prof.span_cells]
    have h2 := span_compProfile (S.O₂.flags.comp i hi)
    have h3 := S.O₂.e_eq i hi
    have h4 : (Prof.span (compProfile (S.O₂.flags.comp i hi))) = s := by omega
    exact h4

theorem minContent_cellOf (k : ℕ) (hk : k ≤ S.O₂.r) : minContent (S.cellOf k) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Prof.minContent_cells
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < S.O₂.r := by omega
    have h1 : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [cellOf, dif_pos hi]
    rw [h1]; exact Prof.minContent_cells

theorem nonempty_cellOf (k : ℕ) (hk : k ≤ S.O₂.r) : (S.cellOf k).Nonempty := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact (Profile.isConnectedSkew_cells P₂).2.1
  · obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    have hi : i < S.O₂.r := by omega
    have h1 : S.cellOf (i + 1) = (compProfile (S.O₂.flags.comp i hi)).cells := by
      simp only [cellOf, dif_pos hi]
    rw [h1]; exact (Profile.isConnectedSkew_cells _).2.1

/-- **`lem:windows`, first clause**: every large interval opens on the pitch grid and closes at
phase `w`. -/
theorem opensOnGridClosesAtPhase (hmatch : S.MatchingC) (hws : w ≤ s) :
    ∀ k ≤ S.O₂.r, OpensOnGridClosesAtPhase p w P₂.cells (S.placedCell k) := by
  intro k hk
  obtain ⟨j, hj⟩ := S.opens_on_grid hmatch hk
  have hspan : ∃ t : ℕ, span (S.placedCell k) = t * p + w := by
    unfold placedCell
    rw [SkewGluing.span_translate, S.span_cellOf k hk]
    by_cases h0 : k = 0
    · rw [if_pos h0]; exact S.parent_phase hmatch hws
    · rw [if_neg h0]; exact S.span_phase hws
  obtain ⟨t, ht⟩ := hspan
  refine ⟨j, t, ?_, ht⟩
  unfold placedCell
  rw [minContent_translate (S.nonempty_cellOf k hk), S.minContent_cellOf k hk,
    Prof.minContent_cells, hj]
  simp [content]

end Setting

end SkewRestorationClock.Windows
