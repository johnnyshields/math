/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinSource.lean (dependency closure of the cell admission)
import SkewRestorationClock.Windows.BordersWinUAgreeCell

/-!
# The occurrences of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "On the source every `k_i ≡ w (mod p)`", and the end inputs of the source.

* `Setting.source_a_grid`: the openings `a_j` of the occurrences of the source are multiples of `p`
  (`a_0 = 0` and `a_{j+1} - a_j = (e_j - a_j - w) - (s - w)` is a multiple of `p`, from `hsrc` and
  `hsw`); `Setting.source_occurrence_grid`: `a_{i+1} = c p`, `1 ≤ c`, `a_{i+1} + s < span P₁`.
* `childBoard_eq_winInv`: the board of an occurrence is the padded inverse of its window
  (`winInv`).
* `Setting.uAgreeBelow_source`: the forward and turned inputs of the profile of each occurrence of
  the source agree below `p` with those of the source (from `SourceEnds`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  PowerSeries

variable {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The board of an occurrence is the padded inverse of its window.** -/
theorem childBoard_eq_winInv {n : ℕ} {P : Profile n} (O : ProfileOcc P f s) {k : ℕ}
    (hk : k < O.r) {LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField}
    {CY IY : Finset (Fin (s + 1))} (h : IsChildBoard O.mate k LY CY IY) :
    winInv s (O.a (k + 1))
        (window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1))
        (window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1)) = LY := by
  obtain ⟨hY, hCY, hIY⟩ := h
  have hs := O.e_eq k hk
  have hbQr : ∀ x ∈ window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1)) (O.e k + 1),
      O.a (k + 1) ≤ x ∧ x ≤ O.a (k + 1) + s := by
    intro x hx
    simp only [window, above, Finset.mem_filter] at hx
    omega
  have hbQc : ∀ x ∈ window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1)) (O.e k + 1),
      O.a (k + 1) ≤ x ∧ x ≤ O.a (k + 1) + s := by
    intro x hx
    simp only [window, above, Finset.mem_filter] at hx
    omega
  exact winInv_eq_of_padded hY hbQr hbQc hIY hCY

namespace Setting

variable (S : Setting p w s f P₁ P₂)

/-- **The openings of the occurrences of the source are multiples of `p`.** -/
theorem source_a_grid : ∀ j ≤ S.O₁.r, (p : ℤ) ∣ (S.O₁.a j : ℤ) := by
  intro j
  induction j with
  | zero => intro _; rw [S.O₁.flags.a_zero]; simp
  | succ j ih =>
    intro hj
    have hjr : j < S.O₁.r := hj
    have h1 := ih (by omega)
    have h2 := S.hsrc j (by omega)
    have h3 := S.hsw
    have h4 := S.O₁.e_eq j hjr
    have : (S.O₁.a (j + 1) : ℤ) = (S.O₁.a j : ℤ) + ((S.O₁.e j : ℤ) - S.O₁.a j - w) -
        ((s : ℤ) - w) := by
      have : (S.O₁.e j : ℤ) = S.O₁.a (j + 1) + s := by exact_mod_cast h4
      linarith
    rw [this]
    exact dvd_sub (dvd_add h1 h2) h3

/-- **The occurrences of the source on the grid.**  The opening of the occurrence `i` is `c p`
with `c ≥ 1`, and its closing is before the span. -/
theorem source_occurrence_grid {i : ℕ} (hi : i < S.O₁.r) :
    ∃ c : ℕ, S.O₁.a (i + 1) = c * p ∧ 1 ≤ c ∧ S.O₁.a (i + 1) + s < Prof.span P₁ := by
  obtain ⟨c, hc⟩ := S.source_a_grid (i + 1) hi
  have hp := S.hp
  have hpos : 0 < S.O₁.a (i + 1) :=
    S.O₁.flags.cols_pos _ (S.O₁.flags.a_mem hi).1
  have h0 : 0 ≤ c := by
    have : (0 : ℤ) ≤ (S.O₁.a (i + 1) : ℤ) := by positivity
    rw [hc] at this
    exact nonneg_of_mul_nonneg_right this (by exact_mod_cast hp)
  have hca : S.O₁.a (i + 1) = c.toNat * p := by
    have : (S.O₁.a (i + 1) : ℤ) = ((c.toNat * p : ℕ) : ℤ) := by
      rw [hc]; push_cast; rw [Int.toNat_of_nonneg h0]; ring
    exact_mod_cast this
  refine ⟨c.toNat, hca, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos c.toNat with h | h
    · rw [h] at hca; omega
    · exact h
  · have h1 := S.O₁.flags.e_lt (i := i) (j := S.O₁.r) hi le_rfl
    have h2 := S.O₁.flags.e_last
    have h3 := S.O₁.e_eq i hi
    omega

/-- **The inputs of each occurrence of the source agree with those of the source below `p`.**
(From `SourceEnds`: the forward ends of the source and of its occurrences have the coefficients of
`UF`, the turned ends those of `UT`.) -/
theorem uAgreeBelow_source (hends : S.SourceEnds) {k : ℕ} (hk : k < S.O₁.r) :
    UAgreeBelow p (compProfile (S.O₁.flags.comp k hk)) P₁ := by
  obtain ⟨UF, UT, hF0, hT0, hE⟩ := hends
  obtain ⟨LY, CY, IY, hY⟩ := S.exists_childBoard₁ hk
  obtain ⟨e1, e2⟩ := childBoard_unitU S.O₁ hk hY
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · rw [← e1, (hE k hk LY CY IY hY n hn).1, ← hF0 n hn]
  · rw [← Domino.unitU_rotate, ← e2, (hE k hk LY CY IY hY n hn).2, ← hT0 n hn]

end Setting

end SkewRestorationClock.Windows
