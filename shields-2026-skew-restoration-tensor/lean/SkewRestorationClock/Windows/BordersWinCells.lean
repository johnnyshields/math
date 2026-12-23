/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinCells.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Windows.BordersWinFirst
import SkewRestorationClock.Windows.BordersWinSupp
import SkewRestorationClock.Operators.WordLink

/-!
# The end windows of a diagram from its end inputs

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): "Their supports give the actual directed windows by the coframe coordinates."

For two profiles `Q`, `P` whose spans are at least `p` and whose forward inputs
`U = unitU (span) (properPaddedInverse) jtSeries` have the same coefficients below `p`:

* the words of the two cell diagrams agree at `1, …, p - 1` (`words_eq_of_coeffs`): the word `Y`
  is the support of `U` (`coeff_unitU_ne_zero_iff`) and the word `X` is the zero set of the
  coefficients of `V = H U` (`coeff_valueV_eq_zero_iff_properRow`), which depend on those of `U`
  below `p` only;
* the first windows of the diagrams are translates of one another
  (`firstWindow_cells_of_coeffs`);
* if the inputs of the half-turns agree below `p`, so do the last windows
  (`lastWindow_cells_of_coeffs`).

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words PowerSeries

section Supports

variable {n : ℕ} (P : Profile n)

theorem exists_zeta_iff {k : ℕ} (hk : 0 < k) (hks : k < Prof.span P + 1) :
    (∃ i : Fin (n + 1), P.zeta i = (k : ℤ)) ↔
      ∃ j : Fin n, Prof.properCol P j = (⟨k, hks⟩ : Fin (Prof.span P + 1)) := by
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · refine ⟨j, Fin.ext ?_⟩
      have := P.zeta_nonneg j.castSucc
      change (P.zeta j.castSucc).toNat = k
      omega
    · rw [P.zeta_last] at hi
      omega
  · rintro ⟨j, hj⟩
    refine ⟨j.castSucc, ?_⟩
    have h1 := congrArg Fin.val hj
    have := P.zeta_nonneg j.castSucc
    change (P.zeta j.castSucc).toNat = k at h1
    omega

theorem exists_xi_iff {k : ℕ} (hk : 0 < k) (hks : k < Prof.span P) :
    (∃ i : Fin (n + 1), P.xi i = (k : ℤ)) ↔
      ∃ j : Fin n, Prof.properRow P j = (⟨k, by omega⟩ : Fin (Prof.span P + 1)) := by
  have hx0 : P.xi 0 = (Prof.span P : ℤ) := by
    have := P.xi_pos 0
    unfold Prof.span
    omega
  constructor
  · rintro ⟨i, hi⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [hx0] at hi
      omega
    · refine ⟨j, Fin.ext ?_⟩
      have := P.xi_pos j.succ
      change (P.xi j.succ).toNat = k
      omega
  · rintro ⟨j, hj⟩
    refine ⟨j.succ, ?_⟩
    have h1 := congrArg Fin.val hj
    have := P.xi_pos j.succ
    change (P.xi j.succ).toNat = k at h1
    omega

end Supports

theorem coeff_valueV_congr {m m' : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {L' : Matrix (Fin (m' + 1)) (Fin (m' + 1)) LambdaField} {p : ℕ}
    (h : ∀ k, k < p → coeff k (unitU m L jtSeries) = coeff k (unitU m' L' jtSeries)) {k : ℕ}
    (hk : k < p) : coeff k (valueV m L jtSeries) = coeff k (valueV m' L' jtSeries) := by
  unfold valueV
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [h x.2 (by omega)]

/-- **The words of two cell diagrams agree below `p`** when the forward inputs of the profiles do. -/
theorem words_eq_of_coeffs {n m : ℕ} (Q : Profile n) (P : Profile m) {p : ℕ}
    (hpQ : p ≤ Prof.span Q) (hpP : p ≤ Prof.span P)
    (h : ∀ k, k < p → coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) :
    ∀ k, 1 ≤ k → k < p → wordX Q.cells k = wordX P.cells k ∧ wordY Q.cells k = wordY P.cells k := by
  intro k hk1 hk
  constructor
  · rw [Prof.wordX_cells, Prof.wordX_cells]
    have e1 := exists_xi_iff Q hk1 (by omega)
    have e2 := exists_xi_iff P hk1 (by omega)
    have v1 := coeff_valueV_eq_zero_iff_properRow Q hk1 (by omega : k < Prof.span Q)
    have v2 := coeff_valueV_eq_zero_iff_properRow P hk1 (by omega : k < Prof.span P)
    have hv := coeff_valueV_congr h hk
    have : (∃ i : Fin (n + 1), Q.xi i = (k : ℤ)) ↔ ∃ i : Fin (m + 1), P.xi i = (k : ℤ) := by
      rw [e1, e2]
      have := v1
      have := v2
      constructor
      · intro ⟨j, hj⟩
        have a1 : ∃ j : Fin n, ((Prof.properRow Q j : Fin _) : ℕ) = k := ⟨j, by rw [hj]⟩
        have a2 := (v1.2 a1)
        rw [hv] at a2
        obtain ⟨j', hj'⟩ := v2.1 a2
        exact ⟨j', Fin.ext hj'⟩
      · intro ⟨j, hj⟩
        have a1 : ∃ j : Fin m, ((Prof.properRow P j : Fin _) : ℕ) = k := ⟨j, by rw [hj]⟩
        have a2 := (v2.2 a1)
        rw [← hv] at a2
        obtain ⟨j', hj'⟩ := v1.1 a2
        exact ⟨j', Fin.ext hj'⟩
    simp only [this]
  · rw [Prof.wordY_cells, Prof.wordY_cells]
    have e1 := exists_zeta_iff Q hk1 (by omega)
    have e2 := exists_zeta_iff P hk1 (by omega)
    have u1 := Prof.coeff_unitU_ne_zero_iff Q (s := ⟨k, by omega⟩) hk1
    have u2 := Prof.coeff_unitU_ne_zero_iff P (s := ⟨k, by omega⟩) hk1
    have hu := h k hk
    have : (∃ i : Fin (n + 1), Q.zeta i = (k : ℤ)) ↔ ∃ i : Fin (m + 1), P.zeta i = (k : ℤ) := by
      rw [e1, e2, ← u1, ← u2]
      simp only [Fin.val_mk]
      rw [hu]
    simp only [this]

theorem firstWindow_cells_of_coeffs {n m : ℕ} (Q : Profile n) (P : Profile m) {p : ℕ}
    (hpQ : p ≤ Prof.span Q) (hpP : p ≤ Prof.span P)
    (h : ∀ k, k < p → coeff k (unitU (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) =
      coeff k (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) :
    ∃ u, firstWindow p Q.cells = translate u (firstWindow p P.cells) := by
  refine firstWindow_eq_translate_of_words (Profile.isConnectedSkew_cells Q) (Profile.isConnectedSkew_cells P)
    ?_ ?_ (words_eq_of_coeffs Q P hpQ hpP h)
  · rw [show span Q.cells = Prof.span Q from Prof.span_cells]; exact hpQ
  · rw [show span P.cells = Prof.span P from Prof.span_cells]; exact hpP

theorem rotate_cells_eq {n : ℕ} (P : Profile n) :
    rotate P.cells = translate (-((n : ℤ), P.xi 0 + n - 1)) P.rotate.cells := by
  rw [Profile.cells_rotate, translate_neg_translate_cancel]

theorem lastWindow_cells_of_coeffs {n m : ℕ} (Q : Profile n) (P : Profile m) {p : ℕ}
    (hpQ : p ≤ Prof.span Q) (hpP : p ≤ Prof.span P)
    (h : ∀ k, k < p →
      coeff k (unitU (Prof.span Q.rotate) (Prof.properPaddedInverse Q.rotate) jtSeries) =
      coeff k (unitU (Prof.span P.rotate) (Prof.properPaddedInverse P.rotate) jtSeries)) :
    ∃ v, lastWindowP p Q.cells = translate v (lastWindowP p P.cells) := by
  have hsQ : Prof.span Q.rotate = Prof.span Q := by
    unfold Prof.span; rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]; simp
  have hsP : Prof.span P.rotate = Prof.span P := by
    unfold Prof.span; rw [Profile.xi_rotate, Fin.rev_zero, Profile.zeta_last]; simp
  have h1 := firstWindow_cells_of_coeffs Q.rotate P.rotate (by omega) (by omega) h
  have h2 := firstWindow_agree_translate (Profile.isConnectedSkew_cells Q.rotate).2.1
    (Profile.isConnectedSkew_cells P.rotate).2.1 (-((n : ℤ), Q.xi 0 + n - 1))
    (-((m : ℤ), P.xi 0 + m - 1)) h1
  rw [← rotate_cells_eq, ← rotate_cells_eq] at h2
  exact lastWindowP_agree_of_rotate (Profile.isConnectedSkew_cells Q).2.1 (Profile.isConnectedSkew_cells P).2.1 h2

end SkewRestorationClock.Windows
