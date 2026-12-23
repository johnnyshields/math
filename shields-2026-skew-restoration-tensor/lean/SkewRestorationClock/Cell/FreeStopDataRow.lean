/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopDataRow.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FreeStopData

/-!
# `lem:free-stop` with the first-row and polar data of the heads before the stop

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`): "stop at the first `k ≥ 2` with `X_k = 0`, at latest at `a`, where
only the positive rows are used".

`lem_free_stop_data_start` is `lem_free_stop_data` with `hrz` and `hpolar` required for the heads
`1, …, k - 1` only: the head `k` enters through `X_k = 0` alone, so no first-row or polar
statement at the stopping head is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {w : ℕ}

/-- **`lem:free-stop` from the head data of the run, for a stop `X_k = 0` at a position where only
the positive rows are used.**  The first-row and polar hypotheses are those of the heads `1, …, k - 1`
before the stop. -/
theorem lem_free_stop_data_start {d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    (Bp Bm : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j < k → ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * devOf (E.A 1) (Bp j) * mulMat w x * devOf (E.A 1) (Bp j)) =
        Matrix.trace ((mulMat w x * mulMat w (act (Bp j - Bm j) u) +
            mulMat w u * mulMat w (act (Bp j - Bm j) x)) * devOf (E.A 1) (Bp j)) -
          fapp ((Bp j - Bm j) 0) (x * act (devOf (E.A 1) (Bp j)) u))
    (hrz : ∀ j, 1 ≤ j → j < k → ∀ m : Fin (w + 1), d < (m : ℕ) → (Bp j - Bm j) 0 m = 0)
    (hrd : (Bp 1 - Bm 1) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w W ⬝ᵥ x = 0 → Bp 1 *ᵥ x = E.T 1 *ᵥ x)
    (hfreeM : ∀ x, rhoRow w W ⬝ᵥ x = 0 → Bm 1 *ᵥ x = E.T (-1) *ᵥ x)
    (hcornerP : Bp 1 0 (Fin.last w) = E.T 1 0 (Fin.last w))
    (hcornerM : Bm 1 0 (Fin.last w) = E.T (-1) 0 (Fin.last w))
    (hedge : ∀ j, 1 ≤ j → j < k →
      InKe w (freeEdge (E.A 1 - E.A (-1)) (devOf (E.A 1) (Bp 1)) (devOf (E.A 1) (Bp j))
        (devOf (E.A 1) (Bp (j + 1))) (mono w d) (mono w w)
        ((Bp 1 0 - Bm 1 0) ⬝ᵥ mono w d) ((Bp j 0 - Bm j 0) ⬝ᵥ mono w w)))
    (hstop : devOf (E.A 1) (Bp k) = 0) :
    (devOf (E.A 1) (Bp 1) *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  set X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun j => devOf (E.A 1) (Bp j)
    with hX
  have hdw : d ≤ w := by omega
  have hk : 1 ≤ k := by omega
  have hrz' : ∀ j, 1 ≤ j → j < k → ∀ m : Fin (w + 1), d < (m : ℕ) →
      (Bp j 0 - Bm j 0) m = 0 := fun j h1 h2 m hm' => by
    simpa using hrz j h1 h2 m hm'
  -- the first rows of the heads of the minus read and `r`
  have hup : ∀ j, 1 ≤ j → j ≤ k → ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X j a b = 0 :=
    fun j h1 h2 => by
      by_cases hjk : j = k
      · subst hjk
        have h0 : X j = 0 := hstop
        intro a b _
        simp [h0]
      · exact upper_zero_above (Bp j - Bm j) (X j) hdw (hrz j h1 (by omega))
          (devOf_first_row hAp) (hpolar j h1 (by omega))
  -- `eq:pivot`
  have hf1 : ∀ x, rhoRow w W ⬝ᵥ x = 0 → (Bp 1 - E.T 1) *ᵥ x = 0 := fun x hx => by
    rw [Matrix.sub_mulVec, hfreeP x hx, sub_self]
  have hf2 : ∀ x, rhoRow w W ⬝ᵥ x = 0 → (Bm 1 - E.T (-1)) *ᵥ x = 0 := fun x hx => by
    rw [Matrix.sub_mulVec, hfreeM x hx, sub_self]
  obtain ⟨cP, hcP⟩ := matrix_form_of_free hW _ hf1
  obtain ⟨cM, hcM⟩ := matrix_form_of_free hW _ hf2
  have fP : ∀ j, Bp 1 0 j = E.T 1 0 j := fun j =>
    first_row_of_free hW (Bp 1) (E.T 1) cP hcP hcornerP j
  have fM : ∀ j, Bm 1 0 j = E.T (-1) 0 j := fun j =>
    first_row_of_free hW (Bm 1) (E.T (-1)) cM hcM hcornerM j
  obtain ⟨p0, pc⟩ := pivot_of_first_rows hW E (fun σ j => if σ = 1 then Bp 1 0 j else Bm 1 0 j)
    (fun σ j => by
      by_cases h : σ = 1
      · subst h; simp [fP]
      · have : σ = -1 := by
          rcases Int.units_eq_one_or σ with h' | h'
          · exact absurd h' h
          · exact h'
        subst this
        have hne : (-1 : ℤˣ) ≠ 1 := by decide
        simp [hne, fM]) hcd
    (fun j hj => by
      have := hrz 1 le_rfl (by omega) j hj
      have hne : (-1 : ℤˣ) ≠ 1 := by decide
      simpa [hne] using this)
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  simp only [ite_true, hne, ite_false] at pc
  -- the free run
  have hrjz : ∀ j, 1 ≤ j → j < k → (Bp j 0 - Bm j 0) ⬝ᵥ mono w w = 0 := by
    intro j h1 h2
    have hlast := hrz' j h1 h2 (Fin.last w) (by simp; omega)
    simp only [dotProduct, mono, Pi.sub_apply]
    rw [Finset.sum_eq_single (Fin.last w)]
    · simp only [Pi.sub_apply] at hlast; simp [hlast]
    · intro b _ hb
      have : (b : ℕ) ≠ w := fun h => hb (Fin.ext (by simpa using h))
      simp [this]
    · simp
  let R := freeRun_of_heads (K := LambdaField) (d := d) (c := c) (k := k) hcd hc hk
    (E.A 1) (E.A (-1)) X ((Bp 1 - Bm 1) 0 ⟨d, by omega⟩) (fun _ => 0) hrd hAp hAm
    (fun j => devOf_first_row hAp j) hup (fun _ => rfl) p0 (by rw [pc]; simp)
    (fun j h1 h2 => by
      have e := hedge j h1 h2
      have hr1 : (Bp 1 0 - Bm 1 0) ⬝ᵥ mono w d = (Bp 1 - Bm 1) 0 ⟨d, by omega⟩ := by
        simp only [dotProduct, mono, Pi.sub_apply, Matrix.sub_apply]
        rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin (w + 1))]
        · simp
        · intro b _ hb
          have : (b : ℕ) ≠ d := fun h => hb (Fin.ext h)
          simp [this]
        · simp
      rw [hr1, hrjz j (by omega) (by omega)] at e
      exact e)
    (by
      have : X k = 0 := hstop
      simp [this])
  exact lem_free_stop R

end SkewRestorationClock.Cell
