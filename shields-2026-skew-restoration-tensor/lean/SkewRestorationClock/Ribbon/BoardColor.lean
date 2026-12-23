/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardColor.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardBlocks
import SkewRestorationClock.Ribbon.ColorAlgebra

/-!
# The determinant of a positive block is a linear form in its top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`): "In particular the generator span of `s_B` is `m` ... The signed
coefficient of `h_m` is `(-1)^{|X_B|-1} s_{B^-}`."

For a positive block `P` with span `ℓ = e φ_n - φ_0`, `bdet` is `a h_ℓ + R` with `a = (-1)^n s'` the
signed corner minor, `a ≠ 0`, `a`, `R` free of `h_ℓ`, and all letters at most `ℓ`
(`PosBlock.linForm`).  The block determinant is irreducible (`PosBlock.irreducible`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries MvPolynomial

theorem hh_mem_le (j : ℤ) (ℓ : ℕ) (hj : j ≤ ℓ) :
    hh j ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ ℓ} := by
  by_cases h0 : j < 0
  · rw [hh_of_neg h0]; exact Subalgebra.zero_mem _
  · by_cases hz : j = 0
    · rw [hz, hh_zero]; exact Subalgebra.one_mem _
    · have hpos : 0 < j := by omega
      obtain ⟨k, hk⟩ : ∃ k : ℕ+, (k : ℤ) = j := ⟨⟨j.toNat, by omega⟩, by simp; omega⟩
      rw [← hk, hh_pnat]
      exact (MvPolynomial.X_mem_supported).mpr (by simp [← hk] at hj ⊢; exact_mod_cast hj)

section Pos

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {k : ℕ}

namespace PosBlock

variable (P : PosBlock e k)

theorem rows_strictMono
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) : StrictMono P.rows := by
  intro i j hij
  have := he _ _ (show (P.φ i).1 < (P.φ j).1 from P.φ.strictMono hij)
  simp only [rows, Nat.cast_lt]
  exact this

theorem cols_strictMono : StrictMono P.cols := by
  intro i j hij
  have := P.φ.strictMono hij
  simp only [cols, Nat.cast_lt]
  exact this

theorem hint' : ∀ t : Fin P.n, P.cols t.succ ≤ P.rows t.castSucc := fun t => by
  simpa [cols, rows] using P.hint t

theorem hpos' : P.cols 0 < P.rows 0 := by simpa [cols, rows] using P.hpos

theorem rows_last_pos
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) :
    0 < P.rows (Fin.last P.n) - P.cols 0 := by
  have h1 := (P.rows_strictMono he).monotone (Fin.zero_le (Fin.last P.n))
  have h2 := P.hpos'
  omega

/-- The span of the block as a positive integer. -/
noncomputable def span
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) : ℕ+ :=
  ⟨(P.rows (Fin.last P.n) - P.cols 0).toNat, by have := P.rows_last_pos he; omega⟩

theorem span_eq
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) :
    ((P.span he : ℕ+) : ℤ) = P.rows (Fin.last P.n) - P.cols 0 := by
  have := P.rows_last_pos he
  simp only [span, PNat.mk_coe]; omega

include P in
theorem irreducible
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) : Irreducible (bdet e k) := by
  rw [P.bdet_eq]
  exact irreducible_det_of_increasing P.rows P.cols (P.rows_strictMono he) P.cols_strictMono
    P.hint' P.hpos'

/-- **The determinant of a positive block is a linear form in its top letter.** -/
theorem linForm
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) :
    ∃ R : Lambda, LinForm (P.span he) (bdet e k)
      ((-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix (Fin.last P.n).succAbove
        (0 : Fin (P.n + 1)).succAbove).det) R := by
  have hr := P.rows_strictMono he
  have hc := P.cols_strictMono
  obtain ⟨R, hR, hdecomp⟩ := det_jtInc_decomp P.rows P.cols hr hc (P.span he) (P.span_eq he)
  refine ⟨R, ?_, ?_, ?_, hR, ?_, ?_⟩
  · rw [P.bdet_eq, hdecomp]
  · exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (jtInc_minor_det_ne_zero P.rows P.cols hr hc P.hint')
  · have hsub : ((-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix (Fin.last P.n).succAbove
        (0 : Fin (P.n + 1)).succAbove).det) ∈ supported ℚ {k : ℕ+ | k ≠ P.span he} := by
      refine Subalgebra.mul_mem _ (negOnePow_mem _ P.n) ?_
      refine det_mem_subalgebra _ _ fun a b' => jtInc_entry_mem P.rows P.cols hr hc _
        (P.span_eq he) _ _ ?_
      rintro ⟨h1, -⟩
      exact absurd h1 (Fin.succAbove_ne _ a)
    exact notMem_vars_of_mem_supported hsub
  · intro k' hk'
    have hsub : ((-1 : Lambda) ^ P.n * ((jtInc P.rows P.cols).submatrix (Fin.last P.n).succAbove
        (0 : Fin (P.n + 1)).succAbove).det) ∈
        supported ℚ {x : ℕ+ | (x : ℕ) ≤ (P.span he : ℕ) - 1} := by
      refine Subalgebra.mul_mem _ ?_ ?_
      · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _
      · refine det_mem_subalgebra _ _ fun a b' => ?_
        show hh (P.rows ((Fin.last P.n).succAbove a) - P.cols ((0 : Fin (P.n + 1)).succAbove b')) ∈ _
        refine hh_mem_le _ _ ?_
        have h1 := hr (Fin.lt_last_iff_ne_last.mpr (Fin.succAbove_ne _ a)) 
        have h2 := hc (Fin.succ_pos b' : (0 : Fin (P.n + 1)) < b'.succ)
        have := P.span_eq he
        have hp : 0 < ((P.span he : ℕ+) : ℕ) := (P.span he).pos
        simp only [Fin.succAbove_zero] at *
        omega
    have := mem_supported.mp hsub (by exact hk')
    have h3 : (k' : ℕ) ≤ (P.span he : ℕ) - 1 := this
    have hp : 0 < ((P.span he : ℕ+) : ℕ) := (P.span he).pos
    exact PNat.coe_lt_coe _ _ |>.mp (by omega)
  · intro k' hk'
    have hmem : bdet e k ∈ supported ℚ {x : ℕ+ | (x : ℕ) ≤ (P.span he : ℕ)} := by
      rw [P.bdet_eq]
      refine det_mem_subalgebra _ _ fun a b' => ?_
      show hh (P.rows a - P.cols b') ∈ _
      refine hh_mem_le _ _ ?_
      have h1 := hr.monotone (Fin.le_last a)
      have h2 := hc.monotone (Fin.zero_le b')
      have := P.span_eq he
      omega
    have := mem_supported.mp hmem (by exact hk')
    exact_mod_cast this

end PosBlock

end Pos

end SkewRestorationClock.Ribbon
