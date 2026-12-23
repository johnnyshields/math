/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/Signal.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Unique
import SkewRestorationClock.Domino.WordCut
import SkewRestorationClock.Domino.StripData
import SkewRestorationClock.Domino.HHStrip

/-!
# The strip signals of a connected diagram, read from its closed words

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`) and «The two readings of the Jacobi--Trudi determinant» (`sec:clock`).

For a connected diagram `B` with profile `(cellProfile B).2`, `diagU B` is the input
`U_B = 1 - L H` of the proper padded inverse `L`, normalized by `U_B(0) = 1`, and `diagSignal B`
carries the two signals: `U_B` for the label `Y` and `V_B = H U_B` for the label `X`.

* `diagSignal_eq_zero`: at a position `1 ≤ k < span B` where the support label vanishes
  (`support X Y ℓ k = 0`: `Y_k = 0` for `U`, `X_k = 1` for `V`) the signal is zero;
* `diagU_eq_of_cut`: a series with the same constant term as `U_B` that satisfies the proper zero
  conditions up to a position `q` with `H_B(q) = 1` agrees with `U_B` through degree `q`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

/-- The input `U_B` of a connected diagram: `1 - L H` for the proper padded inverse `L` of its
Jacobi--Trudi selection, over the fraction field of the symmetric functions. -/
noncomputable def diagU (B : Diagram) : LambdaField⟦X⟧ :=
  unitU (Prof.span (cellProfile B).2) (Prof.properPaddedInverse (cellProfile B).2) jtSeries

/-- The two signals of the strip of `B`: `U_B` for the label `Y` and `V_B = H U_B` for the label
`X`. -/
noncomputable def diagSignal (B : Diagram) : Label → LambdaField⟦X⟧
  | .Y => diagU B
  | .X => jtSeries * diagU B

variable {B : Diagram}

theorem constantCoeff_diagU (B : Diagram) : constantCoeff (diagU B) = 1 := by
  exact constantCoeff_unitU _ _
    ((Prof.isPaddedInverse_properPaddedInverse (cellProfile B).2).row_eq_zero 0
      (Prof.properPadded_zero_notMem (cellProfile B).2))

theorem coeff_zero_diagU (B : Diagram) : coeff 0 (diagU B) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply]; exact constantCoeff_diagU B

/-- **The signals vanish where their support label does.**  At a position `1 ≤ k < span B` with
`support ℓ k = 0` the signal `U_B` (label `Y`) or `V_B` (label `X`) has coefficient zero. -/
theorem diagSignal_eq_zero (hB : IsConnectedSkew B) (ℓ : Label) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k < span B) (h : support (wordX B) (wordY B) ℓ k = 0) :
    coeff k (diagSignal B ℓ) = 0 := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hkP : k < Prof.span P + 1 := by omega
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  cases ℓ
  · -- the label `X`: the row `k` is selected
    have hx : wordX B k = 1 := by simp only [support] at h; omega
    have hmem : (⟨k, hkP⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properRow P) := by
      rw [mem_properRow_iff]
      refine ⟨by rw [wordX_cellProfile hB k] at hx; exact hx, ?_⟩
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_last] at this
      omega
    have := hS.vanish _ hmem
    simpa [diagSignal, diagU] using this
  · have hy : wordY B k = 0 := by simpa [support] using h
    have hk0 : (⟨k, hkP⟩ : Fin (Prof.span P + 1)) ≠ 0 := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    have hnot : (⟨k, hkP⟩ : Fin (Prof.span P + 1)) ∉ Finset.univ.image (Prof.properCol P) := by
      rw [mem_properCol_iff]
      rintro ⟨h1, -⟩
      rw [← wordY_cellProfile hB k] at h1
      omega
    simpa [diagSignal, diagU] using hS.supp _ hk0 hnot

/-- **Uniqueness below a cut, for the strip of a connected diagram.**  Let `q < span B` with
`H_B(q) = 1`.  A series `v` with `v(0) = 1`, vanishing at the positions `1 ≤ k ≤ q` with `Y_k = 0`,
and whose product with `H` vanishes at the positions `i ≤ q` with `X_i = 1`, has the same
coefficients as `U_B` through degree `q`. -/
theorem diagU_eq_of_cut (hB : IsConnectedSkew B) {q : ℕ} (hq : q < span B)
    (hh : heightB B q = 1) {v : LambdaField⟦X⟧} (hv0 : coeff 0 v = 1)
    (hvY : ∀ k, 1 ≤ k → k ≤ q → wordY B k = 0 → coeff k v = 0)
    (hvX : ∀ i, i ≤ q → wordX B i = 1 → coeff i (jtSeries * v) = 0) :
    ∀ k, k ≤ q → coeff k (diagU B) = coeff k v := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hcut := (cut_iff_heightB P (p := q) (by omega)).mpr
    (by rw [heightB_cellProfile hB (by omega)]; exact hh)
  have hcw := closedWord_wordX_wordY hB
  intro k hk
  have hkP : k < Prof.span P + 1 := by omega
  have key := strip_unique_below (u := diagU B) (v := v) hL (q := q) hcut
    (by rw [coeff_zero_diagU B, hv0])
    (fun k hkq hk0 hknot => hS.supp k hk0 hknot)
    (fun k hkq hk0 hknot => by
      refine hvY k (by have : (k : ℕ) ≠ 0 := fun e => hk0 (Fin.ext e); omega) hkq ?_
      have hn : ¬ (wordY P.cells k = 1 ∧ (k : Fin (Prof.span P + 1)) ≠ 0) := by
        rw [← mem_properCol_iff]; exact hknot
      have hy : ¬ wordY B k = 1 := fun e => hn ⟨by rw [← wordY_cellProfile hB k]; exact e, hk0⟩
      rcases (hcw.binary_le (k := k) (by omega)).2 with h | h
      · exact h
      · exact absurd h hy)
    (fun i hi hiq => hS.vanish i hi)
    (fun i hi hiq => by
      have hx := ((mem_properRow_iff P i).mp (by simpa using hi)).1
      rw [← wordX_cellProfile hB i] at hx
      exact hvX i hiq hx)
  exact key ⟨k, hkP⟩ hk

end SkewRestorationClock.Strip
