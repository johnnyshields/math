/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/StripSupport.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.SupportNonzero
import SkewRestorationClock.Strip.Signal
import SkewRestorationClock.Strip.LastHead

/-!
# The signals of a connected diagram are nonzero on their support

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`): the
nonvanishing `a_0 b_0 ≠ 0` of the two port entries of a row strip.

`Strip.diagSignal_eq_zero` shows that the signal of a connected diagram `B` vanishes at a position
`1 ≤ k < span B` where its support bit is zero.  The converse is `diagSignal_ne_zero`: at a position
`1 ≤ k ≤ span B` with support bit one the signal `U_B` (label `Y`) or `V_B` (label `X`) is nonzero.
The proof applies `coeff_ne_zero_of_mem` and `coeff_value_ne_zero_of_notMem` to the strip signal
of `B`: the selected columns `ζ_i`, `i < n`, and rows `ξ_{i+1}`, `i < n`, have equal cardinality and
`ζ_i ≤ ξ_{i+1}`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

variable {B : Diagram}

/-- **The signals of a connected diagram are nonzero on their support.** -/
theorem diagSignal_ne_zero (hB : IsConnectedSkew B) (ℓ : Label) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ span B) (h : support (wordX B) (wordY B) ℓ k = 1) :
    coeff k (diagSignal B ℓ) ≠ 0 := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  -- the selected positions as sets of naturals
  set Cn : Finset ℕ := Finset.univ.image fun j : Fin (cellProfile B).1 => ((Prof.properCol P j : Fin _) : ℕ)
    with hCn
  set In : Finset ℕ := Finset.univ.image fun j : Fin (cellProfile B).1 => ((Prof.properRow P j : Fin _) : ℕ)
    with hIn
  have hCinj : Function.Injective fun j : Fin (cellProfile B).1 => ((Prof.properCol P j : Fin _) : ℕ) :=
    fun a b hab => Prof.properCol_injective P (Fin.ext hab)
  have hIinj : Function.Injective fun j : Fin (cellProfile B).1 => ((Prof.properRow P j : Fin _) : ℕ) :=
    fun a b hab => Prof.properRow_injective P (Fin.ext hab)
  have hmemC : ∀ x : Fin (Prof.span P + 1),
      (x : ℕ) ∈ Cn ↔ x ∈ Finset.univ.image (Prof.properCol P) := by
    intro x
    simp only [hCn, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  have hmemI : ∀ x : Fin (Prof.span P + 1),
      (x : ℕ) ∈ In ↔ x ∈ Finset.univ.image (Prof.properRow P) := by
    intro x
    simp only [hIn, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩; exact ⟨j, Fin.ext hj⟩
    · rintro ⟨j, rfl⟩; exact ⟨j, rfl⟩
  have hu0 : coeff 0 (diagU B) = 1 := coeff_zero_diagU B
  have hsupp : ∀ i, i ≤ Prof.span P → i ≠ 0 → i ∉ Cn → coeff i (diagU B) = 0 := by
    intro i hi hi0 hiC
    have := hS.supp ⟨i, by omega⟩ (fun e => hi0 (by simpa using congrArg Fin.val e))
      (fun hm => hiC ((hmemC ⟨i, by omega⟩).mpr hm))
    simpa [diagU] using this
  have hvan : ∀ i ∈ In, coeff i (jtSeries * diagU B) = 0 := by
    intro i hi
    have hiP : i < Prof.span P + 1 := by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hi
      exact (Prof.properRow P j).2
    exact by
      have := hS.vanish ⟨i, hiP⟩ ((hmemI ⟨i, hiP⟩).mp hi)
      simpa [diagU] using this
  have hCm : ∀ c ∈ Cn, c ≤ Prof.span P := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact Nat.lt_succ_iff.mp (Prof.properCol P j).2
  have hIm : ∀ i ∈ In, i ≤ Prof.span P := by
    intro c hc
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
    exact Nat.lt_succ_iff.mp (Prof.properRow P j).2
  have h0 : 0 ∉ Cn := fun hc => Prof.properPadded_zero_notMem P
    ((hmemC (0 : Fin (Prof.span P + 1))).mp (by simpa using hc))
  have hcard : Cn.card = In.card := by
    rw [hCn, hIn, Finset.card_image_of_injective _ hCinj, Finset.card_image_of_injective _ hIinj]
  have hdom : ∀ t : ℕ, (Cn.filter (t ≤ ·)).card ≤ (In.filter (t ≤ ·)).card := by
    intro t
    rw [hCn, hIn, Finset.filter_image, Finset.filter_image,
      Finset.card_image_of_injective _ hCinj, Finset.card_image_of_injective _ hIinj]
    apply Finset.card_le_card
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h1 := Int.toNat_le_toNat (P.zeta_le_xi_succ j)
    simp only [Prof.properCol, Prof.properRow, Prof.colIdx, Prof.rowIdx] at hj' ⊢
    omega
  have hkP : k < Prof.span P + 1 := by omega
  cases ℓ
  · -- label `X`: `V = H U`, support bit one means `X_k = 0`
    have hx : wordX B k = 0 := by simp only [support] at h; omega
    have hnot : k ∉ In := by
      intro hk'
      have hmem := (hmemI ⟨k, hkP⟩).mp hk'
      rw [mem_properRow_iff] at hmem
      rw [wordX_cellProfile hB k] at hx
      have h1 : wordX P.cells k = 1 := hmem.1
      have hx' : wordX P.cells k = 0 := hx
      omega
    simpa [diagSignal] using
      coeff_value_ne_zero_of_notMem hu0 hsupp hvan hCm hIm h0 hcard hdom (by omega) hnot
  · -- label `Y`: `U`, support bit one means `Y_k = 1`
    have hy : wordY B k = 1 := by simpa [support] using h
    have hmem : k ∈ Cn := by
      rw [show k = ((⟨k, hkP⟩ : Fin (Prof.span P + 1)) : ℕ) from rfl, hmemC, mem_properCol_iff]
      refine ⟨by rw [wordY_cellProfile hB k] at hy; exact hy, ?_⟩
      intro e
      have := congrArg Fin.val e
      simp only [Fin.val_zero] at this
      omega
    simpa [diagSignal] using
      coeff_ne_zero_of_mem hu0 hsupp hvan hCm hIm h0 hcard hdom hmem

end SkewRestorationClock.Grid
