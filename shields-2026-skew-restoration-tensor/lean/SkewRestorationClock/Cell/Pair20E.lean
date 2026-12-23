/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/Pair20E.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.Pair20Final

/-!
# The end heads of the mate of the `N = 20` pair from its cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `lem:paired`).

`pairE K`: the end heads `A_+ = N_0`, `T_+ = N_p` of the cell board `K` (the initial and terminal
blocks of its projection) and `A_- = N_p^*`, `T_- = N_0^*`, which satisfy `T^σ = (A^{-σ})^*` by
construction; the paired end equality is the hypothesis `hpaired` (the paired sum of the cell
`K`, checked numerically at the pair).  `pair_freeFirst_E` is `pair_freeFirst_final` for this `E`:
`hEA1` and `hEnd` are proved (the initial head of the mate is that of the cell; the terminal heads
are the blocks of `K` and of its turn).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries MvPolynomial

/-- The initial head of the cell board `K`. -/
noncomputable abbrev cellN0 (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) :
    Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
  Operators.blk (projOp 5 K jtSeries) 0 0 (2 + 1)

/-- The terminal head of the cell board `K`. -/
noncomputable abbrev cellNp (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) :
    Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField :=
  Operators.blk (projOp 5 K jtSeries) 3 3 (2 + 1)

/-- **The end heads of the mate from the heads of the cell board `K`.** -/
noncomputable def pairE (K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x)) :
    EndHeads LambdaField 2 pairW where
  A σ := if σ = 1 then cellN0 K else adj (gram 2 pairW) (cellNp K)
  T σ := if σ = 1 then cellNp K else adj (gram 2 pairW) (cellN0 K)
  turn := by
    have hG := isUnit_det_gram (w := 2) pairW_const
    have hs := gram_symm (w := 2) (K := LambdaField) pairW
    intro σ
    rcases Int.units_eq_one_or σ with rfl | rfl
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this, adj_adj hG hs]
    · have : (-1 : ℤˣ) ≠ 1 := by decide
      simp [this]
  paired := by
    intro x hx
    have : (-1 : ℤˣ) ≠ 1 := by decide
    have h := hpaired x hx
    simp only [ite_true, this, ite_false]
    rw [adj_sub] at h
    convert h using 2
    abel


/-- **The border data of the positive read at the pair, from the cell.**  `K` is the first child
board of the mate; the end heads are those of `pairE K`.  Supplied: the paired end equality of the
cell and the letter-freeness of the head matrices. -/
theorem pair_freeFirst_E {S : ℕ+}
    (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    (hO₂ : ∃ i, i < O₂.r ∧ O₂.a (i + 1) = 6)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x))
    (hB : ∀ i k, LetterFree S (Operators.blk
      (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1) i k))
    (hT : ∀ τ i k, LetterFree S ((pairE K hpaired).T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow 2 pairW j / rhoRow 2 pairW (Fin.last 2))) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (pairE K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hhead, hgram⟩ := pairG_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := pairG_childCuts O₂ O₂.r_pos hK
  obtain ⟨e1, e2⟩ := pairG_childSel O₂ O₂.r_pos hK
  refine pair_freeFirst_final O₁ O₂ hO₂ (pairE K hpaired) _ hB hT hρ ?_ rfl ?_
  · simp only [pairE, ite_true]
    exact hhead.symm
  · intro LY hLY
    have hKU : LY = K := by
      have h2 : IsPaddedInverse (mulMat 5 jtSeries) K
          ({⟨1, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1)))
          ({⟨2, by omega⟩, ⟨3, by omega⟩} : Finset (Fin (5 + 1))) := by
        rw [← e1, ← e2]; exact hK.1
      exact hLY.unique h2
    subst hKU
    have hturn := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
    have hne : (-1 : ℤˣ) ≠ 1 := by decide
    refine ⟨by simp [pairE], ?_⟩
    simp only [pairE, hne, ite_false]
    rw [hturn, gram_congr (fun n hn => hgram n hn)]


/-- The terminal heads of `pairE K` are the blocks of `K` and of its turn at `p`. -/
theorem pairE_T {O₂ : ProfileOcc pairMate pairF 5}
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x)) :
    (pairE K hpaired).T 1 = Operators.blk (projOp 5 K jtSeries) 3 3 (2 + 1) ∧
      (pairE K hpaired).T (-1) = Operators.blk (projOp 5 (antiT K) jtSeries) 3 3 (2 + 1) := by
  obtain ⟨-, hgram⟩ := pairG_window_heads O₂ O₂.r_pos hK
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last O₂.mate O₂.r_pos hK
  have hcut := pairG_childCuts O₂ O₂.r_pos hK
  have hturn := child_turn_head (w := 2) (p := 3) (s := 5) rfl hK.1 h0Y hlY hcut hcut
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  refine ⟨by simp [pairE], ?_⟩
  simp only [pairE, hne, ite_false]
  rw [hturn, gram_congr (fun n hn => hgram n hn)]

/-- **The border data of the positive read at the pair, from the cell, with the letter-freeness
proved** (`S ≥ 3`).  The only supplied input is the paired end equality of the cell. -/
theorem pair_freeFirst_E' {S : ℕ+} (hS : 3 ≤ (S : ℕ))
    (O₁ : ProfileOcc pairSrc pairF 5) (O₂ : ProfileOcc pairMate pairF 5)
    (hO₂ : ∃ i, i < O₂.r ∧ O₂.a (i + 1) = 6)
    {K : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField} {CY IY : Finset (Fin (5 + 1))}
    (hK : IsChildBoard O₂.mate 0 K CY IY)
    (hpaired : ∀ x, rhoRow 2 pairW ⬝ᵥ x = 0 →
      InKe 2 (((cellN0 K - cellNp K) - adj (gram 2 pairW) (cellN0 K - cellNp K)) *ᵥ x)) :
    FreeFirstBorderDataAt pairF S (O₂.mate.e 0) 3 (pairE K hpaired)
      (fun _ => Operators.blk
        (projOp (Prof.span pairMate) (Prof.properPaddedInverse pairMate) jtSeries) 3 3 (2 + 1))
      1 := by
  obtain ⟨hT1, hT2⟩ := pairE_T hK hpaired
  obtain ⟨e1, e2⟩ := pairG_childSel O₂ O₂.r_pos hK
  have hcut := pairG_childCuts O₂ O₂.r_pos hK
  exact pair_freeFirst_E O₁ O₂ hO₂ hK hpaired (fun i k => pairG_hB S hS i k)
    (fun τ i k => pairG_hT S hS hK.1 (by rw [e1]; rfl) (by rw [e2]; rfl) hcut (pairE K hpaired)
      hT1 hT2 τ i k)
    (fun j => pairG_hρ S hS j)

end SkewRestorationClock.Cell
