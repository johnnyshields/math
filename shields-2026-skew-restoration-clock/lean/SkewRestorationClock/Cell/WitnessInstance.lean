/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.WitnessCell
import SkewRestorationClock.Cell.SourceCompositeCell

/-!
# The interior hypotheses of `freeFirstBorderDataAt_of_cells` at the two-cell witness

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

For a `ProfileOcc` `O` with two occurrences of a prime of span `5` on the profile of the witness
`ω ∘ A`: the openings are `0, 3, 9`, the ends `8, 14, 17`, and the gaps `e_i - a_i` are `8, 11, 8`
(`witness_gaps`).  A mate occurrence with `5 < a_1` has first gap `a_1 + 5 ≥ 11`, so the border
of the source matched with the first border of the mate is the interior one (`witness_hmid`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip

/-- **The openings, ends and gaps of the occurrences of the witness.** -/
theorem witness_gaps {f : Lambda} (O : ProfileOcc (cellProfile witnessB).2 f 5) (hr : O.r = 2) :
    O.a 0 = 0 ∧ O.a 1 = 3 ∧ O.a 2 = 9 ∧ O.e 0 = 8 ∧ O.e 1 = 14 ∧ O.e 2 = 17 := by
  have h1 := witness_starts witness_cells O (j := 1) (by omega) (by omega)
  have h2 := witness_starts witness_cells O (j := 2) (by omega) (by omega)
  have lt : O.a 1 < O.a 2 := O.flags.a_inc 0 (by omega)
  have e0 : O.e 0 = O.a 1 + 5 := by
    have := O.e_eq 0 (by omega); rwa [zero_add] at this
  have e1 : O.e 1 = O.a 2 + 5 := O.e_eq 1 (by omega)
  have hel : O.e O.r = Prof.span (cellProfile witnessB).2 := O.flags.e_last
  rw [hr, witness_span] at hel
  have ha0 : O.a 0 = 0 := O.flags.a_zero
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> omega

/-- **`hmid` at the witness.**  Every index `i` of the source whose gap equals the first gap of a
mate occurrence with `5 < a_1` is interior. -/
theorem witness_hmid {f : Lambda} (O : ProfileOcc (cellProfile witnessB).2 f 5) (hr : O.r = 2)
    {n₂ : ℕ} {P₂ : Profile n₂} (O₂ : ProfileOcc P₂ f 5) (hsa : 5 < O₂.a 1) :
    ∀ i, i ≤ O.mate.r → O.mate.e i - O.mate.a i = O₂.mate.e 0 - O₂.mate.a 0 →
      0 < i ∧ i < O.mate.r := by
  obtain ⟨-, h1, h2, e0, e1, e2⟩ := witness_gaps O hr
  have he : O₂.e 0 = O₂.a 1 + 5 := by
    have := O₂.e_eq 0 O₂.r_pos; rwa [zero_add] at this
  have ha : O₂.a 0 = 0 := O₂.flags.a_zero
  have hmr : O.mate.r = 2 := hr
  intro i hi hg
  rw [hmr] at hi ⊢
  change O.e i - O.a i = O₂.e 0 - O₂.a 0 at hg
  have ha0 : O.a 0 = 0 := O.flags.a_zero
  interval_cases i <;> omega

section Assembly

open PowerSeries MvPolynomial Matrix

/-- **The border data of the positive read with the witness as the source.**  The source is the
profile of `ω ∘ A` with two occurrences of `f` (span `5 = p + w`); the mate is an occurrence
`O₂` with `5 < a_1`.  The clauses of `freeFirstBorderDataAt_of_cells` on the source are produced:
`hmid` (`witness_hmid`) and the equality of the child boards (`witness_childBoard_eq`).  What
remains supplied is on the mate: `Hmate`, the head identities `hT` of `E.T (±1)` with the child
board of the first occurrence, and the data of the cell profile `P`. -/
theorem freeFirstBorderDataAt_of_witness {n₂ : ℕ} {P₂ : Profile n₂} {f : Lambda} {p w : ℕ}
    {S : ℕ+} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ 5)
    (hd : pderiv (5 : ℕ).toPNat' f ∉ Ideal.span {f})
    (O₁ : ProfileOcc (cellProfile witnessB).2 f 5) (hr : O₁.r = 2) (O₂ : ProfileOcc P₂ f 5)
    (hM : (cellProfile witnessB).2.schur = P₂.schur)
    (hMne : (cellProfile witnessB).2.schur ∉ Ideal.span {f})
    (hP : (jtMatrix ((cellProfile witnessB).2.xi ∘ Fin.succ)
        ((cellProfile witnessB).2.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : 5 < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = 5) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr' : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₂ + 1) (O₂.a 1 - 1) 5)
        (hpt : p + w ≤ O₂.a 1 - 1) (hps : p + w ≤ 5), B₂.L = Prof.properPaddedInverse P₂ →
      (∃ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₂.headSum p w hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (hEnd : ∀ (LY : Matrix (Fin (5 + 1)) (Fin (5 + 1)) LambdaField) (CY IY : Finset (Fin (5 + 1))),
      IsChildBoard O₁.mate 0 LY CY IY →
      E.T 1 = Operators.blk (projOp 5 LY jtSeries) p p (w + 1) ∧
      E.T (-1) = Operators.blk (projOp 5 (antiT LY) jtSeries) p p (w + 1)) :
    FreeFirstBorderDataAt f S (O₂.mate.e 0) p E B1 σ := by
  have hr0 : 0 < O₁.r := by omega
  obtain ⟨LYm, hLYm⟩ := witness_childBoard_eq hd O₁ hr0
  obtain ⟨LY0, CY0, IY0, h0⟩ := witness_childBoard_exists hd O₁ hr0
  have hl : LY0 = LYm := hLYm 0 LY0 CY0 IY0 hr0 h0
  obtain ⟨hT1, hT2⟩ := hEnd LY0 CY0 IY0 h0
  subst hl
  exact freeFirstBorderDataAt_of_cells hf hfs (by norm_num) hd O₁ O₂ hM hMne hP hsa hp hsw hW0
    (witness_hmid O₁ hr O₂ hsa) E B1 σ P hw0 hfP hfe hc hcL hr' hS ε hPf hspan hB hT hρ hWag Hmate
    ⟨LY0, hT1, hT2, hLYm⟩

end Assembly

end SkewRestorationClock.Cell
