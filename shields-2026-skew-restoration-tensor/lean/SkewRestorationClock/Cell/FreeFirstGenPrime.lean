/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstGenPrime.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstGen
import SkewRestorationClock.Grid.NormalProfiles
import SkewRestorationClock.Cell.CopyPrime

/-!
# The prime form of the cell in `freeFirstBorderDataAt_of_windows`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): the minor of the cell is `ε f` and is linear in its top
letter.

`prime_data_of_cell`: for a profile `P` of span `s` whose Schur function is `ε f` and an occurrence
`O` of `f` of span `s` on a profile (`prime_form_of_profileOcc`: `f = c X_s + r`), the data
`Prime P.schur`, `P.schur = cP X_s + r'`, `cP ≠ 0`, the top letter outside `cP` and `r'` and inside
`P.schur` are derived.  `freeFirstBorderDataAt_of_windows'` is `freeFirstBorderDataAt_of_windows`
with those seven arguments replaced by the occurrence.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Grid SkewRestorationClock.Ribbon
  SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial

theorem vars_intCast_eq_empty (n : ℤ) : (((n : ℤ) : Lambda)).vars = ∅ := by
  have : ((n : ℤ) : Lambda) = MvPolynomial.C ((n : ℤ) : ℚ) :=
    (map_intCast (MvPolynomial.C : ℚ →+* Lambda) n).symm
  rw [this]; exact MvPolynomial.vars_C

theorem vars_intCast_mul_subset (ε : ℤˣ) (a : Lambda) :
    (((ε : ℤ) : Lambda) * a).vars ⊆ a.vars := by
  refine (MvPolynomial.vars_mul _ _).trans ?_
  rw [vars_intCast_eq_empty]; simp

theorem intCast_unit_mul_self (ε : ℤˣ) : ((ε : ℤ) : Lambda) * ((ε : ℤ) : Lambda) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]; simp

theorem vars_mono_of_unit_mul (ε : ℤˣ) (a : Lambda) :
    a.vars ⊆ (((ε : ℤ) : Lambda) * a).vars := by
  intro x hx
  have h := vars_intCast_mul_subset ε (((ε : ℤ) : Lambda) * a)
  have e : ((ε : ℤ) : Lambda) * (((ε : ℤ) : Lambda) * a) = a := by
    rw [← mul_assoc, intCast_unit_mul_self, one_mul]
  rw [e] at h
  exact h hx

/-- **The prime form of the cell from the occurrence.** -/
theorem prime_data_of_cell {n : ℕ} {P₀ : Profile n} {f : Lambda} {s : ℕ} (hf : Prime f)
    (hs : 0 < s) (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O : ProfileOcc P₀ f s)
    {n' : ℕ} (P : Profile n') (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f)
    (hspan : Prof.span P = s) (hw0 : 0 < Prof.span P) :
    Prime P.schur ∧ ∃ cP r : Lambda, P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r ∧ cP ≠ 0 ∧
      (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars ∧ (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars ∧
      (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars := by
  obtain ⟨c, r, hfe, hc, hcS, hrS⟩ := prime_form_of_profileOcc O hs hd
  have htop : (⟨Prof.span P, hw0⟩ : ℕ+) = s.toPNat' := PNat.eq (by
    simp [hspan, Nat.toPNat', Nat.succPNat]; omega)
  have hεu : IsUnit (((ε : ℤ) : Lambda)) := (Units.isUnit ε).map (Int.castRingHom Lambda)
  have hε0 : ((ε : ℤ) : Lambda) ≠ 0 := hεu.ne_zero
  have hftop : s.toPNat' ∈ f.vars := by
    by_contra h
    exact hd (by rw [pderiv_eq_zero_of_notMem_vars h]; exact Ideal.zero_mem _)
  rw [htop]
  refine ⟨?_, ((ε : ℤ) : Lambda) * c, ((ε : ℤ) : Lambda) * r, ?_, mul_ne_zero hε0 hc,
    fun h => hcS (vars_intCast_mul_subset ε c h), fun h => hrS (vars_intCast_mul_subset ε r h), ?_⟩
  · rw [hPf]
    exact (Associated.prime_iff (associated_unit_mul_left f _ hεu)).mpr hf
  · rw [hPf]; conv_lhs => rw [hfe]
    rw [mul_add]
    exact congrArg (fun t => t + ((ε : ℤ) : Lambda) * r)
      (mul_assoc ((ε : ℤ) : Lambda) c (MvPolynomial.X s.toPNat' : Lambda)).symm
  · rw [hPf]; exact vars_mono_of_unit_mul ε f hftop

/-- **`freeFirstBorderDataAt_of_windows` with the prime form of the cell derived from the
occurrence.**  `P.schur = ε f`, `Prof.span P = p + w = s`. -/
theorem freeFirstBorderDataAt_of_windows' {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w a : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (hne : O₁.a 1 ≠ O₂.a 1)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 1 i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    -- the board of the cell
    (LYm : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CYm IYm : Finset (Fin (s + 1)))
    (hYm : IsPaddedInverse (mulMat s jtSeries) LYm CYm IYm) (h0m : (0 : Fin (s + 1)) ∉ CYm)
    (hlm : Fin.last s ∉ IYm) (cY1 : IsCut LYm (w + 1)) (cY2 : IsCut LYm p)
    (hgramY : ∀ i, i ≤ w → coeff i (boardW s LYm jtSeries) = coeff i W)
    (hEA : E.A 1 = Operators.blk (projOp s LYm jtSeries) 0 0 (w + 1))
    (hET : E.T 1 = Operators.blk (projOp s LYm jtSeries) p p (w + 1))
    (hB1 : B1 1 = Operators.blk
      (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1))
    (hsrcCh : ∀ (k : ℕ) (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))), k < O₁.r → IsChildBoard O₁.mate k LY CY IY → LY = LYm)
    (hmateCh : ∀ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
      (CY IY : Finset (Fin (s + 1))),
      IsChildBoard O₂.mate 0 LY CY IY → LY = LYm ∧ CY = CYm ∧ IY = IYm)
    -- the first windows of the mate board
    (hwm : w ≤ Prof.span P₂)
    (cM : IsCut (Prof.properPaddedInverse P₂) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1))
    (hCF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        Finset.univ.image (Prof.properCol P₂) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CYm)
    (hIF : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        Finset.univ.image (Prof.properRow P₂) ↔ Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IYm)
    (hCT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        (Finset.univ.image (Prof.properRow P₂)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ IYm.map Fin.revPerm.toEmbedding)
    (hIT : ∀ x : Fin (w + 1), Fin.castLE (by omega : w + 1 ≤ Prof.span P₂ + 1) x ∈
        (Finset.univ.image (Prof.properCol P₂)).map Fin.revPerm.toEmbedding ↔
      Fin.castLE (by omega : w + 1 ≤ s + 1) x ∈ CYm.map Fin.revPerm.toEmbedding)
    -- the end window of the parent of the source
    (hmwa : a + (w + 1) + p = Prof.span P₁ + 1)
    (c1 : IsCut (Prof.properPaddedInverse P₁) a)
    (c2 : IsCut (Prof.properPaddedInverse P₁) (a + (w + 1)))
    (k1 : IsCut (antiT (Prof.properPaddedInverse P₁)) p)
    (k2 : IsCut (antiT (Prof.properPaddedInverse P₁)) (p + (w + 1)))
    (hgramP : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P₁) (Prof.properPaddedInverse P₁) jtSeries) = coeff i W)
    (hw₁ : a + (w + 1) ≤ Prof.span P₁ + 1)
    (hlowC : ∀ c < w + 1,
      c ∈ posSet (Finset.univ.image (Prof.properCol P₁)) ↔ c ∈ posSet CYm)
    (hlowI : ∀ ρ < w + 1,
      ρ ∈ posSet (Finset.univ.image (Prof.properRow P₁)) ↔ ρ ∈ posSet IYm)
    (hI : winSel 0 w (by omega : 0 + (w + 1) ≤ s + 1) IYm ⊆
      winSel a w hw₁ (Finset.univ.image (Prof.properRow P₁)))
    (hC : winSel a w hw₁ (Finset.univ.image (Prof.properCol P₁)) ⊆
      insert 0 (winSel 0 w (by omega : 0 + (w + 1) ≤ s + 1) CYm)) :
    FreeFirstBorderDataAt f S (O₂.mate.e 0) p E B1 1 := by
  obtain ⟨hfP, cP, r, hfe, hc, hcL, hr, hS⟩ := prime_data_of_cell hf hs hd O₁ P ε hPf
    (by omega) hw0
  exact freeFirstBorderDataAt_of_windows hf hfs hs hd O₁ O₂ hM hMne hP hsa hp hsw hW0 hne E B1 P hw0
    hfP hfe hc hcL hr hS ε hPf hspan hB hT hρ hWag LYm CYm IYm hYm h0m hlm cY1 cY2 hgramY hEA hET
    hB1 hsrcCh hmateCh hwm cM cMT hCF hIF hCT hIT hmwa c1 c2 k1 k2 hgramP hw₁ hlowC hlowI hI hC

end SkewRestorationClock.Cell
