/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstSource.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.BorderSource
import SkewRestorationClock.Cell.FreeFirstData

/-!
# `FreeFirstBorderDataAt` from the occurrences of a mate and its source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`).

`freeFirstBorderDataAt_of_source` selects the shape of the source border matched with the first
border of the mate (`source_border_cases`: first, interior or last) and feeds
`freeFirstBorderDataAt_of_inputs`.  The head-sum identities are hypotheses quantified over the
borders of each shape (`hmate` for the mate border; `hsrc` for the source border of each shape,
produced by `hsrc_first`, `hsrc_interior`, `hsrc_last`); the numbers `p + w ≤ t`, `p + w ≤ s` of
the borders follow from `s = p + w` and `s < a_1`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid Matrix PowerSeries MvPolynomial

/-- **The border data of the positive read from the occurrences of the mate and of its source.** -/
theorem freeFirstBorderDataAt_of_source {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧}
    (hf : Prime f) (hfs : ∀ u ∈ f.vars, (u : ℕ) ≤ s) (hs : 0 < s)
    (hd : pderiv s.toPNat' f ∉ Ideal.span {f}) (O₁ : ProfileOcc P₁ f s) (O₂ : ProfileOcc P₂ f s)
    (hM : P₁.schur = P₂.schur) (hMne : P₁.schur ∉ Ideal.span {f})
    (hP : (jtMatrix (P₁.xi ∘ Fin.succ) (P₁.zeta ∘ Fin.castSucc)).det =
      (jtMatrix (P₂.xi ∘ Fin.succ) (P₂.zeta ∘ Fin.castSucc)).det)
    (hsa : s < O₂.a 1) (hp : 1 ≤ p) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    -- the head sum of the mate border (`hmate`)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₂ + 1) (O₂.a 1 - 1) s)
        (hpt : p + w ≤ O₂.a 1 - 1) (hps : p + w ≤ s), B₂.L = Prof.properPaddedInverse P₂ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₂.headSum p w hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    -- the head sums of the source border, by shape (`hsrc`)
    (Hfirst : ∀ (B₁ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₁ + 1) (O₁.a 1 - 1) s)
        (hpt : p + w ≤ O₁.a 1 - 1) (hps : p + w ≤ s), B₁.L = Prof.properPaddedInverse P₁ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x)
    (Hinterior : ∀ (B₁ : BorderHeads jtSeries (O₂.mate.e 0) (s + 1) s s)
        (hpt : p + w ≤ s) (hps : p + w ≤ s),
      (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
          (CYl IYl CYr IYr : Finset (Fin (s + 1))),
        k + 1 < O₁.r ∧ IsChildBoard O₁.mate k LYl CYl IYl ∧
          IsChildBoard O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x)
    (Hlast : ∀ (B₁ : BorderHeads jtSeries (O₂.mate.e 0) (Prof.span P₁ + 1)
          (O₂.mate.e 0 - s - 1) s) (hpt : p + w ≤ O₂.mate.e 0 - s - 1) (hps : p + w ≤ s),
        B₁.L = antiT (Prof.properPaddedInverse P₁) →
      (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
          (CYk IYk : Finset (Fin (s + 1))),
        O₁.r = k + 1 ∧ IsChildBoard O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x) :
    FreeFirstBorderDataAt f S (O₂.mate.e 0) p E B1 σ := by
  obtain ⟨B₂, hB₂L, hch₂, hreg₂, hcases⟩ :=
    source_border_cases hf hfs hs hd O₁ O₂ hM hMne hP hsa
  have he : O₂.mate.e 0 = O₂.a 1 + s := by
    have := O₂.e_eq 0 O₂.r_pos; rwa [zero_add] at this
  have hpt₂ : p + w ≤ O₂.a 1 - 1 := by omega
  have hps : p + w ≤ s := by omega
  have hm1 : Prof.span P + 1 ≤ O₂.mate.e 0 := by omega
  have hd₂ : s ≤ O₂.mate.e 0 := by omega
  rcases hcases with ⟨B₁, ha1, hB₁L, hch₁, hreg₁, hsm⟩ | ⟨B₁, hch₁, hreg₁, hsm⟩ |
    ⟨B₁, hB₁L, hch₁, hreg₁, hsm⟩
  · have hpt₁ : p + w ≤ O₁.a 1 - 1 := by omega
    exact freeFirstBorderDataAt_of_inputs (d := s) hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hfirst B₁ hpt₁ hps hB₁L hch₁ x hx, hB, hT, hρ, hWag⟩
  · exact freeFirstBorderDataAt_of_inputs (d := s) hp hW0 E B1 σ B₁ B₂ hps hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hinterior B₁ hps hps hch₁ x hx, hB, hT, hρ, hWag⟩
  · have hpt₁ : p + w ≤ O₂.mate.e 0 - s - 1 := by omega
    exact freeFirstBorderDataAt_of_inputs (d := s) hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hlast B₁ hpt₁ hps hB₁L hch₁ x hx, hB, hT, hρ, hWag⟩

/-- **The same in the vocabulary of `Windows.Setting`** (the source `St.O₁`, the mate `St.O₂`,
the prime `f` of span `s = p + w`). -/
theorem freeFirstBorderDataAt_of_setting {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧} (St : Windows.Setting p w s f P₁ P₂)
    (hsa : s < St.O₂.a 1) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    -- the head sum of the mate border (`hmate`)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₂ + 1) (St.O₂.a 1 - 1) s)
        (hpt : p + w ≤ St.O₂.a 1 - 1) (hps : p + w ≤ s), B₂.L = Prof.properPaddedInverse P₂ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard St.O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₂.headSum p w hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    -- the head sums of the source border, by shape (`hsrc`)
    (Hfirst : ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1) (St.O₁.a 1 - 1) s)
        (hpt : p + w ≤ St.O₁.a 1 - 1) (hps : p + w ≤ s), B₁.L = Prof.properPaddedInverse P₁ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard St.O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x)
    (Hinterior : ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (s + 1) s s)
        (hpt : p + w ≤ s) (hps : p + w ≤ s),
      (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
          (CYl IYl CYr IYr : Finset (Fin (s + 1))),
        k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
          IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x)
    (Hlast : ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1)
          (St.O₂.mate.e 0 - s - 1) s) (hpt : p + w ≤ St.O₂.mate.e 0 - s - 1) (hps : p + w ≤ s),
        B₁.L = antiT (Prof.properPaddedInverse P₁) →
      (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
          (CYk IYk : Finset (Fin (s + 1))),
        St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = (E.T 1 + E.T (-1)) *ᵥ x) :
    FreeFirstBorderDataAt f S (St.O₂.mate.e 0) p E B1 σ :=
  freeFirstBorderDataAt_of_source St.hf St.hfs St.hs St.hd St.O₁ St.O₂ St.hM St.hMne St.hP hsa
    St.hp hsw hW0 E B1 σ P hw0 hfP hfe hc hcL hr hS ε hPf hspan hB hT hρ hWag Hmate Hfirst
    Hinterior Hlast

end SkewRestorationClock.Cell
