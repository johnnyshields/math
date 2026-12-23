/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopStartRef.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopStart
import SkewRestorationClock.Cell.FreeEdgeBoardsRef0

/-!
# `lem:free-stop` at a start, from the boards, with the source heads on the source's own initial block

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy» (`lem:free-stop`).

`lem_free_stop_boards_start_ref`, `lem_free_stop_of_boards_start_ref`: `lem_free_stop_boards_start` and
`lem_free_stop_of_boards_start` with `hsrc` (the source heads are the mate's initial blocks plus a first row)
replaced by `hsrcN` (they are the source's own initial blocks plus a first row), the four cuts at `w + 1`
the edge identity is `free_edge_of_boards_row_ref0`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

variable {w : ℕ}

theorem lem_free_stop_boards_start_ref {m s d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k)
    (hs1 : 1 ≤ s) (hwin : ∀ j, 1 ≤ j → j ≤ k → j * s + (w + 1) ≤ m + 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hcF : IsCut LF (w + 1)) (hcG : IsCut (antiT LF) (w + 1))
    (hcH : IsCut LH (w + 1)) (hcK : IsCut (antiT LH) (w + 1))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries
      ((X : LambdaField⟦X⟧) ^ k))
    (cF : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LF w s (j * s))
    (cG : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LF) w s (j * s))
    (cH : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LH w s (j * s))
    (cK : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LH) w s (j * s))
    (hEA1 : E.A 1 = Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (hsrcN : ∀ j, 1 ≤ j → j ≤ k → ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m LF jtSeries) (j * s) (j * s) (w + 1) =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT LF) jtSeries) (j * s) (j * s) (w + 1) =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0 +
        Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0 = gp + gm)
    (hm : ∀ j, 1 ≤ j → j ≤ k → Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) -
        E.A (-1) = Matrix.vecMulVec (e0 w)
          (Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0) -
        devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j < k → ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s)
          (w + 1)) * mulMat w x *
        devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) =
        Matrix.trace ((mulMat w x * mulMat w (act (Operators.blk (projOp m LH jtSeries) (j * s) (j * s)
            (w + 1) - Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) u) +
            mulMat w u * mulMat w (act (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
              Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) x)) *
          devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) -
          fapp ((Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
            Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) 0)
            (x * act (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) u))
    (hrz : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
        Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) 0 i = 0)
    (hrd : (Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) -
      Operators.blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) *ᵥ x = E.T 1 *ᵥ x)
    (hfreeM : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1) *ᵥ x = E.T (-1) *ᵥ x)
    (hcornerP : Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) 0 (Fin.last w) =
      E.T 1 0 (Fin.last w))
    (hcornerM : Operators.blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1) 0 (Fin.last w) =
      E.T (-1) 0 (Fin.last w))
    (hstop : devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (k * s) (k * s) (w + 1)) = 0) :
    (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1)) *ᵥ mono w w)
      ⟨c, by omega⟩ = 0 := by
  have hk : 1 ≤ k := by omega
  refine lem_free_stop_data_start (d := d) (c := c) (k := k) hcd hc hk2 hW E
    (fun j => Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))
    (fun j => Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1))
    hAp hAm hpolar hrz hrd hfreeP hfreeM hcornerP hcornerM ?_ hstop
  intro j h1 h2
  obtain ⟨gpn, gmn, sPn, sMn, hn⟩ := hsrcN (j + 1) (by omega) (by omega)
  obtain ⟨gpc, gmc, sPc, sMc, hc'⟩ := hsrcN j h1 (by omega)
  obtain ⟨gp1, gm1, sP1, sM1, h1'⟩ := hsrcN 1 le_rfl (by omega)
  have e : (j + 1) * s = j * s + s := by ring
  have hwa : j * s + s + (w + 1) ≤ m + 1 := by rw [← e]; exact hwin (j + 1) (by omega) (by omega)
  have hws : s + (w + 1) ≤ m + 1 := by have := hwin 1 le_rfl (by omega); omega
  rw [e] at sPn sMn hn
  rw [one_mul] at sP1 sM1 h1'
  have hmn := hm (j + 1) (by omega) (by omega)
  have hmc := hm j h1 (by omega)
  have hm1 := hm 1 le_rfl (by omega)
  rw [e] at hmn
  rw [one_mul] at hm1
  have dec : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField),
      B = A + Matrix.vecMulVec (e0 w) (B 0) + devOf A B := by
    intro A B
    unfold devOf
    rw [coeffVec_one_eq_e0_data]
    abel
  have decm : ∀ (A B : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) (X : Matrix _ _ LambdaField),
      B - A = Matrix.vecMulVec (e0 w) (B 0) - X → B = A + Matrix.vecMulVec (e0 w) (B 0) - X := by
    intro A B X h
    calc B = A + (B - A) := by abel
      _ = A + (Matrix.vecMulVec (e0 w) (B 0) - X) := by rw [h]
      _ = A + Matrix.vecMulVec (e0 w) (B 0) - X := by abel
  have key := free_edge_of_boards_row_ref0 (s := s) (a := j * s) (d := d) hF hH h0F h0H hlastF hlastH hχ hws hwa
    (cF j h1 h2) (cG j h1 h2) (cH j h1 h2) (cK j h1 h2) hs1 hvar (E.A 1) (E.A (-1))
    (Operators.blk (projOp m LF jtSeries) 0 0 (w + 1))
    (Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1))
    (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s + s) (j * s + s) (w + 1)))
    (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) s s (w + 1)))
    (Operators.blk (projOp m LH jtSeries) (j * s + s) (j * s + s) (w + 1) 0)
    (Operators.blk (projOp m (antiT LH) jtSeries) (j * s + s) (j * s + s) (w + 1) 0)
    (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0)
    (Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0)
    (Operators.blk (projOp m LH jtSeries) s s (w + 1) 0)
    (Operators.blk (projOp m (antiT LH) jtSeries) s s (w + 1) 0)
    gpn gmn gpc gmc gp1 gm1 (dec _ _) (dec _ _) (dec _ _) (decm _ _ _ hmn) (decm _ _ _ hmc)
    (decm _ _ _ hm1) sPn sPc sP1 sMn sMc sM1 hn hc' h1' hEA1 hEAm rfl rfl hcF hcG hcH hcK
    (by omega) (mono w w)
  simp only [one_mul, e]
  exact key

set_option linter.style.longLine false in
theorem lem_free_stop_of_boards_start_ref {m s d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk2 : 2 ≤ k)
    (hs1 : 1 ≤ s) (hwin : ∀ j, 1 ≤ j → j ≤ k → j * s + (w + 1) ≤ m + 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hcF : IsCut LF (w + 1)) (hcG : IsCut (antiT LF) (w + 1))
    (hcH : IsCut LH (w + 1)) (hcK : IsCut (antiT LH) (w + 1))
    (cF : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LF w s (j * s))
    (cG : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LF) w s (j * s))
    (cH : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LH w s (j * s))
    (cK : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LH) w s (j * s))
    (hEA1 : E.A 1 = Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (hsrcN : ∀ j, 1 ≤ j → j ≤ k → ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m LF jtSeries) (j * s) (j * s) (w + 1) =
        Operators.blk (projOp m LF jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT LF) jtSeries) (j * s) (j * s) (w + 1) =
        Operators.blk (projOp m (antiT LF) jtSeries) 0 0 (w + 1) + Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0 +
        Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0 = gp + gm)
    (hm : ∀ j, 1 ≤ j → j ≤ k → Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) -
        E.A (-1) = Matrix.vecMulVec (e0 w)
          (Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0) -
        devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j < k → ∀ u x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u * devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s)
          (w + 1)) * mulMat w x *
        devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) =
        Matrix.trace ((mulMat w x * mulMat w (act (Operators.blk (projOp m LH jtSeries) (j * s) (j * s)
            (w + 1) - Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) u) +
            mulMat w u * mulMat w (act (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
              Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) x)) *
          devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) -
          fapp ((Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
            Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) 0)
            (x * act (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))) u))
    (hrz : ∀ j, 1 ≤ j → j < k → ∀ i : Fin (w + 1), d < (i : ℕ) →
      (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) -
        Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1)) 0 i = 0)
    (hrd : (Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) -
      Operators.blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1)) 0 ⟨d, by omega⟩ ≠ 0)
    (hfreeP : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) *ᵥ x = E.T 1 *ᵥ x)
    (hfreeM : ∀ x, rhoRow w W ⬝ᵥ x = 0 →
      Operators.blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1) *ᵥ x = E.T (-1) *ᵥ x)
    (hcornerP : Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1) 0 (Fin.last w) =
      E.T 1 0 (Fin.last w))
    (hcornerM : Operators.blk (projOp m (antiT LH) jtSeries) (1 * s) (1 * s) (w + 1) 0 (Fin.last w) =
      E.T (-1) 0 (Fin.last w))
    (hstop : devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (k * s) (k * s) (w + 1)) = 0) :
    (devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (1 * s) (1 * s) (w + 1)) *ᵥ mono w w)
      ⟨c, by omega⟩ = 0 :=
  lem_free_stop_boards_start_ref hcd hc hk2 hs1 hwin hW E hF hH h0F h0H hlastF hlastH hχ hcF hcG hcH hcK
    (fun k hk1 hkm => by
      obtain ⟨D, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨D, hD⟩)
    cF cG cH cK hEA1 hEAm hsrcN hm hAp hAm hpolar hrz hrd hfreeP hfreeM hcornerP hcornerM hstop

end SkewRestorationClock.Cell
