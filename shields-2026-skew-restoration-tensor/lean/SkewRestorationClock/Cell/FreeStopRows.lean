/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopData
import SkewRestorationClock.Cell.FreeStopBoards
import SkewRestorationClock.Cell.EdgeRowsBoards

/-!
# `lem:free-stop` with the receiving cut only in the rows `1, …, w`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`): the identity `eq:free-edge` is used modulo `𝕂 e`, so the cut after
the receiving head enters only through its rows `1, …, w`.

* `EdgeCutSet.toW3`: the four cuts of `EdgeCutSet` give `EdgeCutSet3W`.
* `lem_free_stop_boards_row`: `lem_free_stop_boards` with `EdgeCutSet3W` at each edge.
* `lem_free_stop_of_boards_row`: the same with the variations of `Ribbon.exists_variation`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

variable {w : ℕ}

theorem EdgeCutSet.toW3 {m s a : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (h : EdgeCutSet L w s a) : EdgeCutSet3W L w s a :=
  ⟨h.s_cut, h.a_cut, fun i k h1 h2 h3 =>
    (edgeCutsAt (w := w) (s := s) (a := a) 0 h).1.row i k (by omega) h2 h3⟩

/-- **`lem:free-stop` with `eq:free-edge` produced from the boards.**  The heads `B_j^±` are the
principal projection blocks of the mate boards `L_H`, `antiT L_H` at the windows `j s`; the source
heads at the same windows are `A_± + e g_j^±` with the paired first rows equal to those of the
mate (`hsrc`); the cuts of the four boards at `s` and `j s`, and the no-later-input of the rows `1, …, w` of the window `(j + 1) s`, are `EdgeCutSet3W`; the
minus read decomposes as `B_j^- - A^- = e f_j^- - X_j` (`lem:enter`). -/
theorem lem_free_stop_boards_row {m s d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hwin : ∀ j, 1 ≤ j → j ≤ k → j * s + (w + 1) ≤ m + 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : DerL, IsVariation D m jtSeries
      ((X : LambdaField⟦X⟧) ^ k))
    (cF : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LF w s (j * s))
    (cG : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LF) w s (j * s))
    (cH : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LH w s (j * s))
    (cK : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LH) w s (j * s))
    (hEA1 : E.A 1 = Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (hsrc : ∀ j, 1 ≤ j → j ≤ k → ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m LF jtSeries) (j * s) (j * s) (w + 1) =
        E.A 1 + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT LF) jtSeries) (j * s) (j * s) (w + 1) =
        E.A (-1) + Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0 +
        Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0 = gp + gm)
    (hm : ∀ j, 1 ≤ j → j ≤ k → Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) -
        E.A (-1) = Matrix.vecMulVec (e0 w)
          (Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0) -
        devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j ≤ k → ∀ u x : LambdaField⟦X⟧,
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
    (hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin (w + 1), d < (i : ℕ) →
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
  refine lem_free_stop_data (d := d) (c := c) (k := k) hcd hc hk hW E
    (fun j => Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1))
    (fun j => Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1))
    hAp hAm hpolar hrz hrd hfreeP hfreeM hcornerP hcornerM ?_ hstop
  intro j h1 h2
  obtain ⟨gpn, gmn, sPn, sMn, hn⟩ := hsrc (j + 1) (by omega) (by omega)
  obtain ⟨gpc, gmc, sPc, sMc, hc'⟩ := hsrc j h1 (by omega)
  obtain ⟨gp1, gm1, sP1, sM1, h1'⟩ := hsrc 1 le_rfl (by omega)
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
  have key := free_edge_of_boards_row (s := s) (a := j * s) hF hH h0F h0H hlastF hlastH hχ hws hwa
    (cF j h1 h2) (cG j h1 h2) (cH j h1 h2) (cK j h1 h2) hs1 hvar (E.A 1) (E.A (-1))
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
    (decm _ _ _ hm1) sPn sPc sP1 sMn sMc sM1 hn hc' h1' (mono w d) (mono w w)
  simp only [one_mul, e]
  exact key


set_option linter.style.longLine false in
/-- **`lem:free-stop` from the boards, with the variations of `Ribbon.exists_variation`.** -/
theorem lem_free_stop_of_boards_row {m s d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hwin : ∀ j, 1 ≤ j → j ≤ k → j * s + (w + 1) ≤ m + 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (cF : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LF w s (j * s))
    (cG : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LF) w s (j * s))
    (cH : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W LH w s (j * s))
    (cK : ∀ j, 1 ≤ j → j < k → EdgeCutSet3W (antiT LH) w s (j * s))
    (hEA1 : E.A 1 = Operators.blk (projOp m LH jtSeries) 0 0 (w + 1))
    (hEAm : E.A (-1) = Operators.blk (projOp m (antiT LH) jtSeries) 0 0 (w + 1))
    (hsrc : ∀ j, 1 ≤ j → j ≤ k → ∃ gp gm : Fin (w + 1) → LambdaField,
      Operators.blk (projOp m LF jtSeries) (j * s) (j * s) (w + 1) =
        E.A 1 + Matrix.vecMulVec (e0 w) gp ∧
      Operators.blk (projOp m (antiT LF) jtSeries) (j * s) (j * s) (w + 1) =
        E.A (-1) + Matrix.vecMulVec (e0 w) gm ∧
      Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1) 0 +
        Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0 = gp + gm)
    (hm : ∀ j, 1 ≤ j → j ≤ k → Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) -
        E.A (-1) = Matrix.vecMulVec (e0 w)
          (Operators.blk (projOp m (antiT LH) jtSeries) (j * s) (j * s) (w + 1) 0) -
        devOf (E.A 1) (Operators.blk (projOp m LH jtSeries) (j * s) (j * s) (w + 1)))
    (hAp : ∀ j, E.A 1 0 j = 0) (hAm : ∀ j, E.A (-1) 0 j = 0)
    (hpolar : ∀ j, 1 ≤ j → j ≤ k → ∀ u x : LambdaField⟦X⟧,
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
    (hrz : ∀ j, 1 ≤ j → j ≤ k → ∀ i : Fin (w + 1), d < (i : ℕ) →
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
  lem_free_stop_boards_row hcd hc hk hs1 hwin hW E hF hH h0F h0H hlastF hlastH hχ
    (fun k hk1 hkm => by
      obtain ⟨D, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨D, hD⟩)
    cF cG cH cK hEA1 hEAm hsrc hm hAp hAm hpolar hrz hrd hfreeP hfreeM hcornerP hcornerM hstop

end SkewRestorationClock.Cell
