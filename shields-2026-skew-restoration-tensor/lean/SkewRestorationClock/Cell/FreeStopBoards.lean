/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopBoards.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.FreeStopData
import SkewRestorationClock.Cell.FreeFirstGenNone
import SkewRestorationClock.Ribbon.Letters

/-!
# `lem:free-stop` without the variation hypothesis, and the branch `X_1 = 0`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`, `prop:admission`): "If `X_1 = 0`, `eq:free-first` gives the admission
test."

* `lem_free_stop_of_boards`: `lem_free_stop_boards` with the existence of the variations
  `∂_{z^k}`, `1 ≤ k ≤ m` (`hvar`) discharged by `Ribbon.exists_variation`.  That hypothesis is not
  the paper's.
* `incl_of_positive_rows_eq`: if the positive rows of the first internal head are those of the
  initial head (`X_1 = 0`), the selection of the initial window is included in that of the head
  (`incl_of_lower` with `Y = 0`).
* `admission_of_free_rows_eq`: with `eq:free-first` for the first head and the windows of
  `lem:windows`, the cell admits a legal mark (`admission_of_free_incl`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

variable {w : ℕ}

set_option linter.style.longLine false in
/-- **`lem:free-stop` from the boards, with the variations of `Ribbon.exists_variation`.** -/
theorem lem_free_stop_of_boards {m s d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (hs1 : 1 ≤ s) (hwin : ∀ j, 1 ≤ j → j ≤ k → j * s + (w + 1) ≤ m + 1)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (E : EndHeads LambdaField w W)
    {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF)
    (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries))
    (cF : ∀ j, 1 ≤ j → j < k → EdgeCutSet LF w s (j * s))
    (cG : ∀ j, 1 ≤ j → j < k → EdgeCutSet (antiT LF) w s (j * s))
    (cH : ∀ j, 1 ≤ j → j < k → EdgeCutSet LH w s (j * s))
    (cK : ∀ j, 1 ≤ j → j < k → EdgeCutSet (antiT LH) w s (j * s))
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
  lem_free_stop_boards hcd hc hk hs1 hwin hW E hF hH h0F h0H hlastF hlastH hχ
    (fun k hk1 hkm => by
      obtain ⟨D, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨D, hD⟩)
    cF cG cH cK hEA1 hEAm hsrc hm hAp hAm hpolar hrz hrd hfreeP hfreeM hcornerP hcornerM hstop

/-- **`X_1 = 0`: the initial inclusion.**  If the positive rows of the head at the window `a` are
those of the initial head, the selection of the initial window is included in that of the head
(`incl_of_lower` with `Y = 0`, the first row of the initial block being zero). -/
theorem incl_of_positive_rows_eq {m a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L a)
    (caw : IsCut L (a + (w + 1)))
    (hrows : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp m L jtSeries) a a (w + 1) i j =
        Operators.blk (projOp m L jtSeries) 0 0 (w + 1) i j) :
    Incl w a hw0 hws C I := by
  have hA0 := proj_blk_first_row_zero hL h0 hw0 (by simpa using cH0)
  refine Ribbon.incl_of_lower he hweak hL h0 hw0 hws c0 cH0 ca caw 0 ?_ (fun x y _ => rfl)
  ext i j
  rw [coeffVec_one_eq_e0_data]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, e0, Matrix.smul_apply,
    Matrix.zero_apply, smul_zero, add_zero]
  by_cases hi : i = 0
  · subst hi; simp [hA0 j]
  · simp [Pi.single_apply, hi, hrows i hi j]

/-- **The two-free-heads case with `X_1 = 0`.**  The positive rows of the first head are the
initial ones, `eq:free-first` holds for the first head, the windows agree: the cell admits a legal
mark. -/
theorem admission_of_free_rows_eq {n k : ℕ} (Pm : Profile n) (Q : Profile k) (hk : 1 ≤ k)
    {a b p : ℕ} (hp : 2 ≤ p) (hw : w < p) (hb : p ≤ b) (hbm : b + w = Prof.span Pm)
    (hw0 : 0 + (w + 1) ≤ Prof.span Pm + 1) (hws : a + (w + 1) ≤ Prof.span Pm + 1)
    (c0 : IsCut (Prof.properPaddedInverse Pm) 0)
    (cH0 : IsCut (Prof.properPaddedInverse Pm) (0 + (w + 1)))
    (ca : IsCut (Prof.properPaddedInverse Pm) a)
    (caw : IsCut (Prof.properPaddedInverse Pm) (a + (w + 1)))
    (cb : IsCut (Prof.properPaddedInverse Pm) b)
    (hrows : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j,
      Operators.blk (projOp (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) a a (w + 1) i j =
        Operators.blk (projOp (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) 0 0
          (w + 1) i j)
    (hfree : ∀ x, rhoRow w (boardW (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) a a (w + 1) *ᵥ
        x = Operators.blk (projOp (Prof.span Pm) (Prof.properPaddedInverse Pm) jtSeries) b b
          (w + 1) *ᵥ x)
    (hconn : SkewGluing.IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0' : IsCut (Prof.properPaddedInverse Q) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hWA : Windows.WindowsAgree p Q.cells Pm.cells) :
    AdmitsLegalMark p w Q.cells := by
  obtain ⟨e, he, hweak⟩ := Windows.exists_sorted_weak_pairing
    (Prof.isPaddedInverse_properPaddedInverse Pm)
  exact admission_of_free_incl Pm Q hk hp hw hb hbm hw0 hws ca caw cb
    (incl_of_positive_rows_eq he hweak (Prof.isPaddedInverse_properPaddedInverse Pm)
      (Prof.properPadded_zero_notMem Pm) hw0 hws c0 cH0 ca caw hrows) hfree hconn hspan c0' cp hWA

end SkewRestorationClock.Cell
