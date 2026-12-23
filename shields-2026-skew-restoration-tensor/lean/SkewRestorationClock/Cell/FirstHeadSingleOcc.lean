/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadSingleOcc.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.FirstHeadAssembly
import SkewRestorationClock.Cell.PoleExpUnsat

/-!
# The single-signature first head with the counts over the colors that occur

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`), «The end inclusions for ribbon outers» (`lem:unique-end`): "the owning list has
`m + 1` and the other `m`".

`firstHeadBetween_single_occ` is `firstHeadBetween_single` with the count hypotheses of the owning
color `E₀` only: `E₀` starts at `c` in the first head (`hPc`) and the total drop
`∑ HT + 1 = ∑ H0P` holds for it (`hdrop`); every other color has `∑ HT = ∑ H0P` (`hoth`); no color
starts at `c` in the terminal head (`hTc`).  The all-colors form of `firstHeadBetween_single`
(`∀ E, E.b = d → HP.start E.s c = 1`) is unsatisfiable (`hPc_unsat`); here the number of starts at
`c` of each color is `0` or `1` and is `1` only for the owning color (`colorStart_unique`), which gives
the uniform count `∑ HT + HP.start c = ∑ H0P + HT.start c` (`hdropGen`) used by `hcount_gen`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

/-- The start indicator depends on the color only up to association. -/
theorem start_of_associated {w : ℕ} (h : HeadBoard w) {s s' : Lambda} (hA : Associated s s')
    (x : ℕ) : h.start s x = h.start s' x := by
  classical
  have : ColorStart h.e s x ↔ ColorStart h.e s' x := by
    constructor
    · rintro ⟨k, P, hP, hx⟩; exact ⟨k, P, hA.symm.trans hP, hx⟩
    · rintro ⟨k, P, hP, hx⟩; exact ⟨k, P, hA.trans hP, hx⟩
  unfold HeadBoard.start
  by_cases hc : ColorStart h.e s x
  · rw [if_pos hc, if_pos (this.mp hc)]
  · rw [if_neg hc, if_neg (fun h' => hc (this.mpr h'))]

section Occ

variable {w : ℕ}

/-- **The count of the first head from the drop with the start at `c`.** -/
theorem hcount_gen {w c : ℕ} (hc : c ≤ w) (P T Q : ℕ → ℤ)
    (hlt : ∀ x, x < c → P x = T x) (hPz : ∀ x, c < x → P x = 0) (hTz : ∀ x, c < x → T x = 0)
    (hdrop : ∑ x ∈ range (w + 1), T x + P c = ∑ x ∈ range (w + 1), Q x + T c) :
    ∑ x ∈ range (w + 1), P x = ∑ x ∈ range (w + 1), Q x := by
  have hsplit : ∀ f : ℕ → ℤ, (∀ x, c < x → f x = 0) →
      ∑ x ∈ range (w + 1), f x = ∑ x ∈ range c, f x + f c := by
    intro f hf
    rw [← Finset.sum_range_succ]
    symm
    refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun x hx hx' => ?_
    apply hf
    simp only [Finset.mem_range] at hx hx'
    omega
  rw [hsplit T hTz] at hdrop
  rw [hsplit P hPz, Finset.sum_congr rfl fun x hx => hlt x (Finset.mem_range.mp hx)]
  linarith

theorem firstHeadBetween_single_occ {m a b : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} (hbm : b + w = m)
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (ca : IsCut L a) (caw : IsCut L (a + (w + 1))) (cb : IsCut L b)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1)))
    (HP HT H0P HM : HeadBoard w) (u v uM vM : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1)
    (huM : constantCoeff uM = 1) (hvM : constantCoeff vM = 1)
    (hBp : blk (projOp m L jtSeries) a a (w + 1) = mulMat w u * HP.L * mulMat w v)
    (hBt : blk (projOp m L jtSeries) b b (w + 1) = mulMat w u * HT.L * mulMat w v)
    (hA0 : blk (projOp m L jtSeries) 0 0 (w + 1) = mulMat w u * H0P.L * mulMat w v)
    (Bm Am Y Yt : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hBm : Bm = mulMat w uM * HM.L * mulMat w vM)
    {d c : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hW : constantCoeff (boardW m L jtSeries) ≠ 0)
    (hfree : ∀ x, rhoRow w (boardW m L jtSeries) ⬝ᵥ x = 0 →
      blk (projOp m L jtSeries) a a (w + 1) *ᵥ x = blk (projOp m L jtSeries) b b (w + 1) *ᵥ x)
    (hAp : ∀ j, blk (projOp m L jtSeries) 0 0 (w + 1) 0 j = 0) (hAm : ∀ j, Am 0 j = 0)
    (hY0 : ∀ j, Y 0 j = 0)
    (hp : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) a a (w + 1) 0) + (1 : LambdaField) • Y)
    (hm : Bm - Am = Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (Bm 0) +
      (-1 : LambdaField) • Y)
    (hT : blk (projOp m L jtSeries) b b (w + 1) = blk (projOp m L jtSeries) 0 0 (w + 1) +
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
        (blk (projOp m L jtSeries) b b (w + 1) 0) + Yt)
    (hYtup : ∀ x y : Fin (w + 1), (x : ℕ) + d < (y : ℕ) → Yt x y = 0)
    (hcorner : blk (projOp m L jtSeries) a a (w + 1) 0 (Fin.last w) =
      blk (projOp m L jtSeries) b b (w + 1) 0 (Fin.last w))
    (hpolar : ∀ u' x : LambdaField⟦X⟧,
      2 * Matrix.trace (mulMat w u' * Y * mulMat w x * Y) =
        Matrix.trace ((mulMat w x * mulMat w (act (blk (projOp m L jtSeries) a a (w + 1) - Bm) u') +
            mulMat w u' * mulMat w (act (blk (projOp m L jtSeries) a a (w + 1) - Bm) x)) * Y) -
          fapp (blk (projOp m L jtSeries) a a (w + 1) 0 - Bm 0) (x * act Y u'))
    (hcomm : ∀ u' x : LambdaField⟦X⟧,
      ((blk (projOp m L jtSeries) a a (w + 1) - Bm) * mulMat w (act Y x) -
          mulMat w (act Y x) * (blk (projOp m L jtSeries) a a (w + 1) - Bm)) *ᵥ coeffVec w u' =
        ((blk (projOp m L jtSeries) a a (w + 1) - Bm) * mulMat w (act Y u') -
          mulMat w (act Y u') * (blk (projOp m L jtSeries) a a (w + 1) - Bm)) *ᵥ coeffVec w x)
    (hrowP : ∀ y : Fin (w + 1), d < (y : ℕ) → HP.L 0 y = 0)
    (hrowM : ∀ y : Fin (w + 1), d < (y : ℕ) → HM.L 0 y = 0)
    (hrd : blk (projOp m L jtSeries) a a (w + 1) 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((blk (projOp m L jtSeries) 0 0 (w + 1) - Am) *ᵥ mono w w) c)
    (hpivc : ((blk (projOp m L jtSeries) 0 0 (w + 1) - Am) *ᵥ mono w w) ⟨c, by omega⟩ =
      -(blk (projOp m L jtSeries) a a (w + 1) 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩))
    (hy1 : (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (E₀ : PoleExp) (hE₀ : (E₀.b : ℕ) = d)
    (hPc : HP.start E₀.s c = 1)
    (hdrop : ∑ x ∈ range (w + 1), HT.start E₀.s x + 1 = ∑ x ∈ range (w + 1), H0P.start E₀.s x)
    (hoth : ∀ E : PoleExp, (E.b : ℕ) = d → ¬ Associated E.s E₀.s →
      ∑ x ∈ range (w + 1), HT.start E.s x = ∑ x ∈ range (w + 1), H0P.start E.s x)
    (hTc : ∀ E : PoleExp, (E.b : ℕ) = d → HT.start E.s c = 0)
    (hzero0 : ∀ E : PoleExp, (E.b : ℕ) = d → HP.start E.s 0 = H0P.start E.s 0) :
    FirstHeadBetween C I a b w hbm hw0 hws := by
  have hdw : d < w + 1 := by omega
  -- the matrix form of `eq:free-first`
  obtain ⟨col, hcol⟩ := matrix_form_of_free hW
    (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) b b (w + 1))
    (fun x hx => by rw [Matrix.sub_mulVec, hfree x hx, sub_self])
  -- the first rows of the gauged first heads vanish above `d`
  have hrzP : ∀ k : Fin (w + 1), d < (k : ℕ) →
      blk (projOp m L jtSeries) a a (w + 1) 0 k = 0 := fun k hk => by
    rw [hBp]; exact gauged_row0_zero u v HP.L d hrowP k hk
  have hrzM : ∀ k : Fin (w + 1), d < (k : ℕ) → Bm 0 k = 0 := fun k hk => by
    rw [hBm]; exact gauged_row0_zero uM vM HM.L d hrowM k hk
  have hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      blk (projOp m L jtSeries) a a (w + 1) 0 k - Bm 0 k = 0 := fun k hk => by
    rw [hrzP k hk, hrzM k hk, sub_zero]
  -- the entries of `Y` above `d`
  have hup : ∀ x y : Fin (w + 1), (x : ℕ) + d < (y : ℕ) → Y x y = 0 :=
    upper_zero_above (blk (projOp m L jtSeries) a a (w + 1) - Bm) Y (by omega)
      (fun k hk => by rw [Matrix.sub_apply]; exact hrz k hk) hY0 hpolar
  -- the decompositions of the first head and the terminal head over the initial head
  have hBdec : blk (projOp m L jtSeries) a a (w + 1) =
      blk (projOp m L jtSeries) 0 0 (w + 1) +
        Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧))
          (blk (projOp m L jtSeries) a a (w + 1) 0) + Y := by
    ext i j
    have h := congrFun (congrFun hp i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, one_mul] at h ⊢
    linear_combination h
  have hlastcol : ∀ x : Fin (w + 1), (x : ℕ) + d < w →
      (blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) b b (w + 1)) x
        (Fin.last w) = 0 := fun x hx =>
    last_col_diff_zero _ _ _ Y Yt _ _ hBdec hT hup hYtup hcorner x hx
  -- the counts of starts
  have hdropGen : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ x ∈ range (w + 1), HT.start E.s x + HP.start E.s c =
        ∑ x ∈ range (w + 1), H0P.start E.s x + HT.start E.s c := by
    intro E hb
    by_cases hA : Associated E.s E₀.s
    · have e1 : ∑ x ∈ range (w + 1), HT.start E.s x = ∑ x ∈ range (w + 1), HT.start E₀.s x :=
        Finset.sum_congr rfl fun x _ => start_of_associated HT hA x
      have e2 : ∑ x ∈ range (w + 1), H0P.start E.s x = ∑ x ∈ range (w + 1), H0P.start E₀.s x :=
        Finset.sum_congr rfl fun x _ => start_of_associated H0P hA x
      have e3 := start_of_associated HP hA c
      have e4 := start_of_associated HT hA c
      have e5 := hTc E₀ hE₀
      omega
    · have hP0 : HP.start E.s c = 0 := by
        rcases headBoard_start_cases HP E.s c with h0 | h1
        · exact h0
        · exact absurd (colorStart_unique ((start_eq_one_iff HP E.s c).mp h1)
            ((start_eq_one_iff HP E₀.s c).mp hPc)) hA
      have := hoth E hb hA
      have := hTc E hb
      omega
  have hcount : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ x ∈ range (w + 1), HP.start E.s x = ∑ x ∈ range (w + 1), H0P.start E.s x := by
    intro E hb
    refine hcount_gen (w := w) (c := c) (by omega) (fun x => HP.start E.s x)
      (fun x => HT.start E.s x) (fun x => H0P.start E.s x) ?_ ?_ ?_ (hdropGen E hb)
    · intro x hx
      refine starts_first_terminal_of_free HP HT u v hu hv E d hb hW col ?_ ?_ x (by omega)
      · rw [← hBp, ← hBt]; exact hcol
      · intro x' hx'
        rw [← hBp, ← hBt]; exact hlastcol x' hx'
    · intro x hx
      classical
      unfold HeadBoard.start
      rw [if_neg]
      intro hcs
      have := colorStart_lt HP E.hs hcs
      omega
    · intro x hx
      classical
      unfold HeadBoard.start
      rw [if_neg]
      intro hcs
      have := colorStart_lt HT E.hs hcs
      omega
  -- the `d`-diagonal of `Y`
  have hdiag : ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → Y i j = 0 := by
    refine diag_zero_of_counts HP HM H0P u v uM vM hu hv huM hvM d hd hdw hrowP hrowM Y hY0 ?_ ?_
      hcount hzero0 ?_
    · rw [← hBp, ← hA0]; exact hp
    · intro u' x
      rw [← hBp, ← hBm]; exact hpolar u' x
    · intro j
      rw [← hA0]; exact hAp j
  have hlow := first_head_lower_of_diag (blk (projOp m L jtSeries) a a (w + 1)) Bm
    (blk (projOp m L jtSeries) 0 0 (w + 1)) Am Y hcd hc hd hAp hAm hY0 hp hm hrz hrd hpiv0 hpivc
    hy1 hdiag hcomm hpolar
  exact firstHeadBetween_of_lower hbm he hweak hL h0 hlast hw0 hws c0 cH0 ca caw cb Y hp hlow hfree


end Occ

end SkewRestorationClock.Cell
