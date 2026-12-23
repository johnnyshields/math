/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadAssembly.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.CountsGlue
import SkewRestorationClock.Cell.StartsFirstTerminal
import SkewRestorationClock.Cell.TwoStarts

/-!
# The first internal head lies between its actual caps: a singly occurring largest signature

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `prop:admission`, the case of two free first heads with a largest signature that occurs
once): the argument from `eq:free-first`, `eq:pivot`, `lem:free-stop` and the count of starts to the
inclusion of the first internal head between the initial and terminal heads.

`firstHeadBetween_single` is the statement of record of that argument.  Its hypotheses are listed
in the docstring.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix
  Finset

variable {K : Type*} [Field K] {w : ℕ}

/-- **A matrix that vanishes on `R_0 = ker ρ` is `col · ρ`.** -/
theorem matrix_form_of_free {W : K⟦X⟧} (hW : constantCoeff W ≠ 0)
    (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ x, rhoRow w W ⬝ᵥ x = 0 → M *ᵥ x = 0) :
    ∃ col : Fin (w + 1) → K, M = Matrix.vecMulVec col (rhoRow w W) := by
  set v : Fin (w + 1) → K := (constantCoeff W)⁻¹ • mono w w with hv
  have hρv : rhoRow w W ⬝ᵥ v = 1 := by
    rw [hv, dotProduct_smul, rhoRow_mono_top, smul_eq_mul, inv_mul_cancel₀ hW]
  refine ⟨M *ᵥ v, ?_⟩
  ext i j
  have hx : rhoRow w W ⬝ᵥ (Pi.single j (1 : K) - (rhoRow w W j) • v) = 0 := by
    rw [dotProduct_sub, dotProduct_smul, hρv]
    simp [dotProduct_single]
  have := congrFun (h _ hx) i
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply, Matrix.mulVec_single_one, Matrix.col_apply] at this
  simp only [Matrix.vecMulVec_apply]
  linear_combination this

/-- **`prop:admission`, two free first heads, a largest signature that occurs once: the first
internal head lies between its actual caps.**

Setting: a board `L` over `Frac Λ` with selection `(C, I)`, sorted pairing `e`, `m = b + w`, the
head at the window `a` (the first internal window `p`), the terminal window `b = m - w` and the
initial window `0`; `HP`, `HT`, `H0P`, `HM` are the heads (`HeadBoard`) of the plus reading at `a`,
`b`, `0` and of the minus reading at `a`, with the gauges `u, v` (plus) and `uM, vM` (minus) of
`eq:operators`.  The span of the signature is `d`, `c = w - d`.

Hypotheses (all named):
* `eq:free-first` (`hfree`: `B_a x = T x` for `ρ x = 0`) and `hW : W(0) ≠ 0` for `W = boardW`.
  Its producer `Cell.freeFirstEq_of_sum` is itself conditional: it takes the identity
  `B_1^σ x + T_{-σ} x = (T_+ + T_-) x` on `R_0` (the first head plus the opposite terminal action
  is the common paired sum of the terminal actions), which comes from the congruence of
  `lem:cell-blocks` and is not discharged here;
* the output of `lem:enter` at the windows `a` and `b` (`Operators.lem_enter_mate`): the deviations
  `Y`, `Yt` (`hY0`, `hp`, `hm`, `hT`, `hpolar`), the zero first rows of the initial heads (`hAp`,
  `hAm`), the vanishing of `Yt` above the displacement `d` (`hYtup`, `upper_zero_above` at the
  terminal window) and the equal corners `f_w = g_w` (`hcorner`);
* the first-row signature calculation: the bare first rows of `HP`, `HM` vanish above `d`
  (`hrowP`, `hrowM`), `r_d ≠ 0` (`hrd`), `Vz (D e_w) c` and `[z^c] D e_w = -r_d` (`hpiv0`, `hpivc`:
  `Cell.pivot_of_first_rows`);
* `lem:free-stop` (`hy1`: `[z^c] Y e_w = 0`, `Cell.lem_free_stop`);
* the count of starts for each color `E` of span `d`: the total drop `∑ HT + 1 = ∑ H0P`
  (`hdrop`: `mate_total_drop` and `Cell.sum_drop_of_totalDrop`), a start of the first head at `c`
  and none of the terminal head (`hPc`, `hTc`: the owner and the terminal copy), and equal
  indicators at the local position `0` (`hzero0`);
* the cuts of `L` at `0`, `w + 1`, `a`, `a + w + 1`, `b`.

Conclusion: `FirstHeadBetween C I a b w`: `Incl w a` (initial rows among the rows of the head,
columns of the head among the initial columns with `0`) and the terminal inclusions. -/
theorem firstHeadBetween_single {m a b : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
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
    (hdrop : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ x ∈ range (w + 1), HT.start E.s x + 1 = ∑ x ∈ range (w + 1), H0P.start E.s x)
    (hPc : ∀ E : PoleExp, (E.b : ℕ) = d → HP.start E.s c = 1)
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
  have hcount : ∀ E : PoleExp, (E.b : ℕ) = d →
      ∑ x ∈ range (w + 1), HP.start E.s x = ∑ x ∈ range (w + 1), H0P.start E.s x := by
    intro E hb
    refine hcount_of_drop (w := w) (c := c) (by omega) (fun x => HP.start E.s x)
      (fun x => HT.start E.s x) (fun x => H0P.start E.s x) ?_ (hPc E hb) (hTc E hb) ?_ ?_
      (hdrop E hb)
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

end SkewRestorationClock.Cell
