/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStopPair.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeStopMirror

/-!
# The initial inclusion for a general pair of boards

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`, two free first heads), `lem:enter`, `lem:lower-entry`, `lem:include`.

`EnterBoardData m w s` bundles the board-level hypotheses of `Operators.lem_enter_mate` at the first
internal window `s` for a source board `LF` and a mate board `LH`: the padded inverses, the cuts of
the four boards at `s`, `s + w + 1`, `w + 1`, the four source inclusions of `lem:include` at the
window, the common terminal value `χ`.  The variations of `lem:enter` are not an input
(`Ribbon.exists_variation`).

* `enter_of_data`: the output of `lem:enter` at the window `s`.
* `incl_mate_zero_row`: absence or two unit signatures (the first rows of the two first heads
  agree): `Incl w s` for the mate, from `eq:polar` alone.
* `incl_mate_unit`: a single unit signature: the `d = 0` diagonal is the conclusion of
  `lem:unique-end` (`hUE`).
* `incl_mate_single`: a single greatest signature `d > 0`: the first rows of the differences of the
  heads at `s` and at the mirror window end at `d`, and `hUE` is the `d`-diagonal.

`hUE` is the statement `UniqueEndDiag`: every deviation `Y` of `lem:enter` has zero `d`-diagonal.
Its producers are `Operators.unique_end_diag_zero_of_starts` and `Cell.diag_zero_of_counts` (the
counts of starts of the colors of span `d`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing PowerSeries Matrix SkewRestorationClock.Operators

/-- The board-level hypotheses of `lem:enter` at the window `s` for a source board `LF` and a mate
board `LH` (`Operators.lem_enter_mate`, without the variations). -/
structure EnterBoardData (m w s : ℕ) where
  LF : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField
  LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField
  CF : Finset (Fin (m + 1))
  IF : Finset (Fin (m + 1))
  CH : Finset (Fin (m + 1))
  IH : Finset (Fin (m + 1))
  hF : IsPaddedInverse (mulMat m jtSeries) LF CF IF
  hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH
  h0F : 0 ∉ CF
  h0H : 0 ∉ CH
  hlastF : Fin.last m ∉ IF
  hlastH : Fin.last m ∉ IH
  hχ : coeff m (valueV m LF jtSeries) = coeff m (valueV m LH jtSeries)
  hws : s + (w + 1) ≤ m + 1
  cF1 : IsCut LF s
  cF2 : IsCut LF (s + (w + 1))
  cF0 : IsCut LF (w + 1)
  cG1 : IsCut (antiT LF) s
  cG2 : IsCut (antiT LF) (s + (w + 1))
  cG0 : IsCut (antiT LF) (w + 1)
  cH1 : IsCut LH s
  cH2 : IsCut LH (s + (w + 1))
  cH0 : IsCut LH (w + 1)
  cK1 : IsCut (antiT LH) s
  cK2 : IsCut (antiT LH) (s + (w + 1))
  cK0 : IsCut (antiT LH) (w + 1)
  hIp : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ IF) ⊆
    Finset.univ.filter fun j => winEmb s w hws j ∈ IF
  hCp : (Finset.univ.filter fun j => winEmb s w hws j ∈ CF) ⊆
    insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF)
  hIm : (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈ CF.map Fin.revPerm.toEmbedding) ⊆
    Finset.univ.filter fun j => winEmb s w hws j ∈ CF.map Fin.revPerm.toEmbedding
  hCm : (Finset.univ.filter fun j => winEmb s w hws j ∈ IF.map Fin.revPerm.toEmbedding) ⊆
    insert 0 (Finset.univ.filter fun j => winEmb 0 w (by omega) j ∈
      IF.map Fin.revPerm.toEmbedding)
  hs1 : 1 ≤ s

/-- **`lem:enter` at the window `s`** for the heads of the mate board. -/
theorem enter_of_data {m w s : ℕ} (D : EnterBoardData m w s) :
    ∃ Y, EnterOut m w s D.LH Y := by
  obtain ⟨Y, h1, h2, h3, h4, h5⟩ := lem_enter_mate D.hF D.hH D.h0F D.h0H D.hlastF D.hlastH D.hχ
    D.hws D.cF1 D.cF2 D.cF0 D.cG1 D.cG2 D.cG0 D.cH1 D.cH2 D.cH0 D.cK1 D.cK2 D.cK0 D.hIp D.hCp
    D.hIm D.hCm D.hs1 (fun k hk1 hkm => by
      obtain ⟨Dk, hD⟩ := Ribbon.exists_variation m k hk1 hkm
      exact ⟨Dk, hD⟩)
  exact ⟨Y, h1, h2, h3, h4, h5⟩

/-- **The `d`-diagonal of `lem:unique-end`**: every deviation of `lem:enter` at the window `s` of
the mate board has zero `d`-diagonal. -/
def UniqueEndDiag {m w s : ℕ} (D : EnterBoardData m w s) (d : ℕ) : Prop :=
  ∀ Y, EnterOut m w s D.LH Y → ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → Y i j = 0

variable {m w s : ℕ}

/-- **Absence or two unit signatures: the inclusion at the first internal head.** -/
theorem incl_mate_zero_row (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hr0 : ∀ j, Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 j =
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 j) :
    Incl w s hw0 D.hws D.CH D.IH := by
  obtain ⟨Y, hY⟩ := enter_of_data D
  exact incl_of_enterOut_zero_row D.hH D.h0H hw0 D.hws (by simpa using D.cH0) D.cH1 D.cH2 hY hr0

/-- **A single unit signature: the inclusion at the first internal head.** -/
theorem incl_mate_unit (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hrz : ∀ k : Fin (w + 1), 0 < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k =
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k)
    (hUE : UniqueEndDiag D 0) : Incl w s hw0 D.hws D.CH D.IH := by
  obtain ⟨Y, hY⟩ := enter_of_data D
  exact incl_of_enterOut_unit D.hH D.h0H hw0 D.hws (by simpa using D.cH0) D.cH1 D.cH2 hY hrz
    (fun i j h => hUE Y hY i j (by omega))

/-- **A single greatest signature `d > 0`: the inclusion at the first internal head.**  `s'` is
the mirror window, `s + (w + 1) + s' = m + 1`; the first rows of `B^+ - B^-` at `s` and at `s'` end
at `d`, and the entry `d` of both is nonzero (the second gives the exact order `w - d` of `D e_w`
by adjunction). -/
theorem incl_mate_single {s' d c : ℕ} (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hmws : s + (w + 1) + s' = m + 1) (hcd : c + d = w) (hd : 0 < d)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k =
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k)
    (hrd : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩)
    (hrzM : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s' s' (w + 1) 0 k =
        Operators.blk (projOp m (antiT D.LH) jtSeries) s' s' (w + 1) 0 k)
    (hrdM : Operators.blk (projOp m D.LH jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩ ≠
      Operators.blk (projOp m (antiT D.LH) jtSeries) s' s' (w + 1) 0 ⟨d, by omega⟩)
    (hUE : UniqueEndDiag D d) : Incl w s hw0 D.hws D.CH D.IH := by
  obtain ⟨Y, hY⟩ := enter_of_data D
  have e1 : m + 1 - s' = s + (w + 1) := by omega
  have e2 : m + 1 - (s' + (w + 1)) = s := by omega
  have d1 : IsCut D.LH s' := by
    have := isCut_antiT_of (antiT D.LH) (d := s') (by rw [e1]; exact D.cK2)
    rwa [Operators.antiT_antiT] at this
  have d2 : IsCut D.LH (s' + (w + 1)) := by
    have := isCut_antiT_of (antiT D.LH) (d := s' + (w + 1)) (by rw [e2]; exact D.cK1)
    rwa [Operators.antiT_antiT] at this
  have f1 : IsCut (antiT D.LH) s' := isCut_antiT_of D.LH (by rw [e1]; exact D.cH2)
  have f2 : IsCut (antiT D.LH) (s' + (w + 1)) := isCut_antiT_of D.LH (by rw [e2]; exact D.cH1)
  exact incl_of_enterOut_mirror hmws D.hH D.h0H D.hlastH hw0 D.hws (by simpa using D.cH0)
    D.cH1 D.cH2 D.cK1 D.cK2 d1 d2 f1 f2 hY hcd hd hrz hrd hrzM hrdM
    (fun i j h => hUE Y hY i j h)

/-- **A single greatest signature `d > 0`, through the free stop.**  The pivot of the initial
heads (`hpiv0`, `hpivc`, from `eq:free-first` in both reads: `pivot_of_first_rows`) and
`[z^c] X e_w = 0` (`hy1`: `lem:free-stop`, `lem_free_stop_of_boards`) replace the pivot at the
mirror head. -/
theorem incl_mate_stop {d c : ℕ} (D : EnterBoardData m w s) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hrz : ∀ k : Fin (w + 1), d < (k : ℕ) →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 k -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 k = 0)
    (hrd : Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
      Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) c)
    (hpivc : ((Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) -
      Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1)) *ᵥ mono w w) ⟨c, by omega⟩ =
      -(Operators.blk (projOp m D.LH jtSeries) s s (w + 1) 0 ⟨d, by omega⟩ -
        Operators.blk (projOp m (antiT D.LH) jtSeries) s s (w + 1) 0 ⟨d, by omega⟩))
    (hy1 : ∀ Y, EnterOut m w s D.LH Y → (Y *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hUE : UniqueEndDiag D d) : Incl w s hw0 D.hws D.CH D.IH := by
  obtain ⟨Y, hY⟩ := enter_of_data D
  have hAp : ∀ j, Operators.blk (projOp m D.LH jtSeries) 0 0 (w + 1) 0 j = 0 := fun j =>
    proj_blk_first_row_zero D.hH D.h0H hw0 D.cH0 j
  have hAm : ∀ j, Operators.blk (projOp m (antiT D.LH) jtSeries) 0 0 (w + 1) 0 j = 0 := fun j =>
    proj_blk_first_row_zero (Ribbon.board_antiT D.hH D.h0H D.hlastH).1
      (Ribbon.board_antiT D.hH D.h0H D.hlastH).2.1 hw0 D.cK0 j
  have hlow := first_head_lower_of_diag _ _ _ _ Y hcd hc hd hAp hAm hY.1 hY.2.1 hY.2.2.1 hrz hrd
    hpiv0 hpivc (hy1 Y hY) (fun i j h => hUE Y hY i j h) hY.2.2.2.1 hY.2.2.2.2
  exact incl_of_enterOut_lower D.hH D.h0H hw0 D.hws (by simpa using D.cH0) D.cH1 D.cH2 hY hlow

/-- **Admission from the initial inclusion of the mate board of a profile.**  `D` is the board data
whose mate board is the proper board of the profile `Pm` with its selection; `hinc` is any of the
inclusions of this module; the rest are the hypotheses of `admission_of_free_incl`
(`eq:free-first` for the first head, the terminal cut, the windows of `lem:windows`). -/
theorem admission_of_enter_incl {n k b p : ℕ} (Pm : Profile n) (Q : Profile k) (hk : 1 ≤ k)
    (hspm : Prof.span Pm = m) (D : EnterBoardData m w s) (hp : 2 ≤ p) (hw : w < p) (hb : p ≤ b)
    (hbm : b + w = m) (hw0 : 0 + (w + 1) ≤ m + 1)
    (hLH : hspm ▸ Prof.properPaddedInverse Pm = D.LH)
    (hC : hspm ▸ Finset.univ.image (Prof.properCol Pm) = D.CH)
    (hI : hspm ▸ Finset.univ.image (Prof.properRow Pm) = D.IH)
    (cb : IsCut D.LH b) (hinc : Incl w s hw0 D.hws D.CH D.IH)
    (hfree : ∀ x, rhoRow w (boardW m D.LH jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp m D.LH jtSeries) s s (w + 1) *ᵥ x =
        Operators.blk (projOp m D.LH jtSeries) b b (w + 1) *ᵥ x)
    (hconn : SkewGluing.IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0' : IsCut (Prof.properPaddedInverse Q) (w + 1))
    (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hWA : Windows.WindowsAgree p Q.cells Pm.cells) :
    AdmitsLegalMark p w Q.cells := by
  subst hspm
  have h1 : Prof.properPaddedInverse Pm = D.LH := hLH
  have h2 : Finset.univ.image (Prof.properCol Pm) = D.CH := hC
  have h3 : Finset.univ.image (Prof.properRow Pm) = D.IH := hI
  rw [← h2, ← h3] at hinc
  exact admission_of_free_incl Pm Q hk hp hw hb hbm hw0 D.hws (by rw [h1]; exact D.cH1)
    (by rw [h1]; exact D.cH2) (by rw [h1]; exact cb) hinc (by rw [h1]; exact hfree) hconn hspan
    c0' cp hWA

end SkewRestorationClock.Cell
