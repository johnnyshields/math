/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/N20bPivot.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.N20bEnter
import SkewRestorationClock.Cell.N20bCounts
import SkewRestorationClock.Compensation.Comp2B20Terminal

/-!
# The first internal head of the `N = 20` mate from the pivot data alone

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`).

`b20Mate_firstHeadBetween_of_pivot` is `b20Mate_firstHeadBetween_counts` with every other input
supplied: the order-preserving weak matchings of the selections of the plus and the minus reading
(`b20_exists_e`, `b20_exists_eM`), the output of `lem:enter` at `s = 3` (`b20Mate_enter`), its
terminal output (`b20Mate_terminal_enter`), the zero first rows of the initial heads
(`b20Mate_hAp`, `b20Mate_hAm`), the bare first rows at the head (`b20Mate_hrowP`,
`b20Mate_hrowM`), `r_1 ≠ 0` (`b20Mate_hrd`), `eq:free-first` (`b20_hfree`) and the counts of
starts at the owning color (`b20_counts`).  The remaining arguments are the pivot
(`hpiv0`, `hpivc`) and `lem:free-stop` (`hy1`).  Only the plus-minus pair of boards of the mate
occurs: the read `σ = -1` is the same statement for the half-turned pair.

The conclusion also holds by computation (`b20Mate_firstHeadBetween_direct`), so this composition
shows which hypotheses the route needs and proves nothing new.  `hpiv0`, `hpivc`, `hy1` have no
proof at `b20Mate`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Domino PowerSeries Matrix Finset

local notation "PB" => Operators.blk (projOp (Prof.span b20Mate) (Prof.properPaddedInverse b20Mate)
  jtSeries)
local notation "PM" => Operators.blk (projOp (Prof.span b20Mate)
  (antiT (Prof.properPaddedInverse b20Mate)) jtSeries)

/-- Two finsets of the same size, each listed increasingly by a strictly monotone table with the
first table below the second, admit an order-preserving matching that does not decrease any
element. -/
theorem exists_match_equiv {α : Type*} [LinearOrder α] (S T : Finset α) {k : ℕ}
    (hS : S.card = k) (hT : T.card = k) (f g : Fin k → α)
    (hfS : ∀ i, f i ∈ S) (hf : StrictMono f) (hgT : ∀ i, g i ∈ T) (hg : StrictMono g)
    (hfg : ∀ i, f i ≤ g i) :
    ∃ e : S ≃ T, (∀ c d : S, c.1 < d.1 → (e c).1 < (e d).1) ∧ ∀ c : S, c.1 ≤ (e c).1 := by
  let oS := S.orderIsoOfFin hS
  let oT := T.orderIsoOfFin hT
  have hS' : S.orderEmbOfFin hS = f := (Finset.orderEmbOfFin_unique hS hfS hf).symm
  have hT' : T.orderEmbOfFin hT = g := (Finset.orderEmbOfFin_unique hT hgT hg).symm
  refine ⟨oS.symm.toEquiv.trans oT.toEquiv, ?_, ?_⟩
  · intro c d hcd
    have : oS.symm c < oS.symm d := oS.symm.lt_iff_lt.2 hcd
    exact oT.lt_iff_lt.2 this
  · intro c
    have h1 : c = oS (oS.symm c) := (oS.apply_symm_apply c).symm
    have h2 : (c : α) = f (oS.symm c) := by
      conv_lhs => rw [h1]
      rw [Finset.coe_orderIsoOfFin_apply, hS']
    have h3 : ((oS.symm.toEquiv.trans oT.toEquiv) c : α) = g (oS.symm c) := by
      show ((oT (oS.symm c) : T) : α) = _
      rw [Finset.coe_orderIsoOfFin_apply, hT']
    rw [h2, h3]; exact hfg _

private def tabC : Fin 11 → ℕ := ![1, 3, 4, 6, 7, 9, 10, 12, 15, 16, 18]
private def tabI : Fin 11 → ℕ := ![2, 3, 5, 6, 8, 11, 12, 14, 15, 17, 18]
private def tabIM : Fin 11 → ℕ := ![2, 3, 5, 6, 8, 9, 12, 14, 15, 17, 18]
private def tabCM : Fin 11 → ℕ := ![2, 4, 5, 8, 10, 11, 13, 14, 16, 17, 19]

/-- **The matching of the selections of the plus reading**: the `i`-th column of the proper board
of the mate goes to its `i`-th row, and no column exceeds its image. -/
theorem b20_exists_e : ∃ e : b20C' ≃ b20I',
    (∀ c d : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) <
      (d : Fin (Prof.span b20Mate + 1)) →
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((e d : Fin (Prof.span b20Mate + 1)) : ℕ)) ∧
    ∀ c : b20C', ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤
      ((e c : Fin (Prof.span b20Mate + 1)) : ℕ) := by
  have hC : b20C'.card = 11 := by decide +kernel
  have hI : b20I'.card = 11 := by decide +kernel
  obtain ⟨e, h1, h2⟩ := exists_match_equiv b20C' b20I' hC hI
    (fun i => (Fin.ofNat (Prof.span b20Mate + 1) (tabC i)))
    (fun i => (Fin.ofNat (Prof.span b20Mate + 1) (tabI i)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact ⟨e, fun c d h => h1 c d h, fun c => h2 c⟩

/-- **The matching of the selections of the minus reading.** -/
theorem b20_exists_eM : ∃ eM : b20I'.map Fin.revPerm.toEmbedding ≃
      b20C'.map Fin.revPerm.toEmbedding,
    (∀ c d : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) < (d : Fin (Prof.span b20Mate + 1)) →
      ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ) < ((eM d : Fin (Prof.span b20Mate + 1)) : ℕ)) ∧
    ∀ c : b20I'.map Fin.revPerm.toEmbedding,
      ((c : Fin (Prof.span b20Mate + 1)) : ℕ) ≤ ((eM c : Fin (Prof.span b20Mate + 1)) : ℕ) := by
  have hC : (b20I'.map Fin.revPerm.toEmbedding).card = 11 := by decide +kernel
  have hI : (b20C'.map Fin.revPerm.toEmbedding).card = 11 := by decide +kernel
  obtain ⟨e, h1, h2⟩ := exists_match_equiv (b20I'.map Fin.revPerm.toEmbedding)
    (b20C'.map Fin.revPerm.toEmbedding) hC hI
    (fun i => (Fin.ofNat (Prof.span b20Mate + 1) (tabIM i)))
    (fun i => (Fin.ofNat (Prof.span b20Mate + 1) (tabCM i)))
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  exact ⟨e, fun c d h => h1 c d h, fun c => h2 c⟩

/-- **The first internal head of `b20Mate` lies between its caps, from the pivot data alone.**
Every input except the pivot (`hpiv0`, `hpivc`) and `lem:free-stop` (`hy1`, for the deviation `Y`
of `lem:enter` at `s = 3`) is supplied. -/
theorem b20Mate_firstHeadBetween_of_pivot
    (hpiv0 : Vz ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) 1)
    (hpivc : ((PB 0 0 (2 + 1) - PM 0 0 (2 + 1)) *ᵥ mono 2 2) ⟨1, by omega⟩ =
      -(PB 3 3 (2 + 1) 0 ⟨1, by omega⟩ - PM 3 3 (2 + 1) 0 ⟨1, by omega⟩))
    (hy1 : ∀ Y : Matrix (Fin (2 + 1)) (Fin (2 + 1)) LambdaField, (∀ j, Y 0 j = 0) →
      PB 3 3 (2 + 1) - PB 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PB 3 3 (2 + 1) 0) +
          (1 : LambdaField) • Y →
      PM 3 3 (2 + 1) - PM 0 0 (2 + 1) =
        Matrix.vecMulVec (coeffVec 2 (1 : LambdaField⟦X⟧)) (PM 3 3 (2 + 1) 0) +
          (-1 : LambdaField) • Y →
      (Y *ᵥ mono 2 2) ⟨1, by omega⟩ = 0) :
    FirstHeadBetween b20C' b20I' 3 18 2 b20F_hbm b20F_hw0 b20F_hws := by
  obtain ⟨e, he, hweak⟩ := b20_exists_e
  obtain ⟨eM, heM, hweakM⟩ := b20_exists_eM
  obtain ⟨Y, hY0, hp, hm, hcomm, hpolar⟩ := b20Mate_enter
  obtain ⟨Yt, hT, hYtup, hcorner⟩ := b20Mate_terminal_enter
  exact b20Mate_firstHeadBetween_counts he hweak heM hweakM Y Yt b20Mate_hAp b20Mate_hAm hY0 hp hm
    hT hYtup hcorner hpolar hcomm (b20Mate_hrowP he hweak) (b20Mate_hrowM heM hweakM) b20Mate_hrd
    hpiv0 hpivc (hy1 Y hY0 hp hm)

end SkewRestorationClock.Cell
