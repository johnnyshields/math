/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Cell.PairedW1Hop
import SkewRestorationClock.Cell.P4Admit

/-!
# The admission test for every cell of width one

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`lem:admit-test`, `prop:admission`).

For a profile `Q` of span `p + 1` (`p ≥ 2`) with the private singletons `H_K(1) = H_K(p - 1) = 1`,
the proper padded inverse `K` of `Q` has the cuts at `2` and `p` (`isCut_properPadded_generic`), the
absent row `0`, the absent last column, and `K_{1,0} = 0 = K_{p+1,p}` (column `0` is not a selected
row and the last row is not a selected column).  So `hop_w1_gen` gives the operator condition
`π (A - T)|_{R_0} = 0` and `admitsLegalMark_of_heights` gives `AdmitsLegalMark p 1 Q.cells`
(`admitsLegalMark_w1`).  Nothing about a mate is used.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Compensation SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Strip SkewRestorationClock.Words Matrix PowerSeries

/-- **The operator condition of `lem:admit-test` at a profile of span `p + 1`.** -/
theorem hop_profile_w1 {n p : ℕ} (hp : 2 ≤ p) (Q : Profile n) (hspan : Prof.span Q = p + 1)
    (hH1 : heightB Q.cells 1 = 1) (hHp : heightB Q.cells (p - 1) = 1) :
    ∀ x, rhoRow 1 (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
      InKe 1 ((headA (Prof.span Q) 1 (Prof.properPaddedInverse Q) jtSeries -
        headT (Prof.span Q) 1 p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x) := by
  have hY := Prof.isPaddedInverse_properPaddedInverse Q
  have c2 : IsCut (Prof.properPaddedInverse Q) (1 + 1) :=
    isCut_properPadded_generic Q (by norm_num) (by omega) (by simpa using hH1)
  have cp : IsCut (Prof.properPaddedInverse Q) p :=
    isCut_properPadded_generic Q (by omega) (by omega) hHp
  have hlastC : Fin.last (Prof.span Q) ∉ Finset.univ.image (Prof.properCol Q) := by
    rw [mem_imgCol]
    intro h
    have := cols_lt_span Q h
    simp at this
  have hzeroI : (0 : Fin (Prof.span Q + 1)) ∉ Finset.univ.image (Prof.properRow Q) := by
    rw [mem_imgRow]
    exact fun h => profRows_zero_notMem Q h
  have H := hop_w1_gen (m := Prof.span Q) (p := p) hspan hp
    (fun j => hY.row_eq_zero 0 (Prof.properPadded_zero_notMem Q) j)
    (fun c => hY.col_eq_zero c _ (Prof.properPadded_last_notMem Q)) c2 cp
    (hY.col_eq_zero 1 0 hzeroI)
    (fun h => hY.row_eq_zero _ hlastC _)
  intro x hx
  exact H x hx

/-- **The conclusion of `prop:admission` for every cell of width one.**  A profile of span `p + 1`
with the private singletons `H_K(1) = H_K(p - 1) = 1` is the inner of a legal mark of pitch `p` and
width `1`. -/
theorem admitsLegalMark_w1 {r p : ℕ} (hp : 2 ≤ p) (Q : Profile (r + 1))
    (hspan : Prof.span Q = p + 1) (hH1 : heightB Q.cells 1 = 1)
    (hHp : heightB Q.cells (p - 1) = 1) : AdmitsLegalMark p 1 Q.cells :=
  admitsLegalMark_of_heights Q hp (by omega) Q.isConnectedSkew_cells hspan hH1 hHp
    (hop_profile_w1 hp Q hspan hH1 hHp)

/-- **The cell of the `p = 4`, `w = 1` pair**, as an instance of `admitsLegalMark_w1`. -/
theorem p4Cell_admits_w1 : AdmitsLegalMark 4 1 p4Cell.cells := by
  obtain ⟨hH1, hH3⟩ := p4Cell_heights
  exact admitsLegalMark_w1 (by norm_num) p4Cell p4Cell_span hH1 hH3

end SkewRestorationClock.Cell
