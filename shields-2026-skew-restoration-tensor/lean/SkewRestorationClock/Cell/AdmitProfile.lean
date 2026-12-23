/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmitProfile.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Cell.AdmitBoard
import SkewRestorationClock.Cell.Admission
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# `lem:admit-test` for the diagram of a profile

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:admit-test`): "The condition `π Δ_+|_{R_0} = 0` implies that the actual terminal
support pair is contained in the initial pair.  This inclusion suffices for a legal mark of pitch
`p` on `K`."

For the connected diagram `P.cells` of a profile `P` of span `p + w`, with the proper padded
inverse `L` of its Jacobi--Trudi matrix, the heads `A = B_0^+`, `T = B_1^+` are the blocks of
`projOp (span P) L jtSeries` at `0` and `p`, and `W = H U^+ U^-` (`boardW`).  With the cuts of the
two private singletons (`IsCut L (w + 1)`, `IsCut L p`) and `π (A - T)|_{R_0} = 0`:

* `terminalInInitial_of_operator`: the terminal support pair of `P.cells` is contained in the
  initial pair (`TerminalInInitial`), from `admit_board_cols` and `admit_board_rows` through the
  words of the diagram (`wordX`, `wordY` are the indicators of the ranges of `ξ`, `ζ`).
* `admitsLegalMark_of_operator`: with the heights `H_K(w) = H_K(p - 1) = 1`, the diagram is the
  inner of a legal mark of pitch `p` and width `w` (`admitsLegalMark_of_inclusion`).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Words PowerSeries Matrix SkewRestorationClock.Operators

variable {n : ℕ} (P : Profile n)

/-- **`lem:admit-test`, first sentence, for the diagram of a profile.** -/
theorem terminalInInitial_of_operator {p w : ℕ} (hp : 0 < p) (hspan : Prof.span P = p + w)
    (c0 : IsCut (Prof.properPaddedInverse P) (w + 1)) (cp : IsCut (Prof.properPaddedInverse P) p)
    (hop : ∀ x, rhoRow w (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span P) w (Prof.properPaddedInverse P) jtSeries -
        headT (Prof.span P) w p (Prof.properPaddedInverse P) jtSeries) *ᵥ x)) :
    TerminalInInitial p w P.cells := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have h0 := Prof.properPadded_zero_notMem P
  have hlast := Prof.properPadded_last_notMem P
  have hH : constantCoeff (jtSeries : PowerSeries LambdaField) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hm : p + w = Prof.span P := hspan.symm
  have hxi0 : P.xi 0 = ((p + w : ℕ) : ℤ) := by
    have : (P.xi 0).toNat = p + w := hspan
    have := P.xi_pos 0
    omega
  intro ℓ r hr hsup
  cases ℓ with
  | X =>
    -- the `X` label: `ξ`-range membership
    have hs : wordX P.cells (p + r) = 0 := by
      simp only [support] at hsup; omega
    have hnot : ¬ ∃ i, P.xi i = ((p + r : ℕ) : ℤ) := by
      intro h
      have := (Prof.wordX_cells_eq_one_iff (P := P) (p + r)).mpr h
      omega
    simp only [support]
    have hword : wordX P.cells r = 0 ∨ wordX P.cells r = 1 := by
      rw [Prof.wordX_cells]; split_ifs <;> simp
    rcases hword with h | h
    · omega
    · exfalso
      obtain ⟨i, hi⟩ := (Prof.wordX_cells_eq_one_iff (P := P) r).mp h
      by_cases hrw : r = w
      · exact hnot ⟨0, by rw [hxi0, hrw]⟩
      · have hrw' : r < w := by omega
        have hi0 : i ≠ 0 := by
          rintro rfl; rw [hxi0] at hi; omega
        obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
        have hmem : (⟨r, by omega⟩ : Fin (Prof.span P + 1)) ∈
            Finset.univ.image (Prof.properRow P) := by
          refine Finset.mem_image.mpr ⟨i', Finset.mem_univ _, ?_⟩
          apply Fin.ext
          have := P.xi_pos i'.succ
          simp only [Prof.properRow, Prof.rowIdx]
          omega
        have hpm := admit_board_rows hm hH hL h0 hlast c0 cp hop hrw' hmem
        obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hpm
        apply hnot
        refine ⟨j.succ, ?_⟩
        have := congrArg Fin.val hj
        have := P.xi_pos j.succ
        simp only [Prof.properRow, Prof.rowIdx] at *
        omega
  | Y =>
    have hs : wordY P.cells (p + r) = 1 := by
      simp only [support] at hsup; exact hsup
    simp only [support]
    obtain ⟨i, hi⟩ := (Prof.wordY_cells_eq_one_iff (P := P) (p + r)).mp hs
    have hilast : i ≠ Fin.last n := by
      rintro rfl; rw [P.zeta_last] at hi; omega
    obtain ⟨i', rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
    have hmem : (⟨p + r, by omega⟩ : Fin (Prof.span P + 1)) ∈
        Finset.univ.image (Prof.properCol P) := by
      refine Finset.mem_image.mpr ⟨i', Finset.mem_univ _, ?_⟩
      apply Fin.ext
      have := P.zeta_nonneg i'.castSucc
      simp only [Prof.properCol, Prof.colIdx]
      omega
    have hcols := admit_board_cols hm hL h0 hlast c0 cp hop hr hmem
    rcases hcols with hcol | hr0
    · obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hcol
      have := congrArg Fin.val hj
      have := P.zeta_nonneg j.castSucc
      simp only [Prof.properCol, Prof.colIdx] at *
      exact (Prof.wordY_cells_eq_one_iff (P := P) r).mpr ⟨j.castSucc, by omega⟩
    · exact (Prof.wordY_cells_eq_one_iff (P := P) r).mpr ⟨Fin.last n, by rw [P.zeta_last, hr0]; rfl⟩

/-- **`lem:admit-test`**: for the diagram of a profile of span `p + w` with the private cuts and
heights, `π (A - T)|_{R_0} = 0` gives a legal mark of pitch `p` and width `w` with inner `P.cells`
up to translation. -/
theorem admitsLegalMark_of_operator {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hconn : IsConnectedSkew P.cells) (hspan : Prof.span P = p + w)
    (hHw : heightB P.cells w = 1) (hHp : heightB P.cells (p - 1) = 1)
    (c0 : IsCut (Prof.properPaddedInverse P) (w + 1)) (cp : IsCut (Prof.properPaddedInverse P) p)
    (hop : ∀ x, rhoRow w (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span P) w (Prof.properPaddedInverse P) jtSeries -
        headT (Prof.span P) w p (Prof.properPaddedInverse P) jtSeries) *ᵥ x)) :
    AdmitsLegalMark p w P.cells :=
  admitsLegalMark_of_inclusion hconn hp hw (by rw [← hspan]; exact Prof.span_cells (P := P)) hHw hHp
    (terminalInInitial_of_operator P (by omega) hspan c0 cp hop)

section Heights

variable {r : ℕ} (Q : Profile (r + 1))

/-- **`lem:admit-test`, the cuts from the private singletons.**  For the diagram of a profile of
span `p + w` with `H_K(w) = H_K(p - 1) = 1`, the proper padded inverse has the cuts at `w + 1` and
at `p` (`isCut_properPadded`), so `π (A - T)|_{R_0} = 0` gives the support inclusion. -/
theorem terminalInInitial_of_heights {p w : ℕ} (hp : 0 < p) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (hop : ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
        headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x)) :
    TerminalInInitial p w Q.cells :=
  terminalInInitial_of_operator Q hp hspan
    (Ribbon.isCut_properPadded Q (by omega) (by omega) (by simpa using hHw))
    (Ribbon.isCut_properPadded Q hp (by omega) hHp) hop

/-- **`lem:admit-test`, assembled from the operator condition and the heights alone.** -/
theorem admitsLegalMark_of_heights {p w : ℕ} (hp : 2 ≤ p) (hw : w < p)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (hHw : heightB Q.cells w = 1) (hHp : heightB Q.cells (p - 1) = 1)
    (hop : ∀ x, rhoRow w (boardW (Prof.span Q) (Prof.properPaddedInverse Q) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((headA (Prof.span Q) w (Prof.properPaddedInverse Q) jtSeries -
        headT (Prof.span Q) w p (Prof.properPaddedInverse Q) jtSeries) *ᵥ x)) :
    AdmitsLegalMark p w Q.cells :=
  admitsLegalMark_of_inclusion hconn hp hw (by rw [← hspan]; exact Prof.span_cells (P := Q)) hHw
    hHp (terminalInInitial_of_heights Q (by omega) hspan hHw hHp hop)

end Heights

end SkewRestorationClock.Cell
