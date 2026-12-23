/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardSeat.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardOrder
import SkewRestorationClock.Ribbon.BoardColor

/-!
# Seats of the bordered board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "Keep each selected opening column and closing
row".

A seat of a block of the bordered board is a pair `(cs, rs)` in `Option C`: the opening column is the
unique minimum of the block in the column position and the closing row the unique maximum in the row
position (`SeatProps`); every entry of the block other than the seat row and the seat column has
index below the span `b` (`SeatProps.hfree`).  The block `0` (the column `0`) has the seat
`(none, none)` (`seatProps_virtual`), a positive block of span `b` the seat
`(some φ_0, some φ_n)` (`seatProps_pos`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries

section Seat

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

/-- The properties of a seat. -/
structure SeatProps (e : C ≃ I) (b : ℕ) (cs rs : Option C) : Prop where
  hbk : extBlk (compIdx e) cs = extBlk (compIdx e) rs
  hminc : ∀ c, extBlk (compIdx e) c = extBlk (compIdx e) cs →
    cv cs ≤ cv c ∧ (cv c = cv cs → c = cs)
  hmaxr : ∀ r, extBlk (compIdx e) r = extBlk (compIdx e) rs →
    rv e r ≤ rv e rs ∧ (rv e r = rv e rs → r = rs)
  hfree : ∀ r c, extBlk (compIdx e) r = extBlk (compIdx e) cs →
    extBlk (compIdx e) c = extBlk (compIdx e) cs → r ≠ rs → c ≠ cs → rv e r < cv c + b

theorem seatProps_virtual (b : ℕ) : SeatProps e b none none where
  hbk := rfl
  hminc c h := by
    cases c with
    | none => exact ⟨le_rfl, fun _ => rfl⟩
    | some c => simp [extBlk] at h
  hmaxr r h := by
    cases r with
    | none => exact ⟨le_rfl, fun _ => rfl⟩
    | some c => simp [extBlk] at h
  hfree r c h1 h2 h3 h4 := by
    cases r with
    | none => exact absurd rfl h3
    | some r => simp [extBlk] at h1

namespace PosBlock

variable {k : ℕ} (P : PosBlock e k)

theorem openC_le {c : C} (h : compIdx e c = k) : P.openC ≤ c := by
  obtain ⟨s, hs⟩ := P.φ.surjective ⟨c, h⟩
  have := P.φ.monotone (Fin.zero_le s)
  rw [hs] at this
  exact this

theorem le_closeC {c : C} (h : compIdx e c = k) : c ≤ P.closeC := by
  obtain ⟨s, hs⟩ := P.φ.surjective ⟨c, h⟩
  have := P.φ.monotone (Fin.le_last s)
  rw [hs] at this
  exact this

theorem compIdx_openC : compIdx e P.openC = k := (P.φ 0).2

theorem compIdx_closeC : compIdx e P.closeC = k := (P.φ (Fin.last P.n)).2

end PosBlock

theorem seatProps_pos
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ)) {k : ℕ} (P : PosBlock e k) {b : ℕ}
    (hb : (P.rows (Fin.last P.n) - P.cols 0 : ℤ) = b) :
    SeatProps e b (some P.openC) (some P.closeC) where
  hbk := by simp [extBlk, P.compIdx_openC, P.compIdx_closeC]
  hminc c h := by
    cases c with
    | none => simp [extBlk, P.compIdx_openC] at h
    | some c =>
      have hc : compIdx e c = k := by simpa [extBlk, P.compIdx_openC] using h
      have h1 := P.openC_le hc
      refine ⟨?_, fun h2 => ?_⟩
      · exact h1
      · have : (P.openC : Fin (m + 1)) = (c : Fin (m + 1)) := Fin.ext (by simpa [cv] using h2.symm)
        exact congrArg some (Subtype.ext this).symm
  hmaxr r h := by
    cases r with
    | none => simp [extBlk, P.compIdx_closeC] at h
    | some c =>
      have hc : compIdx e c = k := by simpa [extBlk, P.compIdx_closeC] using h
      have h1 := P.le_closeC hc
      refine ⟨?_, fun h2 => ?_⟩
      · rcases h1.lt_or_eq with h3 | h3
        · exact (he _ _ h3).le
        · rw [h3]
      · rcases h1.lt_or_eq with h3 | h3
        · have := he _ _ h3
          simp only [rv] at h2; omega
        · rw [h3]
  hfree r c h1 h2 h3 h4 := by
    cases r with
    | none => simp [extBlk, P.compIdx_openC] at h1
    | some r =>
      cases c with
      | none => simp [extBlk, P.compIdx_openC] at h2
      | some c =>
        have hr : compIdx e r = k := by simpa [extBlk, P.compIdx_openC] using h1
        have hc : compIdx e c = k := by simpa [extBlk, P.compIdx_openC] using h2
        have hr' : r ≠ P.closeC := fun h => h3 (by rw [h])
        have hc' : c ≠ P.openC := fun h => h4 (by rw [h])
        have h5 : r < P.closeC := lt_of_le_of_ne (P.le_closeC hr) hr'
        have h6 : P.openC < c := lt_of_le_of_ne (P.openC_le hc) (Ne.symm hc')
        have h7 := he _ _ h5
        have h8 : ((P.openC : Fin (m + 1)) : ℕ) < ((c : Fin (m + 1)) : ℕ) := h6
        have : (P.rows (Fin.last P.n) : ℤ) = (((e P.closeC : Fin (m + 1)) : ℕ) : ℤ) := rfl
        have h9 : (P.cols 0 : ℤ) = (((P.openC : Fin (m + 1)) : ℕ) : ℤ) := rfl
        simp only [rv, cv]
        omega

end Seat

end SkewRestorationClock.Ribbon
