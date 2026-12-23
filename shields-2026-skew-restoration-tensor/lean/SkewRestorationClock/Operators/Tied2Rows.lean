/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2Rows.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2ConjSrc
import SkewRestorationClock.Operators.Tied2ConjWin
import SkewRestorationClock.Operators.SpanHeadColsAbs
import SkewRestorationClock.Operators.SpanHeadChart
import SkewRestorationClock.Operators.TiedCuts
import SkewRestorationClock.Operators.TiedFirst
import SkewRestorationClock.Operators.ConjBoards

/-!
# The rows of the leading windows of two tied heads agree

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "the literal flags, the same at sites 1 through `M`".

`winCuts_lead`, `winCuts_init` give the cuts of the four boards around the leading windows from the
heights of the source word; `chi_conj_eq` and `span_conj_eq` transport associate colors to the conjugate
profiles.  The statement `tied_rows_eq` (the rows of the leading windows of the heads `s` and `M`
agree) is in `Tied2RowsMain`.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The cuts of the four boards around the leading window of the head `j`, from heights.** -/
theorem winCuts_lead {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w d j : ℕ} (hp : 1 ≤ p)
    (hspan : Prof.span PF = M * p + w) (hdw : d + 1 ≤ w) (hj0 : 1 ≤ j) (hjM : j ≤ M)
    (h1 : ∀ i, i < M → heightB PF.cells (i * p + w) = 1)
    (h2 : ∀ i, i < M → heightB PF.cells ((i + 1) * p - 1) = 1)
    (hall : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (w - d - 1)) = 1) :
    WinCuts PF PH hm (j * p) (j * p + (d + 1)) := by
  have hjp : j * p ≤ M * p := Nat.mul_le_mul_right p hjM
  have hpos : 1 ≤ j * p := Nat.mul_pos hj0 hp
  have hMj : M * p = j * p + (M - j) * p := by rw [← add_mul]; congr 1; omega
  refine winCuts_of_heights PF PH hS hm (Or.inr ⟨hpos, by omega, ?_, ?_⟩)
    ⟨by omega, by omega, ?_, ?_⟩
  · have := h2 (j - 1) (by omega)
    rwa [show j - 1 + 1 = j by omega] at this
  · have e : Prof.span PF - j * p = (M - j) * p + w := by omega
    rw [e]; exact h1 (M - j) (by omega)
  · have := (hall j hjM).1
    rwa [show j * p + (d + 1) - 1 = j * p + d by omega]
  · have e : Prof.span PF - (j * p + (d + 1)) = (M - j) * p + (w - d - 1) := by omega
    rw [e]; exact (hall (M - j) (by omega)).2

/-- **The cuts of the four boards around the initial leading window, from heights.** -/
theorem winCuts_init {r r' : ℕ} (PF : Profile (r + 1)) (PH : Profile (r' + 1))
    (hS : PF.schur = PH.schur) (hm : Prof.span PH = Prof.span PF) {M p w d : ℕ}
    (hspan : Prof.span PF = M * p + w) (hdw : d + 1 ≤ w)
    (hall : ∀ i ≤ M, heightB PF.cells (i * p + d) = 1 ∧
      heightB PF.cells (i * p + (w - d - 1)) = 1) :
    WinCuts PF PH hm 0 (d + 1) := by
  refine winCuts_of_heights PF PH hS hm (Or.inl rfl) ⟨by omega, by omega, ?_, ?_⟩
  · have := (hall 0 (Nat.zero_le _)).1
    simpa using this
  · have := (hall M le_rfl).2
    rw [show Prof.span PF - (d + 1) = M * p + (w - d - 1) by omega]; exact this

/-- **Associate Schur functions give equal terminal Schur complements of the conjugates.** -/
theorem chi_conj_eq {n n' d : ℕ} (P : Profile n) (P' : Profile n') (hd0 : 0 < d)
    (hq : Prof.span (conjProfile P) = d) (hq' : Prof.span (conjProfile P') = d)
    (h : Associated P.schur P'.schur) :
    coeff d (valueV d (hq ▸ Prof.properPaddedInverse (conjProfile P)) jtSeries) =
      coeff d (valueV d (hq' ▸ Prof.properPaddedInverse (conjProfile P')) jtSeries) := by
  refine chi_eq_of_associated (conjProfile P) (conjProfile P') hq hq' hd0 ?_
  rw [conjProfile_schur, conjProfile_schur]
  exact h.map schurInvolution

/-- The span of the conjugate of a profile of span `d`. -/
theorem span_conj_eq {n d : ℕ} (P : Profile n) (hs : Prof.span P = d) :
    Prof.span (conjProfile P) = d := by
  have : Prof.span (conjProfile P) = Prof.span P := (isConjOf_conjProfile P).2.2
  omega

end SkewRestorationClock.Operators
