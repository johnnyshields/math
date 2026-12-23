/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionNativeRows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionNativeWords
import SkewRestorationClock.Grid.FreeActionAll
import SkewRestorationClock.Compensation.Comp2HeadDevFree

/-!
# `FreeNative` from the action on `R_0`, the cuts and the vanishing row deviation

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence; `eq:flags`): "A free head with native positive output rows and
native action on `R_0` is native by `eq:flags`."

`freeHead_lists_native`: at a head `j` of a profile whose end heads are the caps
`slotHead cs s t R C` of a cap table, with the two cuts of the free square, the action of the head
block on `R_0` as a native neutral projection, and
`Cell.headDev (properPaddedInverse P) p w j = 0` (the positive output rows), the head list at `j` is
one of the two neutral lists.  `freeNative_of_action_dev` adds the mark `ω` of the end windows and
gives `FreeNative P ω p M j`.

The vanishing of `Cell.headDev` at the head is the one input not proved here: it is the
positive-rows half of the paper's sentence (`FreeHeadDevFree`).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Words SkewRestorationClock.Strip
  SkewRestorationClock.Probes SkewRestorationClock.Domino SkewRestorationClock.Compensation
  PowerSeries Matrix

/-- **A free head with native action on `R_0` and native positive rows has a neutral list.** -/
theorem freeHead_lists_native {r p w M j : ℕ} (P : Profile (r + 1)) (hp : 0 < p) (hwp : w < p)
    (hj1 : 1 ≤ j) (hjM : j < M) (hsp : Prof.span P = M * p + w)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hs : s < w + 1) (ht : t < w + 1) (hR : ∀ r ∈ R, r < w + 1) (hC : ∀ c ∈ C, c < w + 1)
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    (hact : ∀ L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1)) jtSeries
          (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x)
    (hdev : Cell.headDev (Prof.properPaddedInverse P) p w j = 0) :
    headLists (wordX P.cells) (wordY P.cells) p w j = slotHead cs s t R C 0 0 ∨
      headLists (wordX P.cells) (wordY P.cells) p w j = slotHead cs s t R C 1 1 := by
  have hMp : 0 < M * p := Nat.mul_pos (by omega) hp
  have hw0 : 0 + (w + 1) ≤ Prof.span P + 1 := by omega
  have hlt : w < Prof.span P := by omega
  have hwj : j * p + (w + 1) ≤ Prof.span P + 1 := by
    have h3 : (j + 1) * p ≤ M * p := Nat.mul_le_mul_right p (by omega)
    have h4 : (j + 1) * p = j * p + p := by ring
    omega
  have hA := isPaddedInverse_blk (Prof.isPaddedInverse_properPaddedInverse P) hw0
    (Cell.isCut_zero _) (by simpa using hcut1)
  have hz := headLists_zero_flags P (p := p) hw0 hlt
  rw [hI] at hz
  obtain ⟨cI, fI⟩ := initialCap_counts_of_padded hA (zero_notMem_winSel_cols P hw0)
  have hrows := hrows_of_headDev P hb hlt hwj hcut1 c1 c2 hI hdev
  obtain ⟨W, U, I, T, hW, hU, hHU, hdata⟩ := nativeLineData_of_chart_cuts_rows P hb hsp.symm hMp
    hcut1 hcut2 hI hT hact hrows
  exact headNeutral_of_inputs P hp hj1 hjM hsp hwj c1 c2 hb hR hC hs ht (by rw [hz]; exact cI)
    (fun x => by rw [hz]; exact fI x) hW hU hHU hdata

/-- **`FreeNative` from the action on `R_0`, the cuts and the vanishing row deviation.**  The
board is cut at the head `j` and at the two ends; the end windows agree with the inner of `ω`; the
tied cap table `(cs, s, t, R, C)` carries the head lists at `0` and `M`; `hact` is the native action
of the head block on `R_0`; `hdev` is the vanishing of the row-deleted deviation of the head. -/
theorem freeNative_of_action_dev {r p M j : ℕ} {P : Profile (r + 1)} {ω : MarkedInner}
    (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p)
    (hsp : Prof.span P = M * p + ω.width) (hwin : WindowsAgree p ω.E P.cells)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (ω.width + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (ω.width + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hs : s < ω.width + 1) (ht : t < ω.width + 1) (hR : ∀ r ∈ R, r < ω.width + 1)
    (hC : ∀ c ∈ C, c < ω.width + 1)
    (hI : headLists (wordX P.cells) (wordY P.cells) p ω.width 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p ω.width M = slotHead cs s t R C 1 0)
    (hact : ∀ L₀ : Matrix (Fin (ω.width + 1)) (Fin (ω.width + 1)) LambdaField,
      IsPaddedInverse (mulMat ω.width jtSeries) L₀
        (Finset.univ.filter fun c : Fin (ω.width + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (ω.width + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      ∀ x, rhoRow ω.width (endGram P ω.width M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (ω.width + 1))
          jtSeries (unitU ω.width (endBoardInit P ω.width) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU ω.width (endBoardInit P ω.width) jtSeries) *ᵥ x)
    (hdev : Cell.headDev (Prof.properPaddedInverse P) p ω.width j = 0) :
    FreeNative P ω p M j := by
  have hwp := width_lt_of_legal hω hper
  have hnat := freeHead_lists_native P (by omega) hwp hj1 hjM hsp hcut1 hcut2 c1 c2 hb hs ht hR hC
    hI hT hact hdev
  exact freeNative_of_headLists hω hper hf2 hsp hwin hj1 hjM
    (by simpa [Nat.add_assoc] using c2) ⟨cs, s, t, R, C, hb, hI, hT, hnat⟩

/-- `freeNative_of_action_dev` with the width named. -/
theorem freeNative_of_action_dev_w {r p M j w : ℕ} {P : Profile (r + 1)} {ω : MarkedInner}
    (hw : ω.width = w) (hω : ω.IsLegal) (hper : ω.period = p) (hf2 : 2 ≤ p)
    (hsp : Prof.span P = M * p + w) (hwin : WindowsAgree p ω.E P.cells)
    (hj1 : 1 ≤ j) (hjM : j < M)
    (hcut1 : IsCut (Prof.properPaddedInverse P) (w + 1))
    (hcut2 : IsCut (Prof.properPaddedInverse P) (M * p))
    (c1 : IsCut (Prof.properPaddedInverse P) (j * p))
    (c2 : IsCut (Prof.properPaddedInverse P) (j * p + (w + 1)))
    {cs : AttachCase} {s t : ℕ} {R C : Finset ℕ} (hb : IsBase cs s t R C)
    (hs : s < w + 1) (ht : t < w + 1) (hR : ∀ r ∈ R, r < w + 1)
    (hC : ∀ c ∈ C, c < w + 1)
    (hI : headLists (wordX P.cells) (wordY P.cells) p w 0 = slotHead cs s t R C 0 1)
    (hT : headLists (wordX P.cells) (wordY P.cells) p w M = slotHead cs s t R C 1 0)
    (hact : ∀ L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField,
      IsPaddedInverse (mulMat w jtSeries) L₀
        (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s t R C 0 0).2)
        (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s t R C 0 0).1) →
      ∀ x, rhoRow w (endGram P w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P) (j * p) (j * p) (w + 1))
          jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P w) jtSeries) *ᵥ x)
    (hdev : Cell.headDev (Prof.properPaddedInverse P) p w j = 0) :
    FreeNative P ω p M j := by
  subst hw
  exact freeNative_of_action_dev hω hper hf2 hsp hwin hj1 hjM hcut1 hcut2 c1 c2 hb hs ht hR hC hI hT
    hact hdev

end SkewRestorationClock.Grid
