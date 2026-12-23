/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/NativeOfIncl.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.NativeThinIncl
import SkewRestorationClock.Grid.ThinCuts
import SkewRestorationClock.Grid.ThinInclInstances
import SkewRestorationClock.Operators.EnterHyps

/-!
# Native thin heads from the window inclusions

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:native-pair`) and «The end inclusions for ribbon outers» (`lem:enter`) at the thin heads of a
nonribbon outer.

`windowRowsAgree_of_incl`: for a padded inverse `L` of a board with the cuts at `a`, `a + w + 1`
and `w + 1`, the window inclusion `Incl w a` of its selection gives the equality of the rows
`i ≥ 1` of the principal blocks at `a` and `0` (`proj_blk_row_eq`).

`nativeThinHead_of_thinIncl`: `NonribbonThinIncl` implies `NativeThinHead` (the cuts are those of
`thin_cuts`).  With `nonribbonThinIncl_of_native` this makes the two statements equivalent
(`nativeThinHead_iff_thinIncl`).  `windowRowsAgree_of_thinInclAt`: the same at one chart and one
mate profile.

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Words SkewRestorationClock.Grid Matrix

/-- **The rows below the first of the principal block at a cut window are those of the initial
block, from the inclusion of the window selection.** -/
theorem windowRowsAgree_of_incl {m w a : ℕ}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hlast : Fin.last m ∉ I) (hw0 : 0 + (w + 1) ≤ m + 1) (hwa : a + (w + 1) ≤ m + 1)
    (c1 : IsCut L a) (c2 : IsCut L (a + (w + 1))) (c0 : IsCut L (w + 1))
    (hinc : Incl w a hw0 hwa C I) : WindowRowsAgree w a L := by
  obtain ⟨hL', h0', -⟩ := board_antiT hL h0 hlast
  intro i j hi
  exact proj_blk_row_eq (m := m) (w := w) (a := a) hL hL' h0 h0' hwa c1 c2 c0 hinc.1 hinc.2 i
    (fun h => by subst h; simp at hi) j

/-- **The rows below the first of the head blocks of a mate at the thin heads of a chart, from
`NonribbonThinInclAt`**: the plain board at `j p` and the turned board at `(M' + 1 - j) p`. -/
theorem windowRowsAgree_of_thinInclAt {F : Diagram} {χ : Chart} {p : ℕ}
    (hχ : IsProperLegalOfPitch χ p) (hF : χ.IsChartOf F) {H : Diagram} (hH : IsConnectedSkew H)
    (hS : cellSchur H = cellSchur F) {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ)
    (hHeq : H = translate v PH.cells) {M' : ℕ} (hM' : span χ.D = M' + 1)
    (hinc : NonribbonThinInclAt χ p PH M') {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M' + 1)
    (hth : ThinAt χ.D j) :
    WindowRowsAgree χ.ω.width (j * p) (Prof.properPaddedInverse PH) ∧
      WindowRowsAgree χ.ω.width ((M' + 1 - j) * p) (antiT (Prof.properPaddedInverse PH)) := by
  obtain ⟨PF, u, hm, hFeq, hSch, hcuts⟩ := thin_cuts hχ hF hH hS PH v hHeq hM' hj1 hjM hth
  obtain ⟨hspanF, -, hM, hp, hw⟩ := hχ.span_data hF
  have hspanP : Prof.span PH = (M' + 1) * p + χ.ω.width := by
    rw [← hm, ← hM', ← hspanF, hFeq, SkewGluing.span_translate]
    unfold Prof.span
    exact (Prof.span_cells (P := PF)).symm
  have hw0 : 0 + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have : p ≤ (M' + 1) * p := Nat.le_mul_of_pos_left p (by omega)
    omega
  have hmul : ∀ k, k + 1 ≤ M' + 1 → k * p + p ≤ (M' + 1) * p := fun k hk => by
    have := Nat.mul_le_mul_right p hk
    rwa [Nat.add_mul, one_mul] at this
  have hws : j * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have := hmul j (by omega)
    omega
  have hws' : (M' + 1 - j) * p + (χ.ω.width + 1) ≤ Prof.span PH + 1 := by
    have := hmul (M' + 1 - j) (by omega)
    omega
  obtain ⟨i1, i2⟩ := hinc hw0 j hj1 hjM hth
  have hH0 := Prof.isPaddedInverse_properPaddedInverse PH
  have h0 := Prof.properPadded_zero_notMem PH
  have hl := Prof.properPadded_last_notMem PH
  obtain ⟨hA, h0A, hlA⟩ := board_antiT hH0 h0 hl
  obtain ⟨-, -, cj, -⟩ := hcuts (j * p) (Or.inl rfl)
  obtain ⟨-, -, cj2, -⟩ := hcuts (j * p + (χ.ω.width + 1)) (Or.inr (Or.inl rfl))
  obtain ⟨-, -, cw, -⟩ := hcuts (χ.ω.width + 1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  obtain ⟨-, -, -, cm⟩ := hcuts ((M' + 1 - j) * p) (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨-, -, -, cm2⟩ := hcuts ((M' + 1 - j) * p + (χ.ω.width + 1))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  obtain ⟨-, -, -, cw'⟩ := hcuts (χ.ω.width + 1) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  refine ⟨windowRowsAgree_of_incl hH0 h0 hl hw0 hws cj cj2 cw (i1 hws), ?_⟩
  exact windowRowsAgree_of_incl hA h0A hlA hw0 hws' cm cm2 cw' (i2 hws')

/-- **`NonribbonThinIncl` implies `NativeThinHead`.** -/
theorem nativeThinHead_of_thinIncl (h : NonribbonThinIncl) : NativeThinHead := by
  intro F χ p hχ hF hD H hH hS r PH v hHeq M' hM' j hj1 hjM hth
  exact windowRowsAgree_of_thinInclAt hχ hF hH hS PH v hHeq hM'
    (nonribbonThinIncl_iff_at.mp h F χ p hχ hF hD H hH hS PH v hHeq hM') hj1 hjM hth

/-- **`NativeThinHead` is equivalent to `NonribbonThinIncl`.** -/
theorem nativeThinHead_iff_thinIncl : NativeThinHead ↔ NonribbonThinIncl :=
  ⟨nonribbonThinIncl_of_native, nativeThinHead_of_thinIncl⟩

end SkewRestorationClock.Domino
