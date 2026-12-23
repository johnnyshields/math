/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/TiedIncl.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Operators.HeadsSrcIncl

/-!
# The first-row inclusions of `lem:include` on a short window of the source

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:tied`): "In each source read the leading interval is stationary at sites
`1, …, M`."

For a window of length `d + 1 ≤ w + 1` (the leading interval `[j p, j p + d]` of the head `j`) the
slot structure of the source words gives the inclusions of the window `j p` of the selection of the
source board in the initial window (`incl_fwd_short`), and, for the turned selection, of the window at
the reflected position `N + 1 - (j p + d + 1) = (M - j) p + (w - d)` in the terminal window
(`incl_bwd_short`).  These are the two first-row statements of `lem:include` for the leading interval
(`hsrcIncl_short`): the two last-column statements compare the leading interval with the terminal
interval and are not asserted here.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

section Windows

variable {r : ℕ} (PF : Profile (r + 1)) {X Y : ℕ → ℤ} {p M w : ℕ} {R C : Finset ℕ}

/-- **The forward inclusion for a short window at an internal block `j`.** -/
theorem incl_fwd_short (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w) {d : ℕ} (hd : d ≤ w) {j : ℕ} (hjM : j < M) {b : ℕ}
    (hbj : b = j * p)
    (hw0 : 0 + (d + 1) ≤ Prof.span PF + 1) (hb : b + (d + 1) ≤ Prof.span PF + 1)
    (CF IF : Finset (Fin (Prof.span PF + 1)))
    (hCF : CF = Finset.univ.image (Prof.properCol PF))
    (hIF : IF = Finset.univ.image (Prof.properRow PF)) :
    Incl d b hw0 hb CF IF := by
  subst hbj hCF hIF
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨h1, -⟩ := (mem_winSel_rows PF hw0 x).mp hx
    refine (mem_winSel_rows PF hb x).mpr ⟨?_, ?_⟩
    · have := hSW.rows_fwd (j := j) hjM.le (r := x) (by have := x.2; omega) (by simpa using h1)
      simpa using this
    · have : j * p ≤ (M - 1) * p := Nat.mul_le_mul_right p (by omega)
      have h2 : (M - 1) * p + p = M * p := by
        rw [← Nat.succ_mul]; congr 1; omega
      have := x.2
      omega
  · obtain ⟨h1, -⟩ := (mem_winSel_cols PF hb x).mp hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ((mem_winSel_cols PF hw0 x).mpr ⟨?_, ?_⟩)
      · have := hSW.cols_fwd (j := j) hjM.le (r := x) (by have := x.2; omega) h1
        simpa using this
      · intro hz; apply hx0
        have : (x : ℕ) = 0 := by omega
        exact Fin.ext (by simpa using this)

/-- **The turned inclusion for a short window.**  The window `b` of the turned selections is the window
at the position `j p + (w - d)` of the originals (`b + (d + 1) + j p + (w - d) = N + 1`), and the
initial turned window is the window at `M p + (w - d)`. -/
theorem incl_bwd_short (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w) {d : ℕ} (hd : d ≤ w) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M)
    {b : ℕ}
    (hbj : Prof.span PF + 1 - (b + (d + 1)) = j * p + (w - d))
    (hw0 : 0 + (d + 1) ≤ Prof.span PF + 1) (hb : b + (d + 1) ≤ Prof.span PF + 1)
    (CF IF : Finset (Fin (Prof.span PF + 1)))
    (hCF : CF = Finset.univ.image (Prof.properCol PF))
    (hIF : IF = Finset.univ.image (Prof.properRow PF)) :
    Incl d b hw0 hb (IF.map Fin.revPerm.toEmbedding) (CF.map Fin.revPerm.toEmbedding) := by
  subst hCF hIF
  have hjp : p ≤ j * p := Nat.le_mul_of_pos_left p hj1
  have hw0' : (Prof.span PF + 1 - (0 + (d + 1))) + (d + 1) ≤ Prof.span PF + 1 := by omega
  have hb' : (Prof.span PF + 1 - (b + (d + 1))) + (d + 1) ≤ Prof.span PF + 1 := by omega
  have ea : Prof.span PF + 1 - (0 + (d + 1)) = M * p + (w - d) := by omega
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · rw [mem_winSel_rev hw0 hw0'] at hx
    rw [mem_winSel_rev hb hb']
    obtain ⟨h1, -⟩ := (mem_winSel_cols PF hw0' (Fin.rev x)).mp hx
    refine (mem_winSel_cols PF hb' (Fin.rev x)).mpr ⟨?_, ?_⟩
    · rw [ea] at h1
      rw [hbj]
      have hr : (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ) ≤ w := by
        have := (Fin.rev x).2; omega
      have e1 : M * p + (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ) =
          M * p + ((w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ)) := by ring
      have e2 : j * p + (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ) =
          j * p + ((w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ)) := by ring
      rw [e1] at h1
      rw [e2]
      exact hSW.cols_bwd (j := j) hjM.le (r := (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ)) hr h1
    · rw [hbj]; omega
  · rw [mem_winSel_rev hb hb'] at hx
    obtain ⟨h1, -⟩ := (mem_winSel_rows PF hb' (Fin.rev x)).mp hx
    by_cases hx0 : x = 0
    · rw [hx0]; exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      rw [mem_winSel_rev hw0 hw0']
      refine (mem_winSel_rows PF hw0' (Fin.rev x)).mpr ⟨?_, ?_⟩
      · rw [ea]
        rw [hbj] at h1
        have hr : (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ) ≤ w := by
          have := (Fin.rev x).2; omega
        have e1 : M * p + (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ) =
            M * p + ((w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ)) := by ring
        have e2 : j * p + (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ) =
            j * p + ((w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ)) := by ring
        rw [e2] at h1
        rw [e1]
        exact hSW.rows_bwd (j := j) hjM.le (r := (w - d) + ((Fin.rev x : Fin (d + 1)) : ℕ)) hr h1
      · rw [ea]
        have hxpos : 0 < (x : ℕ) := by
          rcases Nat.eq_zero_or_pos (x : ℕ) with h | h
          · exact absurd (Fin.ext (by simpa using h)) hx0
          · exact h
        simp only [Fin.val_rev]
        have := x.2
        omega

end Windows

/-- **The first-row inclusions of `lem:include` for a short window at an internal block `t`**, for
every selection of the proper padded inverse: the leading interval of the head `t` against the leading
interval of the head `0`, and, for the turned selection, the terminal interval of the head `M - t`
against that of the head `M`. -/
theorem hsrcIncl_short {r : ℕ} (PF : Profile (r + 1)) {p M w d t : ℕ}
    {R C : Finset ℕ} (hSW : SlotWords (wordX PF.cells) (wordY PF.cells) p M w R C) (hp : 0 < p)
    (hN : Prof.span PF = M * p + w) (hd : d ≤ w) (ht1 : 1 ≤ t) (htM : t < M)
    (hw : t * p + (d + 1) ≤ Prof.span PF + 1) :
    ∀ CF IF : Finset (Fin (Prof.span PF + 1)),
      IsPaddedInverse (mulMat (Prof.span PF) jtSeries) (Prof.properPaddedInverse PF) CF IF →
      Incl d (t * p) (by omega) hw CF IF ∧
      Incl d (t * p) (by omega) hw (IF.map Fin.revPerm.toEmbedding)
        (CF.map Fin.revPerm.toEmbedding) := by
  intro CF IF hsel
  obtain ⟨hCF, hIF⟩ := padded_sel_unique hsel (Prof.isPaddedInverse_properPaddedInverse PF)
  have htp : t * p ≤ M * p := Nat.mul_le_mul_right p htM.le
  have hMt : (M - t) * p = M * p - t * p := Nat.sub_mul M t p
  refine ⟨incl_fwd_short PF hSW hp hN hd htM rfl _ _ CF IF hCF hIF,
    incl_bwd_short PF hSW hp hN hd (j := M - t) (by omega) (by omega) (b := t * p) (by omega) _ _ CF
      IF hCF hIF⟩

end SkewRestorationClock.Operators
