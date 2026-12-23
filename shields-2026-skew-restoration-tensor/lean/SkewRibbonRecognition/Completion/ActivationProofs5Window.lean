-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5Window.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5Window.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5Window.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5Ordinary

/-!
# The mark lists of an ordinary finer depend on its lower copy and its phases only

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:ordinary-activation` and
`rt:preprocessing` (`app:physical`).

For a legal case-(a) mark `ω` with nonempty copy `W` and phases `(s, t)`, the boundary words of the
inner diagram on the marked window `[1, w - 1]` are those of the lower copy corrected at the phase
positions: `B_k(E) = B_k(W) - [k = s]` and `A_k(E) = A_k(W)`.  The closed words at `0` and at `w`
are forced by the caps and the height `1` at `w`.  Hence two marks with the same lower copy, the
same case and the same phases have the same mark lists `B₊ = ordBp`, `C₊ = ordCp`
(`ordBp_eq_of_window`, `ordCp_eq_of_window`), and `globalScalar_eq_of_phases` is the
ordinary-case `GlobalScalarComparison'` with the finset hypotheses removed.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

variable {ω ω' : MarkedInner} {s t : ℤ}

section Words

variable (hl : ω.IsLegalNonempty) (hca : ω.case = .a) (hph : ω.IsPhases s t)
include hl hca hph

theorem hi_eq_W {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    ω.hi a = diagHi ω.W (minContent ω.E + a) + if s ≤ a then 1 else 0 := by
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  have hT := (MarkedInner.ordT_eq_zero_iff hmix).mpr hca
  have ho := ((MarkedInner.ord_offsets hl hmix hph h0 h1).1 hT).2.2
  have hW := hl.diagHi_W h0 h1
  have hh : ω.hi (a + ω.period) = ω.hi a + ω.rowShift + ω.dHi a := by unfold MarkedInner.dHi; ring
  rw [hW, hh]
  by_cases hs : s ≤ a
  · rw [ite_eq_left hs, ho.1 hs]; omega
  · rw [ite_eq_right hs, ho.2 (by omega)]; omega

theorem lo_eq_W {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ ω.widthZ - 1) :
    ω.lo a = diagLo ω.W (minContent ω.E + a) := by
  have hmix : ¬ ω.case.IsMixed := by simp [AttachCase.IsMixed, hca]
  have hT := (MarkedInner.ordT_eq_zero_iff hmix).mpr hca
  have ho := ((MarkedInner.ord_offsets hl hmix hph h0 h1).1 hT)
  have hW := hl.diagLo_W h0 h1
  have hh : ω.lo (a + ω.period) = ω.lo a + ω.rowShift + ω.dLo a := by unfold MarkedInner.dLo; ring
  rw [hW, hh]
  by_cases ht : t ≤ a
  · rw [(ho.2.1) ht]; omega
  · rw [ho.1 (by omega)]; omega

/-- The word `B` of the inner on the marked window. -/
theorem wordB_E_window {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ ω.widthZ - 1) :
    wordB ω.E k = wordB ω.W k - if k = s then 1 else 0 := by
  rw [FoldSupplied.wordB_E, hi_eq_W hl hca hph (by omega) (by omega),
    hi_eq_W hl hca hph (by omega) h2]
  unfold wordB bitB
  rw [hl.minContent_W]
  have e : minContent ω.E + k - 1 = minContent ω.E + (k - 1) := by ring
  rw [e]
  by_cases hk : k = s
  · subst hk
    have : ¬ (k ≤ k - 1) := by omega
    simp only [this, ite_false, ite_true, le_refl]
    ring
  · by_cases hsk : s ≤ k - 1
    · rw [ite_eq_left hsk, ite_eq_left (by omega), ite_eq_right hk]; omega
    · rw [ite_eq_right hsk, ite_eq_right hk, ite_eq_right (by omega)]; omega

/-- The word `A` of the inner on the marked window. -/
theorem wordA_E_window {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ ω.widthZ - 1) :
    wordA ω.E k = wordA ω.W k := by
  rw [FoldSupplied.wordA_E, lo_eq_W hl hca hph (by omega) (by omega),
    lo_eq_W hl hca hph (by omega) h2]
  unfold wordA bitA
  rw [hl.minContent_W]
  have e : minContent ω.E + k - 1 = minContent ω.E + (k - 1) := by ring
  rw [e]

end Words

section Lists

variable (hl : ω.IsLegal) (hW : ω.W.Nonempty) (hca : ω.case = .a) (hph : ω.IsPhases s t)
  (hl' : ω'.IsLegal) (hca' : ω'.case = .a) (hph' : ω'.IsPhases s t) (hWW : ω.W = ω'.W)
include hl hW hca hph hl' hca' hph' hWW

theorem width_eq_of_W : ω.width = ω'.width := by
  unfold MarkedInner.width; rw [hWW]

/-- **Window locality of the closed words.**  Two legal case-(a) marks with the same lower copy and
the same phases have the same closed boundary words on `[0, w]`. -/
theorem words_eq_of_window {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ ω.width) :
    Xw ω.E k = Xw ω'.E k ∧ Yw ω.E k = Yw ω'.E k := by
  have hW' : ω'.W.Nonempty := hWW ▸ hW
  have hlN : ω.IsLegalNonempty := ⟨hl, hW⟩
  have hlN' : ω'.IsLegalNonempty := ⟨hl', hW'⟩
  have hwe := width_eq_of_W hl hW hca hph hl' hca' hph' hWW
  obtain ⟨-, -, -, -, -, -, hsp, -, -, -, -, -, -, -, hYw, hwdw, -⟩ := ordWords hl hW hca hph
  obtain ⟨-, -, -, -, -, -, hsp', -, -, -, -, -, -, -, hYw', hwdw', -⟩ :=
    ordWords hl' hW' hca' hph'
  have hwe' : (ω.width : ℤ) = ω'.width := by rw [hwe]
  have hwp := hlN.width_pos
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  have hwz' : ω'.widthZ = (ω'.width : ℤ) := rfl
  have hpq := hlN.width_lt_period
  have hpq' := hlN'.width_lt_period
  have low : ∀ j : ℤ, 0 ≤ j → j < ω.width →
      Xw ω.E j = Xw ω'.E j ∧ Yw ω.E j = Yw ω'.E j := by
    intro j hj0 hj1
    rcases eq_or_lt_of_le hj0 with h | h
    · subst h; simp [Xw_zero, Yw_zero]
    · have a1 := wordB_E_window hlN hca hph (k := j) (by omega) (by omega)
      have a2 := wordA_E_window hlN hca hph (k := j) (by omega) (by omega)
      have b1 := wordB_E_window hlN' hca' hph' (k := j) (by omega) (by omega)
      have b2 := wordA_E_window hlN' hca' hph' (k := j) (by omega) (by omega)
      rw [hWW] at a1 a2
      have x1 : Xw ω.E j = wordB ω.E j := by
        unfold Xw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have x2 : Xw ω'.E j = wordB ω'.E j := by
        unfold Xw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have y1 : Yw ω.E j = wordA ω.E j := by
        unfold Yw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have y2 : Yw ω'.E j = wordA ω'.E j := by
        unfold Yw; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [x1, x2, y1, y2, a1, a2, b1, b2]; exact ⟨rfl, rfl⟩
  rcases lt_or_eq_of_le h1 with h | h
  · exact low k h0 h
  · have hYe : Yw ω.E k = Yw ω'.E k := by rw [h, hYw, hwe', hYw']
    refine ⟨?_, hYe⟩
    have hs1 : hwd ω.E k = hwd ω'.E k := by rw [h, hwdw, hwe', hwdw']
    have e1 : hwd ω.E k = hwd ω.E (k - 1) + (Yw ω.E k - Xw ω.E k) := by
      have := hwd_succ ω.E (k := k - 1) (by omega); rwa [sub_add_cancel] at this
    have e2 : hwd ω'.E k = hwd ω'.E (k - 1) + (Yw ω'.E k - Xw ω'.E k) := by
      have := hwd_succ ω'.E (k := k - 1) (by omega); rwa [sub_add_cancel] at this
    have e3 : hwd ω.E (k - 1) = hwd ω'.E (k - 1) := by
      unfold hwd
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
      have := low i hi1 (by omega)
      rw [this.1, this.2]
    omega

theorem ordBp_eq_of_window : ordBp ω = ordBp ω' := by
  unfold ordBp
  rw [width_eq_of_W hl hW hca hph hl' hca' hph' hWW]
  refine Finset.filter_congr fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rw [(words_eq_of_window hl hW hca hph hl' hca' hph' hWW (k := k) (by omega)
    (by rw [width_eq_of_W hl hW hca hph hl' hca' hph' hWW]; exact hk2)).1]

theorem ordCp_eq_of_window : ordCp ω t = ordCp ω' t := by
  unfold ordCp
  rw [width_eq_of_W hl hW hca hph hl' hca' hph' hWW]
  refine Finset.filter_congr fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rw [(words_eq_of_window hl hW hca hph hl' hca' hph' hWW (k := k) (by omega)
    (by rw [width_eq_of_W hl hW hca hph hl' hca' hph' hWW]; exact hk2)).2]

/-- **The ordinary-case `GlobalScalarComparison'`.**  At a matched pair with a common upper overlap
and attachment case (a), whose upper marks carry the same phases `(s, t)`, the global
contractions of the two sources agree. -/
theorem globalScalar_eq_of_phases {L : LandingData} (h : ActivationHyp' L ω ω') :
    diagramGlobalScalar L.E L.Q = diagramGlobalScalar L.U L.Q :=
  globalScalar_eq_of_ordinary h hW hca hph hph'
    (ordBp_eq_of_window hl hW hca hph hl' hca' hph' hWW)
    (ordCp_eq_of_window hl hW hca hph hl' hca' hph' hWW)

end Lists

end SkewRibbonRecognition
