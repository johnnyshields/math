-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionStarMark

/-!
# The flags of the lower copy at an ordinary finer

Formalizes the first part of the proof of `rt:principal-star` of
`shields-2026-skew-ribbon-recognition.tex` ("The actual source blocks and endpoint records"): at an
ordinary case-(a) finer with phases `s, t`, the complete flags of the lower copy `W` of the mark
are
```
X_W = B₊ ∪ {s},        Y_W = C₊ ∪ {t},
```
where `B₊ = X_J ∩ [1, v]` and `C₊ = (Y_J ∩ [0, v]) ∖ {t}` are the marked cuts of the finer `J = E`
(`pivot_betaX_W`, `pivot_betaY_W`).  Consequently the coefficient `A = JT(B₊ ∪ {s}, C₊ ∪ {t})` is
the skew Schur function of the connected diagram `W` (`pivot_A_eq_schur`).

The comparison is on the boundary words: the offsets `d_Lo`, `d_Hi` of the middle phases give the
diagonals of `W` from those of `E` (`pivot_diagHi_W`, `pivot_diagLo_W`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Finset

section pivotFlags

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

private theorem pivot_offsets {b : ℤ} (h0 : 0 ≤ b) (h1 : b ≤ μ.widthZ - 1) :
    (b < t → μ.dLo b = -1) ∧ (t ≤ b → μ.dLo b = 0) ∧ (s ≤ b → μ.dHi b = -1) ∧
      (b < s → μ.dHi b = 0) := by
  have h : μ.IsLegalNonempty := ⟨hl, hW⟩
  have hmix : ¬ μ.case.IsMixed := by
    unfold AttachCase.IsMixed; rw [hc]; simp
  have := MarkedInner.ord_offsets h hmix hph h0 h1
  exact this.1 ((MarkedInner.ordT_eq_zero_iff hmix).2 hc)

/-- The last row of the diagonal of `W` at the relative content `a`: that of `E`, less one at the
marked diagonals carrying the lower tail. -/
theorem pivot_diagHi_W {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ μ.widthZ - 1) :
    diagHi μ.W (minContent μ.E + a) = μ.hi a - if s ≤ a then 1 else 0 := by
  have h : μ.IsLegalNonempty := ⟨hl, hW⟩
  rw [h.diagHi_W h0 h1]
  obtain ⟨-, -, e3, e4⟩ := pivot_offsets hl hc hph hW h0 h1
  unfold MarkedInner.dHi at e3 e4
  by_cases hs : s ≤ a
  · have := e3 hs; rw [if_pos hs]; omega
  · have := e4 (by omega); rw [if_neg hs]; omega

/-- The first row of the diagonal of `W` at the relative content `a` is that of `E`. -/
theorem pivot_diagLo_W {a : ℤ} (h0 : 0 ≤ a) (h1 : a ≤ μ.widthZ - 1) :
    diagLo μ.W (minContent μ.E + a) = μ.lo a := by
  have h : μ.IsLegalNonempty := ⟨hl, hW⟩
  rw [h.diagLo_W h0 h1]
  obtain ⟨e1, e2, -, -⟩ := pivot_offsets hl hc hph hW h0 h1
  unfold MarkedInner.dLo at e1 e2
  by_cases ht : t ≤ a
  · have := e2 ht; omega
  · have := e1 (by omega); omega

theorem pivot_connected_W : IsConnectedSkew μ.W :=
  (show μ.IsLegalNonempty from ⟨hl, hW⟩).nonemptyMark.2.1

private theorem pivot_span_W : (span μ.W : ℤ) = μ.widthZ := rfl

/-- The closed row word of `W` is that of `E` plus the indicator of `s`, on `[1, v]`. -/
theorem pivot_Xw {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ μ.widthZ) :
    Xw μ.W k = Xw μ.E k + if k = s then 1 else 0 := by
  have h : μ.IsLegalNonempty := ⟨hl, hW⟩
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hWc := pivot_connected_W hl hc hph hW
  have hv : μ.widthZ = (μ.width : ℤ) := rfl
  by_cases hk : k = μ.widthZ
  · subst hk
    rw [pivot_span_W hl hc hph hW |>.symm, Xw_span (span_pos hWc)]
    have := ordXw_width hl hW hc hph
    rw [show (span μ.W : ℤ) = μ.width from rfl, this]
    split_ifs <;> omega
  · have hk' : k < μ.widthZ := by omega
    rw [Xw_of_mem h1 (by rw [pivot_span_W hl hc hph hW]; exact hk'),
      Xw_of_mem h1 (by omega)]
    unfold wordB bitB
    rw [h.minContent_W]
    have e : minContent μ.E + k - 1 = minContent μ.E + (k - 1) := by ring
    rw [e, pivot_diagHi_W hl hc hph hW (by omega) (by omega),
      pivot_diagHi_W hl hc hph hW (by omega) (by omega)]
    change _ = μ.hi (k - 1) - μ.hi k + _
    by_cases hks : k = s
    · subst hks
      rw [if_pos rfl, if_neg (by omega), if_pos le_rfl]; omega
    · rw [if_neg hks]
      by_cases hsk : s ≤ k
      · rw [if_pos hsk, if_pos (by omega)]; omega
      · rw [if_neg hsk, if_neg (by omega)]; omega

/-- The closed column word of `W` is that of `E` on `[0, v]`. -/
theorem pivot_Yw {k : ℤ} (h1 : 0 ≤ k) (h2 : k ≤ μ.widthZ) : Yw μ.W k = Yw μ.E k := by
  have h : μ.IsLegalNonempty := ⟨hl, hW⟩
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  have hWc := pivot_connected_W hl hc hph hW
  have hv : μ.widthZ = (μ.width : ℤ) := rfl
  by_cases hk0 : k = 0
  · subst hk0; rw [Yw_zero, Yw_zero]
  by_cases hk : k = μ.widthZ
  · subst hk
    rw [pivot_span_W hl hc hph hW |>.symm, Yw_span (span_pos hWc)]
    have := (ordinary_ends hl hc hph hW).2.2.2
    exact this.symm
  · have hk' : k < μ.widthZ := by omega
    rw [Yw_of_mem (by omega) (by rw [pivot_span_W hl hc hph hW]; exact hk'),
      Yw_of_mem (by omega) (by omega)]
    unfold wordA bitA
    rw [h.minContent_W]
    have e : minContent μ.E + k - 1 = minContent μ.E + (k - 1) := by ring
    rw [e, pivot_diagLo_W hl hc hph hW (by omega) (by omega),
      pivot_diagLo_W hl hc hph hW (by omega) (by omega)]
    rfl

/-- **The row flags of `W`**: `X_W = B₊ ∪ {s}`. -/
theorem pivot_betaX_W : betaX μ.W = insert s (cutBp μ) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨hX1, -, -, -⟩ := ordinary_slots hl hc hph hW
  have hE := hl.1.1
  have hWc := pivot_connected_W hl hc hph hW
  have hv : μ.widthZ = (μ.width : ℤ) := rfl
  ext k
  rw [mem_betaX_iff_Xw hWc, Finset.mem_insert, cutBp, Finset.mem_filter, mem_betaX_iff_Xw hE]
  rw [show (span μ.W : ℤ) = μ.width from rfl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hks : k = s
    · exact Or.inl hks
    · right
      have := pivot_Xw hl hc hph hW h1 (by rw [hv]; exact h2)
      rw [if_neg hks] at this
      exact ⟨⟨h1, by omega, by omega⟩, h2⟩
  · rintro (rfl | ⟨⟨h1, h2, h3⟩, h4⟩)
    · have := pivot_Xw hl hc hph hW (k := k) (by omega) (by rw [hv]; omega)
      rw [if_pos rfl, hX1] at this
      exact ⟨by omega, hsv, by omega⟩
    · have := pivot_Xw hl hc hph hW h1 (by rw [hv]; exact h4)
      have hks : k ≠ s := fun hh => by rw [hh, hX1] at h3; omega
      rw [if_neg hks, h3] at this
      exact ⟨h1, h4, by omega⟩

/-- **The column flags of `W`**: `Y_W = C₊ ∪ {t}`. -/
theorem pivot_betaY_W : betaY μ.W = insert t (cutCp μ t) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hs1, hsv, ht0, htv⟩ := ordinary_phases hl hc hph hW
  obtain ⟨-, hY1, -, -⟩ := ordinary_slots hl hc hph hW
  have hE := hl.1.1
  have hWc := pivot_connected_W hl hc hph hW
  have hv : μ.widthZ = (μ.width : ℤ) := rfl
  have hYv := (ordinary_ends hl hc hph hW).2.2.2
  ext k
  rw [mem_betaY_iff_Yw hWc, Finset.mem_insert, cutCp, Finset.mem_filter, mem_betaY_iff_Yw hE]
  rw [show (span μ.W : ℤ) = μ.width from rfl]
  constructor
  · rintro ⟨h1, h2, h3⟩
    by_cases hkt : k = t
    · exact Or.inl hkt
    · right
      have := pivot_Yw hl hc hph hW h1 (by rw [hv]; omega)
      rw [h3] at this
      exact ⟨⟨h1, by omega, this.symm⟩, by omega, hkt⟩
  · rintro (rfl | ⟨⟨h1, h2, h3⟩, h4, h5⟩)
    · exact ⟨ht0, htv, by rw [pivot_Yw hl hc hph hW ht0 (by rw [hv]; omega), hY1]⟩
    · have hk : k < μ.width := by
        rcases h4.lt_or_eq with h | h
        · exact h
        · exfalso; rw [h] at h3; omega
      refine ⟨h1, hk, ?_⟩
      rw [pivot_Yw hl hc hph hW h1 (by rw [hv]; omega), h3]

/-- **`A = s_W`**: the sorted bordered determinant of the finer's marked cuts, with the contacts
inserted, is the skew Schur function of the lower copy `W`. -/
theorem pivot_A_eq_schur :
    jtDet hh (insert s (cutBp μ)) (insert t (cutCp μ t)) = (cellProfile μ.W).2.schur := by
  rw [← pivot_betaX_W hl hc hph hW, ← pivot_betaY_W hl hc hph hW]
  exact (profile_schur_eq_jtDet _).symm

end pivotFlags

end SkewRibbonRecognition
