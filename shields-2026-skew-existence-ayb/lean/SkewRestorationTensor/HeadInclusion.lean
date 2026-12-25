/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/HeadInclusion.lean (cited tensor)
import SkewRestorationTensor.EndWindowDetection
import SkewRestorationTensor.RankDivisor

/-!
# Head masks from positive upper rows

At two cut heads, agreement of the positive upper rows with the initial head transfers every
missing seat. The initial scalar row is invisible to the positive suffixes, and no equality
of the two lower gauges is required. This is the head inclusion used after `lem:path`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words

/-- A cut head whose positive upper rows agree with the initial ones is contained in both actual
initial support masks. The phase-zero seats need no entry comparison. -/
theorem proper_cut_head_support_le {n a w : ℕ} (P : Profile n)
    (hw : w < Prof.span P) (ha : a + w < Prof.span P)
    (hcut : heightB P.cells w = 1) (hcut' : heightB P.cells (a + w) = 1)
    (rows : let Q := projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries
      ∀ (r : Fin (Prof.span P + 1)) (_hr0 : 0 < r.val) (_hrw : r.val ≤ w)
        (c : Fin (Prof.span P + 1)) (_hlo : a + r.val ≤ c.val) (_hhi : c.val ≤ a + w),
          Q ⟨a + r.val, by omega⟩ c = Q r ⟨c.val - a, by have := c.isLt; omega⟩) :
    ∀ l r, r ≤ w → support (wordX P.cells) (wordY P.cells) l (a + r) ≤
      support (wordX P.cells) (wordY P.cells) l r := by
  classical
  let m := Prof.span P
  let Q := projOp m (Prof.properPaddedInverse P) jtSeries
  let B := P.cells
  change w < m at hw
  change a + w < m at ha
  have hspan : span B = m := by simpa [B, m, Prof.span] using congrArg Int.toNat P.span_cells
  have hB : ClosedWord (span B) (wordX B) (wordY B) :=
    closedWord_wordX_wordY P.isConnectedSkew_cells
  have qzero : ∀ j, Q 0 j = 0 := padded_projection_row_zero _ _ _ _
    (Prof.isPaddedInverse_properPaddedInverse P) (Prof.properPadded_zero_notMem P)
    constantCoeff_jtSeries
  have qtail (r c : Fin (m + 1)) (hr : r.val ≤ w) (hc : w < c.val) : Q r c = 0 :=
    proper_proj_crossing_zero P hw hcut hr hc
  have qtail' (r c : Fin (m + 1)) (hr : r.val ≤ a + w) (hc : a + w < c.val) : Q r c = 0 :=
    proper_proj_crossing_zero P ha hcut' hr hc
  have comp {r c : Fin (m + 1)} (hr : r.val < c.val) (hz : Q r c = 0) : (1 - Q) r c = 0 := by
    have hne : r ≠ c := fun h => by rw [h] at hr; exact Nat.lt_irrefl _ hr
    simp [Matrix.sub_apply, hne, hz]
  have move (A : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
      (hzero : ∀ c : Fin (m + 1), 0 < c.val → A 0 c = 0)
      (htail : ∀ r c : Fin (m + 1), r.val ≤ w → w < c.val → A r c = 0)
      (htail' : ∀ r c : Fin (m + 1), r.val ≤ a + w → a + w < c.val → A r c = 0)
      (copy : ∀ (r : Fin (m + 1)) (_hr0 : 0 < r.val) (hrw : r.val ≤ w)
        (c : Fin (m + 1)) (_hlo : a + r.val ≤ c.val) (_hhi : c.val ≤ a + w),
          A ⟨a + r.val, by omega⟩ c = A r ⟨c.val - a, by have := c.isLt; omega⟩)
      (i : Fin (m + 1)) (hi0 : 0 < i.val) (hiw : i.val ≤ w)
      (hdep : rowSuffix i (A i) ∈ priorRows A i) :
      rowSuffix ⟨a + i.val, by omega⟩ (A ⟨a + i.val, by omega⟩) ∈
        priorRows A ⟨a + i.val, by omega⟩ := by
    apply row_dependence_repeats (g := w + 1) hi0 (by omega) (by omega)
    · exact fun r _ hr c hc => htail r c (by omega) (by omega)
    · exact fun r hr0 hr c hc0 hc hrc => copy r hr0 (by omega) c (by omega) (by omega)
    · intro r _ hr c hc
      exact htail' _ c (by change a + r.val ≤ a + w; omega) (by omega)
    · intro r hr
      have he : r = 0 := Fin.ext hr
      subst r
      ext c
      by_cases hc : i ≤ c
      · rw [rowSuffix, ite_eq_left hc, hzero c (by have := Fin.le_def.mp hc; omega)]
        rfl
      · simp [rowSuffix, hc]
    · exact hdep
  have copyComp (r : Fin (m + 1)) (hr : 0 < r.val) (hrw : r.val ≤ w)
      (c : Fin (m + 1)) (hlo : a + r.val ≤ c.val) (hhi : c.val ≤ a + w) :
      (1 - Q) ⟨a + r.val, by omega⟩ c = (1 - Q) r ⟨c.val - a, by omega⟩ := by
    have hdiag : (⟨a + r.val, by omega⟩ : Fin (m + 1)) = c ↔
        r = (⟨c.val - a, by omega⟩ : Fin (m + 1)) := by
      simp only [Fin.ext_iff]
      omega
    have he := rows r hr hrw c hlo hhi
    change Q ⟨a + r.val, by omega⟩ c = Q r ⟨c.val - a, by omega⟩ at he
    simp only [Matrix.sub_apply, Matrix.one_apply, hdiag, he]
  intro l r hr
  change support (wordX B) (wordY B) l (a + r) ≤ support (wordX B) (wordY B) l r
  have hbin := support_binary hB l (show a + r ≤ span B by omega)
  by_cases hr0 : r = 0
  · subst r
    have hfirst : support (wordX B) (wordY B) l 0 = 1 := by
      cases l <;> simp [support, wordX_zero, wordY_zero]
    rw [hfirst]
    omega
  · let i : Fin (m + 1) := ⟨r, by omega⟩
    let j : Fin (m + 1) := ⟨a + r, by omega⟩
    have hi0 : 0 < i.val := by change 0 < r; omega
    have hj0 : 0 < j.val := by change 0 < a + r; omega
    obtain ⟨hYi, hXi⟩ := proper_projection_word_flags P i (by
      intro h; rw [h, Fin.val_zero] at hi0; omega) (by change r < m; omega)
    obtain ⟨hYj, hXj⟩ := proper_projection_word_flags P j (by
      intro h; rw [h, Fin.val_zero] at hj0; omega) (by change a + r < m; omega)
    have hy : wordY B r < wordY B (a + r) → False := by
      intro hbad
      have hBi := hB.binary_le (show r ≤ span B by omega)
      have hBj := hB.binary_le (show a + r ≤ span B by omega)
      have hYi0 : wordY B r = 0 := by rcases hBi.2 with h | h <;> rcases hBj.2 with k | k <;> omega
      have hYj1 : wordY B (a + r) = 1 := by rcases hBj.2 with h | h <;> omega
      have hdep : rowSuffix i (Q i) ∈ priorRows Q i := by
        by_contra hn
        have := hYi.mp hn
        change wordY B r = 1 at this
        omega
      exact hYj.mpr hYj1 (move Q (fun c _ => qzero c) qtail qtail' rows i hi0 hr hdep)
    have hx : wordX B (a + r) < wordX B r → False := by
      intro hbad
      have hBi := hB.binary_le (show r ≤ span B by omega)
      have hBj := hB.binary_le (show a + r ≤ span B by omega)
      have hXi1 : wordX B r = 1 := by rcases hBi.1 with h | h <;> rcases hBj.1 with k | k <;> omega
      have hXj0 : wordX B (a + r) = 0 := by rcases hBj.1 with h | h <;> omega
      have hdep : rowSuffix i ((1 - Q) i) ∈ priorRows (1 - Q) i := by
        by_contra hn
        have := hXi.mp hn
        change wordX B r = 0 at this
        omega
      apply hXj.mpr hXj0
      exact move (1 - Q) (fun c hc => comp hc (qzero c))
        (fun i c hi hc => comp (by omega) (qtail i c hi hc))
        (fun i c hi hc => comp (by omega) (qtail' i c hi hc)) copyComp i hi0 hr hdep
    cases l
    · change 1 - wordX B (a + r) ≤ 1 - wordX B r
      exact sub_le_sub_left (le_of_not_gt hx) 1
    · exact le_of_not_gt hy

end SkewRestorationTensor
