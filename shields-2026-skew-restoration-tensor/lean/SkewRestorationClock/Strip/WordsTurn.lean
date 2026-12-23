/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsTurn.lean (closure of lem_windows_chart_source for the nonribbon chain)
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Operators.StarDuality

/-!
# The cap identification at board level: initial and terminal halves

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`eq:two-frames`): "each neutral agrees with its initial off the first row and with its terminal
on `R_0`", and «The end inclusions for ribbon outers» (`lem:include`): "Its projection thus agrees
with the initial one modulo the first row and, by reflection, with the terminal one on `R_0`."

For padded inverses `L₁` (span `m₁`) and `L₂` (span `m₂`) of `M_H`, `H = jtSeries`:

* `initialCap_turned_of_windows`: the initial half for the turned boards `antiT L₁`, `antiT L₂`,
  stated with the forward windows: the window `[a, a + w]` of `L₁` against the terminal window of
  `L₂`.  A turned window is the reflected window (`mem_winSel_rev'`).
* `capIdentification_of_windows`: `CapIdentification W I T N` for `I` the head of `L₂` at `0`, `T`
  its head at the terminal window, `N` the head of `L₁` at `a`, and `W = H U U'` the product of
  the gauges of `L₁` and of `antiT L₁`.  The terminal half is the initial half of the turned
  reading, transported by the star duality `blk_projOp_antiT_adj` (the head of the turned board at
  the reflected window is the adjoint of the head) and `adj_first_row_kills`.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation SkewRestorationClock.Windows
  PowerSeries Matrix

theorem coeff_mul_low_eq {K : Type*} [Field K] {f f' g g' : K⟦X⟧} {w : ℕ}
    (hf : ∀ n ≤ w, coeff n f = coeff n f') (hg : ∀ n ≤ w, coeff n g = coeff n g') :
    ∀ n ≤ w, coeff n (f * g) = coeff n (f' * g') := by
  intro n hn
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hf x.1 (by omega), hg x.2 (by omega)]

theorem gram_congr {K : Type*} [Field K] {w : ℕ} {W W' : K⟦X⟧}
    (h : ∀ n ≤ w, coeff n W = coeff n W') : Operators.gram w W = Operators.gram w W' := by
  ext i j
  simp only [Operators.gram, Matrix.of_apply]
  split_ifs with hij
  · exact h _ (by omega)
  · rfl

/-- The gauges of two boards agree through degree `w` when their selections agree in the
positions `≤ w` and the second has a cut after its first head. -/
theorem unitU_low_eq {m₁ m₂ w : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁) (h0₁ : (0 : Fin (m₁ + 1)) ∉ C₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (h0₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hw₁ : w ≤ m₁) (hw₂ : 0 + (w + 1) ≤ m₂ + 1) (c₂' : IsCut L₂ (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I₁ ↔ ρ ∈ posSet I₂) :
    ∀ n ≤ w, coeff n (unitU m₁ L₁ jtSeries) = coeff n (unitU m₂ L₂ jtSeries) := by
  have hAL := isPaddedInverse_blk hL₂ hw₂ (isCut_zero' L₂) c₂'
  have h0A : (0 : Fin (w + 1)) ∉ winSel 0 w hw₂ C₂ := zero_notMem_winSel_zero hw₂ h0₂
  intro n hn
  rw [unitU_gauge_prefix hL₁ hAL h0₁ h0A hw₁
      (fun c hc => (hlowC c hc).trans (mem_posSet_winSel_zero hw₂ C₂ hc).symm)
      (fun c hc => (hlowI c hc).trans (mem_posSet_winSel_zero hw₂ I₂ hc).symm) n hn,
    unitU_gauge_prefix hL₂ hAL h0₂ h0A (by omega)
      (fun c hc => (mem_posSet_winSel_zero hw₂ C₂ hc).symm)
      (fun c hc => (mem_posSet_winSel_zero hw₂ I₂ hc).symm) n hn]

/-- A turned window is the reflected window: the window `[a', a' + w]` of the reversed selection is
the reflection of the window `[a, a + w]` of the selection when `a + (w + 1) + a' = m + 1`. -/
theorem mem_winSel_rev' {m a a' w : ℕ} (h : a + (w + 1) + a' = m + 1)
    (hw : a' + (w + 1) ≤ m + 1) (hw' : a + (w + 1) ≤ m + 1) (S : Finset (Fin (m + 1)))
    (x : Fin (w + 1)) :
    x ∈ winSel a' w hw (S.map Fin.revPerm.toEmbedding) ↔ Fin.rev x ∈ winSel a w hw' S := by
  rw [Ribbon.mem_winSel_iff, Ribbon.mem_winSel_iff, Finset.mem_map_equiv]
  have : (Fin.revPerm.symm (winEmb a' w hw x) : Fin (m + 1)) = winEmb a w hw' (Fin.rev x) := by
    apply Fin.ext
    simp only [Fin.revPerm_symm, Fin.revPerm_apply, winEmb, Fin.val_rev]
    omega
  rw [this]

/-- The positions `≤ w` of the reversed selections agree when the last windows of the selections
agree. -/
theorem turned_low_iff {m₁ m₂ w b₁ b₂ : ℕ} {S₁ : Finset (Fin (m₁ + 1))}
    {S₂ : Finset (Fin (m₂ + 1))} (hb₁ : b₁ + (w + 1) + 0 = m₁ + 1) (hb₂ : b₂ + (w + 1) + 0 = m₂ + 1)
    (hw₁ : 0 + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1) (hr₁ : b₁ + (w + 1) ≤ m₁ + 1)
    (hr₂ : b₂ + (w + 1) ≤ m₂ + 1) (h : winSel b₁ w hr₁ S₁ = winSel b₂ w hr₂ S₂) :
    ∀ c < w + 1, c ∈ posSet (S₁.map Fin.revPerm.toEmbedding) ↔
      c ∈ posSet (S₂.map Fin.revPerm.toEmbedding) := by
  intro c hc
  rw [← mem_posSet_winSel_zero hw₁ _ hc, ← mem_posSet_winSel_zero hw₂ _ hc]
  unfold posSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [mem_winSel_rev' hb₁ hw₁ hr₁] at h2
    rw [mem_winSel_rev' hb₂ hw₂ hr₂, ← h]
    exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [mem_winSel_rev' hb₂ hw₂ hr₂] at h2
    rw [mem_winSel_rev' hb₁ hw₁ hr₁, h]
    exact h2

/-- **The initial half of the cap identification for the turned boards**, with the forward windows:
`a + (w + 1) + a' = m₁ + 1` (the turned window of `L₁` at `a'` is the reflection of its window at
`a`), and `b₂ + (w + 1) = m₂ + 1` (the terminal window of `L₂`; `b₁` is the terminal window of
`L₁`).  The hypotheses are the terminal inclusions (`T.2 ⊆ X.2`, `X.1 ⊆ T.1` with the last row
restored) and the equality of the selections of the last windows. -/
theorem initialCap_turned_of_windows {m₁ m₂ w a a' b₁ b₂ : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁) (hl₁ : Fin.last m₁ ∉ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (hl₂ : Fin.last m₂ ∉ I₂)
    (h₁ : a + (w + 1) + a' = m₁ + 1) (hb₁ : b₁ + (w + 1) + 0 = m₁ + 1)
    (hb₂ : b₂ + (w + 1) + 0 = m₂ + 1)
    (hw₁ : a + (w + 1) ≤ m₁ + 1) (hw₁' : a' + (w + 1) ≤ m₁ + 1) (hw₁₀ : 0 + (w + 1) ≤ m₁ + 1)
    (hr₁ : b₁ + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1) (hr₂ : b₂ + (w + 1) ≤ m₂ + 1)
    (c₁ : IsCut L₁ a) (c₁' : IsCut L₁ (a + (w + 1))) (c₂ : IsCut L₂ b₂)
    (hlowC : winSel b₁ w hr₁ C₁ = winSel b₂ w hr₂ C₂)
    (hlowI : winSel b₁ w hr₁ I₁ = winSel b₂ w hr₂ I₂)
    (hT : winSel b₂ w hr₂ C₂ ⊆ winSel a w hw₁ C₁)
    (hR : winSel a w hw₁ I₁ ⊆ insert (Fin.last w) (winSel b₂ w hr₂ I₂)) :
    InitialCap (Operators.blk (projOp m₂ (antiT L₂) jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m₁ (antiT L₁) jtSeries) a' a' (w + 1)) := by
  have h0₁' : (0 : Fin (m₁ + 1)) ∉ I₁.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₁
  have h0₂' : (0 : Fin (m₂ + 1)) ∉ I₂.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₂
  have k1 : IsCut (antiT L₁) a' := by
    refine isCut_antiT_of L₁ (by omega) ?_
    have e : m₁ + 1 - a' = a + (w + 1) := by omega
    rw [e]; exact c₁'
  have k1' : IsCut (antiT L₁) (a' + (w + 1)) := by
    refine isCut_antiT_of L₁ (by omega) ?_
    have e : m₁ + 1 - (a' + (w + 1)) = a := by omega
    rw [e]; exact c₁
  have k2 : IsCut (antiT L₂) (0 + (w + 1)) := by
    refine isCut_antiT_of L₂ (by omega) ?_
    have e : m₂ + 1 - (0 + (w + 1)) = b₂ := by omega
    rw [e]; exact c₂
  refine initialCap_of_windows (isPaddedInverse_antiT hL₁) h0₁' (isPaddedInverse_antiT hL₂) h0₂'
    hw₁' hw₂ k1 k1' k2
    (turned_low_iff hb₁ hb₂ hw₁₀ hw₂ hr₁ hr₂ hlowI)
    (turned_low_iff hb₁ hb₂ hw₁₀ hw₂ hr₁ hr₂ hlowC) ?_ ?_
  · intro x hx
    rw [mem_winSel_rev' (by omega) hw₁' hw₁] at ⊢
    rw [mem_winSel_rev' hb₂ hw₂ hr₂] at hx
    exact hT hx
  · intro x hx
    rw [mem_winSel_rev' (by omega) hw₁' hw₁] at hx
    rcases Finset.mem_insert.mp (hR hx) with h | h
    · refine Finset.mem_insert.mpr (Or.inl ?_)
      have : x = Fin.rev (Fin.last w) := by rw [← h]; simp
      rw [this]; simp
    · refine Finset.mem_insert.mpr (Or.inr ?_)
      rw [mem_winSel_rev' hb₂ hw₂ hr₂]
      exact h

/-- **The cap identification at board level, with the turned initial half.**  `I` is the head of
`L₂` at the window `0`, `T` its head at the terminal window `b₂`, `N` the head of `L₁` at the
window `a`, and
`W = H U U'` the product of the gauges of `L₁` and of its turn.  The selections of the first and
of the last windows of the two boards agree, the window of `L₁` lies between the initial and the
terminal selections of `L₂` as in `lem:include`, and the cuts are those of the windows. -/
theorem capIdentification_pair_of_windows {m₁ m₂ w a a' b₂ : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁) (h0₁ : (0 : Fin (m₁ + 1)) ∉ C₁)
    (hl₁ : Fin.last m₁ ∉ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (h0₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hl₂ : Fin.last m₂ ∉ I₂)
    (h₁ : a + (w + 1) + a' = m₁ + 1) (hb₂ : b₂ + (w + 1) + 0 = m₂ + 1)
    (hw₁ : a + (w + 1) ≤ m₁ + 1) (hw₁' : a' + (w + 1) ≤ m₁ + 1) (hw₁₀ : 0 + (w + 1) ≤ m₁ + 1)
    (hr₁ : (m₁ - w) + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1)
    (hr₂ : b₂ + (w + 1) ≤ m₂ + 1)
    (c₁ : IsCut L₁ a) (c₁' : IsCut L₁ (a + (w + 1))) (c₂ : IsCut L₂ b₂)
    (c₂' : IsCut L₂ (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I₁ ↔ ρ ∈ posSet I₂)
    (hI : winSel 0 w hw₂ I₂ ⊆ winSel a w hw₁ I₁)
    (hC : winSel a w hw₁ C₁ ⊆ insert 0 (winSel 0 w hw₂ C₂))
    (tC : winSel (m₁ - w) w hr₁ C₁ = winSel b₂ w hr₂ C₂)
    (tI : winSel (m₁ - w) w hr₁ I₁ = winSel b₂ w hr₂ I₂)
    (hT : winSel b₂ w hr₂ C₂ ⊆ winSel a w hw₁ C₁)
    (hR : winSel a w hw₁ I₁ ⊆ insert (Fin.last w) (winSel b₂ w hr₂ I₂)) :
    InitialCap (Operators.blk (projOp m₂ (antiT L₂) jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp m₁ (antiT L₁) jtSeries) a' a' (w + 1)) ∧
      CapIdentification (jtSeries * unitU m₁ L₁ jtSeries * unitU m₁ (antiT L₁) jtSeries)
        (Operators.blk (projOp m₂ L₂ jtSeries) 0 0 (w + 1))
        (Operators.blk (projOp m₂ L₂ jtSeries) b₂ b₂ (w + 1))
        (Operators.blk (projOp m₁ L₁ jtSeries) a a (w + 1)) := by
  have hb₁ : (m₁ - w) + (w + 1) + 0 = m₁ + 1 := by omega
  have hwm₁ : w ≤ m₁ := by omega
  -- the turned initial half
  have hcapT := initialCap_turned_of_windows hL₁ hl₁ hL₂ hl₂ h₁ hb₁ hb₂ hw₁ hw₁' hw₁₀ hr₁ hw₂ hr₂
    c₁ c₁' c₂ tC tI hT hR
  refine ⟨hcapT, initialCap_of_windows hL₁ h0₁ hL₂ h0₂ hw₁ hw₂ c₁ c₁' c₂' hlowC hlowI hI hC, ?_⟩
  intro x hx
  -- the gauges
  have h0₁' : (0 : Fin (m₁ + 1)) ∉ I₁.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₁
  have h0₂' : (0 : Fin (m₂ + 1)) ∉ I₂.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hl₂
  have k2 : IsCut (antiT L₂) (0 + (w + 1)) := by
    refine isCut_antiT_of L₂ (by omega) ?_
    have e : m₂ + 1 - (0 + (w + 1)) = b₂ := by omega
    rw [e]; exact c₂
  have hU₁ : constantCoeff (unitU m₁ L₁ jtSeries) = 1 := unitU_const hL₁ h0₁
  have hU₂ : constantCoeff (unitU m₂ L₂ jtSeries) = 1 := unitU_const hL₂ h0₂
  have hU₁' : constantCoeff (unitU m₁ (antiT L₁) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hL₁) h0₁'
  have hU₂' : constantCoeff (unitU m₂ (antiT L₂) jtSeries) = 1 :=
    unitU_const (isPaddedInverse_antiT hL₂) h0₂'
  have gU : ∀ n ≤ w, coeff n (unitU m₁ L₁ jtSeries) = coeff n (unitU m₂ L₂ jtSeries) :=
    unitU_low_eq hL₁ h0₁ hL₂ h0₂ hwm₁ hw₂ c₂' hlowC hlowI
  have gU' : ∀ n ≤ w, coeff n (unitU m₁ (antiT L₁) jtSeries) =
      coeff n (unitU m₂ (antiT L₂) jtSeries) :=
    unitU_low_eq (isPaddedInverse_antiT hL₁) h0₁' (isPaddedInverse_antiT hL₂) h0₂' hwm₁ hw₂ k2
      (turned_low_iff hb₁ hb₂ hw₁₀ hw₂ hr₁ hr₂ tI) (turned_low_iff hb₁ hb₂ hw₁₀ hw₂ hr₁ hr₂ tC)
  have gW : Operators.gram w (jtSeries * unitU m₂ L₂ jtSeries * unitU m₂ (antiT L₂) jtSeries) =
      Operators.gram w (jtSeries * unitU m₁ L₁ jtSeries * unitU m₁ (antiT L₁) jtSeries) := by
    refine gram_congr fun n hn => ?_
    exact (coeff_mul_low_eq (coeff_mul_low_eq (fun _ _ => rfl) (fun k hk => (gU k hk).symm))
      (fun k hk => (gU' k hk).symm) n hn)
  -- the star duality at the two boards
  have hHc : constantCoeff (jtSeries : LambdaField⟦X⟧) = 1 := constantCoeff_jtSeries
  have hW₁ : constantCoeff
      (jtSeries * unitU m₁ L₁ jtSeries * unitU m₁ (antiT L₁) jtSeries) ≠ 0 := by
    rw [map_mul, map_mul, hHc, hU₁, hU₁']; simp
  have hdual₁ := blk_projOp_antiT_adj (w := w) (m := m₁) (a := a) (a' := a') h₁ c₁ c₁'
    (by
      refine isCut_antiT_of L₁ (by omega) ?_
      have e : m₁ + 1 - a' = a + (w + 1) := by omega
      rw [e]; exact c₁')
    (by
      refine isCut_antiT_of L₁ (by omega) ?_
      have e : m₁ + 1 - (a' + (w + 1)) = a := by omega
      rw [e]; exact c₁)
    (by rw [hU₁]; exact one_ne_zero) (by rw [hU₁']; exact one_ne_zero)
  have hct : IsCut L₂ (b₂ + (w + 1)) := by
    intro k l hk hl
    unfold Operators.ext
    have : ¬ (k < m₂ + 1 ∧ l < m₂ + 1) := by omega
    simp only [this, ↓reduceDIte]
  have hdual₂ := blk_projOp_antiT_adj (w := w) (m := m₂) (a := b₂) (a' := 0) hb₂ c₂ hct
    (isCut_zero' _) k2 (by rw [hU₂]; exact one_ne_zero) (by rw [hU₂']; exact one_ne_zero)
  rw [gW] at hdual₂
  set G := Operators.gram w (jtSeries * unitU m₁ L₁ jtSeries * unitU m₁ (antiT L₁) jtSeries) with hG
  have hGu := isUnit_det_gram (w := w) hW₁
  have hGs := gram_symm (w := w) (jtSeries * unitU m₁ L₁ jtSeries * unitU m₁ (antiT L₁) jtSeries)
  -- `T = adj J`, `N = adj N'`
  have eT : Operators.blk (projOp m₂ L₂ jtSeries) b₂ b₂ (w + 1) =
      adj G (Operators.blk (projOp m₂ (antiT L₂) jtSeries) 0 0 (w + 1)) := by
    rw [hdual₂, adj_adj hGu hGs]
  have eN : Operators.blk (projOp m₁ L₁ jtSeries) a a (w + 1) =
      adj G (Operators.blk (projOp m₁ (antiT L₁) jtSeries) a' a' (w + 1)) := by
    rw [hdual₁, adj_adj hGu hGs]
  rw [eT, eN]
  set J := Operators.blk (projOp m₂ (antiT L₂) jtSeries) 0 0 (w + 1)
  set N' := Operators.blk (projOp m₁ (antiT L₁) jtSeries) a' a' (w + 1)
  have hΔ : ∀ i j, i ≠ 0 → (N' - J) i j = 0 := fun i j hi => by
    rw [Matrix.sub_apply, hcapT i j hi, sub_self]
  have := adj_first_row_kills (w := w) _ (N' - J) hΔ x hx
  rw [adj_sub, Matrix.sub_mulVec, sub_eq_zero] at this
  exact this.symm

/-- **The cap identification at board level.**  See `capIdentification_pair_of_windows`. -/
theorem capIdentification_of_windows {m₁ m₂ w a a' b₂ : ℕ}
    {L₁ : Matrix (Fin (m₁ + 1)) (Fin (m₁ + 1)) LambdaField} {C₁ I₁ : Finset (Fin (m₁ + 1))}
    {L₂ : Matrix (Fin (m₂ + 1)) (Fin (m₂ + 1)) LambdaField} {C₂ I₂ : Finset (Fin (m₂ + 1))}
    (hL₁ : IsPaddedInverse (mulMat m₁ jtSeries) L₁ C₁ I₁) (h0₁ : (0 : Fin (m₁ + 1)) ∉ C₁)
    (hl₁ : Fin.last m₁ ∉ I₁)
    (hL₂ : IsPaddedInverse (mulMat m₂ jtSeries) L₂ C₂ I₂) (h0₂ : (0 : Fin (m₂ + 1)) ∉ C₂)
    (hl₂ : Fin.last m₂ ∉ I₂)
    (h₁ : a + (w + 1) + a' = m₁ + 1) (hb₂ : b₂ + (w + 1) + 0 = m₂ + 1)
    (hw₁ : a + (w + 1) ≤ m₁ + 1) (hw₁' : a' + (w + 1) ≤ m₁ + 1) (hw₁₀ : 0 + (w + 1) ≤ m₁ + 1)
    (hr₁ : (m₁ - w) + (w + 1) ≤ m₁ + 1) (hw₂ : 0 + (w + 1) ≤ m₂ + 1)
    (hr₂ : b₂ + (w + 1) ≤ m₂ + 1)
    (c₁ : IsCut L₁ a) (c₁' : IsCut L₁ (a + (w + 1))) (c₂ : IsCut L₂ b₂)
    (c₂' : IsCut L₂ (0 + (w + 1)))
    (hlowC : ∀ c < w + 1, c ∈ posSet C₁ ↔ c ∈ posSet C₂)
    (hlowI : ∀ ρ < w + 1, ρ ∈ posSet I₁ ↔ ρ ∈ posSet I₂)
    (hI : winSel 0 w hw₂ I₂ ⊆ winSel a w hw₁ I₁)
    (hC : winSel a w hw₁ C₁ ⊆ insert 0 (winSel 0 w hw₂ C₂))
    (tC : winSel (m₁ - w) w hr₁ C₁ = winSel b₂ w hr₂ C₂)
    (tI : winSel (m₁ - w) w hr₁ I₁ = winSel b₂ w hr₂ I₂)
    (hT : winSel b₂ w hr₂ C₂ ⊆ winSel a w hw₁ C₁)
    (hR : winSel a w hw₁ I₁ ⊆ insert (Fin.last w) (winSel b₂ w hr₂ I₂)) :
    CapIdentification (jtSeries * unitU m₁ L₁ jtSeries * unitU m₁ (antiT L₁) jtSeries)
      (Operators.blk (projOp m₂ L₂ jtSeries) 0 0 (w + 1))
      (Operators.blk (projOp m₂ L₂ jtSeries) b₂ b₂ (w + 1))
      (Operators.blk (projOp m₁ L₁ jtSeries) a a (w + 1)) :=
  (capIdentification_pair_of_windows hL₁ h0₁ hl₁ hL₂ h0₂ hl₂ h₁ hb₂ hw₁ hw₁' hw₁₀ hr₁ hw₂ hr₂
    c₁ c₁' c₂ c₂' hlowC hlowI hI hC tC tI hT hR).2

end SkewRestorationClock.Strip
