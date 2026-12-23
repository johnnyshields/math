-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/ActivationProofs5Landing.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/ActivationProofs5Landing.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/ActivationProofs5Landing.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.ActivationProofs5Window

/-!
# The end windows of a landing and the phases of the matched marks

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:activation` and the proof of
`rt:preprocessing` (`sec:comparison`): the first and last `r` windows of `E = V ∘_μ J` and
`U = V' ∘_μ J` come from the same `J`, so the closed boundary words of `E` and `U` agree on
`[1, r - 1]` and on `[S - r + 1, S - 1]` (`words_E_U_first`, `words_E_U_last`,
`windowAgree_landing`), and the agreement passes to the antitransposes (`windowAgree_anti`).  A
`MatchedPair` of legal case-(a) marks of the same width `w < r` with a common lower copy on two
diagrams that agree on both windows has the same phases (`phases_eq`) and the same mark lists
(`ordBp_eq_of_matched`, `ordCp_eq_of_matched`), so `globalScalar_eq_of_matched` is the ordinary-case
comparison of `𝒢_Q(E)` and `𝒢_Q(U)` with no hypothesis on the finsets.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison

section Words

variable (L : LandingData)

theorem landing_span_E_eq : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width :=
  MarkedInner.span_compose L.connV L.legal

theorem span_U_eq : (span L.U : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := by
  have h := MarkedInner.span_compose L.connV' L.legal
  rw [← L.span_eq] at h
  exact h

theorem span_E_U : span L.E = span L.U := by
  have := landing_span_E_eq L
  have := span_U_eq L
  omega

theorem words_E_U_first {k : ℤ} (h1 : 1 ≤ k) (h2 : k ≤ L.μ.period - 1) :
    wordA L.E k = wordA L.U k ∧ wordB L.E k = wordB L.U k := by
  have a := L.legal.wordA_compose_first L.connV h1 h2
  have b := L.legal.wordB_compose_first L.connV h1 h2
  have a' := L.legal.wordA_compose_first L.connV' h1 h2
  have b' := L.legal.wordB_compose_first L.connV' h1 h2
  exact ⟨a.trans a'.symm, b.trans b'.symm⟩

theorem words_E_U_last {k : ℤ}
    (h1 : (span L.E : ℤ) - L.μ.period + 1 ≤ k) (h2 : k ≤ (span L.E : ℤ) - 1) :
    wordA L.E k = wordA L.U k ∧ wordB L.E k = wordB L.U k := by
  have hE := landing_span_E_eq L
  have hU := span_U_eq L
  have hk1 : ((span L.V : ℤ) - 1) * L.μ.period + L.μ.width + 1 ≤ k := by
    have e : ((span L.V : ℤ) - 1) * L.μ.period = (span L.V : ℤ) * L.μ.period - L.μ.period := by ring
    rw [e]; omega
  have hk2 : k ≤ (span (L.μ.compose L.V) : ℤ) - 1 := by
    change k ≤ (span L.E : ℤ) - 1; exact h2
  have hk2' : k ≤ (span (L.μ.compose L.V') : ℤ) - 1 := by
    change k ≤ (span L.U : ℤ) - 1; rw [← span_E_U L]; exact h2
  have a := L.legal.words_compose_last L.connV hk1 hk2
  have a' := L.legal.words_compose_last L.connV' (by rw [← L.span_eq]; exact hk1) hk2'
  rw [← L.span_eq] at a'
  exact ⟨a.1.trans a'.1.symm, a.2.trans a'.2.symm⟩

end Words

/-- The closed boundary words of two diagrams agree on the first window `[1, w]` and on the last
window `[S - w, S - 1]`, and the spans agree. -/
def WindowAgree (E U : Diagram) (w : ℕ) : Prop :=
  span E = span U ∧ ∀ k : ℤ, (1 ≤ k ∧ k ≤ w ∨ (span E : ℤ) - w ≤ k ∧ k ≤ (span E : ℤ) - 1) →
    Xw E k = Xw U k ∧ Yw E k = Yw U k

/-- The sources of a landing agree on both windows of the original width. -/
theorem windowAgree_landing (L : LandingData) : WindowAgree L.E L.U L.w := by
  refine ⟨span_E_U L, fun k hk => ?_⟩
  have hr := L.w_lt
  have hE := landing_span_E_eq L
  have hsp : (span L.E : ℤ) = (span L.U : ℤ) := by rw [span_E_U L]
  have hMr : L.μ.period ≤ (span L.V : ℤ) * L.μ.period := by
    have := L.span_ge
    have : (1 : ℤ) ≤ span L.V := by omega
    nlinarith
  generalize (span L.V : ℤ) * L.μ.period = X at hE hMr
  have hk1 : 1 ≤ k := by rcases hk with h | h <;> omega
  have hk2 : k < (span L.E : ℤ) := by rcases hk with h | h <;> omega
  have hk2' : k < (span L.U : ℤ) := by rw [← hsp]; exact hk2
  rw [Xw_of_mem hk1 hk2, Xw_of_mem hk1 hk2', Yw_of_mem hk1 hk2, Yw_of_mem hk1 hk2']
  have hv := (period_span L.legal).2
  have hrp := (period_span L.legal).1
  rcases hk with h | h
  · have := words_E_U_first L hk1 (by omega)
    exact ⟨this.2, this.1⟩
  · have := words_E_U_last L (by omega) h.2
    exact ⟨this.2, this.1⟩

/-- The agreement of the windows passes to the antitransposes. -/
theorem windowAgree_anti {E U : Diagram} {w : ℕ} (hE : IsConnectedSkew E) (hU : IsConnectedSkew U)
    (hwS : (w : ℤ) ≤ span E) (h : WindowAgree E U w) : WindowAgree (antitranspose E) (antitranspose U) w := by
  obtain ⟨hs, hk⟩ := h
  have e1 : span (antitranspose E) = span E := span_antitranspose
  have e2 : span (antitranspose U) = span U := span_antitranspose
  refine ⟨by rw [e1, e2, hs], fun k hk' => ?_⟩
  have hk'' : 1 ≤ k ∧ k ≤ w ∨ (span E : ℤ) - w ≤ k ∧ k ≤ (span E : ℤ) - 1 := by
    have e1' : ((span (antitranspose E) : ℕ) : ℤ) = span E := by rw [e1]
    rw [e1'] at hk'; exact hk'
  have hSp : 1 ≤ (span E : ℤ) := span_pos hE
  have h0 : 0 ≤ k := by rcases hk'' with h | h <;> omega
  have h1 : k ≤ span E := by rcases hk'' with h | h <;> omega
  have h1' : k ≤ span U := by rw [← hs]; exact h1
  have := hk k hk''
  rw [Xw_antitranspose hE h0 h1, Xw_antitranspose hU h0 h1', Yw_antitranspose hE h0 h1,
    Yw_antitranspose hU h0 h1', this.1, this.2]
  exact ⟨rfl, rfl⟩

/-- A matched pair of upper marks of width `w` on `E` and `U`: the same lower copy and attachment
case, and the same boundary words of the sources on both windows. -/
structure MatchedPair (E U : Diagram) (w : ℕ) (ω ω' : MarkedInner) : Prop where
  legal : ω.IsLegal
  legal' : ω'.IsLegal
  hE : ω.E = E
  hU : ω'.E = U
  hw : ω.width = w
  hw' : ω'.width = w
  hW : ω.W = ω'.W
  hcase : ω.case = ω'.case
  win : WindowAgree E U w

section Phases

variable {E U : Diagram} {w : ℕ} {ω ω' : MarkedInner} {s t s' t' : ℤ}
variable (h : MatchedPair E U w ω ω') (hca : ω.case = .a) (hWn : ω.W.Nonempty)
include h hca hWn

theorem period_eq_of_matched : ω.period = (span E : ℤ) - w ∧ ω'.period = (span E : ℤ) - w := by
  have e1 := (period_span h.legal).2
  have e2 := (period_span h.legal').2
  have hs : (span E : ℤ) = span U := by rw [h.win.1]
  rw [h.hE] at e1
  rw [h.hU, ← hs] at e2
  have := h.hw
  have := h.hw'
  omega

theorem phases_eq (hph : ω.IsPhases s t) (hph' : ω'.IsPhases s' t') : s = s' ∧ t = t' := by
  have hW' : ω'.W.Nonempty := h.hW ▸ hWn
  have hca' : ω'.case = .a := h.hcase ▸ hca
  have hq := period_eq_of_matched h hca hWn
  obtain ⟨hs1, hsv, ht0, htv, -, -, hsp, -, hX, -, -, -, hY, -⟩ :=
    ordWords h.legal hWn hca hph
  obtain ⟨hs1', hsv', ht0', htv', -, -, hsp', -, hX', -, -, -, hY', -⟩ :=
    ordWords h.legal' hW' hca' hph'
  have hw := h.hw
  have hw' := h.hw'
  have hmain : ∀ b : ℤ, 1 ≤ b → b < ω.width →
      Xw ω.E b = Xw ω'.E b ∧ Yw ω.E b = Yw ω'.E b ∧
      Xw ω.E (ω.period + b) = Xw ω'.E (ω'.period + b) ∧
      Yw ω.E (ω.period + b) = Yw ω'.E (ω'.period + b) := by
    intro b hb1 hb2
    have h1 := h.win.2 b (Or.inl ⟨hb1, by omega⟩)
    have h2 := h.win.2 ((span E : ℤ) - w + b) (Or.inr ⟨by omega, by omega⟩)
    rw [h.hE, h.hU, hq.1, hq.2]
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩
  constructor
  · by_contra hne
    have hlt : s < ω.width ∨ s' < ω.width := by
      by_contra hc
      push_neg at hc
      omega
    rcases hlt with hlt | hlt
    · have a := hX s (by omega) hlt
      have b := hX' s (by omega) (by omega)
      have m := hmain s (by omega) hlt
      rw [if_pos rfl] at a
      rw [if_neg hne] at b
      have := m.1
      have := m.2.2.1
      omega
    · have a := hX' s' (by omega) (by omega)
      have b := hX s' (by omega) hlt
      have m := hmain s' (by omega) hlt
      rw [if_pos rfl] at a
      rw [if_neg (Ne.symm hne)] at b
      have := m.1
      have := m.2.2.1
      omega
  · by_contra hne
    have hpos : 1 ≤ t ∨ 1 ≤ t' := by omega
    rcases hpos with hp | hp
    · have a := hY t hp (by omega)
      have b := hY' t hp (by omega)
      have m := hmain t hp (by omega)
      rw [if_pos rfl] at a
      rw [if_neg hne] at b
      have := m.2.1
      have := m.2.2.2
      omega
    · have a := hY' t' hp (by omega)
      have b := hY t' hp (by omega)
      have m := hmain t' hp (by omega)
      rw [if_pos rfl] at a
      rw [if_neg (Ne.symm hne)] at b
      have := m.2.1
      have := m.2.2.2
      omega

theorem ordBp_eq_of_matched : ordBp ω = ordBp ω' := by
  unfold ordBp
  have hwe : ω.width = ω'.width := by rw [h.hw, h.hw']
  rw [hwe]
  refine Finset.filter_congr fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  have := (h.win.2 k (Or.inl ⟨hk1, by rw [← h.hw']; exact_mod_cast hk2⟩)).1
  rw [h.hE, h.hU, this]

theorem ordCp_eq_of_matched (t : ℤ) : ordCp ω t = ordCp ω' t := by
  unfold ordCp
  have hwe : ω.width = ω'.width := by rw [h.hw, h.hw']
  rw [hwe]
  refine Finset.filter_congr fun k hk => ?_
  obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
  rw [h.hE, h.hU]
  rcases eq_or_lt_of_le hk1 with h0 | h0
  · subst h0; rw [Yw_zero, Yw_zero]
  · have := (h.win.2 k (Or.inl ⟨by omega, by rw [← h.hw']; exact_mod_cast hk2⟩)).2
    rw [this]

/-- **The ordinary-case comparison of the global scalars.**  At a matched pair of legal case-(a)
upper marks with a common nonempty lower copy whose sources agree on both windows, and with equal
whole parents, `𝒢_Q(E) = 𝒢_Q(U)` for `Q = S - w`. -/
theorem globalScalar_eq_of_matched
    (hpar : cellSchur (twoCopy ω) = cellSchur (twoCopy ω')) (hsch : cellSchur E = cellSchur U) :
    diagramGlobalScalar E ((span E : ℤ) - w) = diagramGlobalScalar U ((span E : ℤ) - w) := by
  have hW' : ω'.W.Nonempty := h.hW ▸ hWn
  obtain ⟨s, t, hph⟩ := (show ω.IsLegalNonempty from ⟨h.legal, hWn⟩).exists_phases
  obtain ⟨s', t', hph'⟩ := (show ω'.IsLegalNonempty from ⟨h.legal', hW'⟩).exists_phases
  obtain ⟨rfl, rfl⟩ := phases_eq h hca hWn hph hph'
  have hca' : ω'.case = .a := h.hcase ▸ hca
  have e1 := ordinaryActivation_proved h.legal hWn hca hph
  have e2 := ordinaryActivation_proved h.legal' hW' hca' hph'
  have hq := period_eq_of_matched h hca hWn
  have hsU : (span E : ℤ) = span U := by rw [h.win.1]
  have hG1 : diagramGlobalScalar ω.E ((span ω.E : ℤ) - ω.width) =
      diagramGlobalScalar E ((span E : ℤ) - w) := by rw [h.hE, h.hw]
  have hG2 : diagramGlobalScalar ω'.E ((span ω'.E : ℤ) - ω'.width) =
      diagramGlobalScalar U ((span E : ℤ) - w) := by rw [h.hU, h.hw', ← hsU]
  have hpos : 0 < ω.width := by have := (ordWords h.legal hWn hca hph).2.2.2.2.1; omega
  have hpos' : 0 < ω'.width := by have := (ordWords h.legal' hW' hca' hph').2.2.2.2.1; omega
  have hBe : contactB hh (srcB ω) (srcC ω t) s t = contactB hh (srcB ω') (srcC ω' t) s t :=
    contactB_congr (ordBp_eq_of_matched h hca hWn) (ordCp_eq_of_matched h hca hWn t)
  have hAe : markA hh (srcB ω) (srcC ω t) s t = markA hh (srcB ω') (srcC ω' t) s t :=
    markA_congr (ordBp_eq_of_matched h hca hWn) (ordCp_eq_of_matched h hca hWn t)
  have hk : dhZ (⟨ω'.width, hpos'⟩ : ℕ+) = dhZ (⟨ω.width, hpos⟩ : ℕ+) := by
    have : (⟨ω'.width, hpos'⟩ : ℕ+) = ⟨ω.width, hpos⟩ := PNat.eq (by simp [h.hw, h.hw'])
    rw [this]
  rw [hG1] at e1
  rw [hG2] at e2
  have hs1 : cellSchur ω.E = cellSchur E := by rw [h.hE]
  have hs2 : cellSchur ω'.E = cellSchur U := by rw [h.hU]
  rw [hs1] at e1
  rw [hs2, ← hsch, ← hpar, ← hBe, ← hAe, hk] at e2
  exact mul_left_cancel₀ (contactB_ne_zero h.legal hWn hca hph) (e1.trans e2.symm)

end Phases

end SkewRibbonRecognition
