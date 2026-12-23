-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/TwoCopyWords.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/TwoCopyWords.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/TwoCopyWords.lean (dependency closure of the cell admission)
import SkewCoframeRigidity.Coframe.Coprime
import SkewRibbonRecognition.Comparison.ActualSupport
import SkewRibbonRecognition.Comparison.TwoCopySplice

/-!
# The flag lists of the actual two-copy diagram

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Whole currents and the first
complete grade" (`app:physical`, `ph:rectangular-splice`), the flag formulas
`X_F = (Q + X) ∪ (X \ {S})`, `Y_F = (Q + (Y \ {0})) ∪ Y` for the actual two-copy diagram
`F = Row₂ ∘_ω A` of a horizontal row mark.

A horizontal row mark is a legal marked inner of case (a) whose two copies each lie in one end row
of `A`: the closed words of `A` vanish on the marked positions `0 < k < w` and `Q < k < S`.  The
empty mark is the case `w = 0`.

* `Xw_twoCopy`, `Yw_twoCopy`: with phases `(w, 0)`, the closed words of `F` are those of `A` on
  `[0, Q]` and those of `A` shifted by `Q` beyond, except that the top row `S` of `A` is not a row
  of `F` at `w = 0`.
  The variable slots `jQ + w` (rows) and `jQ` (columns) are read by the port table at `j = 0, 1, 2`
  and the remaining positions repeat the native word.
* `mem_betaX_iff_Xw`, `mem_betaY_iff_Yw`: membership in a beta list is the closed word.
* `exists_cellProfile_of_betas`: a connected diagram whose beta sets are the ranges of two
  strictly decreasing lists of length `m + 1` has profile with exactly these lists.
* `hasPhases_of_endRows`: single-row end windows (`EndRows`) force the phases `(w, 0)`.
* `twoCopyFlags_of_endRows`: the assertion `TwoCopyFlags ω` holds for every legal row mark with
  single-row end windows, and `cellSchur_twoCopy_of_endRows` is `ph:rectangular-splice` for it.
  A case (a) mark whose lower copy has two rows violates the flag formula, so the hypothesis is
  needed; `scripts/check_two_copy_flags.py` confirms on small diagrams that the formula holds
  exactly on the marks satisfying it, and that both kinds occur.  `RowMark.lean` derives
  `EndRows` from the paper's hypothesis that the mark is a horizontal row mark.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing

/-! ### Beta lists and closed words -/

theorem mem_betaX_iff_Xw {D : Diagram} (hD : IsConnectedSkew D) (k : ℤ) :
    k ∈ betaX D ↔ 1 ≤ k ∧ k ≤ (span D : ℤ) ∧ Xw D k = 1 := by
  refine ⟨fun hk => ?_, fun ⟨h1, h2, h3⟩ => mem_betaX_of_Xw hD h1 h2 h3⟩
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hk
  have hsp := span_eq_xi_zero hD
  set P := (cellProfile D).2
  have h1 := P.xi_pos i
  have h2 : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  refine ⟨h1, by omega, ?_⟩
  rcases h2.lt_or_eq with h2 | h2
  · rw [Xw_of_mem h1 (by omega), Endpoints.wordB_eq_betaX hD h1 (by omega), if_pos hk]
  · rw [h2, ← hsp, Xw_span (by omega)]

theorem mem_betaY_iff_Yw {D : Diagram} (hD : IsConnectedSkew D) (k : ℤ) :
    k ∈ betaY D ↔ 0 ≤ k ∧ k < (span D : ℤ) ∧ Yw D k = 1 := by
  have hsp := span_eq_xi_zero hD
  constructor
  · intro hk
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hk
    set P := (cellProfile D).2
    have h0 : P.zeta (Fin.last _) ≤ P.zeta j := P.zeta_strictAnti.antitone (Fin.le_last j)
    have hl := P.zeta_last
    have h3 := P.xi_sub_zeta j
    have h4 := P.r_pos j
    have h5 : P.xi j ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le j)
    refine ⟨by omega, by omega, ?_⟩
    rcases (show 0 ≤ P.zeta j by omega).lt_or_eq with h6 | h6
    · rw [Yw_of_mem (by omega) (by omega), Endpoints.wordA_eq_betaY hD (by omega) (by omega),
        if_pos hk]
    · rw [← h6, Yw_zero]
  · rintro ⟨h0, h1, h2⟩
    rcases h0.lt_or_eq with h0 | h0
    · rw [Yw_of_mem (by omega) h1, Endpoints.wordA_eq_betaY hD (by omega) h1] at h2
      by_contra h
      rw [if_neg h] at h2
      exact absurd h2 (by norm_num)
    · rw [← h0]
      exact Finset.mem_image.mpr ⟨Fin.last _, Finset.mem_univ _, (cellProfile D).2.zeta_last⟩

/-- A connected diagram whose beta sets are the ranges of strictly decreasing lists `f`, `g` of
length `m + 1` has a profile with `m + 1` rows and exactly these beta lists. -/
theorem exists_cellProfile_of_betas {D : Diagram} {m : ℕ} (f g : Fin (m + 1) → ℤ)
    (hf : StrictAnti f) (hg : StrictAnti g) (hX : ∀ k, k ∈ betaX D ↔ ∃ a, f a = k)
    (hY : ∀ k, k ∈ betaY D ↔ ∃ a, g a = k) :
    ∃ P' : Profile m, cellProfile D = ⟨m, P'⟩ ∧ (∀ a, P'.xi a = f a) ∧ ∀ a, P'.zeta a = g a := by
  have hX' : ∀ k, (∃ i, (cellProfile D).2.xi i = k) ↔ ∃ a, f a = k := fun k => by
    rw [← hX k, Endpoints.mem_betaX_iff]
  have hY' : ∀ k, (∃ i, (cellProfile D).2.zeta i = k) ↔ ∃ a, g a = k := fun k => by
    rw [← hY k, Endpoints.mem_betaY_iff]
  generalize cellProfile D = σ at hX' hY' ⊢
  obtain ⟨n', P⟩ := σ
  have hrx : Set.range P.xi = Set.range f := Set.ext fun k => hX' k
  have hry : Set.range P.zeta = Set.range g := Set.ext fun k => hY' k
  have hcard : n' + 1 = m + 1 := by
    have e1 := Set.ncard_range_of_injective P.xi_strictAnti.injective
    have e2 := Set.ncard_range_of_injective hf.injective
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at e1 e2
    rw [← e1, ← e2, hrx]
  obtain rfl : n' = m := by omega
  refine ⟨P, rfl, fun a => ?_, fun a => ?_⟩
  · exact congrFun (SkewCoframeRigidity.Coframe.strictAnti_eq_of_range_eq P.xi_strictAnti hf hrx) a
  · exact congrFun
      (SkewCoframeRigidity.Coframe.strictAnti_eq_of_range_eq P.zeta_strictAnti hg hry) a

/-! ### The closed words of the two-copy diagram -/

theorem row2_connected : IsConnectedSkew row2 := by unfold row2; decide

theorem span_row2 : (span row2 : ℤ) = 2 := by
  have := span_eq_of_isConnectedSkew row2_connected
  have h1 : maxContent row2 = 1 := by decide
  have h2 : minContent row2 = 0 := by decide
  omega

theorem Xw_row2_one : Xw row2 1 = 0 := by decide

theorem Yw_row2_one : Yw row2 1 = 0 := by decide

/-- The block-zero port of the single-cell composite. -/
theorem port_zero {μ : MarkedInner} (hμ : μ.IsLegal) {s t : ℤ} (hph : μ.HasPhases s t) :
    portDecode μ.case s t μ.period μ.E 0 = (0, 1) := by
  have hp := hμ.compose_ports hph cell1_connected 0 le_rfl (by rw [span_cell1]; omega)
  rw [Xw_zero, Yw_zero, cell1, MarkedInner.compose_singleton'] at hp
  obtain ⟨hr, hsp⟩ := period_span hμ
  obtain ⟨hs0, hsw, ht0, htw⟩ := hasPhases_bounds hph
  have hE := hμ.1.1
  have e1 : ∀ x, 0 ≤ x → x ≤ (μ.width : ℤ) →
      Xw (translate (μ.origin {(0, 0)} (0, 0)) μ.E) (0 * μ.period + x) = Xw μ.E (0 * μ.period + x) := by
    intro x h0 h1
    rcases h0.lt_or_eq with h0 | h0
    · exact Xw_translate hE _ (by omega) (by omega)
    · subst h0; simp [Xw_zero]
  have e2 : ∀ x, 0 ≤ x → x ≤ (μ.width : ℤ) →
      Yw (translate (μ.origin {(0, 0)} (0, 0)) μ.E) (0 * μ.period + x) = Yw μ.E (0 * μ.period + x) := by
    intro x h0 h1
    rcases h0.lt_or_eq with h0 | h0
    · exact Yw_translate hE _ (by omega) (by omega)
    · subst h0; simp [Yw_zero]
  cases hc : μ.case <;> rw [hc] at hp <;> simp only [portDecode] at hp ⊢ <;>
    simpa only [e1 _ hs0 hsw, e1 _ ht0 htw, e2 _ hs0 hsw, e2 _ ht0 htw] using hp

theorem natPos_two {f k : ℤ} (hf : 1 ≤ f) (hk : 0 ≤ k) :
    natPos f 2 k = if k ≤ f then k else k - f := by
  unfold natPos
  split_ifs with h1 h2 h2
  · omega
  · omega
  · rw [Int.ediv_eq_zero_of_lt (by omega) (by omega)]; simp
  · have : 1 ≤ (k - 1) / f := by
      rw [Int.le_ediv_iff_mul_le (by omega)]; omega
    rw [min_eq_right (by omega)]; ring

/-- A position of `[0, 2Q + w]` with residue `w` is a port `j Q + w`, `0 ≤ j ≤ 2`. -/
theorem port_index {f w k : ℤ} (hw0 : 0 ≤ w) (hwf : w < f) (h0 : 0 ≤ k) (h1 : k < 3 * f)
    (hk : k % f = w) : ∃ j, 0 ≤ j ∧ j ≤ 2 ∧ k = j * f + w := by
  have e := Int.emod_add_ediv_mul k f
  refine ⟨k / f, ?_, ?_, by rw [hk] at e; linarith⟩
  · by_contra hn
    push_neg at hn
    have : k / f * f ≤ -f := by nlinarith
    omega
  · by_contra hn
    push_neg at hn
    have : 3 * f ≤ k / f * f := by nlinarith
    omega

section RowMark

variable {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a) (hph : ω.HasPhases ω.width 0)
include hl hc hph

theorem rowMark_ports :
    Xw ω.E ω.width = 0 ∧ Xw ω.E (ω.period + ω.width) = 1 ∧ Yw ω.E ω.period = 0 := by
  have h0 := port_zero hl hph
  have h1 := port_one hl hph
  rw [hc] at h0 h1
  simp only [portDecode, Prod.mk.injEq, zero_mul, one_mul, zero_add, add_zero] at h0 h1
  exact ⟨h0.1, h1.1, h1.2⟩

/-- **The row word of the two-copy diagram.** -/
theorem Xw_twoCopy {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Xw (twoCopy ω) k = if k ≤ ω.period then (if k = ω.period + ω.width then 0 else Xw ω.E k)
      else Xw ω.E (k - ω.period) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨pw, pS, -⟩ := rowMark_ports hl hc hph
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  by_cases hk : k % ω.period = ω.width
  · obtain ⟨j, hj0, hj2, rfl⟩ := port_index (by omega) hnar.2 h0 (by omega) hk
    have hp := hl.compose_ports hph row2_connected j hj0 (by rw [span_row2]; exact hj2)
    rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq] at hp
    unfold twoCopy
    rw [hp.1]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [Xw_zero, if_pos (by omega), if_neg (by omega)]; simpa using pw.symm
    · rw [Xw_row2_one]
      split_ifs with ha hb
      · rfl
      · omega
      · simp only [one_mul, add_sub_cancel_left]; exact pw.symm
    · have := Xw_span (P := row2) (by rw [span_row2]; omega)
      rw [span_row2] at this
      rw [this, if_neg (by nlinarith)]
      rw [show 2 * ω.period + ω.width - ω.period = ω.period + ω.width by ring, pS]
  · have hf2 : 2 ≤ ω.period := by
      by_contra hf
      have : ω.period = 1 := by omega
      rw [this, Int.emod_one] at hk
      omega
    have hsC : (span (ω.compose row2) : ℤ) = span (twoCopy ω) := rfl
    have hn := (hl.compose_native hph hf2 row2_connected k h0 (by omega)).1
    rw [hc] at hn
    have hn' := hn (by simp only [holesB, Finset.mem_singleton]; exact hk)
    change Xw (twoCopy ω) k = _ at hn'
    rw [hn', span_row2, natPos_two (by omega) h0]
    split_ifs with ha hb
    · exfalso
      apply hk
      rw [hb]
      have : ω.width = 0 := by omega
      simp [this]
    · rfl
    · rfl

/-- **The column word of the two-copy diagram.** -/
theorem Yw_twoCopy {k : ℤ} (h0 : 0 ≤ k) (h1 : k ≤ 2 * ω.period + ω.width) :
    Yw (twoCopy ω) k = if k ≤ ω.period then Yw ω.E k else Yw ω.E (k - ω.period) := by
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨-, -, pQ⟩ := rowMark_ports hl hc hph
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  by_cases hk : k % ω.period = 0
  · obtain ⟨j, hj0, hj2, rfl⟩ := port_index le_rfl (by omega) h0 (by omega) hk
    have hp := hl.compose_ports hph row2_connected j hj0 (by rw [span_row2]; exact hj2)
    rw [hc] at hp
    simp only [portDecode, Prod.mk.injEq, add_zero] at hp ⊢
    unfold twoCopy
    rw [hp.2]
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · simp only [zero_mul]
      rw [if_pos (by omega), Yw_zero, Yw_zero]
    · rw [Yw_row2_one, if_pos (by omega), one_mul, pQ]
    · have := Yw_span (P := row2) (by rw [span_row2]; omega)
      rw [span_row2] at this
      rw [this, if_neg (by nlinarith), show 2 * ω.period - ω.period = ω.period by ring, pQ]
  · have hf2 : 2 ≤ ω.period := by
      by_contra hf
      have : ω.period = 1 := by omega
      rw [this, Int.emod_one] at hk
      omega
    have hsC : (span (ω.compose row2) : ℤ) = span (twoCopy ω) := rfl
    have hn := (hl.compose_native hph hf2 row2_connected k h0 (by omega)).2
    rw [hc] at hn
    have hn' := hn (by simp only [holesA, Finset.mem_singleton]; exact hk)
    change Yw (twoCopy ω) k = _ at hn'
    rw [hn', span_row2, natPos_two (by omega) h0]
    split_ifs <;> rfl

end RowMark

/-! ### The flag lists -/

/-- The end windows of `A` are single rows: no row or column flag in `0 < k < w` or
`Q < k < S`. -/
def EndRows (ω : MarkedInner) : Prop :=
  ∀ k : ℤ, (0 < k ∧ k < ω.width) ∨ (ω.period < k ∧ k < ω.period + ω.width) →
    Xw ω.E k = 0 ∧ Yw ω.E k = 0

/-- Single-row end windows force the middle phases `(w, 0)`. -/
theorem hasPhases_of_endRows {ω : MarkedInner} (hl : ω.IsLegal) (hc : ω.case = .a)
    (hwin : EndRows ω) : ω.HasPhases ω.width 0 := by
  obtain ⟨s, t, hph⟩ := hl.exists_hasPhases
  have h0 := port_zero hl hph
  have h1 := port_one hl hph
  rw [hc] at h0 h1
  simp only [portDecode, Prod.mk.injEq, zero_mul, one_mul, zero_add] at h0 h1
  obtain ⟨hr, hsp⟩ := period_span hl
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩
  · have hw : ω.width = 0 := by unfold MarkedInner.width; rw [hW]; rfl
    rw [hw]; exact Or.inl ⟨hW, rfl, rfl⟩
  · obtain ⟨hs1, hsw, ht0, htw, -⟩ := id hp
    unfold MarkedInner.widthZ at hsw htw
    have ht : t = 0 := by
      by_contra ht
      have := (hwin t (Or.inl ⟨by omega, htw⟩)).2
      omega
    have hs : s = ω.width := by
      by_contra hs
      have := (hwin (ω.period + s) (Or.inr ⟨by omega, by omega⟩)).1
      omega
    subst ht hs
    exact Or.inr ⟨hW, hp⟩

variable {n : ℕ}

theorem flagRow_strictAnti (P : Profile n) (Q : ℤ) (h : ∀ i : Fin (n + 1), i ≠ 0 → P.xi i ≤ Q) :
    StrictAnti (flagRow P Q) := by
  intro a b hab
  rw [Fin.lt_def] at hab
  unfold flagRow
  split_ifs with hb ha ha
  · have := P.xi_strictAnti (show (⟨a.val, ha⟩ : Fin (n + 1)) < ⟨b.val, hb⟩ from hab)
    omega
  · omega
  · have h1 := h ⟨b.val - n, by omega⟩ (by rw [ne_eq, Fin.ext_iff]; simp; omega)
    have h2 := P.xi_pos ⟨a.val, ha⟩
    omega
  · have := P.xi_strictAnti (show (⟨a.val - n, by omega⟩ : Fin (n + 1)) < ⟨b.val - n, by omega⟩
      from by rw [Fin.lt_def]; simp; omega)
    exact this

theorem flagCol_strictAnti (P : Profile n) (Q : ℤ) (h : ∀ j : Fin (n + 1), P.zeta j ≤ Q) :
    StrictAnti (flagCol P Q) := by
  intro a b hab
  rw [Fin.lt_def] at hab
  unfold flagCol
  split_ifs with hb ha ha
  · have := P.zeta_strictAnti (show (⟨a.val, by omega⟩ : Fin (n + 1)) < ⟨b.val, by omega⟩ from hab)
    omega
  · omega
  · have h1 := h ⟨b.val - n, by omega⟩
    have h2 := P.zeta_strictAnti (show (⟨a.val, by omega⟩ : Fin (n + 1)) < Fin.last n from by
      rw [Fin.lt_def]; simp; omega)
    rw [P.zeta_last] at h2
    omega
  · exact P.zeta_strictAnti (show (⟨a.val - n, by omega⟩ : Fin (n + 1)) < ⟨b.val - n, by omega⟩
      from by rw [Fin.lt_def]; simp; omega)

theorem mem_betaX_profile {D : Diagram} {P : Profile n} (hP : cellProfile D = ⟨n, P⟩) (k : ℤ) :
    k ∈ betaX D ↔ ∃ i, P.xi i = k := by
  rw [Endpoints.mem_betaX_iff, hP]

theorem mem_betaY_profile {D : Diagram} {P : Profile n} (hP : cellProfile D = ⟨n, P⟩) (k : ℤ) :
    k ∈ betaY D ↔ ∃ j, P.zeta j = k := by
  rw [Endpoints.mem_betaY_iff, hP]

theorem xi_zero_profile {D : Diagram} (hD : IsConnectedSkew D) {P : Profile n}
    (hP : cellProfile D = ⟨n, P⟩) : (span D : ℤ) = P.xi 0 := by
  rw [span_eq_xi_zero hD, hP]

/-- **`ph:rectangular-splice`, the geometric assertion.**  A legal horizontal row mark whose end
windows are single rows satisfies `TwoCopyFlags`: the two-copy diagram has the flag lists
`X_F = (Q + X) ∪ (X \ {S})`, `Y_F = (Q + (Y \ {0})) ∪ Y` in block order, and the rectangular
shape `ξ_{k+1} - ζ_j < Q` holds. -/
theorem twoCopyFlags_of_endRows {ω : MarkedInner} (hwin : EndRows ω) : TwoCopyFlags ω := by
  intro hl hc hA n P hP
  have hph := hasPhases_of_endRows hl hc hwin
  obtain ⟨hr, hsp⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hS := xi_zero_profile hA hP
  have hQ : (span ω.E : ℤ) - ω.width = ω.period := by omega
  simp only [hQ]
  -- every row below the top is at most `Q`, every column at most `Q`
  have hX : ∀ i : Fin (n + 1), i ≠ 0 → P.xi i ≤ ω.period := by
    intro i hi
    have h1 : P.xi i < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi)
    by_contra h2
    have hm : P.xi i ∈ betaX ω.E := (mem_betaX_profile hP _).mpr ⟨i, rfl⟩
    rw [mem_betaX_iff_Xw hA] at hm
    have := (hwin (P.xi i) (Or.inr ⟨by omega, by omega⟩)).1
    omega
  have hY : ∀ j : Fin (n + 1), P.zeta j ≤ ω.period := by
    intro j
    have h1 : P.zeta j < P.xi 0 := by
      have := P.xi_sub_zeta j; have := P.r_pos j
      have : P.xi j ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le j)
      omega
    by_contra h2
    have hm : P.zeta j ∈ betaY ω.E := (mem_betaY_profile hP _).mpr ⟨j, rfl⟩
    rw [mem_betaY_iff_Yw hA] at hm
    have := (hwin (P.zeta j) (Or.inr ⟨by omega, by omega⟩)).2
    omega
  have hYpos : ∀ j : Fin n, 0 < P.zeta j.castSucc := by
    intro j
    have := P.zeta_strictAnti (Fin.castSucc_lt_last j)
    rw [P.zeta_last] at this
    exact this
  refine ⟨fun k j => ?_, ?_⟩
  · have := hX k.succ (Fin.succ_ne_zero k)
    have := hYpos j
    omega
  -- the beta sets of the two-copy diagram
  have hF : IsConnectedSkew (twoCopy ω) := hl.isConnectedSkew_compose row2_connected
  have hspF : (span (twoCopy ω) : ℤ) = 2 * ω.period + ω.width := by
    unfold twoCopy; rw [MarkedInner.span_compose row2_connected hl, span_row2]
  have hm : n + n + 1 = n + 1 + n := by omega
  refine exists_cellProfile_of_betas (fun a => flagRow P ω.period (Fin.cast hm a))
    (fun a => flagCol P ω.period (Fin.cast hm a))
    (fun a b hab => flagRow_strictAnti P _ hX (by rw [Fin.lt_def] at hab ⊢; simpa using hab))
    (fun a b hab => flagCol_strictAnti P _ hY (by rw [Fin.lt_def] at hab ⊢; simpa using hab))
    (fun k => ?_) (fun k => ?_)
  · have e : (∃ a, flagRow P ω.period (Fin.cast hm a) = k) ↔ ∃ a, flagRow P ω.period a = k :=
      ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast hm.symm a, by simpa using ha⟩⟩
    rw [e, mem_betaX_iff_Xw hF, hspF]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [Xw_twoCopy hl hc hph (by omega) h2] at h3
      split_ifs at h3 with ha hb
      · omega
      · obtain ⟨i, hi⟩ := (mem_betaX_profile hP k).mp
          ((mem_betaX_iff_Xw hA k).mpr ⟨h1, by omega, h3⟩)
        have hi0 : i ≠ 0 := by rintro rfl; omega
        refine ⟨⟨i.val + n, by omega⟩, ?_⟩
        unfold flagRow
        rw [dif_neg (by simp; omega)]
        have : (⟨i.val + n - n, by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp)
        rw [this, hi]
      · obtain ⟨i, hi⟩ := (mem_betaX_profile hP (k - ω.period)).mp
          ((mem_betaX_iff_Xw hA _).mpr ⟨by omega, by omega, h3⟩)
        refine ⟨⟨i.val, by omega⟩, ?_⟩
        unfold flagRow
        rw [dif_pos (show i.val < n + 1 from i.isLt)]
        simp only [Fin.eta, hi]; ring
    · rintro ⟨a, rfl⟩
      unfold flagRow
      split_ifs with ha
      · set i : Fin (n + 1) := ⟨a.val, ha⟩
        have hm' := (mem_betaX_iff_Xw hA (P.xi i)).mp ((mem_betaX_profile hP _).mpr ⟨i, rfl⟩)
        refine ⟨by omega, by omega, ?_⟩
        rw [Xw_twoCopy hl hc hph (by omega) (by omega), if_neg (by omega)]
        simpa using hm'.2.2
      · set i : Fin (n + 1) := ⟨a.val - n, by omega⟩
        have hi0 : i ≠ 0 := by rw [ne_eq, Fin.ext_iff]; simp [i]; omega
        have hm' := (mem_betaX_iff_Xw hA (P.xi i)).mp ((mem_betaX_profile hP _).mpr ⟨i, rfl⟩)
        have hxi := hX i hi0
        have hlt : P.xi i < P.xi 0 := P.xi_strictAnti (Fin.pos_iff_ne_zero.mpr hi0)
        refine ⟨hm'.1, by omega, ?_⟩
        rw [Xw_twoCopy hl hc hph (by omega) (by omega), if_pos hxi, if_neg (by omega)]
        exact hm'.2.2
  · have e : (∃ a, flagCol P ω.period (Fin.cast hm a) = k) ↔ ∃ a, flagCol P ω.period a = k :=
      ⟨fun ⟨a, ha⟩ => ⟨_, ha⟩, fun ⟨a, ha⟩ => ⟨Fin.cast hm.symm a, by simpa using ha⟩⟩
    rw [e, mem_betaY_iff_Yw hF, hspF]
    constructor
    · rintro ⟨h1, h2, h3⟩
      rw [Yw_twoCopy hl hc hph h1 (by omega)] at h3
      split_ifs at h3 with ha
      · have hk : k < (span ω.E : ℤ) := by
          by_contra hk
          have : k = (span ω.E : ℤ) := by omega
          rw [this, Yw_span (span_pos hA)] at h3
          omega
        obtain ⟨j, hj⟩ := (mem_betaY_profile hP k).mp
          ((mem_betaY_iff_Yw hA k).mpr ⟨h1, hk, h3⟩)
        refine ⟨⟨j.val + n, by omega⟩, ?_⟩
        unfold flagCol
        rw [dif_neg (by simp)]
        have : (⟨j.val + n - n, by omega⟩ : Fin (n + 1)) = j := Fin.ext (by simp)
        rw [this, hj]
      · have hk : k - ω.period < (span ω.E : ℤ) := by
          by_contra hk
          have : k - ω.period = (span ω.E : ℤ) := by omega
          rw [this, Yw_span (span_pos hA)] at h3
          omega
        obtain ⟨j, hj⟩ := (mem_betaY_profile hP (k - ω.period)).mp
          ((mem_betaY_iff_Yw hA _).mpr ⟨by omega, hk, h3⟩)
        have hjl : j ≠ Fin.last n := by rintro rfl; rw [P.zeta_last] at hj; omega
        refine ⟨⟨j.val, by have := Fin.val_lt_last hjl; omega⟩, ?_⟩
        unfold flagCol
        rw [dif_pos (by simp; exact Fin.val_lt_last hjl)]
        simp only [Fin.eta, hj]; ring
    · rintro ⟨b, rfl⟩
      unfold flagCol
      split_ifs with hb
      · set j : Fin n := ⟨b.val, hb⟩
        have hm' := (mem_betaY_iff_Yw hA (P.zeta j.castSucc)).mp
          ((mem_betaY_profile hP _).mpr ⟨j.castSucc, rfl⟩)
        have hpos := hYpos j
        have e2 : (⟨b.val, by omega⟩ : Fin (n + 1)) = j.castSucc := Fin.ext (by simp [j])
        rw [e2]
        refine ⟨by omega, by omega, ?_⟩
        rw [Yw_twoCopy hl hc hph (by omega) (by omega), if_neg (by omega)]
        simpa using hm'.2.2
      · set j : Fin (n + 1) := ⟨b.val - n, by omega⟩
        have hm' := (mem_betaY_iff_Yw hA (P.zeta j)).mp ((mem_betaY_profile hP _).mpr ⟨j, rfl⟩)
        have hyj := hY j
        refine ⟨hm'.1, by omega, ?_⟩
        rw [Yw_twoCopy hl hc hph hm'.1 (by omega), if_pos hyj]
        exact hm'.2.2

/-- **`ph:rectangular-splice`.**  For a legal horizontal row mark with single-row end windows on a
connected `A`, the skew Schur function of the two-copy diagram is the global scalar
`𝒢_Q = ∑ ℓ_x h_{Q+x-y} R_y`. -/
theorem cellSchur_twoCopy_of_endRows {ω : MarkedInner} (hwin : EndRows ω) (hl : ω.IsLegal)
    (hc : ω.case = .a) (hA : IsConnectedSkew ω.E) {P : Profile n}
    (hP : cellProfile ω.E = ⟨n, P⟩) :
    cellSchur (twoCopy ω) = globalScalar P ((span ω.E : ℤ) - ω.width) :=
  cellSchur_twoCopy (twoCopyFlags_of_endRows hwin) hl hc hA hP

end SkewRibbonRecognition.Comparison
