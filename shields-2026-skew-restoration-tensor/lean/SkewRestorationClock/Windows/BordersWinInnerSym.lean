/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinInnerSym.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Windows.BordersWinOrientation
import SkewRestorationClock.Strip.WordsPrivate

/-!
# The inner of the mate in either reading

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`): the first and last `p` diagonals of the mate are those of the inner `K`, in either
reading (`ω` or its half-turn).

`InnerWordsSym p B K`: the words of `B` agree with those of `K` on the first `p` positions and on
the last `p` positions.  It is invariant under the half-turn (`InnerWordsSym.rotate`), it implies
`InnerWords` (`InnerWordsSym.toInner`), it holds for the row strip `ω ∘ R` with `K = ω.E`
(`innerWordsSym_composite`: the last window of `ω ∘ R` is the first window of
`ω.rotate ∘ rotate R`), and it transfers along `UAgreeBelow` (`InnerWordsSym.of_uAgree`).

Consequently (`innerWordsSym_of_orientation`): under `OrientationAgree` the mate has the inner `ω.E`
or the inner `rotate ω.E = ω.rotate.E`, and `mateEnds_of_inner` applies to the strip
`(ω, R)` or to the strip `(ω.rotate, rotate R)`: no rotated `Setting` is needed.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Domino SkewRestorationClock.Strip

variable {n n' : ℕ}

/-- **The words of `B` are those of `K` on the first `p` and the last `p` positions.** -/
def InnerWordsSym (p : ℕ) (B K : Diagram) : Prop :=
  (∀ k, k < p → wordX B k = wordX K k ∧ wordY B k = wordY K k) ∧
    ∀ k, k < p → wordX B (span B - k) = wordX K (span K - k) ∧
      wordY B (span B - k) = wordY K (span K - k)

theorem InnerWordsSym.toInner {p M w : ℕ} {B K : Diagram} (h : InnerWordsSym p B K) (hwp : w < p)
    (hM : 1 ≤ M) (hsB : span B = M * p + w) (hsK : span K = p + w) : InnerWords p M w B K := by
  intro k hk
  simp only [innerSel]
  by_cases hkp : k < p
  · rw [if_pos hkp, if_pos hkp]
    exact ⟨(h.1 k hkp).1.symm, (h.1 k hkp).2.symm⟩
  · rw [if_neg hkp, if_neg hkp]
    have a := h.2 (p + w - k) (by omega)
    have e1 : span B - (p + w - k) = (M - 1) * p + k := by
      obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, one_mul] at hsB
      omega
    have e2 : span K - (p + w - k) = k := by omega
    rw [e1, e2] at a
    exact ⟨a.1.symm, a.2.symm⟩

/-- **The half-turn.** -/
theorem InnerWordsSym.rotate {p : ℕ} {B K : Diagram} (hB : IsConnectedSkew B)
    (hK : IsConnectedSkew K) (hpB : p ≤ span B + 1) (hpK : p ≤ span K + 1)
    (h : InnerWordsSym p B K) : InnerWordsSym p (SkewGluing.rotate B) (SkewGluing.rotate K) := by
  have sB : span (SkewGluing.rotate B) = span B := span_rotate
  have sK : span (SkewGluing.rotate K) = span K := span_rotate
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [wordX_rotate hB (by omega), wordY_rotate hB (by omega), wordX_rotate hK (by omega),
      wordY_rotate hK (by omega)]
    have := h.2 k hk
    exact ⟨this.2, this.1⟩
  · rw [sB, sK, wordX_rotate hB (by omega), wordY_rotate hB (by omega), wordX_rotate hK (by omega),
      wordY_rotate hK (by omega), Nat.sub_sub_self (by omega), Nat.sub_sub_self (by omega)]
    have := h.1 k hk
    exact ⟨this.2, this.1⟩

/-- The words of the cells of the half-turn profile. -/
theorem wordX_rotate_cells (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    wordX P.rotate.cells k = wordY P.cells (Prof.span P - k) := by
  have hc := Profile.isConnectedSkew_cells P
  have hs : span P.cells = Prof.span P := Prof.span_cells
  have e := rotate_cells_eq P
  have hsr : span P.rotate.cells = Prof.span P := by
    rw [Prof.span_cells]; exact span_rotate_eq P
  have h1 : wordX P.rotate.cells k = wordX (SkewGluing.rotate P.cells) k := by
    rw [e]
    exact (wordX_translate (Profile.isConnectedSkew_cells P.rotate) _ (by rw [hsr]; exact hk)).symm
  rw [h1, wordX_rotate hc (by omega), hs]

theorem wordY_rotate_cells (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    wordY P.rotate.cells k = wordX P.cells (Prof.span P - k) := by
  have hc := Profile.isConnectedSkew_cells P
  have hs : span P.cells = Prof.span P := Prof.span_cells
  have e := rotate_cells_eq P
  have hsr : span P.rotate.cells = Prof.span P := by
    rw [Prof.span_cells]; exact span_rotate_eq P
  have h1 : wordY P.rotate.cells k = wordY (SkewGluing.rotate P.cells) k := by
    rw [e]
    exact (wordY_translate (Profile.isConnectedSkew_cells P.rotate) _ (by rw [hsr]; exact hk)).symm
  rw [h1, wordY_rotate hc (by omega), hs]

/-- **`InnerWordsSym` of the profile of the half-turn.** -/
theorem InnerWordsSym.rotate_cells {p : ℕ} {P : Profile n} {K : Diagram}
    (hK : IsConnectedSkew K) (hpP : p ≤ Prof.span P + 1) (hpK : p ≤ span K + 1)
    (h : InnerWordsSym p P.rotate.cells K) :
    InnerWordsSym p P.cells (SkewGluing.rotate K) := by
  have hs : span P.cells = Prof.span P := Prof.span_cells
  have hsr : span P.rotate.cells = Prof.span P := by
    rw [Prof.span_cells]; exact span_rotate_eq P
  have sK : span (SkewGluing.rotate K) = span K := span_rotate
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have a := h.2 k hk
    rw [hsr] at a
    rw [wordX_rotate hK (by omega), wordY_rotate hK (by omega)]
    have b1 := wordY_rotate_cells P (k := Prof.span P - k) (by omega)
    have b2 := wordX_rotate_cells P (k := Prof.span P - k) (by omega)
    rw [Nat.sub_sub_self (by omega)] at b1 b2
    exact ⟨b1.symm.trans a.2, b2.symm.trans a.1⟩
  · have a := h.1 k hk
    rw [hs, sK, wordX_rotate hK (by omega), wordY_rotate hK (by omega), Nat.sub_sub_self (by omega)]
    have b1 := wordY_rotate_cells P (k := k) (by omega)
    have b2 := wordX_rotate_cells P (k := k) (by omega)
    exact ⟨b1.symm.trans a.2, b2.symm.trans a.1⟩

theorem InnerWordsSym.translate {p : ℕ} {B K : Diagram} (hB : IsConnectedSkew B) (t : ℤ × ℤ)
    (hp : p ≤ span B + 1) (h : InnerWordsSym p B K) :
    InnerWordsSym p (SkewGluing.translate t B) K := by
  have hs : span (SkewGluing.translate t B) = span B := SkewGluing.span_translate t
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rw [wordX_translate hB t (by omega), wordY_translate hB t (by omega)]
    exact h.1 k hk
  · rw [hs, wordX_translate hB t (by omega), wordY_translate hB t (by omega)]
    exact h.2 k hk

/-- **`InnerWordsSym` transfers along the agreement of the inputs below `p`.** -/
theorem InnerWordsSym.of_uAgree {A : Profile n} {P : Profile n'} {p : ℕ} {K : Diagram}
    (hU : UAgreeBelow p A P) (hp0 : 0 < p) (hpA : p ≤ Prof.span A) (hpP : p ≤ Prof.span P)
    (hA : InnerWordsSym p A.cells K) : InnerWordsSym p P.cells K := by
  have hE : EndSelAgree A P (p - 1) :=
    endSelAgree_of_uAgree (p := p) (w := p - 1) (by omega) (by omega) (by omega) hU
  have hsA : span A.cells = Prof.span A := Prof.span_cells
  have hsP : span P.cells = Prof.span P := Prof.span_cells
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · have a := hA.1 k hk
    have b := hE.words_first (by omega) (by omega) (k := k) (by omega)
    exact ⟨b.1.symm.trans a.1, b.2.symm.trans a.2⟩
  · have a := hA.2 k hk
    have b := hE.words_last (by omega) (by omega) (k := k) (by omega)
    rw [hsA] at a
    rw [hsP]
    exact ⟨b.1.symm.trans a.1, b.2.symm.trans a.2⟩

/-- **The row strip `ω ∘ R` has the words of `ω.E` on its first and last `p` positions.**  The last
window of `ω ∘ R` is the first window of `ω.rotate ∘ rotate R` (`rotate_compose`). -/
theorem innerWordsSym_composite {ω : MarkedInner} {R : Diagram} {p : ℕ} (hω : ω.IsLegal)
    (hp : ω.period = p) (hR : IsConnectedSkew R) (hpB : p ≤ span (ω.compose R) + 1)
    (hpE : p ≤ span ω.E + 1) :
    InnerWordsSym p (ω.compose R) ω.E := by
  have hC := hω.isConnectedSkew_compose hR
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hωr := MarkedInner.isLegal_rotate hω
  have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
  have hRr := isConnectedSkew_rotate hR
  have hrc : SkewGluing.rotate (ω.compose R) = ω.rotate.compose (SkewGluing.rotate R) :=
    (MarkedInner.rotate_compose hR.2.1 ω).symm
  refine ⟨fun k hk => ?_, fun k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · rw [wordX_zero, wordY_zero, wordX_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · exact compose_first_words hω hp hR hk1 hk
  · rcases Nat.eq_zero_or_pos k with rfl | hk1
    · simp only [Nat.sub_zero]
      rw [wordX_span hC, wordX_span hE, wordY_span hC, wordY_span hE]; exact ⟨rfl, rfl⟩
    · have a := compose_first_words hωr hpr hRr hk1 hk
      rw [← hrc] at a
      have e1 := wordY_rotate hC (k := k) (by omega)
      have e2 := wordX_rotate hC (k := k) (by omega)
      have e3 : wordX (ω.rotate.E) k = wordY ω.E (span ω.E - k) := by
        rw [MarkedInner.rotate_E]; exact wordX_rotate hE (by omega)
      have e4 : wordY (ω.rotate.E) k = wordX ω.E (span ω.E - k) := by
        rw [MarkedInner.rotate_E]; exact wordY_rotate hE (by omega)
      exact ⟨e1.symm.trans (a.2.trans e4), e2.symm.trans (a.1.trans e3)⟩

/-- **The mate has the inner of the strip in one of the two readings.**  Under `OrientationAgree`
and `P₁.cells = translate t (ω ∘ R)`, the first and last `p` positions of the mate are those of
`ω.E` or those of `ω.rotate.E = rotate ω.E`. -/
theorem innerWordsSym_of_orientation {P₁ : Profile n} {P₂ : Profile n'} {ω : MarkedInner}
    {R : Diagram} {p : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hR : IsConnectedSkew R)
    (hp0 : 0 < p) (hpE : p ≤ span ω.E + 1) (t : ℤ × ℤ)
    (hcells : P₁.cells = SkewGluing.translate t (ω.compose R)) (hpP₁ : p ≤ Prof.span P₁)
    (hpP₂ : p ≤ Prof.span P₂) (h : OrientationAgree p P₁ P₂) :
    InnerWordsSym p P₂.cells ω.E ∨ InnerWordsSym p P₂.cells ω.rotate.E := by
  have hC := hω.isConnectedSkew_compose hR
  have hs : span (SkewGluing.translate t (ω.compose R)) = span (ω.compose R) := SkewGluing.span_translate t
  have hsP₁ : span P₁.cells = Prof.span P₁ := Prof.span_cells
  have hB : p ≤ span (ω.compose R) + 1 := by
    rw [← hs, ← hcells, hsP₁]; omega
  have hsym : InnerWordsSym p P₁.cells ω.E := by
    rw [hcells]
    exact (innerWordsSym_composite hω hp hR hB hpE).translate hC t hB
  have hE : IsConnectedSkew ω.E := hω.1.1
  rcases h with h | h
  · exact Or.inl (hsym.of_uAgree h hp0 hpP₁ hpP₂)
  · refine Or.inr ?_
    have h2 := hsym.of_uAgree h hp0 hpP₁ (by rw [span_rotate_eq]; exact hpP₂)
    rw [MarkedInner.rotate_E]
    exact h2.rotate_cells hE (by omega) hpE

/-- **The first and last windows of the mate in either reading** (selection and cuts): under
`OrientationAgree`, either `(ω, R)` or the half-turned strip `(ω.rotate, rotate R)` has `LowEnds`
and both heights of the mate.  No rotated `Setting` is needed. -/
theorem mateEnds_of_orientation {P₁ : Profile n} {P₂ : Profile n'} {ω : MarkedInner} {R : Diagram}
    {p N M : ℕ} (hω : ω.IsLegal) (hp : ω.period = p) (hp2 : 2 ≤ p) (hR : IsConnectedSkew R)
    (hχ : (Chart.mk R ω).IsProperLegal)
    (hχ' : (Chart.mk (SkewGluing.rotate R) ω.rotate).IsProperLegal) (hN : 2 ≤ N)
    (hwp : ω.width < p) (hspR : span R = N) (hM : 1 ≤ M)
    (hsP : Prof.span P₂ = M * p + ω.width) (t : ℤ × ℤ)
    (hcells : P₁.cells = SkewGluing.translate t (ω.compose R)) (hpP₁ : p ≤ Prof.span P₁)
    (h : OrientationAgree p P₁ P₂) :
    (LowEnds (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
        ω p R ∧ heightB P₂.cells ω.width = 1 ∧ heightB P₂.cells (M * p - 1) = 1) ∨
      (LowEnds (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
        ω.rotate p (SkewGluing.rotate R) ∧ heightB P₂.cells ω.rotate.width = 1 ∧
        heightB P₂.cells (M * p - 1) = 1) := by
  have hE : IsConnectedSkew ω.E := hω.1.1
  have hspE : span ω.E = p + ω.width := by
    have : (span ω.E : ℤ) = ω.period + ω.width := hω.1.span_eq
    rw [hp] at this
    exact_mod_cast this
  have hsK' : span ω.rotate.E = p + ω.width := by
    rw [MarkedInner.rotate_E, span_rotate]; exact hspE
  have hsB : span P₂.cells = M * p + ω.width := by rw [Prof.span_cells]; exact hsP
  have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p hM
  rcases innerWordsSym_of_orientation hω hp hR (by omega) (by omega) t hcells hpP₁
    (by omega) h with h1 | h2
  · exact Or.inl (mateEnds_of_inner hω hp hp2 hR hχ hN hwp hspR hM hsP
      (h1.toInner hwp hM hsB hspE))
  · refine Or.inr ?_
    have hωr := MarkedInner.isLegal_rotate hω
    have hpr : ω.rotate.period = p := by rw [MarkedInner.period_rotate]; exact hp
    have hwr : ω.rotate.width = ω.width := MarkedInner.width_rotate ω
    have hRr := isConnectedSkew_rotate hR
    have hsr : span (SkewGluing.rotate R) = N := by rw [span_rotate]; exact hspR
    have hI : InnerWords p M ω.width P₂.cells ω.rotate.E :=
      h2.toInner (w := ω.width) hwp hM hsB hsK'
    rw [← hwr] at hI
    exact mateEnds_of_inner (PH := P₂) hωr hpr hp2 hRr hχ' (by omega) (by omega) hsr hM
      (by rw [hwr]; exact hsP) hI

end SkewRestorationClock.Windows
