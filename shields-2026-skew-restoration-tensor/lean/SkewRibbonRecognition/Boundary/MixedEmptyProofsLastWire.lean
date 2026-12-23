-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastWire.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastWire.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastWire.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsWire
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastLetters

/-!
# The window of `E = V ∘_μ J` for an arbitrary connected outer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the passage from the last window to
`rt:mixed-window-cofactor`, stated for a legal type-(d) mark `μ` and a connected outer `V` of
span at least three, so that it applies to both `V` and `V'` of a landing.

* `mixedG_window_wire`: the hypotheses of `window_cofactor` on the profile of `μ.compose V`.
* `mixedG_window_labels`: the labels of the window depend on `μ` and the span of `V` alone.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

section WireG

variable {μ : MarkedInner} (hl0 : μ.IsLegal) {V : Diagram} (hV : IsConnectedSkew V)
  (hsp3 : 3 ≤ span V) (hd : μ.case = .d)
include hl0 hV hsp3 hd

theorem mixedG_E_span : (span (μ.compose V) : ℤ) = (span V : ℤ) * μ.period + μ.width := by
  have hl := legalNonempty_of_d hl0 hd
  obtain ⟨hN, -, -⟩ := mixed_bridge_d hl hV hd (by omega)
  have hG := period_toNat hl.1
  change span (μ.compose V) = _ at hN
  rw [hN]; push_cast; rw [hG]

/-- On the last window `(N - r, N - 1]`, the closed words of `E` are those of `J`, shifted. -/
theorem mixedG_E_last_words {k : ℤ}
    (hk1 : ((span V : ℤ) - 1) * μ.period + μ.width + 1 ≤ k)
    (hk2 : k ≤ (span (μ.compose V) : ℤ) - 1) :
    Xw (μ.compose V) k = Xw μ.E (k - ((span V : ℤ) - 1) * μ.period) ∧
      Yw (μ.compose V) k = Yw μ.E (k - ((span V : ℤ) - 1) * μ.period) := by
  have hl := legalNonempty_of_d hl0 hd
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hr := hl.1.period_pos
  have hsJ : (span μ.E : ℤ) = μ.period + μ.width := (period_span hl0).2
  have hMV := hsp3
  have hw := hl0.words_compose_last hV (k := k)
    (by simpa using hk1) (by simpa using hk2)
  have hcx : ((span V : ℤ) - 1) * μ.period = (span V : ℤ) * μ.period - μ.period := by
    ring
  have hMr : 0 ≤ ((span V : ℤ) - 1) * μ.period := by nlinarith
  have hk0 : 1 ≤ k := by omega
  have hkj : 1 ≤ k - ((span V : ℤ) - 1) * μ.period := by omega
  have e1 : Xw (μ.compose V) k = wordB (μ.compose V) k := Xw_of_mem hk0 (by omega)
  have e2 : Yw (μ.compose V) k = wordA (μ.compose V) k := Yw_of_mem hk0 (by omega)
  have e3 := Xw_of_mem (P := μ.E) hkj (by omega)
  have e4 := Yw_of_mem (P := μ.E) hkj (by omega)
  rw [e1, e2, e3, e4]
  exact ⟨hw.2, hw.1⟩

/-- **The window count.**  The last window of `E` holds exactly one more row than column. -/
theorem mixedG_E_last_card :
    ((((Finset.Icc ((span (μ.compose V) : ℤ) - μ.period + 1) ((span (μ.compose V) : ℤ) - 1)).filter
        fun i => Xw (μ.compose V) i = 1).card : ℕ) : ℤ) =
      (((Finset.Icc ((span (μ.compose V) : ℤ) - μ.period + 1) ((span (μ.compose V) : ℤ) - 1)).filter
        fun i => Yw (μ.compose V) i = 1).card : ℕ) := by
  have hl := legalNonempty_of_d hl0 hd
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hr := hl.1.period_pos
  have hE := hl0.isConnectedSkew_compose hV
  have hJ := hl0.1.1
  have hsJ : (span μ.E : ℤ) = μ.period + μ.width := (period_span hl0).2
  obtain ⟨h1, -, h3⟩ := mixed_heights hl0
  have hsub := hwd_sub μ.E (k₁ := μ.width) (k₂ := μ.period + μ.width - 1)
    (by positivity) (by omega)
  rw [h1, h3, sub_self, sum_word_card hJ (by omega) (by omega)] at hsub
  have hMr : 0 ≤ ((span V : ℤ) - 1) * μ.period := by have := hsp3; nlinarith
  set c : ℤ := ((span V : ℤ) - 1) * μ.period with hc
  have hTc : (span (μ.compose V) : ℤ) - μ.period + 1 = (μ.width + 1) + c := by rw [hM, hc]; ring
  have hNc : (span (μ.compose V) : ℤ) - 1 = (μ.period + μ.width - 1) + c := by rw [hM, hc]; ring
  have hsum := sum_Icc_shift (fun j => Yw μ.E j - Xw μ.E j)
    (fun i => Yw (μ.compose V) i - Xw (μ.compose V) i) (μ.width + 1) (μ.period + μ.width - 1) c (by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have := mixedG_E_last_words hl0 hV hsp3 hd (k := j + c) (by omega) (by omega)
      have e : j + c - ((span V : ℤ) - 1) * μ.period = j := by rw [hc]; ring
      rw [e] at this
      simp only [this.1, this.2])
  rw [← hTc, ← hNc] at hsum
  rw [sum_word_card hE (by omega) (by omega)] at hsum
  rw [sum_word_card hJ (by omega) (by omega)] at hsum
  linarith

end WireG

section Wire2G

variable {μ : MarkedInner} (hl0 : μ.IsLegal) {V : Diagram} (hV : IsConnectedSkew V)
  (hsp3 : 3 ≤ span V) (hd : μ.case = .d)
include hl0 hV hsp3 hd

/-- **The hypotheses of `window_cofactor` on the actual diagram.**  With `m + 1` the number of rows
of `E` above `T = N - r`: the rows from index `m + 1` on are at most `T`, and the first `m`
columns exceed `T`. -/
theorem mixedG_window_wire {n : ℕ} {P : Profile n} (hP : cellProfile (μ.compose V) = ⟨n, P⟩) :
    ∃ m, ∃ _ : m ≤ n,
      (∀ i : Fin (n + 1), m + 1 ≤ i.val → P.xi i ≤ (span (μ.compose V) : ℤ) - μ.period) ∧
      (∀ j : Fin (n + 1), j.val < m → (span (μ.compose V) : ℤ) - μ.period < P.zeta j) ∧
      ((betaX (μ.compose V)).filter (fun x => (span (μ.compose V) : ℤ) - μ.period < x)).card = m + 1 := by
  classical
  have hl := legalNonempty_of_d hl0 hd
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hr := hl.1.period_pos
  have hE := hl0.isConnectedSkew_compose hV
  have hMV := hsp3
  set T : ℤ := (span (μ.compose V) : ℤ) - μ.period with hT
  have hbX : betaX (μ.compose V) = Finset.univ.image P.xi := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaX_profile hP x
  have hbY : betaY (μ.compose V) = Finset.univ.image P.zeta := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaY_profile hP x
  -- the rows above `T` are those in the window, one more than the columns
  have hRset : (betaX (μ.compose V)).filter (T < ·) =
      insert (span (μ.compose V) : ℤ) (((Finset.Icc (T + 1) ((span (μ.compose V) : ℤ) - 1)).filter
        fun i => Xw (μ.compose V) i = 1)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_Icc, mem_betaX_iff_Xw hE]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      rcases h2.lt_or_eq with h | h
      · right; exact ⟨⟨by omega, by omega⟩, h3⟩
      · left; exact h
    · rintro (rfl | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨by nlinarith, le_rfl, Xw_span (span_pos hE)⟩, by omega⟩
      · exact ⟨⟨by nlinarith, by omega, h3⟩, by omega⟩
  have hCset : (betaY (μ.compose V)).filter (T < ·) =
      ((Finset.Icc (T + 1) ((span (μ.compose V) : ℤ) - 1)).filter fun i => Yw (μ.compose V) i = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_betaY_iff_Yw hE]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by nlinarith, by omega, h3⟩, by omega⟩
  have hcard : ((betaX (μ.compose V)).filter (T < ·)).card = ((betaY (μ.compose V)).filter (T < ·)).card + 1 := by
    have := mixedG_E_last_card hl0 hV hsp3 hd
    rw [hRset, hCset, Finset.card_insert_of_notMem]
    · rw [hT]; omega
    · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hT0 : 0 ≤ T := by rw [hT, hM]; nlinarith
  have hX : ((Finset.univ.image P.xi).filter (T < ·)).card =
      ((betaY (μ.compose V)).filter (T < ·)).card + 1 := by rw [← hbX]; exact hcard
  have hY : ((Finset.univ.image P.zeta).filter (T < ·)).card =
      ((betaY (μ.compose V)).filter (T < ·)).card := by rw [← hbY]
  refine ⟨((betaY (μ.compose V)).filter (T < ·)).card, ?_, ?_, ?_, hcard⟩
  · have h := (lt_iff_val_lt_card P.zeta_strictAnti T (Fin.last n)).not.1
      (by rw [P.zeta_last]; omega)
    rw [hY, Fin.val_last] at h
    omega
  · intro i hi
    have h := (lt_iff_val_lt_card P.xi_strictAnti T i).not.2
    rw [hX] at h
    exact not_lt.1 (h (by omega))
  · intro j hj
    rw [lt_iff_val_lt_card P.zeta_strictAnti T j, hY]; exact hj

/-- **`rt:mixed-window-cofactor` on the actual diagram.** -/
theorem mixedG_window_cofactor_E {n : ℕ} {P : Profile n} (hP : cellProfile (μ.compose V) = ⟨n, P⟩) :
    ∃ m, ∃ hm : m ≤ n, ∀ i : Fin (m + 1),
      winEll P hm i * winMinor P hm 0 = winEll P hm 0 * winMinor P hm i := by
  obtain ⟨m, hm, hrow, hcol, -⟩ := mixedG_window_wire hl0 hV hsp3 hd hP
  exact ⟨m, hm, window_cofactor P hm _ hrow hcol⟩

end Wire2G

end SkewRibbonRecognition
