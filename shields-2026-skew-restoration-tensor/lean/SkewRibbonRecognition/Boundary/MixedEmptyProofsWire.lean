-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsWire.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsWire.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsWire.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsWindow
import SkewRibbonRecognition.Boundary.MixedEmpty
import SkewRibbonRecognition.Comparison.MixedFlags

/-!
# The window of the actual diagram `E = V ∘_μ J`

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the passage from the last window of `E` to the
window cofactor equation `rt:mixed-window-cofactor`.

On a type-(d) finer, with `r` the period, `v` the width, `M = N_V` and `N = M r + v = span E`,
the last window is `(N - r, N]`.

* `mixed_E_last_words`: on `(N - r, N - 1]` the closed words of `E` are those of `J`, shifted by
  `(M - 1) r`.
* `mixed_E_last_card`: the window holds exactly one more row of `X_E` than column of `Y_E`
  (the singleton private diagonals of `J` at `v` and at the top).
* `mixed_window_wire`: with `m + 1` the number of rows above `N - r`, the rows below the window
  are at most `N - r` and the first `m` columns exceed `N - r`; these are the hypotheses of
  `window_cofactor`.
* `mixed_window_cofactor_E`: `rt:mixed-window-cofactor` for the profile of `E`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

/-- A sum over an interval is unchanged by shifting the summand along with the interval. -/
theorem sum_Icc_shift (f g : ℤ → ℤ) (a b c : ℤ) (h : ∀ j ∈ Finset.Icc a b, g (j + c) = f j) :
    ∑ i ∈ Finset.Icc (a + c) (b + c), g i = ∑ j ∈ Finset.Icc a b, f j := by
  refine Finset.sum_nbij' (fun i => i - c) (fun j => j + c) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
  · intro i _; simp
  · intro j _; simp
  · intro i hi
    have hi' : i - c ∈ Finset.Icc a b := by simp only [Finset.mem_Icc] at hi ⊢; omega
    rw [← h _ hi']; simp

section Wire

variable (L : LandingData) (hd : L.μ.case = .d)
include hd

theorem mixed_E_span : (span L.E : ℤ) = (span L.V : ℤ) * L.μ.period + L.μ.width := by
  have hl := legalNonempty_of_d L.legal hd
  obtain ⟨hN, -, -⟩ := mixed_bridge_d hl L.connV hd (by have := L.span_ge; omega)
  have hG := period_toNat hl.1
  change span L.E = _ at hN
  rw [hN]; push_cast; rw [hG]

/-- On the last window `(N - r, N - 1]`, the closed words of `E` are those of `J`, shifted. -/
theorem mixed_E_last_words {k : ℤ}
    (hk1 : ((span L.V : ℤ) - 1) * L.μ.period + L.μ.width + 1 ≤ k)
    (hk2 : k ≤ (span L.E : ℤ) - 1) :
    Xw L.E k = Xw L.μ.E (k - ((span L.V : ℤ) - 1) * L.μ.period) ∧
      Yw L.E k = Yw L.μ.E (k - ((span L.V : ℤ) - 1) * L.μ.period) := by
  have hl := legalNonempty_of_d L.legal hd
  have hM := mixed_E_span L hd
  have hr := hl.1.period_pos
  have hsJ : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := (period_span L.legal).2
  have hMV := L.span_ge
  have hw := L.legal.words_compose_last L.connV (k := k)
    (by simpa using hk1) (by simpa [LandingData.E] using hk2)
  have hcx : ((span L.V : ℤ) - 1) * L.μ.period = (span L.V : ℤ) * L.μ.period - L.μ.period := by
    ring
  have hMr : 0 ≤ ((span L.V : ℤ) - 1) * L.μ.period := by nlinarith
  have hk0 : 1 ≤ k := by omega
  have hkj : 1 ≤ k - ((span L.V : ℤ) - 1) * L.μ.period := by omega
  have e1 : Xw L.E k = wordB L.E k := Xw_of_mem hk0 (by omega)
  have e2 : Yw L.E k = wordA L.E k := Yw_of_mem hk0 (by omega)
  have e3 := Xw_of_mem (P := L.μ.E) hkj (by omega)
  have e4 := Yw_of_mem (P := L.μ.E) hkj (by omega)
  rw [e1, e2, e3, e4]
  exact ⟨hw.2, hw.1⟩

/-- **The window count.**  The last window of `E` holds exactly one more row than column. -/
theorem mixed_E_last_card :
    ((((Finset.Icc ((span L.E : ℤ) - L.μ.period + 1) ((span L.E : ℤ) - 1)).filter
        fun i => Xw L.E i = 1).card : ℕ) : ℤ) =
      (((Finset.Icc ((span L.E : ℤ) - L.μ.period + 1) ((span L.E : ℤ) - 1)).filter
        fun i => Yw L.E i = 1).card : ℕ) := by
  have hl := legalNonempty_of_d L.legal hd
  have hM := mixed_E_span L hd
  have hr := hl.1.period_pos
  have hE := connected_E L
  have hJ := L.legal.1.1
  have hsJ : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := (period_span L.legal).2
  obtain ⟨h1, -, h3⟩ := mixed_heights L.legal
  have hsub := hwd_sub L.μ.E (k₁ := L.μ.width) (k₂ := L.μ.period + L.μ.width - 1)
    (by positivity) (by omega)
  rw [h1, h3, sub_self, sum_word_card hJ (by omega) (by omega)] at hsub
  have hMr : 0 ≤ ((span L.V : ℤ) - 1) * L.μ.period := by have := L.span_ge; nlinarith
  set c : ℤ := ((span L.V : ℤ) - 1) * L.μ.period with hc
  have hTc : (span L.E : ℤ) - L.μ.period + 1 = (L.μ.width + 1) + c := by rw [hM, hc]; ring
  have hNc : (span L.E : ℤ) - 1 = (L.μ.period + L.μ.width - 1) + c := by rw [hM, hc]; ring
  have hsum := sum_Icc_shift (fun j => Yw L.μ.E j - Xw L.μ.E j)
    (fun i => Yw L.E i - Xw L.E i) (L.μ.width + 1) (L.μ.period + L.μ.width - 1) c (by
      intro j hj
      rw [Finset.mem_Icc] at hj
      have := mixed_E_last_words L hd (k := j + c) (by omega) (by omega)
      have e : j + c - ((span L.V : ℤ) - 1) * L.μ.period = j := by rw [hc]; ring
      rw [e] at this
      simp only [this.1, this.2])
  rw [← hTc, ← hNc] at hsum
  rw [sum_word_card hE (by omega) (by omega)] at hsum
  rw [sum_word_card hJ (by omega) (by omega)] at hsum
  linarith

end Wire

/-- The elements of a strictly decreasing list above a threshold form an initial segment. -/
theorem lt_iff_val_lt_card {k : ℕ} {f : Fin k → ℤ} (hf : StrictAnti f) (T : ℤ) (i : Fin k) :
    T < f i ↔ i.val < ((Finset.univ.image f).filter (T < ·)).card := by
  classical
  have hc : ((Finset.univ.image f).filter (T < ·)).card =
      (Finset.univ.filter fun j => T < f j).card := by
    rw [Finset.filter_image, Finset.card_image_of_injective _ hf.injective]
  rw [hc]
  constructor
  · intro h
    have hsub : Finset.Iic i ⊆ Finset.univ.filter fun j => T < f j := by
      intro j hj
      simp only [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact lt_of_lt_of_le h (hf.antitone hj)
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra hn
    have hsub : (Finset.univ.filter fun j => T < f j) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_Iio]
      by_contra hji
      exact hn (lt_of_lt_of_le hj (hf.antitone (not_lt.1 hji)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

section Wire2

variable (L : LandingData) (hd : L.μ.case = .d)
include hd

/-- **The hypotheses of `window_cofactor` on the actual diagram.**  With `m + 1` the number of rows
of `E` above `T = N - r`: the rows from index `m + 1` on are at most `T`, and the first `m`
columns exceed `T`. -/
theorem mixed_window_wire {n : ℕ} {P : Profile n} (hP : cellProfile L.E = ⟨n, P⟩) :
    ∃ m, ∃ _ : m ≤ n,
      (∀ i : Fin (n + 1), m + 1 ≤ i.val → P.xi i ≤ (span L.E : ℤ) - L.μ.period) ∧
      (∀ j : Fin (n + 1), j.val < m → (span L.E : ℤ) - L.μ.period < P.zeta j) ∧
      ((betaX L.E).filter (fun x => (span L.E : ℤ) - L.μ.period < x)).card = m + 1 := by
  classical
  have hl := legalNonempty_of_d L.legal hd
  have hM := mixed_E_span L hd
  have hr := hl.1.period_pos
  have hE := connected_E L
  have hMV := L.span_ge
  set T : ℤ := (span L.E : ℤ) - L.μ.period with hT
  have hbX : betaX L.E = Finset.univ.image P.xi := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaX_profile hP x
  have hbY : betaY L.E = Finset.univ.image P.zeta := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaY_profile hP x
  -- the rows above `T` are those in the window, one more than the columns
  have hRset : (betaX L.E).filter (T < ·) =
      insert (span L.E : ℤ) (((Finset.Icc (T + 1) ((span L.E : ℤ) - 1)).filter
        fun i => Xw L.E i = 1)) := by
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
  have hCset : (betaY L.E).filter (T < ·) =
      ((Finset.Icc (T + 1) ((span L.E : ℤ) - 1)).filter fun i => Yw L.E i = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_betaY_iff_Yw hE]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨⟨by omega, by omega⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨by nlinarith, by omega, h3⟩, by omega⟩
  have hcard : ((betaX L.E).filter (T < ·)).card = ((betaY L.E).filter (T < ·)).card + 1 := by
    have := mixed_E_last_card L hd
    rw [hRset, hCset, Finset.card_insert_of_notMem]
    · rw [hT]; omega
    · simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  have hT0 : 0 ≤ T := by rw [hT, hM]; nlinarith
  have hX : ((Finset.univ.image P.xi).filter (T < ·)).card =
      ((betaY L.E).filter (T < ·)).card + 1 := by rw [← hbX]; exact hcard
  have hY : ((Finset.univ.image P.zeta).filter (T < ·)).card =
      ((betaY L.E).filter (T < ·)).card := by rw [← hbY]
  refine ⟨((betaY L.E).filter (T < ·)).card, ?_, ?_, ?_, hcard⟩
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
theorem mixed_window_cofactor_E {n : ℕ} {P : Profile n} (hP : cellProfile L.E = ⟨n, P⟩) :
    ∃ m, ∃ hm : m ≤ n, ∀ i : Fin (m + 1),
      winEll P hm i * winMinor P hm 0 = winEll P hm 0 * winMinor P hm i := by
  obtain ⟨m, hm, hrow, hcol, -⟩ := mixed_window_wire L hd hP
  exact ⟨m, hm, window_cofactor P hm _ hrow hcol⟩

end Wire2

end SkewRibbonRecognition
