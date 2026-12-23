-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastWin.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastWin.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsLastWin.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsLastPencil

/-!
# The window labels of `E` and `U` agree

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the sentence "every `κ_x` depends only on
`h_0, …, h_{r-1}` and on the same marked `J`": the row and column labels of the last window of
`μ.compose V` are determined by `μ` and the span of `V`.

* `first_eq`: two strictly decreasing lists with the same set of entries above a threshold agree
  at every index whose entry lies above the threshold.
* `winX_iff`, `winY_iff`: membership in the last window, through the words of `J`.
* `window_agree`: the profiles of `μ.compose V` and `μ.compose V'` agree above `N - r`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

theorem first_eq {n : ℕ} {f g : Fin (n + 1) → ℤ} (hf : StrictAnti f) (hg : StrictAnti g) (T : ℤ)
    (hs : (Finset.univ.image f).filter (T < ·) = (Finset.univ.image g).filter (T < ·))
    (i : Fin (n + 1)) (hi : T < f i) : f i = g i := by
  classical
  set S := (Finset.univ.image f).filter (T < ·) with hS
  set c := S.card with hc
  have hcle : c ≤ n + 1 := by
    calc S.card ≤ (Finset.univ.image f).card := Finset.card_filter_le _ _
      _ ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_image_le
      _ = n + 1 := by simp
  have hfi : i.val < c := (lt_iff_val_lt_card hf T i).mp hi
  have hgcard : ((Finset.univ.image g).filter (T < ·)).card = c := by rw [← hs]
  have hgj : ∀ j : Fin (n + 1), T < g j ↔ j.val < c := fun j => by
    rw [lt_iff_val_lt_card hg T j, hgcard]
  have hfj : ∀ j : Fin (n + 1), T < f j ↔ j.val < c := fun j => lt_iff_val_lt_card hf T j
  have hFm : StrictMono (fun k : Fin c => f ⟨c - 1 - k, by have := k.isLt; omega⟩) := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hab' : (a : ℕ) < b := hab
    exact hf (show (⟨c - 1 - b, by omega⟩ : Fin (n + 1)) < ⟨c - 1 - a, by omega⟩ from by
      rw [Fin.lt_def]; simp only; omega)
  have hGm : StrictMono (fun k : Fin c => g ⟨c - 1 - k, by have := k.isLt; omega⟩) := by
    intro a b hab
    have ha := a.isLt
    have hb := b.isLt
    have hab' : (a : ℕ) < b := hab
    exact hg (show (⟨c - 1 - b, by omega⟩ : Fin (n + 1)) < ⟨c - 1 - a, by omega⟩ from by
      rw [Fin.lt_def]; simp only; omega)
  have hFs : ∀ k : Fin c, f ⟨c - 1 - k, by have := k.isLt; omega⟩ ∈ S := fun k =>
    Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      (hfj _).mpr (by have := k.isLt; simp only; omega)⟩
  have hGs : ∀ k : Fin c, g ⟨c - 1 - k, by have := k.isLt; omega⟩ ∈ S := fun k => by
    rw [hs]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩,
      (hgj _).mpr (by have := k.isLt; simp only; omega)⟩
  have h1 := Finset.orderEmbOfFin_unique (s := S) (k := c) rfl hFs hFm
  have h2 := Finset.orderEmbOfFin_unique (s := S) (k := c) rfl hGs hGm
  have key := congrFun (h1.trans h2.symm) ⟨c - 1 - i, by omega⟩
  have e : (⟨c - 1 - (c - 1 - i), by omega⟩ : Fin (n + 1)) = i := Fin.ext (by simp only; omega)
  simp only [e] at key
  exact key

section Win

variable {μ : MarkedInner} (hl0 : μ.IsLegal) (hd : μ.case = .d)
  {V : Diagram} (hV : IsConnectedSkew V) (hsp3 : 3 ≤ span V)
include hl0 hd hV hsp3

theorem winX_iff (x : ℤ) (hx : (span (μ.compose V) : ℤ) - μ.period < x) :
    x ∈ betaX (μ.compose V) ↔ x ≤ (span (μ.compose V) : ℤ) ∧
      (x = (span (μ.compose V) : ℤ) ∨ Xw μ.E (x - ((span V : ℤ) - 1) * μ.period) = 1) := by
  have hl := legalNonempty_of_d hl0 hd
  have hE := hl0.isConnectedSkew_compose hV
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hr := hl.1.period_pos
  have hsp : (3 : ℤ) ≤ span V := by exact_mod_cast hsp3
  have hcx : ((span V : ℤ) - 1) * μ.period = (span V : ℤ) * μ.period - μ.period := by ring
  have hMr : (3 : ℤ) * μ.period ≤ (span V : ℤ) * μ.period := by nlinarith
  have hnar := hl0.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  rw [mem_betaX_iff_Xw hE]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨h2, ?_⟩
    by_cases hN : x = (span (μ.compose V) : ℤ)
    · exact Or.inl hN
    · right
      have := (mixedG_E_last_words hl0 hV hsp3 hd (k := x) (by omega) (by omega)).1
      rw [← this]; exact h3
  · rintro ⟨h2, h3 | h3⟩
    · subst h3
      exact ⟨by omega, le_rfl, Xw_span (span_pos hE)⟩
    · refine ⟨by omega, h2, ?_⟩
      by_cases hN : x = (span (μ.compose V) : ℤ)
      · rw [hN]; exact Xw_span (span_pos hE)
      have := (mixedG_E_last_words hl0 hV hsp3 hd (k := x) (by omega) (by omega)).1
      rw [this]; exact h3

theorem winY_iff (y : ℤ) (hy : (span (μ.compose V) : ℤ) - μ.period < y) :
    y ∈ betaY (μ.compose V) ↔ y < (span (μ.compose V) : ℤ) ∧
      Yw μ.E (y - ((span V : ℤ) - 1) * μ.period) = 1 := by
  have hl := legalNonempty_of_d hl0 hd
  have hE := hl0.isConnectedSkew_compose hV
  have hM := mixedG_E_span hl0 hV hsp3 hd
  have hr := hl.1.period_pos
  have hsp : (3 : ℤ) ≤ span V := by exact_mod_cast hsp3
  have hcx : ((span V : ℤ) - 1) * μ.period = (span V : ℤ) * μ.period - μ.period := by ring
  have hMr : (3 : ℤ) * μ.period ≤ (span V : ℤ) * μ.period := by nlinarith
  have hnar := hl0.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  rw [mem_betaY_iff_Yw hE]
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨h2, ?_⟩
    have := (mixedG_E_last_words hl0 hV hsp3 hd (k := y) (by omega) (by omega)).2
    rw [← this]; exact h3
  · rintro ⟨h2, h3⟩
    refine ⟨by omega, h2, ?_⟩
    have := (mixedG_E_last_words hl0 hV hsp3 hd (k := y) (by omega) (by omega)).2
    rw [this]; exact h3

end Win

section Agree

variable {μ : MarkedInner} (hl0 : μ.IsLegal) (hd : μ.case = .d)
  {V V' : Diagram} (hV : IsConnectedSkew V) (hV' : IsConnectedSkew V')
  (hsp3 : 3 ≤ span V) (hspan : span V = span V')
include hl0 hd hV hV' hsp3 hspan

theorem span_E_eq : span (μ.compose V) = span (μ.compose V') := by
  have hsp3' : 3 ≤ span V' := hspan ▸ hsp3
  have h1 := mixedG_E_span hl0 hV hsp3 hd
  have h2 := mixedG_E_span hl0 hV' hsp3' hd
  rw [← hspan] at h2
  exact_mod_cast h1.trans h2.symm

theorem window_agree {n : ℕ} {P P' : Profile n} (hP : cellProfile (μ.compose V) = ⟨n, P⟩)
    (hP' : cellProfile (μ.compose V') = ⟨n, P'⟩) :
    (∀ i, (span (μ.compose V) : ℤ) - μ.period < P.xi i → P.xi i = P'.xi i) ∧
    (∀ j, (span (μ.compose V) : ℤ) - μ.period < P.zeta j → P.zeta j = P'.zeta j) := by
  classical
  have hsp3' : 3 ≤ span V' := hspan ▸ hsp3
  have hN := span_E_eq hl0 hd hV hV' hsp3 hspan
  set T : ℤ := (span (μ.compose V) : ℤ) - μ.period with hT
  have hbX : betaX (μ.compose V) = Finset.univ.image P.xi := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaX_profile hP x
  have hbY : betaY (μ.compose V) = Finset.univ.image P.zeta := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaY_profile hP x
  have hbX' : betaX (μ.compose V') = Finset.univ.image P'.xi := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaX_profile hP' x
  have hbY' : betaY (μ.compose V') = Finset.univ.image P'.zeta := by
    ext x; rw [Finset.mem_image]; simpa using mem_betaY_profile hP' x
  refine ⟨fun i hi => first_eq P.xi_strictAnti P'.xi_strictAnti T ?_ i hi,
    fun j hj => first_eq P.zeta_strictAnti P'.zeta_strictAnti T ?_ j hj⟩
  · rw [← hbX, ← hbX']
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [winX_iff hl0 hd hV' (hspan ▸ hsp3) x (by rw [← hN]; exact h2)]
      rw [winX_iff hl0 hd hV hsp3 x h2] at h1
      rw [← hN, ← hspan]; exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [winX_iff hl0 hd hV hsp3 x h2]
      rw [winX_iff hl0 hd hV' (hspan ▸ hsp3) x (by rw [← hN]; exact h2)] at h1
      rw [hN, hspan]; exact h1
  · rw [← hbY, ← hbY']
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [winY_iff hl0 hd hV' (hspan ▸ hsp3) x (by rw [← hN]; exact h2)]
      rw [winY_iff hl0 hd hV hsp3 x h2] at h1
      rw [← hN, ← hspan]; exact h1
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      rw [winY_iff hl0 hd hV hsp3 x h2]
      rw [winY_iff hl0 hd hV' (hspan ▸ hsp3) x (by rw [← hN]; exact h2)] at h1
      rw [hN, hspan]; exact h1

end Agree

end SkewRibbonRecognition
