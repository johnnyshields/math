/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/RotNrSetting.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmCellFinal
import SkewRestorationClock.Cell.SpanNrCell
import SkewRestorationClock.Grid.PosCompReflect
import SkewRestorationClock.Windows.BordersWinRot
import SkewRestorationClock.Domino.CoveredMateComponent
import SkewRestorationClock.Compensation.Comp2PairResidue
import SkewRestorationClock.Strip.WordsExtensionMate
import SkewRestorationClock.Words.Chart
import SkewRestorationClock.Words.Transform

/-!
# The cell setting under the half-turn

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "It suffices that the first internal head in one read lie between its actual caps."

The hypotheses of the cell setting of `prop_admission_cell_final` for the half-turned profiles
`P₁.rotate`, `P₂.rotate`, `K.rotate` and the half-turned chart `χ.rotate`, each as a consequence of the
hypotheses for the original profiles: the positive components and the flags (`rot_hcells`, `rot_hKwin`), the
large components and the earliest start (`rot_hearlyP`, `rot_hearlyT`, `rot_hattain`).
`admitsLegalMark_of_rotate`: a legal mark for the half-turn of `K` gives one for `K`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Grid
  SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Compensation PowerSeries Matrix

/-- A legal mark for the half-turn of `K` is, half-turned back, a legal mark for `K`. -/
theorem admitsLegalMark_of_rotate {n p w : ℕ} (K : Profile n)
    (h : AdmitsLegalMark p w K.rotate.cells) : AdmitsLegalMark p w K.cells := by
  obtain ⟨ω, hω, hp, hw, u, hE⟩ := h
  refine ⟨ω.rotate, MarkedInner.isLegal_rotate hω, hp, (MarkedInner.width_rotate ω).trans hw,
    ?_⟩
  obtain ⟨v', hv'⟩ : ∃ v', SkewGluing.rotate K.rotate.cells = translate v' K.cells := by
    have := rotate_cells_eq K.rotate
    rw [Profile.rotate_rotate] at this
    exact ⟨_, this⟩
  refine ⟨-u + v', ?_⟩
  rw [MarkedInner.rotate_E, hE, rotate_translate_eq, hv', SkewGluing.translate_translate]

theorem mem_profRows_rotate {n : ℕ} (P : Profile n) {x : ℕ} (hx : x ≤ Prof.span P) :
    x ∈ profRows P.rotate ↔ Prof.span P - x ∈ profCols P := by
  rw [profRows_rotate]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have := cols_lt_span P hc
    rwa [show Prof.span P - (Prof.span P - c) = c by omega]
  · intro h
    exact ⟨_, h, by have := cols_lt_span P h; omega⟩

theorem mem_profCols_rotate {n : ℕ} (P : Profile n) {x : ℕ} (hx : x ≤ Prof.span P) :
    x ∈ profCols P.rotate ↔ Prof.span P - x ∈ profRows P := by
  rw [profCols_rotate]
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have := rows_lt_span P hc
    rwa [show Prof.span P - (Prof.span P - c) = c by omega]
  · intro h
    exact ⟨_, h, by have := rows_lt_span P h; omega⟩

/-- Positive components of at least the cell span are cells, for the half-turned mate. -/
theorem rot_hcells {n p w : ℕ} (P₂ : Profile n)
    (hcells : ∀ A B, IsPosComp (profRows P₂, profCols P₂) A B → p ≤ B - A → B = A + (p + w)) :
    ∀ A B, IsPosComp (profRows P₂.rotate, profCols P₂.rotate) A B → p ≤ B - A →
      B = A + (p + w) := by
  intro A B h hp
  have hr := isPosComp_reflect P₂.rotate h
  rw [Profile.rotate_rotate, span_rotate_eq] at hr
  have hBS : B < Prof.span P₂ := by
    have := rows_lt_span P₂.rotate (posComp_b h).1
    rwa [span_rotate_eq] at this
  have hAB : A < B := h.1
  have := hcells _ _ hr (by omega)
  omega

/-- The cell components of the half-turned mate are translates of the half-turned `K`. -/
theorem rot_hKwin {n kK p w : ℕ} (P₂ : Profile n) (K : Profile kK) (hsK : Prof.span K = p + w)
    (hKwin : ∀ g, IsPosComp (profRows P₂, profCols P₂) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂ ↔ x ∈ profCols K)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂ ↔ x ∈ profRows K))) :
    ∀ g, IsPosComp (profRows P₂.rotate, profCols P₂.rotate) g (g + (p + w)) →
      (∀ x, 1 ≤ x → x ≤ p + w → (g + x ∈ profCols P₂.rotate ↔ x ∈ profCols K.rotate)) ∧
        (∀ x, x < p + w → (g + x ∈ profRows P₂.rotate ↔ x ∈ profRows K.rotate)) := by
  intro g hg
  have hr := isPosComp_reflect P₂.rotate hg
  rw [Profile.rotate_rotate, span_rotate_eq] at hr
  have hBS : g + (p + w) < Prof.span P₂ := by
    have := rows_lt_span P₂.rotate (posComp_b hg).1
    rwa [span_rotate_eq] at this
  have hr' : IsPosComp (profRows P₂, profCols P₂) (Prof.span P₂ - (g + (p + w)))
      (Prof.span P₂ - (g + (p + w)) + (p + w)) := by
    rwa [show Prof.span P₂ - (g + (p + w)) + (p + w) = Prof.span P₂ - g by omega]
  obtain ⟨h1, h2⟩ := hKwin _ hr'
  constructor
  · intro x hx1 hx2
    rw [mem_profCols_rotate P₂ (by omega), mem_profCols_rotate K (by omega),
      hsK, show Prof.span P₂ - (g + x) = Prof.span P₂ - (g + (p + w)) + (p + w - x) by omega]
    exact h2 _ (by omega)
  · intro x hx
    rw [mem_profRows_rotate P₂ (by omega), mem_profRows_rotate K (by omega),
      hsK, show Prof.span P₂ - (g + x) = Prof.span P₂ - (g + (p + w)) + (p + w - x) by omega]
    exact h1 _ (by omega) (by omega)

/-- The large components of the mate are the reflections of those of its half-turn. -/
theorem largeComp_rotate_conv {n p w M a l : ℕ} {P₂ : Profile n} (hspP : Prof.span P₂ = M * p + w)
    (h : LargeComp P₂ p w a l) : a + l ≤ M ∧ LargeComp P₂.rotate p w (M - a - l) l := by
  have h' : LargeComp P₂.rotate.rotate p w a l := by rwa [Profile.rotate_rotate]
  obtain ⟨hle, h2⟩ := largeComp_rotate (P₂ := P₂.rotate) (by rw [span_rotate_eq]; exact hspP) h'
  exact ⟨hle, h2⟩

theorem rot_hearlyP {n p w M k : ℕ} {P₂ : Profile n} (hspP : Prof.span P₂ = M * p + w)
    (hearlyT : ∀ a l, LargeComp P₂ p w a l → k ≤ M - (a + l)) :
    ∀ a l, LargeComp P₂.rotate p w a l → k ≤ a := by
  intro a l h
  obtain ⟨hle, h2⟩ := largeComp_rotate hspP h
  have := hearlyT _ _ h2
  omega

theorem rot_hearlyT {n p w M k : ℕ} {P₂ : Profile n} (hspP : Prof.span P₂ = M * p + w)
    (hearlyP : ∀ a l, LargeComp P₂ p w a l → k ≤ a) :
    ∀ a l, LargeComp P₂.rotate p w a l → k ≤ M - (a + l) := by
  intro a l h
  obtain ⟨hle, h2⟩ := largeComp_rotate hspP h
  have := hearlyP _ _ h2
  omega

theorem rot_hattain {n p w M k : ℕ} {P₂ : Profile n} (hspP : Prof.span P₂ = M * p + w) (hkM : k ≤ M)
    (hattain : (∃ l, LargeComp P₂ p w k l) ∨ ∃ a l, LargeComp P₂ p w a l ∧ a + l = M - k) :
    (∃ l, LargeComp P₂.rotate p w k l) ∨ ∃ a l, LargeComp P₂.rotate p w a l ∧ a + l = M - k := by
  rcases hattain with ⟨l, hl⟩ | ⟨a, l, hl, hal⟩
  · obtain ⟨hle, h2⟩ := largeComp_rotate_conv hspP hl
    right; exact ⟨M - k - l, l, h2, by omega⟩
  · obtain ⟨hle, h2⟩ := largeComp_rotate_conv hspP hl
    left; exact ⟨l, by rwa [show M - a - l = k by omega] at h2⟩

theorem wordX_rot {n : ℕ} (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    wordX P.rotate.cells k = wordY P.cells (Prof.span P - k) := by
  have hc := Profile.isConnectedSkew_cells P
  have hs : SkewGluing.span P.cells = Prof.span P := Prof.span_cells
  rw [Profile.cells_rotate, Words.wordX_translate (isConnectedSkew_rotate hc) _
    (by rw [span_rotate, hs]; exact hk), Words.wordX_rotate hc (by rw [hs]; exact hk), hs]

theorem wordY_rot {n : ℕ} (P : Profile n) {k : ℕ} (hk : k ≤ Prof.span P) :
    wordY P.rotate.cells k = wordX P.cells (Prof.span P - k) := by
  have hc := Profile.isConnectedSkew_cells P
  have hs : SkewGluing.span P.cells = Prof.span P := Prof.span_cells
  rw [Profile.cells_rotate, Words.wordY_translate (isConnectedSkew_rotate hc) _
    (by rw [span_rotate, hs]; exact hk), Words.wordY_rotate hc (by rw [hs]; exact hk), hs]

/-- The first `w + 1` words of the half-turns are the reflected last `w + 1` words. -/
theorem rot_hwF {n w : ℕ} {P₁ P₂ : Profile n} (hspan : Prof.span P₂ = Prof.span P₁)
    (hwS : w ≤ Prof.span P₁)
    (hwL : ∀ j, j ≤ w → wordX P₁.cells (Prof.span P₁ - j) = wordX P₂.cells (Prof.span P₂ - j) ∧
      wordY P₁.cells (Prof.span P₁ - j) = wordY P₂.cells (Prof.span P₂ - j)) :
    ∀ j, j ≤ w → wordX P₁.rotate.cells j = wordX P₂.rotate.cells j ∧
      wordY P₁.rotate.cells j = wordY P₂.rotate.cells j := by
  intro j hj
  obtain ⟨h1, h2⟩ := hwL j hj
  rw [wordX_rot P₁ (by omega), wordX_rot P₂ (by omega), wordY_rot P₁ (by omega),
    wordY_rot P₂ (by omega), hspan]
  rw [hspan] at h1 h2
  exact ⟨h2, h1⟩

theorem rot_hwL {n w : ℕ} {P₁ P₂ : Profile n} (hspan : Prof.span P₂ = Prof.span P₁)
    (hwS : w ≤ Prof.span P₁)
    (hwF : ∀ j, j ≤ w → wordX P₁.cells j = wordX P₂.cells j ∧ wordY P₁.cells j = wordY P₂.cells j) :
    ∀ j, j ≤ w → wordX P₁.rotate.cells (Prof.span P₁.rotate - j) =
        wordX P₂.rotate.cells (Prof.span P₂.rotate - j) ∧
      wordY P₁.rotate.cells (Prof.span P₁.rotate - j) =
        wordY P₂.rotate.cells (Prof.span P₂.rotate - j) := by
  intro j hj
  obtain ⟨h1, h2⟩ := hwF j hj
  have e1 : Prof.span P₁ - (Prof.span P₁ - j) = j := by omega
  have e2 : Prof.span P₂ - (Prof.span P₂ - j) = j := by omega
  rw [span_rotate_eq, span_rotate_eq, wordX_rot P₁ (by omega), wordX_rot P₂ (by omega),
    wordY_rot P₁ (by omega), wordY_rot P₂ (by omega), e1, e2]
  exact ⟨h2, h1⟩

/-- The cuts of the proper board of `K` after the first and before the last window, for the half-turn. -/
theorem rot_cuts {kK p w : ℕ} (K : Profile (kK + 1)) (hsK : Prof.span K = p + w)
    (hc1 : IsCut (Prof.properPaddedInverse K) (w + 1)) (hcp : IsCut (Prof.properPaddedInverse K) p) :
    IsCut (Prof.properPaddedInverse K.rotate) (w + 1) ∧
      IsCut (Prof.properPaddedInverse K.rotate) p := by
  constructor
  · rw [Compensation.isCut_rotate_iff]
    exact isCut_antiT_of _ (by rw [show Prof.span K + 1 - (w + 1) = p by omega]; exact hcp)
  · rw [Compensation.isCut_rotate_iff]
    exact isCut_antiT_of _ (by rw [show Prof.span K + 1 - p = w + 1 by omega]; exact hc1)

/-- `WindowsAgree` is invariant under translation of both diagrams. -/
theorem windowsAgree_translate_both {Y H : Diagram} (hY : Y.Nonempty) (hH : H.Nonempty)
    (a b : ℤ × ℤ) {p : ℕ} (h : WindowsAgree p Y H) :
    WindowsAgree p (translate a Y) (translate b H) := by
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩⟩ := h
  refine ⟨⟨a + u - b, ?_⟩, ⟨a + u' - b, ?_⟩⟩
  · rw [firstWindow_translate hY, firstWindow_translate hH, translate_translate_eq, hu,
      translate_translate_eq]
    congr 1; ext <;> simp
  · rw [lastWindowP_translate hY, lastWindowP_translate hH, translate_translate_eq, hu',
      translate_translate_eq]
    congr 1; ext <;> simp

theorem rot_WA {kK n p : ℕ} (K : Profile kK) (P₂ : Profile n)
    (hWA : WindowsAgree p K.cells P₂.cells) : WindowsAgree p K.rotate.cells P₂.rotate.cells := by
  have hK := Profile.isConnectedSkew_cells K
  have hP := Profile.isConnectedSkew_cells P₂
  have h := Compensation.windowsAgree_rotate hK hP hWA
  rw [Profile.cells_rotate, Profile.cells_rotate]
  exact windowsAgree_translate_both (isConnectedSkew_rotate hK).2.1 (isConnectedSkew_rotate hP).2.1
    _ _ h

end SkewRestorationClock.Cell
