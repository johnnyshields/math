/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/B20RotFlags.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Cell.PairN20bOcc
import SkewRestorationClock.Windows.BordersWinSettingRotate

/-!
# The half-turn of the `N = 20` pair with a nonspanning first head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`eq:free-first`, the read `σ = -1`).

`b20MateR = b20Mate.rotate` (cell `[6, 11]`, first opening `6 > s = 5`) and
`b20PartnerR = b20Partner.rotate` (cell `[9, 14]`) with their flags, the components, the unique
components of span `5`, the weak heights at the windows, the cuts of the four boards, and the
`Setting` of the half-turn (`b20R_setting`).  The read `σ = -1` of the pair `(b20Partner, b20Mate)`
is the read `σ = +1` of this pair.


It witnesses the profile side of the half-turn pair: the flags, the unique components, the cuts and
the `Setting`. The conclusion of the first-head argument at `b20Mate` is
`b20Mate_firstHeadBetween_direct` (`N20bFirstDirect`), by computation; the hypotheses of the
consumers are what an instance tests.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Grid SkewRestorationClock.Strip
  SkewRestorationClock.Words

abbrev b20MateR : Profile 11 := b20Mate.rotate
abbrev b20PartnerR : Profile 11 := b20Partner.rotate

theorem b20MateR_span : Prof.span b20MateR = 20 := by
  rw [Domino.span_rotate_eq (P := b20Mate), b20Mate_span]

theorem b20PartnerR_span : Prof.span b20PartnerR = 20 := by
  rw [Domino.span_rotate_eq (P := b20Partner), b20Partner_span]

theorem b20MateR_rows : profRows b20MateR = {2, 4, 5, 8, 10, 11, 13, 14, 16, 17, 19} := by
  rw [profRows_rotate, b20Mate_cols, b20Mate_span]; decide +kernel

theorem b20MateR_cols : profCols b20MateR = {2, 3, 5, 6, 8, 9, 12, 14, 15, 17, 18} := by
  rw [profCols_rotate, b20Mate_rows, b20Mate_span]; decide +kernel

theorem b20PartnerR_rows : profRows b20PartnerR = {2, 4, 5, 7, 8, 11, 13, 14, 16, 17, 19} := by
  rw [profRows_rotate, b20Partner_cols, b20Partner_span]; decide +kernel

theorem b20PartnerR_cols : profCols b20PartnerR = {2, 3, 5, 6, 8, 9, 11, 12, 15, 17, 18} := by
  rw [profCols_rotate, b20Partner_rows, b20Partner_span]; decide +kernel

def b20MateRFlags : Finset ℕ × Finset ℕ :=
  ({2, 4, 5, 8, 10, 11, 13, 14, 16, 17, 19}, {2, 3, 5, 6, 8, 9, 12, 14, 15, 17, 18})

def b20PartnerRFlags : Finset ℕ × Finset ℕ :=
  ({2, 4, 5, 7, 8, 11, 13, 14, 16, 17, 19}, {2, 3, 5, 6, 8, 9, 11, 12, 15, 17, 18})

theorem b20MateR_flags : (profRows b20MateR, profCols b20MateR) = b20MateRFlags := by
  rw [b20MateR_rows, b20MateR_cols]; rfl

theorem b20PartnerR_flags : (profRows b20PartnerR, profCols b20PartnerR) = b20PartnerRFlags := by
  rw [b20PartnerR_rows, b20PartnerR_cols]; rfl

theorem b20MateR_comp : IsPosComp (profRows b20MateR, profCols b20MateR) 6 11 := by
  rw [b20MateR_rows, b20MateR_cols, isPosComp_iff_bdd]; decide +kernel

theorem b20PartnerR_comp : IsPosComp (profRows b20PartnerR, profCols b20PartnerR) 9 14 := by
  rw [b20PartnerR_rows, b20PartnerR_cols, isPosComp_iff_bdd]; decide +kernel

theorem b20MateRFlags_hAt_zero (k : ℕ) (hk : 20 ≤ k) : hAt b20MateRFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ b20MateRFlags.1 := by
      simp only [b20MateRFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ b20MateRFlags.2 := by
      simp only [b20MateRFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

theorem b20PartnerRFlags_hAt_zero (k : ℕ) (hk : 20 ≤ k) : hAt b20PartnerRFlags k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    rw [hAt_succ, ih, step]
    have h1 : k ∉ b20PartnerRFlags.1 := by
      simp only [b20PartnerRFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    have h2 : k ∉ b20PartnerRFlags.2 := by
      simp only [b20PartnerRFlags, Finset.mem_insert, Finset.mem_singleton]; omega
    simp [h1, h2]

/-- **The only positive component of span `5` of the rotated mate is `[6, 11]`.** -/
theorem b20MateR_span5 (a : ℕ)
    (h : IsPosComp (profRows b20MateR, profCols b20MateR) a (a + 5)) : a = 6 := by
  rw [b20MateR_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 22, (a < a + 5 ∧ hAt b20MateRFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt b20MateRFlags (j + 1)) ∧
      hAt b20MateRFlags (a + 5 + 1) = 0) → a = 6 := by decide +kernel
  have hlt : a < 22 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [b20MateRFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

/-- **The only positive component of span `5` of the rotated partner is `[9, 14]`.** -/
theorem b20PartnerR_span5 (a : ℕ)
    (h : IsPosComp (profRows b20PartnerR, profCols b20PartnerR) a (a + 5)) : a = 9 := by
  rw [b20PartnerR_flags, isPosComp_iff_bdd] at h
  have key : ∀ a < 22, (a < a + 5 ∧ hAt b20PartnerRFlags a = 0 ∧
      (∀ j < a + 5, a ≤ j → 0 < hAt b20PartnerRFlags (j + 1)) ∧
      hAt b20PartnerRFlags (a + 5 + 1) = 0) → a = 9 := by decide +kernel
  have hlt : a < 22 := by
    by_contra hge
    push Not at hge
    have := h.2.2.1 a (by omega) (le_refl a)
    rw [b20PartnerRFlags_hAt_zero (a + 1) (by omega)] at this
    exact lt_irrefl _ this
  exact key a hlt h

theorem b20R_cut {n : ℕ} (P : Profile n) (hsp : Prof.span P = 20) (d : ℕ) (hd1 : 1 ≤ d)
    (hd : d ≤ 20) (h : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  refine isCut_properPadded_generic P hd1 (by omega) ?_
  have := hAt_eq_heightB P (fun h => by have := cols_pos _ h; omega) (profRows_zero_notMem _)
    (k := k) (by omega)
  show heightB P.cells k = 1
  omega

theorem b20MateR_hAt : ∀ d ∈ ({3, 5, 6, 15, 17, 18} : Finset ℕ),
    hAt (profRows b20MateR, profCols b20MateR) d = 0 := by
  rw [b20MateR_rows, b20MateR_cols]; decide +kernel

theorem b20PartnerR_hAt : ∀ d ∈ ({3, 5, 6, 15, 17, 18} : Finset ℕ),
    hAt (profRows b20PartnerR, profCols b20PartnerR) d = 0 := by
  rw [b20PartnerR_rows, b20PartnerR_cols]; decide +kernel

/-- The cuts of a rotated board at `3, 5, 6, 18` and of its turn at `3, 4, 6`. -/
def RotCuts {n : ℕ} (P : Profile n) : Prop :=
  IsCut (Prof.properPaddedInverse P) 3 ∧ IsCut (Prof.properPaddedInverse P) 5 ∧
    IsCut (Prof.properPaddedInverse P) 6 ∧ IsCut (Prof.properPaddedInverse P) 18 ∧
    IsCut (antiT (Prof.properPaddedInverse P)) 3 ∧
    IsCut (antiT (Prof.properPaddedInverse P)) 4 ∧
    IsCut (antiT (Prof.properPaddedInverse P)) 6

theorem b20R_cuts {n : ℕ} (P : Profile n) (hsp : Prof.span P = 20)
    (h : ∀ d ∈ ({3, 5, 6, 15, 17, 18} : Finset ℕ), hAt (profRows P, profCols P) d = 0) :
    RotCuts P := by
  have c3 := b20R_cut P hsp 3 (by norm_num) (by norm_num) (h 3 (by simp))
  have c5 := b20R_cut P hsp 5 (by norm_num) (by norm_num) (h 5 (by simp))
  have c6 := b20R_cut P hsp 6 (by norm_num) (by norm_num) (h 6 (by simp))
  have c15 := b20R_cut P hsp 15 (by norm_num) (by norm_num) (h 15 (by simp))
  have c17 := b20R_cut P hsp 17 (by norm_num) (by norm_num) (h 17 (by simp))
  have c18 := b20R_cut P hsp 18 (by norm_num) (by norm_num) (h 18 (by simp))
  have e3 : Prof.span P + 1 - 3 = 18 := by rw [hsp]
  have e4 : Prof.span P + 1 - 4 = 17 := by rw [hsp]
  have e6 : Prof.span P + 1 - 6 = 15 := by rw [hsp]
  exact ⟨c3, c5, c6, c18,
    isCut_antiT_of (Prof.properPaddedInverse P) (d := 3) (by rw [e3]; exact c18),
    isCut_antiT_of (Prof.properPaddedInverse P) (d := 4) (by rw [e4]; exact c17),
    isCut_antiT_of (Prof.properPaddedInverse P) (d := 6) (by rw [e6]; exact c15)⟩

theorem b20MateR_cuts : RotCuts b20MateR := b20R_cuts b20MateR b20MateR_span b20MateR_hAt

theorem b20PartnerR_cuts : RotCuts b20PartnerR :=
  b20R_cuts b20PartnerR b20PartnerR_span b20PartnerR_hAt

/-- **The `Setting` of the half-turn pair**: `p = 3`, `w = 2`, span `5`, source
`b20Partner.rotate`, mate `b20Mate.rotate`. -/
noncomputable def b20R_setting :
    Windows.Setting 3 2 (14 - 9) (compProfile b20Mate_comp).schur b20PartnerR b20MateR :=
  (Classical.choose b20_setting).rotate

end SkewRestorationClock.Cell
