/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/AdmissionWindows.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.AdmissionFree
import SkewRestorationClock.Windows.BordersWinFirst
import SkewRestorationClock.Windows.BordersWinB20
import SkewRestorationClock.Grid.WindowWords
import SkewRestorationClock.Cell.B20MateGram
import SkewRestorationClock.Cell.N20bFinal

/-!
# `prop:admission`: the window identifications from `WindowsAgree`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`: "Their first and last `p`-diagonal windows agree in order with those of `H`") and
«Admitting a mark on a single copy» (`prop:admission`: "They agree with the corresponding proper
heads of `K` by the two windows").

`words_of_windowsAgree`: for connected diagrams `Y`, `H` whose first windows are translates and whose
last `p`-diagonal windows are translates (`Windows.WindowsAgree p Y H`), the words agree at
`1, …, p - 1` from the start and from the end.  `hini_hterm_of_windowsAgree`: these are the
identifications `hini`, `hterm` of `admission_of_firstHeadBetween`: the first `w + 1` words of the
mate are those of the cell `K`, and the last `w + 1` words of the mate (from `b`) are those of `K`
from `p`.  `admission_of_windows`: `admission_of_firstHeadBetween` with `WindowsAgree p K Pm` in place
of `hini`, `hterm`.

Instance: `b20Cell_admits_of_windows` at the `N = 20b` pair: the windows of the cell are
`b20_windows` (`Windows/BordersWinB20`), the first head is between its caps by
`b20Mate_firstHeadBetween_final`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Words
  SkewRestorationClock.Windows

/-- **The words at `1, …, p - 1` from the start and from the end from `WindowsAgree`.** -/
theorem words_of_windowsAgree {Y H : Diagram} (hY : IsConnectedSkew Y) (hH : IsConnectedSkew H)
    {p : ℕ} (hp : 0 < p) (hpY : p ≤ span Y) (hpH : p ≤ span H) (h : WindowsAgree p Y H) :
    (∀ k, 1 ≤ k → k < p → wordX Y k = wordX H k ∧ wordY Y k = wordY H k) ∧
    (∀ k, 1 ≤ k → k < p →
      wordX Y (span Y - k) = wordX H (span H - k) ∧ wordY Y (span Y - k) = wordY H (span H - k)) := by
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h
  refine ⟨Grid.words_eq_of_firstWindow hY hH hp hpY hpH hu, ?_⟩
  have hrY := isConnectedSkew_rotate hY
  have hrH := isConnectedSkew_rotate hH
  have hsY : span (rotate Y) = span Y := span_rotate
  have hsH : span (rotate H) = span H := span_rotate
  have hu' : firstWindow p (rotate Y) = translate (-v) (firstWindow p (rotate H)) := by
    have e1 := lastWindowP_eq_rotate_firstWindow hY.2.1 p
    have e2 := lastWindowP_eq_rotate_firstWindow hH.2.1 p
    rw [e1, e2] at hv
    have := congrArg rotate hv
    rw [SkewGluing.rotate_rotate, rotate_translate_eq, SkewGluing.rotate_rotate] at this
    exact this
  have key := Grid.words_eq_of_firstWindow hrY hrH hp (by omega) (by omega) hu'
  intro k hk1 hk
  obtain ⟨a, b⟩ := key k hk1 hk
  rw [wordX_rotate hY (by omega), wordX_rotate hH (by omega)] at a
  rw [wordY_rotate hY (by omega), wordY_rotate hH (by omega)] at b
  exact ⟨b, a⟩

/-- **`hini`, `hterm` from `WindowsAgree`.**  The mate `Pm` has span `b + w` with `p ≤ b`, the cell `K`
has span `p + w`, `w < p`. -/
theorem hini_hterm_of_windowsAgree {n k : ℕ} (Pm : Profile n) (K : Profile k) {b p w : ℕ}
    (hw : w < p) (hb : p ≤ b) (hbm : b + w = Prof.span Pm) (hspK : Prof.span K = p + w)
    (hWA : WindowsAgree p K.cells Pm.cells) :
    (∀ j, j ≤ w → wordX Pm.cells j = wordX K.cells j ∧ wordY Pm.cells j = wordY K.cells j) ∧
    (∀ j, j ≤ w → wordX Pm.cells (b + j) = wordX K.cells (p + j) ∧
      wordY Pm.cells (b + j) = wordY K.cells (p + j)) := by
  have hKc := Profile.isConnectedSkew_cells K
  have hPc := Profile.isConnectedSkew_cells Pm
  have hsK : span K.cells = p + w := (Prof.span_cells (P := K)).trans hspK
  have hsP' : Prof.span Pm = b + w := hbm.symm
  have hsP : span Pm.cells = b + w := (Prof.span_cells (P := Pm)).trans hsP'
  have hpY : p ≤ span K.cells := by omega
  have hpP : p ≤ span Pm.cells := by omega
  obtain ⟨h1, h2⟩ := words_of_windowsAgree hKc hPc (by omega) hpY hpP hWA
  constructor
  · intro j hj
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [wordX_zero, wordX_zero, wordY_zero, wordY_zero]; exact ⟨rfl, rfl⟩
    · have := h1 j hj0 (by omega)
      exact ⟨this.1.symm, this.2.symm⟩
  · intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hjw
    · have e1 : b + j = span Pm.cells := by rw [hsP]
      have e2 : p + j = span K.cells := by rw [hsK]
      rw [e1, e2, wordX_span hPc, wordY_span hPc, wordX_span hKc, wordY_span hKc]
      exact ⟨rfl, rfl⟩
    · have := h2 (w - j) (by omega) (by omega)
      rw [hsK, hsP] at this
      have e1 : p + w - (w - j) = p + j := by omega
      have e2 : b + w - (w - j) = b + j := by omega
      rw [e1, e2] at this
      exact ⟨this.1.symm, this.2.symm⟩

/-- **`admission_of_firstHeadBetween` with the windows of `lem:windows`**: `WindowsAgree p K Pm` in place
of the word identifications. -/
theorem admission_of_windows {n k : ℕ} (Pm : Profile n) (Q : Profile k) (hk : 1 ≤ k) {a b p w : ℕ}
    (hp : 2 ≤ p) (hw : w < p) (hb : p ≤ b) (hbm : b + w = Prof.span Pm)
    (hw0 : 0 + (w + 1) ≤ Prof.span Pm + 1) (hws : a + (w + 1) ≤ Prof.span Pm + 1)
    (hFH : FirstHeadBetween (Finset.univ.image (Prof.properCol Pm))
      (Finset.univ.image (Prof.properRow Pm)) a b w hbm hw0 hws)
    (hconn : IsConnectedSkew Q.cells) (hspan : Prof.span Q = p + w)
    (c0 : IsCut (Prof.properPaddedInverse Q) (w + 1)) (cp : IsCut (Prof.properPaddedInverse Q) p)
    (hWA : WindowsAgree p Q.cells Pm.cells) :
    AdmitsLegalMark p w Q.cells := by
  obtain ⟨hini, hterm⟩ := hini_hterm_of_windowsAgree Pm Q hw hb hbm hspan hWA
  exact admission_of_firstHeadBetween Pm Q hk hp hw (by omega) hbm hw0 hws hFH hconn hspan c0 cp
    hini hterm

theorem b20Cell_heights : heightB b20Cell.cells 2 = 1 := by
  have hb : 14 < Prof.span b20Mate := by rw [b20Mate_span]; norm_num
  obtain ⟨-, h12, -, -⟩ := b20G_hAt
  have := b20G_height 11 (by norm_num)
  have hh := heightB_compProfile b20Mate b20Mate_comp hb (j := 2) (by norm_num)
  change heightB (compProfile b20Mate_comp).cells 2 = 1
  rw [hh]; norm_num; omega

/-- **Instance of `admission_of_windows`: the cell `[9, 14]` of the `N = 20b` mate** (`p = 3`,
`w = 2`).  The windows of the cell are `b20_windows` (the `Setting` of the pair), the first head is
between its caps by `b20Mate_firstHeadBetween_final`, the cuts are the one at `3 = w + 1 = p`. -/
theorem b20Cell_admits_of_windows : AdmitsLegalMark 3 2 b20Cell.cells := by
  obtain ⟨S, hW⟩ := b20_windows
  have hr := S.O₂.r_pos
  have hWA := hW 1 hr
  have hcell : S.cellOf 1 = (compProfile (S.O₂.flags.comp 0 hr)).cells := by
    simp [Windows.Setting.cellOf, hr]
  rw [hcell] at hWA
  have h9 : S.O₂.a 1 = 9 := by
    have hc := S.O₂.flags.comp 0 hr
    rw [S.O₂.e_eq 0 hr] at hc
    exact b20Mate_span5 _ hc
  have key : ∀ (a e : ℕ) (h : Ribbon.IsPosComp (profRows b20Mate, profCols b20Mate) a e), a = 9 → e = 14 →
      WindowsAgree 3 (compProfile h).cells b20Mate.cells → WindowsAgree 3 b20Cell.cells b20Mate.cells := by
    intro a e h ha he hw
    subst ha; subst he
    exact hw
  have he14 : S.O₂.e 0 = 14 := by rw [S.O₂.e_eq 0 hr, h9]
  have hWA' := key _ _ (S.O₂.flags.comp 0 hr) h9 he14 hWA
  have c3 : IsCut (Prof.properPaddedInverse b20Cell) 3 :=
    Strip.isCut_properPadded_generic b20Cell (by norm_num) (by rw [b20Cell_span]; norm_num)
      (by simpa using b20Cell_heights)
  exact admission_of_windows b20Mate b20Cell (by rw [b20Mate_cols]; decide +kernel) (a := 3) (b := 18)
    (by norm_num) (by norm_num) (by norm_num) b20F_hbm b20F_hw0 b20F_hws
    b20Mate_firstHeadBetween_final b20Cell.isConnectedSkew_cells b20Cell_span c3 c3 hWA'

end SkewRestorationClock.Cell
