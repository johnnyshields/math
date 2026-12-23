/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinHeadLayoutG.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Compensation.Comp2FlagLayout
import SkewRestorationClock.Windows.BordersWinCoveredHeads
import SkewRestorationClock.Windows.BordersWinWindowsM6
import SkewRestorationClock.Strip.WordsPairP3Setting
import SkewRestorationClock.Windows.BordersWinWindowsP4Flip
import SkewRestorationClock.Windows.BordersWinStripEndsP3
import SkewRestorationClock.Windows.BordersWinStripEndsW2

/-!
# The head layout of a mate from its flags, for any pitch, width and span

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`lem:windows`, `lem:private-return`, `lem:native-pair`): the body of `NonribbonHeadLayout` at the
mate `H = Q.cells`, for `Prof.span Q = M p + w`, `w < p`.

* `FlagFreeG p w M R C j`: the four selection conditions of `Cell.FirstHeadBetween` at the head `j`
  on the flags `(R, C)`.
* `firstHeadBetween_of_flagsG`: `Cell.FirstHeadBetween` of the proper board of every `PH` with
  `Q.cells = translate v PH.cells`, from `FlagFreeG`.
* `HeadLayoutG H p w M`: a family `large` of one-cell intervals whose heads are covered, and every
  head `1 ≤ j < M` in none lies between its caps.
* `headLayoutG_of_composite_mate`: from the covered heads of a `Setting` (the composite mate with
  `WindowsAgree`) and `FlagFreeG` at the heads outside the components.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Windows SkewRestorationClock.Cell

variable {n : ℕ}

/-- **The selection conditions of `Cell.FirstHeadBetween`** at the head `j` of a mate of span
`M p + w`, on the flags. -/
def FlagFreeG (p w M : ℕ) (R C : Finset ℕ) (j : ℕ) : Prop :=
  (∀ x < w + 1, x ∈ R → j * p + x ∈ R) ∧ (∀ x < w + 1, j * p + x ∈ C → x = 0 ∨ x ∈ C) ∧
  (∀ i < w + 1, M * p + i ∈ C → j * p + i ∈ C) ∧ (∀ i < w, M * p + i ∉ R → j * p + i ∉ R)

instance (p w M : ℕ) (R C : Finset ℕ) (j : ℕ) : Decidable (FlagFreeG p w M R C j) := by
  unfold FlagFreeG; infer_instance

/-- **The free head `j` between its caps from the flags**, for every profile of the mate. -/
theorem firstHeadBetween_of_flagsG {p w M : ℕ} (hw : w < p) (Q : Profile n)
    (hS : Prof.span Q = M * p + w) {j : ℕ} (hj1 : 1 ≤ j) (hjM : j < M)
    (hf : FlagFreeG p w M (profRows Q) (profCols Q) j) {r : ℕ} (PH : Profile (r + 1))
    (v : ℤ × ℤ) (hH : Q.cells = translate v PH.cells)
    (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
    (hbm : M * p + w = Prof.span PH) :
    Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
      (Finset.univ.image (Prof.properRow PH)) (j * p) (M * p) w hbm hw0 hws := by
  obtain ⟨fI, fC, fTc, fTr⟩ := hf
  have hsp : Prof.span PH = M * p + w := hbm.symm
  have hc := Profile.isConnectedSkew_cells PH
  have hjp : j * p + p ≤ M * p := by
    have := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at this
    exact this
  have key : ∀ k, k ≤ M * p + w → wordX PH.cells k = wordX Q.cells k ∧
      wordY PH.cells k = wordY Q.cells k := fun k hk => by
    rw [hH]
    have hs : k ≤ span PH.cells := by have e : span PH.cells = Prof.span PH := Prof.span_cells; rw [e, hsp]; exact hk
    exact ⟨(wordX_translate hc v hs).symm, (wordY_translate hc v hs).symm⟩
  have hR : ∀ k, k ≤ M * p + w →
      ((wordX PH.cells k = 1 ∧ k ≠ Prof.span PH) ↔ k ∈ profRows Q) :=
    fun k hk => by rw [hsp, (key k hk).1, ← hS]; exact row_iff_flags Q (by omega)
  have hC : ∀ k, k ≤ M * p + w → ((wordY PH.cells k = 1 ∧ k ≠ 0) ↔ k ∈ profCols Q) :=
    fun k hk => by rw [(key k hk).2]; exact col_iff_flags Q (by omega)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [mem_winSel_rows] at hx ⊢
    have h1 := (hR (0 + x) (by have := x.isLt; omega)).1 hx
    have hx3 := x.isLt
    refine (hR (j * p + x) (by omega)).2 ?_
    exact fI x hx3 (by simpa using h1)
  · intro x hx
    rw [mem_winSel_cols] at hx
    have h1 := (hC (j * p + x) (by have := x.isLt; omega)).1 hx
    have hx3 := x.isLt
    rw [Finset.mem_insert, mem_winSel_cols]
    rcases fC x hx3 h1 with h | h
    · left; exact Fin.ext h
    · right; exact (hC (0 + x) (by omega)).2 (by simpa using h)
  · intro i hi hmem
    rw [Domino.mem_properCol_iff] at hmem ⊢
    have h1 := (hC (M * p + i) (by omega)).1 (by simpa using hmem)
    refine ⟨?_, by simp [Fin.ext_iff]; omega⟩
    have := (hC (j * p + i) (by omega)).2 (fTc i (by omega) h1)
    simpa using this.1
  · intro i hi hmem
    rw [Domino.mem_properRow_iff] at hmem ⊢
    have hn : M * p + i ∉ profRows Q := fun hin => by
      have := (hR (M * p + i) (by omega)).2 hin
      exact hmem ⟨by simpa using this.1, fun e => this.2 (by simpa using congrArg Fin.val e)⟩
    have hn2 := fTr i hi hn
    intro h
    apply hn2
    exact (hR (j * p + i) (by omega)).1
      ⟨by simpa using h.1, fun e => h.2 (by apply Fin.ext; simp; omega)⟩

/-- **The body of `NonribbonHeadLayout` at `H`** for the pitch `p`, the width `w` and the span
`M p + w`. -/
def HeadLayoutG (H : Diagram) (p w M : ℕ) : Prop :=
  ∃ large : ℕ → ℕ → Prop,
    (∀ a l, large a l → ∀ j, a ≤ j → j ≤ a + l → CoveredHeadAt' H p w j) ∧
    ∀ j, 1 ≤ j → j < M → (∀ a l, large a l → ¬ (a ≤ j ∧ j ≤ a + l)) →
      ∀ {r : ℕ} (PH : Profile (r + 1)) (v : ℤ × ℤ), H = translate v PH.cells →
        ∀ (hw0 : 0 + (w + 1) ≤ Prof.span PH + 1) (hws : j * p + (w + 1) ≤ Prof.span PH + 1)
          (hbm : M * p + w = Prof.span PH),
          Cell.FirstHeadBetween (Finset.univ.image (Prof.properCol PH))
            (Finset.univ.image (Prof.properRow PH)) (j * p) (M * p) w hbm hw0 hws

/-- **The head layout of a mate** from covered one-cell components `A` (their heads) and
`FlagFreeG` at the heads in none. -/
theorem headLayoutG_of_covered {p w M : ℕ} (hw : w < p) (Q : Profile n)
    (hS : Prof.span Q = M * p + w) (A : Finset ℕ)
    (hcov : ∀ a ∈ A, ∀ j, a ≤ j → j ≤ a + 1 → CoveredHeadAt' Q.cells p w j)
    (hfree : ∀ j < M, 1 ≤ j → (∀ a ∈ A, ¬ (a ≤ j ∧ j ≤ a + 1)) →
      FlagFreeG p w M (profRows Q) (profCols Q) j) :
    HeadLayoutG Q.cells p w M := by
  refine ⟨fun a l => a ∈ A ∧ l = 1, ?_, ?_⟩
  · rintro a l ⟨ha, rfl⟩ j h1 h2
    exact hcov a ha j h1 h2
  · intro j hj1 hjM hno r PH v hH hw0 hws hbm
    exact firstHeadBetween_of_flagsG hw Q hS hj1 hjM
      (hfree j hjM hj1 (fun a ha h => hno a 1 ⟨ha, rfl⟩ h)) PH v hH hw0 hws hbm

end SkewRestorationClock.Ribbon

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Words
  SkewRestorationClock.Strip SkewRestorationClock.Cell

variable {ω : MarkedInner} {p w : ℕ}

namespace Setting

variable {n₁ n₂ : ℕ} {s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}

/-- **The head layout of a composite mate at a `Setting`**: `A` lists the openings `a` of the
components (`O₂.a (i + 1) = a p`) and `FlagFreeG` holds at the heads in no component. -/
theorem headLayoutG_of_composite_mate (S : Setting p w s f P₁ P₂) (hω : ω.IsLegal)
    (hp : ω.period = p) (hf : 2 ≤ p) {A : Diagram} (hA : IsConnectedSkew A)
    (hv : ∃ v, ω.compose A = translate v P₂.cells) (hwid : ω.width = w) (hs : s = 1 * p + w)
    (hW : ∀ k ≤ S.O₂.r, WindowsAgree p (S.cellOf k) P₂.cells) {M : ℕ}
    (hM : Prof.span P₂ = M * p + w) (hwp : w < p) (As : Finset ℕ)
    (hAs : ∀ a ∈ As, ∃ i, i < S.O₂.r ∧ S.O₂.a (i + 1) = a * p)
    (hfree : ∀ j < M, 1 ≤ j → (∀ a ∈ As, ¬ (a ≤ j ∧ j ≤ a + 1)) →
      FlagFreeG p w M (profRows P₂) (profCols P₂) j) :
    HeadLayoutG P₂.cells p w M := by
  have hp0 : 0 < p := by omega
  refine headLayoutG_of_covered hwp P₂ hM As (fun a ha j h1 h2 => ?_) hfree
  obtain ⟨i, hi, hai⟩ := hAs a ha
  obtain ⟨a', ha', hj⟩ := S.coveredHeads_of_composite_mate hω hp hf hA hv hwid hs hW hi
  have : a' = a := Nat.eq_of_mul_eq_mul_right hp0 (ha'.symm.trans hai)
  subst this
  exact hj j h1 h2

end Setting

theorem m6_headLayout : HeadLayoutG m6Mate.cells 4 1 6 := by
  obtain ⟨S, h12, hmax⟩ := m6_setting
  have h1 := hmax 4 m6Mate_comp1 m6_minor_eq
  have hr := m6_mate_occ_two S.O₂ h12 h1
  have hW := S.windows_of_ends (m6_parentCuts S hr h12 h1) (m6_sourceEnds_lh S)
  exact S.headLayoutG_of_composite_mate markP4W1_legal markP4W1_period (by norm_num)
    m6_outers.2.1 m6Mate_hv markP4W1_width (by norm_num) hW (M := 6)
    (by rw [m6Mate_span]) (by norm_num) {1, 3}
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h12.imp fun i hi => ⟨hi.1, hi.2⟩)
    (by rw [m6Mate_rows, m6Mate_cols]; decide +kernel)

theorem n6_headLayout : HeadLayoutG n6Mate.cells 4 2 6 := by
  obtain ⟨S, h2, hmax⟩ := n6_setting
  have h1 := hmax 4 n6Mate_comp1 n6_minor_eq
  have hr := n6_mate_occ_two S.O₂ h2 h1
  have hW := S.windows_of_ends (n6_parentCuts S hr h2 h1) (n6_sourceEnds S)
  exact S.headLayoutG_of_composite_mate markP4W2_legal markP4W2_period (by norm_num)
    m6_outers.2.1 n6Mate_hv markP4W2_width (by norm_num) hW (M := 6)
    (by rw [n6Mate_span]) (by norm_num) {1, 3}
    (by
      intro a ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact h1
      · exact h2)
    (by rw [n6Mate_rows, n6Mate_cols]; decide +kernel)

theorem p3_headLayout : HeadLayoutG p3Mate.cells 3 1 7 := by
  obtain ⟨S, h1, -⟩ := p3_setting
  have hW := S.windows_of_ends (p3_parentCuts S h1) (p3_sourceEnds_lh S)
  exact S.headLayoutG_of_composite_mate markP3W1_legal markP3W1_period (by norm_num)
    outers_connected.2.2.2.1 p3Mate_hv markP3W1_width (by norm_num) hW (M := 7)
    (by rw [p3Mate_span]) (by norm_num) {4}
    (by
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      exact h1)
    (by rw [p3Mate_rows, p3Mate_cols]; decide +kernel)

theorem q4_headLayout : HeadLayoutG q4Mate.cells 4 2 4 := by
  obtain ⟨S, h1, -⟩ := q4_setting
  have hW := S.windows_of_ends (q4_parentCuts S h1) (q4_sourceEnds S)
  exact S.headLayoutG_of_composite_mate markP4W2_legal markP4W2_period (by norm_num)
    outers_connected.2.1 q4Mate_hv markP4W2_width (by norm_num) hW (M := 4)
    (by rw [q4Mate_span]) (by norm_num) {1}
    (by
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      exact h1)
    (by rw [q4Mate_rows, q4Mate_cols]; decide +kernel)

theorem p4_headLayout : HeadLayoutG p4Mate.cells 4 1 4 := by
  obtain ⟨S, h1, -⟩ := p4_setting
  have hW := S.windows_of_ends (p4_parentCuts S h1) (p4_sourceEnds S)
  exact S.headLayoutG_of_composite_mate p4Mark'_legal p4Mark'_period (by norm_num)
    p4OuterM_connected ⟨0, by rw [translate_zero]; exact p4Mate_cells.symm⟩ p4Mark'_width
    (by norm_num) hW (M := 4) (by rw [p4Mate_span]) (by norm_num) {1}
    (by
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      exact h1)
    (by rw [p4Mate_rows, p4Mate_cols]; decide +kernel)

theorem p4Flip_headLayout : HeadLayoutG p4Src.cells 4 1 4 := by
  obtain ⟨S, h1, -⟩ := p4Flip_setting
  have hW := S.windows_of_ends (p4Flip_parentCuts S h1) (p4Flip_sourceEnds S)
  exact S.headLayoutG_of_composite_mate p4Mark'_legal p4Mark'_period (by norm_num)
    p4OuterS_connected ⟨0, by rw [translate_zero]; exact p4Src_cells.symm⟩ p4Mark'_width
    (by norm_num) hW (M := 4) (by rw [p4Src_span]) (by norm_num) {2}
    (by
      intro a ha
      simp only [Finset.mem_singleton] at ha
      subst ha
      exact h1)
    (by rw [p4Src_rows, p4Src_cols]; decide +kernel)

end SkewRestorationClock.Windows
