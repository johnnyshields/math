/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeFirstSetting.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Cell.FreeFirstGenNone
import SkewRestorationClock.Cell.FreeFirstSource
import SkewRestorationClock.Cell.BorderSource
import SkewRestorationClock.Cell.MateHeads
import SkewRestorationClock.Compensation.Comp2MateWords
import SkewRestorationClock.Windows.BordersWinMateFree
import SkewRestorationClock.Windows.BordersWinCellCut
import SkewRestorationClock.Cell.CopyLetterFree
import SkewRestorationClock.Cell.CopyEndHeads
import SkewRestorationClock.Cell.TiedHendBoard

/-!
# `eq:free-first` at a `Setting`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The whole cell and the first internal head»
(`lem:cell-blocks`, `eq:free-first`): "In any read with first internal head free,
`B_1^σ|_{R_0} = T_σ|_{R_0}`."

* `isChildBoard_unique`: two child boards of the same occurrence have the same selection and the
  same board.
* `mate_words_of_windowsAgree`: the word conditions of the first component of the mate occurrence
  from `WindowsAgree p K P₂` (the second clause of `lem:windows`).
* `SourceHeadSums`: the head sums of the three shapes of source border, acting on `R_0` as a given
  matrix: the sentence "On the source a free neutral head and the terminal head act alike on `R_0`,
  and the terminal sum is common by `lem:paired`".
* `freeFirst_of_setting`: the plus read at a `Setting` of a source `P₁` and a Schur mate `P₂`,
  with the windows of `lem:windows`, the first head free, the cuts of the free head, the paired end
  equality of the mate board and `SourceHeadSums` with the terminal sum of the mate.  Everything that
  concerns the mate and its first cell is derived: the prime and the cell profile, the child board
  of the first occurrence with its two cuts, the selections of the first `w + 1` rows and columns
  against those of the mate, the multiplier through degree `w`, the equality of the initial and
  terminal head blocks (`terminal_blocks_of_mate_words`), the end heads of the mate board, the head
  sum of the mate border (`hmate_first`) and the letter-freeness of the first head, of the end heads
  and of the ratios `ρ_j / ρ_w`.  The first shape of the source border is not excluded.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Words SkewRestorationClock.Compensation SkewRestorationClock.Grid
  SkewRestorationClock.Ribbon SkewRestorationClock.Strip Matrix PowerSeries MvPolynomial

/-- **Two child boards of the same occurrence coincide**: the selections are determined by the
iff-conditions and the padded inverse by its selection. -/
theorem isChildBoard_unique {f : Lambda} {s : ℕ} (D : MateData f s) {k : ℕ}
    {LY LY' : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {CY IY CY' IY' : Finset (Fin (s + 1))}
    (h : IsChildBoard D k LY CY IY) (h' : IsChildBoard D k LY' CY' IY') :
    LY = LY' ∧ CY = CY' ∧ IY = IY' := by
  obtain ⟨h1, hC, hI⟩ := h
  obtain ⟨h1', hC', hI'⟩ := h'
  have e1 : CY = CY' := Finset.ext fun x => (hC x.1 x.2).trans (hC' x.1 x.2).symm
  have e2 : IY = IY' := Finset.ext fun x => (hI x.1 x.2).trans (hI' x.1 x.2).symm
  subst e1 e2
  exact ⟨h1.unique h1', rfl, rfl⟩

/-- **The word conditions of a component of the mate from the windows of `lem:windows`**: if the
first and last `p`-diagonal windows of the diagram of the positive component `[d, b]` are those of
the mate, the words of the mate at `d + k` and `b - k` are those at `k` and `span - k`,
`1 ≤ k < p`. -/
theorem mate_words_of_windowsAgree {n : ℕ} (P : Profile n) {d b p : ℕ}
    (h : IsPosComp (profRows P, profCols P) d b) (hp : 0 < p) (hpb : p ≤ b - d)
    (hpP : p ≤ Prof.span P) (hWA : WindowsAgree p (compProfile h).cells P.cells) :
    (∀ k, 1 ≤ k → k < p →
      wordX P.cells (d + k) = wordX P.cells k ∧ wordY P.cells (d + k) = wordY P.cells k) ∧
    (∀ k, 1 ≤ k → k < p →
      wordX P.cells (b - k) = wordX P.cells (Prof.span P - k) ∧
        wordY P.cells (b - k) = wordY P.cells (Prof.span P - k)) := by
  have hKc := Profile.isConnectedSkew_cells (compProfile h)
  have hPc := Profile.isConnectedSkew_cells P
  have hsK : span (compProfile h).cells = b - d := by
    rw [Prof.span_cells]; exact span_compProfile h
  have hsP : span P.cells = Prof.span P := Prof.span_cells
  obtain ⟨h1, h2⟩ := words_of_windowsAgree hKc hPc hp (by omega) (by omega) hWA
  refine ⟨fun k hk1 hk2 => ?_, fun k hk1 hk2 => ?_⟩
  · have t := trailing_window_words P h (j := k) (by omega)
    have a := h1 k hk1 hk2
    exact ⟨t.1.trans a.1, t.2.trans a.2⟩
  · have t := trailing_window_words P h (j := b - d - k) (by omega)
    have e : d + (b - d - k) = b - k := by omega
    rw [e] at t
    have a := h2 k hk1 hk2
    rw [hsK, hsP] at a
    exact ⟨t.1.trans a.1, t.2.trans a.2⟩

/-- **The head sums of the source borders** of a `Setting`, by the shape of the border (first,
interior, last), acting on `R_0` as the terminal sum `Tsum`.  The first shape is the matched border
only when the first source occurrence opens where the first mate occurrence does.  The sentence of
the paper: "On the source a free neutral head and the terminal head act alike on `R_0`, and the
terminal sum is common by `lem:paired`".  `W` is the multiplier of the mate board. -/
def SourceHeadSums {n₁ n₂ : ℕ} {p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (St : Setting p w s f P₁ P₂) (W : LambdaField⟦X⟧)
    (Tsum : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField) : Prop :=
  (St.O₁.a 1 = St.O₂.a 1 →
    ∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1) (St.O₁.a 1 - 1) s)
      (hpt : p + w ≤ St.O₁.a 1 - 1) (hps : p + w ≤ s), B₁.L = Prof.properPaddedInverse P₁ →
    (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
      IsChildBoard St.O₁.mate 0 LY CY IY ∧ B₁.Y = antiT LY) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = Tsum *ᵥ x) ∧
  (∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (s + 1) s s)
      (hpt : p + w ≤ s) (hps : p + w ≤ s),
    (∃ (k : ℕ) (LYl LYr : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYl IYl CYr IYr : Finset (Fin (s + 1))),
      k + 1 < St.O₁.r ∧ IsChildBoard St.O₁.mate k LYl CYl IYl ∧
        IsChildBoard St.O₁.mate (k + 1) LYr CYr IYr ∧ B₁.L = LYl ∧ B₁.Y = antiT LYr) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = Tsum *ᵥ x) ∧
  (∀ (B₁ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₁ + 1)
        (St.O₂.mate.e 0 - s - 1) s) (hpt : p + w ≤ St.O₂.mate.e 0 - s - 1) (hps : p + w ≤ s),
      B₁.L = antiT (Prof.properPaddedInverse P₁) →
    (∃ (k : ℕ) (LYk : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField)
        (CYk IYk : Finset (Fin (s + 1))),
      St.O₁.r = k + 1 ∧ IsChildBoard St.O₁.mate k LYk CYk IYk ∧ B₁.Y = LYk) →
    ∀ x, rhoRow w W ⬝ᵥ x = 0 → B₁.headSum p w hpt hps *ᵥ x = Tsum *ᵥ x)

/-- **The border data of the positive read from the head sums of the source borders**, the first
shape guarded by the equality of the openings of the first source and mate occurrences
(`freeFirstBorderDataAt_of_setting` with `Hfirst` required only in that case). -/
theorem freeFirstBorderDataAt_of_setting_guard {n₁ n₂ : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {f : Lambda} {s p w : ℕ} {S : ℕ+} {W : LambdaField⟦X⟧} (St : Setting p w s f P₁ P₂)
    (hsa : s < St.O₂.a 1) (hsw : p + w = s) (hW0 : constantCoeff W ≠ 0)
    (E : EndHeads LambdaField w W) (B1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (σ : ℤˣ)
    {n' : ℕ} (P : Profile n') (hw0 : 0 < Prof.span P) {cP r : Lambda} (hfP : Prime P.schur)
    (hfe : P.schur = cP * X (⟨Prof.span P, hw0⟩ : ℕ+) + r) (hc : cP ≠ 0)
    (hcL : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ cP.vars) (hr : (⟨Prof.span P, hw0⟩ : ℕ+) ∉ r.vars)
    (hS : (⟨Prof.span P, hw0⟩ : ℕ+) ∈ P.schur.vars)
    (ε : ℤˣ) (hPf : P.schur = ((ε : ℤ) : Lambda) * f) (hspan : Prof.span P = p + w)
    (hB : ∀ i k, LetterFree S (B1 σ i k)) (hT : ∀ τ i k, LetterFree S (E.T τ i k))
    (hρ : ∀ j, LetterFree S (rhoRow w W j / rhoRow w W (Fin.last w)))
    (hWag : ∀ i, i ≤ w →
      coeff i (boardW (Prof.span P) (Prof.properPaddedInverse P) jtSeries) = coeff i W)
    (Hmate : ∀ (B₂ : BorderHeads jtSeries (St.O₂.mate.e 0) (Prof.span P₂ + 1) (St.O₂.a 1 - 1) s)
        (hpt : p + w ≤ St.O₂.a 1 - 1) (hps : p + w ≤ s), B₂.L = Prof.properPaddedInverse P₂ →
      (∃ (LY : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField) (CY IY : Finset (Fin (s + 1))),
        IsChildBoard St.O₂.mate 0 LY CY IY ∧ B₂.Y = antiT LY) →
      ∀ x, rhoRow w W ⬝ᵥ x = 0 →
        B₂.headSum p w hpt hps *ᵥ x = B1 σ *ᵥ x + E.T (-σ) *ᵥ x)
    (Hsrc : SourceHeadSums St W (E.T 1 + E.T (-1))) :
    FreeFirstBorderDataAt f S (St.O₂.mate.e 0) p E B1 σ := by
  obtain ⟨Hfirst, Hinterior, Hlast⟩ := Hsrc
  obtain ⟨B₂, hB₂L, hch₂, hreg₂, hcases⟩ :=
    source_border_cases St.hf St.hfs St.hs St.hd St.O₁ St.O₂ St.hM St.hMne St.hP hsa
  have he : St.O₂.mate.e 0 = St.O₂.a 1 + s := by
    have := St.O₂.e_eq 0 St.O₂.r_pos; rwa [zero_add] at this
  have hpt₂ : p + w ≤ St.O₂.a 1 - 1 := by omega
  have hps : p + w ≤ s := by omega
  have hm1 : Prof.span P + 1 ≤ St.O₂.mate.e 0 := by omega
  have hd₂ : s ≤ St.O₂.mate.e 0 := by omega
  rcases hcases with ⟨B₁, ha1, hB₁L, hch₁, hreg₁, hsm⟩ | ⟨B₁, hch₁, hreg₁, hsm⟩ |
    ⟨B₁, hB₁L, hch₁, hreg₁, hsm⟩
  · have hpt₁ : p + w ≤ St.O₁.a 1 - 1 := by omega
    exact freeFirstBorderDataAt_of_inputs (d := s) St.hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hfirst ha1 B₁ hpt₁ hps hB₁L hch₁ x hx, hB, hT, hρ, hWag⟩
  · exact freeFirstBorderDataAt_of_inputs (d := s) St.hp hW0 E B1 σ B₁ B₂ hps hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hinterior B₁ hps hps hch₁ x hx, hB, hT, hρ, hWag⟩
  · have hpt₁ : p + w ≤ St.O₂.mate.e 0 - s - 1 := by omega
    exact freeFirstBorderDataAt_of_inputs (d := s) St.hp hW0 E B1 σ B₁ B₂ hpt₁ hps hpt₂ hps
      (by omega) hd₂ (hreg₁ s hd₂) (hreg₂ s hd₂) hsm P hw0 hfP hfe hc hcL hr hS ε hPf hspan hm1
      ⟨fun x hx => Hmate B₂ hpt₂ hps hB₂L hch₂ x hx,
        fun x hx => Hlast B₁ hpt₁ hps hB₁L hch₁ x hx, hB, hT, hρ, hWag⟩


/-- **`eq:free-first` at a `Setting`, the plus read.**  The first head at `p` of the proper board of
the mate acts as the terminal head at `span - w` on `R_0`, for the multiplier `W` of the mate board.

Hypotheses: the first and last `p`-diagonal windows of the first component of the mate occurrence
are those of the mate (`hWA`, the second clause of `lem:windows`); the first internal head is free
(`s < O₂.a 1`) and the mate board has the cuts of that head (`cF1`, `cF2`) and, in the reflected
position, the cut `cFR` of the turn at `p`; the mate board has the cuts at `w + 1` (`cM`, `cMT`);
the paired end equality of the mate's end heads (`hpaired`); and `SourceHeadSums` for the source
borders. -/
theorem freeFirst_of_setting {n₁ n₂ p w s : ℕ} {f : Lambda} {P₁ : Profile n₁} {P₂ : Profile n₂}
    (St : Setting p w s f P₁ P₂) (hsw : p + w = s) (hwp : w < p) (hsa : s < St.O₂.a 1)
    (hWA : WindowsAgree p (compProfile (St.O₂.flags.comp 0 St.O₂.r_pos)).cells P₂.cells)
    (cM : IsCut (Prof.properPaddedInverse P₂) (w + 1))
    (cMT : IsCut (antiT (Prof.properPaddedInverse P₂)) (w + 1))
    (cF1 : IsCut (Prof.properPaddedInverse P₂) p)
    (cFR : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ + 1 - p))
    (cF2 : IsCut (Prof.properPaddedInverse P₂) (p + (w + 1)))
    (hpaired : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w (((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1)) -
        adj (gram w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries))
          (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x))
    (hsrcSums : SourceHeadSums St (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      (Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) :
    ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) p p (w + 1) *ᵥ
        x =
        Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) *ᵥ x := by
  classical
  have hr : 0 < St.O₂.r := St.O₂.r_pos
  have hps : p ≤ s := by omega
  have hwP : w ≤ Prof.span P₂ := by
    have := (posComp_b (St.O₂.flags.comp 0 hr)).1
    have h1 := (rows_lt_span P₂ (by simpa [profRows] using this)).le
    have := St.O₂.e_eq 0 hr
    omega
  have hcomp : IsPosComp (profRows P₂, profCols P₂) (St.O₂.a 1) (St.O₂.e 0) :=
    St.O₂.flags.comp 0 hr
  have he : St.O₂.e 0 = St.O₂.a 1 + s := St.O₂.e_eq 0 hr
  have hbP : St.O₂.e 0 ≤ Prof.span P₂ := by
    have := (posComp_b hcomp).1
    exact (rows_lt_span P₂ (by simpa [profRows] using this)).le
  have hpP : p ≤ Prof.span P₂ := by omega
  have hbal : Bal (profRows P₂) (profCols P₂) p := bal_of_isCut_profile P₂ cF1
  have hH : heightB P₂.cells w = 1 := heightB_of_isCut P₂ (by omega) cM
  obtain ⟨hF, hL⟩ := mate_words_of_windowsAgree P₂ hcomp St.hp (by omega) hpP hWA
  obtain ⟨LY, CY, IY, hY, hCs, hIs⟩ :=
    child_board_sel St.O₂.mate St.hs hr St.hd (St.O₂.mate_occ_eq hr)
  have hch : IsChildBoard St.O₂.mate 0 LY CY IY := ⟨hY, hCs, hIs⟩
  obtain ⟨h0Y, hlY⟩ := ischild_zero_last St.O₂.mate hr hch
  have hE : EndSelAgree (compProfile (St.O₂.flags.comp 0 hr)) P₂ (p - 1) :=
    endSelAgree_comp_of_words P₂ hcomp (p := p) (w := p - 1) (by omega) (by omega) (by omega)
      (fun k h1 h2 => hF k h1 (by omega)) (fun k h1 h2 => hL k h1 (by omega))
  have cY1 : IsCut LY (w + 1) :=
    childBoard_isCut_wp1_of_endSel St.O₂ hr hwp hps hpP hH hE hch
  have cY2 : IsCut LY p := childBoard_isCut_p_of_endSel St.O₂ hr (by omega) hps hpP hbal hE hch
  obtain ⟨hini, hgram, -, hterm, -⟩ :=
    terminal_blocks_of_mate_words St.O₂ hr hsw hwp hpP hH hbal hF hL cM cMT hch
  have hWag := hWag_of_endSel St.O₂ hr hsw hwp hpP hH hbal hE cM cMT hch
  have hL₂ := Prof.isPaddedInverse_properPaddedInverse P₂
  have h0₂ := Prof.properPadded_zero_notMem P₂
  have hl₂ := Prof.properPadded_last_notMem P₂
  have hW0 := constantCoeff_boardW_ne_zero hL₂ h0₂ hl₂
  have dL : IsCut (Prof.properPaddedInverse P₂) (Prof.span P₂ - w) :=
    isCut_of_antiT _ (by omega) (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ - w) = w + 1 by
      omega])
  have dT : IsCut (antiT (Prof.properPaddedInverse P₂)) (Prof.span P₂ - w) :=
    isCut_antiT_of _ (by rwa [show Prof.span P₂ + 1 - (Prof.span P₂ - w) = w + 1 by omega])
  obtain ⟨d2, d1⟩ := board_turn_blocks (a := Prof.span P₂ - w) (by omega) hL₂ h0₂ hl₂ cM cMT dL dT
  have hG := isUnit_det_gram (w := w) hW0
  have hGs := gram_symm (w := w) (K := LambdaField)
    (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
  have hpair : ∀ x, rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) ⬝ᵥ x = 0 →
      InKe w ((Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1) +
        (Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries) 0 0
            (w + 1) -
          Operators.blk (projOp (Prof.span P₂) (antiT (Prof.properPaddedInverse P₂)) jtSeries)
            (Prof.span P₂ - w) (Prof.span P₂ - w) (w + 1))) *ᵥ x) := by
    intro x hx
    have h := hpaired x hx
    rw [adj_sub, d2, adj_adj hG hGs] at h
    rw [d2, d1]
    convert h using 2
    abel
  obtain ⟨E, hEA1, hET1, hEA2, hET2⟩ :=
    exists_endHeads_of_board (a := Prof.span P₂ - w) (by omega) hL₂ h0₂ hl₂ cM cMT dL dT hpair
  obtain ⟨hbalF, hbalR⟩ := bal_mate_of_isCut P₂ hpP cF1 cFR
  have hS3 : p ≤ ((s.toPNat' : ℕ+) : ℕ) := by rw [Nat.toPNat'_coe]; simpa [St.hs] using hps
  have hmw : Prof.span P₂ - w + (w + 1) = Prof.span P₂ + 1 := by omega
  have hB : ∀ i k, LetterFree s.toPNat'
      ((fun _ : ℤˣ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
        p p (w + 1)) 1 i k) := fun i k =>
    blk_projOp_letterFree hwp hS3 hL₂ h0₂ (by omega) (by omega) hbalF (by omega) cF1 cF2 i k
  have hT : ∀ τ i k, LetterFree s.toPNat' (E.T τ i k) := fun τ i k =>
    endHeads_T_letterFree hwp hS3 hL₂ h0₂ hl₂ (by omega) (by omega) hbalF hbalR (by omega) dL
      (by rw [hmw]; exact isCut_top _) dT (by rw [hmw]; exact isCut_top _) E hET1 hET2 τ i k
  have hρ : ∀ j, LetterFree s.toPNat'
      (rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) j /
        rhoRow w (boardW (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) (Fin.last w)) :=
    fun j => rho_ratio_letterFree_of_bal hwp hS3 hL₂ h0₂ hl₂ (by omega) (by omega) hbalF hbalR j
  obtain ⟨ε, hPf⟩ := compProfile_schur_occ St.O₂ hr
  have hspanPc : Prof.span (compProfile (St.O₂.flags.comp 0 hr)) = p + w := by
    rw [span_compProfile]
    show St.O₂.e 0 - St.O₂.a 1 = p + w
    omega
  have hw0 : 0 < Prof.span (compProfile (St.O₂.flags.comp 0 hr)) := by omega
  obtain ⟨hfP, cP, r, hfe, hc, hcL, hr', hS⟩ := prime_data_of_cell St.hf St.hs St.hd St.O₁
    (compProfile (St.O₂.flags.comp 0 hr)) ε hPf (hspanPc.trans hsw) hw0
  have hdata := freeFirstBorderDataAt_of_setting_guard (S := s.toPNat') St hsa hsw hW0 E
    (fun _ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      p p (w + 1)) 1 (compProfile (St.O₂.flags.comp 0 hr)) hw0 hfP hfe hc hcL hr' hS ε hPf hspanPc
    hB hT hρ hWag
    (by
      intro B₂ hpt hps' hBL ⟨LY', CY', IY', h', hBY⟩ x _
      obtain ⟨e1, e2, e3⟩ := isChildBoard_unique St.O₂.mate h' hch
      subst e1 e2 e3
      have key := hmate_first E B₂ hpt hps' hsw hY h0Y hlY cY1 cY2 hBY (fun i hi => hgram i hi)
        (by rw [hBL]; exact hEA1) (by rw [hBL]; exact hini)
        (fun _ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
          p p (w + 1)) (by rw [hBL])
      rw [key, Matrix.add_mulVec])
    (by rw [hET1, hET2]; exact hsrcSums)
  have hlift := hlift_of_profileOcc St.hf St.O₂ St.hs St.hd
  have hff := freeFirst_at_of_border_data St.hf hW0 hlift E
    (fun _ => Operators.blk (projOp (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries)
      p p (w + 1)) 1 hdata
  intro x hx
  have := hff x hx
  rw [hET1] at this
  exact this

end SkewRestorationClock.Cell
