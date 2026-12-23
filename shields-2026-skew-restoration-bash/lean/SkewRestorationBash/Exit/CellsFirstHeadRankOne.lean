/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsZeroRunClosed
import SkewRestorationBash.Exit.CellsTangentNative
import SkewRestorationBash.Exit.CellsThreeBandStatement
import SkewRestorationBash.Exit.CellsPairDataCorner

/-!
# The rank-one form of a free first head

`FreeHeadTangentNative S hT N T p` says that the head window `Q` of a read at the first grid is the
native zero model plus a column times the defect row \(\rho\) of the cell product, modulo the
maximal ideal at \(\chi=\infty\).  It is the tangent form of the paper's \(X=u\rho\)
(`rs:terminal-first-defect`).  This module records the paper's proof with the Lean statement each
step has or lacks, proves the steps that are field-level, and reduces the statement for the mate to
one finite flag condition on the words of its first head.

## The paper's proof, step by step

The paper: ``Suppose both actual first grids are free and their pair is nonnative \ldots{}  Thus by
\cref{rs:terminal-high-blocks} and the actual long-end spectra, \(X^-=X=u\rho,\ X^+=-X,\ u_0=0\).''

1. *Cases.*  Both first grids free (`FourFreeAt`), the pair nonnative.  A pair whose windows agree
   is `FreeHeadTangentNative.of_window_eq`; a read whose words are those of the native zero or one
   table is `FreeHeadTangentNative.of_native_words` (from `tangent_free_read`).  Present.
2. *The corner allocation* (`rs:terminal-high-blocks`).  With a source bit one, or a zero/zero pair
   whose native zero table is connected of full span, the actual pair is the two native heads.  So a
   nonnative pair has both source bits zero (the source windows are `source_head_window_zero`, their
   tangent statements `freeHeadTangent_source`, `freeHeadTangent_source_rotate`) and a nonspanning
   or disconnected zero table.  The spanning case is `spanning_zero_windows`; the one-bit case is
   `NoBadOneAt1` and `mate_head_flags1`.  The nonspanning zero/zero mate is not covered.
3. *The long-end spectra* (\eqref{eq:terminal-high-blocks-H4}, the exact first-head spectrum
   \(P_L-P_T=a_L\operatorname{rev}_w(L_{\mathrm{own}})\), \(a_L=P_Le_w\)).  The window of a free
   first head is the normalized inverse of the weak board of its words (`free_window_board`).  A
   board whose rows lie in the last row and the rows of the terminal proper board \(T_b\) and whose
   columns contain those of \(T_b\) is \(T_b\) plus a column times \(\rho\) after normalization
   (`h8_terminal_native_model`, here `normalized_board_terminal_spectrum`), and then its window and
   the native zero model agree on every tangent (`FreeHeadTangentNative.of_spectrum_flags`).
   Conversely the identity forces the three flag types (`terminal_spectrum_complete`).  The identity
   \(P_L-P_T=a r\) for the mate's first head is `ActualMeasuredTerminalSpectrum`, over the raw
   polynomial ring, whose kernel equality comes from the modular congruence of the coframes of the
   mate and of the anchor (`terminal_actual_spectrum_of_original_mapped_rows`); nothing carries it
   to `headWin`.  Missing.
4. *\(X^+=-X\).*  The pair sum `cells_head_pair_sum` makes the two mate defects opposite:
   `FreeHeadTangentNative.pair_partner`, `FreeHeadTangentNative.pair_partner_rotate`,
   `freeHeadTangent_mate_of_rotate`.  Present.
5. *\(X=u\rho\).*  Entries omit \(h_S\), so the valuation bound is exact:
   `FreeHeadTangentNative.exact_of_omits`, `FreeHeadTangentNative.eq_vecMulVec_of_omits`, and
   `FreeHeadTangentNative.of_eq_vecMulVec` back.  The vanishing of \(u_0\) is not used by `hΔ` or
   `hcal`.  Present.
6. *Consumption.*  `first_grid_diff_lt_one_of_tangent` and `first_grid_cal_lt_one_of_tangent`.

## What the field-level data do not give

The board form of the two windows, the pair sum, the source tangent statements, the native pair gap
law and the omission of \(h_S\) do not imply the statement.  At \(w=1\) take the caps \(g=1\),
\(g'=1-h_1z\) (so \(T=1-h_1z\), \(\rho=(-h_1,1)\)), the native zero boards
\((\{0\},\{0\})\) for \(N\) and \((\{1\},\{1\})\) for \(O\), and the native one table
\((\{1\},\{0\})\), whose model differs from the zero model by \(-h_1^{-1}e_0\rho\).  The empty
board for the mate and the full board for its half-turn satisfy
\(Q_H+Q_{H^r}=N_0+O_0\) exactly, and \((Q_H-N_0)t_0=(1,0)^{\mathsf T}\) is a nonzero constant.
Excluding such pairs is the corner-pole inventory of `rs:terminal-high-blocks`, which the
nonspanning zero/zero mate lacks.

## What remains for the mate at a four-free first grid

Prove the flag condition of `freeHeadTangent_mate_of_spectrum_flags` for the mate or, through
`freeHeadTangent_mate_of_rotate_spectrum_flags`, for its half-turn: every row of the first head's
words is the last row or a row of the terminal proper board, and every column of that board is a
column of the words.  `spectrum_flags_of_zero_words` shows this weakens the native-words hypothesis.
-/

open scoped Matrix WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

section Partner

/-- From the pair sum, the single-read tangent defect of the half-turned mate follows from that of
the mate and those of the two sources. -/
theorem defect_partner_lt_one {w : ℕ} (v : Valuation CohField ℤᵐ⁰) (c : Fin (w + 1) → CohField)
    {QH QHr QF QFr N0 O0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField}
    (hS : QH + QHr = QF + QFr)
    (hF : ∀ i, v (((QF - N0) *ᵥ c) i) < 1) (hFr : ∀ i, v (((QFr - O0) *ᵥ c) i) < 1)
    (hH : ∀ i, v (((QH - N0) *ᵥ c) i) < 1) (i : Fin (w + 1)) :
    v (((QHr - O0) *ᵥ c) i) < 1 := by
  have hR : QHr = QF + QFr - QH := eq_sub_of_add_eq' hS
  have e : (QHr - O0) *ᵥ c =
      (QF - N0) *ᵥ c + (QFr - O0) *ᵥ c - (QH - N0) *ᵥ c := by
    rw [← Matrix.add_mulVec, ← Matrix.sub_mulVec, hR]
    congr 1
    abel
  rw [e]
  simp only [Pi.sub_apply, Pi.add_apply]
  exact lt_of_le_of_lt (Valuation.map_sub v _ _)
    (max_lt (lt_of_le_of_lt (Valuation.map_add v _ _) (max_lt (hF i) (hFr i))) (hH i))

/-- **The two mate defects of a first grid are opposite along every tangent.**  With the tangent
statements of the two source reads and the pair sum at the grid `1`, the tangent statement of the
half-turned mate follows from that of the mate (the paper's `X^+ = -X`). -/
theorem FreeHeadTangentNative.pair_partner {F H : Diagram} {n p w S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hfit : 1 * p + 0 + (w + 1) ≤ n + 1) {N O : H8NativeRead w} {T : PowerSeries CohField}
    (tF : FreeHeadTangentNative S hFT N T p) (tFr : FreeHeadTangentNative S hFrT O T p)
    (tH : FreeHeadTangentNative S hHT N T p) : FreeHeadTangentNative S hHrT O T p := by
  intro d hd hdw i
  exact defect_partner_lt_one (centralInfinity S) _
    (cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hfit)
    (tF d hd hdw) (tFr d hd hdw) (tH d hd hdw) i

/-- The converse direction of `FreeHeadTangentNative.pair_partner`. -/
theorem FreeHeadTangentNative.pair_partner_rotate {F H : Diagram} {n p w S : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    (hfit : 1 * p + 0 + (w + 1) ≤ n + 1) {N O : H8NativeRead w} {T : PowerSeries CohField}
    (tF : FreeHeadTangentNative S hFT N T p) (tFr : FreeHeadTangentNative S hFrT O T p)
    (tHr : FreeHeadTangentNative S hHrT O T p) : FreeHeadTangentNative S hHT N T p := by
  intro d hd hdw i
  have hS := cells_head_pair_sum hF hH hwhole hFT hFrT hHT hHrT hfit
  exact defect_partner_lt_one (centralInfinity S) _ ((add_comm _ _).trans (hS.trans (add_comm _ _)))
    (tFr d hd hdw) (tF d hd hdw) (tHr d hd hdw) i

end Partner

section Reductions

/-- A mate window equal to the source window inherits the source's tangent statement. -/
theorem FreeHeadTangentNative.of_window_eq {F H : Diagram} {n S p w : ℕ}
    {hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField} (hw : headWin hHT p w 1 = headWin hFT p w 1)
    (h : FreeHeadTangentNative S hFT N T p) : FreeHeadTangentNative S hHT N T p := by
  intro d hd hdw i
  rw [hw]
  exact h d hd hdw i

/-- A read free at the grid `1` whose head words are those of the native zero table or of the native
one table has the tangent statement. -/
theorem FreeHeadTangentNative.of_native_words {D : Diagram} {n p w S : ℕ} (hp : 0 < p)
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hk : 1 * p + 0 + (w + 1) ≤ n + 1) (A : H8NativeRead w) (T : PowerSeries CohField)
    (hT0 : PowerSeries.coeff 0 T = 1) (cA : CohField)
    (hgap : A.oneModel - A.zeroModel = cA • h8CommonGap w T)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (A.gauge : PowerSeries CohField))
    (hfree : FreeAt D p w 1)
    (hflags : (∀ i : Fin (w + 1),
        (i ∈ A.zero.rows ↔ Xw D (1 * p + 0 + i.val : ℕ) = 1) ∧
        (i ∈ A.zero.cols ↔ Yw D (1 * p + 0 + i.val : ℕ) = 1)) ∨
      (∀ i : Fin (w + 1),
        (i ∈ A.one.rows ↔ Xw D (1 * p + 0 + i.val : ℕ) = 1) ∧
        (i ∈ A.one.cols ↔ Yw D (1 * p + 0 + i.val : ℕ) = 1))) :
    FreeHeadTangentNative S hT A T p :=
  FreeHeadTangentNative.of_mulVec_eq
    (tangent_free_read hp hD hT le_rfl hk A T hT0 cA hgap hGauge hfree hflags)

/-- **The tangent statement is exact, not asymptotic, when the entries omit `h_S`.**  The window
minus the native zero model and the defect row have entries omitting the selected raw, so the
valuation bound is the vanishing of the defect on every tangent. -/
theorem FreeHeadTangentNative.exact_of_omits {D : Diagram} {n p w S : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField} (h : FreeHeadTangentNative S hT N T p)
    (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hT p w 1 - N.zeroModel) i j ∈ centralOtherRaws S)
    (d : ℕ) (hd : d < w + 1) (hdw : d < w) :
    (headWin hT p w 1 - N.zeroModel) *ᵥ tdVec w d hd (gapRow w T) = 0 := by
  funext i
  exact omit_small_zero S (mulVec_mem _ _ hXK _ (tdVec_mem _ _ hρK d hd) i) (h d hd hdw i)

/-- **The tangent statement is the rank-one form `Q = N + u ρ`**, with `u` the last column of the
difference, when the entries omit `h_S`. -/
theorem FreeHeadTangentNative.eq_vecMulVec_of_omits {D : Diagram} {n p w S : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField} (h : FreeHeadTangentNative S hT N T p)
    (hT0 : PowerSeries.coeff 0 T = 1)
    (hρK : ∀ j, gapRow w T j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hT p w 1 - N.zeroModel) i j ∈ centralOtherRaws S) :
    headWin hT p w 1 - N.zeroModel = Matrix.vecMulVec
      (fun i => (headWin hT p w 1 - N.zeroModel) i (Fin.last w)) (gapRow w T) :=
  eq_vecMulVec_of_td _ T hT0 fun d hd hdw => h.exact_of_omits hρK hXK d hd hdw

/-- Conversely, the rank-one form `Q = N + u ρ` is the tangent statement. -/
theorem FreeHeadTangentNative.of_eq_vecMulVec {D : Diagram} {n p w S : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} {N : H8NativeRead w}
    {T : PowerSeries CohField} (hT0 : PowerSeries.coeff 0 T = 1) (u : Fin (w + 1) → CohField)
    (h : headWin hT p w 1 = N.zeroModel + Matrix.vecMulVec u (gapRow w T)) :
    FreeHeadTangentNative S hT N T p := by
  refine FreeHeadTangentNative.of_mulVec_eq fun d hd hdw => ?_
  rw [h, Matrix.add_mulVec, vecMulVec_gapRow_mulVec_td T hT0 u hd, add_zero]

end Reductions

section Spectrum

/-- The normalized inverse of a board whose flags lie in the terminal spectrum of the native
terminal proper board `PD.TbR` is that board's normalized inverse plus a column times the defect
row. -/
theorem normalized_board_terminal_spectrum {w S : ℕ} {A B : H8NativeRead w}
    {T : PowerSeries CohField}
    (PD : PairBoardDataCorner S w A B T) (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hr : W.rows ⊆ insert (Fin.last w) PD.TbR.rows) (hc : PD.TbR.cols ⊆ W.cols) :
    normalizedInverse (capSeriesGauge w A.gauge) W.physicalInverse =
      normalizedInverse (capSeriesGauge w A.gauge) PD.TbR.physicalInverse +
        Matrix.vecMulVec
          ((normalizedInverse (capSeriesGauge w A.gauge) W.physicalInverse).col (Fin.last w))
          (gapRow w T) := by
  have hterm := h8_terminal_native_model (w := w) (g := B.gauge) (h := A.gauge)
    PD.TbR W PD.hH PD.hcR PD.hhR hr hc
  have hprod : (↑(A.gauge * B.gauge) : PowerSeries CohField) = T := PD.hT
  rw [hprod] at hterm
  exact hterm

/-- **The tangent statement of a free first head whose flags lie in the terminal spectrum of the
native terminal proper board.**  The words of the read at the first head are the flags of the weak
board whose normalized inverse is the window (`free_window_board`); when its rows lie in the last
row and the rows of `PD.TbR` and its columns contain those of `PD.TbR`, the window is the normalized
terminal block plus a column times the defect row, exactly as for the native zero table
(`tangent_ending_read`), so the two agree on every tangent. -/
theorem FreeHeadTangentNative.of_spectrum_flags {η : MarkedInner} {D : Diagram} {n : ℕ}
    (hD : IsConnectedSkew D) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < η.period.toNat) (hw : 1 * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    {A B : H8NativeRead η.width}
    (PD : PairBoardDataCorner (η.period.toNat + η.width) η.width A B (centralNativeCellProduct η))
    (hT0 : PowerSeries.coeff 0 (centralNativeCellProduct η) = 1)
    (hGauge : ∀ k ≤ η.width, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (A.gauge : PowerSeries CohField))
    (hf : FreeAt D η.period.toNat η.width 1)
    (hrows : ∀ i : Fin (η.width + 1),
      Xw D ((η.period.toNat + i.val : ℕ) : ℤ) = 1 → i = Fin.last η.width ∨ i ∈ PD.TbR.rows)
    (hcols : ∀ i ∈ PD.TbR.cols, Yw D ((η.period.toNat + i.val : ℕ) : ℤ) = 1) :
    FreeHeadTangentNative (η.period.toNat + η.width) hT A (centralNativeCellProduct η)
      η.period.toNat := by
  obtain ⟨W, hW, hQ⟩ := free_window_board (j := 1) le_rfl hp hD hT hw A.gauge hGauge hf
  have e : ∀ i : Fin (η.width + 1), 1 * η.period.toNat + 0 + i.val = η.period.toNat + i.val :=
    fun i => by omega
  have hr : W.rows ⊆ insert (Fin.last η.width) PD.TbR.rows := by
    intro i hi
    have := (hW i).1.mp hi
    rw [e i] at this
    exact Finset.mem_insert.mpr (hrows i this)
  have hc : PD.TbR.cols ⊆ W.cols := by
    intro i hi
    refine (hW i).2.mpr ?_
    rw [e i]
    exact hcols i hi
  have hW' := normalized_board_terminal_spectrum PD W hr hc
  have hZ := normalized_board_terminal_spectrum PD A.zero PD.hrR PD.hcR'
  refine FreeHeadTangentNative.of_mulVec_eq fun d hd hdw => ?_
  have hz : A.zeroModel = normalizedInverse (capSeriesGauge η.width A.gauge)
      A.zero.physicalInverse := rfl
  rw [hQ, hz, hW', hZ, Matrix.add_mulVec, Matrix.add_mulVec,
    rankOne_mulVec_td hd _ _ (gapRow_last _ hT0), rankOne_mulVec_td hd _ _ (gapRow_last _ hT0)]

/-- The native zero table's own words satisfy the flag condition of
`FreeHeadTangentNative.of_spectrum_flags`: the condition is a weakening of the native-zero-words
hypothesis of `FreeHeadTangentNative.of_native_words`, not an independent input. -/
theorem spectrum_flags_of_zero_words {w S : ℕ} {A B : H8NativeRead w} {T : PowerSeries CohField}
    (PD : PairBoardDataCorner S w A B T) {D : Diagram} {p : ℕ}
    (hX : ∀ i : Fin (w + 1), (i ∈ A.zero.rows ↔ Xw D ((p + i.val : ℕ) : ℤ) = 1) ∧
      (i ∈ A.zero.cols ↔ Yw D ((p + i.val : ℕ) : ℤ) = 1)) :
    (∀ i : Fin (w + 1), Xw D ((p + i.val : ℕ) : ℤ) = 1 → i = Fin.last w ∨ i ∈ PD.TbR.rows) ∧
      (∀ i ∈ PD.TbR.cols, Yw D ((p + i.val : ℕ) : ℤ) = 1) :=
  ⟨fun i hi => Finset.mem_insert.mp (PD.hrR ((hX i).1.mpr hi)),
    fun i hi => (hX i).2.mp (PD.hcR' hi)⟩

end Spectrum

section Frame

variable {η : MarkedInner} {s t : ℤ} {C H : Diagram}

/-- **The mate's tangent statement from the half-turned mate's.**  In a frame of the setting, at a
first grid free in the four reads, the tangent statement of the half-turned mate against the native
read `O` gives that of the mate against `N`: the sources have both statements
(`freeHeadTangent_source`, `freeHeadTangent_source_rotate`) and the pair sum makes the two mate
defects opposite. -/
theorem freeHeadTangent_mate_of_rotate (hη : η.IsLegalNonempty) (hph : η.IsPhases s t)
    (hq : 2 ≤ η.period) (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfour : FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    (hHr : FreeHeadTangentNative (η.period.toNat + η.width) hHrT D.O (centralNativeCellProduct η)
      η.period.toNat) :
    FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
      η.period.toNat :=
  FreeHeadTangentNative.pair_partner_rotate (hη.1.isConnectedSkew_compose hC) hH hwhole
    (grid_fit hη.1 hC hFT 1 h1C)
    (freeHeadTangent_source hη hph hq hC D hFT h1C hfour.2.2.1)
    (freeHeadTangent_source_rotate hη hph hq hC D hFT hFrT h1C hfour.2.2.2) hHr

/-- **The mate's tangent statement from its first-head flags lying in the terminal spectrum of the
native terminal proper board of the pair data `D.pd`.** -/
theorem freeHeadTangent_mate_of_spectrum_flags (hη : η.IsLegalNonempty)
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H) (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfH : FreeAt H η.period.toNat η.width 1)
    (hrows : ∀ i : Fin (η.width + 1), Xw H ((η.period.toNat + i.val : ℕ) : ℤ) = 1 →
      i = Fin.last η.width ∨ i ∈ D.pd.TbR.rows)
    (hcols : ∀ i ∈ D.pd.TbR.cols, Yw H ((η.period.toNat + i.val : ℕ) : ℤ) = 1) :
    FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
      η.period.toNat :=
  FreeHeadTangentNative.of_spectrum_flags hH hHT (by have := hη.1.period_pos; omega)
    (grid_fit hη.1 hC hFT 1 h1C) D.pd (centralNativeCellProduct_coeff_zero D)
    (D.readH.gauge hHT).1 hfH hrows hcols

/-- The same for the half-turned mate against the terminal board of the pair data `D.pdR`, which
gives the tangent statement of the mate through `freeHeadTangent_mate_of_rotate`. -/
theorem freeHeadTangent_mate_of_rotate_spectrum_flags (hη : η.IsLegalNonempty)
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameData η s t C H) {n : ℕ}
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (η.compose C))).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (h1C : 1 < span C)
    (hfour : FourFreeAt (η.compose C) H η.period.toNat η.width 1)
    (hrows : ∀ i : Fin (η.width + 1), Xw (rotate H) ((η.period.toNat + i.val : ℕ) : ℤ) = 1 →
      i = Fin.last η.width ∨ i ∈ D.pdR.TbR.rows)
    (hcols : ∀ i ∈ D.pdR.TbR.cols, Yw (rotate H) ((η.period.toNat + i.val : ℕ) : ℤ) = 1) :
    FreeHeadTangentNative (η.period.toNat + η.width) hHT D.N (centralNativeCellProduct η)
      η.period.toNat :=
  freeHeadTangent_mate_of_rotate hη hph hq hC hH hwhole D hFT hFrT hHT hHrT h1C hfour
    (FreeHeadTangentNative.of_spectrum_flags (isConnectedSkew_rotate hH) hHrT
      (by have := hη.1.period_pos; omega) (grid_fit hη.1 hC hFT 1 h1C) D.pdR
      (centralNativeCellProduct_coeff_zero D) (D.readHr.gauge hHrT).1 hfour.2.1 hrows hcols)

end Frame

end SkewRestorationBash
