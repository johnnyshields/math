/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNativeW
import SkewRestorationBash.Exit.CellsBadRunAssembly
import SkewRestorationBash.PureCellDoubleFreeNativeProbes
import SkewRestorationBash.Exit.RibbonOrdinaryTwoTailSpCandidates
import SkewRestorationBash.Exit.CellsSpanningZero
import SkewRestorationBash.Exit.CellsGapScalar
import SkewRestorationBash.Exit.CellsD0Facts


/-!
# The head flags at a grid with a source bit one

`rs:terminal-high-blocks`: "If at least one source bit is \(1\), the actual pair consists of the two
native heads with the same bit inventory."  At a grid free in the four reads of the pure-cell
setting whose coarse source bit is one in either direction, the mate's head window has the flags of
a native table.  The argument is the full-corner allocation of the paired sum at the pole of the
one table's corner (`double_free_full_span_from_source_bits`), at an arbitrary free window
(`double_free_full_span_at_window`) instead of the first one.

* `mate_head_board`, `pole_head_eq_normalized`: a free head of a read as a head board in the pole
  field, in any polynomial gauge with the native gauge as its window.
* `lower_flags_native`, `upper_flags_native`: the native probe boards read the rows and columns of
  the native tables of the mark and of its half-turn.
* `native_full_corner_of_root`: the one table carries the full corner at a common root in both
  reads, the zero table is regular there, and the common gap gives the swap identity.
* `bit_one_flags_of_pole`: the statement of `CellsFrameNativeW.noBadOne` (with the hypothesis
  that some source bit is one), given that the corner of the one table is the negative reciprocal
  of an affine monic `h_w - α` with `α` in the lower field.
-/

open scoped Matrix BigOperators

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

private theorem pole_eq_of_same_flags {w : ℕ} {A B : DoubleFreeHeadBoard w}
    {g : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ} (h : A.SameFlags B) :
    secondPoleHead A.board (noTailTopEval w) g = secondPoleHead B.board (noTailTopEval w) g := by
  have hP : secondPoleHead A.board (markedCapRawEval w) g =
      secondPoleHead B.board (markedCapRawEval w) g :=
    (double_free_window_eq_iff_flags A B g).mpr h
  have he := congrArg (fun Q => Q.map positiveRawEmbedding) hP
  simpa only [second_pole_head_maps] using he


private theorem bit_whole_flag_order {D : Diagram} {n : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) :
    let P := (cellProfile D).2
    let r := wholeProperRows P ht
    let c := wholeProperCols P ht
    StrictAnti r ∧ StrictAnti c ∧ (∀ i, c i ≤ r i) := by
  let P := (cellProfile D).2
  let r := wholeProperRows P ht
  let c := wholeProperCols P ht
  change StrictAnti r ∧ StrictAnti c ∧ (∀ i, c i ≤ r i)
  have hr (i : Fin (cellProfile D).1) : ((r i).val : ℤ) = P.xi i.succ :=
    whole_proper_row_int P ht i
  have hc (i : Fin (cellProfile D).1) : ((c i).val : ℤ) = P.zeta i.castSucc :=
    whole_proper_col_int P ht i
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hsucc : i.succ < j.succ := Fin.lt_def.mpr
      (Nat.add_lt_add_right (Fin.lt_def.mp hij) 1)
    have he := P.xi_strictAnti hsucc
    rw [← hr i, ← hr j] at he
    exact Fin.lt_def.mpr (by exact_mod_cast he)
  · intro i j hij
    have he := P.zeta_strictAnti (show i.castSucc < j.castSucc from Fin.lt_def.mpr
      (Fin.lt_def.mp hij))
    rw [← hc i, ← hc j] at he
    exact Fin.lt_def.mpr (by exact_mod_cast he)
  · intro i
    have he := P.zeta_le_xi_succ i
    rw [← hr i, ← hc i] at he
    exact Fin.le_def.mpr (by exact_mod_cast he)

private theorem bit_actual_flag_cut {D : Diagram} {n k : ℕ}
    (ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h : HasPhysicalSquareCutBefore D k) :
    HasSquareCutBefore (fun i => (wholeProperRows (cellProfile D).2 ht i).val)
      (fun i => (wholeProperCols (cellProfile D).2 ht i).val) k := by
  intro i
  change (wholeProperRows (cellProfile D).2 ht i).val < k ↔
    (wholeProperCols (cellProfile D).2 ht i).val < k
  rw [grid_row_coordinates, grid_col_coordinates]
  exact h i

/-- The proper flags of a connected diagram at an interior window read its closed words. -/
theorem proper_flags_words {D : Diagram} (hD : IsConnectedSkew D) {n a w : ℕ} (ha₀ : 0 < a)
    {ht : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)} (ha : a + (w + 1) ≤ n + 1)
    (x : Fin (w + 1)) :
    (strideWindow ha x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔
      Xw D ((a + x.val : ℕ) : ℤ) = 1) ∧
    (strideWindow ha x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔
      Yw D ((a + x.val : ℕ) : ℤ) = 1) := by
  let P : NoTailRead n := ⟨D, ht⟩
  let y := strideWindow ha x
  have hy : y.val = a + x.val := rfl
  have hpos : 0 < y.val := by rw [hy]; omega
  have htop : (span D : ℤ) = ((n + 1 : ℕ) : ℤ) :=
    (SkewRibbonPeriod.span_eq_xi_zero hD).trans ht
  have hh := driver_proper_flags P y hpos
  have hWord := SkewAreaInduction.native_beta_words hD (by
    exact_mod_cast hpos.le : (0 : ℤ) ≤ y.val) (by rw [htop]; exact_mod_cast y.isLt.le)
  rw [hy] at hh hWord
  exact ⟨hh.1.trans hWord.1, hh.2.trans hWord.2⟩

/-- The pole window of a head board is the normalized physical inverse of any weak board with the
same flags. -/
theorem pole_head_eq_normalized {w k : ℕ} (Bd : BiasBoard w k)
    (W : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hfl : ∀ x : Fin (w + 1), (x ∈ W.rows ↔ x ∈ Set.range Bd.rows) ∧
      (x ∈ W.cols ↔ x ∈ Set.range Bd.cols))
    (g0 : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ) :
    secondPoleHead Bd (noTailTopEval w) g0 =
      normalizedInverse (liveGauge w (noTailTopEval w) g0) W.physicalInverse := by
  classical
  obtain ⟨W', hW'f, hW'⟩ := ordinary_physical_weak_head_of_bias_board Bd g0
  have e1 : secondPoleHead Bd (noTailTopEval w) g0 =
      (secondPoleHead Bd (markedCapRawEval w) g0).map positiveRawEmbedding :=
    (second_pole_head_maps Bd g0).symm
  have hmap : (normalizedInverse (liveGauge w (markedCapRawEval w) g0) W'.physicalInverse).map
      positiveRawEmbedding = normalizedInverse (liveGauge w (noTailTopEval w) g0)
        (W'.physicalInverse.map positiveRawEmbedding) := by
    unfold normalizedInverse
    rw [Matrix.map_mul, Matrix.map_mul]
    rfl
  have hrows : W'.toPhysical.rows = W.rows := by
    ext x
    exact (hW'f x).1.trans (hfl x).1.symm
  have hcols : W'.toPhysical.cols = W.cols := by
    ext x
    exact (hW'f x).2.trans (hfl x).2.symm
  have hinv : W'.toPhysical.physicalInverse = W.physicalInverse := by
    apply W'.toPhysical.solve_unique
    · exact fun _ hi _ => W'.toPhysical.output_absent hi
    · exact fun _ hi _ => W.output_absent (hcols ▸ hi)
    · intro i hi j
      rw [W'.toPhysical.row_equation hi, W.row_equation (hrows ▸ hi)]
  rw [e1, ← hW', hmap, ← tts_toPhysical_physicalInverse, hinv]

/-- A free head of a read, in the pole field: a head board whose pole window is the mate's head
window in any polynomial gauge that has the native gauge as its window. -/
theorem mate_head_board {D : Diagram} (hD : IsConnectedSkew D) {n p w g : ℕ} (hg1 : 1 ≤ g)
    (hp : 0 < p) (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * p + 0 + (w + 1) ≤ n + 1) (hf : FreeAt D p w g)
    (g0 : (PowerSeries (Polynomial (markedCapLowerField w)))ˣ)
    (gN : (PowerSeries CohField)ˣ)
    (hGauge : ∀ k ≤ w, (wholePhysicalCoframeCap (cellProfile D).2 hT).coefficients k =
      PowerSeries.coeff k (gN : PowerSeries CohField))
    (hg0 : (liveGauge w (noTailTopEval w) g0 : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
      (capSeriesGauge w gN : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)) :
    ∃ A : DoubleFreeHeadBoard w,
      secondPoleHead A.board (noTailTopEval w) g0 = headWin hT p w g ∧
      ∀ x : Fin (w + 1), (x ∈ Set.range A.board.rows ↔ Xw D ((g * p + 0 + x.val : ℕ) : ℤ) = 1) ∧
        (x ∈ Set.range A.board.cols ↔ Yw D ((g * p + 0 + x.val : ℕ) : ℤ) = 1) := by
  classical
  obtain ⟨W, hWf, hWQ⟩ := free_window_board hg1 hp hD hT hfit gN hGauge hf
  obtain ⟨cL, cR⟩ := freeAt_cuts hg1 hf
  have hfit' : g * p + (w + 1) ≤ n + 1 := by omega
  obtain ⟨hR, hC, hfeas⟩ := bit_whole_flag_order hT
  have cL' := bit_actual_flag_cut hT cL
  have cR' := bit_actual_flag_cut hT (show HasPhysicalSquareCutBefore D (g * p + (w + 1)) from cR)
  obtain ⟨k, B, hB⟩ := one_tail_matched_weak_window _ _ hR hC hfeas hfit' cL' cR'
  have hq : 0 < g * p := Nat.mul_pos (by omega) hp
  have hwords : ∀ x : Fin (w + 1), (x ∈ Set.range B.rows ↔ Xw D ((g * p + 0 + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Set.range B.cols ↔ Yw D ((g * p + 0 + x.val : ℕ) : ℤ) = 1) := by
    intro x
    have h := proper_flags_words hD (ht := hT) hq hfit' x
    exact ⟨(hB x).1.symm.trans (h.1.trans (by simp)), (hB x).2.symm.trans (h.2.trans (by simp))⟩
  refine ⟨⟨k, B⟩, ?_, hwords⟩
  have hfl : ∀ x : Fin (w + 1), (x ∈ W.rows ↔ x ∈ Set.range B.rows) ∧
      (x ∈ W.cols ↔ x ∈ Set.range B.cols) := fun x =>
    ⟨((hWf x).1.trans (hwords x).1.symm), ((hWf x).2.trans (hwords x).2.symm)⟩
  have hu : liveGauge w (noTailTopEval w) g0 = capSeriesGauge w gN := Units.ext hg0
  rw [pole_head_eq_normalized B W hfl g0, hu, hWQ]

set_option maxHeartbeats 1600000 in
-- The paired sum of four head windows and the pole allocation share one elaboration.
/-- **The full-span return at a free window.**  The source window `a` of `F` and of its half-turn
are the native tables `L b` and `R br`; if the selected full corner is carried by one of the two
source tables, the mate's two window boards are those two tables, in the order of the paired sum. -/
theorem double_free_full_span_at_window {w : ℕ} {F H : Diagram} {n a : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hWhole : cellSchur F = cellSchur H)
    (hwidth : 0 < w) (ha : a + (w + 1) ≤ n + 1)
    (htF : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htFr : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htH : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (htHr : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (f : DoubleFreeAmbientRead (w := w) htF ha) (fr : DoubleFreeAmbientRead (w := w) htFr ha)
    (A Am : DoubleFreeHeadBoard w)
    (hA : secondPoleHead A.board (noTailTopEval w) f.gauge =
      (wholePhysicalCoframeCap (cellProfile H).2 htH).normalized.submatrix
        (strideWindow ha) (strideWindow ha))
    (hAm : secondPoleHead Am.board (noTailTopEval w) fr.gauge =
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 htHr).normalized.submatrix
        (strideWindow ha) (strideWindow ha))
    (L R : Bool → DoubleFreeHeadBoard w) (b br : Bool)
    (hFlags : f.head.SameFlags (L b)) (hFlagsR : fr.head.SameFlags (R br))
    (Pole : DoubleFreeNativeFullCorner f.gauge fr.gauge L R) :
    (b = Pole.bit ∨ br = Pole.bit →
      (A.SameFlags (L b) ∧ Am.SameFlags (R br)) ∨ (A.SameFlags (L br) ∧ Am.SameFlags (R b))) := by
  intro hLive
  have hF₀ := pole_eq_of_same_flags (g := f.gauge) hFlags
  have hF₁ := pole_eq_of_same_flags (g := fr.gauge) hFlagsR
  have hPair := original_head_diagonal_pair hF hH hWhole ha htF htFr htH htHr
  have hpole : secondPoleHead A.board (noTailTopEval w) f.gauge +
      secondPoleHead Am.board (noTailTopEval w) fr.gauge =
      secondPoleHead (L b).board (noTailTopEval w) f.gauge +
        secondPoleHead (R br).board (noTailTopEval w) fr.gauge := by
    rw [hA, hAm, ← hF₀, ← hF₁, f.original, fr.original]
    exact hPair
  exact double_free_full_span_from_source_bits hwidth Pole.root f.gauge fr.gauge
    f.gauge_one fr.gauge_one A Am L R Pole.bit b br hLive
    Pole.lower_on Pole.upper_on Pole.lower_off Pole.upper_off Pole.swap hpole


private theorem mem_closed_rows {D : Diagram} {q : ℤ} {w : ℕ} (x : Fin (w + 1)) :
    (x.val : ℤ) ∈ terminalClosedRows D q (w : ℤ) ↔ Xw D (q + x.val) = 1 := by
  simp only [terminalClosedRows, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
  exact and_iff_right ⟨by positivity, by have := x.isLt; omega⟩

private theorem mem_closed_cols {D : Diagram} {q : ℤ} {w : ℕ} (x : Fin (w + 1)) :
    (x.val : ℤ) ∈ terminalClosedCols D q (w : ℤ) ↔ Yw D (q + x.val) = 1 := by
  simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc]
  exact and_iff_right ⟨by positivity, by have := x.isLt; omega⟩

/-- **The words of a composite at a grid with equal coarse bits are those of the native table of
that bit.** -/
theorem native_words_of_bit {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hPhase : ω.IsPhases s t) (hp : 2 ≤ ω.period) {D : Diagram} (hD : IsConnectedSkew D)
    {g : ℕ} (hg : g ≤ span D) (hBit : Xw D (g : ℤ) = Yw D (g : ℤ)) {w : ℕ} (hw : ω.width = w)
    (N : H8NativeRead w) (hZ : NativeZeroTable ω s t N) (hO : NativeOneTable ω s t N)
    (b : Bool) (hX : Xw D (g : ℤ) = (b.toNat : ℤ)) (i : Fin (w + 1)) :
    (i ∈ (if b then N.one else N.zero).rows ↔
      Xw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
    (i ∈ (if b then N.one else N.zero).cols ↔
      Yw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) := by
  subst hw
  have hwi : (i.val : ℤ) ≤ ω.widthZ := by
    change (i.val : ℤ) ≤ (ω.width : ℤ)
    exact_mod_cast (Nat.le_of_lt_succ i.isLt)
  have h := native_grid_all_closed_words hω hPhase hp hD
    (j := (g : ℤ)) (x := i.val) (by positivity) (by exact_mod_cast hg) (by omega) hwi
  have hExact : Xw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) =
        nativeGridRowWord ω s t i.val (Xw D g) (Yw D g) ∧
      Yw (ω.compose D) ((g * ω.period.toNat + 0 + i.val : ℕ) : ℤ) =
        nativeGridColWord ω s t i.val (Xw D g) (Yw D g) := by
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.add_zero, Nat.cast_zero, add_zero,
      Int.toNat_of_nonneg hω.1.period_pos.le] using h
  have hY := hBit.symm.trans hX
  rw [hX, hY] at hExact
  rw [hExact.1, hExact.2]
  cases b
  · exact hZ i
  · exact hO i

/-- The lower native probe boards read the rows and columns of the native tables of the mark. -/
theorem lower_flags_native {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (N : H8NativeRead η.width)
    (hZ : NativeZeroTable η s t N) (hO : NativeOneTable η s t N)
    (T : DoubleFreeNativeProbes η η.period η.width) (b : Bool) (x : Fin (η.width + 1)) :
    (x ∈ Set.range (T.lower b).board.rows ↔ x ∈ (if b then N.one else N.zero).rows) ∧
    (x ∈ Set.range (T.lower b).board.cols ↔ x ∈ (if b then N.one else N.zero).cols) := by
  obtain ⟨hP, hs, hx, hy⟩ := free_head_probe_facts b
  have hb : Xw (freeHeadBitProbe b) ((1 : ℕ) : ℤ) = (b.toNat : ℤ) := by
    cases b <;> simpa using hx
  have hn := native_words_of_bit hη hph hq hP (g := 1) (by omega)
    (by rw [Nat.cast_one, hx, hy]) rfl N hZ hO b hb x
  have hpc : ((1 * η.period.toNat + 0 + x.val : ℕ) : ℤ) = η.period + x.val := by
    rw [one_mul, Nat.add_zero, Nat.cast_add, Int.toNat_of_nonneg hη.1.period_pos.le]
  rw [hpc] at hn
  exact ⟨(T.lower_flags b x).1.trans ((mem_closed_rows x).trans hn.1.symm),
    (T.lower_flags b x).2.trans ((mem_closed_cols x).trans hn.2.symm)⟩

/-- The upper native probe boards read the rows and columns of the native tables of the turned
mark. -/
theorem upper_flags_native {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (O : H8NativeRead η.width)
    (hZ : NativeZeroTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (hO : NativeOneTable η.rotate (η.widthZ - t) (η.widthZ - s) O)
    (T : DoubleFreeNativeProbes η η.period η.width) (b : Bool) (x : Fin (η.width + 1)) :
    (x ∈ Set.range (T.upper b).board.rows ↔ x ∈ (if b then O.one else O.zero).rows) ∧
    (x ∈ Set.range (T.upper b).board.cols ↔ x ∈ (if b then O.one else O.zero).cols) := by
  obtain ⟨hP, hs, hx, hy⟩ := free_head_probe_facts b
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hq' : 2 ≤ η.rotate.period := by rwa [MarkedInner.period_rotate]
  have hPr := isConnectedSkew_rotate hP
  have hsZ : (span (freeHeadBitProbe b) : ℤ) = 2 := by exact_mod_cast hs
  have hWords := terminal_closed_words_rotate hP (x := 1) (by decide) (by omega)
  rw [hsZ, show (2 : ℤ) - 1 = 1 by norm_num] at hWords
  have hXr : Xw (rotate (freeHeadBitProbe b)) 1 = (b.toNat : ℤ) := by
    rw [hWords.1, hy]; cases b <;> simp
  have hYr : Yw (rotate (freeHeadBitProbe b)) 1 = (b.toNat : ℤ) := by
    rw [hWords.2, hx]; cases b <;> simp
  have hn := native_words_of_bit hηr hphr hq' hPr (g := 1) (by rw [span_rotate]; omega)
    (by rw [Nat.cast_one, hXr, hYr]) (MarkedInner.width_rotate η) O hZ hO b
    (by rw [Nat.cast_one]; exact hXr) x
  have hcomp := MarkedInner.rotate_compose hP.2.1 η
  have hpc : ((1 * η.rotate.period.toNat + 0 + x.val : ℕ) : ℤ) = η.period + x.val := by
    rw [one_mul, Nat.add_zero, Nat.cast_add, MarkedInner.period_rotate,
      Int.toNat_of_nonneg hη.1.period_pos.le]
  rw [hcomp, hpc] at hn
  exact ⟨(T.upper_flags b x).1.trans ((mem_closed_rows x).trans hn.1.symm),
    (T.upper_flags b x).2.trans ((mem_closed_cols x).trans hn.2.symm)⟩


/-- **The full-corner allocation of the native probes.**  If the corner entry `-χ⁻¹` of the one
table is the negative reciprocal of an affine monic `h_w - α` with `α` in the lower field, then the
one table carries the full corner at the root `α` in both reads, the zero table is regular at that
root, and the common gap gives the swap identity of the paired sum. -/
theorem native_full_corner_of_root {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram}
    (D : CellsFrameNativeCore2 η s t C H) (T : DoubleFreeNativeProbes η η.period η.width)
    (g1 g2 : (PowerSeries (Polynomial (markedCapLowerField η.width)))ˣ)
    (hg1 : (liveGauge η.width (noTailTopEval η.width) g1 :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.N.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField))
    (hg2 : (liveGauge η.width (noTailTopEval η.width) g2 :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.O.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField))
    (hχ : ∃ α : markedCapLowerField η.width,
      noTailTopEval η.width (Polynomial.X - Polynomial.C α) = D.pd.χ) :
    ∃ P : DoubleFreeNativeFullCorner g1 g2 T.lower T.upper, P.bit = true := by
  classical
  obtain ⟨α, hα⟩ := hχ
  have hu1 : liveGauge η.width (noTailTopEval η.width) g1 = capSeriesGauge η.width D.N.gauge :=
    Units.ext hg1
  have hu2 : liveGauge η.width (noTailTopEval η.width) g2 = capSeriesGauge η.width D.O.gauge :=
    Units.ext hg2
  have mL : ∀ b : Bool, secondPoleHead (T.lower b).board (noTailTopEval η.width) g1 =
      (if b then D.N.oneModel else D.N.zeroModel) := by
    intro b
    rw [pole_head_eq_normalized (T.lower b).board (if b then D.N.one else D.N.zero)
      (fun x => ⟨((lower_flags_native hη hph hq D.N D.tableZ D.tableO T b x).1).symm,
        ((lower_flags_native hη hph hq D.N D.tableZ D.tableO T b x).2).symm⟩) g1, hu1]
    cases b <;> rfl
  have mR : ∀ b : Bool, secondPoleHead (T.upper b).board (noTailTopEval η.width) g2 =
      (if b then D.O.oneModel else D.O.zeroModel) := by
    intro b
    rw [pole_head_eq_normalized (T.upper b).board (if b then D.O.one else D.O.zero)
      (fun x => ⟨((upper_flags_native hη hph hq D.O D.tableZR D.tableOR T b x).1).symm,
        ((upper_flags_native hη hph hq D.O D.tableZR D.tableOR T b x).2).symm⟩) g2, hu2]
    cases b <;> rfl
  have hc1 : D.N.oneModel 0 (Fin.last η.width) = -D.pd.χ⁻¹ :=
    (normalized_corner D.N.gauge D.N.one.physicalInverse D.pd.hg0).trans D.pd.hl
  have hc0 : D.N.zeroModel 0 (Fin.last η.width) = D.pd.z :=
    (normalized_corner D.N.gauge D.N.zero.physicalInverse D.pd.hg0).trans D.pd.hzc
  have ho1 : D.O.oneModel 0 (Fin.last η.width) = -D.pd.χ⁻¹ :=
    (normalized_corner D.O.gauge D.O.one.physicalInverse D.pd.hh0).trans D.pd.hlo
  have ho0 : D.O.zeroModel 0 (Fin.last η.width) = D.pd.z :=
    (normalized_corner D.O.gauge D.O.zero.physicalInverse D.pd.hh0).trans
      ((turn_corner_eq D.pd.hNNR).trans D.pd.hzc)
  have hne : -D.pd.χ⁻¹ - D.pd.z ≠ 0 :=
    native_gap_scalar_ne_zero hη hph rfl D.N D.tableZ D.tableO _ D.pd.laws.left_gap
  have hz : D.pd.z ≠ -D.pd.χ⁻¹ := fun h => hne (sub_eq_zero.mpr h.symm)
  have hgapL := D.pd.laws.left_gap
  have hgapR := D.pd.laws.right_gap
  refine ⟨⟨true, α, ?_, ?_, ?_, ?_, ?_⟩, rfl⟩
  · rw [mL true, hα]; simpa using hc1
  · rw [mR true, hα]; simpa using ho1
  · rw [show (!true) = false from rfl, mL false, hα]
    change D.N.zeroModel 0 (Fin.last η.width) ≠ _
    rw [hc0]; simpa using hz
  · rw [show (!true) = false from rfl, mR false, hα]
    change D.O.zeroModel 0 (Fin.last η.width) ≠ _
    rw [ho0]; simpa using hz
  · rw [show (!true) = false from rfl, mL true, mR false, mL false, mR true]
    have h := hgapL.trans hgapR.symm
    change D.N.oneModel + D.O.zeroModel = D.N.zeroModel + D.O.oneModel
    rw [add_comm D.N.zeroModel D.O.oneModel]
    exact sub_eq_sub_iff_add_eq_add.mp h

private theorem bit_eq_true_of {X : ℤ} {b : Bool} (hb : X = (b.toNat : ℤ)) (h : X = 1) :
    b = true := by
  cases b
  · rw [hb] at h
    simp at h
  · rfl

private theorem head_win_eq_cap {D : Diagram} {n p w g : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hfit : g * p + 0 + (w + 1) ≤ n + 1)
    (ha : g * p + (w + 1) ≤ n + 1) :
    headWin hT p w g = (wholePhysicalCoframeCap (cellProfile D).2 hT).normalized.submatrix
      (strideWindow ha) (strideWindow ha) := by
  unfold headWin
  exact cellsWin_pos hT hfit

set_option maxHeartbeats 3200000 in
-- The two ambient reads, the mate boards and the pole allocation are assembled in one proof.
/-- **The head flags at a grid with a source bit one.**  This is the statement of the field
`CellsFrameNativeW.noBadOne`, with the hypothesis that some source bit is one.  At a grid free in
the four reads, if the coarse source bit of `C` or that of its half-turn is one, the closed words of
the mate's head window are the rows and columns of a native table.

Besides the data of a frame the input is `hχ`: the corner entry of the one table is the negative
reciprocal of an affine monic `h_w - α` with `α` in the lower field.  This is the pole location of
the connected full-span board in `rs:terminal-high-blocks`. -/
theorem bit_one_flags_of_pole {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (D : CellsFrameNativeCore2 η s t C H)
    (T : DoubleFreeNativeProbes η η.period η.width)
    (hχ : ∃ α : markedCapLowerField η.width,
      noTailTopEval η.width (Polynomial.X - Polynomial.C α) = D.pd.χ)
    (hwhole : cellSchur (η.compose C) = cellSchur H) :
    ∀ {n g : ℕ} (_hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (_hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
      FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      Xw C (g : ℤ) = 1 ∨ Xw (rotate C) (g : ℤ) = 1 → HeadFlagsAt H D.N g η.period.toNat := by
  classical
  intro n g hFT hHT hg1 hgC hfF hfFr hfH hfHr hX1
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hF := hη.1.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hFrT := rotate_top hF hFT
  have hHrT := rotate_top hH hHT
  have hfit := grid_fit hη.1 hC hFT g hgC
  have ha : g * η.period.toNat + (η.width + 1) ≤ n + 1 := by omega
  have h₀ : 0 + (η.width + 1) ≤ n + 1 := by
    have : 0 ≤ g * η.period.toNat := Nat.zero_le _
    omega
  -- the ambient reads of the source and of its half-turn
  obtain ⟨cF, cFr⟩ := compose_cut_w1 hη.1 hq hC
  obtain ⟨lF, rF'⟩ := freeAt_cuts hg1 hfF
  obtain ⟨lFr, rFr'⟩ := freeAt_cuts hg1 hfFr
  obtain ⟨f⟩ := original_double_free_ambient_read (w := η.width) hFT h₀ ha cF lF rF'
  obtain ⟨fr⟩ := original_double_free_ambient_read (w := η.width) hFrT h₀ ha cFr lFr rFr'
  -- the gauges of the four reads
  have hGF := (D.readF.gauge hFT).1
  have hGFr := (D.readFr.gauge hFrT).1
  have hGH := (D.readH.gauge hHT).1
  have hGHr := (D.readHr.gauge hHrT).1
  have hgF : (liveGauge η.width (noTailTopEval η.width) f.gauge :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.N.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) :=
    f.original_gauge.trans (h8_original_head_gauge ha _ D.N.gauge hGF).symm
  have hgFr : (liveGauge η.width (noTailTopEval η.width) fr.gauge :
      Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) =
      (capSeriesGauge η.width D.O.gauge :
        Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) :=
    fr.original_gauge.trans (h8_original_head_gauge ha _ D.O.gauge hGFr).symm
  obtain ⟨P, hbit⟩ := native_full_corner_of_root hη hph hq D T f.gauge fr.gauge hgF hgFr hχ
  -- the mate's head boards in the two gauges
  obtain ⟨A, hA, hAw⟩ := mate_head_board hH hg1 hp0 hHT hfit hfH f.gauge D.N.gauge hGH hgF
  obtain ⟨Am, hAm, -⟩ := mate_head_board hHr hg1 hp0 hHrT hfit hfHr fr.gauge D.O.gauge hGHr hgFr
  rw [head_win_eq_cap hHT hfit ha] at hA
  rw [head_win_eq_cap hHrT hfit ha] at hAm
  -- the source bits
  have hXY := source_bit_of_free hη hph hq hC hg1 hgC hF hfF
  have hηr : η.rotate.IsLegalNonempty := hη.rotate
  have hphr : η.rotate.IsPhases (η.widthZ - t) (η.widthZ - s) := hη.isPhases_rotate hph
  have hq' : 2 ≤ η.rotate.period := by rwa [MarkedInner.period_rotate]
  have hCr := isConnectedSkew_rotate hC
  have hcomp : η.rotate.compose (rotate C) = rotate (η.compose C) :=
    MarkedInner.rotate_compose hC.2.1 η
  have hgCr : g < span (rotate C) := by rw [span_rotate]; exact hgC
  have hfFr' : FreeAt (η.rotate.compose (rotate C)) η.rotate.period.toNat η.rotate.width g := by
    rw [hcomp, MarkedInner.period_rotate, MarkedInner.width_rotate]; exact hfFr
  have hFr' : IsConnectedSkew (η.rotate.compose (rotate C)) := by rw [hcomp]; exact hFr
  have hXYr := source_bit_of_free hηr hphr hq' hCr hg1 hgCr hFr' hfFr'
  obtain ⟨b, hb⟩ : ∃ b : Bool, Xw C (g : ℤ) = (b.toNat : ℤ) := by
    rcases Xw_bit hC (k := (g : ℤ)) (by positivity) (by exact_mod_cast hgC.le) with h0 | h1
    · exact ⟨false, by simpa using h0⟩
    · exact ⟨true, by simpa using h1⟩
  obtain ⟨br, hbr⟩ : ∃ br : Bool, Xw (rotate C) (g : ℤ) = (br.toNat : ℤ) := by
    rcases Xw_bit hCr (k := (g : ℤ)) (by positivity) (by exact_mod_cast hgCr.le) with h0 | h1
    · exact ⟨false, by simpa using h0⟩
    · exact ⟨true, by simpa using h1⟩
  -- the source flags are those of the native probes
  have hp1 : 0 < g * η.period.toNat := Nat.mul_pos (by omega) hp0
  have hFw : ∀ x : Fin (η.width + 1),
      (x ∈ Set.range f.head.board.rows ↔
        Xw (η.compose C) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Set.range f.head.board.cols ↔
        Yw (η.compose C) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) := fun x =>
    ⟨(f.flags x).1.symm.trans (proper_flags_words hF hp1 ha x).1,
      (f.flags x).2.symm.trans (proper_flags_words hF hp1 ha x).2⟩
  have hFrw : ∀ x : Fin (η.width + 1),
      (x ∈ Set.range fr.head.board.rows ↔
        Xw (rotate (η.compose C)) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Set.range fr.head.board.cols ↔
        Yw (rotate (η.compose C)) ((g * η.period.toNat + 0 + x.val : ℕ) : ℤ) = 1) := fun x =>
    ⟨(fr.flags x).1.symm.trans (proper_flags_words hFr hp1 ha x).1,
      (fr.flags x).2.symm.trans (proper_flags_words hFr hp1 ha x).2⟩
  have hFlags : f.head.SameFlags (T.lower b) := by
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · have h2 := (native_words_of_bit hη hph hq hC (g := g) hgC.le hXY rfl D.N D.tableZ D.tableO
        b hb x).1
      have h3 := (lower_flags_native hη hph hq D.N D.tableZ D.tableO T b x).1
      exact (hFw x).1.trans (h2.symm.trans h3.symm)
    · have h2 := (native_words_of_bit hη hph hq hC (g := g) hgC.le hXY rfl D.N D.tableZ D.tableO
        b hb x).2
      have h3 := (lower_flags_native hη hph hq D.N D.tableZ D.tableO T b x).2
      exact (hFw x).2.trans (h2.symm.trans h3.symm)
  have hFlagsR : fr.head.SameFlags (T.upper br) := by
    have hn := fun x : Fin (η.width + 1) => native_words_of_bit hηr hphr hq' hCr (g := g) hgCr.le
      hXYr (MarkedInner.width_rotate η) D.O D.tableZR D.tableOR br hbr x
    simp only [hcomp, MarkedInner.period_rotate] at hn
    refine ⟨Set.ext fun x => ?_, Set.ext fun x => ?_⟩
    · have h3 := (upper_flags_native hη hph hq D.O D.tableZR D.tableOR T br x).1
      exact (hFrw x).1.trans ((hn x).1.symm.trans h3.symm)
    · have h3 := (upper_flags_native hη hph hq D.O D.tableZR D.tableOR T br x).2
      exact (hFrw x).2.trans ((hn x).2.symm.trans h3.symm)
  -- the pole step
  have hres := double_free_full_span_at_window hF hH hwhole (by omega) ha hFT hFrT hHT hHrT f fr
    A Am hA hAm T.lower T.upper b br hFlags hFlagsR P (by
      rcases hX1 with h | h
      · exact Or.inl ((bit_eq_true_of hb h).trans hbit.symm)
      · exact Or.inr ((bit_eq_true_of hbr h).trans hbit.symm))
  have key : ∀ b' : Bool, A.SameFlags (T.lower b') → HeadFlagsAt H D.N g η.period.toNat := by
    intro b' hS
    have hw : ∀ i : Fin (η.width + 1),
        (i ∈ (if b' then D.N.one else D.N.zero).rows ↔
          Xw H ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) ∧
        (i ∈ (if b' then D.N.one else D.N.zero).cols ↔
          Yw H ((g * η.period.toNat + 0 + i.val : ℕ) : ℤ) = 1) := fun i =>
      ⟨((lower_flags_native hη hph hq D.N D.tableZ D.tableO T b' i).1.symm.trans
          (Set.ext_iff.mp hS.1 i).symm).trans (hAw i).1,
        ((lower_flags_native hη hph hq D.N D.tableZ D.tableO T b' i).2.symm.trans
          (Set.ext_iff.mp hS.2 i).symm).trans (hAw i).2⟩
    cases b'
    · exact Or.inl (by simpa using hw)
    · exact Or.inr (by simpa using hw)
  rcases hres with ⟨h1, -⟩ | ⟨h1, -⟩
  · exact key b h1
  · exact key br h1

/-- **`CellsFrameNativeW.noBadOne` with the one-bit hypothesis in either direction, from the pole
location of the one table.**  `bit_one_flags_of_pole` with the native probes chosen. -/
theorem bit_one_flags {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) (hw1 : 1 ≤ η.width) {C H : Diagram}
    (hC : IsConnectedSkew C) (hH : IsConnectedSkew H)
    (D : CellsFrameNativeCore2 η s t C H)
    (hχ : ∃ α : markedCapLowerField η.width,
      noTailTopEval η.width (Polynomial.X - Polynomial.C α) = D.pd.χ)
    (hwhole : cellSchur (η.compose C) = cellSchur H) :
    ∀ {n g : ℕ} (_hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (_hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ)), 1 ≤ g → g < span C →
      FreeAt (η.compose C) η.period.toNat η.width g →
      FreeAt (rotate (η.compose C)) η.period.toNat η.width g →
      FreeAt H η.period.toNat η.width g → FreeAt (rotate H) η.period.toNat η.width g →
      Xw C (g : ℤ) = 1 ∨ Xw (rotate C) (g : ℤ) = 1 → HeadFlagsAt H D.N g η.period.toNat := by
  obtain ⟨T⟩ := double_free_native_probes_of_legal_mark hη.1 hq
  exact bit_one_flags_of_pole hη hph hq hw1 hC hH D T hχ hwhole

end

end SkewRestorationBash
