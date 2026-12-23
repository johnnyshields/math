/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeSpectrum
import SkewRestorationBash.InclusiveCapProduct

/-!
# From literal terminal flags to the measured weak boards

At positive absolute origin the proper column flags retain the relative zero
seat. The proper row flags omit exactly the true top if it falls inside the
closed window. The two actual cuts identify these flag sets with the indices
of the field-valued terminal inverse (`a20local:terminal-spectrum`).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCofactorIndependence
open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast rowPos_lt_span)
open scoped Matrix BigOperators

noncomputable section

private abbrev nativeTerminalBeta (D : Diagram) : BetaDiagram ((cellProfile D).1 + 1) :=
  profileBetaDiagram (cellProfile D).2

private theorem nativeTerminalBeta_span {D : Diagram} (hD : IsConnectedSkew D) :
    SkewCoframeRigidity.Coframe.span (nativeTerminalBeta D) = span D := by
  rw [profileBetaDiagram_span]
  obtain ⟨v, hv⟩ := hD.exists_translate_cells
  exact (span_translate (D := (cellProfile D).2.cells) v).symm.trans (congrArg span hv).symm

private theorem nativeTerminalBeta_row {D : Diagram} (j : Fin (cellProfile D).1) :
    (rowPos (nativeTerminalBeta D) j : ℤ) = (cellProfile D).2.xi j.succ := by
  have he := rowPos_cast (nativeTerminalBeta D) j
  change (rowPos (nativeTerminalBeta D) j : ℤ) =
    (cellProfile D).2.xi j.succ - (cellProfile D).2.zeta (Fin.last _) at he
  simpa only [Profile.zeta_last, sub_zero] using he

private theorem native_proper_row_of_word {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ}
    (hk : k < span D) :
    (∃ j : Fin (cellProfile D).1, rowPos (nativeTerminalBeta D) j = k) ↔ Xw D k = 1 := by
  have hWord := (native_beta_words hD (k := (k : ℤ)) (by omega) (by omega)).1
  change ((k : ℤ) ∈ Finset.univ.image (cellProfile D).2.xi ↔ Xw D k = 1) at hWord
  rw [← hWord]
  constructor
  · rintro ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨j.succ, Finset.mem_univ _, by rw [← nativeTerminalBeta_row j, hj]⟩
  · intro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    cases j using Fin.cases with
    | zero => rw [SkewRibbonPeriod.xi_zero_eq_span hD] at hj; omega
    | succ j => exact ⟨j, by rw [← nativeTerminalBeta_row j] at hj; exact_mod_cast hj⟩

/-- Transfer a complete relative integer list to the typed finite window
without deleting its endpoint contacts. -/
def terminalFiniteFlags (w : ℕ) (F : Finset ℤ) : Finset (Fin (w + 1)) :=
  Finset.univ.filter fun x => (x.val : ℤ) ∈ F

private theorem mem_terminal_closed_rows (D : Diagram) {q w : ℕ} (x : Fin (w + 1)) :
    (x.val : ℤ) ∈ terminalClosedRows D q w ↔ Xw D (q + x.val : ℕ) = 1 := by
  simp only [terminalClosedRows, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc, Nat.cast_add]
  have h : 0 ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ w := by have := x.isLt; omega
  exact and_iff_right h

private theorem mem_terminal_closed_cols (D : Diagram) {q w : ℕ} (x : Fin (w + 1)) :
    (x.val : ℤ) ∈ terminalClosedCols D q w ↔ Yw D (q + x.val : ℕ) = 1 := by
  simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc, Nat.cast_add]
  have h : 0 ≤ (x.val : ℤ) ∧ (x.val : ℤ) ≤ w := by have := x.isLt; omega
  exact and_iff_right h

private theorem terminal_native_actual_row_mem {D : Diagram} (hD : IsConnectedSkew D)
    {q w : ℕ} (hl : HasPhysicalSquareCutBefore D q)
    (hu : HasPhysicalSquareCutBefore D (q + w + 1)) (x : Fin (w + 1)) :
    x ∈ Finset.univ.map (terminalActualRows (nativeTerminalBeta D) q w hl hu) ↔
      (x.val : ℤ) ∈ terminalClosedRows D q w ∧ q + x.val < span D := by
  rw [mem_terminal_closed_rows, Finset.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    have hL : q ≤ rowPos (nativeTerminalBeta D) i.val.val := (terminal_seat_bounds hl hu i).1
    have he := congrArg Fin.val hi
    change rowPos (nativeTerminalBeta D) i.val.val - q = x.val at he
    have he' : rowPos (nativeTerminalBeta D) i.val.val = q + x.val := by omega
    have hN := rowPos_lt_span (nativeTerminalBeta D) i.val.val
    rw [nativeTerminalBeta_span hD, he'] at hN
    exact ⟨(native_proper_row_of_word hD hN).mp ⟨i.val.val, he'⟩, hN⟩
  · rintro ⟨hx, hN⟩
    obtain ⟨i, hi⟩ := (native_proper_row_of_word hD hN).mpr hx
    have hlt : rowPos (nativeTerminalBeta D) i < q + w + 1 := by have := x.isLt; omega
    have hge : q ≤ rowPos (nativeTerminalBeta D) i := by omega
    let j : TerminalLocalSeat (nativeTerminalBeta D) q w := ⟨⟨i, hlt⟩, not_lt_of_ge hge⟩
    refine ⟨j, Finset.mem_univ _, Fin.ext ?_⟩
    change rowPos (nativeTerminalBeta D) i - q = x.val
    omega

private theorem terminal_native_actual_col_mem {D : Diagram} (hD : IsConnectedSkew D)
    {q w : ℕ} (hq : 0 < q) (hN : q + w ≤ span D) (hl : HasPhysicalSquareCutBefore D q)
    (hu : HasPhysicalSquareCutBefore D (q + w + 1)) (x : Fin (w + 1)) :
    x ∈ Finset.univ.map (terminalActualCols (nativeTerminalBeta D) q w hl hu) ↔
      (x.val : ℤ) ∈ terminalClosedCols D q w := by
  rw [mem_terminal_closed_cols, Finset.mem_map]
  have hq' : 0 < q + x.val := by omega
  have hN' : q + x.val ≤ span D := by have := x.isLt; omega
  have hWord : (∃ j : Fin (cellProfile D).1, colPos (nativeTerminalBeta D) j = q + x.val) ↔
      Yw D (q + x.val : ℕ) = 1 :=
    proper_column_exists_iff_closed_word hD (n := q + x.val) hq' hN'
  constructor
  · rintro ⟨i, _, hi⟩
    have hL : q ≤ colPos (nativeTerminalBeta D) i.val.val := (terminal_seat_bounds hl hu i).2.2.1
    have he := congrArg Fin.val hi
    change colPos (nativeTerminalBeta D) i.val.val - q = x.val at he
    exact hWord.mp ⟨i.val.val, by omega⟩
  · intro hx
    obtain ⟨i, hi⟩ := hWord.mpr hx
    change colPos (nativeTerminalBeta D) i = q + x.val at hi
    have hlt : colPos (nativeTerminalBeta D) i < q + w + 1 := by
      rw [hi]; have := x.isLt; omega
    have hge : q ≤ colPos (nativeTerminalBeta D) i := by rw [hi]; omega
    have hrlt := (hu i).mpr hlt
    have hrge := (row_col_from_cut_iff hl i).mpr hge
    let j : TerminalLocalSeat (nativeTerminalBeta D) q w := ⟨⟨i, hrlt⟩, not_lt_of_ge hrge⟩
    refine ⟨j, Finset.mem_univ _, Fin.ext ?_⟩
    change colPos (nativeTerminalBeta D) i - q = x.val
    rw [hi]
    omega

/-- At the true anchor end exactly the terminal row is omitted. Every
closed column at a positive absolute origin stays an actual weak column. -/
theorem terminal_native_anchor_flags_eq {D : Diagram} (hD : IsConnectedSkew D)
    {q w : ℕ} (hq : 0 < q) (hN : q + w = span D) (hl : HasPhysicalSquareCutBefore D q)
    (hu : HasPhysicalSquareCutBefore D (q + w + 1)) :
    Finset.univ.map (terminalActualRows (nativeTerminalBeta D) q w hl hu) =
      terminalFiniteFlags w ((terminalClosedRows D q w).erase w) ∧
    Finset.univ.map (terminalActualCols (nativeTerminalBeta D) q w hl hu) =
      terminalFiniteFlags w (terminalClosedCols D q w) := by
  constructor
  · ext x
    rw [terminal_native_actual_row_mem hD hl hu]
    simp only [terminalFiniteFlags, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    have he : q + x.val < span D ↔ (x.val : ℤ) ≠ (w : ℤ) := by
      rw [← hN]; have := x.isLt; omega
    rw [he, and_comm]
  · ext x
    rw [terminal_native_actual_col_mem hD hq hN.le hl hu]
    simp [terminalFiniteFlags]

/-- At an exterior grid the whole band is a proper beta window and neither
closed list loses a flag. -/
theorem terminal_native_exterior_flags_eq {D : Diagram} (hD : IsConnectedSkew D)
    {q w : ℕ} (hq : 0 < q) (hN : q + w < span D) (hl : HasPhysicalSquareCutBefore D q)
    (hu : HasPhysicalSquareCutBefore D (q + w + 1)) :
    Finset.univ.map (terminalActualRows (nativeTerminalBeta D) q w hl hu) =
      terminalFiniteFlags w (terminalClosedRows D q w) ∧
    Finset.univ.map (terminalActualCols (nativeTerminalBeta D) q w hl hu) =
      terminalFiniteFlags w (terminalClosedCols D q w) := by
  constructor
  · ext x
    rw [terminal_native_actual_row_mem hD hl hu]
    have he : q + x.val < span D := by have := x.isLt; omega
    simp [terminalFiniteFlags, he]
  · ext x
    rw [terminal_native_actual_col_mem hD hq hN.le hl hu]
    simp [terminalFiniteFlags]

private abbrev TerminalNativeK (q w : ℕ) (hq : 0 < q) :=
  TerminalCoefficientField (terminalRawWindow q w hq)

private theorem terminalFiniteFlags_mono (w : ℕ) {F G : Finset ℤ} (h : F ⊆ G) :
    terminalFiniteFlags w F ⊆ terminalFiniteFlags w G := by
  intro x hx
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h (Finset.mem_filter.mp hx).2⟩

private theorem terminalFiniteFlags_insert_last (w : ℕ) (F : Finset ℤ) :
    terminalFiniteFlags w (insert (w : ℤ) F) =
      insert (Fin.last w) (terminalFiniteFlags w F) := by
  ext x
  have he : (x.val : ℤ) = (w : ℤ) ↔ x = Fin.last w := by
    constructor
    · intro hx
      apply Fin.ext
      change x.val = w
      exact_mod_cast hx
    · intro hx
      subst x
      rfl
  simp only [terminalFiniteFlags, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, he]

/-- The closed flag inclusion of an actual native edit produces the complete
rank-one inverse correction over the same selected coefficient field as the
measured cap products. The actual inverse laws are supplied by the cuts. -/
theorem terminal_native_rank_one_of_actual_edit {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {q w : ℕ} (hq : 0 < q)
    (hwq : w < q) (hDspan : q + w = span D) (hEspan : q + w < span E)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (hRows : terminalClosedRows E q w ⊆ insert (w : ℤ) ((terminalClosedRows D q w).erase w))
    (hCols : terminalClosedCols D q w ⊆ terminalClosedCols E q w) :
    let H := terminalWindowRawMatrix q w hq
    let P := terminalActualInverse (nativeTerminalBeta D) q w hq hl hu
    let Q := terminalActualInverse (nativeTerminalBeta E) q w hq hlE huE
    Q = P + Matrix.vecMulVec (Q.col (Fin.last w)) (terminalResidual H P (Fin.last w)) := by
  intro H P Q
  have hbD := profileBetaDiagram_connected (cellProfile D).2
  have hbE := profileBetaDiagram_connected (cellProfile E).2
  obtain ⟨B, _, hOld, _, hP⟩ :=
    terminal_actual_inverse_on_finset_flags (nativeTerminalBeta D) q w hq hl hu hbD hwq
  obtain ⟨B', _, _, hNew, hQ⟩ :=
    terminal_actual_inverse_on_finset_flags (nativeTerminalBeta E) q w hq hlE huE hbE hwq
  obtain ⟨hrD, hcD⟩ := terminal_native_anchor_flags_eq hD hq hDspan hl hu
  obtain ⟨hrE, hcE⟩ := terminal_native_exterior_flags_eq hE hq hEspan hlE huE
  have hr := terminalFiniteFlags_mono w hRows
  rw [terminalFiniteFlags_insert_last, ← hrD, ← hrE] at hr
  have hc := terminalFiniteFlags_mono w hCols
  rw [← hcD, ← hcE] at hc
  dsimp only [P, Q]
  rw [hP, hQ]
  exact terminal_native_rank_one_of_flag_edit H B B' (Fin.last w) hr hc hOld hNew

/-- Equality on the true measured terminal hyperplane gives the complete
rank-one identity and the exact finite-spectrum alternatives for the two
actual weak boards. The ordered/crossed cap consumer supplies this kernel
equality; the square inverse laws and the absent top row are proved here. -/
theorem terminal_actual_spectrum_of_measured_kernel {D E : Diagram}
    (hD : IsConnectedSkew D) {q w : ℕ} (hq : 0 < q) (hwq : w < q) (hDspan : q + w = span D)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (hKernel :
      let H := terminalWindowRawMatrix q w hq
      let P := terminalActualInverse (nativeTerminalBeta D) q w hq hl hu
      let Q := terminalActualInverse (nativeTerminalBeta E) q w hq hlE huE
      ∀ v : Fin (w + 1) → TerminalNativeK q w hq,
        terminalResidual H P (Fin.last w) ⬝ᵥ v = 0 → Q *ᵥ v = P *ᵥ v) :
    let H := terminalWindowRawMatrix q w hq
    let P := terminalActualInverse (nativeTerminalBeta D) q w hq hl hu
    let Q := terminalActualInverse (nativeTerminalBeta E) q w hq hlE huE
    let I := Finset.univ.map (terminalActualRows (nativeTerminalBeta D) q w hl hu)
    let C := Finset.univ.map (terminalActualCols (nativeTerminalBeta D) q w hl hu)
    let J := Finset.univ.map (terminalActualRows (nativeTerminalBeta E) q w hlE huE)
    let L := Finset.univ.map (terminalActualCols (nativeTerminalBeta E) q w hlE huE)
    Q = P + Matrix.vecMulVec (Q.col (Fin.last w)) (terminalResidual H P (Fin.last w)) ∧
      ((J = I ∧ L = C) ∨
        (∃ i ∈ I, J = insert (Fin.last w) (I.erase i) ∧ L = C) ∨
        ∃ c ∉ C, J = insert (Fin.last w) I ∧ L = insert c C) := by
  intro H P Q I C J L
  have hbD := profileBetaDiagram_connected (cellProfile D).2
  have hbE := profileBetaDiagram_connected (cellProfile E).2
  obtain ⟨B, hcard, hOld, hOld', hP⟩ :=
    terminal_actual_inverse_on_finset_flags (nativeTerminalBeta D) q w hq hl hu hbD hwq
  obtain ⟨B', hcard', hNew, hNew', hQ⟩ :=
    terminal_actual_inverse_on_finset_flags (nativeTerminalBeta E) q w hq hlE huE hbE hwq
  have hAbsent : Fin.last w ∉ I := by
    have hRows := (terminal_native_anchor_flags_eq hD hq hDspan hl hu).1
    change Fin.last w ∉ Finset.univ.map (terminalActualRows (nativeTerminalBeta D) q w hl hu)
    rw [hRows]
    simp [terminalFiniteFlags]
  dsimp only at hKernel
  rw [hP, hQ] at hKernel
  have hInc := terminal_incidence_of_hyperplane H I C J L B B' hAbsent hcard hcard'
    hOld hOld' hNew hNew' hKernel
  refine ⟨?_, hInc⟩
  have hRows : J ⊆ insert (Fin.last w) I := by
    rcases hInc with ⟨he, _⟩ | ⟨i, _, he, _⟩ | ⟨_, _, he, _⟩
    · rw [he]; exact Finset.subset_insert _ _
    · rw [he]
      intro x hx
      rcases Finset.mem_insert.mp hx with e | hm
      · exact Finset.mem_insert.mpr (Or.inl e)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase hm))
    · simpa only [he] using
        (show insert (Fin.last w) I ⊆ insert (Fin.last w) I from fun _ hm => hm)
  have hCols : C ⊆ L := by
    rcases hInc with ⟨_, he⟩ | ⟨_, _, _, he⟩ | ⟨c, _, _, he⟩
    · simpa only [he] using (show C ⊆ C from fun _ hm => hm)
    · simpa only [he] using (show C ⊆ C from fun _ hm => hm)
    · rw [he]; exact Finset.subset_insert _ _
  dsimp only [P, Q]
  rw [hP, hQ]
  exact terminal_native_rank_one_of_flag_edit H B B' (Fin.last w) hRows hCols hOld hNew'

end

end SkewRestorationBash
