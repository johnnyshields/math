/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.TerminalNativeIncidence
import SkewAreaInduction.SingleAnchorRestoration

/-!
# Native terminal edits and the matched spectrum

The actual compiled native choices are edits of the two proper terminal
boards. The same initial coframes are used in the measured product symbols
of all native charts, without identifying their later prefixes.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCofactorIndependence MvPolynomial
open scoped Matrix

noncomputable section

/-- A complete native terminal change, expressed on the original closed bands.
The anchor's true row is erased before taking the permitted row inclusion;
the column inclusion uses the original closed bands without alteration. -/
def TerminalClosedEdit (D E : Diagram) (a q w : ℤ) : Prop :=
  terminalClosedRows E q w ⊆ insert w ((terminalClosedRows D a w).erase w) ∧
    terminalClosedCols D a w ⊆ terminalClosedCols E q w

private theorem subset_insert_own_erase (S : Finset ℤ) (x : ℤ) :
    S ⊆ insert x (S.erase x) := by
  intro z hz
  by_cases he : z = x
  · exact Finset.mem_insert.mpr (Or.inl he)
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_erase.mpr ⟨he, hz⟩))

/-- Both actual ordinary choices are terminal edits of the true anchor
lists, also in the turned reading. The two outer diagrams may differ. -/
theorem terminal_ordinary_actual_closed_edits {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (ha : ω.case = .a) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {j : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ))
    (bit : Bool) (hX : Xw A j = if bit then 1 else 0) (hY : Yw A j = if bit then 1 else 0) :
    let a := (span B : ℤ) * ω.period
    let u := ((span A : ℤ) - j) * ω.period
    TerminalClosedEdit (ω.compose B) (ω.compose A) a (j * ω.period) ω.widthZ ∧
      TerminalClosedEdit (rotate (ω.compose B)) (rotate (ω.compose A)) a u ω.widthZ := by
  intro a u
  have hT := terminal_ordinary_proper_end_flags h ha hp hf hB
  have hN := terminal_ordinary_native_choice_flags h ha hp hf hA hj hjm bit hX hY
  unfold TerminalClosedEdit
  rw [hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2]
  cases bit
  · exact ⟨⟨(Finset.erase_subset _ _).trans (subset_insert_own_erase _ _), fun _ hm => hm⟩,
      ⟨(Finset.erase_subset _ _).trans (subset_insert_own_erase _ _), fun _ hm => hm⟩⟩
  · exact ⟨⟨subset_insert_own_erase _ _, Finset.erase_subset _ _⟩,
      ⟨subset_insert_own_erase _ _, Finset.erase_subset _ _⟩⟩

private theorem subset_insert_with_extra (S : Finset ℤ) (w x : ℤ) :
    insert x S ⊆ insert w (insert x (S.erase w)) := by
  intro z hz
  rcases Finset.mem_insert.mp hz with he | hz'
  · subst z
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  · by_cases he : z = w
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert_of_mem
        (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hz'⟩))

/-- Both actual mixed choices are terminal edits. The extra row in the
turned proper anchor is kept in the minor comparison, and is not confused
with the separate true terminal row. -/
theorem terminal_mixed_actual_closed_edits {ω : MarkedInner} (h : ω.IsLegalNonempty)
    (hd : ω.case = .d) {s t : ℤ} (hp : ω.IsPhases s t) (hf : 2 ≤ ω.period)
    {A B : Diagram} (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    {j : ℤ} (hj : 0 ≤ j) (hjm : j ≤ (span A : ℤ))
    (bit : Bool) (hX : Xw A j = if bit then 1 else 0) (hY : Yw A j = if bit then 1 else 0) :
    let a := (span B : ℤ) * ω.period
    let u := ((span A : ℤ) - j) * ω.period
    TerminalClosedEdit (ω.compose B) (ω.compose A) a (j * ω.period) ω.widthZ ∧
      TerminalClosedEdit (rotate (ω.compose B)) (rotate (ω.compose A)) a u ω.widthZ := by
  intro a u
  have hT := terminal_mixed_proper_end_flags h hd hp hf hB
  have hN := terminal_mixed_native_choice_flags h hd hp hf hA hj hjm bit hX hY
  unfold TerminalClosedEdit
  rw [hT.1, hT.2.1, hT.2.2.1, hT.2.2.2.1, hN.1, hN.2.1, hN.2.2.1, hN.2.2.2]
  refine ⟨⟨subset_insert_own_erase _ _, ?_⟩, ⟨?_, fun _ hm => hm⟩⟩
  · cases bit
    · exact Finset.subset_insert _ _
    · exact Finset.erase_subset _ _
  · cases bit
    · apply Finset.Subset.trans _ (subset_insert_with_extra _ _ _)
      intro z hz
      rcases Finset.mem_insert.mp hz with he | hm
      · exact Finset.mem_insert.mpr (Or.inl he)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_of_mem_erase hm))
    · exact (Finset.subset_insert _ _).trans (subset_insert_with_extra _ _ _)

private theorem empty_width_closed_edit {D E : Diagram} (hD : IsConnectedSkew D) {a q : ℤ}
    (ha : a = (span D : ℤ)) : TerminalClosedEdit D E a q 0 := by
  have hErase : (terminalClosedRows D a 0).erase 0 = ∅ := by
    ext x
    refine iff_of_false ?_ (Finset.notMem_empty _)
    intro hx
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hx
    change x ∈ (Finset.Icc (0 : ℤ) 0).filter
      (fun x => Xw D (a + x) = 1) at hm
    have he := Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1
    exact hne (by omega)
  have hCol : terminalClosedCols D a 0 = ∅ := by
    ext x
    simp only [terminalClosedCols, terminalWordFlags, Finset.mem_filter, Finset.mem_Icc,
      Finset.notMem_empty]
    constructor
    · rintro ⟨⟨hx, hx'⟩, he⟩
      have hz : x = 0 := by omega
      rw [hz, add_zero, ha, Yw_span (span_pos hD)] at he
      omega
    · exact False.elim
  unfold TerminalClosedEdit
  rw [hErase, hCol]
  refine ⟨?_, Finset.empty_subset _⟩
  intro x hx
  have he : 0 ≤ x ∧ x ≤ 0 := by
    exact Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have hz : x = 0 := by omega
  simp [hz]

/-- An EMPTY anchor has no proper terminal flags in either direction. The
only possible exterior flags are the actual relative zero seats, which are
kept for the scalar unit when the native outer bit is `11`. -/
theorem terminal_empty_actual_closed_edits {ω : MarkedInner} (h : ω.IsLegalEmpty)
    {A B : Diagram} (hB : IsConnectedSkew B) (j : ℤ) :
    let a := (span B : ℤ) * ω.period
    let u := ((span A : ℤ) - j) * ω.period
    TerminalClosedEdit (ω.compose B) (ω.compose A) a (j * ω.period) ω.widthZ ∧
      TerminalClosedEdit (rotate (ω.compose B)) (rotate (ω.compose A)) a u ω.widthZ := by
  intro a u
  have hF := h.1.isConnectedSkew_compose hB
  have hSpan : a = (span (ω.compose B) : ℤ) := by
    simp only [a, MarkedInner.span_compose_Z h.1 hB, h.width_zero, add_zero]
  rw [h.width_zero]
  exact ⟨empty_width_closed_edit hF hSpan,
    empty_width_closed_edit (isConnectedSkew_rotate hF) (by simpa only [span_rotate] using hSpan)⟩

private abbrev NativeAssemblyK (q w : ℕ) (hq : 0 < q) :=
  TerminalCoefficientField (terminalRawWindow q w hq)

private abbrev nativeAssemblyBeta (D : Diagram) : BetaDiagram ((cellProfile D).1 + 1) :=
  profileBetaDiagram (cellProfile D).2

/-- The initial Toeplitz factor of this actual reading, in the field that
omits the selected terminal variables. Later preceding coefficients are
not identified with another reading. -/
def terminalCellToeplitz (D : Diagram) (q w : ℕ) (hq : 0 < q) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq) :=
  Shields.toeplitzLower (terminalActualPreceding (nativeAssemblyBeta D) q w hq) (w + 1)

private theorem terminal_preceding_initial_eval (D : Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hwq : w < q) {k : ℕ} (hk : k < q) :
    terminalOriginalEval (terminalRawWindow q w hq)
        (C (terminalActualPreceding (nativeAssemblyBeta D) q w hq k)) =
      (cellPhysicalCoframe D).coeff k := by
  have he := terminal_actual_measured_coframe_eval (nativeAssemblyBeta D) q w hq hl hu
    (profileBetaDiagram_connected (cellProfile D).2) hwq (k := k) (by omega)
  have hn : ¬ (q ≤ k ∧ k - q < w + 1) := fun h => (not_le.mpr hk) h.1
  simp only [measuredTerminalCoframe, dite_eq_right hn] at he
  change terminalOriginalEval (terminalRawWindow q w hq)
      (C (terminalActualPreceding (nativeAssemblyBeta D) q w hq k)) =
    (cellPhysicalCoframe D).coeff k at he
  exact he

/-- The actual physical first-window equality transfers into the omitted
field. This compares exactly the Toeplitz factors needed by the selected
symbols, not the complete preceding polynomials. -/
theorem terminal_cell_toeplitz_eq_of_initial_coframes {D E : Diagram} {q w : ℕ} (hq : 0 < q)
    (hlD : HasPhysicalSquareCutBefore D q) (huD : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (hwq : w < q) (h : ∀ k ≤ w, (cellPhysicalCoframe D).coeff k =
      (cellPhysicalCoframe E).coeff k) :
    terminalCellToeplitz D q w hq = terminalCellToeplitz E q w hq := by
  ext i j : 1
  simp only [terminalCellToeplitz, Shields.toeplitzLower_apply]
  by_cases hij : j.val ≤ i.val
  · simp only [hij, ite_true]
    let k := i.val - j.val
    have hkw : k ≤ w := by have := i.isLt; dsimp only [k]; omega
    have hkq : k < q := hkw.trans_lt hwq
    apply ((terminalOriginalEval (terminalRawWindow q w hq)).comp
      (C : NativeAssemblyK q w hq →+*
        MvPolynomial (Fin (w + 1)) (NativeAssemblyK q w hq))).injective
    exact (terminal_preceding_initial_eval D q w hq hlD huD hwq hkq).trans
      ((h k hkw).trans (terminal_preceding_initial_eval E q w hq hlE huE hwq hkq).symm)
  · simp only [hij, ite_false]

private theorem native_width_lt_period_toNat {ω : MarkedInner} (h : ω.IsLegal) :
    ω.width < ω.period.toNat := by
  have he : (ω.width : ℤ) < (ω.period.toNat : ℤ) := by
    rw [Int.toNat_of_nonneg h.period_pos.le]
    exact h.2.2.1.2
  exact_mod_cast he

/-- All legal native compositions with this same marked inner give the
same initial selected Toeplitz factor, for arbitrary connected outers. -/
theorem terminal_native_first_toeplitz_eq {ω : MarkedInner} (h : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    {q : ℕ} (hq : 0 < q) (hwq : ω.width < q)
    (hlD : HasPhysicalSquareCutBefore (ω.compose D) q)
    (huD : HasPhysicalSquareCutBefore (ω.compose D) (q + ω.width + 1))
    (hlE : HasPhysicalSquareCutBefore (ω.compose E) q)
    (huE : HasPhysicalSquareCutBefore (ω.compose E) (q + ω.width + 1)) :
    terminalCellToeplitz (ω.compose D) q ω.width hq =
      terminalCellToeplitz (ω.compose E) q ω.width hq :=
  terminal_cell_toeplitz_eq_of_initial_coframes hq hlD huD hlE huE hwq
    (fun _ hk => marked_compose_first_coframe_window h hp hD hE
      (hk.trans_lt (native_width_lt_period_toNat h)))

/-- The same equality holds for the actual turned native coframes, with the
whole rotated mark rather than a forward cap substituted at that end. -/
theorem terminal_native_turned_toeplitz_eq {ω : MarkedInner} (h : ω.IsLegal)
    (hp : 2 ≤ ω.period) {D E : Diagram} (hD : IsConnectedSkew D) (hE : IsConnectedSkew E)
    {q : ℕ} (hq : 0 < q) (hwq : ω.width < q)
    (hlD : HasPhysicalSquareCutBefore (rotate (ω.compose D)) q)
    (huD : HasPhysicalSquareCutBefore (rotate (ω.compose D)) (q + ω.width + 1))
    (hlE : HasPhysicalSquareCutBefore (rotate (ω.compose E)) q)
    (huE : HasPhysicalSquareCutBefore (rotate (ω.compose E)) (q + ω.width + 1)) :
    terminalCellToeplitz (rotate (ω.compose D)) q ω.width hq =
      terminalCellToeplitz (rotate (ω.compose E)) q ω.width hq :=
  terminal_cell_toeplitz_eq_of_initial_coframes hq hlD huD hlE huE hwq
    (fun _ hk => marked_compose_last_coframe_window h hp hD hE
      (hk.trans_lt (native_width_lt_period_toNat h)))

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
private theorem weak_inverse_eq_when_flags_eq {ι K : Type*} [DecidableEq ι]
    [Field K] (H : Matrix ι ι K) {I C J L : Finset ι}
    (B : Matrix C I K) (D : Matrix L J K) (hI : I = J) (hC : C = L)
    (hB : H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B = (1 : Matrix I I K))
    (hD : D * H.submatrix (Subtype.val : J → ι) (Subtype.val : L → ι) = (1 : Matrix L L K)) :
    terminalWeakInverse I C B = terminalWeakInverse J L D := by
  subst J
  subst L
  have he : D = B := by
    calc
      D = D * (H.submatrix (Subtype.val : I → ι) (Subtype.val : C → ι) * B) := by
        rw [hB, Matrix.mul_one]
      _ = B := by rw [← Matrix.mul_assoc, hD, Matrix.one_mul]
  rw [he]

/-- Equal literal terminal flags of two native anchors determine their
complete selected weak inverses, independently of their earlier forests. -/
theorem terminal_anchor_inverse_eq_of_closed_flags {D E : Diagram}
    (hD : IsConnectedSkew D) (hE : IsConnectedSkew E) {q w : ℕ}
    (hq : 0 < q) (hwq : w < q) (hND : q + w = span D) (hNE : q + w = span E)
    (hlD : HasPhysicalSquareCutBefore D q) (huD : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (hRows : (terminalClosedRows D q w).erase w = (terminalClosedRows E q w).erase w)
    (hCols : terminalClosedCols D q w = terminalClosedCols E q w) :
    terminalActualInverse (nativeAssemblyBeta D) q w hq hlD huD =
      terminalActualInverse (nativeAssemblyBeta E) q w hq hlE huE := by
  obtain ⟨B, _, hB, _, hInvD⟩ :=
    terminal_actual_inverse_on_finset_flags (nativeAssemblyBeta D) q w hq hlD huD
      (profileBetaDiagram_connected (cellProfile D).2) hwq
  obtain ⟨A, _, _, hA, hInvE⟩ :=
    terminal_actual_inverse_on_finset_flags (nativeAssemblyBeta E) q w hq hlE huE
      (profileBetaDiagram_connected (cellProfile E).2) hwq
  obtain ⟨hID, hCD⟩ := terminal_native_anchor_flags_eq hD hq hND hlD huD
  obtain ⟨hIE, hCE⟩ := terminal_native_anchor_flags_eq hE hq hNE hlE huE
  rw [hInvD, hInvE]
  exact weak_inverse_eq_when_flags_eq (terminalWindowRawMatrix q w hq) B A
    (hID.trans ((congrArg (terminalFiniteFlags w) hRows).trans hIE.symm))
    (hCD.trans ((congrArg (terminalFiniteFlags w) hCols).trans hCE.symm))
    hB hA

/-- Apply the ordered/crossed affine comparison to the two literal actual
weak matrices. The affine constants may be different in the two cap orders.
The common terminal normal is monic by the actual anchor calculation, not
by an extra assumption on the packet. -/
theorem terminal_actual_measured_kernel_of_cap_order {D E : Diagram} (hD : IsConnectedSkew D)
    {q w : ℕ} (hq : 0 < q) (hwq : w < q) (hN : q + w = span D)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1)) :
    let H := terminalWindowRawMatrix q w hq
    let T := terminalActualInverse (nativeAssemblyBeta D) q w hq hl hu
    let A := terminalActualInverse (nativeAssemblyBeta E) q w hq hlE huE
    let r := terminalResidual H T (Fin.last w)
    ∀ (G U : (Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq))ˣ)
      (T' N N' : Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq))
      (u u' r' d₀ d₁ : Fin (w + 1) → NativeAssemblyK q w hq) (a : NativeAssemblyK q w hq),
      (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq)) =
        terminalCellToeplitz D q w hq →
      N = T + Matrix.vecMulVec u r → N' = T' + Matrix.vecMulVec u' r' →
      r' ᵥ* (↑U : Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq)) =
        r ᵥ* (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq)) →
      (let g := (↑G : Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq))
       let c := (↑U : Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq))
       let f := C a + terminalLinearForm (r ᵥ* g)
       (∀ i, f ∣ C (d₀ i) + terminalLinearForm ((c * (A - N) * g).row i)) ∨
        (∀ i, f ∣ C (d₁ i) +
          terminalLinearForm ((c * A * g + g * T' * c - g * N' * c - c * T * g).row i))) →
      ∀ v : Fin (w + 1) → NativeAssemblyK q w hq,
        r ⬝ᵥ v = 0 → A *ᵥ v = T *ᵥ v := by
  intro H T A r G U T' N N' u u' r' d₀ d₁ a hG hNative hNative' hRow hPacket
  have hb := profileBetaDiagram_connected (cellProfile D).2
  have hSpan : SkewCoframeRigidity.Coframe.span (nativeAssemblyBeta D) = q + w := by
    rw [profileBetaDiagram_span, hN]
    obtain ⟨v, hv⟩ := hD.exists_translate_cells
    exact ((congrArg span hv).trans (span_translate v)).symm
  have hone : (r ᵥ* (↑G : Matrix (Fin (w + 1)) (Fin (w + 1))
      (NativeAssemblyK q w hq))) (Fin.last w) = 1 := by
    rw [hG]
    exact (terminal_actual_anchor_affine_form (nativeAssemblyBeta D) q w hq hl hu
      hb hwq hSpan).2
  dsimp only at hPacket
  rcases hPacket with ho | hc
  · exact terminal_hyperplane_of_cap_order G U A T T' N N' u u' r r' d₀
      (Fin.last w) a hNative hNative' hRow hone (Or.inl ho)
  · exact terminal_hyperplane_of_cap_order G U A T T' N N' u u' r r' d₁
      (Fin.last w) a hNative hNative' hRow hone (Or.inr hc)

private theorem terminal_cell_coframe_below (D : Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1))
    {k : ℕ} (hk : k < q) :
    (terminalCellCoframe D q w hq hl hu).coeff k =
      C (terminalActualPreceding (nativeAssemblyBeta D) q w hq k) := by
  have he := terminal_actual_coframe_coeff_measured (nativeAssemblyBeta D) q w hq hl hu
    (k := k) (by omega)
  have hn : ¬ (q ≤ k ∧ k - q < w + 1) := fun h => (not_le.mpr hk) h.1
  simpa only [terminalCellCoframe, measuredTerminalCoframe, dite_eq_right hn] using he

/-- Below the selected window, the entire actual cap product is a constant
in the selected polynomial ring, given by its two actual preceding coframes. -/
theorem terminal_actual_product_below {D E : Diagram} {q w : ℕ} (hq : 0 < q)
    (hlD : HasPhysicalSquareCutBefore D q) (huD : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    {k : ℕ} (hk : k < q) :
    (terminalCellCoframe D q w hq hlD huD * terminalCellCoframe E q w hq hlE huE).coeff k =
      C (Shields.convCoeff (terminalActualPreceding (nativeAssemblyBeta D) q w hq)
        (terminalActualPreceding (nativeAssemblyBeta E) q w hq) k) := by
  rw [mul_comm, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Shields.convCoeff, map_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := (Finset.mem_range_succ_iff.mp hj).trans_lt hk
  have hj'' := (Nat.sub_le k j).trans_lt hk
  simp only [terminal_cell_coframe_below E q w hq hlE huE hj',
    terminal_cell_coframe_below D q w hq hlD huD hj'', map_mul, mul_comm]

section InitialPacket

open SkewCornerDescent.Matrix

private theorem terminal_constant_congruence {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q w : ℕ} (hq : 0 < q) (ht : c.top = terminalRawWindow q w hq (Fin.last w))
    (x y : c.RegularRing) (α β : NativeAssemblyK q w hq)
    (hx : c.regularEmbedding x = terminalOriginalEval (terminalRawWindow q w hq) (C α))
    (hy : c.regularEmbedding y = terminalOriginalEval (terminalRawWindow q w hq) (C β))
    (hmod : algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1) ∣
      x - y) : α = β := by
  let R := terminalRegularEval (terminalRawWindow q w hq) c (Fin.last w) ht
  let f : NativeAssemblyK q w hq →+* OtherField c.top := (c.regularResidue.comp R).comp C
  have he (a : NativeAssemblyK q w hq) :
      c.regularEmbedding (R (C a)) = terminalOriginalEval (terminalRawWindow q w hq) (C a) :=
    RingHom.congr_fun
      (terminal_regular_eval_original (terminalRawWindow q w hq) c (Fin.last w) ht) (C a)
  have hx' : x = R (C α) := c.regularEmbedding_injective (hx.trans (he α).symm)
  have hy' : y = R (C β) := c.regularEmbedding_injective (hy.trans (he β).symm)
  have hRes : c.regularResidue x = c.regularResidue y := by
    apply sub_eq_zero.mp
    obtain ⟨z, hz⟩ := hmod
    rw [← map_sub, hz, map_mul, c.regularResidue_polynomial,
      (c.residueMap_eq_zero_iff _).mpr dvd_rfl, zero_mul]
  apply f.injective
  change c.regularResidue (R (C α)) = c.regularResidue (R (C β))
  rwa [← hx', ← hy']

private theorem nativeInitialConv_comm {K : Type*} [CommRing K] (a b : ℕ → K) (n : ℕ) :
    Shields.convCoeff a b n = Shields.convCoeff b a n := by
  simp only [Shields.convCoeff]
  rw [← Finset.sum_range_reflect (fun k => b (n - k) * a k) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range_succ_iff.mp hj
  rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega, mul_comm]

/-- The specified mate's initial coframes are forced by the original cap
match through the first width. The two native products have the same
constant coefficient series in either order; no prior identification of
the mate's own initial gauges is required. -/
theorem terminal_mate_initial_coframes_of_cap_match {Y : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} (c : SelectedCoordinate Y hY)
    {q w : ℕ} (hq : 0 < q) (ht : (c.top : ℕ) = q + w)
    (ML MU SL SU : Polynomial c.RegularRing)
    (a b g v : ℕ → NativeAssemblyK q w hq) (hg : g 0 = 1) (hv : v 0 = 1)
    (hML : ∀ k ≤ w, c.regularEmbedding (ML.coeff k) =
      terminalOriginalEval (terminalRawWindow q w hq) (C (Shields.convCoeff a v k)))
    (hMU : ∀ k ≤ w, c.regularEmbedding (MU.coeff k) =
      terminalOriginalEval (terminalRawWindow q w hq) (C (Shields.convCoeff b g k)))
    (hSL : ∀ k ≤ w, c.regularEmbedding (SL.coeff k) =
      terminalOriginalEval (terminalRawWindow q w hq) (C (Shields.convCoeff g v k)))
    (hSU : ∀ k ≤ w, c.regularEmbedding (SU.coeff k) =
      terminalOriginalEval (terminalRawWindow q w hq) (C (Shields.convCoeff v g k)))
    (hMatch :
      let f := algebraMap CornerGluing.Lambda c.RegularRing (CornerGluing.cellSchur Y hY.1)
      ((∀ k ≤ w, f ∣ ML.coeff k - SL.coeff k) ∧
        (∀ k ≤ w, f ∣ MU.coeff k - SU.coeff k)) ∨
       ((∀ k ≤ w, f ∣ ML.coeff k - SU.coeff k) ∧
        (∀ k ≤ w, f ∣ MU.coeff k - SL.coeff k))) :
    ∀ k ≤ w, a k = g k ∧ b k = v k := by
  have htop : c.top = terminalRawWindow q w hq (Fin.last w) := by
    apply PNat.coe_injective
    rw [ht, terminalRawWindow_last]
  have hPair : ∀ k ≤ w, Shields.convCoeff a v k = Shields.convCoeff g v k ∧
      Shields.convCoeff b g k = Shields.convCoeff v g k := by
    intro k hk
    rcases hMatch with ho | hc
    · exact ⟨terminal_constant_congruence c hq htop _ _ _ _ (hML k hk) (hSL k hk) (ho.1 k hk),
        terminal_constant_congruence c hq htop _ _ _ _ (hMU k hk) (hSU k hk) (ho.2 k hk)⟩
    · refine ⟨?_, ?_⟩
      · exact (terminal_constant_congruence c hq htop _ _ _ _
          (hML k hk) (hSU k hk) (hc.1 k hk)).trans (nativeInitialConv_comm v g k)
      · exact (terminal_constant_congruence c hq htop _ _ _ _
          (hMU k hk) (hSL k hk) (hc.2 k hk)).trans (nativeInitialConv_comm g v k)
  have ha := cancel_terminal_product_modulo (0 : NativeAssemblyK q w hq) a g v hv w
    (fun k hk => zero_dvd_iff.mpr (sub_eq_zero.mpr (hPair k hk).1))
  have hb := cancel_terminal_product_modulo (0 : NativeAssemblyK q w hq) b v g hg w
    (fun k hk => zero_dvd_iff.mpr (sub_eq_zero.mpr (hPair k hk).2))
  intro k hk
  exact ⟨sub_eq_zero.mp (zero_dvd_iff.mp (ha k hk)), sub_eq_zero.mp (zero_dvd_iff.mp (hb k hk))⟩

/-- Two genuine anchors with the same selected connected prime have the
same monic affine normal in the selected field. This uses equality of the
actual top cofactors, which are derivatives of that same prime. -/
theorem terminal_same_prime_selected_affine {Y Z : CornerGluing.Diagram}
    {hY : CornerGluing.IsConnectedSkew Y} {hZ : CornerGluing.IsConnectedSkew Z}
    (c : SelectedCoordinate Y hY) (d : SelectedCoordinate Z hZ)
    {q w : ℕ} (hq : 0 < q) (hTop : c.top = d.top)
    (hPrime : CornerGluing.cellSchur Y hY.1 = CornerGluing.cellSchur Z hZ.1)
    (p p' : MvPolynomial (Fin (w + 1)) (NativeAssemblyK q w hq))
    (hp : originalMap (CornerGluing.cellSchur Y hY.1) =
      originalMap c.coefficient * terminalOriginalEval (terminalRawWindow q w hq) p)
    (hp' : originalMap (CornerGluing.cellSchur Z hZ.1) =
      originalMap d.coefficient * terminalOriginalEval (terminalRawWindow q w hq) p') :
    p = p' := by
  have hCoeff : c.coefficient = d.coefficient := by
    rw [← c.selected_prime_top_partial, ← d.selected_prime_top_partial, hTop, hPrime]
  apply terminal_same_normalized_anchor_affine (c := c) (hq := hq) p p' hp
  rw [hPrime, hCoeff]
  exact hp'

end InitialPacket

/-- The complete embedded weak inverse of the actual cell reading, in the
same omitted-letter field as its selected product coefficients. -/
def terminalCellInverse (D : Diagram) (q w : ℕ) (hq : 0 < q)
    (hl : HasPhysicalSquareCutBefore D q) (hu : HasPhysicalSquareCutBefore D (q + w + 1)) :
    Matrix (Fin (w + 1)) (Fin (w + 1)) (NativeAssemblyK q w hq) :=
  terminalActualInverse (nativeAssemblyBeta D) q w hq hl hu

/-- The complete selected row of an actual cap product, in cell coordinates.
This version permits different preceding forests and keeps the exact
physical Toeplitz multiplier of each factor. -/
theorem terminal_cell_product_affine_form {D E : Diagram} {q w : ℕ} (hq : 0 < q)
    (hlD : HasPhysicalSquareCutBefore D q) (huD : HasPhysicalSquareCutBefore D (q + w + 1))
    (hlE : HasPhysicalSquareCutBefore E q) (huE : HasPhysicalSquareCutBefore E (q + w + 1))
    (hwq : w < q) (i : Fin (w + 1)) :
    let G := terminalCellToeplitz D q w hq
    let U := terminalCellToeplitz E q w hq
    let P := terminalCellInverse D q w hq hlD huD
    let Q := terminalCellInverse E q w hq hlE huE
    ∃ d : NativeAssemblyK q w hq,
      (terminalCellCoframe D q w hq hlD huD * terminalCellCoframe E q w hq hlE huE).coeff
        (q + i.val) = C d + terminalLinearForm ((U * P * G + G * Q * U).row i) := by
  intro G U P Q
  let γ := terminalActualPreceding (nativeAssemblyBeta D) q w hq
  let η := terminalActualPreceding (nativeAssemblyBeta E) q w hq
  let a := terminalRawBase q w hq
  let d := Shields.convCoeff γ η (q + i.val) +
    ((U * P) *ᵥ terminalIncomingBase q w a γ) i +
    ((G * Q) *ᵥ terminalIncomingBase q w a η) i
  exact ⟨d, terminal_actual_product_affine_form (nativeAssemblyBeta D) q w hq hlD huD
    (nativeAssemblyBeta E) hlE huE hwq i⟩

/-- Subtracting two complete product coefficients subtracts their whole
selected rows, with the appropriate intercept in each cap match. -/
theorem terminal_affine_product_difference {ι K : Type*} [Fintype ι] [Field K]
    (r s : ι → K) (a b : K) :
    (C a + terminalLinearForm r) - (C b + terminalLinearForm s) =
      C (a - b) + terminalLinearForm (r - s) := by
  have h : terminalLinearForm (r - s) = terminalLinearForm r - terminalLinearForm s := by
    simp only [terminalLinearForm, Pi.sub_apply, map_sub, sub_mul, Finset.sum_sub_distrib]
  rw [h, map_sub]
  abel

private theorem terminal_affine_matrix_difference {ι K : Type*} [Fintype ι] [Field K]
    (P Q R : Matrix ι ι K) (h : P - Q = R) (a b : K) (i : ι) :
    (C a + terminalLinearForm (P.row i)) - (C b + terminalLinearForm (Q.row i)) =
      C (a - b) + terminalLinearForm (R.row i) := by
  rw [terminal_affine_product_difference]
  have hrow : P.row i - Q.row i = R.row i := by
    change (P - Q).row i = R.row i
    rw [h]
  rw [hrow]

attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid in
/-- The explicit ordered and crossed rows of the actual product difference.
This is the subtraction used after the actual low packet has identified
the four initial factors, and before any reduction at the anchor prime. -/
theorem terminal_matched_cap_difference_rows {ι K : Type*} [Fintype ι] [Field K]
    (G U A T T' N N' : Matrix ι ι K)
    (mate lower upper : ι → MvPolynomial ι K)
    (a b c : ι → K)
    (hMate : ∀ i, mate i = C (a i) + terminalLinearForm ((U * A * G + G * T' * U).row i))
    (hLower : ∀ i, lower i = C (b i) + terminalLinearForm ((U * N * G + G * T' * U).row i))
    (hUpper : ∀ i, upper i = C (c i) + terminalLinearForm ((G * N' * U + U * T * G).row i)) :
    (∀ i, mate i - lower i = C (a i - b i) + terminalLinearForm ((U * (A - N) * G).row i)) ∧
      ∀ i, mate i - upper i = C (a i - c i) +
        terminalLinearForm ((U * A * G + G * T' * U - G * N' * U - U * T * G).row i) := by
  let M : Matrix ι ι K := U * A * G + G * T' * U
  let L : Matrix ι ι K := U * N * G + G * T' * U
  let R : Matrix ι ι K := G * N' * U + U * T * G
  let X : Matrix ι ι K := U * (A - N) * G
  let Y : Matrix ι ι K := U * A * G + G * T' * U - G * N' * U - U * T * G
  have ho : M - L = X := by
    dsimp only [M, L, X]
    rw [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hc : M - R = Y := by dsimp only [M, R, Y]; abel
  constructor
  · intro i
    have hm : mate i = (C (a i) : MvPolynomial ι K) + terminalLinearForm (M.row i) := hMate i
    have hl : lower i = (C (b i) : MvPolynomial ι K) + terminalLinearForm (L.row i) := hLower i
    change mate i - lower i = C (a i - b i) + terminalLinearForm (X.row i)
    rw [hm, hl]
    exact terminal_affine_matrix_difference M L X ho (a i) (b i) i
  · intro i
    have hm : mate i = (C (a i) : MvPolynomial ι K) + terminalLinearForm (M.row i) := hMate i
    have hu : upper i = (C (c i) : MvPolynomial ι K) + terminalLinearForm (R.row i) := hUpper i
    change mate i - upper i = C (a i - c i) + terminalLinearForm (Y.row i)
    rw [hm, hu]
    exact terminal_affine_matrix_difference M R Y hc (a i) (c i) i

/-- Between two actual singleton pins the coarse native bit is either `00`
or `11`; it is not a choice of a substitute outer word. -/
theorem terminal_native_bit_of_pin_pair {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℤ} (hj : 0 < j) (hjN : j < (span D : ℤ))
    (h₀ : hwd D (j - 1) = 1) (h₁ : hwd D j = 1) :
    ∃ b : Bool, Xw D j = (if b then 1 else 0) ∧ Yw D j = (if b then 1 else 0) := by
  have h := hwd_succ D (k := j - 1) (by omega)
  rw [sub_add_cancel, h₀, h₁] at h
  rcases Xw_bit hD hj.le hjN.le with he | he
  · exact ⟨false, he, by change Yw D j = 0; omega⟩
  · exact ⟨true, he, by change Yw D j = 1; omega⟩

private theorem terminal_coarse_clear_pin {D : Diagram} (hD : IsConnectedSkew D)
    {j : ℤ} (hj : 0 ≤ j) (hjN : j < (span D : ℤ))
    (hclear : ∀ x ∈ SkewRibbonPeriod.interior D, content x ≠ minContent D + j) :
    hwd D j = 1 := by
  have hSpan := span_eq_of_isConnectedSkew hD
  have hc : minContent D + j ∈ contents D :=
    (isConnectedSkew_iff_diagonal.mp hD).mem_contents_iff.mpr ⟨by omega, by omega⟩
  rw [hwd_eq_height hD hj hjN]
  have hpos : 1 ≤ height D (minContent D + j) := by
    have he := diagLo_le_diagHi hc
    unfold height
    omega
  by_contra! hn
  obtain ⟨x, hx, he⟩ :=
    SkewRibbonPeriod.exists_interior_of_height hD.1 hc (by omega)
  exact hclear x hx he

/-- At the two true terminal-spectrum grids of a source with long margins,
the complete native choices are selected by actual equal bits. The two
bits may differ and are read at the two distinct coarse positions. -/
theorem terminal_native_bits_of_clear_margins {D : Diagram} (hD : IsConnectedSkew D)
    {t : ℤ} (ht : 0 < t) (htN : t < (span D : ℤ))
    (hL : minContent D + t < minContent (SkewRibbonPeriod.interior D))
    (hU : maxContent (SkewRibbonPeriod.interior D) < minContent D + ((span D : ℤ) - 1 - t)) :
    let u := (span D : ℤ) - t
    (∃ b : Bool, Xw D t = (if b then 1 else 0) ∧ Yw D t = (if b then 1 else 0)) ∧
      (∃ b : Bool, Xw D u = (if b then 1 else 0) ∧ Yw D u = (if b then 1 else 0)) := by
  intro u
  have hu : 0 < u := by dsimp only [u]; omega
  have huN : u < (span D : ℤ) := by dsimp only [u]; omega
  have lower (j : ℤ) (hj : 0 ≤ j) (hj' : j ≤ t) : hwd D j = 1 := by
    apply terminal_coarse_clear_pin hD hj (by omega)
    intro x hx he
    have hx' := minContent_le (content_mem_contents hx)
    omega
  have upper (j : ℤ) (hj : 0 ≤ j) (hjN : j < (span D : ℤ)) (hj' : u - 1 ≤ j) :
      hwd D j = 1 := by
    apply terminal_coarse_clear_pin hD hj hjN
    intro x hx he
    have hx' := le_maxContent (content_mem_contents hx)
    dsimp only [u] at hj'
    omega
  exact ⟨terminal_native_bit_of_pin_pair hD ht htN
      (lower (t - 1) (by omega) (by omega)) (lower t ht.le le_rfl),
    terminal_native_bit_of_pin_pair hD hu huN
      (upper (u - 1) (by omega) (by omega) le_rfl) (upper u hu.le huN (by omega))⟩

end

end SkewRestorationBash
