/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/LargeIntervalGrid.lean (component_flags_iff, interval_of_component_flags; private there)
import SkewRestorationTensor.CellWideGapFirst

/-!
# The cell components of a chart source are literal copies

Formalizes the equal-cell step of `lem:cell` (`shields-2026-skew-restoration-tensor.tex`,
`sec:transfer`): "On the source it is `U_E U_{E*}` to that order".

Every occurrence of a cell prime in the proper flags of a chart source is a literal component of
the source (`occurrence_component`), a composition of the marked inner with a one-diagonal outer
(`cell_component_compose`), hence a translate of every other occurrence
(`source_occurrence_words`).  Their window flags agree, the boards of two occurrences are padded
inverses of the same selection, and so they are equal (`source_children_eq`).  At an interior
source border the incident product is then the paired product of one cell board
(`interior_source_product`).

Sorry-free.
-/

namespace SkewRestorationTensor.CellWideGap

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries Matrix NeutralContinuation SkewRestorationTensor.CellAdmission

private theorem component_flags_iff' {n a b : ℕ} (P : Profile n)
    (ha : 0 < a) (hab : a < b) (hb : b < Prof.span P) :
    PositiveInterval P.cells a b ↔ IsPosComp (profRows P, profCols P) a b := by
  have cut (k : ℕ) : hAt (profRows P, profCols P) (k + 1) = 0 ↔
      ((Finset.univ.image (Prof.properRow P)).filter
        (fun i : Fin (Prof.span P + 1) => i.val ≤ k)).card =
      ((Finset.univ.image (Prof.properCol P)).filter
        (fun i : Fin (Prof.span P + 1) => i.val ≤ k)).card := by
    rw [hAt_profile]
    simp only [Nat.lt_succ_iff]
    omega
  have hp := proper_positive_interval_iff P ha hab hb
  dsimp only at hp
  rw [hp]
  have left : a - 1 + 1 = a := by omega
  simp only [← cut, left]
  constructor
  · rintro ⟨hl, hr, hi⟩
    exact ⟨hab, hl, fun j hj hj' =>
      lt_of_le_of_ne (hAt_profile_nonneg P _) (Ne.symm (hi j hj hj')), hr⟩
  · rintro ⟨_, hl, hi, hr⟩
    exact ⟨hl, hr, fun j hj hj' => ne_of_gt (hi j hj hj')⟩

section Occurrence

variable {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)

/-- **An occurrence of a prime in the proper flags is a literal component of the diagram.** -/
theorem occurrence_component {k : ℕ} (hk : k < O.r) :
    ∃ B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells),
      componentStart P.cells B = O.a (k + 1) ∧ span B = s := by
  have hc := O.flags.comp k hk
  have ha : 0 < O.a (k + 1) := cols_pos P (O.flags.a_mem hk).1
  have hb : O.e k < Prof.span P := rows_lt_span P (O.flags.e_mem hk).1
  have hI : PositiveInterval P.cells (O.a (k + 1)) (O.e k) :=
    (component_flags_iff' P ha hc.1 hb).mpr hc
  obtain ⟨C, ⟨hC, hs1, hs2⟩, -⟩ := (positive_interval_iff_component P.isConnectedSkew_cells).mp hI
  exact ⟨C, hC, hs1, by have := O.e_eq k hk; omega⟩

/-- A flag position of the proper square is a selected row exactly where the word `X` is one. -/
theorem mem_profRows_iff_word {x : ℕ} (hx : x < Prof.span P) :
    x ∈ profRows P ↔ wordX P.cells x = 1 := by
  rw [← mem_posSet_properRow]
  have hx' : x < Prof.span P + 1 := by omega
  have h := SkewRestorationClock.Domino.mem_properRow_iff P ⟨x, hx'⟩
  unfold posSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hm⟩
    exact (h.mp hm).1
  · intro hw
    refine ⟨hx', h.mpr ⟨hw, ?_⟩⟩
    intro hl
    have := congrArg Fin.val hl
    simp only [Fin.val_last] at this
    omega

/-- A positive flag position is a selected column exactly where the word `Y` is one. -/
theorem mem_profCols_iff_word {x : ℕ} (hx0 : 0 < x) (hx : x ≤ Prof.span P) :
    x ∈ profCols P ↔ wordY P.cells x = 1 := by
  rw [← mem_posSet_properCol]
  have hx' : x < Prof.span P + 1 := by omega
  have h := SkewRestorationClock.Domino.mem_properCol_iff P ⟨x, hx'⟩
  unfold posSet
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, hm⟩
    exact (h.mp hm).1
  · intro hw
    refine ⟨hx', h.mpr ⟨hw, ?_⟩⟩
    intro hl
    have := congrArg Fin.val hl
    simp only [Fin.val_zero] at this
    omega

/-- The selected columns of an occurrence window, read from the word `Y`. -/
theorem col_window_iff {k : ℕ} (hk : k < O.r) {x : ℕ} (hx : x ≤ s) :
    (x ∈ compSet (profCols P) (O.a (k + 1)) (O.e k) ∧ x ≠ 0) ↔
      (x ≠ 0 ∧ wordY P.cells (O.a (k + 1) + x) = 1) := by
  have ha : 0 < O.a (k + 1) := cols_pos P (O.flags.a_mem hk).1
  have hb : O.e k < Prof.span P := rows_lt_span P (O.flags.e_mem hk).1
  have he := O.e_eq k hk
  rw [mem_compSet_iff]
  constructor
  · rintro ⟨⟨-, hc⟩, hne⟩
    exact ⟨hne, (mem_profCols_iff_word (by omega) (by omega)).mp hc⟩
  · rintro ⟨hne, hw⟩
    exact ⟨⟨by omega, (mem_profCols_iff_word (by omega) (by omega)).mpr hw⟩, hne⟩

/-- The selected rows of an occurrence window, read from the word `X`. -/
theorem row_window_iff {k : ℕ} (hk : k < O.r) {x : ℕ} (hx : x ≤ s) :
    (x ∈ compSet (profRows P) (O.a (k + 1)) (O.e k) ∧ x ≠ O.e k - O.a (k + 1)) ↔
      (x ≠ s ∧ wordX P.cells (O.a (k + 1) + x) = 1) := by
  have hb : O.e k < Prof.span P := rows_lt_span P (O.flags.e_mem hk).1
  have he := O.e_eq k hk
  rw [mem_compSet_iff]
  constructor
  · rintro ⟨⟨-, hr⟩, hne⟩
    exact ⟨by omega, (mem_profRows_iff_word (by omega)).mp hr⟩
  · rintro ⟨hne, hw⟩
    exact ⟨⟨by omega, (mem_profRows_iff_word (by omega)).mpr hw⟩, by omega⟩

/-- **Boards of two occurrences with the same window words are equal.** -/
theorem children_eq_of_words
    (hw : ∀ k k' j, k < O.r → k' < O.r → j ≤ s →
      wordX P.cells (O.a (k + 1) + j) = wordX P.cells (O.a (k' + 1) + j) ∧
        wordY P.cells (O.a (k + 1) + j) = wordY P.cells (O.a (k' + 1) + j))
    {k k' : ℕ} (hk : k < O.r) (hk' : k' < O.r)
    {L L' : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {C I C' I' : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k L C I) (hY' : IsChildBoard O.mate k' L' C' I') : L = L' := by
  have hC : C = C' := by
    ext x
    have h1 := hY.2.1 (x : ℕ) x.2
    have h2 := hY'.2.1 (x : ℕ) x.2
    rw [Fin.eta] at h1 h2
    rw [h1, h2]
    change O.a (k + 1) + (x : ℕ) ∈ window (OccFlags.Qc (profCols P) O.r O.a) (O.a (k + 1))
      (O.e k + 1) ↔ O.a (k' + 1) + (x : ℕ) ∈ window (OccFlags.Qc (profCols P) O.r O.a)
        (O.a (k' + 1)) (O.e k' + 1)
    rw [qc_window_iff O.flags hk, qc_window_iff O.flags hk', col_window_iff O hk (by omega),
      col_window_iff O hk' (by omega), (hw k k' x hk hk' (by omega)).2]
  have hI : I = I' := by
    ext x
    have h1 := hY.2.2 (x : ℕ) x.2
    have h2 := hY'.2.2 (x : ℕ) x.2
    rw [Fin.eta] at h1 h2
    rw [h1, h2]
    change O.a (k + 1) + (x : ℕ) ∈ window (OccFlags.Qr (profRows P) O.r O.e) (O.a (k + 1))
      (O.e k + 1) ↔ O.a (k' + 1) + (x : ℕ) ∈ window (OccFlags.Qr (profRows P) O.r O.e)
        (O.a (k' + 1)) (O.e k' + 1)
    rw [qr_window_iff O.flags hk, qr_window_iff O.flags hk', row_window_iff O hk (by omega),
      row_window_iff O hk' (by omega), (hw k k' x hk hk' (by omega)).1]
  have hY1 : IsPaddedInverse (mulMat s jtSeries) L' C I := by
    rw [hC, hI]; exact hY'.1
  exact hY.1.unique hY1

end Occurrence

/-- **A cell component of a chart source is a composition of the marked inner with a one-diagonal
outer.**  A large component of the source of span `p + w` is `ω ∘ C` with `C` a component of the
outer interior of span one. -/
theorem cell_component_compose {n p w : ℕ} {P : Profile n} {χ : Chart} (hχ : χ.IsProperLegal)
    (hP : χ.IsChartOf P.cells) (hp : χ.period = p) (hw : χ.ω.width = w)
    {B : Diagram} (hB : B ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior P.cells))
    (hs : span B = p + w) :
    ∃ C : Diagram, C ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior χ.D) ∧
      span C = 1 ∧ ∃ v, B = translate v (χ.ω.compose C) := by
  have hpit : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  obtain ⟨-, -, -, hp2, -⟩ := hpit.span_data hP
  have hl : B ∈ largeComponents p P.cells := Finset.mem_filter.mpr ⟨hB, by omega⟩
  obtain ⟨C, hC, -, -, -, hspan, -, -, ⟨v, hv⟩, -⟩ := chart_large_component hχ hP hp hl
  refine ⟨C, hC, ?_, v, hv⟩
  rw [hw] at hspan
  have h1 : span C * p = 1 * p := by
    have := hspan.symm.trans hs
    rw [one_mul]
    exact Nat.add_right_cancel this
  exact Nat.eq_of_mul_eq_mul_right (by omega) h1

/-- **Window words of two cell occurrences of a chart source agree.** -/
theorem source_occurrence_words {n p w : ℕ} {P : Profile n} {χ : Chart} (hχ : χ.IsProperLegal)
    (hP : χ.IsChartOf P.cells) (hp : χ.period = p) (hw : χ.ω.width = w)
    {f : Lambda} {s : ℕ} (O : ProfileOcc P f s) (hs : s = p + w) (k k' j : ℕ)
    (hk : k < O.r) (hk' : k' < O.r) (hj : j ≤ s) :
    wordX P.cells (O.a (k + 1) + j) = wordX P.cells (O.a (k' + 1) + j) ∧
      wordY P.cells (O.a (k + 1) + j) = wordY P.cells (O.a (k' + 1) + j) := by
  have hω := hχ.2.2.2
  have hD : IsConnectedSkew P.cells := P.isConnectedSkew_cells
  obtain ⟨B, hB, hst, hsp⟩ := occurrence_component O hk
  obtain ⟨B', hB', hst', hsp'⟩ := occurrence_component O hk'
  obtain ⟨C, hC, hC1, v, hv⟩ := cell_component_compose hχ hP hp hw hB (by omega)
  obtain ⟨C', hC', hC1', v', hv'⟩ := cell_component_compose hχ hP hp hw hB' (by omega)
  have hCc : IsConnectedSkew C :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hχ.1.1) hC
  have hCc' : IsConnectedSkew C' :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hχ.1.1) hC'
  obtain ⟨u, hu⟩ := eq_translate_of_bits hCc hCc' (by rw [hC1, hC1'])
    (fun k h1 h2 => by omega) (fun k h1 h2 => by omega)
  have hQ : IsConnectedSkew (χ.ω.compose C) := hω.isConnectedSkew_compose hCc
  have hcomp : χ.ω.compose C' = translate (χ.ω.outerShift u) (χ.ω.compose C) := by
    rw [hu]; exact MarkedInner.compose_translate_outer u hCc.2.1 χ.ω
  have hQsp : span (χ.ω.compose C) = s := by
    rw [← hsp, hv, SkewGluing.span_translate]
  have hw1 : ∀ j ≤ s, wordX B j = wordX (χ.ω.compose C) j ∧
      wordY B j = wordY (χ.ω.compose C) j := fun j hj => by
    rw [hv]
    exact ⟨wordX_translate hQ v (by omega), wordY_translate hQ v (by omega)⟩
  have hw2 : ∀ j ≤ s, wordX B' j = wordX (χ.ω.compose C) j ∧
      wordY B' j = wordY (χ.ω.compose C) j := fun j hj => by
    rw [hv', hcomp]
    have hT := isConnectedSkew_translate (χ.ω.outerShift u) hQ
    refine ⟨?_, ?_⟩
    · rw [wordX_translate hT v' (by rw [SkewGluing.span_translate]; omega),
        wordX_translate hQ _ (by omega)]
    · rw [wordY_translate hT v' (by rw [SkewGluing.span_translate]; omega),
        wordY_translate hQ _ (by omega)]
  have e1 := component_words hD hB (j := j) (by omega)
  have e2 := component_words hD hB' (j := j) (by omega)
  rw [hst] at e1
  rw [hst'] at e2
  refine ⟨?_, ?_⟩
  · rw [← e1.1, ← e2.1, (hw1 j hj).1, (hw2 j hj).1]
  · rw [← e1.2, ← e2.2, (hw1 j hj).2, (hw2 j hj).2]

/-- **All boards of the cell occurrences of a chart source are one board.** -/
theorem source_children_eq {n p w : ℕ} {P : Profile n} {χ : Chart} (hχ : χ.IsProperLegal)
    (hP : χ.IsChartOf P.cells) (hp : χ.period = p) (hw : χ.ω.width = w)
    {f : Lambda} {s : ℕ} (O : ProfileOcc P f s) (hs : s = p + w) {k k' : ℕ}
    (hk : k < O.r) (hk' : k' < O.r)
    {L L' : Matrix (Fin (s + 1)) (Fin (s + 1)) LambdaField} {C I C' I' : Finset (Fin (s + 1))}
    (hY : IsChildBoard O.mate k L C I) (hY' : IsChildBoard O.mate k' L' C' I') : L = L' :=
  children_eq_of_words O (fun k k' j hk hk' hj =>
    source_occurrence_words hχ hP hp hw O hs k k' j hk hk' hj) hk hk' hY hY'

/-- The paired product of a cast board is the paired product of the original. -/
theorem gOf_cast' {m n : ℕ} (h : m = n) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField) :
    gOf n jtSeries (h ▸ L) = gOf m jtSeries L := by
  cases h
  rfl

/-- **The product of the two incident ends of an interior source border is the paired product of
the cell.**  At a border `0 < i < r` of the cell occurrences of a chart source the two ends are the
forward input of one child and the turned input of the next; both boards are one board
(`source_children_eq`), so the product equals `gOf K` through its span. -/
theorem interior_source_product {n₁ c p w : ℕ} {P₁ : Profile n₁} {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hw : χ.ω.width = w) {f : Lambda} {s : ℕ} (O : ProfileOcc P₁ f s) (hs : s = p + w)
    {i : ℕ} (hi0 : 0 < i) (hir : i < O.r) {U V : LambdaField⟦X⟧}
    (hU : EndForwardIdx O i U) (hV : EndTurnedIdx O i V) (K : Profile c)
    {Pr Pc : Finset ℕ} {A B : ℕ} (h0 : IsPosComp (Pr, Pc) A B)
    (hf : f = (compProfile h0).schur) (hKf : K.schur = (compProfile h0).schur)
    (hKspan : Prof.span K = s) :
    ∀ d ≤ s, coeff d (U * V) = coeff d (gOf (Prof.span K) jtSeries (Prof.properPaddedInverse K)) := by
  intro d hd
  rcases hU with ⟨h0', -⟩ | ⟨k, hik, hkr, LY, CY, IY, hY, hUe⟩
  · omega
  rcases hV with ⟨hir', -⟩ | ⟨hlt, LZ, CZ, IZ, hZ, hVe⟩
  · omega
  have hk : k = i - 1 := by omega
  have hLeq : LY = LZ := source_children_eq hχ hP hp hw O hs hkr hlt hY hZ
  subst hLeq
  obtain ⟨hm, hL⟩ := child_board_eq_proper O hlt hZ
  have hE := comp_schur_eq_of_occ O hlt h0 hf
  have hEK : (compProfile (O.flags.comp i hlt)).schur = K.schur := hE.trans hKf.symm
  have hprod := cell_incident_product_of_schur_eq (compProfile (O.flags.comp i hlt)) K hEK d
    (by omega)
  have e1 : U * V = gOf (Prof.span (compProfile (O.flags.comp i hlt))) jtSeries
      (Prof.properPaddedInverse (compProfile (O.flags.comp i hlt))) := by
    rw [hUe, hVe, hL, ← gOf_cast' hm]
    exact mul_comm _ _
  rw [e1, hprod]
  exact congrArg (coeff d) (mul_comm _ _)

/-- **The wide-gap interior free-first identity without `hcopy`.**  `wide_gap_cell_free_first`
with the source-copy agreement produced at an interior source border: the matched source border
`i₁` satisfies `0 < i₁ < O₁.r`, the parent mate has the cut before `S + 1`, and then the principal
block of the parent mate at its first head acts on `R_0` as the terminal block of the cell
profile `K`.  The cut before `S + 1` and the end borders `i₁ = 0`, `i₁ = O₁.r` remain. -/
theorem wide_gap_interior_free_first {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {χ : Chart} (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) (h : IsPosComp (profRows P₂, profCols P₂) a b)
    (hlarge : p ≤ b - a) (hcell : (compProfile h).schur = cellSchur χ.ω.E)
    (hfirst : ∀ A B' (h' : IsPosComp (profRows P₂, profCols P₂) A B'),
      (compProfile h').schur = (compProfile h).schur → a ≤ A)
    (hwide : b - a < a) :
    ∃ (c : ℕ) (K : Profile c) (O₁ : ProfileOcc P₁ (compProfile h).schur (b - a)) (i₁ : ℕ)
      (U₁ V₁ : LambdaField⟦X⟧),
      K.schur = cellSchur χ.ω.E ∧ Prof.span K = p + χ.ω.width ∧ i₁ ≤ O₁.r ∧
      EndForwardIdx O₁ i₁ U₁ ∧ EndTurnedIdx O₁ i₁ V₁ ∧
      (0 < i₁ → i₁ < O₁.r →
        Bal (profRows P₂) (profCols P₂) (p + χ.ω.width + 1) →
        ∀ u, ClosedPath.rho
          (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries)
            χ.ω.width) u = 0 →
          head P₂ p χ.ω.width *ᵥ u = head K p χ.ω.width *ᵥ u) := by
  obtain ⟨c, K, O₁, i₁, U₁, V₁, hKs, hK, hi₁, hU₁, hV₁, himp⟩ :=
    wide_gap_cell_free_first hχ hP hp hM h hlarge hcell hfirst hwide
  refine ⟨c, K, O₁, i₁, U₁, V₁, hKs, hK, hi₁, hU₁, hV₁, fun hi0 hir hend => ?_⟩
  have hs : b - a = p + χ.ω.width := by
    have := (cell_mate_cuts_of_source_mark (compProfile h) hχ.2.2.2 hp hcell).1
    rw [span_compProfile h] at this
    exact this
  exact himp (fun d hd => interior_source_product hχ hP hp rfl O₁ hs hi0 hir hU₁ hV₁ K h rfl
    (hKs.trans hcell.symm) (hK.trans hs.symm) d (by omega)) hend

/-- **The wide-gap interior free-first identity from the outer heights.**  With the outer heights
`H_D(1) = H_D(M - 2) = 1` the cut before `S + 1` of the parent mate is
`mate_cut_after_first_head`.  The remaining inputs are the case selectors `hcell`, `hfirst`, the
interior position of the matched source border, and these two heights. -/
theorem wide_gap_interior_free_first_of_heights {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁}
    {P₂ : Profile n₂} {χ : Chart} (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells)
    (hp : χ.period = p) (hM : P₁.schur = P₂.schur)
    (h : IsPosComp (profRows P₂, profCols P₂) a b) (hlarge : p ≤ b - a)
    (hcell : (compProfile h).schur = cellSchur χ.ω.E)
    (hfirst : ∀ A B' (h' : IsPosComp (profRows P₂, profCols P₂) A B'),
      (compProfile h').schur = (compProfile h).schur → a ≤ A)
    (hwide : b - a < a) (hh1 : heightB χ.D 1 = 1) (hhM : heightB χ.D (span χ.D - 2) = 1) :
    ∃ (c : ℕ) (K : Profile c) (O₁ : ProfileOcc P₁ (compProfile h).schur (b - a)) (i₁ : ℕ)
      (U₁ V₁ : LambdaField⟦X⟧),
      K.schur = cellSchur χ.ω.E ∧ Prof.span K = p + χ.ω.width ∧ i₁ ≤ O₁.r ∧
      EndForwardIdx O₁ i₁ U₁ ∧ EndTurnedIdx O₁ i₁ V₁ ∧
      (0 < i₁ → i₁ < O₁.r →
        ∀ u, ClosedPath.rho
          (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries)
            χ.ω.width) u = 0 →
          head P₂ p χ.ω.width *ᵥ u = head K p χ.ω.width *ᵥ u) := by
  obtain ⟨c, K, O₁, i₁, U₁, V₁, h1, h2, h3, h4, h5, h6⟩ :=
    wide_gap_interior_free_first hχ hP hp hM h hlarge hcell hfirst hwide
  exact ⟨c, K, O₁, i₁, U₁, V₁, h1, h2, h3, h4, h5, fun hi0 hir =>
    h6 hi0 hir (mate_cut_after_first_head hχ hP hp hM hh1 hhM)⟩

end SkewRestorationTensor.CellWideGap
