/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/CellWideGapFirst.lean (cited tensor)
import SkewRestorationTensor.CellHeadLowField
import SkewRestorationTensor.CellWideGapEnds
import SkewRestorationTensor.LargeIntervalGrid
import SkewRestorationClock.Statements.Setting
import SkewRestorationClock.Words.Chart

/-!
# The wide-gap first border of a cell component

Formalizes the branch of `lem:cell` (`shields-2026-skew-restoration-tensor.tex`, `subsec:cell`,
`sec:transfer`) in which the first large component of the mate is a cell component opening after
`S = p + w`, so that the first incident products agree through `S + 1` coefficients modulo the
prime.

* `mate_cut_before_p`: the parent mate has the cut before `p`, from the sampled outer heights of
  the source chart and paired cut transfer.
* `mate_cut_after_first_head`: the parent mate has the cut before `p + w + 1` when the outer has
  height one at `1` and at `M - 2`.
* `wide_gap_first_border`: for the first component of its function in the mate and a gap above its
  span, the first border of the mate has the parent input and the turned input of the component
  profile `K`, and a matched source border `i₁` has end inputs `U₁, V₁` with
  `U₁ V₁ ≡ B V_K` modulo the prime through degree `S`.
* `wide_gap_cell_free_first`: if the source product agrees with the incident product of `K`
  through `S` and the mate parent has the cut before `S + 1`, then the free-first identity
  `B_1 u = T u` holds on `R_0` with no regularity, normal or low-field hypothesis;
  `wide_gap_cell_free_first_of_heights` replaces the end cut by the outer heights.

Sorry-free.  The hypotheses `hcopy` and `hend` (or the outer heights) are not produced here.
-/

namespace SkewRestorationTensor.CellWideGap

open SkewGluing SkewRestorationClock SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Grid SkewRestorationClock.Ribbon SkewRestorationClock.Words
  PowerSeries Matrix NeutralContinuation SkewRestorationTensor.CellAdmission

/-- **The parent mate has the cut before `p`.**  The source parent has height one at `p - 1` in both
readings (`eq:height`: the first and last outer diagonals have height one), and paired cut
transfer carries both heights to every Schur mate. -/
theorem mate_cut_before_p {n₁ n₂ p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) : Bal (profRows P₂) (profCols P₂) p := by
  have hpit : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  obtain ⟨hspanF, -, hM2, hp2, hw⟩ := hpit.span_data hP
  have hB := P₁.isConnectedSkew_cells
  obtain ⟨-, -, -, -, hfacts⟩ :=
    chart_facts hB hχ hP hp (rfl : χ.ω.width = χ.ω.width) hp2 hM2 hw hspanF
  have hD : IsConnectedSkew χ.D := hχ.1
  obtain ⟨j, hj⟩ : ∃ j, span χ.D = j + 1 := ⟨span χ.D - 1, by omega⟩
  have hspan : span P₁.cells = j * p + p + χ.ω.width := by
    rw [hspanF, hj, Nat.add_mul, one_mul]
  have hD0 : heightB χ.D 0 = 1 := (closedWord_wordX_wordY hD).height_first
  have hDj : heightB χ.D j = 1 := by
    have := heightB_pred hD
    rwa [hj, Nat.add_sub_cancel] at this
  have hf0 := hfacts 0 (by omega)
  have hfj := hfacts j (by omega)
  have hcut : heightB P₁.cells (p - 1) = 1 := by
    have e : heightB P₁.cells (p - 1) = heightB χ.D 0 := by
      have h1 := hf0.2.1
      have h2 := hf0.1
      simp only [zero_mul, zero_add, one_mul] at h1 h2
      rw [h2, ← h1]
    rw [e, hD0]
  have hcutR : heightB (rotate P₁.cells) (p - 1) = 1 := by
    rw [heightB_rotate_reflect hB (by omega)]
    have e : span P₁.cells - 1 - (p - 1) = j * p + χ.ω.width := by omega
    rw [e, ← hfj.1, hDj]
  have hS : cellSchur P₁.cells = cellSchur P₂.cells := by
    rw [cellSchur_cells, cellSchur_cells]; exact hM
  obtain ⟨hH, -⟩ := paired_diagram_cut_transfer hB P₂.isConnectedSkew_cells hS
    (by omega) hcut hcutR
  have hspanP : Prof.span P₂ = Prof.span P₁ := (operator_span_eq_of_schur_eq P₁ P₂ hM).symm
  have hspanP₁ : span P₁.cells = Prof.span P₁ := Prof.span_cells
  exact bal_of_height_one P₂ (by omega) (by omega) hH

/-- **The parent mate has the cut before `p + w + 1` from the outer heights at `1` and `M - 2`.**
The heights of the source parent at `p + w` and `(M - 1) p - 1` are those of the outer at `1` and
`M - 2` (`eq:height`); the reflected reading of the first is the second.  Paired cut transfer
carries both heights to every Schur mate. -/
theorem mate_cut_after_first_head {n₁ n₂ p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
    {χ : Chart} (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) (hh1 : heightB χ.D 1 = 1)
    (hhM : heightB χ.D (span χ.D - 2) = 1) :
    Bal (profRows P₂) (profCols P₂) (p + χ.ω.width + 1) := by
  have hpit : IsProperLegalOfPitch χ p := ⟨hχ, hp⟩
  obtain ⟨hspanF, -, hM2, hp2, hw⟩ := hpit.span_data hP
  have hB := P₁.isConnectedSkew_cells
  obtain ⟨-, -, -, -, hfacts⟩ :=
    chart_facts hB hχ hP hp (rfl : χ.ω.width = χ.ω.width) hp2 hM2 hw hspanF
  obtain ⟨j, hj⟩ : ∃ j, span χ.D = j + 2 := ⟨span χ.D - 2, by omega⟩
  have hspan : span P₁.cells = j * p + p + p + χ.ω.width := by
    rw [hspanF, hj, Nat.add_mul]
    omega
  have hf1 := hfacts 1 (by omega)
  have hfj := hfacts j (by omega)
  have hcut : heightB P₁.cells (p + χ.ω.width) = 1 := by
    have h1 := hf1.1
    rw [one_mul] at h1
    rw [← h1, hh1]
  have hcutR : heightB (rotate P₁.cells) (p + χ.ω.width) = 1 := by
    rw [heightB_rotate_reflect hB (by omega)]
    have e : span P₁.cells - 1 - (p + χ.ω.width) = (j + 1) * p - 1 := by
      rw [Nat.add_mul, one_mul]
      omega
    rw [e, ← hfj.2.1, ← hfj.1]
    rw [hj, Nat.add_sub_cancel] at hhM
    exact hhM
  have hS : cellSchur P₁.cells = cellSchur P₂.cells := by
    rw [cellSchur_cells, cellSchur_cells]; exact hM
  obtain ⟨hH, -⟩ := paired_diagram_cut_transfer hB P₂.isConnectedSkew_cells hS
    (by omega) hcut hcutR
  have hspanP : Prof.span P₂ = Prof.span P₁ := (operator_span_eq_of_schur_eq P₁ P₂ hM).symm
  have hspanP₁ : span P₁.cells = Prof.span P₁ := Prof.span_cells
  exact bal_of_height_one P₂ (by omega) (by omega) (by rwa [Nat.add_sub_cancel])

/-- A component of the flags whose function is associated with the function of an occurrence has
that function. -/
theorem comp_schur_eq_of_occ {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    {k : ℕ} (hk : k < O.r) {Pr Pc : Finset ℕ} {A B : ℕ} (h0 : IsPosComp (Pr, Pc) A B)
    (hf : f = (compProfile h0).schur) :
    (compProfile (O.flags.comp k hk)).schur = (compProfile h0).schur := by
  obtain ⟨ε, he⟩ := compProfile_schur_occ O hk
  refine compSchur_eq_of_associated (O.flags.comp k hk) h0 ?_
  rw [he, ← hf]
  exact associated_unit_mul_left _ _ (by simpa using (Units.isUnit ε).map (Int.castRingHom Lambda))

/-- **The first border of the first component of its function, with a gap above its span.**
The mate border is the parent input against the turned input of the component profile `K`.  Some
source border `i₁` has end inputs `U₁, V₁` whose product agrees with `B V_K` modulo the prime
through degree `b - a`.  Neither the position of `i₁` among the source borders nor the orientation
of the source ends is prescribed. -/
theorem wide_gap_first_border {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂} {χ : Chart}
    (hχ : χ.IsProperLegal) (hP : χ.IsChartOf P₁.cells) (hp : χ.period = p)
    (hM : P₁.schur = P₂.schur) (h : IsPosComp (profRows P₂, profCols P₂) a b)
    (hlarge : p ≤ b - a)
    (hfirst : ∀ A B' (h' : IsPosComp (profRows P₂, profCols P₂) A B'),
      (compProfile h').schur = (compProfile h).schur → a ≤ A)
    (hwide : b - a < a) :
    ∃ (c : ℕ) (K : Profile c) (O₁ : ProfileOcc P₁ (compProfile h).schur (b - a)) (i₁ : ℕ)
      (U₁ V₁ : LambdaField⟦X⟧),
      K.schur = (compProfile h).schur ∧ Prof.span K = b - a ∧ i₁ ≤ O₁.r ∧
      EndForwardIdx O₁ i₁ U₁ ∧ EndTurnedIdx O₁ i₁ V₁ ∧
      ∀ d ≤ b - a, FSmall (compProfile h).schur
        (coeff d (U₁ * V₁) -
          coeff d (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries *
            unitU (Prof.span K) (antiT (Prof.properPaddedInverse K)) jtSeries)) := by
  obtain ⟨O₁, O₂, i, hi, hai, hei, hall⟩ := chart_mate_large_incident_products hχ hP hp hM h hlarge
  have hi0 : i = 0 := by
    by_contra hne
    have hk : i - 1 < O₂.r := by omega
    have hs := comp_schur_eq_of_occ O₂ hk h rfl
    have h1 := hfirst _ _ (O₂.flags.comp (i - 1) hk) hs
    have h2 : O₂.a i < O₂.a (i + 1) := O₂.flags.a_lt (by omega) (by omega)
    rw [show i - 1 + 1 = i by omega] at h1
    omega
  subst hi0
  obtain ⟨hpk, hmatch⟩ := hall 0 (Or.inl rfl)
  have hab := h.1
  have hk : min (O₂.e 0 - O₂.a 0 - (b - a)) (b - a + 1) = b - a + 1 := by
    rw [O₂.flags.a_zero, hei]
    omega
  rw [hk] at hmatch
  obtain ⟨i₁, hi₁, U₁, V₁, U₂, V₂, hU₁, hV₁, hU₂, hV₂, hsm⟩ := hmatch
  obtain ⟨hU, hm, hV⟩ := first_border_inputs O₂ hU₂ hV₂
  have hKs := comp_schur_eq_of_occ O₂ O₂.r_pos h rfl
  refine ⟨_, compProfile (O₂.flags.comp 0 O₂.r_pos), O₁, i₁, U₁, V₁, hKs, hm, hi₁, hU₁, hV₁, ?_⟩
  intro d hd
  rw [← hU, ← hV]
  exact hsm d (by omega)

/-- **The free-first identity at a wide-gap cell first border.**  Let the first large component of
the mate be a cell component, opening after its own span.  Then, with the first component profile
`K` of the mate: if some matched source border has incident product agreeing with the incident
product of `K` through `S = p + w` (`hcopy`: the source ends are the literal copies of the
cell) and the parent mate has the cut before `S + 1` (`hend`), the principal block of the parent
mate at its first head acts on `R_0` as the terminal block of `K`.  The cut before `p` is derived;
no normal, regularity or low-field hypothesis is assumed. -/
theorem wide_gap_cell_free_first {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁} {P₂ : Profile n₂}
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
      ((∀ d ≤ p + χ.ω.width, coeff d (U₁ * V₁) =
          coeff d (gOf (Prof.span K) jtSeries (Prof.properPaddedInverse K))) →
        Bal (profRows P₂) (profCols P₂) (p + χ.ω.width + 1) →
        ∀ u, ClosedPath.rho
          (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries)
            χ.ω.width) u = 0 →
          head P₂ p χ.ω.width *ᵥ u = head K p χ.ω.width *ᵥ u) := by
  obtain ⟨c, K, O₁, i₁, U₁, V₁, hKf, hKspan, hi₁, hU₁, hV₁, hsm⟩ :=
    wide_gap_first_border hχ hP hp hM h hlarge hfirst hwide
  have hKs : K.schur = cellSchur χ.ω.E := hKf.trans hcell
  have hω := hχ.2.2.2
  have hpω : χ.ω.period = p := hp
  obtain ⟨hK, -, -⟩ := cell_mate_cuts_of_source_mark K hω hpω hKs
  refine ⟨c, K, O₁, i₁, U₁, V₁, hKs, hK, hi₁, hU₁, hV₁, ?_⟩
  intro hcopy hend
  have hHp := mate_cut_before_p hχ hP hp hM
  have hbtop : b < Prof.span P₂ := rows_lt_span P₂ (posComp_b h).1
  have hapos : 0 < a := cols_pos P₂ (posComp_a h).1
  refine free_first_of_interior_cuts K P₂ K hω hpω hKs hKs (by omega) hHp hend ?_
  intro d hd
  rw [← hcopy d hd, hKf]
  exact hsm d (by omega)

/-- **`wide_gap_cell_free_first` with the end cut of the mate replaced by the outer heights.**
If the outer has height one at `1` and at `M - 2`, the mate parent has the cut before `S + 1`
by `mate_cut_after_first_head`; the only input left on the mate side is the source-copy
agreement `hcopy`. -/
theorem wide_gap_cell_free_first_of_heights {n₁ n₂ a b p : ℕ} {P₁ : Profile n₁}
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
      ((∀ d ≤ p + χ.ω.width, coeff d (U₁ * V₁) =
          coeff d (gOf (Prof.span K) jtSeries (Prof.properPaddedInverse K))) →
        ∀ u, ClosedPath.rho
          (headCoefficientWeight (properWeight (Prof.properPaddedInverse K) jtSeries)
            χ.ω.width) u = 0 →
          head P₂ p χ.ω.width *ᵥ u = head K p χ.ω.width *ᵥ u) := by
  obtain ⟨c, K, O₁, i₁, U₁, V₁, h1, h2, h3, h4, h5, h6⟩ :=
    wide_gap_cell_free_first hχ hP hp hM h hlarge hcell hfirst hwide
  exact ⟨c, K, O₁, i₁, U₁, V₁, h1, h2, h3, h4, h5, fun hcopy =>
    h6 hcopy (mate_cut_after_first_head hχ hP hp hM hh1 hhM)⟩

end SkewRestorationTensor.CellWideGap
