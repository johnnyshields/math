/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.SameChildStencilAll
import SkewRestorationBash.SameChildReferenceContact

/-!
# The regular-high stencil of a child at every legal mark, with the quotient cells derived

`regular_high_stencil_all_marks` with the hypothesis on the grid quotient replaced by the constancy of
the probe functionals at the contact positions of the auxiliary, under each spectator derivation
(`auxiliary_reference_action_contact`).
-/

open scoped BigOperators Matrix
open Finset

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix Rational PeriodicModule

section Main

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}

/-- **The regular-high stencil of a child at every legal mark.**  The child `ω ∘ Dc` is carried by the
actual window `W` of the profile `Q` (the incoming coframe, native through `M₁` periods) and by the window
`U` of the auxiliary `ω ∘ (thickenedCoarse Dc)`; the probe is the native row probe of the span of the
auxiliary, in the ambient window of the auxiliary.  Given a spectator `v` vanishing before the driver and
the test families of the spectators, the actual normalized response agrees with the probe's through its
own central or head block, and has no output earlier than the child's start. -/
theorem regular_high_stencil_all_marks_contact (c : SelectedCoordinate X hX) {ω : MarkedInner}
    (hω : ω.IsLegal) (hp2 : 2 ≤ ω.period) {Dc : Diagram} (hDc : IsConnectedSkew Dc)
    {n nx nr d lo driver cut w : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (Q : CornerGluing.Profile n) (Paux : CornerGluing.Profile nx) (Pr : CornerGluing.Profile nr)
    (uaux ur : ℤ × ℤ)
    (hPaux : ω.compose (thickenedCoarse Dc) = CornerGluing.translate uaux Paux.cells)
    (hPr : nativeRowProbe ω (span (thickenedCoarse Dc)) = CornerGluing.translate ur Pr.cells)
    (hdV : d = span (ω.compose Dc))
    (r s : J ↪ Fin (d + 1))
    (W : ResidueChildWindow c ((Q.topVar : ℕ) + 1) (d + 1) (Fin n) J r s)
    (U : ResidueChildWindow c ((Paux.topVar : ℕ) + 1) (d + 1) (Fin nx) J r s)
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Q))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Q))
    (hUr : U.rows = (Fin.succEmb nx).trans (residueProbeRows Paux))
    (hUc : U.cols = Fin.castSuccEmb.trans (residueProbeCols Paux))
    (hUs : U.start = ω.period.toNat)
    -- the probe in the ambient window of the auxiliary
    (rows₂ cols₂ : Fin nr ↪ Fin ((Paux.topVar : ℕ) + 1))
    (hr₂ : ∀ i, ((rows₂ i).val : ℤ) = Pr.xi i.succ)
    (hc₂ : ∀ i, ((cols₂ i).val : ℤ) = Pr.zeta i.castSucc)
    (B₂ : Matrix (Fin nr) (Fin nr) (OtherField c.top))
    (hAB₂ : (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix rows₂ cols₂ * B₂ = 1)
    (hBA₂ : B₂ * (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix rows₂ cols₂ = 1)
    (hd₂ : ((Paux.topVar : ℕ) : ℤ) = (span Pr.cells : ℤ))
    -- the actual profile: its native module through `M₁` periods
    {M₁ : ℕ} (hM₁ : 0 < M₁) (hM₁p : M₁ * ω.period.toNat ≤ (Q.topVar : ℕ) + 1)
    (hd₁ : d + 1 ≤ M₁ * ω.period.toNat) (hM₁M₂ : M₁ ≤ span (thickenedCoarse Dc))
    (h0cols₁ : (0 : Fin ((Q.topVar : ℕ) + 1)) ∉
      Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)))
    (hcol₁ : ∀ k : Fin ((Q.topVar : ℕ) + 1),
      k ∈ Set.range (Fin.castSuccEmb.trans (residueProbeCols Q)) → k.val < M₁ * ω.period.toNat →
        k.val % ω.period.toNat = 0 ∨ k.val % ω.period.toNat ∈
          ((Finset.range ω.period.toNat).filter fun i : ℕ =>
            1 ≤ i ∧ Yw (ω.compose (thickenedCoarse Dc)) (i : ℤ) = 1))
    (hrow₁ : ∀ j, j < M₁ → ∀ i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose (thickenedCoarse Dc)) (i : ℤ) = 1), ∃ r' : Fin n,
      (((Fin.succEmb n).trans (residueProbeRows Q)) r').val = j * ω.period.toNat + i)
    (G : (Matrix (Fin ((Q.topVar : ℕ) + 1)) (Fin ((Q.topVar : ℕ) + 1)) (OtherField c.top))ˣ)
    (hG : (G : Matrix (Fin ((Q.topVar : ℕ) + 1)) (Fin ((Q.topVar : ℕ) + 1)) (OtherField c.top)) =
      Shields.toeplitzLower (profileCoframe c Q W.inverse) ((Q.topVar : ℕ) + 1))
    -- the reference tests: the derivation fixes the coarse quotient of the auxiliary against the probe
    (δ : ℕ → Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hcF : ∀ q, ∀ j r, (j, r) ∈ absentColumns (d := (Paux.topVar : ℕ)) ω.period.toNat
        (span (thickenedCoarse Dc))
        ((Finset.range ω.period.toNat).filter fun i : ℕ =>
          1 ≤ i ∧ Yw (ω.compose (thickenedCoarse Dc)) (i : ℤ) = 1)
        ((Fin.castSuccEmb : Fin nx ↪ Fin (nx + 1)).trans (residueProbeCols Paux)) → ∀ m, m ≤ j →
      δ q (ambientCoframe c rows₂ cols₂ B₂ (m * ω.period.toNat + r)) = 0)
    (hdF : ∀ q, ∀ j r, (j, r) ∈ extraRows (d := (Paux.topVar : ℕ)) ω.period.toNat
        (span (thickenedCoarse Dc))
        ((Finset.range ω.period.toNat).filter fun i : ℕ =>
          1 ≤ i ∧ Xw (ω.compose (thickenedCoarse Dc)) (i : ℤ) = 1)
        ((Fin.succEmb nx).trans (residueProbeRows Paux)) → ∀ m, m ≤ j →
      δ q (rawProdCoeff (residuePhysicalLetters c) (ambientCoframe c rows₂ cols₂ B₂)
        (m * ω.period.toNat + r)) = 0)
    -- the stencil parameters
    (μ : ℕ → OtherField c.top) (hμ : μ 0 = 1)
    (hpre : HasPhysicalInverseCut
      (profileNormalized c rows₂ cols₂ B₂ (profile_cols_zero_absent Pr cols₂ hc₂)) (U.start + lo))
    (hnext : HasPhysicalInverseCut
      (profileNormalized c rows₂ cols₂ B₂ (profile_cols_zero_absent Pr cols₂ hc₂)) (U.start + cut))
    (hwidth : cut ≤ lo + ω.period.toNat) (hlo : lo ≤ driver) (hloc : lo ≤ cut)
    (hdriver : driver ≤ d)
    (v : Fin ((Q.topVar : ℕ) + 1) → OtherField c.top)
    (hinput : ∀ j, j.val < W.start + driver → v j = 0) :
    let vref := fun q (i : Fin ((Paux.topVar : ℕ) + 1)) => δ q (residuePhysicalLetters c i.val)
    let x := v ∘ strideWindow W.fits
    let y := fun q => vref q ∘ strideWindow U.fits
    let Qloc := (profileNormalized c rows₂ cols₂ B₂ (profile_cols_zero_absent Pr cols₂ hc₂)).submatrix
      (strideWindow U.fits) (strideWindow U.fits)
    let A := normalizedInverse G W.negative
    y 0 = x →
    (∀ q, 0 < q → ω.period.toNat ∣ q → ∀ j, j.val < U.start → vref q j = 0) →
    (∀ j, j.val < U.start → vref 0 j = 0) →
    (∀ i : Fin (d + 1), i.val % ω.period.toNat = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ x) i = 0) →
    (∀ i : Fin (d + 1), i.val % ω.period.toNat ≠ w → x i = if i.val = driver then 1 else 0) →
    (∀ q, 0 < q → ω.period.toNat ∣ q → ∀ i : Fin (d + 1), i.val % ω.period.toNat = w →
      (Shields.toeplitzLower μ (d + 1) *ᵥ y q) i = 0) →
    (∀ q, 0 < q → ω.period.toNat ∣ q → ∀ i : Fin (d + 1), i.val % ω.period.toNat ≠ w →
      y q i = if i.val = driver + q then 1 else 0) →
    (∀ i : Fin ((Q.topVar : ℕ) + 1), i.val < W.start + lo → (A *ᵥ v) i = 0) ∧
      ∀ i : Fin (d + 1), i.val < cut → (A *ᵥ v) (strideWindow W.fits i) = (Qloc *ᵥ x) i := by
  intro vref x y Qloc A hfirst hzero hzero₀ hx hxoff hy hyoff
  classical
  obtain ⟨s₀, t₀, hph⟩ := hω.exists_hasPhases
  have hpos := hω.period_pos
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hp0 : 0 < ω.period.toNat := by omega
  have hAc : IsConnectedSkew (thickenedCoarse Dc) := thickened_coarse_isConnectedSkew hDc
  have hmA : 0 < span (thickenedCoarse Dc) := by
    have := span_pos hAc
    exact_mod_cast this
  have hR : IsConnectedSkew (rowCells 0 ((span (thickenedCoarse Dc) : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hmA)
  have hspanR : span (rowCells 0 ((span (thickenedCoarse Dc) : ℕ) : ℤ)) =
      span (thickenedCoarse Dc) := SkewMarkedFactor.span_rowCells'
  let rowsA := (Fin.succEmb nx).trans (residueProbeRows Paux)
  let colsA := (Fin.castSuccEmb : Fin nx ↪ Fin (nx + 1)).trans (residueProbeCols Paux)
  have hrA : ∀ i, ((rowsA i).val : ℤ) = Paux.xi i.succ := residueProbeRows_val Paux
  have hcA : ∀ i, ((colsA i).val : ℤ) = Paux.zeta i.castSucc := residueProbeCols_val Paux
  have hd₁' : ((Paux.topVar : ℕ) : ℤ) = (span Paux.cells : ℤ) := topVar_eq_span Paux
  have hAB₁ : (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix rowsA colsA *
      U.inverse = 1 := by
    have := U.raw_mul_inverse
    rwa [hUr, hUc] at this
  have hBA₁ : U.inverse * (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)).submatrix rowsA colsA
      = 1 := by
    have := U.inverse_mul_raw
    rwa [hUr, hUc] at this
  have h0A : 0 ∉ Set.range colsA := profile_cols_zero_absent Paux colsA hcA
  have h0₂ : 0 ∉ Set.range cols₂ := profile_cols_zero_absent Pr cols₂ hc₂
  have hP₂' : ω.compose (rowCells 0 ((span (thickenedCoarse Dc) : ℕ) : ℤ)) =
      CornerGluing.translate ur Pr.cells := hPr
  have hsA : span (thickenedCoarse Dc) = span Dc + 2 := by
    have h := span_eq_of_isConnectedSkew hAc
    have hD' := span_eq_of_isConnectedSkew hDc
    rw [(thickened_coarse_extrema hDc).1, (thickened_coarse_extrema hDc).2] at h
    omega
  have hwlt : ω.width < ω.period.toNat := by
    have h := hω.2.2.1.2
    change (ω.width : ℤ) < ω.period at h
    omega
  have hspY : span (ω.compose Dc) = span Dc * ω.period.toNat + ω.width := by
    have h : (span (ω.compose Dc) : ℤ) = ((span Dc * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hpcast, MarkedInner.span_compose hDc hω]
    exact_mod_cast h
  have hspA : span (ω.compose (thickenedCoarse Dc)) =
      span (thickenedCoarse Dc) * ω.period.toNat + ω.width := by
    have h : (span (ω.compose (thickenedCoarse Dc)) : ℤ) =
        ((span (thickenedCoarse Dc) * ω.period.toNat + ω.width : ℕ) : ℤ) := by
      push_cast; rw [hpcast, MarkedInner.span_compose hAc hω]
    exact_mod_cast h
  have hsp₁ : span Paux.cells = span (ω.compose (thickenedCoarse Dc)) := by
    rw [hPaux]; exact (CornerGluing.span_translate uaux).symm
  have hdtop : (Paux.topVar : ℕ) = span (thickenedCoarse Dc) * ω.period.toNat + ω.width := by
    have h : ((Paux.topVar : ℕ) : ℤ) = (span (ω.compose (thickenedCoarse Dc)) : ℤ) := by
      rw [hd₁', hsp₁]
    rw [← hspA]; exact_mod_cast h
  have hM₂p : span (thickenedCoarse Dc) * ω.period.toNat ≤ (Paux.topVar : ℕ) + 1 := by omega
  have hd₂' : d + 1 ≤ span (thickenedCoarse Dc) * ω.period.toNat := by
    rw [hdV, hspY, hsA]
    nlinarith
  have hw₁ : ∀ k : ℤ, 0 ≤ k → k ≤ (span Paux.cells : ℤ) →
      Xw Paux.cells k = Xw (ω.compose (thickenedCoarse Dc)) k ∧
        Yw Paux.cells k = Yw (ω.compose (thickenedCoarse Dc)) k := by
    intro k h0 h2
    rw [hPaux]
    have := words_translate_closed Paux.isConnectedSkew_cells uaux h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨-, -, -, hcutp, hcutK⟩ := native_auxiliary_child_window_all hω hp2 hDc
  have hpS : ω.period ≤ (span Paux.cells : ℤ) := by
    rw [hsp₁, hspA]
    have hn : ω.period.toNat ≤ span (thickenedCoarse Dc) * ω.period.toNat + ω.width :=
      le_trans (Nat.le_mul_of_pos_left _ hmA) (Nat.le_add_right _ _)
    have := (Nat.cast_le (α := ℤ)).mpr hn
    rw [hpcast] at this
    exact this
  have hAinv := first_window_invertible hω Paux uaux hPaux hAc
    (by rw [hsp₁]) hpS (residuePhysicalLetters c) rowsA colsA hrA hcA U.inverse hAB₁ hcutp
  obtain ⟨hcolA, hrowA⟩ := general_mark_flags_t hω hph hp2 hAc Paux
    (fun k h0 h2 => (hw₁ k h0 h2).1) (fun k h0 h2 => (hw₁ k h0 h2).2) hsp₁ hd₁' rowsA colsA hrA hcA
  have hg₀₂ := general_solution_shared_sets hω hph hp2 hAc hR hspanR.symm Pr ur hP₂' hd₂
    (residuePhysicalLetters c) rows₂ cols₂ hr₂ hc₂ B₂ hAB₂
  have h0g := Rational.creation_const_one (residuePhysicalLetters c) rows₂ cols₂ B₂ h0₂
  have hI : ∀ i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose (thickenedCoarse Dc)) (i : ℤ) = 1), i < ω.period.toNat :=
    fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hC : ∀ c' ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Yw (ω.compose (thickenedCoarse Dc)) (i : ℤ) = 1),
      1 ≤ c' ∧ c' < ω.period.toNat := fun c' hc' =>
    ⟨(Finset.mem_filter.mp hc').2.1, Finset.mem_range.mp (Finset.mem_filter.mp hc').1⟩
  have hneg : U.negative = embeddedNegativeInverse rowsA colsA U.inverse := by
    unfold ResidueChildWindow.negative; rw [hUr, hUc]
  have hKeq : U.start + (d + 1) = ω.period.toNat + span (ω.compose Dc) + 1 := by
    rw [hUs, hdV]; ring
  -- the cut of the probe after the closed child window
  obtain ⟨-, hgrid⟩ := native_row_probe_physical_cuts hω hp2 hmA
  have hcutK₂ : HasPhysicalSquareCutBefore
      (ω.compose (rowCells 0 ((span (thickenedCoarse Dc) : ℕ) : ℤ)))
      (ω.period.toNat + span (ω.compose Dc) + 1) := by
    have h := hgrid.2 (span Dc + 1) (by omega)
    have e : (span Dc + 1) * ω.period.toNat + ω.width + 1 =
        ω.period.toNat + span (ω.compose Dc) + 1 := by rw [hspY]; ring
    rw [e] at h
    exact h
  have hsq₂ := original_profile_flags_at_physical_cut Pr ur hPr _ hcutK₂ rows₂ cols₂ hr₂ hc₂
  have hN₂ := residue_embedded_inverse_has_cut c rows₂ cols₂ B₂ _ hsq₂ hAB₂ hBA₂
  have hGp : (↑(physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)) rows₂ cols₂ B₂
      h0₂) : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
        (OtherField c.top)).IsLowerTriangular :=
    toeplitzLower_lower _ _
  have hpost : HasPhysicalInverseCut (profileNormalized c rows₂ cols₂ B₂ h0₂) (U.start + (d + 1)) := by
    rw [hKeq]; exact normalized_physical_cut _ hGp _ hN₂
  have hGref : (↑(physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)) rowsA colsA
      U.inverse h0A) : Matrix (Fin ((Paux.topVar : ℕ) + 1)) (Fin ((Paux.topVar : ℕ) + 1))
        (OtherField c.top)) =
      Shields.toeplitzLower (profileCoframe c Paux U.inverse) ((Paux.topVar : ℕ) + 1) := rfl
  -- the tested reference actions on the rows of the child window
  have hact : ∀ q, ∀ i : Fin (d + 1),
      (normalizedInverse (physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1))
          rowsA colsA U.inverse h0A) U.negative *ᵥ vref q) (strideWindow U.fits i) =
        (profileNormalized c rows₂ cols₂ B₂ h0₂ *ᵥ vref q) (strideWindow U.fits i) := by
    intro q i
    have hlt : (strideWindow U.fits i).val < ω.period.toNat + span (ω.compose Dc) + 1 := by
      rw [← hKeq]
      change U.start + i.val < _
      have := i.isLt
      omega
    rw [hneg]
    exact auxiliary_reference_action_contact c hω hp2 hDc Paux Pr uaux ur hPaux hPr hd₁' hd₂
      rowsA colsA rows₂ cols₂ hrA hcA hr₂ hc₂ U.inverse B₂ hAB₁ hBA₁ hAB₂ hBA₂ (δ q) (hcF q) (hdF q)
      (strideWindow U.fits i) hlt
  exact child_stencil_of_profiles_rows (driver := driver) (w := w) (p := ω.period.toNat) c Q Paux
    r s W U hWr hWc hUr hUc hp0 hI hC hM₁ hmA hM₁p hM₂p hd₁ hd₂' hAinv h0cols₁ h0A hcol₁ hcolA
    hrow₁ hrowA (isSolution_mono hg₀₂ hM₁M₂) hg₀₂ h0g G
    (physicalCapGauge (residuePhysicalRawMatrix c ((Paux.topVar : ℕ) + 1)) rowsA colsA
      U.inverse h0A) hG hGref μ hμ (profileNormalized c rows₂ cols₂ B₂ h0₂) hpost hpre hnext
    hwidth hlo hloc hdriver v hinput δ hfirst hzero hzero₀ hx hxoff hy hyoff
    (fun i => hact 0 i) (fun q _ _ i => hact q i)

end Main

end SkewRestorationBash
