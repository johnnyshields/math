/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkReferenceAction
import SkewRestorationBash.GeneralMarkFlags
import SkewRestorationBash.GridCoarse

/-!
# The quotient cells are fixed when the probe functionals are

`general_reference_action` takes as a hypothesis that the spectator derivation fixes the grid quotient
of the two creation series.  A composite whose last coarse diagonal is a singleton has a physical cut
before its last grid position `M p`, so its profile restricts to the leading window of exactly `M`
complete periods (`restrict_AB`, `restrict_BA`).  On that window `Rational.grid_unknowns_coarse_contact`
applies: the quotient cells are constants of the derivation as soon as the derivation fixes the
functionals of the probe at the contact positions of the profile (its coefficients at the absent
columns and its products with the raw series at the extra rows).  Those are the probe functionals that
the paper writes `d_j = y_j / c_j` and holds fixed.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix PeriodicModule Rational

section Positions

variable {p M n kk : ℕ}

theorem absentColumns_restrict {C' : Type*} [Fintype C'] [DecidableEq C']
    (cols : C' ↪ Fin (n + 1)) (Cs : Finset ℕ) (hMp : M * p = kk + 1) :
    absentColumns (d := kk) p M Cs (restrictCols cols (kk + 1)) =
      absentColumns (d := n) p M Cs cols := by
  classical
  ext ⟨j, r⟩
  simp only [absentColumns, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨hz, hne, hnot, hres⟩
    refine ⟨hz, hne, fun ⟨c, hc⟩ => hnot ?_, hres⟩
    have hlt : j * p + r < kk + 1 := by
      rw [← hMp]; nlinarith [hz.1, hz.2]
    exact ⟨⟨c, by rw [hc]; exact hlt⟩, hc⟩
  · rintro ⟨hz, hne, hnot, hres⟩
    exact ⟨hz, hne, fun ⟨c, hc⟩ => hnot ⟨c.1, hc⟩, hres⟩

theorem extraRows_restrict {I' : Type*} [Fintype I'] [DecidableEq I']
    (rows : I' ↪ Fin (n + 1)) (Is : Finset ℕ) (hMp : M * p = kk + 1) :
    extraRows (d := kk) p M Is (restrictRows rows (kk + 1)) =
      extraRows (d := n) p M Is rows := by
  classical
  ext ⟨j, r⟩
  simp only [extraRows, mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨hz, ⟨c, hc⟩, hr⟩
    exact ⟨hz, ⟨c.1, hc⟩, hr⟩
  · rintro ⟨hz, ⟨c, hc⟩, hr⟩
    have hlt : j * p + r < kk + 1 := by
      rw [← hMp]; nlinarith [hz.1, hz.2]
    exact ⟨hz, ⟨⟨c, by rw [hc]; exact hlt⟩, hc⟩, hr⟩

end Positions

section Action

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}

/-- **The reference action of a composite against a composite of the same span, with the quotient cells
derived.**  As `general_reference_action`, but the hypothesis that the spectator derivation fixes the
grid quotient is replaced by the constancy, under `δ`, of the functionals of the probe at the contact
positions of the profile (`hcF`, `hdF`), and a physical cut of the first composite at `span D · p`. -/
theorem general_reference_action_contact (c : SelectedCoordinate X hX) {ω : MarkedInner}
    (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D₁ D₂ : Diagram}
    (hD₁ : IsConnectedSkew D₁) (hD₂ : IsConnectedSkew D₂) (hspan : span D₁ = span D₂)
    {n₁ n₂ d : ℕ} (P₁ : CornerGluing.Profile n₁) (P₂ : CornerGluing.Profile n₂) (u₁ u₂ : ℤ × ℤ)
    (hP₁ : ω.compose D₁ = CornerGluing.translate u₁ P₁.cells)
    (hP₂ : ω.compose D₂ = CornerGluing.translate u₂ P₂.cells)
    (hd₁ : (d : ℤ) = (span P₁.cells : ℤ)) (hd₂ : (d : ℤ) = (span P₂.cells : ℤ))
    (rows₁ cols₁ : Fin n₁ ↪ Fin (d + 1)) (rows₂ cols₂ : Fin n₂ ↪ Fin (d + 1))
    (hr₁ : ∀ i, ((rows₁ i).val : ℤ) = P₁.xi i.succ)
    (hc₁ : ∀ i, ((cols₁ i).val : ℤ) = P₁.zeta i.castSucc)
    (hr₂ : ∀ i, ((rows₂ i).val : ℤ) = P₂.xi i.succ)
    (hc₂ : ∀ i, ((cols₂ i).val : ℤ) = P₂.zeta i.castSucc)
    (B₁ : Matrix (Fin n₁) (Fin n₁) (OtherField c.top))
    (B₂ : Matrix (Fin n₂) (Fin n₂) (OtherField c.top))
    (hAB₁ : (residuePhysicalRawMatrix c (d + 1)).submatrix rows₁ cols₁ * B₁ = 1)
    (hBA₁ : B₁ * (residuePhysicalRawMatrix c (d + 1)).submatrix rows₁ cols₁ = 1)
    (hAB₂ : (residuePhysicalRawMatrix c (d + 1)).submatrix rows₂ cols₂ * B₂ = 1)
    (hBA₂ : B₂ * (residuePhysicalRawMatrix c (d + 1)).submatrix rows₂ cols₂ = 1)
    (hcutp : HasPhysicalSquareCutBefore (ω.compose D₁) ω.period.toNat)
    (hcutM₁ : HasPhysicalSquareCutBefore (ω.compose D₁) (span D₁ * ω.period.toNat))
    (hcutM₂ : HasPhysicalSquareCutBefore (ω.compose D₂) (span D₁ * ω.period.toNat))
    {k : ℕ} (hKle : k + 1 ≤ span D₁ * ω.period.toNat)
    (hcut₁ : HasPhysicalSquareCutBefore (ω.compose D₁) (k + 1))
    (hcut₂ : HasPhysicalSquareCutBefore (ω.compose D₂) (k + 1))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top))
    (hcF : ∀ j r, (j, r) ∈ absentColumns (d := d) ω.period.toNat (span D₁)
        ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1)
        cols₁ → ∀ m, m ≤ j →
      δ (columnCoefficients (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)) (m * ω.period.toNat + r)) = 0)
    (hdF : ∀ j r, (j, r) ∈ extraRows (d := d) ω.period.toNat (span D₁)
        ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1)
        rows₁ → ∀ m, m ≤ j →
      δ (rawProdCoeff (residuePhysicalLetters c)
        (columnCoefficients (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
          (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)))
        (m * ω.period.toNat + r)) = 0) :
    let H := residuePhysicalRawMatrix c (d + 1)
    let v : Fin (d + 1) → OtherField c.top := fun j => δ (residuePhysicalLetters c j.val)
    ∀ i : Fin (d + 1), i.val < k + 1 →
      (normalizedInverse (physicalCapGauge H rows₁ cols₁ B₁
          (profile_cols_zero_absent P₁ cols₁ hc₁)) (embeddedNegativeInverse rows₁ cols₁ B₁) *ᵥ v) i =
        (normalizedInverse (physicalCapGauge H rows₂ cols₂ B₂
          (profile_cols_zero_absent P₂ cols₂ hc₂)) (embeddedNegativeInverse rows₂ cols₂ B₂) *ᵥ v) i := by
  intro H v i hi
  classical
  let raw := residuePhysicalLetters c
  have hpos := hω.period_pos
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hp0 : 0 < ω.period.toNat := by omega
  have hDpos : 0 < span D₁ := by
    have := span_pos hD₁
    exact_mod_cast this
  have hF₁ : IsConnectedSkew (ω.compose D₁) := hω.isConnectedSkew_compose hD₁
  have hsp₁ : span P₁.cells = span (ω.compose D₁) := by
    rw [hP₁]; exact (CornerGluing.span_translate u₁).symm
  have hw₁ : ∀ k : ℤ, 0 ≤ k → k ≤ (span P₁.cells : ℤ) →
      Xw P₁.cells k = Xw (ω.compose D₁) k ∧ Yw P₁.cells k = Yw (ω.compose D₁) k := by
    intro k h0 h2
    rw [hP₁]
    have := words_translate_closed P₁.isConnectedSkew_cells u₁ h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  have hpS : ω.period ≤ (span P₁.cells : ℤ) := by
    rw [hsp₁, MarkedInner.span_compose hD₁ hω]
    have hs := span_pos hD₁
    have hw : (0 : ℤ) ≤ ω.width := by positivity
    have := mul_le_mul_of_nonneg_right hs hω.period_pos.le
    push_cast
    nlinarith
  have hAinv := first_window_invertible hω P₁ u₁ hP₁ hD₁ (by rw [hsp₁]) hpS raw rows₁ cols₁
    hr₁ hc₁ B₁ hAB₁ hcutp
  obtain ⟨hcolA, hrowA⟩ := general_mark_flags_t hω hph hp hD₁ P₁
    (fun k h0 h2 => (hw₁ k h0 h2).1) (fun k h0 h2 => (hw₁ k h0 h2).2) hsp₁ hd₁ rows₁ cols₁ hr₁ hc₁
  have hg₀ := general_solution_shared_sets hω hph hp hD₁ hD₂ hspan P₂ u₂ hP₂ hd₂ raw rows₂ cols₂
    hr₂ hc₂ B₂ hAB₂
  have h0₁ := profile_cols_zero_absent P₁ cols₁ hc₁
  have h0₂ := profile_cols_zero_absent P₂ cols₂ hc₂
  have h0g := Rational.creation_const_one raw rows₂ cols₂ B₂ h0₂
  have h0g₁ := Rational.creation_const_one raw rows₁ cols₁ B₁ h0₁
  obtain ⟨kk, hkk⟩ : ∃ kk, span D₁ * ω.period.toNat = kk + 1 :=
    ⟨span D₁ * ω.period.toNat - 1, by have := Nat.mul_pos hDpos hp0; omega⟩
  have hdZ : (d : ℤ) = (span D₁ : ℤ) * ω.period + ω.width := by
    rw [hd₁, hsp₁, MarkedInner.span_compose hD₁ hω]
  have hKd : kk + 1 ≤ d + 1 := by
    have h1 : ((kk + 1 : ℕ) : ℤ) = (span D₁ : ℤ) * ω.period := by
      rw [← hkk]; push_cast; rw [hpcast]
    have hw : (0 : ℤ) ≤ ω.width := by positivity
    have : ((kk + 1 : ℕ) : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := by push_cast at h1 ⊢; omega
    exact_mod_cast this
  have hs₁M := original_profile_flags_at_physical_cut P₁ u₁ hP₁ (kk + 1) (hkk ▸ hcutM₁) rows₁ cols₁
    hr₁ hc₁
  have hN₁M := residue_embedded_inverse_has_cut c rows₁ cols₁ B₁ (kk + 1) hs₁M hAB₁ hBA₁
  have hAB' := restrict_AB (K := kk + 1) raw rows₁ cols₁ B₁ hAB₁
  have hBA' := restrict_BA (K := kk + 1) raw rows₁ cols₁ B₁ hBA₁ hN₁M
  have hI : ∀ i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1), i < ω.period.toNat :=
    fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hC : ∀ c' ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1), 1 ≤ c' ∧ c' < ω.period.toNat := fun c' hc' =>
    ⟨(Finset.mem_filter.mp hc').2.1, Finset.mem_range.mp (Finset.mem_filter.mp hc').1⟩
  have hcol' : ∀ k' : Fin (kk + 1), k' ∈ Set.range (restrictCols cols₁ (kk + 1)) →
      k'.val < span D₁ * ω.period.toNat → k'.val % ω.period.toNat = 0 ∨
        k'.val % ω.period.toNat ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
          1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) := by
    intro k' ⟨j, hj⟩ hk'
    exact hcolA ⟨k'.val, by omega⟩ ⟨j.1, Fin.ext (by
      have h : ((restrictCols cols₁ (kk + 1)) j).val = k'.val := congrArg Fin.val hj
      exact h)⟩ hk'
  have hrow' : ∀ j, j < span D₁ → ∀ i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1), ∃ r' : {i : Fin n₁ // (rows₁ i).val < kk + 1},
      (restrictRows rows₁ (kk + 1) r').val = j * ω.period.toNat + i := by
    intro j hj i hi
    obtain ⟨r', hr'⟩ := hrowA j hj i hi
    have hip := hI i hi
    have hlt : (rows₁ r').val < kk + 1 := by
      rw [hr', ← hkk]
      nlinarith
    exact ⟨⟨r', hlt⟩, hr'⟩
  have hder : IsDer (K := OtherField c.top) (fun x => δ x) :=
    ⟨fun a b => δ.map_add a b, fun a b => by simpa [smul_eq_mul] using δ.leibniz a b⟩
  have hg0 : δ (columnCoefficients (creationColumn
      (embeddedNegativeInverse (restrictRows rows₁ (kk + 1)) (restrictCols cols₁ (kk + 1))
        (restrictB rows₁ cols₁ (kk + 1) B₁)) (Shields.toeplitzLower raw (kk + 1)) (Pi.single 0 1))
      0) = 0 := by
    rw [restrict_creation raw hKd rows₁ cols₁ B₁ hN₁M 0 (by omega), h0g₁]
    exact Derivation.map_one_eq_zero δ
  obtain ⟨U, hU0, hU, hUδ⟩ := grid_unknowns_coarse_contact (K := OtherField c.top) hder raw
    (restrictRows rows₁ (kk + 1)) (restrictCols cols₁ (kk + 1)) (restrictB rows₁ cols₁ (kk + 1) B₁)
    hAB' hBA' hp0 hDpos hkk.symm hI hC hAinv hcol' hrow' (isSolution_mono hg₀ le_rfl) h0g
    (by
      intro j r hjr m hm
      rw [absentColumns_restrict cols₁ _ hkk] at hjr
      exact hcF j r hjr m hm)
    (by
      intro j r hjr m hm
      rw [extraRows_restrict rows₁ _ hkk] at hjr
      exact hdF j r hjr m hm)
    hg0
  have hb0 : gridSeries ω.period.toNat U 0 = 1 := by
    rw [gridSeries_zero hp0, hU0]
    rw [restrict_creation raw hKd rows₁ cols₁ B₁ hN₁M 0 (by omega)]
    exact h0g₁
  have hbK : ∀ m < k + 1,
      columnCoefficients (creationColumn (embeddedNegativeInverse rows₁ cols₁ B₁)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)) m =
      Shields.convCoeff (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows₂ cols₂ B₂) (residuePhysicalRawMatrix c (d + 1))
        (Pi.single 0 1))) (gridSeries ω.period.toNat U) m := by
    intro m hm
    have hmM : m < kk + 1 := by omega
    have e1 := restrict_creation raw hKd rows₁ cols₁ B₁ hN₁M m hmM
    have h1 := hU m (by omega)
    have h2 := shift_sum_eq_conv hp0 U (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₂ cols₂ B₂) (Shields.toeplitzLower raw (d + 1))
      (Pi.single 0 1))) (k := m) (M := span D₁) (by omega)
    exact e1.symm.trans (h1.trans h2)
  have hfixU : ∀ m < k + 1, δ (gridSeries ω.period.toNat U m) = 0 := by
    intro m hm
    unfold gridSeries
    split_ifs with hdv
    · apply hUδ
      have : m < span D₁ * ω.period.toNat := by omega
      exact (Nat.div_lt_iff_lt_mul hp0).mpr this
    · exact Derivation.map_zero δ
  have hs₁ := original_profile_flags_at_physical_cut P₁ u₁ hP₁ (k + 1) hcut₁ rows₁ cols₁ hr₁ hc₁
  have hs₂ := original_profile_flags_at_physical_cut P₂ u₂ hP₂ (k + 1) hcut₂ rows₂ cols₂ hr₂ hc₂
  have hN₁ := residue_embedded_inverse_has_cut c rows₁ cols₁ B₁ (k + 1) hs₁ hAB₁ hBA₁
  have hN₂ := residue_embedded_inverse_has_cut c rows₂ cols₂ B₂ (k + 1) hs₂ hAB₂ hBA₂
  have hKd' : k + 1 ≤ d + 1 := by omega
  exact reference_action_prefix c hKd' rows₁ cols₁ B₁ rows₂ cols₂ B₂ h0₁ h0₂ hAB₁ hBA₁ hAB₂ hBA₂
    hN₁ hN₂ δ (gridSeries ω.period.toNat U) hb0 hfixU hbK i hi

end Action

end SkewRestorationBash
