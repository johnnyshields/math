/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkReferenceContact
import SkewRestorationBash.GeneralMarkContactWords
import SkewRestorationBash.GridAllDer1
import SkewRestorationBash.Exit.MultipleShortProbes
import SkewRestorationBash.SameChildAuxiliaryReference

/-!
# The reference action of a composite against its row probe, from the spectator alone

`general_reference_action_contact` takes the constancy of the probe functionals at the contact
positions as hypotheses.  Here they are derived: the spectator derivation fixes the letters below the
period, the low generators of span below the period, and the coarse generators `y_m` of the short row
probes (`SpectatorLow`, `hy`), and the grid unknowns of the composite against its row probe are fixed
by it (`Rational.grid_unknowns_general_der₁`).  The remaining inputs are structural: the physical
cuts of the two composites and the row probe's inverse.
-/

open scoped Matrix
open Finset

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix PeriodicModule Rational

section Action

variable {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}

set_option maxHeartbeats 600000 in
/-- **The reference action of a composite against its row probe, from a lawful spectator.**  `D₂` is
the horizontal row of the span of `D₁`, so the second composite is the native row probe. -/
theorem general_reference_action_der (c : SelectedCoordinate X hX) {ω : MarkedInner}
    (hω : ω.IsLegal) {s t : ℤ} (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D₁ : Diagram}
    (hD₁ : IsConnectedSkew D₁)
    {n₁ n₂ d : ℕ} (P₁ : CornerGluing.Profile n₁) (P₂ : CornerGluing.Profile n₂) (u₁ u₂ : ℤ × ℤ)
    (hP₁ : ω.compose D₁ = CornerGluing.translate u₁ P₁.cells)
    (hP₂ : ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ)) = CornerGluing.translate u₂ P₂.cells)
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
    (hcutp₂ : HasPhysicalSquareCutBefore (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ)))
      ω.period.toNat)
    (hcutM₁ : HasPhysicalSquareCutBefore (ω.compose D₁) (span D₁ * ω.period.toNat))
    {k : ℕ} (hKle : k + 1 ≤ span D₁ * ω.period.toNat)
    (hcut₁ : HasPhysicalSquareCutBefore (ω.compose D₁) (k + 1))
    (hcut₂ : HasPhysicalSquareCutBefore (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) (k + 1))
    (hper : ω.period ≤ (c.top : ℤ))
    (δ : Derivation ℚ (OtherField c.top) (OtherField c.top)) (hsp : SpectatorLow c ω.period δ)
    (hy : ∀ (m : ℕ) (hm : 0 < m), m < span D₁ → δ
      (c.residueMap ((SkewRibbonPeriod.toCornerMark ω).modifiedGenerator
        (SkewRibbonPeriod.toCornerMark_isLegal hω) ⟨m, hm⟩)) = 0) :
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
  have hD₂ : IsConnectedSkew (rowCells 0 ((span D₁ : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by exact_mod_cast hDpos)
  have hspan : span D₁ = span (rowCells 0 ((span D₁ : ℕ) : ℤ)) :=
    SkewMarkedFactor.span_rowCells'.symm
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
  have h0₁ := profile_cols_zero_absent P₁ cols₁ hc₁
  have h0₂ := profile_cols_zero_absent P₂ cols₂ hc₂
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
  have hsp₂ : span P₂.cells = span (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) := by
    rw [hP₂]; exact (CornerGluing.span_translate u₂).symm
  have hw₂ : ∀ k : ℤ, 0 ≤ k → k ≤ (span P₂.cells : ℤ) →
      Xw P₂.cells k = Xw (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) k ∧
        Yw P₂.cells k = Yw (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) k := by
    intro k h0 h2
    rw [hP₂]
    have := words_translate_closed P₂.isConnectedSkew_cells u₂ h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨hcolB, hrowB⟩ := general_mark_flags_t hω hph hp hD₂ P₂
    (fun k h0 h2 => (hw₂ k h0 h2).1) (fun k h0 h2 => (hw₂ k h0 h2).2) hsp₂ hd₂ rows₂ cols₂ hr₂ hc₂
  have hfilt : ∀ i ∈ Finset.range ω.period.toNat,
      Xw (ω.compose D₁) (i : ℤ) = Xw (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) (i : ℤ) ∧
      Yw (ω.compose D₁) (i : ℤ) = Yw (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) (i : ℤ) := by
    intro i hi
    have hi' := Finset.mem_range.mp hi
    exact first_period_words_eq hω hph hp hD₁ hD₂ hspan (k := (i : ℤ)) (by positivity)
      (by rw [← hpcast]; exact_mod_cast hi')
  have hfX : ((Finset.range ω.period.toNat).filter fun i : ℕ =>
      1 ≤ i ∧ Xw (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) (i : ℤ) = 1) =
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1) :=
    Finset.filter_congr fun i hi => by rw [(hfilt i hi).1]
  have hfY : ((Finset.range ω.period.toNat).filter fun i : ℕ =>
      1 ≤ i ∧ Yw (ω.compose (rowCells 0 ((span D₁ : ℕ) : ℤ))) (i : ℤ) = 1) =
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) :=
    Finset.filter_congr fun i hi => by rw [(hfilt i hi).2]
  rw [← hspan, hfY] at hcolB
  rw [← hspan, hfX] at hrowB
  have hs₂p := original_profile_flags_at_physical_cut P₂ u₂ hP₂ ω.period.toNat hcutp₂ rows₂ cols₂
    hr₂ hc₂
  have hN₂p := residue_embedded_inverse_has_cut c rows₂ cols₂ B₂ ω.period.toNat hs₂p hAB₂ hBA₂
  have hder : IsDer (K := OtherField c.top) (fun x => δ x) := der_isDer δ
  have hraw : ∀ k < ω.period.toNat, δ (residuePhysicalLetters c k) = 0 := fun k hk =>
    hsp.1 k (by rw [← hpcast]; exact_mod_cast hk)
  have hpd : ω.period.toNat ≤ d + 1 := by
    have hw : (0 : ℤ) ≤ ω.width := by positivity
    have : ((ω.period.toNat : ℕ) : ℤ) ≤ ((d + 1 : ℕ) : ℤ) := by
      push_cast; rw [hpcast, hdZ]
      have := mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ span D₁ by exact_mod_cast hDpos)
        hpos.le
      nlinarith
    exact_mod_cast this
  have hlow : ∀ r, r < ω.period.toNat → δ (columnCoefficients
      (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) r) = 0 := by
    refine hlow_of_fin hder hpd _ ?_
    exact auxiliary_probe_low_coefficients_fixed c rows₂ cols₂ B₂ δ hraw hAB₂ hBA₂ hN₂p
  have hlowprod : ∀ r, r < ω.period.toNat → δ (rawProdCoeff raw (columnCoefficients
      (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1))) r) = 0 := fun r hr =>
    auxiliary_probe_low_samples_fixed c rows₂ cols₂ B₂ δ hraw hAB₂ hBA₂ hN₂p r hr
  have hkkZ : ((kk + 1 : ℕ) : ℤ) = (span D₁ : ℤ) * ω.period := by
    rw [← hkk]; push_cast; rw [hpcast]
  have hwn : (0 : ℤ) ≤ ω.width := by positivity
  have hcast (q r : ℕ) : (((q * ω.period.toNat + r : ℕ)) : ℤ) = (q : ℤ) * ω.period + r := by
    push_cast; rw [hpcast]
  have hpos3 : ∀ q r : ℕ, 1 ≤ q → q < span D₁ → r < ω.period.toNat →
      (0 : ℤ) < ((q * ω.period.toNat + r : ℕ) : ℤ) ∧
        ((q * ω.period.toNat + r : ℕ) : ℤ) < (span P₁.cells : ℤ) ∧
        ((q * ω.period.toNat + r : ℕ) : ℤ) < (span P₂.cells : ℤ) := by
    intro q r hq hqM hr
    have h1 : ((q * ω.period.toNat + r : ℕ) : ℤ) < ((kk + 1 : ℕ) : ℤ) := by
      rw [← hkk]
      have : q * ω.period.toNat + r < span D₁ * ω.period.toNat := by nlinarith
      exact_mod_cast this
    have h0 : 0 < q * ω.period.toNat + r := by
      have := Nat.mul_pos (by omega : 0 < q) hp0; omega
    refine ⟨by exact_mod_cast h0, ?_, ?_⟩
    · rw [← hd₁]; push_cast at h1 hkkZ ⊢; omega
    · rw [← hd₂]; push_cast at h1 hkkZ ⊢; omega
  set Iset : Finset ℕ := ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1) with hIset
  set Cset : Finset ℕ := ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) with hCset
  have hext : ∀ j r, (j, r) ∈ extraRows (d := kk) ω.period.toNat (span D₁) Iset
        (restrictRows rows₁ (kk + 1)) →
      ∀ m, 1 ≤ m → m ≤ j → ¬ (∃ i, (rows₂ i).val = m * ω.period.toNat + r) →
      (((r : ℤ) = s ∧ (ω.case = .a ∨ ω.case = .c)) ∨
        ((r : ℤ) = t ∧ (ω.case = .b ∨ ω.case = .c))) := by
    intro j r hjr m hm1 hmj hnorow
    rw [extraRows_restrict rows₁ _ hkk] at hjr
    simp only [extraRows, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
    obtain ⟨⟨hjM, hr⟩, ⟨i, hi⟩, -⟩ := hjr
    by_cases hs : (r : ℤ) ∈ holesB ω.case s t
    · exact holesB_cases hs
    · exfalso
      apply hnorow
      obtain ⟨hj0, hj1, hj2⟩ := hpos3 j r (by omega) hjM hr
      obtain ⟨hm0, hm1', hm2⟩ := hpos3 m r hm1 (by omega) hr
      have hX₁P : Xw P₁.cells ((j * ω.period.toNat + r : ℕ) : ℤ) = 1 :=
        ((original_profile_proper_flag_words P₁ hj0 hj1).1).mp ⟨i, by
          have := hr₁ i; rw [hi] at this; exact this.symm⟩
      have hX₁ : Xw (ω.compose D₁) ((j : ℤ) * ω.period + r) = 1 := by
        rw [← hcast j r, ← (hw₁ _ hj0.le hj1.le).1]; exact hX₁P
      have hX₂ := word_row_of_not_slot hω hph hp hD₁ hD₂ hspan hm1 hmj hjM hr hX₁ hs
      have hX₂P : Xw P₂.cells ((m * ω.period.toNat + r : ℕ) : ℤ) = 1 := by
        rw [(hw₂ _ hm0.le hm2.le).1, hcast m r]; exact hX₂
      obtain ⟨i', hi'⟩ := ((original_profile_proper_flag_words P₂ hm0 hm2).1).mpr hX₂P
      refine ⟨i', ?_⟩
      have := hr₂ i'
      change P₂.xi i'.succ = _ at hi'
      rw [hi'] at this
      exact_mod_cast this
  have hcabs : ∀ j r, (j, r) ∈ absentColumns (d := kk) ω.period.toNat (span D₁) Cset
        (restrictCols cols₁ (kk + 1)) → ∀ m, 1 ≤ m → m ≤ j →
      (((r : ℤ) = t ∧ (ω.case = .a ∨ ω.case = .d)) ∨
        ((r : ℤ) = s ∧ (ω.case = .b ∨ ω.case = .d)) ∨
        ((r : ℤ) ∉ holesA ω.case s t ∧
          Yw ω.E (natPos ω.period (span D₁ : ℤ) ((m * ω.period.toNat + r : ℕ) : ℤ)) = 0)) := by
    intro j r hjr m hm1 hmj
    rw [absentColumns_restrict cols₁ _ hkk] at hjr
    simp only [absentColumns, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hjr
    obtain ⟨⟨hjM, hr⟩, hne, hnc, -⟩ := hjr
    by_cases hA : (r : ℤ) ∈ holesA ω.case s t
    · rcases holesA_cases hA with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨hA, ?_⟩)
      obtain ⟨hj0, hj1, hj2⟩ := hpos3 j r (by omega) hjM hr
      have hk0 : 0 < j * ω.period.toNat + r := by exact_mod_cast hj0
      have hnY : Yw P₁.cells ((j * ω.period.toNat + r : ℕ) : ℤ) ≠ 1 := fun h =>
        hnc ((profile_col_at_iff P₁ cols₁ hc₁ hk0 hj1).mpr h)
      have hY : Yw (ω.compose D₁) ((j : ℤ) * ω.period + r) = 0 := by
        rw [← hcast j r, ← (hw₁ _ hj0.le hj1.le).2]
        rcases Yw_bit P₁.isConnectedSkew_cells hj0.le hj1.le with h | h
        · exact h
        · exact absurd h hnY
      exact word_col_native_zero hω hph hp hD₁ hm1 hmj hjM hr hY hA
  -- the embeddings of the probe on its board
  have htop₂ : (span P₂.cells : ℤ) = P₂.xi 0 := by
    change (CornerGluing.span P₂.cells : ℤ) = _
    rw [P₂.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
  obtain ⟨R₀, C₀, hR₀, hC₀⟩ := profile_embeddings P₂ (d₀ := d) (by
    rw [← htop₂, ← hd₂]; push_cast; omega)
  have hrows₀ : rows₂ = (Fin.succEmb n₂).trans R₀ := Function.Embedding.ext fun i => Fin.ext (by
    show (rows₂ i).val = (R₀ i.succ).val
    have : ((rows₂ i).val : ℤ) = ((R₀ i.succ).val : ℤ) := (hr₂ i).trans (hR₀ i.succ).symm
    exact_mod_cast this)
  have hcols₀ : cols₂ = Fin.castSuccEmb.trans C₀ := Function.Embedding.ext fun i => Fin.ext (by
    show (cols₂ i).val = (C₀ i.castSucc).val
    have : ((cols₂ i).val : ℤ) = ((C₀ i.castSucc).val : ℤ) := (hc₂ i).trans (hC₀ i.castSucc).symm
    exact_mod_cast this)
  have hQ : ∃ v, P₂.cells = translate v (nativeRowProbe ω (span D₁)) := by
    refine ⟨-u₂, ?_⟩
    have key : ∀ S : Diagram, SkewGluing.translate (-u₂) (SkewGluing.translate u₂ S) = S := by
      intro S
      rw [SkewGluing.translate_translate, neg_add_cancel, SkewGluing.translate_zero]
    have hP₂' : nativeRowProbe ω (span D₁) = SkewGluing.translate u₂ P₂.cells := hP₂
    rw [hP₂']
    exact (key _).symm
  have hdd₀ : span D₁ * ω.period.toNat ≤ d + 1 := by rw [hkk]; exact hKd
  obtain ⟨U, hU0, hU, hUδ⟩ := grid_unknowns_general_der₁ (ω := ω) hω hph hp c hper δ hsp
    (D := d) (d := kk) (d₀ := d) (I1 := Fin n₁) (C1 := Fin n₁)
    (J1 := {i : Fin n₁ // (rows₁ i).val < kk + 1}) (D1 := {j : Fin n₁ // (cols₁ j).val < kk + 1})
    rows₁ cols₁ B₁ hAB₁ (restrictRows rows₁ (kk + 1)) (restrictCols cols₁ (kk + 1))
    (restrictB rows₁ cols₁ (kk + 1) B₁) hAB' hBA' (by omega)
    (fun j => ⟨j.1, rfl⟩) (fun i hi => ⟨⟨i, by omega⟩, rfl⟩)
    (by
      rintro ⟨j, hj⟩
      have h1 : (cols₁ j.1).val = 0 := by
        have := congrArg Fin.val hj
        rw [Fin.val_zero] at this
        exact this
      exact h0₁ ⟨j.1, Fin.ext (by rw [Fin.val_zero]; exact h1)⟩)
    (p := ω.period.toNat) hpcast (I := Iset) (C := Cset) (M := span D₁) hDpos hkk.symm hI hC hAinv
    hcol' hrow' (r₀ := n₂) P₂ hQ hdd₀ R₀ C₀ hR₀ hC₀ rows₂ cols₂ hrows₀ hcols₀ B₂ hAB₂
    hcolB hrowB hlow hlowprod hext hcabs (short_probe_data c hω hper hdd₀) hy
  have hb0 : gridSeries ω.period.toNat U 0 = 1 := by
    rw [gridSeries_zero hp0, hU0]
  have hbK : ∀ m < k + 1,
      columnCoefficients (creationColumn (embeddedNegativeInverse rows₁ cols₁ B₁)
        (residuePhysicalRawMatrix c (d + 1)) (Pi.single 0 1)) m =
      Shields.convCoeff (columnCoefficients (creationColumn
        (embeddedNegativeInverse rows₂ cols₂ B₂) (residuePhysicalRawMatrix c (d + 1))
        (Pi.single 0 1))) (gridSeries ω.period.toNat U) m := by
    intro m hm
    have h1 := hU m (by omega)
    have h2 := shift_sum_eq_conv hp0 U (columnCoefficients (creationColumn
      (embeddedNegativeInverse rows₂ cols₂ B₂) (Shields.toeplitzLower raw (d + 1))
      (Pi.single 0 1))) (k := m) (M := span D₁) (by omega)
    exact h1.trans h2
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
  have h0₂ := profile_cols_zero_absent P₂ cols₂ hc₂
  exact reference_action_prefix c hKd' rows₁ cols₁ B₁ rows₂ cols₂ B₂ h0₁ h0₂ hAB₁ hBA₁ hAB₂ hBA₂
    hN₁ hN₂ δ (gridSeries ω.period.toNat U) hb0 hfixU hbK i hi

end Action

end SkewRestorationBash
