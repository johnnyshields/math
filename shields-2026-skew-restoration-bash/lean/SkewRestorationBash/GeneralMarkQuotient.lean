/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.GeneralMarkTranslated
import SkewRestorationBash.GeneralMarkFirstWindow
import SkewRestorationBash.ProbeQuotient
import SkewRestorationBash.SameChildGauge
import SkewRestorationBash.Exit.MultipleProfileQuotient
import SkewRestorationBash.GeneralMarkReference

/-!
# The grid quotient of two composites over one native module, at every legal mark

Two composites `ω ∘ D₁` and `ω ∘ D₂` of the same span share the first period of their words: off the
variable slots the words are native, and the slots read `(x_0, y_0) = (0, 1)`.  Their creation columns
solve the directional equations of one periodic module (`general_mark_coframe_solution_t`), so the
first is the second times a grid-supported unit `b`, below `span D · p`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing

/-- The words of two composites of the same span agree on the first period. -/
theorem first_period_words_eq {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D₁ D₂ : Diagram} (hD₁ : IsConnectedSkew D₁)
    (hD₂ : IsConnectedSkew D₂) (hspan : span D₁ = span D₂) {k : ℤ} (hk0 : 0 ≤ k)
    (hk : k < ω.period) :
    Xw (ω.compose D₁) k = Xw (ω.compose D₂) k ∧ Yw (ω.compose D₁) k = Yw (ω.compose D₂) k := by
  have hpos := hω.period_pos
  have hmod : k % ω.period = k := Int.emod_eq_of_lt hk0 hk
  have hs1 : (span D₁ : ℤ) ≥ 1 := by exact_mod_cast span_pos hD₁
  have hspanE (D : Diagram) (hD : IsConnectedSkew D) :
      (span (ω.compose D) : ℤ) = (span D : ℤ) * ω.period + ω.widthZ := by
    rw [MarkedInner.span_compose hD hω]; rfl
  have hw0 : 0 ≤ ω.widthZ := hω.2.2.1.1
  have hkN (D : Diagram) (hD : IsConnectedSkew D) (hsD : (span D : ℤ) ≥ 1) :
      k ≤ (span (ω.compose D) : ℤ) := by
    rw [hspanE D hD]; nlinarith
  obtain ⟨hsl1, hsl2⟩ := slot_values_initial hω hph hp hD₁
  obtain ⟨hsl3, hsl4⟩ := slot_values_initial hω hph hp hD₂
  have hs2 : (span D₂ : ℤ) ≥ 1 := by rw [← hspan]; exact hs1
  constructor
  · by_cases hs : k % ω.period ∈ holesB ω.case s t
    · rw [hmod] at hs
      rw [hsl1 k hs, hsl3 k hs]
    · have e1 := (hω.compose_native hph hp hD₁ k hk0 (hkN D₁ hD₁ hs1)).1 hs
      have e2 := (hω.compose_native hph hp hD₂ k hk0 (hkN D₂ hD₂ hs2)).1 hs
      rw [e1, e2, hspan]
  · by_cases hs : k % ω.period ∈ holesA ω.case s t
    · rw [hmod] at hs
      rw [hsl2 k hs, hsl4 k hs]
    · have e1 := (hω.compose_native hph hp hD₁ k hk0 (hkN D₁ hD₁ hs1)).2 hs
      have e2 := (hω.compose_native hph hp hD₂ k hk0 (hkN D₂ hD₂ hs2)).2 hs
      rw [e1, e2, hspan]

/-- The two closed words of a diagram are invariant under translation on `[0, span]`. -/
theorem words_translate_closed {D : Diagram} (hD : IsConnectedSkew D) (v : ℤ × ℤ) {k : ℤ}
    (h0 : 0 ≤ k) (h2 : k ≤ (span D : ℤ)) :
    Xw (translate v D) k = Xw D k ∧ Yw (translate v D) k = Yw D k := by
  rcases h0.eq_or_lt with rfl | h
  · simp [Xw_zero, Yw_zero]
  · exact ⟨SkewRibbonRecognition.Comparison.Xw_translate hD v (by omega) h2,
      SkewRibbonRecognition.Comparison.Yw_translate hD v (by omega) h2⟩

/-- **The grid quotient of the profile of one composite against the profile of another of the same
span, at every legal mark.**  Below `span D · p` the creation coefficients of the first are those of the
second convolved with a grid-supported series `b` with `b 0 = 1`.  The only input beyond the profiles is
the invertibility of the first-window block (`hA`), which `invertible'_of_cut_profile` gives from a
physical cut at the period. -/
theorem general_prefix_quotient {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D₁ D₂ : Diagram} (hD₁ : IsConnectedSkew D₁)
    (hD₂ : IsConnectedSkew D₂) (hspan : span D₁ = span D₂) {n₁ n₂ d : ℕ}
    (P₁ : CornerGluing.Profile n₁) (P₂ : CornerGluing.Profile n₂) (u₁ u₂ : ℤ × ℤ)
    (hP₁ : ω.compose D₁ = CornerGluing.translate u₁ P₁.cells)
    (hP₂ : ω.compose D₂ = CornerGluing.translate u₂ P₂.cells)
    (hd₁ : (d : ℤ) = (span P₁.cells : ℤ)) (hd₂ : (d : ℤ) = (span P₂.cells : ℤ))
    {K : Type*} [Field K] (raw : ℕ → K)
    (rows₁ cols₁ : Fin n₁ ↪ Fin (d + 1)) (rows₂ cols₂ : Fin n₂ ↪ Fin (d + 1))
    (hr₁ : ∀ i, ((rows₁ i).val : ℤ) = P₁.xi i.succ)
    (hc₁ : ∀ i, ((cols₁ i).val : ℤ) = P₁.zeta i.castSucc)
    (hr₂ : ∀ i, ((rows₂ i).val : ℤ) = P₂.xi i.succ)
    (hc₂ : ∀ i, ((cols₂ i).val : ℤ) = P₂.zeta i.castSucc)
    (B₁ : Matrix (Fin n₁) (Fin n₁) K) (B₂ : Matrix (Fin n₂) (Fin n₂) K)
    (hAB₁ : (Shields.toeplitzLower raw (d + 1)).submatrix rows₁ cols₁ * B₁ = 1)
    (hAB₂ : (Shields.toeplitzLower raw (d + 1)).submatrix rows₂ cols₂ * B₂ = 1)
    (h0₁ : 0 ∉ Set.range cols₁) (h0₂ : 0 ∉ Set.range cols₂)
    (hA : PeriodicModule.Invertible' ((Finset.range ω.period.toNat).filter fun i =>
        1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1)
      ((Finset.range ω.period.toNat).filter fun i => 1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) raw) :
    ∃ b : ℕ → K, b 0 = 1 ∧ NativeGridSupported ω.period.toNat b ∧
      ∀ m < span D₁ * ω.period.toNat,
        columnCoefficients (creationColumn (embeddedNegativeInverse rows₁ cols₁ B₁)
          (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1)) m =
        Shields.convCoeff (columnCoefficients (creationColumn
          (embeddedNegativeInverse rows₂ cols₂ B₂) (Shields.toeplitzLower raw (d + 1))
          (Pi.single 0 1))) b m := by
  have hpos := hω.period_pos
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hp0 : 0 < ω.period.toNat := by omega
  have hDpos : 0 < span D₁ := by
    have := span_pos hD₁
    exact_mod_cast this
  have hF₁ : IsConnectedSkew (ω.compose D₁) := hω.isConnectedSkew_compose hD₁
  have hF₂ : IsConnectedSkew (ω.compose D₂) := hω.isConnectedSkew_compose hD₂
  have hsp₁ : span P₁.cells = span (ω.compose D₁) := by
    rw [hP₁]; exact (CornerGluing.span_translate u₁).symm
  have hsp₂ : span P₂.cells = span (ω.compose D₂) := by
    rw [hP₂]; exact (CornerGluing.span_translate u₂).symm
  have hw₁ : ∀ k : ℤ, 0 ≤ k → k ≤ (span P₁.cells : ℤ) →
      Xw P₁.cells k = Xw (ω.compose D₁) k ∧ Yw P₁.cells k = Yw (ω.compose D₁) k := by
    intro k h0 h2
    rw [hP₁]
    have := words_translate_closed P₁.isConnectedSkew_cells u₁ h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  have hw₂ : ∀ k : ℤ, 0 ≤ k → k ≤ (span P₂.cells : ℤ) →
      Xw P₂.cells k = Xw (ω.compose D₂) k ∧ Yw P₂.cells k = Yw (ω.compose D₂) k := by
    intro k h0 h2
    rw [hP₂]
    have := words_translate_closed P₂.isConnectedSkew_cells u₂ h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  have hsol₁ := general_mark_coframe_solution_t hω hph hp hD₁ P₁
    (fun k h0 h2 => (hw₁ k h0 h2).1) (fun k h0 h2 => (hw₁ k h0 h2).2) hsp₁ hd₁ raw rows₁ cols₁
    hr₁ hc₁ B₁ hAB₁
  have hsol₂ := general_mark_coframe_solution_t hω hph hp hD₂ P₂
    (fun k h0 h2 => (hw₂ k h0 h2).1) (fun k h0 h2 => (hw₂ k h0 h2).2) hsp₂ hd₂ raw rows₂ cols₂
    hr₂ hc₂ B₂ hAB₂
  have hIe : ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₂) (i : ℤ) = 1) =
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : (i : ℤ) < ω.period := by
      have := Finset.mem_range.mp hi
      rw [← hpcast]; exact_mod_cast this
    rw [(first_period_words_eq hω hph hp hD₁ hD₂ hspan (Int.natCast_nonneg i) hi').1]
  have hCe : ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₂) (i : ℤ) = 1) =
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : (i : ℤ) < ω.period := by
      have := Finset.mem_range.mp hi
      rw [← hpcast]; exact_mod_cast this
    rw [(first_period_words_eq hω hph hp hD₁ hD₂ hspan (Int.natCast_nonneg i) hi').2]
  rw [hIe, hCe, ← hspan] at hsol₂
  have hI : ∀ i : ℕ, i ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1) → i < ω.period.toNat :=
    fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1
  have hC : ∀ c : ℕ, c ∈ ((Finset.range ω.period.toNat).filter fun i : ℕ =>
        1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) → 1 ≤ c ∧ c < ω.period.toNat := fun c hc =>
    ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_range.mp (Finset.mem_filter.mp hc).1⟩
  have h02 := Rational.creation_const_one raw rows₂ cols₂ B₂ h0₂
  have h01 := Rational.creation_const_one raw rows₁ cols₁ B₁ h0₁
  obtain ⟨U, hU0, hU⟩ := PeriodicModule.solution_eq_probe_conv hp0 hI hC hA hDpos hsol₁ hsol₂ h02
  refine ⟨gridSeries ω.period.toNat U, ?_, gridSeries_supported _ _, ?_⟩
  · rw [gridSeries_zero hp0, hU0]; exact h01
  · intro m hm
    rw [hU m hm, shift_sum_eq_conv hp0 U _ hm]

/-- **The creation column of the profile of a second composite solves the module of the first
composite's first-period lists.**  The two composites have the same span, so the first-period lists
agree (`first_period_words_eq`). -/
theorem general_solution_shared_sets {ω : MarkedInner} (hω : ω.IsLegal) {s t : ℤ}
    (hph : ω.HasPhases s t) (hp : 2 ≤ ω.period) {D₁ D₂ : Diagram} (hD₁ : IsConnectedSkew D₁)
    (hD₂ : IsConnectedSkew D₂) (hspan : span D₁ = span D₂) {n₂ d : ℕ}
    (P₂ : CornerGluing.Profile n₂) (u₂ : ℤ × ℤ)
    (hP₂ : ω.compose D₂ = CornerGluing.translate u₂ P₂.cells)
    (hd₂ : (d : ℤ) = (span P₂.cells : ℤ)) {K : Type*} [Field K] (raw : ℕ → K)
    (rows₂ cols₂ : Fin n₂ ↪ Fin (d + 1))
    (hr₂ : ∀ i, ((rows₂ i).val : ℤ) = P₂.xi i.succ)
    (hc₂ : ∀ i, ((cols₂ i).val : ℤ) = P₂.zeta i.castSucc)
    (B₂ : Matrix (Fin n₂) (Fin n₂) K)
    (hAB₂ : (Shields.toeplitzLower raw (d + 1)).submatrix rows₂ cols₂ * B₂ = 1) :
    PeriodicModule.IsSolution ω.period.toNat
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1)
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1)
      raw (span D₁)
      (columnCoefficients (creationColumn (embeddedNegativeInverse rows₂ cols₂ B₂)
        (Shields.toeplitzLower raw (d + 1)) (Pi.single 0 1))) := by
  have hpos := hω.period_pos
  have hpcast : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hpos.le
  have hsp₂ : span P₂.cells = span (ω.compose D₂) := by
    rw [hP₂]; exact (CornerGluing.span_translate u₂).symm
  have hw₂ : ∀ k : ℤ, 0 ≤ k → k ≤ (span P₂.cells : ℤ) →
      Xw P₂.cells k = Xw (ω.compose D₂) k ∧ Yw P₂.cells k = Yw (ω.compose D₂) k := by
    intro k h0 h2
    rw [hP₂]
    have := words_translate_closed P₂.isConnectedSkew_cells u₂ h0 h2
    exact ⟨this.1.symm, this.2.symm⟩
  have hsol₂ := general_mark_coframe_solution_t hω hph hp hD₂ P₂
    (fun k h0 h2 => (hw₂ k h0 h2).1) (fun k h0 h2 => (hw₂ k h0 h2).2) hsp₂ hd₂ raw rows₂ cols₂
    hr₂ hc₂ B₂ hAB₂
  have hIe : ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₂) (i : ℤ) = 1) =
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Xw (ω.compose D₁) (i : ℤ) = 1) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : (i : ℤ) < ω.period := by
      have := Finset.mem_range.mp hi
      rw [← hpcast]; exact_mod_cast this
    rw [(first_period_words_eq hω hph hp hD₁ hD₂ hspan (Int.natCast_nonneg i) hi').1]
  have hCe : ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₂) (i : ℤ) = 1) =
      ((Finset.range ω.period.toNat).filter fun i : ℕ => 1 ≤ i ∧ Yw (ω.compose D₁) (i : ℤ) = 1) := by
    apply Finset.filter_congr
    intro i hi
    have hi' : (i : ℤ) < ω.period := by
      have := Finset.mem_range.mp hi
      rw [← hpcast]; exact_mod_cast this
    rw [(first_period_words_eq hω hph hp hD₁ hD₂ hspan (Int.natCast_nonneg i) hi').2]
  rw [hIe, hCe, ← hspan] at hsol₂
  exact hsol₂

/-- A solution through `M` periods is a solution through any smaller number. -/
theorem isSolution_mono {K : Type*} [CommRing K] {p : ℕ} {I C : Finset ℕ} {raw : ℕ → K}
    {M M' : ℕ} {G : ℕ → K} (h : PeriodicModule.IsSolution p I C raw M G) (hM : M' ≤ M) :
    PeriodicModule.IsSolution p I C raw M' G :=
  ⟨fun n hn hd hm => h.1 n (lt_of_lt_of_le hn (Nat.mul_le_mul_right p hM)) hd hm,
    fun j hj i hi => h.2 j (lt_of_lt_of_le hj hM) i hi⟩

end SkewRestorationBash
