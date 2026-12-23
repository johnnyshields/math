/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.UniformMarkAdmission
import SkewRestorationBash.PhysicalRawShift
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# The two actual shared head normalizers

The absolute end windows and the admitted mark use a single orientation
of the child. Neither is inferred from an independently oriented chart.
-/

namespace SkewRestorationBash

open SkewGluing MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Equality of the actual southwest-normalized first and last `w+1`
occupied diagonals, including both absolute endpoint positions at `w=0`. -/
structure AbsoluteHeadWindows (E Z : Diagram) (w : ℕ) : Prop where
  lower : ∀ x : ℤ × ℤ, 0 ≤ content x → content x ≤ (w : ℤ) →
    (x ∈ SkewGluing.normalize E ↔ x ∈ SkewGluing.normalize Z)
  upper : ∀ x : ℤ × ℤ, (span E : ℤ) - w - 1 ≤ content x → content x ≤ (span E : ℤ) - 1 →
    (x ∈ SkewGluing.normalize E ↔ x ∈ SkewGluing.normalize Z)

/-- The finite actual lower Toeplitz normalizer of a directed head. The
original positive raws are included without turning the fixed unit into a variable. -/
noncomputable def markedHeadGauge (E : Diagram) (w : ℕ) :
    (Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)ˣ :=
  toeplitzGaugeUnit (a := fun k => positiveRawEmbedding ((cellPhysicalCoframe E).coeff k)) (w + 1)
    (by simp)

/-- Equality of the actual inclusive coframe prefix identifies the whole
normalized finite Toeplitz unit, not only its action on one column. -/
theorem marked_head_gauge_eq {E Z : Diagram} {w : ℕ}
    (h : ∀ k ≤ w, (cellPhysicalCoframe E).coeff k = (cellPhysicalCoframe Z).coeff k) :
    markedHeadGauge E w = markedHeadGauge Z w := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun k => positiveRawEmbedding ((cellPhysicalCoframe E).coeff k))
      (w + 1) i j =
    Shields.toeplitzLower (fun k => positiveRawEmbedding ((cellPhysicalCoframe Z).coeff k))
      (w + 1) i j
  by_cases he : j.val ≤ i.val
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_left he, ite_eq_left he]
    exact congrArg positiveRawEmbedding (h _ (by have := i.isLt; omega))
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_right he, ite_eq_right he]

/-- At every retained head coordinate this unit is literally the multiplier
of the actual creation solve, with the same fixed scalar unit. -/
theorem marked_head_gauge_eq_creation {D : Diagram} (hD : IsConnectedSkew D)
    {n w : ℕ} (hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hw : w ≤ n) :
    (markedHeadGauge D w : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField) =
      Shields.toeplitzLower (wholeCreationCoefficients (cellProfile D).2 hTop) (w + 1) := by
  apply Matrix.ext
  intro i j
  change Shields.toeplitzLower (fun k => positiveRawEmbedding ((cellPhysicalCoframe D).coeff k))
      (w + 1) i j =
    Shields.toeplitzLower (wholeCreationCoefficients (cellProfile D).2 hTop) (w + 1) i j
  by_cases he : j.val ≤ i.val
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_left he, ite_eq_left he]
    have hk : i.val - j.val < n + 1 := by have := i.isLt; omega
    have h := whole_creation_coefficients_eq (cellProfile D).2 hTop ⟨i.val - j.val, hk⟩
    rw [(no_tail_intrinsic_coframe_pair D hD).1, Polynomial.coeff_map] at h
    exact h.symm
  · rw [Shields.toeplitzLower_apply, Shields.toeplitzLower_apply, ite_eq_right he, ite_eq_right he]

private theorem windows_of_literal_head {ω : MarkedInner} (hω : ω.IsLegal) {Z : Diagram}
    {u : ℤ × ℤ} (hZ : Z = SkewGluing.translate u ω.E) (hpos : 0 < ω.width) :
    MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Z) 0 (span ω.E) ω.width := by
  have h := hω.1.1
  have hn : SkewGluing.normalize Z = SkewGluing.normalize ω.E := by
    rw [hZ, normalize_translate h.2.1]
  have hsep : 2 * ω.width < span ω.E := by
    have he := hω.1.span_eq
    have hw := hω.2.2.1.2
    exact_mod_cast (show (2 : ℤ) * (ω.width : ℤ) < (span ω.E : ℤ) by omega)
  rw [hn]
  exact ⟨isConnectedSkew_normalize h, isConnectedSkew_normalize h,
    sw_normalize_eq h, sw_normalize_eq h, span_normalize _, span_normalize _, hpos, hsep,
    fun _ _ _ => Iff.rfl, fun _ _ _ => by rw [SkewGluing.translate_zero], by simp [content]⟩

private theorem zero_absolute_windows {E Z : Diagram} (hE : IsConnectedSkew E)
    (hZ : IsConnectedSkew Z) (hSchur : cellSchur E = cellSchur Z) :
    AbsoluteHeadWindows E Z 0 := by
  have hEn := isConnectedSkew_normalize hE
  have hZn := isConnectedSkew_normalize hZ
  have hES := sw_normalize_eq hE
  have hZS := sw_normalize_eq hZ
  have hNE := coequal_normalized_ne hE hZ hSchur
  have hspan := span_eq_of_cellSchur_eq hE hZ hSchur
  have hminE : minContent (SkewGluing.normalize E) = 0 := by
    have he := content_sw hEn.2.1
    rw [hES] at he
    simpa [content] using he.symm
  have hminZ : minContent (SkewGluing.normalize Z) = 0 := by
    have hz := content_sw hZn.2.1
    rw [hZS] at hz
    simpa [content] using hz.symm
  have hmaxE := maxContent_normalize hE
  have hmaxZ : maxContent (SkewGluing.normalize Z) = (span E : ℤ) - 1 := by
    rw [maxContent_normalize hZ, ← hspan]
  constructor
  · intro x hx₀ hx₁
    have hx : content x = 0 := by omega
    constructor
    · intro he
      rw [eq_sw_of_content hEn he (hx.trans hminE.symm), hES, ← hZS]
      exact sw_mem hZn.2.1
    · intro hz
      rw [eq_sw_of_content hZn hz (hx.trans hminZ.symm), hZS, ← hES]
      exact sw_mem hEn.2.1
  · intro x hx₀ hx₁
    have hx : content x = (span E : ℤ) - 1 := by omega
    constructor
    · intro he
      rw [eq_ne_of_content hEn he (hx.trans hmaxE.symm), hNE]
      exact ne_mem hZn.2.1
    · intro hz
      rw [eq_ne_of_content hZn hz (hx.trans hmaxZ.symm), ← hNE]
      exact ne_mem hEn.2.1

private theorem actual_positive_shared_windows {n : ℕ} (hJ : JointPackage n)
    {F Y : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y) (hpos : 0 < χ.ω.width) :
    ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Z)
        0 (span χ.ω.E) χ.ω.width := by
  have hω := hχ.1.2.2.2
  rcases nondividing_fork hJ hχ hF hY hSchur with hrot | hC
  · rcases hrot with ⟨u, hu⟩ | ⟨u, hu⟩
    · exact ⟨Y, Or.inl rfl, windows_of_literal_head hω hu hpos⟩
    · have he : SkewGluing.rotate Y = SkewGluing.translate (-u) χ.ω.E := by
        rw [hu, rotate_translate_eq, SkewGluing.rotate_rotate]
      exact ⟨SkewGluing.rotate Y, Or.inr rfl, windows_of_literal_head hω he hpos⟩
  obtain ⟨C⟩ := hC
  let q := C.source.period.toNat
  have hq : 2 ≤ q := C.period_ge_two
  have hψ := C.source_minimal.1
  by_cases hsmall : χ.ω.width < q
  · obtain ⟨Z, hZrot, hZ, hS⟩ :
        ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧ C.mate.IsChartOf Z ∧
          cellSchur χ.ω.E = cellSchur Z := by
      rcases C.mate_chart with hc | hc
      · exact ⟨Y, Or.inl rfl, hc, hSchur⟩
      · exact ⟨SkewGluing.rotate Y, Or.inr rfl, hc, (cellSchur_rotate Y) ▸ hSchur⟩
    have hw : (χ.ω.width : ℤ) < (C.source.period.toNat : ℤ) := by exact_mod_cast hsmall
    rw [hψ.period_toNat] at hw
    have hZ' : ∃ v, Z = SkewGluing.translate v (C.source.ω.compose C.mate.D) := by
      unfold Chart.IsChartOf Chart.parent at hZ
      rwa [C.same_mark] at hZ
    exact ⟨Z, hZrot, (narrow_band_mark_transfer hω hψ.2.2.2 hψ.1 C.mate_proper.1 hS
      C.source_minimal.2.1 hZ' hpos hw).1⟩
  by_cases hwide : 2 * q - 1 ≤ χ.ω.width
  · have hq₂ : (2 : ℤ) ≤ (C.source.period.toNat : ℤ) := by exact_mod_cast hq
    rw [hψ.period_toNat] at hq₂
    have hwNat : 2 * q ≤ χ.ω.width + 1 := by omega
    have hwInt : (2 : ℤ) * (C.source.period.toNat : ℤ) ≤ (χ.ω.width : ℤ) + 1 := by
      exact_mod_cast hwNat
    rw [hψ.period_toNat] at hwInt
    have hw : 2 * C.source.period - 1 ≤ χ.ω.widthZ := by
      change 2 * C.source.period - 1 ≤ (χ.ω.width : ℤ)
      omega
    have he := actual_wide_mark_admission hχ hψ C.source_minimal.2.1 hq₂ hw
      C.period_not_dvd hY hSchur
    exact ⟨Y, Or.inl rfl, he.2.2.1⟩
  have h₀ : q ≤ χ.ω.width := by omega
  have h₁ : χ.ω.width ≤ 2 * q - 2 := by omega
  obtain ⟨Z, hZ, M, _⟩ := C.two_period_shared_head_coframes hχ hSchur h₀ h₁
  exact ⟨Z, hZ, M⟩

private theorem mark_of_absolute_window {ω : MarkedInner} (hω : ω.IsLegal) {Z : Diagram}
    (M : MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Z) 0 (span ω.E) ω.width) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Z)
    γ.IsLegal ∧ γ.E = Z ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
      γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  let α := ω.translate (-(sw ω.E))
  let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Z)
  change γ.IsLegal ∧ γ.E = Z ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
    γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W
  have hα : α.IsLegal := isLegal_translate _ hω
  have hwα : span α.W = ω.width := width_translate _ _
  have L : LocalMark (SkewGluing.normalize ω.E) (span ω.E) ω.width α.W ω.v :=
    localMark_of_legal M.conn M.sw_eq M.span_eq hwα M.one_le hα
  have hβ : β.IsLegal := by
    simpa only [add_zero] using (mark_locality M L ω.case).mp hα
  have hhat : β.hatMark β.W = α.hatMark α.W := by
    have h := M.hatMark_eq L (cs := ω.case)
    rw [add_zero] at h
    exact h
  refine ⟨isLegal_translate _ hβ, ?_, rfl, (width_translate _ β).trans hwα, rfl, rfl, hhat⟩
  change SkewGluing.translate (sw Z) (SkewGluing.normalize Z) = Z
  unfold SkewGluing.normalize
  rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]

/-- `a27geometry:shared-heads` and `a27geometry:head-normalizers`: the actual
signed frame, both absolute head windows, both coframe prefixes and the
full original transported mark are obtained for the same oriented child.
This includes the actual EMPTY endpoint geometry at width zero. -/
theorem actual_shared_heads_and_mark {n : ℕ} (hJ : JointPackage n) {F Y : Diagram} {χ : Chart}
    (hχ : χ.IsSourceMinimal F) (hF : F.card = n + 1)
    (hY : IsConnectedSkew Y) (hSchur : cellSchur χ.ω.E = cellSchur Y) :
    ∃ Z, (Z = Y ∨ Z = SkewGluing.rotate Y) ∧ AbsoluteHeadWindows χ.ω.E Z χ.ω.width ∧
      (∀ k ≤ χ.ω.width,
        (cellPhysicalCoframe χ.ω.E).coeff k = (cellPhysicalCoframe Z).coeff k ∧
        (cellPhysicalCoframe (SkewGluing.rotate χ.ω.E)).coeff k =
          (cellPhysicalCoframe (SkewGluing.rotate Z)).coeff k) ∧
      let α := χ.ω.translate (-(sw χ.ω.E))
      let β : MarkedInner := ⟨SkewGluing.normalize Z, α.W, χ.ω.v, χ.ω.case⟩
      let γ := β.translate (sw Z)
      γ.IsLegal ∧ γ.E = Z ∧ γ.period = χ.ω.period ∧ γ.width = χ.ω.width ∧
        γ.case = χ.ω.case ∧ γ.v = χ.ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  have hω := hχ.1.2.2.2
  by_cases hzero : χ.ω.width = 0
  · refine ⟨Y, Or.inl rfl, hzero.symm ▸ zero_absolute_windows hω.1.1 hY hSchur, ?_,
      zero_width_mark_transfer hω hY hSchur hzero⟩
    intro k hk
    have hz : k = 0 := by omega
    simp [hz]
  · obtain ⟨Z, hZ, M⟩ := actual_positive_shared_windows hJ hχ hF hY hSchur
      (Nat.pos_of_ne_zero hzero)
    have D : AbsoluteHeadWindows χ.ω.E Z χ.ω.width := by
      refine ⟨M.lower, ?_⟩
      intro x hx₀ hx₁
      exact (by simpa only [SkewGluing.translate_zero] using M.upper x hx₀ hx₁ :
        x ∈ SkewGluing.normalize Z ↔ x ∈ SkewGluing.normalize χ.ω.E).symm
    exact ⟨Z, hZ, D, shared_head_coframes_of_mark_windows hω M, mark_of_absolute_window hω M⟩

end SkewRestorationBash
