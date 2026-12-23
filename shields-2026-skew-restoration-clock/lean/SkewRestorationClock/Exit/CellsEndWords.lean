/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.Exit.CellsCentralWords
import SkewRestorationClock.CentralNativeDiagonals

/-!
# End words of the mate

The first period of the mate reads the words of the actual child, and the last period, read
from the half-turn, reads those of the half-turned child.
-/

open scoped Matrix WithZero

namespace SkewRestorationClock

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)

/-- Half-turning exchanges the two words and reflects the position. -/
theorem cells_rotate_words {G : Diagram} (hG : IsConnectedSkew G) {k : ℤ} (h1 : 1 ≤ k)
    (h2 : k < (span G : ℤ)) :
    Xw (rotate G) k = Yw G ((span G : ℤ) - k) ∧ Yw (rotate G) k = Xw G ((span G : ℤ) - k) := by
  have hMr : span (rotate G) = span G := span_rotate
  refine ⟨?_, ?_⟩
  · rw [Xw_of_mem h1 (by omega), Yw_of_mem (by omega) (by omega), wordB_rotate hG]
  · rw [Yw_of_mem h1 (by omega), Xw_of_mem (by omega) (by omega), wordA_rotate hG]

/-- The first and last period of the mate read the words of the actual child, forward and
half-turned. -/
theorem cells_end_flag_words {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 1 ≤ span C) (hspan : span H = n + 1) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      (∀ k : ℕ, 0 < k → k < η.period.toNat →
        Xw H (k : ℤ) = Xw Y (k : ℤ) ∧ Yw H (k : ℤ) = Yw Y (k : ℤ)) ∧
      (∀ k : ℕ, 0 < k → k < η.period.toNat →
        Xw (rotate H) (k : ℤ) = Xw (rotate Y) (k : ℤ) ∧
          Yw (rotate H) (k : ℤ) = Yw (rotate Y) (k : ℤ)) := by
  obtain ⟨Y, hY, hYs, hL, hR⟩ := pure_cell_native_both_endpoint_flags hη hq hC hC₂ hd hne hH
    hwhole
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hYS : η.period.toNat + η.width = span Y := by
    have h1 : (span Y : ℤ) = η.period + η.widthZ := by
      rw [span_eq_of_cellSchur_eq hy hη.1.1 hYs]
      exact hη.1.span_eq
    have : ((η.period.toNat + η.width : ℕ) : ℤ) = span Y := by
      push_cast; rw [hpZ, h1]; rfl
    exact_mod_cast this
  have hF := hη.isConnectedSkew_compose hC
  have hN : n + 1 = span C * η.period.toNat + η.width := by
    have hHs : span H = span (η.compose C) := span_eq_of_cellSchur_eq hH hF hwhole
    have hspanZ : (span H : ℤ) = span C * η.period + η.widthZ :=
      hHs ▸ MarkedInner.span_compose_Z hη hC
    have : ((n + 1 : ℕ) : ℤ) = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast
      rw [hpZ]
      have h3 : (span H : ℤ) = n + 1 := by exact_mod_cast hspan
      have h4 : η.widthZ = η.width := rfl
      linarith
    exact_mod_cast this
  have hpn : η.period.toNat ≤ n + 1 := by
    have := Nat.mul_le_mul_right η.period.toNat hM
    omega
  have hHT := cells_top_of_span hH hspan
  have hHrT := cells_top_of_span (isConnectedSkew_rotate hH) (span_rotate.trans hspan)
  have hYtop : span Y = (span Y - 1) + 1 := by
    have := span_pos hy; omega
  have hTopY := cells_top_of_span hy hYtop
  have hYrtop : span (rotate Y) = (span Y - 1) + 1 := span_rotate.trans hYtop
  have hTopYr := cells_top_of_span (isConnectedSkew_rotate hy) hYrtop
  have hbit (D : Diagram) (hD : IsConnectedSkew D) {m : ℕ} (hm : m ≤ span D) :
      (Xw D (m : ℤ) = 0 ∨ Xw D (m : ℤ) = 1) ∧ (Yw D (m : ℤ) = 0 ∨ Yw D (m : ℤ) = 1) :=
    ⟨Xw_bit hD (by positivity) (by exact_mod_cast hm), Yw_bit hD (by positivity) (by exact_mod_cast hm)⟩
  refine ⟨Y, hY, hYs, ?_, ?_⟩
  · intro k hk0 hkp
    have bH := cells_beta_flags_iff_words hH hHT hk0 (by omega)
    have bY := cells_beta_flags_iff_words hy hTopY hk0 (by omega)
    have hl := hL k hkp
    have hspH : k ≤ span H := by omega
    have hspY : k ≤ span Y := by omega
    exact ⟨cells_bit_eq_of_iff (hbit H hH hspH).1 (hbit Y hy hspY).1 (by
        rw [← bH.1, ← bY.1]; simpa [chartBeta] using hl.1),
      cells_bit_eq_of_iff (hbit H hH hspH).2 (hbit Y hy hspY).2 (by
        rw [← bH.2, ← bY.2]; simpa [chartBeta] using hl.2)⟩
  · intro k hk0 hkp
    have bH := cells_beta_flags_iff_words (isConnectedSkew_rotate hH) hHrT hk0 (by omega)
    have bY := cells_beta_flags_iff_words (isConnectedSkew_rotate hy) hTopYr hk0 (by omega)
    have hr := hR k hkp
    have hspH : k ≤ span (rotate H) := by rw [span_rotate]; omega
    have hspY : k ≤ span (rotate Y) := by rw [span_rotate]; omega
    exact ⟨cells_bit_eq_of_iff (hbit _ (isConnectedSkew_rotate hH) hspH).1
        (hbit _ (isConnectedSkew_rotate hy) hspY).1 (by
          rw [← bH.1, ← bY.1]; simpa [chartBeta] using hr.1),
      cells_bit_eq_of_iff (hbit _ (isConnectedSkew_rotate hH) hspH).2
        (hbit _ (isConnectedSkew_rotate hy) hspY).2 (by
          rw [← bH.2, ← bY.2]; simpa [chartBeta] using hr.2)⟩

/-- The last period of the mate, including the final seam, reads the words of the actual
child. -/
theorem cells_terminal_words_gap {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {n : ℕ} (hM : 1 ≤ span C) (hspan : span H = n + 1) :
    ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), cellSchur Y = cellSchur η.E ∧
      ∀ r : ℕ, r ≤ η.width →
        Xw H ((span C * η.period.toNat + r : ℕ) : ℤ) = Xw Y ((η.period.toNat + r : ℕ) : ℤ) ∧
        Yw H ((span C * η.period.toNat + r : ℕ) : ℤ) = Yw Y ((η.period.toNat + r : ℕ) : ℤ) := by
  obtain ⟨Y, hY, hYs, -, hR⟩ := cells_end_flag_words hη hq hC hC₂ hd hne hH hwhole hM hspan
  refine ⟨Y, hY, hYs, ?_⟩
  have hy := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hYS : η.period.toNat + η.width = span Y := by
    have h1 : (span Y : ℤ) = η.period + η.widthZ := by
      rw [span_eq_of_cellSchur_eq hy hη.1.1 hYs]
      exact hη.1.span_eq
    have : ((η.period.toNat + η.width : ℕ) : ℤ) = span Y := by
      push_cast; rw [hpZ, h1]; rfl
    exact_mod_cast this
  have hF := hη.isConnectedSkew_compose hC
  have hN : n + 1 = span C * η.period.toNat + η.width := by
    have hHs : span H = span (η.compose C) := span_eq_of_cellSchur_eq hH hF hwhole
    have hspanZ : (span H : ℤ) = span C * η.period + η.widthZ :=
      hHs ▸ MarkedInner.span_compose_Z hη hC
    have : ((n + 1 : ℕ) : ℤ) = ((span C * η.period.toNat + η.width : ℕ) : ℤ) := by
      push_cast
      rw [hpZ]
      have h3 : (span H : ℤ) = n + 1 := by exact_mod_cast hspan
      have h4 : η.widthZ = η.width := rfl
      linarith
    exact_mod_cast this
  have hwp : η.width < η.period.toNat := by
    have h1 : (η.width : ℤ) < η.period := hη.2.2.1.2
    omega
  intro r hr
  by_cases hm : η.width = r
  · subst hm
    have e1 : span C * η.period.toNat + η.width = span H := by omega
    have e2 : η.period.toNat + η.width = span Y := hYS
    rw [e1, e2, Xw_span (span_pos hH), Yw_span (span_pos hH), Xw_span (span_pos hy),
      Yw_span (span_pos hy)]
    exact ⟨rfl, rfl⟩
  · have hm1 : 1 ≤ η.width - r := by omega
    have hmp : η.width - r < η.period.toNat := by omega
    have hrw := hR (η.width - r) hm1 hmp
    have hMp : 0 < span C * η.period.toNat := Nat.mul_pos hM (by omega)
    have hmH : η.width - r < span H := by omega
    have hmY : η.width - r < span Y := by omega
    have hHr := cells_rotate_words hH (k := ((η.width - r : ℕ) : ℤ)) (by exact_mod_cast hm1)
      (by exact_mod_cast hmH)
    have hYr := cells_rotate_words hy (k := ((η.width - r : ℕ) : ℤ)) (by exact_mod_cast hm1)
      (by exact_mod_cast hmY)
    have pH : ((span H : ℕ) : ℤ) - ((η.width - r : ℕ) : ℤ) =
        ((span C * η.period.toNat + r : ℕ) : ℤ) := by omega
    have pY : ((span Y : ℕ) : ℤ) - ((η.width - r : ℕ) : ℤ) =
        ((η.period.toNat + r : ℕ) : ℤ) := by omega
    rw [pH] at hHr
    rw [pY] at hYr
    exact ⟨hHr.2.symm.trans (hrw.2.trans hYr.2), hHr.1.symm.trans (hrw.1.trans hYr.1)⟩

/-- Two actual children of the mate carrying the source's whole have the same words. -/
theorem cells_child_words_eq {η : MarkedInner} (hη : η.IsLegal)
    (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card)
    (hd : HasDiscreteInterior C) (hne : (SkewRibbonPeriod.interior C).Nonempty)
    (hH : IsConnectedSkew H) (hwhole : cellSchur H = cellSchur (η.compose C))
    {Y₁ Y₂ : Diagram} (h₁ : Y₁ ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (h₂ : Y₂ ∈ edgeComponents (SkewRibbonPeriod.interior H))
    (s₁ : cellSchur Y₁ = cellSchur η.E) (s₂ : cellSchur Y₂ = cellSchur η.E) {k : ℤ}
    (h0 : 0 ≤ k) (h1 : k ≤ (span Y₁ : ℤ)) :
    Xw Y₁ k = Xw Y₂ k ∧ Yw Y₁ k = Yw Y₂ k := by
  obtain ⟨Ys, hYs, hYss, -, -, -, -, -, hall, -⟩ :=
    pure_cell_synchronization_of_discrete hη hq hC hC₂ hd hne hH hwhole
  have c₁ := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) h₁
  have c₂ := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) h₂
  have hsp : span Y₁ = span Y₂ := by
    rw [span_eq_of_cellSchur_eq c₁ hη.1.1 s₁, span_eq_of_cellSchur_eq c₂ hη.1.1 s₂]
  have hpZ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
  have hpS : η.period.toNat ≤ span Y₁ := by
    have h1 : (span Y₁ : ℤ) = η.period + η.widthZ := by
      rw [span_eq_of_cellSchur_eq c₁ hη.1.1 s₁]
      exact hη.1.span_eq
    have h4 : η.widthZ = η.width := rfl
    omega
  have hprof : cellProfile Y₁ = cellProfile Y₂ :=
    (hall Y₁ h₁ hpS).trans (hall Y₂ h₂ (hsp ▸ hpS)).symm
  by_cases hk0 : k = 0
  · subst hk0; simp [Xw_zero, Yw_zero]
  by_cases hkN : k = (span Y₁ : ℤ)
  · rw [hkN, Xw_span (span_pos c₁), Yw_span (span_pos c₁), hsp, Xw_span (span_pos c₂),
      Yw_span (span_pos c₂)]
    exact ⟨rfl, rfl⟩
  have hspos := span_pos c₁
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m := ⟨k.toNat, (Int.toNat_of_nonneg h0).symm⟩
  have hm0 : 0 < m := by omega
  have hmn : m ≤ span Y₁ - 1 := by omega
  have hY₁top : span Y₁ = (span Y₁ - 1) + 1 := by omega
  have hY₂top : span Y₂ = (span Y₁ - 1) + 1 := by omega
  have t₁ := cells_top_of_span c₁ hY₁top
  have t₂ := cells_top_of_span c₂ hY₂top
  have b₁ := cells_beta_flags_iff_words c₁ t₁ hm0 hmn
  have b₂ := cells_beta_flags_iff_words c₂ t₂ hm0 hmn
  have e₁ : Set.range (rowPos (chartBeta Y₁)) = Set.range (rowPos (chartBeta Y₂)) := by
    unfold chartBeta; rw [hprof]
  have e₂ : Set.range (colPos (chartBeta Y₁)) = Set.range (colPos (chartBeta Y₂)) := by
    unfold chartBeta; rw [hprof]
  rw [e₁] at b₁
  rw [e₂] at b₁
  have bit (D : Diagram) (hD : IsConnectedSkew D) (hs : m ≤ span D) :
      (Xw D (m : ℤ) = 0 ∨ Xw D (m : ℤ) = 1) ∧ (Yw D (m : ℤ) = 0 ∨ Yw D (m : ℤ) = 1) :=
    ⟨Xw_bit hD (by positivity) (by exact_mod_cast hs), Yw_bit hD (by positivity) (by exact_mod_cast hs)⟩
  exact ⟨cells_bit_eq_of_iff (bit Y₁ c₁ (by omega)).1 (bit Y₂ c₂ (by omega)).1
      (b₁.1.symm.trans b₂.1),
    cells_bit_eq_of_iff (bit Y₁ c₁ (by omega)).2 (bit Y₂ c₂ (by omega)).2
      (b₁.2.symm.trans b₂.2)⟩
