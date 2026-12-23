/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsFrameNative
import SkewRestorationBash.Exit.CellsFirstGridStart
import SkewRestorationBash.CentralPlacedGeometry
import SkewRestorationBash.PureCellH8NativeWordsAt
import SkewRestorationBash.Exit.CellsSettingNative
import SkewRestorationBash.Exit.CellsPairDataAt
import SkewRestorationBash.Exit.CellsSourceBits
import SkewRestorationBash.Exit.CellsFirstStartData
import SkewRestorationBash.Exit.CellsFirstOfRead

/-!
# The first-grid field of the source reads

`first_against_source` and `first_against_source_rotate` are `FirstAgainst` for the composite source
`χ.ω.compose χ.D` and its half-turn.  The vector depends on the native read only through its
zero model, which two reads with the same zero table and gauge prefix share
(`zeroModel_eq_of_tables`), so it is built for the native reads `L`, `R` of `cells_source_native`
and transported.  At the first grid `p` the read starts a child (`first_grid_vector_of_start`, with
the initial law of `pair_laws_left_initial_at` or `pair_laws_right_initial_at` for the receipt of
that child), or no child starts there and the grid is free.  A child that ends at the first grid
would have started at position `0`, and `not_placed_at_zero` excludes it: a placed component is a
whole interior component of the diagram, and interior cells lie strictly above the minimum content.
The free grid is calibrated against the native zero table, or the native one table when the coarse
bits are both `1` (`first_grid_vector_of_free_zero`, `first_grid_vector_of_free_one`).

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)

/-- Every cell of the interior of a connected skew diagram lies strictly above the minimum
content. -/
theorem interior_content_gt_min {C : Diagram} (hC : IsConnectedSkew C) {x : ℤ × ℤ}
    (hx : x ∈ interior C) : minContent C < content x := by
  by_contra h
  have xC : x ∈ C := (Finset.mem_filter.mp hx).1
  have hcm := content_mem_contents xC
  have mn := minContent_le hcm
  have hsp := span_eq_of_isConnectedSkew hC
  have hmc : ∀ {j : ℤ}, j ∈ contents C ↔ minContent C ≤ j ∧ j ≤ maxContent C :=
    fun {j} => (isConnectedSkew_iff_diagonal.mp hC).mem_contents_iff (k := j)
  have mx := le_maxContent hcm
  have hpos := span_pos hC
  have hhigh : 2 ≤ hwd C (0 : ℤ) := by
    rw [hwd_eq_height hC (le_refl _) (by omega), add_zero,
      show minContent C = content x by omega]
    exact SkewRibbonPeriod.height_ge_two_of_interior hx
  have := hwd_zero C
  omega

/-- **No placed component starts at position `0`.**  A placed component of a connected skew
diagram is an entire interior component, whose minimum content is the position it is placed at
above the minimum content of the diagram; interior cells lie strictly above that minimum. -/
theorem not_placed_at_zero {D : Diagram} (hD : IsConnectedSkew D) {S : ℕ} :
    ¬ PlacedPositiveComponent (chartBeta D) 0 S := by
  rintro ⟨m, E, he, en, hlen, ha, hb, e, hr, hc⟩
  have hb' : HasPhysicalSquareCutBefore D (0 + (SkewCoframeRigidity.Coframe.span E + 1)) := by
    have : S + 1 = 0 + (SkewCoframeRigidity.Coframe.span E + 1) := by omega
    rw [← this]
    exact hb
  obtain ⟨Y, hY, -, -, -, hmin⟩ := central_actual_component_of_full_placement hD E he en rfl ha
    hb' e hr hc
  have hYc := isConnectedSkew_component (CornerGluing.IsSkew.interior hD.1) hY
  have hne := (isConnectedSkew_iff_diagonal.mp hYc).1
  have hm := minContent_mem hne
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp hm
  have hyi : y ∈ interior D := component_subset hY hy
  have := interior_content_gt_min hD hyi
  omega

set_option maxHeartbeats 6400000 in
-- The proof assembles the receipts, the pair laws and the free words of the read.
/-- **The first-grid field of the source read, against any native read with the tables of the
mark and the gauge prefix of the read.** -/
theorem first_against_source {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0) :
    FirstAgainst χ.ω χ.ω s0 t0 (χ.ω.compose χ.D) := by
  classical
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hp : 0 < χ.ω.period.toNat := by omega
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h : (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1.2
    omega
  obtain ⟨n', hn'⟩ : ∃ n', span (χ.ω.compose χ.D) = n' + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF; omega⟩
  have hFT := cells_top_of_span hF hn'
  have hFrT := cells_top_of_span hFr (by rw [span_rotate]; exact hn')
  obtain ⟨qL, qR, hwL, hwR, AL, AR, s, t, hph, L, R, cL, cR, pL, pR, tL, oL, tR, oR, iL, iR, gL,
    gR, hT, hc, hcL, hcR, hLR, hRL, ⟨PD⟩, hYEF, hYEFr, hYDF, hYDFr⟩ :=
    cells_source_native hset hw1 hFT hFrT
  obtain ⟨hs, ht⟩ := isPhases_unique hph hph0
  subst hs ht
  have hspD : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hD2
  have hFSpan : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have h := MarkedInner.span_compose hD hω
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hw' : χ.ω.period.toNat + (χ.ω.width + 1) ≤ n' + 1 := by
    rw [← hn', hFSpan]
    have : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hspD
    omega
  -- the vector for the native read `L` itself
  have hL : ∃ b₁ : Fin (χ.ω.width + 1) → CohField, FirstGridVector χ.ω hFT L b₁ := by
    by_cases hP : PlacedPositiveComponent (chartBeta (χ.ω.compose χ.D)) χ.ω.period.toNat
        (χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width))
    · obtain ⟨-, hw, ⟨A0⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc hne hF rfl
        hFT (c := χ.ω.period.toNat) (l := χ.ω.width + 1) (Or.inl rfl) hP
      have hpair := pair_laws_left_initial_at hωn hph PD tL tR hF hFT hp hw A0 gL hYEF hYDF
      obtain ⟨B, hchi⟩ := firstH8Start_of_receipt_chi hFT hp hw hP A0
        (nativeWithInitial L (A0.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
          (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))))
        rfl
      exact first_grid_vector_of_start hp hwp hFT L R _ _ _ hpair B hchi gL
    · have h1 : ¬ PlacedPositiveComponent (chartBeta (χ.ω.compose χ.D))
          ((1 - 1) * χ.ω.period.toNat) ((1 - 1) * χ.ω.period.toNat +
            (χ.ω.period.toNat + χ.ω.width)) := by
        simpa using not_placed_at_zero hF
      have h2 : ¬ PlacedPositiveComponent (chartBeta (χ.ω.compose χ.D))
          (1 * χ.ω.period.toNat) (1 * χ.ω.period.toNat +
            (χ.ω.period.toNat + χ.ω.width)) := by
        simpa using hP
      have hf := freeAt_of_no_start hω hq hD hD2 hdisc hne hH hwhole (g := 1) le_rfl
        (by omega) (D := χ.ω.compose χ.D) (Or.inl rfl) h1 h2
      have hbit := source_bit_of_free hωn hph hq hD (g := 1) le_rfl (by omega) hF hf
      obtain ⟨bit, hwords⟩ := h8_native_words_at_of_compiler hωn hph hq hD (g := 1) (by omega)
        hbit L (fun bit => by
          cases bit
          · exact tL
          · exact oL)
      cases bit
      · exact first_grid_vector_of_free_zero hp hwp hF hFT AL hw' hf L gL
          (by simpa using hwords)
      · exact first_grid_vector_of_free_one hp hwp hF hFT AL hw' hf L R cL cR hLR gL
          (by simpa using hwords)
  intro A tA oA k ht hgA
  have e := top_nat_unique ht hFT
  subst e
  have hZ : A.zeroModel = L.zeroModel :=
    zeroModel_eq_of_tables tA tL (gauge_eq_of_prefix _ _ (fun j hj => by
      rw [← hgA j hj, ← gL j hj]))
  obtain ⟨b₁, hb₁⟩ := hL
  refine ⟨b₁, ?_⟩
  unfold FirstGridVector at hb₁ ⊢
  rw [hZ]
  exact hb₁

set_option maxHeartbeats 6400000 in
-- The half-turned read is assembled in the same way against the right native read.
/-- **The first-grid field of the half-turned source read, against any native read with the tables
of the half-turned mark and the gauge prefix of the read.** -/
theorem first_against_source_rotate {n : ℕ} {F H : Diagram} {χ : Chart}
    (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {s0 t0 : ℤ} (hph0 : χ.ω.IsPhases s0 t0) :
    FirstAgainst χ.ω χ.ω.rotate (χ.ω.widthZ - t0) (χ.ω.widthZ - s0)
      (rotate (χ.ω.compose χ.D)) := by
  classical
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hp : 0 < χ.ω.period.toNat := by omega
  have hwp : χ.ω.width < χ.ω.period.toNat := by
    have h : (χ.ω.width : ℤ) < χ.ω.period := hω.2.2.1.2
    omega
  obtain ⟨n', hn'⟩ : ∃ n', span (χ.ω.compose χ.D) = n' + 1 :=
    ⟨span (χ.ω.compose χ.D) - 1, by have := span_pos hF; omega⟩
  have hFT := cells_top_of_span hF hn'
  have hFrT := cells_top_of_span hFr (by rw [span_rotate]; exact hn')
  obtain ⟨qL, qR, hwL, hwR, AL, AR, s, t, hph, L, R, cL, cR, pL, pR, tL, oL, tR, oR, iL, iR, gL,
    gR, hT, hc, hcL, hcR, hLR, hRL, ⟨PD⟩, hYEF, hYEFr, hYDF, hYDFr⟩ :=
    cells_source_native hset hw1 hFT hFrT
  obtain ⟨hs, ht⟩ := isPhases_unique hph hph0
  subst hs ht
  have hspD : 2 ≤ span χ.D := two_le_span_of_two_le_card hD hD2
  have hFSpan : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have h := MarkedInner.span_compose hD hω
    rw [← Int.toNat_of_nonneg hω.period_pos.le] at h
    exact_mod_cast h
  have hw' : χ.ω.period.toNat + (χ.ω.width + 1) ≤ n' + 1 := by
    rw [← hn', hFSpan]
    have : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hspD
    omega
  -- the vector for the native read `R` itself
  have hR : ∃ b₁ : Fin (χ.ω.width + 1) → CohField, FirstGridVector χ.ω hFrT R b₁ := by
    by_cases hP : PlacedPositiveComponent (chartBeta (rotate (χ.ω.compose χ.D)))
        χ.ω.period.toNat (χ.ω.period.toNat + (χ.ω.period.toNat + χ.ω.width))
    · obtain ⟨-, hw, ⟨A0⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc hne hFr
        (cellSchur_rotate _) hFrT (c := χ.ω.period.toNat) (l := χ.ω.width + 1) (Or.inl rfl) hP
      have hpair := pair_laws_right_initial_at hωn hph PD tL tR hFr hFrT hp hw A0 gR hYEFr hYDFr
      obtain ⟨B, hchi⟩ := firstH8Start_of_receipt_chi hFrT hp hw hP A0
        (nativeWithInitial R (A0.cell.window.proper.submatrix
          (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
          (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))))
        rfl
      exact first_grid_vector_of_start hp hwp hFrT R L _ _ _ hpair B hchi gR
    · have h1 : ¬ PlacedPositiveComponent (chartBeta (rotate (χ.ω.compose χ.D)))
          ((1 - 1) * χ.ω.period.toNat) ((1 - 1) * χ.ω.period.toNat +
            (χ.ω.period.toNat + χ.ω.width)) := by
        simpa using not_placed_at_zero hFr
      have h2 : ¬ PlacedPositiveComponent (chartBeta (rotate (χ.ω.compose χ.D)))
          (1 * χ.ω.period.toNat) (1 * χ.ω.period.toNat +
            (χ.ω.period.toNat + χ.ω.width)) := by
        simpa using hP
      have hf := freeAt_of_no_start hω hq hD hD2 hdisc hne hH hwhole (g := 1) le_rfl
        (by omega) (D := rotate (χ.ω.compose χ.D)) (Or.inr (Or.inl rfl)) h1 h2
      have hωr : χ.ω.rotate.IsLegalNonempty := hωn.rotate
      have hphr : χ.ω.rotate.IsPhases (χ.ω.widthZ - t) (χ.ω.widthZ - s) :=
        hωn.isPhases_rotate hph
      have hDr : IsConnectedSkew (rotate χ.D) := isConnectedSkew_rotate hD
      have key : ∀ {w : ℕ} (hw : χ.ω.rotate.width = w) (N : H8NativeRead w),
          NativeZeroTable χ.ω.rotate (χ.ω.widthZ - t) (χ.ω.widthZ - s) N →
          NativeOneTable χ.ω.rotate (χ.ω.widthZ - t) (χ.ω.widthZ - s) N →
          ∀ X : Diagram, X = χ.ω.rotate.compose (rotate χ.D) → IsConnectedSkew X →
          FreeAt X χ.ω.rotate.period.toNat w 1 →
          H8FreeNativeWordsAt X 1 χ.ω.rotate.period.toNat N := by
        intro w hw N hZ hO X hX hFX hfX
        subst hw
        subst hX
        have hbit := source_bit_of_free hωr hphr hq hDr (g := 1) le_rfl
          (by rw [span_rotate]; omega) hFX hfX
        exact h8_native_words_at_of_compiler hωr hphr hq hDr (g := 1)
          (by rw [span_rotate]; omega) hbit N (fun bit => by
            cases bit
            · exact hZ
            · exact hO)
      have hwords0 := key (MarkedInner.width_rotate χ.ω) R tR oR (rotate (χ.ω.compose χ.D))
        (MarkedInner.rotate_compose hD.2.1 χ.ω).symm hFr (by
          rw [MarkedInner.period_rotate]
          exact hf)
      rw [MarkedInner.period_rotate] at hwords0
      obtain ⟨bit, hwords⟩ := hwords0
      cases bit
      · exact first_grid_vector_of_free_zero hp hwp hFr hFrT AR hw' hf R gR
          (by simpa using hwords)
      · exact first_grid_vector_of_free_one hp hwp hFr hFrT AR hw' hf R L cR cL hRL gR
          (by simpa using hwords)
  intro A tA oA k ht hgA
  have e := top_nat_unique ht hFrT
  subst e
  have hZ : A.zeroModel = R.zeroModel :=
    zeroModel_eq_of_tables tA tR (gauge_eq_of_prefix _ _ (fun j hj => by
      rw [← hgA j hj, ← gR j hj]))
  obtain ⟨b₁, hb₁⟩ := hR
  refine ⟨b₁, ?_⟩
  unfold FirstGridVector at hb₁ ⊢
  rw [hZ]
  exact hb₁

end SkewRestorationBash
