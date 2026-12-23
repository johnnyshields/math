/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSinglyFreeCarried
import SkewRestorationBash.Exit.CellsRunWords
import SkewRestorationBash.Exit.CellsSourceBits
import SkewRestorationBash.Exit.CellsTwoStart
import SkewRestorationBash.Exit.CellsHeadsCarried

/-!
# The double-free head and seam words, and the exit from the supply

A grid free in the mate and in its half-turn is free in the source reads (`four_free_of_double_free`,
by the mirror count of starts).  With no bad grid (`CellsFrameNative.noBad`, the conclusion of the run
theorem for the maximal bad runs) the mate's head window is the source's, its words are the source's,
and those are the rows and columns of a native table (`double_free_frame_flags`).  The carried-mark
step is that of `Exit.CellsSinglyFreeCarried`.  `topologyChartExitAt_cells_of_supply` closes the
pure-cell exit from `CellsSettingSupply`, which no theorem yet establishes.
-/

open scoped Matrix BigOperators WithZero

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

noncomputable section

/-- **A grid free in the mate and in its half-turn is free in the source and its half-turn.**  The
mirror count of starts at `(g - 1) p` and at `g p` forces the source to have no child there either. -/
theorem four_free_of_double_free {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period)
    {C H : Diagram} (hC : IsConnectedSkew C) (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) {g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width))) :
    FreeAt (η.compose C) η.period.toNat η.width g ∧
    FreeAt (rotate (η.compose C)) η.period.toNat η.width g := by
  classical
  have hF := hη.isConnectedSkew_compose hC
  have hp0 : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.period_pos.le
    have h := MarkedInner.span_compose hC hη
    rw [← hpc] at h
    exact_mod_cast h
  have hqF : ∀ k, k < span C → k * η.period.toNat < span (η.compose C) := fun k hk => by
    have : k * η.period.toNat < span C * η.period.toNat := Nat.mul_lt_mul_of_pos_right hk hp0
    rw [hFSpan]; omega
  have cnt : ∀ k, k < span C →
      cellStart (chartBeta H) (η.period.toNat + η.width) (k * η.period.toNat) +
        cellStart (chartBeta (rotate H)) (η.period.toNat + η.width) (k * η.period.toNat) =
      cellStart (chartBeta (η.compose C)) (η.period.toNat + η.width) (k * η.period.toNat) +
        cellStart (chartBeta (rotate (η.compose C))) (η.period.toNat + η.width)
          (k * η.period.toNat) := fun k hk =>
    original_pure_cell_mirror_count hη hC hC₂ hdis hF hH rfl hwhole (hqF k hk)
  have z : ∀ (X : Diagram) (k : ℕ), ¬ PlacedPositiveComponent (chartBeta X) (k * η.period.toNat)
      (k * η.period.toNat + (η.period.toNat + η.width)) →
      cellStart (chartBeta X) (η.period.toNat + η.width) (k * η.period.toNat) = 0 := by
    intro X k hX
    unfold cellStart
    simp [hX]
  have zi : ∀ (X : Diagram) (k : ℕ),
      cellStart (chartBeta X) (η.period.toNat + η.width) (k * η.period.toNat) = 0 →
      ¬ PlacedPositiveComponent (chartBeta X) (k * η.period.toNat)
        (k * η.period.toNat + (η.period.toNat + η.width)) := by
    intro X k hX hpl
    rw [cellStart_of_start hpl] at hX
    exact absurd hX one_ne_zero
  have c1 := cnt g hgC
  have c0 := cnt (g - 1) (by omega)
  rw [z H g h2, z (rotate H) g h4] at c1
  rw [z H (g - 1) h1, z (rotate H) (g - 1) h3] at c0
  have a1 := zi (η.compose C) g (by omega)
  have a2 := zi (rotate (η.compose C)) g (by omega)
  have b1 := zi (η.compose C) (g - 1) (by omega)
  have b2 := zi (rotate (η.compose C)) (g - 1) (by omega)
  exact ⟨freeAt_of_no_start hη hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inl rfl) b1 a1,
    freeAt_of_no_start hη hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inl rfl)) b2 a2⟩

set_option maxHeartbeats 1600000 in
/-- **The double-free head flags of a frame.**  The mate and its half-turn are free at the grid `g`.
The source reads are then free as well, there is no bad grid (`noBad`), so the mate's head window is
the source's, the closed words of the mate are the source's, and those are the rows and columns of one
of the two native tables. -/
theorem double_free_frame_flags {η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNative η s t C H)
    {n g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (hFT : (cellProfile (η.compose C)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width)))
    (h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * η.period.toNat)
      ((g - 1) * η.period.toNat + (η.period.toNat + η.width)))
    (h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (g * η.period.toNat)
      (g * η.period.toNat + (η.period.toNat + η.width))) :
    g * η.period.toNat + η.width ≤ span H ∧ HeadFlagsAt H D.N g η.period.toNat := by
  classical
  have hF := hη.1.isConnectedSkew_compose hC
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  obtain ⟨hfF, hfFr⟩ := four_free_of_double_free hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC h1 h2 h3 h4
  have hfH : FreeAt H η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inl rfl))) h1 h2
  have hfHr : FreeAt (rotate H) η.period.toNat η.width g :=
    freeAt_of_no_start hη.1 hq hC hC₂ hdis hne hH hwhole hg1 hgC (Or.inr (Or.inr (Or.inr rfl))) h3 h4
  have hwin := D.noBad hFT hHT hg1 hgC hfF hfFr hfH hfHr
  have hup : ∀ x y : Fin (η.width + 1), x.val ≤ y.val →
      (headWin hHT η.period.toNat η.width g - headWin hFT η.period.toNat η.width g) x y = 0 := by
    intro x y _
    rw [hwin]; simp
  obtain ⟨-, hwords⟩ := node_words_eq_of_upper hF hH hFT hHT hp0 hg1 hfit hfH hfF D.N.gauge
    (D.readH.gauge hHT).1 (D.readF.gauge hFT).1 hup
  have hbit := source_bit_of_free hη hph hq hC hg1 hgC hF hfF
  obtain ⟨bit, hb⟩ := h8_native_words_at_of_compiler hη hph hq hC hgC.le hbit D.N (fun bit => by
    cases bit
    · exact D.tableZ
    · exact D.tableO)
  have hHS := SkewRibbonPeriod.span_eq_xi_zero hH
  have hspan : g * η.period.toNat + η.width ≤ span H := by
    have : (span H : ℤ) = ((n + 1 : ℕ) : ℤ) := by rw [hHS, hHT]
    have h2' : span H = n + 1 := by exact_mod_cast this
    omega
  refine ⟨hspan, ?_⟩
  cases bit
  · exact Or.inl (fun i => ⟨by rw [(hwords i).1]; exact (hb i).1,
      by rw [(hwords i).2]; exact (hb i).2⟩)
  · exact Or.inr (fun i => ⟨by rw [(hwords i).1]; exact (hb i).1,
      by rw [(hwords i).2]; exact (hb i).2⟩)

set_option maxHeartbeats 1600000 in
/-- **The double-free head and seam words of a carried mark, from a frame.**  `ω` has the case and the
overlap words of the frame's mark `η`, the same period and width, and the same phases.  The frame
theorem gives the flags of the free head against the native tables of `η`; those tables are the
tables of `ω`, so `H` has the head words and the seam words of `ω`. -/
theorem carried_double_free_of_frame {ω η : MarkedInner} (hη : η.IsLegalNonempty) {s t : ℤ}
    (hph : η.IsPhases s t) (hq : 2 ≤ η.period) {C H : Diagram} (hC : IsConnectedSkew C)
    (hC₂ : 2 ≤ C.card) (hdis : HasDiscreteInterior C)
    (hne : (SkewRibbonPeriod.interior C).Nonempty) (hH : IsConnectedSkew H)
    (hwhole : cellSchur (η.compose C) = cellSchur H) (D : CellsFrameNative η s t C H)
    (hω : ω.IsLegalNonempty) (hphω : ω.IsPhases s t) (hper : ω.period = η.period)
    (hwid : ω.width = η.width) (hcase : ω.case = η.case)
    (hW : ∀ x : ℤ, 0 ≤ x → x ≤ η.width → Xw ω.W x = Xw η.W x ∧ Yw ω.W x = Yw η.W x)
    {g : ℕ} (hg1 : 1 ≤ g) (hgC : g < span C)
    (h1 : ¬ PlacedPositiveComponent (chartBeta H) ((g - 1) * ω.period.toNat)
      ((g - 1) * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h2 : ¬ PlacedPositiveComponent (chartBeta H) (g * ω.period.toNat)
      (g * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h3 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) ((g - 1) * ω.period.toNat)
      ((g - 1) * ω.period.toNat + (ω.period.toNat + ω.width)))
    (h4 : ¬ PlacedPositiveComponent (chartBeta (rotate H)) (g * ω.period.toNat)
      (g * ω.period.toNat + (ω.period.toNat + ω.width))) :
    CellsHeadWordsAt H ω s t g ∧
      ((0 ∉ holesB ω.case s t → Xw H ((g : ℤ) * ω.period) = Xw ω.E ω.period) ∧
       (0 ∉ holesA ω.case s t → Yw H ((g : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  have hp' : ω.period.toNat = η.period.toNat := by rw [hper]
  rw [hp', hwid] at h1 h2 h3 h4
  have hF := hη.1.isConnectedSkew_compose hC
  have hFr := isConnectedSkew_rotate hF
  have hHr := isConnectedSkew_rotate hH
  have hp0 : 0 < η.period.toNat := by have := hη.1.period_pos; omega
  have hwp : η.width < η.period.toNat := by
    have h : (η.width : ℤ) < η.period := hη.1.2.2.1.2
    have := Int.toNat_of_nonneg hη.1.period_pos.le
    omega
  have hFSpan : span (η.compose C) = span C * η.period.toNat + η.width := by
    have hpc : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.1.period_pos.le
    have h := MarkedInner.span_compose hC hη.1
    rw [← hpc] at h
    exact_mod_cast h
  have hHS := span_eq_of_cellSchur_eq hF hH hwhole
  have hn : span H = (span H - 1) + 1 := by have := span_pos hH; omega
  have hFT : (cellProfile (η.compose C)).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hF, hHS]; exact_mod_cast hn
  have hHT : (cellProfile H).2.xi 0 = ((span H - 1 + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hH]; exact_mod_cast hn
  have hfit : g * η.period.toNat + 0 + (η.width + 1) ≤ span H - 1 + 1 := by
    have : g * η.period.toNat + η.period.toNat ≤ span C * η.period.toNat := by
      have := Nat.mul_le_mul_right η.period.toNat (show g + 1 ≤ span C by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      exact this
    omega
  obtain ⟨hspan, hfl⟩ := double_free_frame_flags hη hph hq hC hC₂ hdis hne hH hwhole D hg1 hgC hFT
    hHT hfit h1 h2 h3 h4
  have hZ := NativeZeroTable.transfer (ω := ω) (η := η) hcase hW D.tableZ
  have hO := NativeOneTable.transfer (ω := ω) (η := η) hcase hW D.tableO
  have hq' : 2 ≤ ω.period := by rw [hper]; exact hq
  have hspan' : g * ω.period.toNat + η.width ≤ span H := by rw [hp']; exact hspan
  have hfl' : HeadFlagsAt H D.N g ω.period.toNat := by rw [hp']; exact hfl
  exact ⟨cellsHeadWordsAt_of_tables_w hH hω hphω hq' hwid (L := D.N) hZ hO hspan' hfl',
    cellsSeamWordsAt_of_tables hH hω hphω hq' hwid (L := D.N) hZ hO hspan' hfl'⟩



set_option maxHeartbeats 1600000 in
/-- The double-free head words and the seam words for carried marks, from the supply. -/
theorem cellsDoubleFreeCarried_both_of_supply {n : ℕ} (hsup : CellsSettingSupply n)
    (F H : Diagram) (χ : Chart) (hset : CellsSetting n F H χ) (ω : MarkedInner)
    (hdata : CellsMarkData H χ ω) (hcar : CellsCarriedNative χ ω) (hw : 0 < ω.widthZ)
    (s t : ℤ) (hph : ω.HasPhases s t) (j : ℕ) (hj1 : 1 ≤ j) (hjM : j < span χ.D)
    (h1 : ¬ CellsStartsAt H ω (j - 1)) (h2 : ¬ CellsStartsAt H ω j)
    (h3 : ¬ CellsStartsAt (rotate H) ω (j - 1)) (h4 : ¬ CellsStartsAt (rotate H) ω j) :
    CellsHeadWordsAt H ω s t j ∧
      ((0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
       (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)) := by
  have hset' := hset
  obtain ⟨hχ, hH, hs, hn, hk⟩ := hset
  obtain ⟨hproper, ⟨t1, ht⟩, -⟩ := id hχ
  obtain ⟨hD, hD2, hE2, hωl⟩ := hproper
  obtain ⟨hωleg, hper, hwid, -⟩ := id hdata
  have hq : 2 ≤ χ.ω.period := by
    have hnat : (2 : ℤ) ≤ (χ.period.toNat : ℤ) := by
      exact_mod_cast (show χ.IsProperLegal from ⟨hD, hD2, hE2, hωl⟩).two_le_period
    rw [(show χ.IsProperLegal from ⟨hD, hD2, hE2, hωl⟩).period_toNat] at hnat
    exact hnat
  have hwZ : ω.widthZ = χ.ω.widthZ := by
    change (ω.width : ℤ) = (χ.ω.width : ℤ); rw [hwid]
  have hw1 : 1 ≤ χ.ω.width := by
    have : (0 : ℤ) < ω.widthZ := hw
    rw [hwZ] at this
    change (0 : ℤ) < (χ.ω.width : ℤ) at this
    omega
  have hχN : χ.ω.IsLegalNonempty :=
    ⟨hωl, Finset.nonempty_iff_ne_empty.mpr (ne_empty_of_width_pos hωl hw1)⟩
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.exists_hasPhases' hωl
  have h0 : χ.ω.IsPhases s0 t0 := (hasPhases_nonempty hωl (by change (0 : ℤ) < (χ.ω.width : ℤ); omega) hph0).2
  have hphω : ω.IsPhases s t := (hasPhases_nonempty hωleg hw hph).2
  obtain ⟨hωN, hfr⟩ := carried_frame_windows hdata hH hcar hw1 hχN h0 hphω
  have hsupω := hsup F H χ hset' ω hdata hcar s0 t0 h0 hw1 s t hphω
  have hwhole : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    rw [← hs, ht, cellSchur_translate]
    rfl
  have hdis := hk.2
  have hne := hk.1
  have hgC : j < span χ.D := hjM
  rcases hfr with ⟨hs1, ht1, hcase, hW, hwin⟩ | ⟨hs1, ht1, hcase, hW, hwin⟩
  · obtain ⟨D1⟩ := hsupω.1 ⟨hs1, ht1, hcase, hW, hwin⟩
    subst hs1 ht1
    exact (carried_double_free_of_frame hχN h0 hq hD hD2 hdis hne hH hwhole D1 hωN hphω hper hwid
      hcase hW hj1 hgC h1 h2 h3 h4)
  · obtain ⟨D2⟩ := hsupω.2 ⟨hs1, ht1, hcase, hW, hwin⟩
    subst hs1 ht1
    have hCr := isConnectedSkew_rotate hD
    obtain ⟨hdisr, hner⟩ := coarse_rotate_discrete hD hdis hne
    have hwholeR : cellSchur (χ.ω.rotate.compose (rotate χ.D)) = cellSchur H := by
      rw [MarkedInner.rotate_compose hD.2.1, cellSchur_rotate, hwhole]
    have hphr := hχN.isPhases_rotate h0
    have hwr : χ.ω.rotate.width = χ.ω.width := MarkedInner.width_rotate χ.ω
    exact (carried_double_free_of_frame hχN.rotate hphr (by exact hq) hCr
      (by rw [Plan.MN.card_rotate]; exact hD2) hdisr hner hH hwholeR D2 hωN hphω
      (by rw [hper]; rfl) (by rw [hwid, hwr])  hcase
      (fun x hx0 hx1 => hW x hx0 (by rw [hwr] at hx1; exact hx1)) hj1
      (by rw [span_rotate]; exact hgC) h1 h2 h3 h4)


/-- Seam words at the grids free in the mate and in its half-turn, for carried marks. -/
def CellsSeamsDoubleFreeCarried (n : ℕ) : Prop :=
  ∀ (F H : Diagram) (χ : Chart), CellsSetting n F H χ →
    ∀ ω, CellsMarkData H χ ω → CellsCentralWords H χ ω → CellsCarriedNative χ ω → 0 < ω.widthZ →
      ∀ s t, ω.HasPhases s t →
      ∀ j : ℕ, 1 ≤ j → j < span χ.D → ¬ CellsStartsAt H ω (j - 1) → ¬ CellsStartsAt H ω j →
        ¬ CellsStartsAt (rotate H) ω (j - 1) → ¬ CellsStartsAt (rotate H) ω j →
        (0 ∉ holesB ω.case s t → Xw H ((j : ℤ) * ω.period) = Xw ω.E ω.period) ∧
        (0 ∉ holesA ω.case s t → Yw H ((j : ℤ) * ω.period) = Yw ω.E ω.period)

/-- **The double-free head words for carried marks, from the setting-level supply.** -/
theorem cellsHeadsDoubleFreeCarried_of_supply {n : ℕ} (hsup : CellsSettingSupply n) :
    CellsHeadsDoubleFreeCarried n := by
  intro F H χ hset ω hdata hcen hcar hw s t hph j hj1 hjM h1 h2 h3 h4
  exact (cellsDoubleFreeCarried_both_of_supply hsup F H χ hset ω hdata hcar hw s t hph j hj1 hjM h1
    h2 h3 h4).1

/-- **The double-free seam words for carried marks, from the setting-level supply.** -/
theorem cellsSeamsDoubleFreeCarried_of_supply {n : ℕ} (hsup : CellsSettingSupply n) :
    CellsSeamsDoubleFreeCarried n := by
  intro F H χ hset ω hdata hcen hcar hw s t hph j hj1 hjM h1 h2 h3 h4
  exact (cellsDoubleFreeCarried_both_of_supply hsup F H χ hset ω hdata hcar hw s t hph j hj1 hjM h1
    h2 h3 h4).2

/-- The free-grid seam words of `CellsSeamsFreeForNative` from the double-free and singly-free
cases. -/
theorem cellsSeamsFreeFor_of_split {P : MarkedInner → Prop} {n : ℕ}
    (hD : CellsSeamsDoubleFreeCarried n) (hS : CellsSeamsSinglyFreeCarried n) :
    CellsSeamsFreeForNative P n := by
  intro F H χ hset _ ω hω hcen hcar hw s t hph j hj1 hjM h1 h2
  by_cases h : CellsStartsAt (rotate H) ω (j - 1) ∨ CellsStartsAt (rotate H) ω j
  · exact hS F H χ hset ω hω hcen hcar hw s t hph j hj1 hjM h1 h2 h
  · exact hD F H χ hset ω hω hcen hcar hw s t hph j hj1 hjM h1 h2 (fun h' => h (Or.inl h'))
      (fun h' => h (Or.inr h'))

/-- **The pure-cell exit from the setting-level supply of native data.**  Conditional on
`CellsSettingSupply`, which no theorem yet establishes. -/
theorem topologyChartExitAt_cells_of_supply {n : ℕ} (hJ : JointPackage n)
    (hsup : CellsSettingSupply n) : TopologyChartExitAt (n + 1) .cells :=
  topologyChartExitAt_cells_of_carried_free hJ (cellsHeadsDoubleFreeCarried_of_supply hsup)
    (cellsHeadsSinglyFreeCarried_of_supply hsup)
    (cellsSeamsFreeFor_of_split (cellsSeamsDoubleFreeCarried_of_supply hsup)
      (cellsSeamsSinglyFreeCarried_of_supply hsup))

end
end SkewRestorationBash
