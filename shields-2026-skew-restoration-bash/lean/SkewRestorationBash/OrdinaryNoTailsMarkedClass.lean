/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# Actual occupied marked panels have the source mark's Schur class

The source port supplies either a physically vacant upper corner or the
corner of its entire connected mark. The original paired inverse allocates
the two top values. An occupied mate panel is read from its own closed flags,
then compared with the matching actual source panel.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

/-- The real top entry at one internal source seam, for either actual port
value. In the live case both extrema and every proper flag are literal. -/
theorem ordinary_no_tail_source_panel_top {ω : MarkedInner} {D : Diagram} {n j : ℕ}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hj : 0 < j) (hJ : j < span D)
    (hTop : (cellProfile (ω.compose D)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (h : j * ω.period.toNat + (ω.width + 1) ≤ n + 1) :
    emptyRibbonPhysicalQ (ω.compose D) hTop (strideWindow h 0) (strideWindow h (Fin.last ω.width)) =
      if Xw D (j : ℤ) = 0 then 0 else -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ := by
  let p := ω.period.toNat
  let w := ω.width
  let a := j * p
  let F := ω.compose D
  let R : NoTailRead n := ⟨F, hTop⟩
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hWw : span ω.W = w := rfl
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have wp : (0 : ℤ) < w := by rw [hwZ]; have := hω.width_pos; omega
  have hw₀ : 0 < w := by exact_mod_cast wp
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp₀ : 0 < p := by exact_mod_cast (show (0 : ℤ) < p by rw [hpZ]; omega)
  have ha₀ : 0 < a := Nat.mul_pos hj hp₀
  have hNF : span F = n + 1 := by
    exact_mod_cast ((SkewRibbonPeriod.span_eq_xi_zero hF).trans hTop)
  have hNa : a < span F := by rw [hNF]; change a + (w + 1) ≤ n + 1 at h; omega
  obtain ⟨_, c, _⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have haC : HasPhysicalSquareCutBefore F a := c.1 j hj hJ.le
  have hbC : HasPhysicalSquareCutBefore F (a + (w + 1)) := by
    simpa only [a, p, w, add_assoc] using c.2 j hJ
  have hjoin : (a : ℤ) = (j : ℤ) * ω.period := by
    change ((j * p : ℕ) : ℤ) = _
    rw [Nat.cast_mul, hpZ]
  have hf := ordinary_no_tail_source_panel_words hω ha hp hph hD hI
    (j := (j : ℤ)) (by exact_mod_cast hj) (by exact_mod_cast hJ)
  dsimp only at hf
  simp only [← hjoin, ← hwZ] at hf
  by_cases hz : Xw D (j : ℤ) = 0
  · rw [ite_eq_left hz]
    have hprev : hwd F ((a : ℤ) - 1) = 1 := by
      have hpr : a - 1 < span F := by omega
      have hp := (physical_square_cut_after_iff_word_height hF hpr).mp
        (by rw [show a - 1 + 1 = a by omega]; exact haC)
      rwa [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one] at hp
    have hAt : hwd F (a : ℤ) = 1 := by
      have hp := hwd_succ F (k := (a : ℤ) - 1) (by omega)
      have hx : Xw F (a : ℤ) = 0 := hf.2.1
      have hy : Yw F (a : ℤ) = 0 := hf.2.2.1.trans hz
      rwa [sub_add_cancel, hprev, hx, hy, sub_self, add_zero] at hp
    have hCut := (physical_square_cut_after_iff_word_height hF hNa).mpr hAt
    exact no_tail_normalized_cut F hTop hCut _ _
      (by change a + 0 < a + 1; omega) (by change a + 1 ≤ a + w; omega)
  · rw [ite_eq_right hz]
    have hz1 : Xw D (j : ℤ) = 1 := hf.1.resolve_left hz
    refine ordinary_no_tail_actual_panel_monic R hF ha₀ h haC hbC hW hWw ?_
    intro k hk
    by_cases h0 : k = 0
    · subst k
      simp only [Nat.add_zero, Nat.cast_zero, Xw_zero, Yw_zero]
      exact ⟨hf.2.1, hf.2.2.1.trans hz1⟩
    by_cases h1 : k = w
    · subst k
      have hX : Xw ω.W (w : ℤ) = 1 := by rw [← hWw]; exact Xw_span (span_pos hW)
      have hY : Yw ω.W (w : ℤ) = 0 := by rw [← hWw]; exact Yw_span (span_pos hW)
      rw [Nat.cast_add, hX, hY]
      exact ⟨hf.2.2.2.1.trans hz1, hf.2.2.2.2.1⟩
    have hpos : (0 : ℤ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hlt : (k : ℤ) < w := by exact_mod_cast lt_of_le_of_ne hk h1
    rw [Nat.cast_add]
    exact hf.2.2.2.2.2 (k : ℤ) hpos hlt

/-- Each occupied actual internal marked corner on the specified mate has a
literal connected panel with the source mark's Schur function. The corner
allocation is taken from the original four complete readings. -/
theorem ordinary_no_tail_original_occupied_panel_class {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H)
    {j : ℕ} (hj : 0 < j) (hJ : j < span D) (σ : Bool) :
    let p := ω.period.toNat
    let w := ω.width
    let M := span D
    let n := M * p + w - 1
    let H' := if σ then rotate H else H
    ∃ (ht : (cellProfile H').2.xi 0 = ((n + 1 : ℕ) : ℤ))
      (hb : j * p + (w + 1) ≤ n + 1),
      emptyRibbonPhysicalQ H' ht (strideWindow hb 0) (strideWindow hb (Fin.last w)) ≠ 0 →
      ∃ U : Diagram, IsConnectedSkew U ∧ span U = w ∧ cellSchur U = cellSchur ω.W ∧
        ∀ k : ℕ, k ≤ w → Xw H' ((j * p + k : ℕ) : ℤ) = Xw U k ∧
          Yw H' ((j * p + k : ℕ) : ℤ) = Yw U k := by
  intro p w M n H'
  let F := ω.compose D
  have hF := hω.1.isConnectedSkew_compose hD
  have hW := hω.nonemptyMark.2.1
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hw : 0 < w := by
    have hh := hω.width_pos
    rw [← hwZ] at hh
    exact_mod_cast (show (0 : ℤ) < w by omega)
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp₀ : 0 < p := by exact_mod_cast (show (0 : ℤ) < p by rw [hpZ]; omega)
  have hwP : w < p := by
    exact_mod_cast (show (w : ℤ) < p by rw [hwZ, hpZ]; exact hω.width_lt_period)
  have hSize : n + 1 = M * p + w := by dsimp only [n]; omega
  obtain ⟨hNF, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  have hNH : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hF hH hwhole).symm.trans hNF
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hF hH hwhole hNF hwP cF cFr
  have top (E : Diagram) (hE : IsConnectedSkew E) (hN : span E = M * p + w) :
      (cellProfile E).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hE, hN, ← hSize]
  let HS : Bool → NoTailRead n
    | false => ⟨H, top H hH hNH⟩
    | true => ⟨rotate H, top _ (isConnectedSkew_rotate hH) (span_rotate.trans hNH)⟩
  let FS : Bool → NoTailRead n
    | false => ⟨F, top F hF hNF⟩
    | true => ⟨rotate F, top _ (isConnectedSkew_rotate hF) (span_rotate.trans hNF)⟩
  have hA : 0 < j * p := Nat.mul_pos hj hp₀
  have hB : j * p + (w + 1) ≤ n + 1 := by
    have hh := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hJ)
    rw [Nat.succ_mul] at hh
    change j * p + p ≤ M * p at hh
    have hw₁ : w + 1 ≤ p := Nat.succ_le_of_lt hwP
    rw [hSize]
    omega
  have hPair : (HS false).Q + (HS true).Q = (FS false).Q + (FS true).Q :=
    no_tail_q_pair hF hH hwhole (FS false).top (FS true).top (HS false).top (HS true).top
  have hCuts (E : NoTailRead n)
      (he : E ∈ ({HS false, HS true, FS false, FS true} : Set (NoTailRead n))) :
      HasPhysicalSquareCutBefore E.diagram (j * p) ∧
        HasPhysicalSquareCutBefore E.diagram (j * p + (w + 1)) := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨cH.1 j hj hJ.le, by simpa only [Nat.add_assoc] using cH.2 j hJ⟩
    · exact ⟨cHr.1 j hj hJ.le, by simpa only [Nat.add_assoc] using cHr.2 j hJ⟩
    · exact ⟨cF.1 j hj hJ.le, by simpa only [Nat.add_assoc] using cF.2 j hJ⟩
    · exact ⟨cFr.1 j hj hJ.le, by simpa only [Nat.add_assoc] using cFr.2 j hJ⟩
  let entry (E : NoTailRead n) := E.Q (strideWindow hB 0) (strideWindow hB (Fin.last w))
  have hEntries := ordinary_actual_marked_top_pair HS FS hw hB hPair hCuts
  have hMatch : entry (HS σ) = entry (FS false) ∨ entry (HS σ) = entry (FS true) := by
    cases σ
    · rcases hEntries with h | h
      · exact Or.inl h.1
      · exact Or.inr h.1
    · rcases hEntries with h | h
      · exact Or.inr h.2
      · exact Or.inl h.2
  have hf : entry (FS false) = if Xw D (j : ℤ) = 0 then 0
      else -(noTailPanelMonic (cellProfile ω.W).2)⁻¹ :=
    ordinary_no_tail_source_panel_top hω ha hp hph hD hI hj hJ (FS false).top hB
  have hfr : entry (FS true) = if Xw (rotate D) (j : ℤ) = 0 then 0
      else -(noTailPanelMonic (cellProfile (rotate ω.W)).2)⁻¹ := by
    have hHT : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
    have hPT : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
      simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
    have hre : ω.rotate.compose (rotate D) = rotate F := MarkedInner.rotate_compose hD.2.1 ω
    have hh : (cellProfile (ω.rotate.compose (rotate D))).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
      rw [hre]
      exact (FS true).top
    have hj' : j < span (rotate D) := by rwa [span_rotate]
    have hIr : SkewRibbonPeriod.interior (rotate D) = ∅ := by
      have hcard : (rotate D).card = D.card := by
        rw [SkewGluing.rotate, Finset.card_image_of_injective _ neg_injective]
      rw [SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span (isConnectedSkew_rotate hD).1,
        hcard, span_rotate]
      exact (SkewRibbonPeriod.interior_eq_empty_iff_card_eq_span hD.1).mp hI
    have hx : j * ω.rotate.period.toNat + (ω.rotate.width + 1) ≤ n + 1 := by
      rwa [MarkedInner.period_rotate, MarkedInner.width_rotate]
    have hs := ordinary_no_tail_source_panel_top hω.rotate hHT (by rwa [MarkedInner.period_rotate])
      hPT (isConnectedSkew_rotate hD) hIr hj hj' hh hx
    have hTransport (E U : Diagram) (q v : ℕ)
        (he : E = rotate F) (hq : q = p) (hv : v = w)
        (hu : noTailPanelMonic (cellProfile U).2 =
          noTailPanelMonic (cellProfile (rotate ω.W)).2)
        (t : (cellProfile E).2.xi 0 = ((n + 1 : ℕ) : ℤ)) (hb : j * q + (v + 1) ≤ n + 1)
        (hs : emptyRibbonPhysicalQ E t (strideWindow hb 0) (strideWindow hb (Fin.last v)) =
          if Xw (rotate D) (j : ℤ) = 0 then 0 else -(noTailPanelMonic (cellProfile U).2)⁻¹) :
        entry (FS true) = if Xw (rotate D) (j : ℤ) = 0 then 0
          else -(noTailPanelMonic (cellProfile (rotate ω.W)).2)⁻¹ := by
      subst E
      subst q
      subst v
      exact hs.trans (by rw [hu])
    have hp' : ω.rotate.period.toNat = p := congrArg Int.toNat (MarkedInner.period_rotate ω)
    have hw' : ω.rotate.width = w := MarkedInner.width_rotate ω
    have ht : ω.rotate.W = translate (-ω.v) (rotate ω.W) := by
      change rotate (translate ω.v ω.W) = _
      exact rotate_translate_eq ω.v ω.W
    have hprof : cellProfile ω.rotate.W = cellProfile (rotate ω.W) := by
      rw [ht, cellProfile_translate (isConnectedSkew_rotate hW) (-ω.v)]
    have hmono := congrArg (fun Q : AnyProfile => noTailPanelMonic Q.2) hprof
    exact hTransport (ω.rotate.compose (rotate D)) ω.rotate.W ω.rotate.period.toNat ω.rotate.width
      hre hp' hw' hmono hh hx hs
  have hEq : (HS σ).diagram = H' := by cases σ <;> rfl
  have hT : (cellProfile H').2.xi 0 = ((n + 1 : ℕ) : ℤ) :=
    hEq ▸ (HS σ).top
  refine ⟨hT, hB, ?_⟩
  intro hl
  have hl' : entry (HS σ) ≠ 0 := by
    cases σ <;> exact hl
  have hConn (s : Bool) : IsConnectedSkew (HS s).diagram := by
    cases s
    · exact hH
    · exact isConnectedSkew_rotate hH
  have hc := hCuts (HS σ) (by cases σ <;> simp)
  have c₂ : HasPhysicalSquareCutBefore (HS σ).diagram (j * p + w + 1) := by
    simpa only [Nat.add_assoc] using hc.2
  obtain ⟨U, hU, hUw, hWords⟩ := ordinary_no_tail_read_live_panel (HS σ) (hConn σ)
    hA hw hB hc.1 c₂ hl'
  have hMono := ordinary_no_tail_actual_panel_monic (HS σ) (hConn σ)
    hA hB hc.1 hc.2 hU hUw hWords
  have hSchur : cellSchur U = cellSchur ω.W := by
    rcases hMatch with he | he
    · rw [hf] at he
      split_ifs at he with hb
      · exact (hl' he).elim
      · exact ordinary_no_tail_same_monic_schur hU hW
          (inv_injective (neg_injective (hMono.symm.trans he)))
    · rw [hfr] at he
      split_ifs at he with hb
      · exact (hl' he).elim
      · exact (ordinary_no_tail_same_monic_schur hU (isConnectedSkew_rotate hW)
          (inv_injective (neg_injective (hMono.symm.trans he)))).trans (cellSchur_rotate ω.W)
  exact ⟨U, hU, hUw, hSchur, by simpa only [hEq] using hWords⟩

end SkewRestorationBash
