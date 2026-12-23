/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.PlacedSegment
import SkewRestorationBash.PlacedStart
import SkewRestorationBash.OrdinaryBalancedPrivateResidues
import SkewRestorationBash.NativeProbeFlags

/-!
# A placed private prime is a native birth start

A complete placed copy of the selected prime in a connected whole, at a positive position `i` with
both square cuts, is a placed segment of the proper flag list of the whole, hence one interior block
whose determinant is the prime, and `i` is in the list of native birth starts.  The converse is
false, since the list tests divisibility of the block determinant.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate

/-- The proper flags of the profile of a connected diagram are its closed words, at an interior
position. -/
theorem diagram_flag_words {F : Diagram} (hF : IsConnectedSkew F) {k : ℤ} (hk0 : 0 < k)
    (hk : k < (span F : ℤ)) :
    (k ∈ Set.range (fun i : Fin (cellProfile F).1 =>
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2).xi i.succ) ↔ Xw F k = 1) ∧
      (k ∈ Set.range (fun i : Fin (cellProfile F).1 =>
        (SkewRibbonPeriod.toCornerProfile (cellProfile F).2).zeta i.castSucc) ↔ Yw F k = 1) := by
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  let P := SkewRibbonPeriod.toCornerProfile (cellProfile F).2
  have hPc : P.cells = (cellProfile F).2.cells := rfl
  have hsp : span P.cells = span F := by
    rw [hPc]; conv_rhs => rw [hv]
    rw [span_translate]
  have hPconn : IsConnectedSkew P.cells := by
    rw [hPc]; exact (cellProfile F).2.isConnectedSkew_cells
  have hh := original_profile_proper_flag_words P hk0 (by rw [hsp]; exact hk)
  have hw : Xw F k = Xw P.cells k ∧ Yw F k = Yw P.cells k := by
    have hk' : k < (span P.cells : ℤ) := by rw [hsp]; exact hk
    have hT : F = translate v P.cells := by rw [hPc]; exact hv
    have hXF : Xw F k = Xw (translate v P.cells) k := congrArg (fun G => Xw G k) hT
    have hYF : Yw F k = Yw (translate v P.cells) k := congrArg (fun G => Yw G k) hT
    rw [hXF, hYF, Xw_of_mem (by omega) (by rw [span_translate]; exact hk'),
      Yw_of_mem (by omega) (by rw [span_translate]; exact hk'),
      Xw_of_mem (by omega) hk', Yw_of_mem (by omega) hk',
      wordB_translate hPconn v (by omega) hk', wordA_translate hPconn v (by omega) hk']
    exact ⟨rfl, rfl⟩
  rw [hw.1, hw.2]
  exact hh

/-- A physical square cut is a square cut of the proper flags of the profile of the diagram. -/
theorem physical_cut_xi_zeta {F : Diagram} {L : ℕ} (h : HasPhysicalSquareCutBefore F L)
    (k : Fin (cellProfile F).1) :
    ((SkewRibbonPeriod.toCornerProfile (cellProfile F).2).xi k.succ < (L : ℤ) ↔
      (SkewRibbonPeriod.toCornerProfile (cellProfile F).2).zeta k.castSucc < (L : ℤ)) := by
  unfold HasPhysicalSquareCutBefore at h
  have hk := h k
  simp only [SkewCoframeRigidity.Coframe.rowPos, SkewCoframeRigidity.Coframe.colPos,
    SkewAreaInduction.profileBetaDiagram] at hk
  have hz : (cellProfile F).2.zeta (Fin.last (cellProfile F).1) = 0 := (cellProfile F).2.zeta_last
  rw [hz, sub_zero, sub_zero] at hk
  have h1 : 0 ≤ (cellProfile F).2.xi k.succ := ((cellProfile F).2.xi_pos _).le
  have h2 : 0 ≤ (cellProfile F).2.zeta k.castSucc := (cellProfile F).2.zeta_nonneg _
  change (cellProfile F).2.xi k.succ < (L : ℤ) ↔ (cellProfile F).2.zeta k.castSucc < (L : ℤ)
  have e1 : (((cellProfile F).2.xi k.succ).toNat : ℤ) = (cellProfile F).2.xi k.succ :=
    Int.toNat_of_nonneg h1
  have e2 : (((cellProfile F).2.zeta k.castSucc).toNat : ℤ) = (cellProfile F).2.zeta k.castSucc :=
    Int.toNat_of_nonneg h2
  constructor
  · intro hx
    have : ((cellProfile F).2.xi k.succ).toNat < L := by omega
    have := hk.mp this
    omega
  · intro hx
    have : ((cellProfile F).2.zeta k.castSucc).toNat < L := by omega
    have := hk.mpr this
    omega

/-- **A placed private prime is a native birth start.** -/
theorem placed_prime_mem_starts {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} (i j : Fin (N + 1))
    (hi : 0 < i.val) (h : OrdinaryPlacedPrivatePrime R i j (CornerGluing.cellSchur D hD.1)) :
    (i.val : ℤ) ∈ selectedNativeBirthStarts (hD := hD)
      (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2) := by
  classical
  obtain ⟨U, hU, hπ, hj, cL, cR, hWords⟩ := h
  let P := SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2
  let PU := SkewRibbonPeriod.toCornerProfile (cellProfile U).2
  have hspanR : (span R.diagram : ℤ) = ((N + 1 : ℕ) : ℤ) := by
    rw [SkewRibbonPeriod.span_eq_xi_zero hR]; exact R.top
  have hxi0 : PU.xi 0 = (span U : ℤ) := by
    have := SkewRibbonPeriod.span_eq_xi_zero hU
    exact this.symm
  have hBpos1 := span_pos hU
  have hBpos : 0 < span U := by omega
  have hjN : j.val < N + 1 := j.isLt
  -- window words
  have hW : ∀ x : ℤ, 0 ≤ x → x ≤ (span U : ℤ) →
      Xw R.diagram ((i.val : ℤ) + x) = Xw U x ∧ Yw R.diagram ((i.val : ℤ) + x) = Yw U x := by
    intro x hx0 hx1
    have := hWords x.toNat (by omega)
    have e : ((i.val + x.toNat : ℕ) : ℤ) = (i.val : ℤ) + x := by push_cast; omega
    have e2 : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx0
    rw [e, e2] at this
    exact this
  have hjz : (j.val : ℤ) = (i.val : ℤ) + (span U : ℤ) := by exact_mod_cast hj
  have hjN' : (j.val : ℤ) ≤ (N : ℤ) := by exact_mod_cast Nat.lt_succ_iff.mp hjN
  have hspR : (span R.diagram : ℤ) = (N : ℤ) + 1 := by rw [hspanR]; push_cast; ring
  have hi0 : (0 : ℤ) < (i.val : ℤ) := by exact_mod_cast hi
  have hzltB : ∀ l : Fin ((cellProfile U).1 + 1), PU.zeta l < (span U : ℤ) := by
    intro l
    have h1 := PU.xi_sub_zeta l
    have h2 : (0 : ℤ) < PU.r l := by exact_mod_cast PU.r_pos l
    have h3 := PU.xi_strictAnti.antitone (Fin.zero_le l)
    rw [← hxi0]
    omega
  have hrows : ∀ x : ℤ, 0 ≤ x → x ≤ (span U : ℤ) →
      ((∃ k : Fin (cellProfile R.diagram).1, P.xi k.succ = (i.val : ℤ) + x) ↔
        ∃ l : Fin ((cellProfile U).1 + 1), PU.xi l = x) := by
    intro x hx0 hxB
    rcases (show x = 0 ∨ x = (span U : ℤ) ∨ (0 < x ∧ x < (span U : ℤ)) by omega) with
      rfl | rfl | ⟨hx1, hx2⟩
    · constructor
      · rintro ⟨k, hk⟩
        have hmem : ((i.val : ℤ) + 0) ∈ Set.range (fun k : Fin (cellProfile R.diagram).1 =>
            P.xi k.succ) := ⟨k, hk⟩
        have h1 := (diagram_flag_words hR (by omega) (by omega)).1.mp hmem
        rw [(hW 0 le_rfl (by omega)).1, Xw_zero] at h1
        omega
      · rintro ⟨l, hl⟩
        have := PU.xi_pos l
        omega
    · constructor
      · intro _; exact ⟨0, hxi0⟩
      · intro _
        have hX : Xw R.diagram ((i.val : ℤ) + (span U : ℤ)) = 1 := by
          rw [(hW _ (by omega) le_rfl).1, Xw_span hBpos1]
        exact (diagram_flag_words hR (by omega) (by omega)).1.mpr hX
    · constructor
      · rintro ⟨k, hk⟩
        have hmem : ((i.val : ℤ) + x) ∈ Set.range (fun k : Fin (cellProfile R.diagram).1 =>
            P.xi k.succ) := ⟨k, hk⟩
        have hX := (diagram_flag_words hR (by omega) (by omega)).1.mp hmem
        rw [(hW x hx0 hxB).1] at hX
        obtain ⟨l, hl⟩ := (diagram_flag_words hU hx1 (by omega)).1.mpr hX
        exact ⟨l.succ, hl⟩
      · rintro ⟨l, hl⟩
        cases l using Fin.cases with
        | zero => rw [hxi0] at hl; omega
        | succ l' =>
          have hmem : x ∈ Set.range (fun i : Fin (cellProfile U).1 => PU.xi i.succ) := ⟨l', hl⟩
          have hX := (diagram_flag_words hU hx1 (by omega)).1.mp hmem
          have hX' : Xw R.diagram ((i.val : ℤ) + x) = 1 := by rw [(hW x hx0 hxB).1]; exact hX
          obtain ⟨k, hk⟩ := (diagram_flag_words hR (by omega) (by omega)).1.mpr hX'
          exact ⟨k, hk⟩
  have hcols : ∀ x : ℤ, 0 ≤ x → x ≤ (span U : ℤ) →
      ((∃ k : Fin (cellProfile R.diagram).1, P.zeta k.castSucc = (i.val : ℤ) + x) ↔
        ∃ l : Fin ((cellProfile U).1 + 1), PU.zeta l = x) := by
    intro x hx0 hxB
    rcases (show x = 0 ∨ x = (span U : ℤ) ∨ (0 < x ∧ x < (span U : ℤ)) by omega) with
      rfl | rfl | ⟨hx1, hx2⟩
    · constructor
      · intro _; exact ⟨Fin.last _, PU.zeta_last⟩
      · intro _
        have hY : Yw R.diagram ((i.val : ℤ) + 0) = 1 := by
          rw [(hW 0 le_rfl (by omega)).2, Yw_zero]
        exact (diagram_flag_words hR (by omega) (by omega)).2.mpr hY
    · constructor
      · rintro ⟨k, hk⟩
        have hmem : ((i.val : ℤ) + (span U : ℤ)) ∈ Set.range
            (fun k : Fin (cellProfile R.diagram).1 => P.zeta k.castSucc) := ⟨k, hk⟩
        have h1 := (diagram_flag_words hR (by omega) (by omega)).2.mp hmem
        rw [(hW _ (by omega) le_rfl).2, Yw_span hBpos1] at h1
        omega
      · rintro ⟨l, hl⟩
        have := hzltB l
        omega
    · constructor
      · rintro ⟨k, hk⟩
        have hmem : ((i.val : ℤ) + x) ∈ Set.range (fun k : Fin (cellProfile R.diagram).1 =>
            P.zeta k.castSucc) := ⟨k, hk⟩
        have hY := (diagram_flag_words hR (by omega) (by omega)).2.mp hmem
        rw [(hW x hx0 hxB).2] at hY
        obtain ⟨l, hl⟩ := (diagram_flag_words hU hx1 (by omega)).2.mpr hY
        exact ⟨l.castSucc, hl⟩
      · rintro ⟨l, hl⟩
        cases l using Fin.lastCases with
        | last => rw [PU.zeta_last] at hl; omega
        | cast l' =>
          have hmem : x ∈ Set.range (fun i : Fin (cellProfile U).1 => PU.zeta i.castSucc) :=
            ⟨l', hl⟩
          have hY := (diagram_flag_words hU hx1 (by omega)).2.mp hmem
          have hY' : Yw R.diagram ((i.val : ℤ) + x) = 1 := by rw [(hW x hx0 hxB).2]; exact hY
          obtain ⟨k, hk⟩ := (diagram_flag_words hR (by omega) (by omega)).2.mpr hY'
          exact ⟨k, hk⟩
  have hcut1 : ∀ k : Fin (cellProfile R.diagram).1, P.xi k.succ < (i.val : ℤ) ↔
      P.zeta k.castSucc < (i.val : ℤ) := fun k => physical_cut_xi_zeta cL k
  have hcut2 : ∀ k : Fin (cellProfile R.diagram).1,
      P.xi k.succ < (i.val : ℤ) + (span U : ℤ) + 1 ↔
        P.zeta k.castSucc < (i.val : ℤ) + (span U : ℤ) + 1 := by
    intro k
    have := physical_cut_xi_zeta cR k
    have e : ((j.val + 1 : ℕ) : ℤ) = (i.val : ℤ) + (span U : ℤ) + 1 := by push_cast; omega
    rw [e] at this
    exact this
  obtain ⟨f, hf, hxf, hzf, hT⟩ := placed_segment (fun k : Fin (cellProfile R.diagram).1 => P.xi k.succ)
    (fun k => P.zeta k.castSucc)
    (fun a b hab => P.xi_strictAnti (Fin.succ_lt_succ_iff.mpr hab))
    (fun a b hab => P.zeta_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr hab)) PU.xi PU.zeta
    PU.xi_strictAnti PU.zeta_strictAnti (i.val : ℤ) (span U : ℤ)
    (fun l => ⟨PU.xi_pos l, by rw [← hxi0]; exact PU.xi_strictAnti.antitone (Fin.zero_le l)⟩)
    (fun l => ⟨PU.zeta_nonneg l, hzltB l⟩) hrows hcols hcut1 hcut2
  have hπ' : CornerGluing.cellSchur D hD.1 = PU.schur := by
    have := hπ.symm.trans (cellSchur_of_isConnectedSkew hU)
    rw [this]
    exact (SkewRibbonPeriod.toCornerProfile_schur _).symm
  exact placed_segment_mem_starts (hD := hD) P PU i.val f hf hxf hzf
    (fun k => by rw [hxi0]; exact hT k) hcut1 hπ'

open Classical in
/-- **Lower bound on the native birth starts.**  The number of positive positions `i ≤ m` that carry a
placed private prime is at most the number of native birth starts at most `m`. -/
theorem placed_starts_card_le {N : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D} (m : ℕ) :
    ((Finset.range (m + 1)).filter fun i => ∃ (hi : i < N + 1) (j : Fin (N + 1)), 0 < i ∧
        OrdinaryPlacedPrivatePrime R ⟨i, hi⟩ j (CornerGluing.cellSchur D hD.1)).card ≤
      ((selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x ≤ (m : ℤ))).length := by
  set S := (Finset.range (m + 1)).filter fun i => ∃ (hi : i < N + 1) (j : Fin (N + 1)), 0 < i ∧
        OrdinaryPlacedPrivatePrime R ⟨i, hi⟩ j (CornerGluing.cellSchur D hD.1) with hS
  set L := (selectedNativeBirthStarts (hD := hD)
        (SkewRibbonPeriod.toCornerProfile (cellProfile R.diagram).2)).filter
          fun x => decide (x ≤ (m : ℤ)) with hL
  have hsub : S.image (fun i : ℕ => (i : ℤ)) ⊆ L.toFinset := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    simp only [hS, Finset.mem_filter, Finset.mem_range] at hi
    obtain ⟨him, hi', j, hi0, hpl⟩ := hi
    simp only [hL, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨placed_prime_mem_starts R hR ⟨i, hi'⟩ j hi0 hpl, by exact_mod_cast Nat.lt_succ_iff.mp him⟩
  calc S.card = (S.image (fun i : ℕ => (i : ℤ))).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
    _ ≤ L.toFinset.card := Finset.card_le_card hsub
    _ ≤ L.length := List.toFinset_card_le L

end SkewRestorationBash
