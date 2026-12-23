/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionCell.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Grid.FreeActionCellGrid
import SkewRestorationClock.Grid.FreeActionT1Layout
import SkewRestorationClock.Grid.FreeActionLocChart
import SkewRestorationClock.Grid.FreeActionCellComp
import SkewRestorationClock.Grid.FreeActionStripEndChart
import SkewRestorationClock.Grid.FreeActionStripEndReg
import SkewRestorationClock.Grid.FreeActionMarkChoice
import SkewRestorationClock.Grid.FreeActionDirComp
import SkewRestorationClock.Grid.CapIdentChart
import SkewRestorationClock.Grid.FreeActionCapTie
import SkewRestorationClock.Grid.FreeActionLowEnds
import SkewRestorationClock.Strip.RowOuter

/-!
# `lem:free-action` at the head `a = 1`, `t = 1`: the cell

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, `a = 1`, `B - A = p + w`).

`lem_free_action_cell`: for a proper legal chart source `χ` of pitch `p` and width `w` over a connected outer of span `M`, any Schur mate `P₂`, a positive component `[A, B]` of the mate
with `B - A = p + w`, the induction hypothesis `hIH`, the windows of the mark of the chart against the
mate, and the head `1` not covered by a large component of the mate, the principal head block at `p`
of the mate's projection acts on every `x ∈ ker ρ` as the native projection `P_{L₀}`
(`FreeHeadAction P₂ p M 1 w`, written out).  The ends of the strip chain are a cell or a parent of
`exists_end_kind` over the row strip of span `M + 2`; the border is the existential one of
`normalBorder_loc_chart_source`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Ribbon SkewRestorationClock.Compensation
  SkewRestorationClock.Windows SkewRestorationClock.Strip SkewRestorationClock.Cell PowerSeries Matrix

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 1000000
set_option maxHeartbeats 8000000

/-- The span of the cells of an occurrence component is the span of the occurrence. -/
theorem span_occ_comp {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ} (O : ProfileOcc P f s)
    {k : ℕ} (hk : k < O.r) :
    SkewGluing.span (compProfile (O.flags.comp k hk)).cells = s := by
  have h2 : SkewGluing.span (compProfile (O.flags.comp k hk)).cells =
      Prof.span (compProfile (O.flags.comp k hk)) := Prof.span_cells
  rw [h2, span_compProfile]
  have := O.e_eq k hk
  omega

/-- **`lem_free_action_cell` for a mark `ωK` of the mate that is the mark of the chart or its half-turn,
with the windows in the matching form.** -/
theorem lem_free_action_cell_core_tied {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hcell : B - A = p + w)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (ωK : MarkedInner) (hKwin : WindowsAgree p ωK.E P₂.cells)
    (hwindows : (ωK = χ.ω ∧ WindowsAgree p χ.ω.E P₂.cells) ∨
      (ωK = χ.ω.rotate ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P₂ p w M cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w (endGram P₂ w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p) (w + 1)) jtSeries
          (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x := by
  have hω : χ.ω.IsLegal := hχ.2.2.2
  have hωp : χ.ω.period = (p : ℤ) := by rw [← hper]; rfl
  obtain ⟨hspF, -, hM2, hp2, hwp⟩ := IsProperLegalOfPitch.span_data ⟨hχ, hper⟩ hch
  rw [hspD, hwid] at hspF
  rw [hwid] at hwp
  rw [hspD] at hM2
  have hKspan : span χ.ω.E = p + w := by
    have hspE : (span χ.ω.E : ℤ) = χ.ω.period + χ.ω.width := hω.1.span_eq
    rw [hωp, hwid] at hspE
    exact_mod_cast hspE
  have hp0 : 0 < p := by omega
  have hf2 : 2 ≤ p := by omega
  have hwlt : w + 1 ≤ p := by omega
  have hlegR : χ.ω.rotate.IsLegal := MarkedInner.isLegal_rotate hω
  have hperR : χ.ω.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωp
  have hKfacts : ωK.IsLegal ∧ ωK.period = (p : ℤ) ∧ ωK.width = w ∧ span ωK.E = p + w := by
    rcases hwindows with ⟨rfl, -⟩ | ⟨rfl, -⟩
    · exact ⟨hω, hωp, hwid, hKspan⟩
    · refine ⟨hlegR, hperR, by rw [MarkedInner.width_rotate]; exact hwid, ?_⟩
      have hspE : (span χ.ω.rotate.E : ℤ) = χ.ω.rotate.period + χ.ω.rotate.width :=
        hlegR.1.span_eq
      rw [hperR, MarkedInner.width_rotate, hwid] at hspE
      exact_mod_cast hspE
  obtain ⟨hωK, hωKp, hωKw, hωKspan⟩ := hKfacts
  have hωKr : ωK.rotate.IsLegal := MarkedInner.isLegal_rotate hωK
  have hωKrp : ωK.rotate.period = (p : ℤ) := (MarkedInner.period_rotate _).trans hωKp
  -- the border and layout data
  obtain ⟨S, i, DL, DR, hi, hDL, hDR, hLs, hRs, AK, t, hAK, hst, ht1, hspAK, hspL, hspR,
    ⟨D₀, u₀, hD₀, hsD₀, hcellsQ⟩, -, ⟨uK, huK⟩, hle, hsm, hP, hYc, hL, hR⟩ :=
    normalBorder_loc_chart_source (a := 1) hS hχ hch hper hwid hspD h0 hl hIH hωK hωKp hωKspan hKwin
      (Or.inl rfl) hfree
  have ht : t = 1 := by
    have h1 : t * p = 1 * p := by omega
    exact Nat.eq_of_mul_eq_mul_right hp0 h1
  subst ht
  obtain ⟨hspan, -, hcut1, hcut2, c1, cH, -, c, r', hfe, hc, hcS, hr, hpS⟩ :=
    t1_layout hS hχ hch hper hwid hspD h0 hl hIH hωK hωKp hωKspan hKwin hfree
  have hf := S.hf
  have hSf := S.top_mem
  have hSv : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = B - A := PNat.toPNat'_coe (by omega)
  have hmcE : Prof.span (compProfile h0) = B - A := span_compProfile h0
  have hQS0 : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = SkewGluing.span (compProfile h0).cells := by
    have h1 : SkewGluing.span (compProfile h0).cells = Prof.span (compProfile h0) := Prof.span_cells
    rw [h1, hmcE, hSv]
  -- the row strip
  set N : ℕ := M + 2 with hN
  have hNpos : 0 < N := by omega
  have hRc := rowOuter_connected N hNpos
  have hspN := span_rowOuter N hNpos
  have hrowN : ∀ i, 1 ≤ i → i ≤ N → wordY (rowOuter N hNpos) i = 0 :=
    fun i h1 _ => wordY_rowOuter N hNpos i h1
  have hRrc : IsConnectedSkew (rotate (rowOuter N hNpos)) := SkewGluing.isConnectedSkew_rotate hRc
  have hsprN : span (rotate (rowOuter N hNpos)) = N := by rw [SkewGluing.span_rotate]; exact hspN
  have hrowNr := wordY_rotate_row hRc hspN hrowN
  have hRX1 : wordX (rowOuter N hNpos) 1 = 0 := wordX_rowOuter N hNpos 1 (by omega)
  have hRX1r : wordX (rotate (rowOuter N hNpos)) 1 = 0 := by
    rw [wordX_rotate hRc (by omega), hspN]
    exact wordY_rowOuter N hNpos _ (by omega)
  -- the terminal values of the cells
  have hcellSp : ∀ (ω' : MarkedInner) (_ : ω'.IsLegal) (_ : ω'.period = (p : ℤ))
      (_ : ω'.width = w) (D : Diagram) (_ : IsConnectedSkew D) (_ : span D = 1),
      (((B - A : ℕ).toPNat' : ℕ+) : ℕ) = Prof.span (cellProfile (ω'.compose D)).2 := by
    intro ω' h1 h2 h3 D hD hD1
    rw [span_bd (h1.isConnectedSkew_compose hD), span_compose_nat h1 h2 hD, hD1, h3, hSv]
    omega
  have hSQ1 : ∀ (k : ℕ) (hk : k < S.O₁.r), (((B - A : ℕ).toPNat' : ℕ+) : ℕ) =
      SkewGluing.span (compProfile (S.O₁.flags.comp k hk)).cells := fun k hk => by
    rw [span_occ_comp S.O₁ hk, hSv]
  have hSQ2 : (((B - A : ℕ).toPNat' : ℕ+) : ℕ) =
      SkewGluing.span (compProfile (S.O₂.flags.comp 0 S.O₂.r_pos)).cells := by
    rw [span_occ_comp S.O₂ S.O₂.r_pos, hSv]
  have hMr : 2 ≤ M := by omega
  have hspL' : 1 ≤ span DL ∧ span DL < N := by rcases hspL with h | h <;> rw [h] <;> omega
  have hspR' : 1 ≤ span DR ∧ span DR < N := by rcases hspR with h | h <;> rw [h] <;> omega
  -- the ends
  obtain ⟨EL, hELω, hELA, hELR, hELdir⟩ := exists_end_kind (N := N) hf hω hωp hf2 hDL hRc hspN
    (by omega) hrowN hRX1 hspL'.1 hspL'.2 (fun h1 => by
      refine ⟨_, hcellSp χ.ω hω hωp hwid DL hDL h1, hSf, ?_⟩
      rcases hLs with ⟨-, rfl⟩ | ⟨k, hk, -, u, hu⟩
      · omega
      · exact hφ_of_component_sign _ hu hfe hc hcS hr (compProfile_schur_occ S.O₁ hk)
          (hSQ1 k hk) hSf)
  obtain ⟨ER, hERω', hERA, hERR', hERdir⟩ := exists_end_kind (N := N) hf hlegR hperR hf2
    (SkewGluing.isConnectedSkew_rotate hDR) hRrc hsprN (by omega) hrowNr hRX1r
    (by rw [SkewGluing.span_rotate]; exact hspR'.1) (by rw [SkewGluing.span_rotate]; exact hspR'.2)
    (fun h1 => by
      have h1' : span DR = 1 := by rw [SkewGluing.span_rotate] at h1; exact h1
      refine ⟨_, hcellSp χ.ω.rotate hlegR hperR (by rw [MarkedInner.width_rotate]; exact hwid) _
        (SkewGluing.isConnectedSkew_rotate hDR) h1, hSf, ?_⟩
      rcases hRs with ⟨-, rfl⟩ | ⟨k, hk, -, u, hu⟩
      · omega
      · exact hφ_of_component_sign_rot _ hDR hu hfe hc hcS hr (compProfile_schur_occ S.O₁ hk)
          (hSQ1 k hk) hSf)
  obtain ⟨RY, hRYsel, hRYc, hRYspan, hRYrow, hRYX1⟩ : ∃ RY : Diagram,
      ((ωK.rotate = χ.ω ∧ RY = rowOuter N hNpos) ∨
        (ωK.rotate = χ.ω.rotate ∧ RY = rotate (rowOuter N hNpos))) ∧
      IsConnectedSkew RY ∧ span RY = N ∧ (∀ i, 1 ≤ i → i ≤ N → wordY RY i = 0) ∧
      wordX RY 1 = 0 := by
    rcases hwindows with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨rotate (rowOuter N hNpos), Or.inr ⟨by rw [h1], rfl⟩, hRrc, hsprN, hrowNr, hRX1r⟩
    · exact ⟨rowOuter N hNpos, Or.inl ⟨by rw [h1, MarkedInner.rotate_rotate], rfl⟩, hRc, hspN,
        hrowN, hRX1⟩
  obtain ⟨EY, hEYω, hEYA, hEYR, hEYdir⟩ := exists_end_kind (N := N) hf hωKr hωKrp hf2
    (SkewGluing.isConnectedSkew_rotate hAK) hRYc hRYspan (by omega) hRYrow hRYX1
    (by rw [SkewGluing.span_rotate]; omega) (by rw [SkewGluing.span_rotate]; omega)
    (fun h1 => by
      refine ⟨_, hcellSp ωK.rotate hωKr hωKrp (by rw [MarkedInner.width_rotate]; exact hωKw) _
        (SkewGluing.isConnectedSkew_rotate hAK) h1, hSf, ?_⟩
      exact hφ_of_component_sign_rot _ hAK huK hfe hc hcS hr
        (compProfile_schur_occ S.O₂ S.O₂.r_pos) hSQ2 hSf)
  have hw2 : EL.ω.width = w := by rw [hELω]; exact hwid
  have hwY : EY.ω.width = EL.ω.width := by
    rw [hEYω, hw2, MarkedInner.width_rotate, hωKw]
  have hwR : ER.ω.width = EL.ω.width := by
    rw [hERω', hELω, MarkedInner.width_rotate]
  have hERω : ER.ω = EL.ω.rotate := by rw [hERω', hELω]
  have hERR : ER.R = rotate EL.R := by rw [hERR', hELR]
  have hspP : Prof.span P₂ = M * p + EL.ω.width := by rw [hspan, hw2]
  have hspH : SkewGluing.span P₂.cells = M * p + w := by
    have h1 : SkewGluing.span P₂.cells = Prof.span P₂ := Prof.span_cells
    rw [h1, hspan]
  obtain ⟨cs, s₀, t₀, R₀, C₀, hbase, hI, hT, hcs, hct, hcR, hcC⟩ := capIdentification_of_mark_bdd (ω := ωK)
    (H := P₂.cells) (p := p) (w := w) (M := M) hωK hωKp hωKspan hp2 P₂.isConnectedSkew_cells hspH
    (by omega) hKwin
  have key : ∀ w' : ℕ, EL.ω.width = w' →
      ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P₂ p w' M cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w' + 1)) (Fin (w' + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w' jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w' + 1) =>
            (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w' + 1) =>
            (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w' (endGram P₂ w' M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p) (w' + 1))
          jtSeries (unitU w' (endBoardInit P₂ w') jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w' (endBoardInit P₂ w') jtSeries) *ᵥ x := by
    intro w' hw'
    subst hw'
    refine ⟨cs, s₀, t₀, R₀, C₀, ⟨hbase, by rw [hw2]; exact hI, by rw [hw2]; exact hT,
      by rw [hw2]; exact hcs, by rw [hw2]; exact hct, by rw [hw2]; exact hcR,
      by rw [hw2]; exact hcC⟩, ?_⟩
    intro L₀ h₀
    have hd : 1 * p + EL.ω.width = 1 * p + w := by rw [hw2]
    have hNp : 2 * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
    have hMp : p ≤ M * p := Nat.le_mul_of_pos_left p (by omega)
    have hMN : M * p ≤ N * p := Nat.mul_le_mul_right p (by omega)
    have hgr : ∀ (ω' : MarkedInner) (R' : Diagram) (n : ℕ),
        ((ω' = χ.ω ∧ R' = rowOuter N hNpos) ∨
          (ω' = χ.ω.rotate ∧ R' = rotate (rowOuter N hNpos))) →
        GriddedBelow p n (gammaPair (ω'.compose R') * (gammaPair (EL.ω.compose EL.R))⁻¹) := by
      intro ω' R' n h
      refine gammaPair_ratio_one (by omega) (ω := EL.ω) (R := EL.R) EL.hω EL.hR ?_
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1.trans hELω.symm, h2.trans hELR.symm⟩
      · exact Or.inr ⟨by rw [h1, hELω], by rw [h2, hELR]⟩
    have hmarkY : (EY.ω = χ.ω ∧ EY.R = rowOuter N hNpos) ∨
        (EY.ω = χ.ω.rotate ∧ EY.R = rotate (rowOuter N hNpos)) := by
      rcases hRYsel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hEYω.trans h1, hEYR.trans h2⟩
      · exact Or.inr ⟨hEYω.trans h1, hEYR.trans h2⟩
    have hgridQ : GriddedBelow p (Prof.span (compProfile h0) - 1 * p + 1)
        (gOf (Prof.span (compProfile h0)) jtSeries (Prof.properPaddedInverse (compProfile h0)) *
          (gammaPair (EY.ω.compose EY.R))⁻¹) := by
      have hΓ : gammaPair (EY.ω.compose EY.R) = gammaPair (ωK.compose (rotate RY)) := by
        rw [hEYω, hEYR]
        have := gammaPair_rotate_compose hωKr hRYc
        rw [MarkedInner.rotate_rotate] at this
        exact this.symm
      rw [hΓ]
      exact gridded_G_cell hωK hωKp hf2 hD₀ (SkewGluing.isConnectedSkew_rotate hRYc) hsD₀
        (by rw [SkewGluing.span_rotate]; exact hRYspan) (by omega)
        (wordY_rotate_row hRYc hRYspan hRYrow) (compProfile h0)
        (v := u₀) hcellsQ (by rw [hmcE, hcell, one_mul, Nat.add_sub_cancel_left]; exact hwlt)
    have hdirL : EndDirAlong EL EL.ω EL.R (N * p + w) :=
      hELdir EL.ω EL.R _ (by rw [hELω]) (hgr _ _ _ (Or.inl ⟨rfl, rfl⟩)) (by rw [hwid])
    have hmarkY' : (ωK.rotate = χ.ω ∧ RY = rowOuter N hNpos) ∨
        (ωK.rotate = χ.ω.rotate ∧ RY = rotate (rowOuter N hNpos)) := hRYsel
    have hdirY : EndDirAlong EY EL.ω EL.R (N * p + w) :=
      hEYdir EL.ω EL.R _ (by rw [MarkedInner.width_rotate, hωKw, hw2])
        (hgr _ _ _ hmarkY') (by rw [MarkedInner.width_rotate, hωKw])
    have hdirR : EndDirAlong ER EL.ω EL.R (N * p + w) :=
      hERdir EL.ω EL.R _ (by rw [MarkedInner.width_rotate, hELω])
        (hgr _ _ _ (Or.inr ⟨rfl, rfl⟩)) (by rw [MarkedInner.width_rotate, hwid])
    have hM1 : 1 ≤ M := by omega
    have hspP' : Prof.span P₂ = M * p + (EY.ω.rotate).width := by
      rw [MarkedInner.width_rotate, hwY, ← hspP]
    have hori : (LowEnds (Finset.univ.image (Prof.properCol P₂))
          (Finset.univ.image (Prof.properRow P₂)) (EL.ω) p (EL.A) ∧
        LowEnds (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
          (EL.ω) p (rotate (ER.A)) ∧
        LowEnds (Finset.univ.image (Prof.properCol P₂)) (Finset.univ.image (Prof.properRow P₂))
          (EY.ω).rotate p (rotate (EY.A))) ∨
        (LowEnds (Finset.univ.image (Prof.properCol P₂.rotate))
          (Finset.univ.image (Prof.properRow P₂.rotate)) (EL.ω) p (EL.A) ∧
        LowEnds (Finset.univ.image (Prof.properCol P₂.rotate))
          (Finset.univ.image (Prof.properRow P₂.rotate)) (EL.ω) p (rotate (ER.A)) ∧
        LowEnds (Finset.univ.image (Prof.properCol P₂.rotate))
          (Finset.univ.image (Prof.properRow P₂.rotate)) (EY.ω) p (EY.A)) := by
      rcases hwindows with ⟨h1, hW⟩ | ⟨h1, hW⟩
      · have hWin : WindowsAgree p EL.ω.E P₂.cells := by rw [hELω]; exact hW
        have hWinK : WindowsAgree p EY.ω.rotate.E P₂.cells := by
          rw [hEYω, MarkedInner.rotate_rotate]; exact hKwin
        exact Or.inl ⟨lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P₂ (K := M) hM1 hspP hWin EL.hA,
          lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P₂ (K := M) hM1 hspP hWin
            (SkewGluing.isConnectedSkew_rotate ER.hA),
          lowEnds_of_windowsAgree (MarkedInner.isLegal_rotate EY.hω)
            ((MarkedInner.period_rotate _).trans EY.hp) EY.hf2 P₂ (K := M) hM1 hspP' hWinK
            (SkewGluing.isConnectedSkew_rotate EY.hA)⟩
      · have hspProt : Prof.span P₂.rotate = M * p + EL.ω.width := by
          rw [Domino.span_rotate_eq]; exact hspP
        have hWinR : WindowsAgree p EL.ω.E P₂.rotate.cells := by rw [hELω]; exact hW
        have hWinRY : WindowsAgree p EY.ω.E P₂.rotate.cells := by
          rw [hEYω, h1, MarkedInner.rotate_rotate]; exact hW
        have hspProtY : Prof.span P₂.rotate = M * p + EY.ω.width := by rw [hwY]; exact hspProt
        exact Or.inr ⟨lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P₂.rotate (K := M) hM1 hspProt
            hWinR EL.hA,
          lowEnds_of_windowsAgree EL.hω EL.hp EL.hf2 P₂.rotate (K := M) hM1 hspProt hWinR
            (SkewGluing.isConnectedSkew_rotate ER.hA),
          lowEnds_of_windowsAgree EY.hω EY.hp EY.hf2 P₂.rotate (K := M) hM1 hspProtY hWinRY EY.hA⟩
    have hLocE : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) EY.C.U := by
      rw [hd, EY.hU, hEYω, hEYA]; exact hYc
    have hLocL : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) EL.C.U := by
      rw [hd, EL.hU, hELω, hELA]; exact hL
    have hLocR : LocSeries (compProfile h0).schur (1 * p + EL.ω.width) ER.C.U := by
      rw [hd, ER.hU, hERω', hERA]; exact hR
    have hLocU : LocSeries (compProfile h0).schur (1 * p + EL.ω.width)
        (unitU (Prof.span P₂) (Prof.properPaddedInverse P₂) jtSeries) := by rw [hd]; exact hP
    exact actionR0_of_chart_free_head_se (p := p) (a := 1) (l := 1) (mv := N * p + w)
      (mc := Prof.span (compProfile h0)) (M := M) (P := P₂) hf hfe hc hcS hr hSf
      (by rw [hspan]; omega) (by rw [hmcE, hcell]; omega) EL EY ER
      (by rw [EY.hn]; exact hwY) hERω hERR hwR
      (ωK := ωK) (AK := AK) (DR := DR) hEYω hEYA hERA
      (by rw [hspan]; omega) (by rw [hSv]; omega) (by omega)
      ⟨hLocU, hLocE, hLocL, hLocR⟩
      hori hKwin
      (by
        show SmallSeries _ (1 * p + EL.ω.width) (_ * diagU (ωK.rotate.compose (rotate AK)) -
          diagU (EL.ω.compose EL.A) * diagU (EL.ω.rotate.compose (rotate DR)))
        rw [hd, hELω, hELA]; exact hsm)
      le_rfl (by rw [hELR, hspN]; omega) (by rw [hSv]; omega)
      (EL.stripGammaReg (l := 1) (m := N * p + w) hf hfe hc hcS hr (by rw [hSv]; omega))
      (by rw [hmcE, hw2, hcell]; omega) (by rw [hmcE, hw2, hcell]; exact ⟨0, by omega⟩)
      (Prof.isPaddedInverse_properPaddedInverse (compProfile h0))
      (chi_properPadded_eq (compProfile h0) hfe hcS hr rfl hQS0)
      hgridQ (hgr _ _ _ hmarkY)
      (fun x _ hx D hdir => ⟨hdirL _ _ hx D hdir, hdirY _ _ hx D hdir, hdirR _ _ hx D hdir⟩)
      hbase hspP.symm (Nat.mul_pos (by omega) hp0) (by rw [hw2]; exact hcut1) hcut2 c1
      (by rw [hw2]; exact cH) (by rw [hw2]; exact hI) (by rw [hw2]; exact hT) L₀ h₀
  exact key w hw2

/-- **`lem_free_action_cell` with the cap table of the slot data tied to the end heads of the mate.** -/
theorem lem_free_action_cell_tied {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hcell : B - A = p + w)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), CapTie P₂ p w M cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w (endGram P₂ w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p) (w + 1)) jtSeries
          (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x := by
  rcases hwin with hw | ⟨hw, hr⟩
  · exact lem_free_action_cell_core_tied hS hχ hch hper hwid hspD h0 hl hcell hIH χ.ω hw
      (Or.inl ⟨rfl, hw⟩) hfree
  · exact lem_free_action_cell_core_tied hS hχ hch hper hwid hspD h0 hl hcell hIH χ.ω.rotate hw
      (Or.inr ⟨rfl, hr⟩) hfree

theorem lem_free_action_cell {r p w M : ℕ} {P₁ P₂ : Profile (r + 1)}
    (hS : P₁.schur = P₂.schur) {χ : Chart} (hχ : χ.IsProperLegal) (hch : χ.IsChartOf P₁.cells)
    (hper : χ.period = p) (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    {A B : ℕ} (h0 : IsPosComp (profRows P₂, profCols P₂) A B) (hl : p ≤ B - A)
    (hcell : B - A = p + w)
    (hIH : ∀ (A B : ℕ) (h0 : IsPosComp (profRows P₂, profCols P₂) A B), p ≤ B - A →
      ∀ (S : Setting p w (B - A) (compProfile h0).schur P₁ P₂) (k : ℕ), 1 ≤ k →
      k ≤ S.O₂.r → p + w < span (S.cellOf k) →
      ∃ χ' : Chart, χ'.IsProperLegal ∧ χ'.period = p ∧ χ'.ω.width = w ∧
        χ'.IsChartOf (S.cellOf k))
    (hwin : WindowsAgree p χ.ω.E P₂.cells ∨
      (WindowsAgree p χ.ω.rotate.E P₂.cells ∧ WindowsAgree p χ.ω.E P₂.rotate.cells))
    (hfree : ∀ a₀ l, LargeComp P₂ p w a₀ l → ¬ (a₀ ≤ 1 ∧ 1 ≤ a₀ + l)) :
    ∃ (cs : AttachCase) (s₀ t₀ : ℕ) (R₀ C₀ : Finset ℕ), IsBase cs s₀ t₀ R₀ C₀ ∧
      ∀ (L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
        (_ : IsPaddedInverse (mulMat w jtSeries) L₀
          (Finset.univ.filter fun c : Fin (w + 1) => (c : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).2)
          (Finset.univ.filter fun r : Fin (w + 1) => (r : ℕ) ∈ (slotHead cs s₀ t₀ R₀ C₀ 0 0).1)),
      ∀ x, rhoRow w (endGram P₂ w M p) ⬝ᵥ x = 0 →
        projOpOf (Operators.blk (Prof.properPaddedInverse P₂) (1 * p) (1 * p) (w + 1)) jtSeries
          (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x =
        projOpOf L₀ jtSeries (unitU w (endBoardInit P₂ w) jtSeries) *ᵥ x := by
  obtain ⟨cs, s₀, t₀, R₀, C₀, hc, h⟩ :=
    lem_free_action_cell_tied hS hχ hch hper hwid hspD h0 hl hcell hIH hwin hfree
  exact ⟨cs, s₀, t₀, R₀, C₀, hc.1, h⟩

end SkewRestorationClock.Grid
