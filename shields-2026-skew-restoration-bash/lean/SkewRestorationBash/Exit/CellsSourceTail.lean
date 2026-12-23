/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsSettingNative
import SkewRestorationBash.Exit.CellsTailReflection

/-!
# The terminal block of an ending child of a source read

The terminal proper block of the receipt of an ending child of `F' = χ.ω.compose χ.D` is the
reflected initial board of the pair data, and likewise for `rotate F'` against the other board.  The
terminal words of the high components of one read are those of the mark, and the initial words of
the components of the opposite read are those of its half-turn, both from the end windows shared with
the mark, so the block of the ending receipt is the half-turn of the initial block of a start receipt
of the opposite read.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 3200000 in
-- Both reads are treated together: the windows of the high components are assembled once.
/-- **The tail field of the two source reads.**  With the start receipts `AL`, `AR` and pair data
`PD` of `cells_source_native`, the terminal `(w + 1)`-block of the proper block of every ending
receipt of `F'` is `PD.TbR.physicalInverse`, and that of every ending receipt of `rotate F'` is
`PD.TbL.physicalInverse`. -/
theorem cells_source_tail {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {n' : ℕ}
    (hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((n' + 1 : ℕ) : ℤ))
    {qL qR : ℕ} {hwL : qL + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ n' + 1}
    {hwR : qR + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ n' + 1}
    (AL : CentralOccupiedGridReceipt χ.ω (c := qL) (l := χ.ω.width + 1) hFT hwL)
    (AR : CentralOccupiedGridReceipt χ.ω (c := qR) (l := χ.ω.width + 1) hFrT hwR)
    {L R : H8NativeRead χ.ω.width}
    (PD : PairBoardDataCorner (χ.ω.period.toNat + χ.ω.width) χ.ω.width L R
      (centralNativeCellProduct χ.ω))
    (iL : AL.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1)) =
      L.initial)
    (iR : AR.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : 0 + (χ.ω.width + 1) ≤ χ.ω.period.toNat + χ.ω.width + 1)) =
      R.initial) :
    (∀ {k g : ℕ} (ht : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      {hw : (g - 1) * χ.ω.period.toNat + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ k + 1}
      (A : CentralOccupiedGridReceipt χ.ω (c := (g - 1) * χ.ω.period.toNat)
        (l := χ.ω.period.toNat) ht hw),
      A.cell.window.proper.submatrix
        (strideWindow (by omega : χ.ω.period.toNat + (χ.ω.width + 1) ≤
          χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : χ.ω.period.toNat + (χ.ω.width + 1) ≤
          χ.ω.period.toNat + χ.ω.width + 1)) = PD.TbR.physicalInverse) ∧
    (∀ {k g : ℕ} (ht : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      {hw : (g - 1) * χ.ω.period.toNat + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ k + 1}
      (A : CentralOccupiedGridReceipt χ.ω (c := (g - 1) * χ.ω.period.toNat)
        (l := χ.ω.period.toNat) ht hw),
      A.cell.window.proper.submatrix
        (strideWindow (by omega : χ.ω.period.toNat + (χ.ω.width + 1) ≤
          χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : χ.ω.period.toNat + (χ.ω.width + 1) ≤
          χ.ω.period.toNat + χ.ω.width + 1)) = PD.TbL.physicalInverse) := by
  obtain ⟨hω, hq, hD, hD2, hdisc, hne, hH, hwhole⟩ := cells_setting_basic hset
  have hωn : χ.ω.IsLegalNonempty :=
    ⟨hω, Finset.nonempty_iff_ne_empty.mpr (by
      intro he
      have h0 : (χ.ω.width : ℤ) = 0 := (show χ.ω.IsLegalEmpty from ⟨hω, he⟩).width_zero
      omega)⟩
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := hω.isConnectedSkew_compose hD
  have hFr : IsConnectedSkew (rotate (χ.ω.compose χ.D)) := isConnectedSkew_rotate hF
  have hp : 0 < χ.ω.period.toNat := by omega
  have hE : IsConnectedSkew χ.ω.E := hωn.1.1.1
  have hEr : IsConnectedSkew (rotate χ.ω.E) := isConnectedSkew_rotate hE
  have hEs : span χ.ω.E = χ.ω.period.toNat + χ.ω.width := by
    have h := hω.1.span_eq
    have hpc : (χ.ω.period.toNat : ℤ) = χ.ω.period := Int.toNat_of_nonneg (by omega)
    have : (span χ.ω.E : ℤ) = ((χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) := by
      push_cast; rw [hpc]; exact h
    exact_mod_cast this
  have hErs : span (rotate χ.ω.E) = χ.ω.period.toNat + χ.ω.width := by rw [span_rotate]; exact hEs
  obtain ⟨x, hx⟩ := hne
  obtain ⟨YF0, hYF0, -, -, -, -, -, -, hallF, -⟩ :=
    pure_cell_synchronization_of_discrete hω hq hD hD2 hdisc ⟨x, hx⟩ hF rfl
  obtain ⟨YF1, hYF1, -, hYF1sp, hMF1⟩ := source_windows hω hD hD2 hdisc ⟨x, hx⟩ hw1
  have hwinF := windows_all_of_one hF hYF1
    (fun W hW hsp => (hallF W hW hsp).trans (hallF YF1 hYF1 hYF1sp).symm) hMF1
  have hwinFr := windows_comps_rotate hF hwinF
  -- terminal words of the high components of `F'` and `rotate F'`, initial words of the others
  have termF : ∀ Y ∈ edgeComponents (interior (χ.ω.compose χ.D)),
      span Y = χ.ω.period.toNat + χ.ω.width →
      ∀ x : ℕ, χ.ω.period.toNat ≤ x → x < χ.ω.period.toNat + χ.ω.width →
        Xw Y (x : ℤ) = Xw χ.ω.E (x : ℤ) ∧ Yw Y (x : ℤ) = Yw χ.ω.E (x : ℤ) := by
    intro Y hY hsp x hx1 hx2
    have hYc : IsConnectedSkew Y := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hY
    have M := hwinF Y hY hYc (by omega)
    have := (carried_head_words hE hYc M (k := ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ))
      (by omega) (by omega)).2
    have e : ((span χ.ω.E : ℕ) : ℤ) - ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ) = (x : ℤ) := by
      rw [hEs]; push_cast [Nat.cast_sub (by omega : x ≤ χ.ω.period.toNat + χ.ω.width)]; ring
    rw [e] at this
    exact this
  have termFr : ∀ Y ∈ edgeComponents (interior (rotate (χ.ω.compose χ.D))),
      span Y = χ.ω.period.toNat + χ.ω.width →
      ∀ x : ℕ, χ.ω.period.toNat ≤ x → x < χ.ω.period.toNat + χ.ω.width →
        Xw Y (x : ℤ) = Xw (rotate χ.ω.E) (x : ℤ) ∧ Yw Y (x : ℤ) = Yw (rotate χ.ω.E) (x : ℤ) := by
    intro Y hY hsp x hx1 hx2
    have hYc : IsConnectedSkew Y :=
      isConnectedSkew_component (CornerGluing.IsSkew.interior hFr.1) hY
    have M := hwinFr Y hY hYc (by omega)
    rw [MarkedInner.width_rotate] at M
    have := (carried_head_words hEr hYc (E := rotate χ.ω.E) (N := span (rotate χ.ω.E))
      (w := χ.ω.width) M (k := ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ))
      (by omega) (by omega)).2
    have e : ((span (rotate χ.ω.E) : ℕ) : ℤ) -
        ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ) = (x : ℤ) := by
      rw [hErs]; push_cast [Nat.cast_sub (by omega : x ≤ χ.ω.period.toNat + χ.ω.width)]; ring
    rw [e] at this
    exact this
  have initF : ∀ Y ∈ edgeComponents (interior (χ.ω.compose χ.D)),
      span Y = χ.ω.period.toNat + χ.ω.width →
      ∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        Xw Y (x : ℤ) = Xw χ.ω.E (x : ℤ) ∧ Yw Y (x : ℤ) = Yw χ.ω.E (x : ℤ) := by
    intro Y hY hsp x hx1 hx2
    have hYc : IsConnectedSkew Y := isConnectedSkew_component (CornerGluing.IsSkew.interior hF.1) hY
    exact component_words_of_windows hE hYc (hwinF Y hY hYc (by omega)) (by omega) (by omega)
  have initFr : ∀ Y ∈ edgeComponents (interior (rotate (χ.ω.compose χ.D))),
      span Y = χ.ω.period.toNat + χ.ω.width →
      ∀ x : ℕ, 1 ≤ x → x ≤ χ.ω.width →
        Xw Y (x : ℤ) = Xw (rotate χ.ω.E) (x : ℤ) ∧ Yw Y (x : ℤ) = Yw (rotate χ.ω.E) (x : ℤ) := by
    intro Y hY hsp x hx1 hx2
    have hYc : IsConnectedSkew Y :=
      isConnectedSkew_component (CornerGluing.IsSkew.interior hFr.1) hY
    have M := hwinFr Y hY hYc (by omega)
    rw [MarkedInner.width_rotate] at M
    exact component_words_of_windows hEr hYc M (by omega) (by omega)
  have lowL := AL.border.privateCut
  have lowR := AR.border.privateCut
  refine ⟨?_, ?_⟩
  · intro k g ht hw A
    have h := receipt_initial_turn_eq_terminal_of_words (η := χ.ω) hF hFr hE hp hEs A AR lowR
      A.border.privateCut termF initFr
    rw [← h, iR, ← PD.hITR, ordinaryCapTurn_turn]
  · intro k g ht hw A
    have h := receipt_initial_turn_eq_terminal_of_words (η := χ.ω) hFr hF hEr hp hErs A AL lowL
      A.border.privateCut termFr (by
        intro Y hY hsp x hx1 hx2
        have := initF Y hY hsp x hx1 hx2
        rw [SkewGluing.rotate_rotate]; exact this)
    rw [← h, iL, ← PD.hITL, ordinaryCapTurn_turn]

end SkewRestorationBash
