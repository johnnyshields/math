/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsMateNative
import SkewRestorationBash.Exit.CellsSourceTail
import SkewRestorationBash.Exit.CellsInitialEq

/-!
# The terminal block of an ending child of a mate read

Two start receipts of reads whose high components have the same head words have the same initial
block, at any starts.  With the reflection of the terminal block of an ending receipt
(`receipt_initial_turn_eq_terminal_of_words`) this transports the tail of the source reads to the
mate reads: the terminal block of an ending child of `H` is the half-turn of the initial block of a
start child of `rotate H`, which is that of the source's `rotate F'`.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction MarkedInner
open SkewRibbonPeriod (interior)
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
-- The two window equalities and the board comparison are elaborated together.
/-- **Equal head words give equal initial blocks, at any starts.** -/
theorem receipts_window_eq_at {η : MarkedInner} {D D' : Diagram} {n n' c c' : ℕ}
    {hT : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hT' : (cellProfile D').2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    {hw' : c' + ((η.period.toNat + η.width) + 1) ≤ n' + 1}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hp : 0 < η.period.toNat)
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.width + 1) hT hw)
    (A' : CentralOccupiedGridReceipt η (c := c') (l := η.width + 1) hT' hw') {E : Diagram}
    (hYE : ∀ Y ∈ edgeComponents (interior D), IsConnectedSkew Y → η.period.toNat ≤ span Y →
      ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw E x ∧ Yw Y x = Yw E x)
    (hYE' : ∀ Y ∈ edgeComponents (interior D'), IsConnectedSkew Y → η.period.toNat ≤ span Y →
      ∀ x : ℤ, 0 ≤ x → x ≤ η.widthZ → Xw Y x = Xw E x ∧ Yw Y x = Yw E x) :
    A.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) =
      A'.cell.window.proper.submatrix
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1))
        (strideWindow (by omega : 0 + (η.width + 1) ≤ η.period.toNat + η.width + 1)) := by
  obtain ⟨Y, hY, hYc, hsp, hf⟩ := receipt_head_flags hD hp A
  obtain ⟨Y', hY', hYc', hsp', hf'⟩ := receipt_head_flags hD' hp A'
  have hW : ∀ x : ℕ, 0 < x → x ≤ η.width →
      Xw Y (x : ℤ) = Xw Y' (x : ℤ) ∧ Yw Y (x : ℤ) = Yw Y' (x : ℤ) := by
    intro x hx0 hxw
    have h1 := hYE Y hY hYc (by omega) (x : ℤ) (by omega) (by have hz : η.widthZ = (η.width : ℤ) := rfl; omega)
    have h2 := hYE' Y' hY' hYc' (by omega) (x : ℤ) (by omega) (by have hz : η.widthZ = (η.width : ℤ) := rfl; omega)
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
  have hfl := receipt_flags_iff_of_words A A' hf hf' hW
  rw [A.readout.2.2.2, A'.readout.2.2.2]
  exact head_block_eq (N := η.period.toNat + η.width) (w := η.width) (by omega) _ _
    A.border.inverse A.border.raw_mul A.border.mul_raw A.border.privateCut _ _
    A'.border.inverse A'.border.raw_mul A'.border.mul_raw A'.border.privateCut
    (fun x => (hfl x).1) (fun x => (hfl x).2)

set_option maxHeartbeats 3200000 in
-- The windows of both mate reads and the receipts of both start children are assembled once.
/-- **The tail field of the two mate reads, in the first frame.**  With the source's start
receipts and pair data, the terminal `(w + 1)`-block of the proper block of every ending receipt of
`H` is `PD.TbR.physicalInverse`, and that of every ending receipt of `rotate H` is
`PD.TbL.physicalInverse`. -/
theorem cells_mate_tail {n : ℕ} {F H : Diagram} {χ : Chart} (hset : CellsSetting n F H χ)
    (hw1 : 1 ≤ χ.ω.width) {m : ℕ}
    (hHT : (cellProfile H).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((m + 1 : ℕ) : ℤ))
    {n' : ℕ} {hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
    {hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((n' + 1 : ℕ) : ℤ)}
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
      R.initial)
    (hYEF : ∀ Y ∈ edgeComponents (interior (χ.ω.compose χ.D)), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.widthZ →
        Xw Y x = Xw χ.ω.E x ∧ Yw Y x = Yw χ.ω.E x)
    (hYEFr : ∀ Y ∈ edgeComponents (interior (rotate (χ.ω.compose χ.D))), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.rotate.widthZ →
        Xw Y x = Xw χ.ω.rotate.E x ∧ Yw Y x = Yw χ.ω.rotate.E x)
    (hwinH1 : ∃ Y ∈ edgeComponents (SkewRibbonPeriod.interior H), IsConnectedSkew Y ∧
      χ.ω.period.toNat ≤ span Y ∧
      MarkWindows (SkewGluing.normalize χ.ω.E) (SkewGluing.normalize Y) 0 (span χ.ω.E)
        χ.ω.width) :
    (∀ {k g : ℕ} (ht : (cellProfile H).2.xi 0 = ((k + 1 : ℕ) : ℤ))
      {hw : (g - 1) * χ.ω.period.toNat + ((χ.ω.period.toNat + χ.ω.width) + 1) ≤ k + 1}
      (A : CentralOccupiedGridReceipt χ.ω (c := (g - 1) * χ.ω.period.toNat)
        (l := χ.ω.period.toNat) ht hw),
      A.cell.window.proper.submatrix
        (strideWindow (by omega : χ.ω.period.toNat + (χ.ω.width + 1) ≤
          χ.ω.period.toNat + χ.ω.width + 1))
        (strideWindow (by omega : χ.ω.period.toNat + (χ.ω.width + 1) ≤
          χ.ω.period.toNat + χ.ω.width + 1)) = PD.TbR.physicalInverse) ∧
    (∀ {k g : ℕ} (ht : (cellProfile (rotate H)).2.xi 0 = ((k + 1 : ℕ) : ℤ))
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
  have hHr : IsConnectedSkew (rotate H) := isConnectedSkew_rotate hH
  have hwholeH : cellSchur H = cellSchur (χ.ω.compose χ.D) := hwhole.symm
  obtain ⟨YH0, hYH0, -, hYH0span, -, -, -, -, hallH, -⟩ :=
    pure_cell_synchronization_of_discrete hω hq hD hD2 hdisc hne hH hwholeH
  obtain ⟨YH1, hYH1, -, hYH1sp, hMH1⟩ := hwinH1
  have hwinH := windows_all_of_one hH hYH1
    (fun W hW hsp => (hallH W hW hsp).trans (hallH YH1 hYH1 hYH1sp).symm) hMH1
  have hwinHr := windows_comps_rotate hH hwinH
  have initH : ∀ Y ∈ edgeComponents (interior H), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.widthZ →
        Xw Y x = Xw χ.ω.E x ∧ Yw Y x = Yw χ.ω.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hE hYc (hwinH Y hY hYc hsp) h0 h1
  have initHr : ∀ Y ∈ edgeComponents (interior (rotate H)), IsConnectedSkew Y →
      χ.ω.period.toNat ≤ span Y → ∀ x : ℤ, 0 ≤ x → x ≤ χ.ω.rotate.widthZ →
        Xw Y x = Xw χ.ω.rotate.E x ∧ Yw Y x = Yw χ.ω.rotate.E x :=
    fun Y hY hYc hsp x h0 h1 => component_words_of_windows hEr hYc (hwinHr Y hY hYc hsp) h0 h1
  have termH : ∀ Y ∈ edgeComponents (interior H),
      span Y = χ.ω.period.toNat + χ.ω.width →
      ∀ x : ℕ, χ.ω.period.toNat ≤ x → x < χ.ω.period.toNat + χ.ω.width →
        Xw Y (x : ℤ) = Xw χ.ω.E (x : ℤ) ∧ Yw Y (x : ℤ) = Yw χ.ω.E (x : ℤ) := by
    intro Y hY hsp x hx1 hx2
    have hYc : IsConnectedSkew Y := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
    have M := hwinH Y hY hYc (by omega)
    have := (carried_head_words hE hYc M (k := ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ))
      (by omega) (by omega)).2
    have e : ((span χ.ω.E : ℕ) : ℤ) - ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ) = (x : ℤ) := by
      rw [hEs]; push_cast [Nat.cast_sub (by omega : x ≤ χ.ω.period.toNat + χ.ω.width)]; ring
    rw [e] at this
    exact this
  have termHr : ∀ Y ∈ edgeComponents (interior (rotate H)),
      span Y = χ.ω.period.toNat + χ.ω.width →
      ∀ x : ℕ, χ.ω.period.toNat ≤ x → x < χ.ω.period.toNat + χ.ω.width →
        Xw Y (x : ℤ) = Xw (rotate χ.ω.E) (x : ℤ) ∧ Yw Y (x : ℤ) = Yw (rotate χ.ω.E) (x : ℤ) := by
    intro Y hY hsp x hx1 hx2
    have hYc : IsConnectedSkew Y :=
      isConnectedSkew_component (CornerGluing.IsSkew.interior hHr.1) hY
    have M := hwinHr Y hY hYc (by omega)
    rw [MarkedInner.width_rotate] at M
    have := (carried_head_words hEr hYc (E := rotate χ.ω.E) (N := span (rotate χ.ω.E))
      (w := χ.ω.width) M (k := ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ))
      (by omega) (by omega)).2
    have e : ((span (rotate χ.ω.E) : ℕ) : ℤ) -
        ((χ.ω.period.toNat + χ.ω.width - x : ℕ) : ℤ) = (x : ℤ) := by
      rw [hErs]; push_cast [Nat.cast_sub (by omega : x ≤ χ.ω.period.toNat + χ.ω.width)]; ring
    rw [e] at this
    exact this
  -- the start receipts of the two mate reads
  obtain ⟨qH, qHr, hqH, hqHr, hsum, pH, pHr⟩ := placed_of_interior_component hH hYH0
  rw [hYH0span] at pH pHr
  obtain ⟨-, hwH, ⟨A1⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc hne
    hH hwholeH hHT (Or.inl rfl) pH
  obtain ⟨-, hwHr, ⟨A2⟩⟩ := central_pure_cell_occupied_grid_receipt hω hq hD hD2 hdisc hne
    hHr ((cellSchur_rotate H).trans hwholeH) hHrT (Or.inl rfl) pHr
  have hzr : χ.ω.rotate.widthZ = χ.ω.widthZ := MarkedInner.widthZ_rotate χ.ω
  have e1 := receipts_window_eq_at hH hF hp A1 AL initH hYEF
  have e2 := receipts_window_eq_at hHr hFr hp A2 AR (E := rotate χ.ω.E)
    (fun Y hY hYc hsp x h0 h1 => initHr Y hY hYc hsp x h0 (by omega))
    (fun Y hY hYc hsp x h0 h1 => hYEFr Y hY hYc hsp x h0 (by omega))
  refine ⟨?_, ?_⟩
  · intro k g ht hw A
    have h := receipt_initial_turn_eq_terminal_of_words (η := χ.ω) hH hHr hE hp hEs A A2
      A2.border.privateCut A.border.privateCut termH (by
        intro Y hY hsp x hx1 hx2
        have hYc : IsConnectedSkew Y :=
          isConnectedSkew_component (CornerGluing.IsSkew.interior hHr.1) hY
        exact initHr Y hY hYc (by omega) (x : ℤ) (by omega)
          (by have hz2 : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl; omega))
    rw [← h, e2, iR, ← PD.hITR, ordinaryCapTurn_turn]
  · intro k g ht hw A
    have h := receipt_initial_turn_eq_terminal_of_words (η := χ.ω) hHr hH hEr hp hErs A A1
      A1.border.privateCut A.border.privateCut termHr (by
        intro Y hY hsp x hx1 hx2
        have hYc : IsConnectedSkew Y :=
          isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hY
        have := initH Y hY hYc (by omega) (x : ℤ) (by omega)
          (by have hz : χ.ω.widthZ = (χ.ω.width : ℤ) := rfl; omega)
        rw [SkewGluing.rotate_rotate]; exact this)
    rw [← h, e1, iL, ← PD.hITL, ordinaryCapTurn_turn]

end SkewRestorationBash
