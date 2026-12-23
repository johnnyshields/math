/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedSourceTurned
import SkewRestorationBash.Exit.OneTailLastComponentBoard
import SkewRestorationBash.Exit.OneTailPairSupport

/-!
# The last square component of the forward cap of a mixed (c) source

The first cap of the forward source keeps the true terminal row \(w\) and has no column at \(w\):
the closed words of the source at \(w\) are \(X_F(w)=1\), \(Y_F(w)=0\), since the mark has the
true terminal row and no terminal column and \(w\) is neither contact phase.  So the cap has a
last square component starting at some \(c\) with \(0<c<w\), and the cap is a `ReaderStart`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)
open SkewRibbonPeriod (betaX betaY)

/-- The terminal row of the actual cap is retained when the diagram has a row at \(w\). -/
theorem OneTailActualCap.last_mem_rows {D : Diagram} {w : ℕ} (A : OneTailActualCap D w)
    (hrow : ∃ i : Fin (cellProfile D).1, (cellProfile D).2.xi i.succ = w) :
    Fin.last w ∈ A.rows := by
  have hz : (cellProfile D).2.zeta (Fin.last _) = 0 := (cellProfile D).2.zeta_last
  obtain ⟨i, hi⟩ := hrow
  have hpos : rowPos (profileBetaDiagram (cellProfile D).2) i = w := by
    change ((cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _)).toNat = w
    rw [hz, hi]; simp
  have hlt : rowPos (profileBetaDiagram (cellProfile D).2) i < w + 1 := by omega
  let e := A.rowEquiv ⟨i, hlt⟩
  have he : e.val.val = w := (A.row_position ⟨i, hlt⟩).trans hpos
  have : e.val = Fin.last w := Fin.ext he
  change Fin.last w ∈ A.rows
  exact this ▸ e.property

/-- **A diagram with a row and no column at \(w\) has a `ReaderStart` cap.** -/
theorem exists_readerStart_of_words {D : Diagram} (hD : IsConnectedSkew D) {w : ℕ} (hw : 0 < w)
    (hwD : w < span D) (hX : Xw D (w : ℤ) = 1) (hY : Yw D (w : ℤ) = 0)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) :
    ∃ c : Fin (w + 1), BlockCorner.ReaderStart (OneTailActualCap.ofCut D w hcut) c := by
  classical
  let P := (cellProfile D).2
  have hrow : ∃ i : Fin (cellProfile D).1, P.xi i.succ = w := by
    have hm : (w : ℤ) ∈ betaX D :=
      (SkewRibbonPeriod.mem_betaX_iff_Xw hD (w : ℤ)).mpr
        ⟨by exact_mod_cast hw, by exact_mod_cast hwD.le, hX⟩
    change (w : ℤ) ∈ Finset.univ.image P.xi at hm
    obtain ⟨k, -, hk⟩ := Finset.mem_image.mp hm
    have hk0 : k ≠ 0 := by
      intro h
      subst h
      have : P.xi 0 = (span D : ℤ) := (SkewRibbonPeriod.span_eq_xi_zero hD).symm
      omega
    obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hk0
    exact ⟨i, hk⟩
  have hcol : ∀ j : Fin (cellProfile D).1, P.zeta j.castSucc ≠ w := by
    intro j hj
    have hm : (w : ℤ) ∈ betaY D := by
      change (w : ℤ) ∈ Finset.univ.image P.zeta
      exact Finset.mem_image.mpr ⟨j.castSucc, Finset.mem_univ _, hj⟩
    have := ((SkewRibbonPeriod.mem_betaY_iff_Yw hD (w : ℤ)).mp hm).2.2
    omega
  obtain ⟨c, hc0, hcw, hcc, hcr, hb0, hpos⟩ :=
    (OneTailActualCap.ofCut D w hcut).exists_last_component hrow hcol
  exact ⟨c, ⟨hc0, hcw, hcc, (OneTailActualCap.ofCut D w hcut).last_mem_rows hrow, hb0, hpos⟩⟩

/-- **The forward cap of a mixed (c) source is a `ReaderStart`.** -/
theorem mixed_c_forward_readerStart {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hshort : s < χ.ω.widthZ) (hF : IsConnectedSkew F) (hM : 0 < span χ.D)
    (hcut : HasPhysicalSquareCutBefore F (χ.ω.width + 1)) :
    ∃ c : Fin (χ.ω.width + 1), BlockCorner.ReaderStart (OneTailActualCap.ofCut F χ.ω.width hcut) c := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hw : 0 < χ.ω.width := hω.1.width_pos_of_nonempty hW
  have hWc := hω.nonemptyMark.2.1
  have hWspan : (span χ.ω.W : ℤ) = χ.ω.width := rfl
  have h := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) (k := χ.ω.width) le_rfl
  have hsw : ¬ ((χ.ω.width : ℕ) : ℤ) = s := by
    have : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
    omega
  have htw : ¬ ((χ.ω.width : ℕ) : ℤ) = t := by
    have := hph.2.2.2.1
    have : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
    omega
  rw [ite_eq_right hsw, ite_eq_right htw] at h
  simp only [Nat.zero_mul, Nat.zero_add] at h
  have hX : Xw F (χ.ω.width : ℤ) = 1 := by
    rw [h.1]; rw [← hWspan] at *; exact Xw_span (span_pos hWc)
  have hY : Yw F (χ.ω.width : ℤ) = 0 := by
    rw [h.2]; rw [← hWspan] at *; exact Yw_span (span_pos hWc)
  have hwF : χ.ω.width < span F := by
    obtain ⟨v, hv⟩ := hχ.2.1
    have hvt : F = translate v (χ.ω.compose χ.D) := hv
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    have h1 := MarkedInner.span_compose_Z hω.1 hχ.1.1
    have hp2 : 2 ≤ χ.ω.period := by rw [← hpZ]; exact_mod_cast hχ.1.two_le_period
    have hwp := hω.width_lt_period
    have : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
    rw [hvt, span_translate]
    have hM1 : (1 : ℤ) ≤ span χ.D := by exact_mod_cast hM
    have : (χ.ω.width : ℤ) < span (χ.ω.compose χ.D) := by
      rw [h1]; nlinarith
    exact_mod_cast this
  exact exists_readerStart_of_words hF hw hwF hX hY hcut

/-- **The turned cap of a mixed (c) source is a `ReaderStart` when the lower contact is positive.**
The terminal row \(w\) of the turned cap is the column \(0\) of the mark, and its terminal column
would be the row \(0\), which is absent exactly when \(t>0\). -/
theorem mixed_c_turned_readerStart {F : Diagram} {χ : Chart} (hχ : χ.IsSourceMinimal F)
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (ht0 : 0 < t) (hF : IsConnectedSkew F)
    (hSpan : span F = span χ.D * χ.ω.period.toNat + χ.ω.width) (hM : 0 < span χ.D)
    (hcut : HasPhysicalSquareCutBefore (rotate F) (χ.ω.width + 1)) :
    ∃ c : Fin (χ.ω.width + 1),
      BlockCorner.ReaderStart (OneTailActualCap.ofCut (rotate F) χ.ω.width hcut) c := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hw : 0 < χ.ω.width := hω.1.width_pos_of_nonempty hW
  have hWc := hω.nonemptyMark.2.1
  have hT := mixed_c_source_turned_words hF hSpan (j := 0) (Nat.zero_le _) (k := χ.ω.width) le_rfl
  have hP := mixed_c_source_pin_words hχ hW hc hph (j := span χ.D) le_rfl (k := 0) (Nat.zero_le _)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.sub_self, Nat.add_zero] at hT hP
  have hs0 : ¬ ((0 : ℕ) : ℤ) = s := by have := hph.1; omega
  have ht0' : ¬ ((0 : ℕ) : ℤ) = t := by omega
  rw [ite_eq_right hs0, ite_eq_right ht0'] at hP
  have hX : Xw (rotate F) (χ.ω.width : ℤ) = 1 := by
    rw [hT.1, hP.2]
    have : Yw χ.ω.W ((0 : ℕ) : ℤ) = 1 := Yw_zero _
    exact this
  have hY : Yw (rotate F) (χ.ω.width : ℤ) = 0 := by
    rw [hT.2, hP.1]
    have : Xw χ.ω.W ((0 : ℕ) : ℤ) = 0 := Xw_zero _
    exact this
  have hwF : χ.ω.width < span (rotate F) := by
    rw [span_rotate, hSpan]
    have hp2 : 2 ≤ χ.ω.period.toNat := hχ.1.two_le_period
    have hwp := hω.width_lt_period
    have hpZ : (χ.ω.period.toNat : ℤ) = χ.ω.period := hω.1.period_toNat_cast
    have : χ.ω.width < χ.ω.period.toNat := by
      have h' : (χ.ω.width : ℤ) < χ.ω.period := hwp
      omega
    nlinarith
  exact exists_readerStart_of_words (isConnectedSkew_rotate hF) hw hwF hX hY hcut

end SkewRestorationBash
