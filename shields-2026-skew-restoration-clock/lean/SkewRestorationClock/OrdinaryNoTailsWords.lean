/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.OrdinaryNoTails
import SkewRestorationClock.OrdinaryNoTailsPhysical

/-!
# Literal native words on the two no-tail windows

The actual source compiler repeats the proper mark and private flag words. The
last mark is read in the complete turned diagram, not at a padded terminal
matrix entry. On the mate, equality of the paid upper windows recovers the
actual literal flags, including any genuine units.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField rowPos colPos rowPos_cast colPos_cast rowSet colSet)
open SkewRibbonPeriod (betaX betaY)
open SkewAreaInduction (profileBetaDiagram native_beta_words)

/-- Off the two prescribed ports, the same actual source word is read at all
private windows and at all proper marked windows, including the true last cap. -/
theorem ordinary_no_tail_source_repeat {ω : MarkedInner} {D : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D)
    {j r : ℤ} (hj : 0 ≤ j) (hjM : j ≤ span D) (hr : 0 < r) (hrp : r < ω.period)
    (hrw : r ≠ ω.widthZ) (hEnd : j = span D → r < ω.widthZ) :
    Xw (ω.compose D) (j * ω.period + r) = Xw (ω.compose D) r ∧
      Yw (ω.compose D) (j * ω.period + r) = Yw (ω.compose D) r := by
  let F := ω.compose D
  let p := ω.period
  let w := ω.widthZ
  let M : ℤ := span D
  have hF : IsConnectedSkew F := hω.1.isConnectedSkew_compose hD
  have hN : (span F : ℤ) = M * p + w := MarkedInner.span_compose_Z hω.1 hD
  have hp₀ : 0 < p := by change 0 < ω.period; omega
  have hw : 0 < w := hω.width_pos
  have hM : 0 < M := by have := span_pos hD; change 0 < (span D : ℤ); omega
  change j ≤ M at hjM
  change r ≠ w at hrw
  change r < p at hrp
  change Xw F (j * p + r) = Xw F r ∧ Yw F (j * p + r) = Yw F r
  by_cases he : j = M
  · have hrw' : r < w := hEnd he
    let x := j * p + r
    have hx₀ : 0 < x := by have := mul_nonneg hj hp₀.le; change 0 < j * p + r; omega
    have hxN : x < (span F : ℤ) := by change j * p + r < _; rw [he, hN]; omega
    have hR : (span (rotate F) : ℤ) = span F := by rw [span_rotate]
    have hx : (span F : ℤ) - x = w - r := by
      change (span F : ℤ) - (j * p + r) = _
      rw [he, hN]
      ring
    have hrot : Xw (rotate F) (w - r) = Yw F x ∧ Yw (rotate F) (w - r) = Xw F x := by
      rw [← hx, Xw_of_mem (P := rotate F) (by omega) (by omega),
        Yw_of_mem (P := rotate F) (by omega) (by omega),
        Xw_of_mem (P := F) (by omega) hxN, Yw_of_mem (P := F) (by omega) hxN,
        wordB_rotate hF, wordA_rotate hF, sub_sub_cancel]
      exact ⟨rfl, rfl⟩
    have hfirst := ordinary_first_mark_closed_words hω ha hp hph hD (k := r) hr.le hrw'.le
    have hlast := ordinary_turned_first_mark_closed_words hω ha hp hph hD
      (k := r) hr.le hrw'.le
    change (Xw F r = Xw ω.W r - (if r = w then 1 else 0)) ∧ Yw F r = Yw ω.W r at hfirst
    change (Xw (rotate F) (w - r) = Yw ω.W r - (if r = 0 then 1 else 0)) ∧
      Yw (rotate F) (w - r) = Xw ω.W r at hlast
    rw [ite_eq_right hrw, sub_zero] at hfirst
    rw [ite_eq_right hr.ne', sub_zero] at hlast
    exact ⟨hrot.2.symm.trans (hlast.2.trans hfirst.1.symm),
      hrot.1.symm.trans (hlast.1.trans hfirst.2.symm)⟩
  · have hh (k : ℤ) (hk : 0 ≤ k) (hkM : k < M) :
        Xw F (k * p + r) = Xw ω.E r ∧ Yw F (k * p + r) = Yw ω.E r := by
      have hkp : k * p < M * p := mul_lt_mul_of_pos_right hkM hp₀
      have hpp : (k + 1) * p ≤ M * p :=
        mul_le_mul_of_nonneg_right (show k + 1 ≤ M by omega) hp₀.le
      rw [add_mul, one_mul] at hpp
      have hz : 0 < k * p + r := by have := mul_nonneg hk hp₀.le; omega
      have hbd : k * p + r ≤ (span F : ℤ) := by rw [hN]; omega
      have hdiv : (k * p + r - 1) / p = k := by
        apply ediv_eq_of_bounds hp₀
        · omega
        · rw [add_mul, one_mul]; omega
      have hread : natPos p M (k * p + r) = r := by
        rw [natPos, ite_eq_right (not_le.mpr hz), hdiv, min_eq_left (show k ≤ M - 1 by omega)]
        ring
      have hrem : (k * p + r) % p = r := by
        rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr.le hrp]
      have hphase : ω.HasPhases w 0 := Or.inr ⟨hω.2, hph⟩
      obtain ⟨hx, hy⟩ := hω.1.compose_native hphase hp hD (k * p + r) hz.le hbd
      change ((k * p + r) % p ∉ holesB ω.case w 0 →
        Xw F (k * p + r) = Xw ω.E (natPos p M (k * p + r))) at hx
      change ((k * p + r) % p ∉ holesA ω.case w 0 →
        Yw F (k * p + r) = Yw ω.E (natPos p M (k * p + r))) at hy
      rw [hrem, hread, ha] at hx hy
      exact ⟨hx (by simp [holesB, hrw]), hy (by simp [holesA, hr.ne'])⟩
    have h₀ := hh 0 le_rfl hM
    simp only [zero_mul, zero_add] at h₀
    obtain ⟨hx, hy⟩ := hh j hj (lt_of_le_of_ne hjM he)
    exact ⟨hx.trans h₀.1.symm, hy.trans h₀.2.symm⟩

section PhysicalWords

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)

private theorem no_tail_proper_words (D : Diagram) (hD : IsConnectedSkew D)
    (ht : (cellProfile D).2.xi 0 = Top) (x : Fin (n + 1)) (hx : 0 < x.val) :
    (x ∈ Set.range (wholeProperRows (cellProfile D).2 ht) ↔ Xw D x.val = 1) ∧
      (x ∈ Set.range (wholeProperCols (cellProfile D).2 ht) ↔ Yw D x.val = 1) := by
  let P := (cellProfile D).2
  have hspan : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans ht
  have hxN : (x.val : ℤ) < span D := by rw [hspan]; exact_mod_cast x.isLt
  have hx₀ : (0 : ℤ) < x.val := by exact_mod_cast hx
  have h := native_beta_words hD hx₀.le hxN.le
  have hr : x ∈ Set.range (wholeProperRows P ht) ↔ (x.val : ℤ) ∈ betaX D := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, (whole_proper_row_int P ht i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.cases ?_ (fun j hj => ?_) i
      · intro hi
        change P.xi 0 = (x.val : ℤ) at hi
        rw [ht] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_row_int P ht j).trans hj)⟩
  have hc : x ∈ Set.range (wholeProperCols P ht) ↔ (x.val : ℤ) ∈ betaY D := by
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, (whole_proper_col_int P ht i).symm⟩
    · intro he
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp he
      revert hi
      refine Fin.lastCases ?_ (fun j hj => ?_) i
      · intro hi
        change P.zeta (Fin.last _) = (x.val : ℤ) at hi
        rw [P.zeta_last] at hi
        omega
      · exact ⟨j, Fin.ext (by exact_mod_cast (whole_proper_col_int P ht j).trans hj)⟩
  exact ⟨hr.trans h.1, hc.trans h.2⟩

private theorem no_tail_equal_bits {u v : ℤ} (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    (he : u = 1 ↔ v = 1) : u = v := by
  rcases hu with h0 | h1
  · rcases hv with hz | h1
    · exact h0.trans hz.symm
    · have := he.mpr h1
      omega
  · exact h1.trans (he.mp h1).symm

/-- Recovered upper entries give equality of both actual literal word values
at each proper window coordinate. The cutoff excludes both exterior flags. -/
theorem ordinary_no_tail_words_of_upper (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) {a b d : ℕ}
    (ha : a + d ≤ n + 1) (hb : b + d ≤ n + 1) (ha₀ : 0 < a) (hb₀ : 0 < b)
    (haL : HasPhysicalSquareCutBefore D a) (haR : HasPhysicalSquareCutBefore D (a + d))
    (hbL : HasPhysicalSquareCutBefore D b) (hbR : HasPhysicalSquareCutBefore D (b + d))
    (hupper : ∀ i j : Fin d, i ≤ j →
      emptyRibbonPhysicalQ D hTop (strideWindow ha i) (strideWindow ha j) =
        emptyRibbonPhysicalQ D hTop (strideWindow hb i) (strideWindow hb j)) :
    ∀ i : Fin d, Xw D ((a + i.val : ℕ) : ℤ) = Xw D ((b + i.val : ℕ) : ℤ) ∧
      Yw D ((a + i.val : ℕ) : ℤ) = Yw D ((b + i.val : ℕ) : ℤ) := by
  have hs : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  obtain ⟨hr, hc⟩ := ordinary_no_tail_native_flags_of_upper D hTop ha hb haL haR hbL hbR hupper
  intro i
  let x := strideWindow ha i
  let y := strideWindow hb i
  have hx₀ : 0 < x.val := by change 0 < a + i.val; omega
  have hy₀ : 0 < y.val := by change 0 < b + i.val; omega
  have hxN : (x.val : ℤ) ≤ span D := by rw [hs]; exact_mod_cast x.isLt.le
  have hyN : (y.val : ℤ) ≤ span D := by rw [hs]; exact_mod_cast y.isLt.le
  have hx := no_tail_proper_words D hD hTop x hx₀
  have hy := no_tail_proper_words D hD hTop y hy₀
  exact ⟨no_tail_equal_bits (Xw_bit hD (by omega) hxN) (Xw_bit hD (by omega) hyN)
      (hx.1.symm.trans ((hr i).trans hy.1)),
    no_tail_equal_bits (Yw_bit hD (by omega) hxN) (Yw_bit hD (by omega) hyN)
      (hx.2.symm.trans ((hc i).trans hy.2))⟩

/-- The same actual closed words on two cut windows determine identical
normalized squares in the common own gauge of that reading. -/
theorem no_tail_word_window_eq (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) {a b d : ℕ}
    (ha : a + d ≤ n + 1) (hb : b + d ≤ n + 1) (ha₀ : 0 < a) (hb₀ : 0 < b)
    (haL : HasPhysicalSquareCutBefore D a) (haR : HasPhysicalSquareCutBefore D (a + d))
    (hbL : HasPhysicalSquareCutBefore D b) (hbR : HasPhysicalSquareCutBefore D (b + d))
    (hword : ∀ i : Fin d, Xw D ((a + i.val : ℕ) : ℤ) = Xw D ((b + i.val : ℕ) : ℤ) ∧
      Yw D ((a + i.val : ℕ) : ℤ) = Yw D ((b + i.val : ℕ) : ℤ)) :
    (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow ha) (strideWindow ha) =
      (emptyRibbonPhysicalQ D hTop).submatrix (strideWindow hb) (strideWindow hb) := by
  let P := (cellProfile D).2
  let rows := wholeProperRows P hTop
  let cols := wholeProperCols P hTop
  let B := wholeProperInverse P
  let U := embeddedNegativeInverse rows cols B
  let g := wholeCreationCoefficients P hTop
  have hg : g 0 = 1 :=
    embedded_creation_coefficient_zero rows cols B (whole_proper_cols_ne_zero P hTop)
  let G := toeplitzGaugeUnit d hg
  obtain ⟨hAB, hBA⟩ := whole_proper_inverse_laws P hTop
  have hcut {c : ℕ} (h : HasPhysicalSquareCutBefore D c) :
      HasSquareCutBefore (fun i => (rows i).val) (fun i => (cols i).val) c := by
    intro i
    let E := profileBetaDiagram P
    have hi := rowPos_cast E i
    have hj := colPos_cast E i
    change (rowPos E i : ℤ) = wholeProperRowFlags P i - P.zeta (Fin.last _) at hi
    change (colPos E i : ℤ) = wholeProperColFlags P i - P.zeta (Fin.last _) at hj
    rw [P.zeta_last, sub_zero] at hi hj
    have e₁ : (rows i).val = rowPos E i := by
      exact_mod_cast (whole_proper_row_int P hTop i).trans hi.symm
    have e₂ : (cols i).val = colPos E i := by
      exact_mod_cast (whole_proper_col_int P hTop i).trans hj.symm
    change (rows i).val < c ↔ (cols i).val < c
    rw [e₁, e₂]
    exact h i
  obtain ⟨s, r, c, V, _, iBA, hR, hC, hA⟩ :=
    empty_window_native ha rows cols B hAB hBA (hcut haL) (hcut haR)
  obtain ⟨s', r', c', V', iAB', _, hR', hC', hB⟩ :=
    empty_window_native hb rows cols B hAB hBA (hcut hbL) (hcut hbR)
  have hm (i : Fin d) :
      (strideWindow ha i ∈ Set.range rows ↔ strideWindow hb i ∈ Set.range rows) ∧
        (strideWindow ha i ∈ Set.range cols ↔ strideWindow hb i ∈ Set.range cols) := by
    obtain ⟨hxa, hya⟩ := no_tail_proper_words D hD hTop (strideWindow ha i)
      (by change 0 < a + i.val; omega)
    obtain ⟨hxb, hyb⟩ := no_tail_proper_words D hD hTop (strideWindow hb i)
      (by change 0 < b + i.val; omega)
    obtain ⟨hx, hy⟩ := hword i
    exact ⟨hxa.trans ((congrArg (· = (1 : ℤ)) hx).to_iff.trans hxb.symm),
      hya.trans ((congrArg (· = (1 : ℤ)) hy).to_iff.trans hyb.symm)⟩
  have hrs : Set.range r = Set.range r' :=
    Set.ext fun i => (hR i).trans (((hm i).1).trans (hR' i).symm)
  have hcs : Set.range c = Set.range c' :=
    Set.ext fun i => (hC i).trans (((hm i).2).trans (hC' i).symm)
  have hv := embedded_inverse_eq_of_flag_ranges r c r' c' (physicalRawMatrix d)
    V V' iBA iAB' hrs hcs
  change (normalizedInverse (toeplitzGaugeUnit (n + 1) hg) U).submatrix
      (strideWindow ha) (strideWindow ha) =
    (normalizedInverse (toeplitzGaugeUnit (n + 1) hg) U).submatrix
      (strideWindow hb) (strideWindow hb)
  rw [ordinary_normalized_window U ha g hg
        (ordinary_raw_cut_of_square_flags rows cols B hBA _ (hcut haL))
        (ordinary_raw_cut_of_square_flags rows cols B hBA _ (hcut haR)),
    ordinary_normalized_window U hb g hg
        (ordinary_raw_cut_of_square_flags rows cols B hBA _ (hcut hbL))
        (ordinary_raw_cut_of_square_flags rows cols B hBA _ (hcut hbR))]
  exact congrArg (normalizedInverse G) (hA.trans (hv.trans hB.symm))

private theorem no_tail_vacant_words (D : Diagram) (hD : IsConnectedSkew D)
    (hTop : (cellProfile D).2.xi 0 = Top) {x : ℕ} (hx : 0 < x) (hxN : x < n + 1)
    (hv : NoTailVacant D x) : Xw D x = 0 ∧ Yw D x = 0 := by
  let X : Fin (n + 1) := ⟨x, hxN⟩
  have hn : (span D : ℤ) = Top := (SkewRibbonPeriod.span_eq_xi_zero hD).trans hTop
  have hx' : (x : ℤ) ≤ span D := by rw [hn]; exact_mod_cast hxN.le
  obtain ⟨hR, hC⟩ := no_tail_proper_words D hD hTop X hx
  have hr (i : Fin (cellProfile D).1) :
      ((wholeProperRows (cellProfile D).2 hTop i).val : ℤ) =
        rowPos (profileBetaDiagram (cellProfile D).2) i := by
    have h := rowPos_cast (profileBetaDiagram (cellProfile D).2) i
    change (rowPos (profileBetaDiagram (cellProfile D).2) i : ℤ) =
      wholeProperRowFlags (cellProfile D).2 i - (cellProfile D).2.zeta (Fin.last _) at h
    rw [(cellProfile D).2.zeta_last, sub_zero] at h
    exact (whole_proper_row_int (cellProfile D).2 hTop i).trans h.symm
  have hc (i : Fin (cellProfile D).1) :
      ((wholeProperCols (cellProfile D).2 hTop i).val : ℤ) =
        colPos (profileBetaDiagram (cellProfile D).2) i := by
    have h := colPos_cast (profileBetaDiagram (cellProfile D).2) i
    change (colPos (profileBetaDiagram (cellProfile D).2) i : ℤ) =
      wholeProperColFlags (cellProfile D).2 i - (cellProfile D).2.zeta (Fin.last _) at h
    rw [(cellProfile D).2.zeta_last, sub_zero] at h
    exact (whole_proper_col_int (cellProfile D).2 hTop i).trans h.symm
  constructor
  · rcases Xw_bit hD (by positivity : (0 : ℤ) ≤ (x : ℤ)) hx' with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hR.mpr h
      have he := (hr i).symm.trans (congrArg (fun z : Fin (n + 1) => (z.val : ℤ)) hi)
      exact (hv.1 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by exact_mod_cast he⟩)).elim
  · rcases Yw_bit hD (by positivity : (0 : ℤ) ≤ (x : ℤ)) hx' with h | h
    · exact h
    · obtain ⟨i, hi⟩ := hC.mpr h
      have he := (hc i).symm.trans (congrArg (fun z : Fin (n + 1) => (z.val : ℤ)) hi)
      exact (hv.2 (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by exact_mod_cast he⟩)).elim

private theorem no_tail_actual_word_windows {a d L p : ℕ}
    (H F : Bool → NoTailRead n) (hN : 1 < n + 1) (hp : 0 < p) (hL : 0 < L) (ha : 0 < a)
    (hConn : ∀ σ, IsConnectedSkew (F σ).diagram)
    (hH : IsConnectedSkew (H false).diagram)
    (hEq : (H false).Q + (H true).Q = (F false).Q + (F true).Q)
    (hB : ∀ j ≤ L, a + j * p + d ≤ n + 1)
    (hCutsH : ∀ σ j, j ≤ L → HasPhysicalSquareCutBefore (H σ).diagram (a + j * p) ∧
      HasPhysicalSquareCutBefore (H σ).diagram (a + j * p + d))
    (hCutsF : ∀ σ j, j ≤ L → HasPhysicalSquareCutBefore (F σ).diagram (a + j * p) ∧
      HasPhysicalSquareCutBefore (F σ).diagram (a + j * p + d))
    (hDriverH : ∀ σ t, 0 < t → t ≤ L →
      NoTailVacant (H σ).diagram (t * p) ∧
      HasPhysicalSquareCutBefore (H σ).diagram (t * p) ∧
        HasPhysicalSquareCutBefore (H σ).diagram (t * p + 1))
    (hDriverF : ∀ σ t, 0 < t → t ≤ L → HasPhysicalSquareCutBefore (F σ).diagram (t * p))
    (hSource : ∀ σ j, j ≤ L → ∀ i : Fin d,
      Xw (F σ).diagram ((a + j * p + i.val : ℕ) : ℤ) =
        Xw (F σ).diagram ((a + i.val : ℕ) : ℤ) ∧
      Yw (F σ).diagram ((a + j * p + i.val : ℕ) : ℤ) =
        Yw (F σ).diagram ((a + i.val : ℕ) : ℤ)) :
    ∀ j ≤ L, ∀ i : Fin d,
      Xw (H false).diagram ((a + j * p + i.val : ℕ) : ℤ) =
        Xw (H false).diagram ((a + i.val : ℕ) : ℤ) ∧
      Yw (H false).diagram ((a + j * p + i.val : ℕ) : ℤ) =
        Yw (H false).diagram ((a + i.val : ℕ) : ℤ) := by
  let R : Set (NoTailRead n) := {H false, H true, F false, F true}
  have hCuts (j : ℕ) (hj : j ≤ L) (D : NoTailRead n) (hd : D ∈ R) :
      HasPhysicalSquareCutBefore D.diagram (a + j * p) ∧
        HasPhysicalSquareCutBefore D.diagram (a + j * p + d) := by
    change D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)) at hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hCutsH false j hj
    · exact hCutsH true j hj
    · exact hCutsF false j hj
    · exact hCutsF true j hj
  have hDrive (t : ℕ) (ht : t = 1 ∨ t = L) (D : NoTailRead n) (hd : D ∈ R) :
      HasPhysicalSquareCutBefore D.diagram (t * p) := by
    have ht₀ : 0 < t := by rcases ht with ht | ht <;> omega
    have htL : t ≤ L := by rcases ht with ht | ht <;> omega
    change D ∈ ({H false, H true, F false, F true} : Set (NoTailRead n)) at hd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact (hDriverH false t ht₀ htL).2.1
    · exact (hDriverH true t ht₀ htL).2.1
    · exact hDriverF false t ht₀ htL
    · exact hDriverF true t ht₀ htL
  have hBase := hB 0 (Nat.zero_le L)
  simp only [zero_mul, add_zero] at hBase
  have hF (σ : Bool) (j : ℕ) (hj : j ≤ L) :
      noTailWindow (F σ) (a + j * p) d = noTailWindow (F σ) a d := by
    have c₀ := hCutsF σ 0 (Nat.zero_le L)
    simp only [zero_mul, add_zero] at c₀
    have c₁ := hCutsF σ j hj
    have h := no_tail_word_window_eq (F σ).diagram (hConn σ) (F σ).top
      (hB j hj) hBase (by omega) ha c₁.1 c₁.2 c₀.1 c₀.2 (hSource σ j hj)
    simpa only [noTailWindow, dite_eq_left (hB j hj), dite_eq_left hBase, NoTailRead.Q] using h
  have hZero (σ : Bool) (t q : ℕ) (ht : 0 < t) (htL : t ≤ L) (hq : q < d) :
      noTailConnection (H σ) (t * p) q 0 = 0 := by
    have hc := hDriverH σ t ht htL
    have hu : t * p + q < n + 1 := by have := hB t htL; omega
    let u : Fin (n + 1) := ⟨t * p + q, hu⟩
    have hq0 : t * p < n + 1 := by omega
    have he := ordinary_no_tail_driver_vacant (H σ).diagram (H σ).top
      hq0 hc.1 hc.2.1 hc.2.2 u (by change t * p ≤ t * p + q; omega)
    have hw : noTailConnection (H σ) (t * p) q 0 =
        columnCoefficients ((H σ).Q *ᵥ Pi.single u 1) (t * p + 0) := dite_eq_left hu
    rw [hw, add_zero]
    exact he
  have hOpp (q : ℕ) (hq : q < d) :
      noTailConnection (H false) (L * p) q 0 - noTailConnection (H true) (L * p) q 0 =
        -(noTailConnection (H false) p q 0 - noTailConnection (H true) p q 0) := by
    have h0 := hZero false 1 q (by decide) (by omega) hq
    have h1 := hZero true 1 q (by decide) (by omega) hq
    simp only [one_mul] at h0 h1
    rw [hZero false L q hL le_rfl hq, hZero true L q hL le_rfl hq, h0, h1, sub_self, neg_zero]
  have hU := no_tail_actual_windows_upper H F hN hp hL hEq hB hCuts hDrive hF hOpp
  intro j hj
  have c₀ := hCutsH false 0 (Nat.zero_le L)
  simp only [zero_mul, add_zero] at c₀
  have c₁ := hCutsH false j hj
  apply ordinary_no_tail_words_of_upper (H false).diagram hH (H false).top
    (hB j hj) hBase (by omega) ha c₁.1 c₁.2 c₀.1 c₀.2
  intro i k hik
  have h := hU j hj i k hik
  simpa only [noTailWindow, dite_eq_left (hB j hj), dite_eq_left hBase, NoTailRead.Q,
    Matrix.submatrix_apply] using h

end PhysicalWords

/-- Original no-live ordinary HH restoration. There is no live observation:
the actual proper marked windows and the actual private windows both return
from their own physical edges, including the clipped final marked window. -/
theorem ordinary_no_tail_no_live_words {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegalNonempty) (ha : ω.case = .a) (hp : 2 ≤ ω.period)
    (hph : ω.IsPhases ω.widthZ 0) (hD : IsConnectedSkew D) (hD₂ : 2 ≤ D.card)
    (hrow : IsRowDiagram D) (hI : SkewRibbonPeriod.interior D = ∅)
    (hH : IsConnectedSkew H) (hwhole : cellSchur (ω.compose D) = cellSchur H) :
    let M := span D
    let p := ω.period.toNat
    let w := ω.width
    span H = M * p + w ∧ OrdinaryRibbonGridCuts H M p w ∧
      HasPhysicalSquareCutBefore H w ∧ OrdinaryNoTailWords H M p w := by
  intro M p w
  let P := ω.compose D
  have hP : IsConnectedSkew P := hω.1.isConnectedSkew_compose hD
  have hM : 2 ≤ M := two_le_span_of_two_le_card hD hD₂
  have hpZ : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hp₂ : 2 ≤ p := by exact_mod_cast (show (2 : ℤ) ≤ p by rw [hpZ]; exact hp)
  have hwZ : (w : ℤ) = ω.widthZ := rfl
  have hw : 0 < w := by
    have hx := hω.width_pos
    rw [← hwZ] at hx
    have he : (0 : ℤ) < w := by omega
    exact_mod_cast he
  have hpw : w < p := by
    exact_mod_cast (show (w : ℤ) < p by rw [hpZ, hwZ]; exact hω.width_lt_period)
  obtain ⟨hspanP, cP, cPr⟩ := ordinary_ribbon_source_grid_cuts hω.1 hp hD hI
  change span P = M * p + w at hspanP
  have hSpanH : span H = M * p + w :=
    (span_eq_of_cellSchur_eq hP hH hwhole).symm.trans hspanP
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hP hH hwhole hspanP hpw cP cPr
  obtain ⟨hHL, hHU⟩ := ordinary_no_tail_no_live_lips hω ha hp hph hD hrow hI hH hwhole
  obtain ⟨hPL, hPU⟩ := ordinary_no_tail_no_live_lips hω ha hp hph hD hrow hI hP rfl
  let n := M * p + w - 1
  have hNp : p ≤ M * p := Nat.le_mul_of_pos_left _ (by omega)
  have hSize : M * p + w = n + 1 := by dsimp [n]; omega
  have hn : 1 < n + 1 := by omega
  have hTop (S : Diagram) (hS : IsConnectedSkew S) (hs : span S = M * p + w) :
      (cellProfile S).2.xi 0 = ((n + 1 : ℕ) : ℤ) := by
    rw [← SkewRibbonPeriod.span_eq_xi_zero hS, hs, hSize]
  let A : Bool → NoTailRead n
    | false => ⟨H, hTop H hH hSpanH⟩
    | true => ⟨rotate H, hTop _ (isConnectedSkew_rotate hH) (span_rotate.trans hSpanH)⟩
  let B : Bool → NoTailRead n
    | false => ⟨P, hTop P hP hspanP⟩
    | true => ⟨rotate P, hTop _ (isConnectedSkew_rotate hP) (span_rotate.trans hspanP)⟩
  have hPair : (A false).Q + (A true).Q = (B false).Q + (B true).Q :=
    no_tail_q_pair hP hH hwhole (B false).top (B true).top (A false).top (A true).top
  have hConn (σ : Bool) : IsConnectedSkew (B σ).diagram := by
    cases σ
    · exact hP
    · exact isConnectedSkew_rotate hP
  have hGrid (R : Bool → NoTailRead n) (h0 : OrdinaryRibbonGridCuts (R false).diagram M p w)
      (h1 : OrdinaryRibbonGridCuts (R true).diagram M p w) (σ : Bool) :
      OrdinaryRibbonGridCuts (R σ).diagram M p w := by cases σ <;> assumption
  have hGA (σ : Bool) := hGrid A cH cHr σ
  have hGB (σ : Bool) := hGrid B cP cPr σ
  have hDrivers (σ : Bool) (j : ℕ) (hj : 0 < j) (hjM : j ≤ M) :
      NoTailVacant (A σ).diagram (j * p) ∧ HasPhysicalSquareCutBefore (A σ).diagram (j * p) ∧
        HasPhysicalSquareCutBefore (A σ).diagram (j * p + 1) := by
    have hg := (hGA σ).1 j hj hjM
    have hh := hHL j hj hjM
    cases σ
    · exact ⟨hh.1.1, hg, hh.1.2⟩
    · exact ⟨hh.2.1, hg, hh.2.2⟩
  have hSource (σ : Bool) (j r : ℕ) (hj : j ≤ M) (hr : 0 < r) (hrp : r < p)
      (hrw : r ≠ w) (hEnd : j = M → r < w) :
      Xw (B σ).diagram ((j * p + r : ℕ) : ℤ) = Xw (B σ).diagram r ∧
        Yw (B σ).diagram ((j * p + r : ℕ) : ℤ) = Yw (B σ).diagram r := by
    have hjoin : ((j * p + r : ℕ) : ℤ) = (j : ℤ) * ω.period + (r : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, hpZ]
    have h0 : 0 ≤ (j : ℤ) := by positivity
    have h1 : (j : ℤ) ≤ span D := by exact_mod_cast hj
    have h2 : (0 : ℤ) < r := by exact_mod_cast hr
    have h3 : (r : ℤ) < ω.period := by rw [← hpZ]; exact_mod_cast hrp
    have h4 : (r : ℤ) ≠ ω.widthZ := by rw [← hwZ]; exact_mod_cast hrw
    have h5 : (j : ℤ) = span D → (r : ℤ) < ω.widthZ := by
      intro h
      rw [← hwZ]
      exact_mod_cast hEnd (by exact_mod_cast h)
    cases σ
    · change Xw P _ = Xw P r ∧ Yw P _ = Yw P r
      rw [hjoin]
      exact ordinary_no_tail_source_repeat hω ha hp hph hD h0 h1 h2 h3 h4 h5
    · have hcase : ω.rotate.case = .a := by simp [MarkedInner.rotate_case, AttachCase.rotate, ha]
      have hphase : ω.rotate.IsPhases ω.rotate.widthZ 0 := by
        simpa only [MarkedInner.widthZ_rotate, sub_zero, sub_self] using hω.isPhases_rotate hph
      have hh := ordinary_no_tail_source_repeat hω.rotate hcase (by rwa [MarkedInner.period_rotate])
        hphase (isConnectedSkew_rotate hD) (j := (j : ℤ)) (r := (r : ℤ)) h0
        (by rwa [span_rotate]) h2 (by rwa [MarkedInner.period_rotate])
        (by rwa [MarkedInner.widthZ_rotate]) (by rwa [span_rotate, MarkedInner.widthZ_rotate])
      rw [MarkedInner.rotate_compose hD.2.1 ω, MarkedInner.period_rotate] at hh
      change Xw (rotate P) _ = Xw (rotate P) r ∧ Yw (rotate P) _ = Yw (rotate P) r
      rw [hjoin]
      exact hh
  have hslit (j : ℕ) (hj : j ≤ M) : 1 + j * p + (w - 1) ≤ n + 1 := by
    have := Nat.mul_le_mul_right p hj
    omega
  have hpriv (j : ℕ) (hj : j ≤ M - 1) : w + 1 + j * p + (p - w - 1) ≤ n + 1 := by
    have he := Nat.mul_le_mul_right p (show j + 1 ≤ M by omega)
    rw [Nat.add_mul, one_mul] at he
    omega
  have hStart (S : Diagram) (hS : IsConnectedSkew S) : HasPhysicalSquareCutBefore S 1 :=
    SkewAreaInduction.nativeCut_of_hwd_pred hS (by decide)
      (by have := span_pos hS; omega) (by simpa only [Nat.cast_one, sub_self] using hwd_zero S)
  have hEnd (S : Diagram) (hS : IsConnectedSkew S) : HasPhysicalSquareCutBefore S (span S) := by
    intro i
    have h := physical_exterior_flags_absent S hS
    exact ⟨fun _ => (h i).2.2.2, fun _ => (h i).2.2.1⟩
  have markCuts (R : Bool → NoTailRead n) (hR : ∀ σ, IsConnectedSkew (R σ).diagram)
      (hSpan : ∀ σ, span (R σ).diagram = M * p + w)
      (hLo : ∀ σ j, 0 < j → j ≤ M → HasPhysicalSquareCutBefore (R σ).diagram (j * p + 1))
      (hHi : ∀ σ j, j < M → HasPhysicalSquareCutBefore (R σ).diagram (j * p + w))
      (σ : Bool) (j : ℕ) (hj : j ≤ M) :
      HasPhysicalSquareCutBefore (R σ).diagram (1 + j * p) ∧
        HasPhysicalSquareCutBefore (R σ).diagram (1 + j * p + (w - 1)) := by
    constructor
    · by_cases hj₀ : j = 0
      · simpa only [hj₀, zero_mul, add_zero] using hStart _ (hR σ)
      · rw [Nat.add_comm 1]
        exact hLo σ j (Nat.pos_of_ne_zero hj₀) hj
    · rw [show 1 + j * p + (w - 1) = j * p + w by omega]
      rcases lt_or_eq_of_le hj with h | h
      · exact hHi σ j h
      · rw [h, ← hSpan σ]
        exact hEnd _ (hR σ)
  have hAC (σ : Bool) : IsConnectedSkew (A σ).diagram := by
    cases σ
    · exact hH
    · exact isConnectedSkew_rotate hH
  have hAs (σ : Bool) : span (A σ).diagram = M * p + w := by
    cases σ
    · exact hSpanH
    · exact span_rotate.trans hSpanH
  have hBs (σ : Bool) : span (B σ).diagram = M * p + w := by
    cases σ
    · exact hspanP
    · exact span_rotate.trans hspanP
  have hCM (σ : Bool) (j : ℕ) (hj : j ≤ M) :=
    markCuts A hAC hAs (fun s i hi hi' => (hDrivers s i hi hi').2.2)
      (fun s i hi => by
        have h := hHU i hi
        cases s
        · exact h.1.2
        · exact h.2.2) σ j hj
  have hCF (σ : Bool) (j : ℕ) (hj : j ≤ M) :=
    markCuts B hConn hBs
      (fun s i hi hi' => by
        have h := hPL i hi hi'
        cases s
        · exact h.1.2
        · exact h.2.2)
      (fun s i hi => by
        have h := hPU i hi
        cases s
        · exact h.1.2
        · exact h.2.2) σ j hj
  have privCuts (R : Bool → NoTailRead n)
      (hR : ∀ s, OrdinaryRibbonGridCuts (R s).diagram M p w)
      (s : Bool) (j : ℕ) (hj : j ≤ M - 1) :
      HasPhysicalSquareCutBefore (R s).diagram (w + 1 + j * p) ∧
        HasPhysicalSquareCutBefore (R s).diagram (w + 1 + j * p + (p - w - 1)) := by
    constructor
    · rw [show w + 1 + j * p = j * p + w + 1 by omega]
      exact (hR s).2 j (by omega)
    · rw [show w + 1 + j * p + (p - w - 1) = (j + 1) * p by rw [Nat.add_mul, one_mul]; omega]
      exact (hR s).1 (j + 1) (by omega) (by omega)
  have hRepeated {a d L : ℕ} (hLE : L ≤ M)
      (hLocal : ∀ j ≤ L, ∀ i : Fin d, 0 < a + i.val ∧ a + i.val < p ∧
        a + i.val ≠ w ∧ (j = M → a + i.val < w))
      (σ : Bool) (j : ℕ) (hj : j ≤ L) (i : Fin d) :
      Xw (B σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Xw (B σ).diagram (a + i.val : ℕ) ∧
      Yw (B σ).diagram ((a + j * p + i.val : ℕ) : ℤ) = Yw (B σ).diagram (a + i.val : ℕ) := by
    obtain ⟨h1, h2, h3, h4⟩ := hLocal j hj i
    have he : a + j * p + i.val = j * p + (a + i.val) := by omega
    rw [he]
    exact hSource σ j (a + i.val) (hj.trans hLE) h1 h2 h3 h4
  have hm := no_tail_actual_word_windows A B hn (by omega) (by omega : 0 < M)
    (by decide : 0 < 1) hConn hH hPair hslit hCM hCF hDrivers
    (fun s j hj hj' => (hGB s).1 j hj hj')
    (hRepeated le_rfl (fun j hj i => by have := i.isLt; omega))
  have hh := no_tail_actual_word_windows A B hn (by omega) (by omega : 0 < M - 1)
    (by omega : 0 < w + 1) hConn hH hPair hpriv (privCuts A hGA) (privCuts B hGB)
    (fun s j hj hj' => hDrivers s j hj (by omega))
    (fun s j hj hj' => (hGB s).1 j hj (by omega))
    (hRepeated (show M - 1 ≤ M by omega) (fun j hj i => by have := i.isLt; omega))
  have hVac (x : ℕ) (h0 : 0 < x) (hs : x < M * p + w) (hv : NoTailVacant H x) :
      Xw H x = 0 ∧ Yw H x = 0 :=
    no_tail_vacant_words H hH (A false).top h0 (by rwa [← hSize]) hv
  have hGridWords (j : ℕ) (hj : 0 < j) (hjM : j ≤ M) :
      Xw H (j * p : ℕ) = 0 ∧ Yw H (j * p : ℕ) = 0 :=
    hVac _ (Nat.mul_pos hj (by omega)) (by
      have := Nat.mul_le_mul_right p hjM
      omega) (hHL j hj hjM).1.1
  have hWidthWords (j : ℕ) (hj : j < M) :
      Xw H (j * p + w : ℕ) = 0 ∧ Yw H (j * p + w : ℕ) = 0 :=
    hVac _ (by omega) (by have := Nat.mul_lt_mul_of_pos_right hj (by omega : 0 < p); omega)
      (hHU j hj).1.1
  have hFirstCut : HasPhysicalSquareCutBefore H w := by
    simpa only [w, zero_mul, zero_add] using (hHU 0 (by omega)).1.2
  refine ⟨hSpanH, cH, hFirstCut, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j r hj hjM hr hrw
    obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le hr.le
    have hj₀ : j₀ ≤ M := by exact_mod_cast hjM
    have hr₀ : 0 < r₀ := by exact_mod_cast hr
    have hr₁ : r₀ < w := by exact_mod_cast hrw
    let i : Fin (w - 1) := ⟨r₀ - 1, by omega⟩
    have e₁ : 1 + j₀ * p + i.val = j₀ * p + r₀ := by change 1 + j₀ * p + (r₀ - 1) = _; omega
    have e₂ : 1 + i.val = r₀ := by change 1 + (r₀ - 1) = _; omega
    have he := hm j₀ hj₀ i
    change Xw H _ = Xw H _ ∧ Yw H _ = Yw H _ at he
    rw [e₁, e₂] at he
    exact_mod_cast he
  · intro j r hj hjM hr hrp
    obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨r₀, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ r by omega)
    have hj₀ : j₀ < M := by exact_mod_cast hjM
    have hr₀ : w < r₀ := by exact_mod_cast hr
    have hr₁ : r₀ < p := by exact_mod_cast hrp
    let i : Fin (p - w - 1) := ⟨r₀ - (w + 1), by omega⟩
    have e₁ : w + 1 + j₀ * p + i.val = j₀ * p + r₀ := by
      change w + 1 + j₀ * p + (r₀ - (w + 1)) = _
      omega
    have e₂ : w + 1 + i.val = r₀ := by change w + 1 + (r₀ - (w + 1)) = _; omega
    have he := hh j₀ (by omega) i
    change Xw H _ = Xw H _ ∧ Yw H _ = Yw H _ at he
    rw [e₁, e₂] at he
    exact_mod_cast he
  · intro j hj hjM
    obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    by_cases h0 : j₀ = 0
    · simp [h0, Xw_zero]
    · exact_mod_cast (hGridWords j₀ (Nat.pos_of_ne_zero h0) (by exact_mod_cast hjM)).1
  · intro j hj hjM
    obtain ⟨j₀, rfl⟩ := Int.eq_ofNat_of_zero_le hj
    have h0 : j₀ ≤ M := by exact_mod_cast hjM
    rcases lt_or_eq_of_le h0 with he | he
    · exact_mod_cast (hWidthWords j₀ he).2
    · rw [he, ← show (span H : ℤ) = (M : ℤ) * (p : ℤ) + w by exact_mod_cast hSpanH]
      exact Yw_span (span_pos hH)
  · simpa only [zero_mul, zero_add] using (hWidthWords 0 (by omega)).1
  · exact_mod_cast (hGridWords M (by omega) le_rfl).2

end SkewRestorationClock
