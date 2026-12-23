/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationClock.InclusiveCapProduct
import SkewRestorationClock.PrefixSquare
import SkewRestorationClock.BalancedMarkTransfer

/-!
# Occurrence-free admission from equal source heads

Apply the native prefix square to the actual complete mate coframes.
Recover both directed cuts and words before using mark locality.
This is the occurrence-free admission on the unchanged connected coequal inner.
-/

namespace SkewRestorationClock

open SkewGluing MarkedInner SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos rowPos_cast colPos)
open scoped BigOperators

private noncomputable abbrev betaOf (D : Diagram) := profileBetaDiagram (cellProfile D).2

private theorem proper_row_mem_iff {D : Diagram} (hD : IsConnectedSkew D) {k : ℕ}
    (hk : k < span D) : k ∈ Set.range (rowPos (betaOf D)) ↔ Xw D (k : ℤ) = 1 := by
  have hh := (native_beta_words hD (Int.natCast_nonneg k) (by exact_mod_cast hk.le)).1
  change ((k : ℤ) ∈ Finset.univ.image (cellProfile D).2.xi ↔ Xw D (k : ℤ) = 1) at hh
  rw [← hh]
  have cast (i : Fin (cellProfile D).1) :
      (rowPos (betaOf D) i : ℤ) = (cellProfile D).2.xi i.succ := by
    have hi := rowPos_cast (betaOf D) i
    change (rowPos (betaOf D) i : ℤ) =
      (cellProfile D).2.xi i.succ - (cellProfile D).2.zeta (Fin.last _) at hi
    simpa only [Profile.zeta_last, sub_zero] using hi
  constructor
  · rintro ⟨i, hi⟩
    exact Finset.mem_image.mpr ⟨i.succ, Finset.mem_univ _, by rw [← cast i, hi]⟩
  · intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
    cases i using Fin.cases with
    | zero =>
      rw [← SkewRibbonPeriod.span_eq_xi_zero hD] at hi
      exact (hk.ne (by exact_mod_cast hi.symm)).elim
    | succ j =>
      rw [← cast j] at hi
      exact ⟨j, by exact_mod_cast hi⟩

private theorem same_bit {a b : ℤ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (h : a = 1 ↔ b = 1) : a = b := by omega

private theorem words_of_proper_flags {D Y : Diagram} (hD : IsConnectedSkew D)
    (hY : IsConnectedSkew Y) {k : ℕ} (hk₀ : 0 < k) (hkD : k < span D) (hkY : k < span Y)
    (hR : k ∈ Set.range (rowPos (betaOf Y)) ↔ k ∈ Set.range (rowPos (betaOf D)))
    (hC : k ∈ Set.range (colPos (betaOf Y)) ↔ k ∈ Set.range (colPos (betaOf D))) :
    Xw D (k : ℤ) = Xw Y (k : ℤ) ∧ Yw D (k : ℤ) = Yw Y (k : ℤ) := by
  have eR := (proper_row_mem_iff hD hkD).symm.trans (hR.symm.trans (proper_row_mem_iff hY hkY))
  have eC := (proper_column_exists_iff_closed_word hD hk₀ hkD.le).symm.trans
    (hC.symm.trans (proper_column_exists_iff_closed_word hY hk₀ hkY.le))
  exact ⟨same_bit (Xw_bit hD (by omega) (by omega)) (Xw_bit hY (by omega) (by omega)) eR,
    same_bit (Yw_bit hD (by omega) (by omega)) (Yw_bit hY (by omega) (by omega)) eC⟩

private theorem normalized_window_of_same_words {D Y : Diagram} (hD : IsConnectedSkew D)
    (hY : IsConnectedSkew Y) {w : ℕ} (hwD : w < span D) (hwY : w < span Y)
    (hs : ∀ k : ℕ, 0 < k → k ≤ w →
      Xw D (k : ℤ) = Xw Y (k : ℤ) ∧ Yw D (k : ℤ) = Yw Y (k : ℤ))
    (x : ℤ × ℤ) (hx₀ : 0 ≤ content x) (hx₁ : content x ≤ (w : ℤ)) :
    x ∈ SkewGluing.normalize D ↔ x ∈ SkewGluing.normalize Y := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hx₀
  have hnD : n < span D := by omega
  have hnY : n < span Y := by omega
  have hd (j : ℕ) (hj : j < n) :
      wordA D ((j + 1 : ℕ) : ℤ) = wordA Y ((j + 1 : ℕ) : ℤ) ∧
      wordB D ((j + 1 : ℕ) : ℤ) = wordB Y ((j + 1 : ℕ) : ℤ) := by
    have h := hs (j + 1) (by omega) (by omega)
    rw [Xw_of_mem (by omega) (by omega), Xw_of_mem (by omega) (by omega)] at h
    rw [Yw_of_mem (by omega) (by omega), Yw_of_mem (by omega) (by omega)] at h
    exact ⟨h.2, h.1⟩
  have hlo : bitsLo (fun k : ℕ => wordA D (k : ℤ)) n =
      bitsLo (fun k : ℕ => wordA Y (k : ℤ)) n := by
    unfold bitsLo
    apply congrArg (fun z : ℤ => -z)
    exact Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_range.mp hj)).1
  have hhi : bitsLo (fun k : ℕ => wordB D (k : ℤ)) n =
      bitsLo (fun k : ℕ => wordB Y (k : ℤ)) n := by
    unfold bitsLo
    apply congrArg (fun z : ℤ => -z)
    exact Finset.sum_congr rfl fun j hj => (hd j (Finset.mem_range.mp hj)).2
  have he : x = (x.1, x.1 + (n : ℤ)) := by
    apply Prod.ext
    · rfl
    · change x.2 = x.1 + (n : ℤ)
      unfold content at hn
      omega
  rw [normalize_eq_fromBits hD, normalize_eq_fromBits hY, he,
    mem_fromBits_diag (isBitData_of_isConnectedSkew hD) hnD,
    mem_fromBits_diag (isBitData_of_isConnectedSkew hY) hnY]
  change (bitsLo (fun k : ℕ => wordA D (k : ℤ)) n ≤ x.1 ∧
      x.1 ≤ bitsLo (fun k : ℕ => wordB D (k : ℤ)) n) ↔
    (bitsLo (fun k : ℕ => wordA Y (k : ℤ)) n ≤ x.1 ∧
      x.1 ≤ bitsLo (fun k : ℕ => wordB Y (k : ℤ)) n)
  rw [hlo, hhi]

private theorem reflect_normalized_mem {D : Diagram} (hD : IsConnectedSkew D) (x : ℤ × ℤ) :
    ne (SkewGluing.normalize D) - x ∈ SkewGluing.normalize (SkewGluing.rotate D) ↔
      x ∈ SkewGluing.normalize D := by
  have hr : SkewGluing.normalize (SkewGluing.rotate (SkewGluing.normalize D)) =
      SkewGluing.normalize (SkewGluing.rotate D) := by
    change SkewGluing.normalize (SkewGluing.rotate (SkewGluing.translate (-(sw D)) D)) = _
    rw [rotate_translate_eq, normalize_translate (isConnectedSkew_rotate hD).2.1]
  rw [← hr, mem_normalize, sw_rotate (isConnectedSkew_normalize hD), mem_rotate]
  have he : -(ne (SkewGluing.normalize D) - x + -ne (SkewGluing.normalize D)) = x := by abel
  rw [he]

/-- The original full upper mark has actual equal complete end heads.
The complete native prefix square returns the mate cuts and both original
absolute windows, without an assumed occurrence or cut on the mate. -/
theorem occurrence_free_equal_head_admission {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {Y : Diagram} (hY : IsConnectedSkew Y) (hSchur : cellSchur ω.E = cellSchur Y)
    (hheads : ∀ k : ℕ, k ≤ ω.width → Xw ω.E (k : ℤ) = Xw (SkewGluing.rotate ω.E) (k : ℤ) ∧
      Yw ω.E (k : ℤ) = Yw (SkewGluing.rotate ω.E) (k : ℤ)) :
    let α := ω.translate (-(sw ω.E))
    let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
    let γ := β.translate (sw Y)
    HasPhysicalSquareCutBefore Y (ω.width + 1) ∧
      HasPhysicalSquareCutBefore (SkewGluing.rotate Y) (ω.width + 1) ∧
      MarkWindows (SkewGluing.normalize ω.E) (SkewGluing.normalize Y) 0 (span ω.E) ω.width ∧
      γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = ω.width ∧
        γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W := by
  let E := ω.E
  let w := ω.width
  let N := span E
  let Er := SkewGluing.rotate E
  let Yr := SkewGluing.rotate Y
  let α := ω.translate (-(sw E))
  let β : MarkedInner := ⟨SkewGluing.normalize Y, α.W, ω.v, ω.case⟩
  let γ := β.translate (sw Y)
  change HasPhysicalSquareCutBefore Y (w + 1) ∧ HasPhysicalSquareCutBefore Yr (w + 1) ∧
    MarkWindows (SkewGluing.normalize E) (SkewGluing.normalize Y) 0 N w ∧
      γ.IsLegal ∧ γ.E = Y ∧ γ.period = ω.period ∧ γ.width = w ∧
        γ.case = ω.case ∧ γ.v = ω.v ∧ β.hatMark β.W = α.hatMark α.W
  have hE := hω.isConnectedSkew_E
  have hEr := isConnectedSkew_rotate hE
  have hYr := isConnectedSkew_rotate hY
  have hN : span Y = N := span_eq_of_cellSchur_eq hY hE hSchur.symm
  have hNr : span Yr = N := (show span (SkewGluing.rotate Y) = span Y from span_rotate).trans hN
  have hErN : span Er = N := span_rotate
  have hsep : 2 * w < N := by
    have h1 : (N : ℤ) = ω.period + (w : ℤ) := hω.span_eq
    have h2 : (w : ℤ) < ω.period := hω.width_lt_period
    exact_mod_cast (show (2 : ℤ) * (w : ℤ) < (N : ℤ) by omega)
  have hw : w < N := by omega
  have hwE : w < span E := hw
  have hwEr : w < span Er := hErN.symm ▸ hw
  have hwY : w < span Y := hN.symm ▸ hw
  have hwYr : w < span Yr := hNr.symm ▸ hw
  have hwp : 1 ≤ w := by
    have hwZ : (1 : ℤ) ≤ (w : ℤ) := hω.width_pos
    exact_mod_cast hwZ
  have hheight : hwd E (w : ℤ) = 1 := by
    rw [hwd_eq_height hE (by omega) (by exact_mod_cast hw)]
    change ω.hi ω.widthZ - ω.lo ω.widthZ + 1 = 1
    rw [hω.1.private_singletons.1, sub_self, zero_add]
  have hheightR : hwd Er (w : ℤ) = 1 := by
    rw [← hheight]
    unfold hwd
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj₀, hjw⟩ := Finset.mem_Icc.mp hj
    obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hj₀
    have he := hheads k (by exact_mod_cast hjw)
    rw [he.1, he.2]
  have cE : HasPhysicalSquareCutBefore E (w + 1) :=
    nativeCut_of_hwd_pred hE (Nat.succ_pos _) (Nat.succ_le_of_lt hwE) (by simpa using hheight)
  have hw' : ((w + 1 : ℕ) : ℤ) - 1 = (w : ℤ) := by push_cast; ring
  have eqhead (k : ℕ) (hk : k < w + 1) :
      (cellPhysicalCoframe Er).coeff k = (cellPhysicalCoframe E).coeff k := by
    refine cell_coframe_window_of_words hEr hE (q := w + 1) (Nat.succ_pos _)
      (Nat.succ_le_of_lt hwEr) (Nat.succ_le_of_lt hwE)
      (by rwa [hw']) (by rwa [hw']) ?_ hk
    intro j hj
    have h := hheads j (by omega)
    exact ⟨h.1.symm, h.2.symm⟩
  have hprod (k : ℕ) (hk : k < w + 1) :
      (cellPhysicalCoframe Yr * cellPhysicalCoframe Y).coeff k =
        (cellPhysicalCoframe E * cellPhysicalCoframe E).coeff k := by
    rw [original_paired_coframe_product_before_cut hE hY hSchur (Nat.succ_le_of_lt hwE) k hk,
      Polynomial.coeff_mul, Polynomial.coeff_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have ht := Finset.HasAntidiagonal.mem_antidiagonal.mp hi
    rw [eqhead _ (by omega)]
  obtain ⟨cYr, cY, flags⟩ := native_prefix_square
    (profileBetaDiagram_connected (cellProfile Yr).2)
    (profileBetaDiagram_connected (cellProfile Y).2)
    (profileBetaDiagram_connected (cellProfile E).2)
    (cellProfile Yr).2.zeta_last (cellProfile Y).2.zeta_last cE hprod
  have low (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ w) :
      Xw E (k : ℤ) = Xw Y (k : ℤ) ∧ Yw E (k : ℤ) = Yw Y (k : ℤ) := by
    have h := flags k (by omega)
    exact words_of_proper_flags hE hY hk₀ (hk.trans_lt hwE) (hk.trans_lt hwY) h.2.2.1 h.2.2.2.1
  have high (k : ℕ) (hk₀ : 0 < k) (hk : k ≤ w) :
      Xw Er (k : ℤ) = Xw Yr (k : ℤ) ∧ Yw Er (k : ℤ) = Yw Yr (k : ℤ) := by
    have h := flags k (by omega)
    have ht := words_of_proper_flags hE hYr hk₀ (hk.trans_lt hwE) (hk.trans_lt hwYr) h.1 h.2.1
    have he := hheads k hk
    exact ⟨he.1.symm.trans ht.1, he.2.symm.trans ht.2⟩
  have hNE := coequal_normalized_ne hE hY hSchur
  have M : MarkWindows (SkewGluing.normalize E) (SkewGluing.normalize Y) 0 N w := by
    refine ⟨isConnectedSkew_normalize hE, isConnectedSkew_normalize hY,
      sw_normalize_eq hE, sw_normalize_eq hY, span_normalize _,
      (span_normalize _).trans hN, hwp, hsep, ?_, ?_, by simp [content]⟩
    · exact normalized_window_of_same_words hE hY hwE hwY low
    · intro x hx₀ hx₁
      let x' := ne (SkewGluing.normalize E) - x
      have hc : content x' = (N : ℤ) - 1 - content x := by
        change content (ne (SkewGluing.normalize E) - x) = _
        rw [MarkedInner.content_sub, content_ne (isConnectedSkew_normalize hE).2.1,
          maxContent_normalize hE]
      have hh := normalized_window_of_same_words hEr hYr hwEr hwYr high x'
        (by rw [hc]; omega) (by rw [hc]; omega)
      have hErx := reflect_normalized_mem hE x
      have hYrx := reflect_normalized_mem hY x
      rw [← hNE] at hYrx
      rw [SkewGluing.translate_zero]
      exact hYrx.symm.trans (hh.symm.trans hErx)
  have hα : α.IsLegal := isLegal_translate _ hω.1
  have hwα : span α.W = w := width_translate _ _
  have L : LocalMark (SkewGluing.normalize E) N w α.W ω.v :=
    localMark_of_legal M.conn M.sw_eq M.span_eq hwα hwp hα
  have hβ : β.IsLegal := by
    simpa only [add_zero] using (mark_locality M L ω.case).mp hα
  have hhat : β.hatMark β.W = α.hatMark α.W := by
    have h := M.hatMark_eq L (cs := ω.case)
    rw [add_zero] at h
    exact h
  refine ⟨cY, cYr, M, isLegal_translate _ hβ, ?_, rfl, (width_translate _ β).trans hwα,
    rfl, rfl, hhat⟩
  change SkewGluing.translate (sw Y) (SkewGluing.normalize Y) = Y
  unfold SkewGluing.normalize
  rw [SkewGluing.translate_translate, add_neg_cancel, SkewGluing.translate_zero]

end SkewRestorationClock
