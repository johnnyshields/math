/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedCapCuts

/-!
# The starts of the cap components lie beyond the contacts, from a cut inside \((t,s]\)

The paper's standing assumption for `subsec:two-mixed-tails-e51` is that "the altered flags lie in the
first genuine component" of the zero board.  The zero board of the mark has rows
\((R\setminus\{s\})\cup\{t\}\) and columns \(C\).  A square cut of that board before \(L\) with
\(t<L\le s\) exists exactly when the first genuine component contains the altered rows, since the
prefix height of the mark is positive and the move \(s\mapsto t\) lowers it by one on \([t,s)\).  From
such a cut:

* the last square component of the forward first cap starts above \(t\) (the cap and the interior
  board have the same flags from \(L\) on), and
* the last square component of the turned first cap starts above \(w-s\) (the turned cap flags
  below \(L\) are the reflected interior flags with rows and columns exchanged).

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- Suffix balance of a cap from the closed words of its diagram. -/
theorem cap_bal_of_words {D : Diagram} (hD : IsConnectedSkew D) {N w : ℕ}
    (hT : (cellProfile D).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hw : w < N + 1)
    (hcut : HasPhysicalSquareCutBefore D (w + 1)) {L : ℕ} (hL : 1 ≤ L) :
    LastComponent.bal ((OneTailActualCap.ofCut D w hcut).rows.map Fin.valEmbedding)
        ((OneTailActualCap.ofCut D w hcut).cols.map Fin.valEmbedding) L =
      ((Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ Xw D (x.val : ℤ) = 1)).card : ℤ) -
        (Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ Yw D (x.val : ℤ) = 1)).card := by
  classical
  have hfl := cap_flags_of_words hD hT hw hcut
  unfold LastComponent.bal
  have e1 : ((OneTailActualCap.ofCut D w hcut).rows.map Fin.valEmbedding).filter
      (fun x => L ≤ x) =
      ((Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ Xw D (x.val : ℤ) = 1)).map
        Fin.valEmbedding) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hy, ((hfl x).1.mp hx).2⟩, rfl⟩
    · rintro ⟨x, ⟨hy, hX⟩, rfl⟩
      exact ⟨⟨x, ((hfl x).1.mpr ⟨by omega, hX⟩), rfl⟩, hy⟩
  have e2 : ((OneTailActualCap.ofCut D w hcut).cols.map Fin.valEmbedding).filter
      (fun x => L ≤ x) =
      ((Finset.univ.filter (fun x : Fin (w + 1) => L ≤ x.val ∧ Yw D (x.val : ℤ) = 1)).map
        Fin.valEmbedding) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hy⟩
      exact ⟨x, ⟨hy, ((hfl x).2.mp hx).2⟩, rfl⟩
    · rintro ⟨x, ⟨hy, hY⟩, rfl⟩
      exact ⟨⟨x, ((hfl x).2.mpr ⟨by omega, hY⟩), rfl⟩, hy⟩
  rw [e1, e2, Finset.card_map, Finset.card_map]

/-- **The last component of the forward cap starts above \(t\).** -/
theorem mixed_forward_start_gt_t {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    {cf : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    {L : ℕ} (htL : t < (L : ℤ)) (hLs : (L : ℤ) ≤ s)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    t < (cf.val : ℤ) := by
  classical
  have hsw := hph.2.1
  have ht0 := hph.2.2.2.1
  have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  obtain ⟨hM, hw, hwp, hFspan, -, cF, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hwN : χ.ω.width < N + 1 := by
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL1 : 1 ≤ L := by
    by_contra h
    have : L = 0 := by omega
    subst this
    have := hph.2.2.1
    omega
  have hLw : L ≤ χ.ω.width := by omega
  -- totals at pin one
  obtain ⟨-, B, hB, -⟩ := tts_read_band_board hF hFTop hN hwp cF (j := 1) (by omega) (by omega)
  have htot : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
    have e1 : B.rows = Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).1]
    have e2 : B.cols = Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hB x).2]
    rw [← e1, ← e2]; exact B.card_rows_eq_card_cols
  have hsuf := suffix_counts_of_prefix _ _ L htot hsplit
  -- flags agree with the cap from L on
  have hflags : ∀ x : Fin (χ.ω.width + 1), L ≤ x.val →
      ((Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1) ∧
        (Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1 ↔
          Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
    intro x hx
    have hxw : x.val ≤ χ.ω.width := Nat.lt_succ_iff.mp x.isLt
    have hp1 := mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) hxw
    have hp0 := mixed_c_source_pin_words hχ hW hc hph (j := 0) (Nat.zero_le _) hxw
    simp only [Nat.zero_mul, Nat.zero_add] at hp0
    have hxt : ¬ ((x.val : ℕ) : ℤ) = t := by omega
    have hX0 : Xw χ.D ((0 : ℕ) : ℤ) = 0 := Xw_zero _
    refine ⟨?_, ?_⟩
    · rw [hp1.1, hp0.1, hX0]
      by_cases hs' : ((x.val : ℕ) : ℤ) = s
      · rw [ite_eq_left hs']; simp [hs']
      · rw [ite_eq_right hs', ite_eq_right hxt]
        simp [hs', hxt]
    · rw [hp1.2, hp0.2]
  have hcapEq : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => L ≤ x.val ∧
        Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => L ≤ x.val ∧
        Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)).card := by
    have e1 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => L ≤ x.val ∧
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => L ≤ x.val ∧
        Xw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mp h2)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).1.mpr h2)⟩
    have e2 : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => L ≤ x.val ∧
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)) =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => L ≤ x.val ∧
        Yw (χ.ω.compose χ.D) (x.val : ℤ) = 1)) := by
      apply Finset.filter_congr
      intro x _
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mp h2)⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, ((hflags x h1).2.mpr h2)⟩
    rw [← e1, ← e2]; exact hsuf
  have hbal := cap_bal_of_words hF hFTop hwN hcut hL1
  by_contra hcon
  have hcfL : cf.val < L := by omega
  have hpos := hcf.balpos L hcfL hLw
  rw [hbal, hcapEq] at hpos
  simp at hpos

set_option maxHeartbeats 800000 in
-- the proof unfolds the closed words of four reads and two reflected counts
/-- **The last component of the turned cap starts above \(w-s\).** -/
theorem mixed_turned_start_gt {χ : Chart} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {ct : Fin (χ.ω.width + 1)}
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    {L : ℕ} (htL : t < (L : ℤ)) (hLs : (L : ℤ) ≤ s)
    (hsplit : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
        x.val < L ∧ Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) :
    (χ.ω.width : ℤ) - s < ct.val := by
  classical
  have hsw := hph.2.1
  have ht0 := hph.2.2.1
  have hwz : (χ.ω.widthZ : ℤ) = χ.ω.width := rfl
  obtain ⟨hM, hw, hwp, hFspan, -⟩ := ordinary_one_tail_original_grid hχ hW hI hF rfl
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hFs : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := hFspan
  have hwN : χ.ω.width < N + 1 := by
    have : χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hL1 : 1 ≤ L := by omega
  have hLw : L ≤ χ.ω.width := by omega
  have hk1 : 1 ≤ χ.ω.width + 1 - L := by omega
  have hkw : χ.ω.width + 1 - L ≤ χ.ω.width := by omega
  have hbal := cap_bal_of_words (isConnectedSkew_rotate hF) hGr hwN hcutr hk1
  -- the turned words at the first window, as reflected interior flags
  have hXM : Xw χ.D ((span χ.D : ℕ) : ℤ) = 1 := Xw_span (by exact_mod_cast (by omega : 0 < span χ.D))
  have hYM : Yw χ.D ((span χ.D : ℕ) : ℤ) = 0 := Yw_span (by exact_mod_cast (by omega : 0 < span χ.D))
  have hrow : ∀ y : Fin (χ.ω.width + 1), y.val < L →
      ((Xw (rotate (χ.ω.compose χ.D)) (((Fin.rev y).val : ℕ) : ℤ) = 1 ↔
          Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y.val : ℕ) : ℤ) = 1) ∧
        (Yw (rotate (χ.ω.compose χ.D)) (((Fin.rev y).val : ℕ) : ℤ) = 1 ↔
          Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + y.val : ℕ) : ℤ) = 1)) := by
    intro y hy
    have hyw : y.val ≤ χ.ω.width := Nat.lt_succ_iff.mp y.isLt
    have hr : (Fin.rev y).val = χ.ω.width - y.val := by have := Fin.val_rev y; omega
    have hT := mixed_c_source_turned_words hF hFs (j := 0) (Nat.zero_le _) (k := χ.ω.width - y.val)
      (by omega)
    have hPM := mixed_c_source_pin_words hχ hW hc hph (j := span χ.D) le_rfl (k := y.val) hyw
    have hP1 := mixed_c_source_pin_flags hχ hW hc hI hph (j := 1) (by omega) (by omega)
      (hAE 1 (by omega) (by omega)) (k := y.val) hyw
    simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero] at hT
    have e : χ.ω.width - (χ.ω.width - y.val) = y.val := by omega
    rw [e] at hT
    rw [hr]
    have hys : ¬ ((y.val : ℕ) : ℤ) = s := by omega
    refine ⟨?_, ?_⟩
    · rw [hT.1, hPM.2, hP1.2]
    · rw [hT.2, hPM.1, hXM, hYM, ite_eq_right hys, hP1.1]
      by_cases hyt : ((y.val : ℕ) : ℤ) = t
      · have hts : ¬ t = s := fun h => hys (hyt.trans h)
        rw [ite_eq_left hyt]; simp [hyt, hts]
      · rw [ite_eq_right hyt]; simp [hyt, hys]
  have hrefl : ∀ P : Fin (χ.ω.width + 1) → Prop, [DecidablePred P] →
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => χ.ω.width + 1 - L ≤ x.val ∧ P x)).card =
        (Finset.univ.filter (fun y : Fin (χ.ω.width + 1) => y.val < L ∧ P (Fin.rev y))).card := by
    intro P _
    have := card_filter_rev_lt (w := χ.ω.width) (fun y : Fin (χ.ω.width + 1) => P y)
      (χ.ω.width + 1 - L)
    have e : χ.ω.width + 1 - (χ.ω.width + 1 - L) = L := by omega
    rw [e] at this
    exact this.symm
  have hX : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => χ.ω.width + 1 - L ≤ x.val ∧
      Xw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => x.val < L ∧
        Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
    rw [hrefl (fun x => Xw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1)]
    refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hrow y h1).1.mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hrow y h1).1.mpr h2⟩
  have hY : (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => χ.ω.width + 1 - L ≤ x.val ∧
      Yw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1)).card =
      (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) => x.val < L ∧
        Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card := by
    rw [hrefl (fun x => Yw (rotate (χ.ω.compose χ.D)) (x.val : ℤ) = 1)]
    refine congrArg Finset.card (Finset.filter_congr fun y _ => ?_)
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hrow y h1).2.mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, (hrow y h1).2.mpr h2⟩
  by_contra hcon
  have hctk : ct.val < χ.ω.width + 1 - L := by omega
  have hpos := hct.balpos (χ.ω.width + 1 - L) hctk hkw
  rw [hbal, hX, hY, hsplit] at hpos
  simp at hpos

end SkewRestorationBash
