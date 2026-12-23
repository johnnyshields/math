/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardChain.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.BoardUB

/-!
# The leading pole of the gauge along the blocks of a color

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "The input at `x_i` has leading pole of order `i`
with numerator the product of the first `i` negative reduced entries.  Earlier seats have order at
most `i - 1` by the cuts and regular eliminated solves."

`board_poleData`: for a board and a color (an irreducible `s = a₀ h_b + R₀`, the determinant of a
positive block), let `x_1 < ⋯ < x_q` be the opening columns of the blocks of that color and `x_0 = 0`.
Then the gauge `U_p = ι (coeff p (unitU m L jtSeries))` has pole order at most `poleOrd q x p` at
every `p ≤ m` and is `LeadS _ i` (exact pole order `i`, sign `(-1)^i`) at `x_i`.  These are the
hypotheses `hUB`, `hUE` of `firstDegree_isLeast`, hence `lem:threshold` for the actual boards.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators PowerSeries Matrix

section Chain

variable {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}

theorem compIdx_le_card (e : C ≃ I) (c : C) : compIdx e c ≤ Fintype.card C := by
  classical
  unfold compIdx
  exact (Finset.card_le_univ _)

/-- A block of the color exists. -/
theorem exists_of_colEps {s : Lambda} (hirr : Irreducible s) {k : ℕ} (h : colEps e s k = 1) :
    ∃ c : C, compIdx e c = k := by
  classical
  by_contra hno
  push Not at hno
  have hemp : IsEmpty {c : C // compIdx e c = k} := ⟨fun c => hno c.1 c.2⟩
  have h1 : bdet e k = 1 := by
    unfold bdet
    rw [Matrix.det_isEmpty]
  unfold colEps at h
  by_cases hass : Associated s (bdet e k)
  · rw [h1] at hass
    exact hirr.not_isUnit (associated_one_iff_isUnit.mp hass)
  · simp [hass] at h

theorem colEps_eq_zero_iff {s : Lambda} {k : ℕ} (h : ¬ Associated s (bdet e k)) :
    colEps e s k = 0 := by
  classical
  unfold colEps; simp [h]

theorem colEps_eq_one_iff {s : Lambda} {k : ℕ} (h : colEps e s k = 1) : Associated s (bdet e k) := by
  classical
  unfold colEps at h
  by_contra hn
  simp [hn] at h

/-- A block of the color is a positive block of span `b`. -/
theorem posBlock_of_color
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) {b : ℕ+}
    {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) {k : ℕ}
    (hk : colEps e s k = 1) :
    ∃ P : PosBlock e k, (P.rows (Fin.last P.n) - P.cols 0 : ℤ) = (b : ℕ) := by
  classical
  have hass := colEps_eq_one_iff hk
  rcases block_cases e he hweak k (exists_of_colEps hirr hk) with ⟨c₀, hc₀, hone, hee⟩ | ⟨⟨P⟩⟩
  · exfalso
    have h1 : bdet e k = 1 := block_det_unit e (compIdx e) k c₀ hc₀ hone hee
    rw [h1] at hass
    exact hirr.not_isUnit (associated_one_iff_isUnit.mp hass)
  · obtain ⟨R, hlin⟩ := P.linForm he
    have hb : b = P.span he := assoc_top_eq hs hlin hass
    refine ⟨P, ?_⟩
    rw [← P.span_eq he, ← hb]

open Classical in
/-- **The states of the chain.** -/
theorem board_states
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p) :
    ∀ i, i ≤ Ncol e s (Fintype.card C + 1) → ∃ (cs rs : Option C) (t : ℕ),
      SeatProps e b cs rs ∧ bLm e L cs rs ≠ 0 ∧ extBlk (compIdx e) cs = t ∧ Ncol e s t = i ∧
      (i = 0 → t = 0 ∧ cs = none) ∧ (1 ≤ i → 1 ≤ t ∧ colEps e s (t - 1) = 1 ∧ ∃ c, cs = some c) ∧
      LeadS (ι (bGau L cs)) i := by
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨none, none, 0, seatProps_virtual _, ?_, rfl, ?_, fun _ => ⟨rfl, rfl⟩,
      fun h => absurd h (by omega), ?_⟩
    · simp [bLm, extInv]
    · simp [Ncol]
    · have : bGau L (none : Option C) = 1 := rfl
      rw [this, map_one]
      exact ⟨1, by simp, by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨cs, rs, t, hS, hLne, hblk, hN, h00, h11, hLead⟩ := ih (by omega)
    have hN' : Ncol e s t < Ncol e s (Fintype.card C + 1) := by omega
    have htN : t ≤ Fintype.card C + 1 := by
      by_contra h
      have := Ncol_mono e s (show Fintype.card C + 1 ≤ t by omega)
      omega
    -- the next block of the color
    have hex : ∃ k, t ≤ k ∧ colEps e s k = 1 := by
      have hsplit := Finset.sum_range_add_sum_Ico (fun k => colEps e s k) htN
      have hpos : 0 < ∑ k ∈ Finset.Ico t (Fintype.card C + 1), colEps e s k := by
        unfold Ncol at hN' ; omega
      obtain ⟨k, hk, hk0⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hpos)
      refine ⟨k, (Finset.mem_Ico.mp hk).1, ?_⟩
      unfold colEps at hk0 ⊢
      by_cases h : Associated s (bdet e k) <;> simp [h] at hk0 ⊢
    obtain ⟨hkt, hkc⟩ := Nat.find_spec hex
    set k := Nat.find hex with hkdef
    have hmin : ∀ k', t ≤ k' → k' < k → colEps e s k' = 0 := by
      intro k' h1 h2
      have := Nat.find_min hex h2
      push Not at this
      have h3 := this h1
      unfold colEps at h3 ⊢
      by_cases h : Associated s (bdet e k') <;> simp [h] at h3 ⊢
    obtain ⟨P, hP⟩ := posBlock_of_color he hweak hs hirr hkc
    have hass := colEps_eq_one_iff hkc
    have hSκ := seatProps_pos he P hP
    have hcκ : extBlk (compIdx e) (some P.openC) = k + 1 := by
      simp [extBlk, P.compIdx_openC]
    have hspan : rv e (some P.closeC) = cv (some P.openC) + (b : ℕ) := by
      have h1 : (P.rows (Fin.last P.n) : ℤ) = (((e P.closeC : Fin (m + 1)) : ℕ) : ℤ) := rfl
      have h2 : (P.cols 0 : ℤ) = (((P.openC : Fin (m + 1)) : ℕ) : ℤ) := rfl
      simp only [rv, cv]
      omega
    have hext : ι (bLm e L (some P.openC) (some P.closeC)) =
        HahnSeries.single (-1 : ℤ) (1 : KK) :=
      ext_entry_expansion he hL hs ι hι P hass
    have hupole : ∀ c', extBlk (compIdx e) c' < extBlk (compIdx e) cs →
        PoleLE (ι (bGau L c')) ((i : ℤ) - 1) := by
      intro c' hc'
      rw [hblk] at hc'
      rcases Nat.eq_zero_or_pos i with hi0 | hi0
      · have := (h00 hi0).1; omega
      · obtain ⟨ht1, hcol, -⟩ := h11 hi0
        have hub := board_ub he hweak h0 hL hs hirr ι hι c'
        refine hub.mono ?_
        have h1 : Ncol e s (extBlk (compIdx e) c') ≤ Ncol e s (t - 1) :=
          Ncol_mono e s (by omega)
        have h2 : Ncol e s t = Ncol e s (t - 1) + 1 := by
          have := Ncol_succ e s (t - 1)
          rw [show t - 1 + 1 = t by omega, hcol] at this
          exact this
        omega
    obtain ⟨s', g, hs', hg, hrel⟩ := board_window he hweak h0 hL hs hirr ι hι cs rs
      (some P.openC) (some P.closeC) hS hSκ (by rw [hblk, hcκ]; omega) hspan hLne hext
      (fun k' _ h1 h2 => by
        rw [hblk] at h1
        rw [hcκ] at h2
        have h3 := hmin k' (by omega) (by omega)
        intro hass'
        have h4 : colEps e s k' = 1 := by unfold colEps; simp [hass']
        omega) hupole
    have hLead' : LeadS (ι (bGau L (some P.openC))) (i + 1) :=
      leadS_step hLead hs' hg hrel
    refine ⟨some P.openC, some P.closeC, k + 1, hSκ, ?_, hcκ, ?_, fun h => absurd h (by omega),
      fun _ => ⟨by omega, by simpa using hkc, P.openC, rfl⟩, hLead'⟩
    · intro h0'
      rw [h0', map_zero] at hext
      have h1 := congrArg (fun x : LaurentSeries KK => x.coeff (-1)) hext
      simp at h1
    · have hsplit := Finset.sum_range_add_sum_Ico (fun k => colEps e s k) hkt
      have hzero : ∑ k' ∈ Finset.Ico t k, colEps e s k' = 0 :=
        Finset.sum_eq_zero fun k' hk' => hmin k' (Finset.mem_Ico.mp hk').1 (Finset.mem_Ico.mp hk').2
      rw [Ncol_succ]
      unfold Ncol at hN ⊢
      rw [← hsplit, hzero] at *
      omega

theorem coeff_unitU_notMem {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {p : ℕ} (hp : p < m + 1)
    (hpC : (⟨p, hp⟩ : Fin (m + 1)) ∉ C) :
    coeff p (unitU m L jtSeries) = if p = 0 then 1 else 0 := by
  have h1 : (L *ᵥ coeffVec m jtSeries) ⟨p, hp⟩ = 0 := by
    simp [Matrix.mulVec, dotProduct, hL.row_eq_zero _ hpC]
  simp only [unitU, map_sub, coeff_one, coeff_ofVec_of_lt _ hp, h1, sub_zero]

open Classical in
/-- **The leading pole of the gauge along the blocks of a color.** -/
theorem board_poleData
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ)) (h0 : 0 ∉ C)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {b : ℕ+} {s a₀ R₀ : Lambda}
    (hs : LinForm b s a₀ R₀) (hirr : Irreducible s) (ι : LambdaField →+* LaurentSeries KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom b (expPoint a₀ R₀) p) :
    ∃ (q : ℕ) (x : ℕ → ℕ), x 0 = 0 ∧ (∀ i j, i < j → j ≤ q → x i < x j) ∧
      (∀ p, p ≤ m → PoleLE (ι (coeff p (unitU m L jtSeries))) ((poleOrd q x p : ℕ) : ℤ)) ∧
      (∀ i, i ≤ q → x i ≤ m →
        LeadS (ι (coeff (x i) (unitU m L jtSeries))) i) ∧
      (∀ i, 1 ≤ i → i ≤ q → ∃ c : C, ((c : Fin (m + 1)) : ℕ) = x i ∧
        Associated s (bdet e (compIdx e c)) ∧ ∀ d : C, compIdx e d = compIdx e c → c ≤ d) ∧
      (∀ c : C, Associated s (bdet e (compIdx e c)) → (∀ d : C, compIdx e d = compIdx e c → c ≤ d) →
        ∃ i, 1 ≤ i ∧ i ≤ q ∧ x i = ((c : Fin (m + 1)) : ℕ)) := by
  set q := Ncol e s (Fintype.card C + 1) with hq
  have H := board_states he hweak h0 hL hs hirr ι hι
  choose! cs rs t hS hLne hblk hN h00 h11 hLead using H
  have hcsC : ∀ i, 1 ≤ i → i ≤ q → ∃ c : C, cs i = some c := fun i h1 h2 => (h11 i h2 h1).2.2
  have hopen : ∀ i, 1 ≤ i → i ≤ q → ∃ c : C, cs i = some c ∧ t i = compIdx e c + 1 ∧
      colEps e s (compIdx e c) = 1 ∧ ∀ d : C, compIdx e d = compIdx e c → c ≤ d := by
    intro i h1 h2
    obtain ⟨c, hc⟩ := hcsC i h1 h2
    have hti : t i = compIdx e c + 1 := by rw [← hblk i h2, hc]; rfl
    obtain ⟨-, hcol, -⟩ := h11 i h2 h1
    refine ⟨c, hc, hti, by rw [hti] at hcol; simpa using hcol, fun d hd => ?_⟩
    have := (hS i h2).hminc (some d) (by rw [hblk i h2, hti]; simp [extBlk, hd])
    rw [hc] at this
    exact this.1
  refine ⟨q, fun i => cv (cs i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := (h00 0 (Nat.zero_le _) rfl).2
    simp [this, cv]
  · intro i j hij hj
    have hti : t i < t j := by
      by_contra hn
      have := Ncol_mono e s (not_lt.mp hn)
      rw [hN i (by omega), hN j hj] at this
      omega
    refine cv_lt_of_blk (e := e) h0 ?_
    rw [hblk i (by omega), hblk j hj]; exact hti
  · intro p hp
    by_cases hpC : (⟨p, by omega⟩ : Fin (m + 1)) ∈ C
    · set c : C := ⟨⟨p, by omega⟩, hpC⟩ with hc
      have hU : coeff p (unitU m L jtSeries) = bGau L (some c) := rfl
      rw [hU]
      refine (board_ub he hweak h0 hL hs hirr ι hι (some c)).mono ?_
      set n := Ncol e s (extBlk (compIdx e) (some c)) with hn
      have hnq : n ≤ q := Ncol_mono e s (by
        have := compIdx_le_card e c
        simp only [extBlk]; omega)
      have hsub : Finset.Icc 1 n ⊆ (Finset.Icc 1 q).filter fun i => cv (cs i) ≤ p := by
        intro j hj
        have hj' := Finset.mem_Icc.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj'.1, by omega⟩, ?_⟩
        obtain ⟨ht1, hcol, -⟩ := h11 j (by omega) hj'.1
        have htj : t j ≤ extBlk (compIdx e) (some c) := by
          by_contra hlt
          push Not at hlt
          have h1 : Ncol e s (extBlk (compIdx e) (some c)) ≤ Ncol e s (t j - 1) :=
            Ncol_mono e s (by omega)
          have h2 := Ncol_succ e s (t j - 1)
          rw [show t j - 1 + 1 = t j by omega, hcol, hN j (by omega)] at h2
          omega
        rcases htj.lt_or_eq with hlt | heq
        · have := cv_lt_of_blk (e := e) h0 (r := cs j) (s := some c) (by rw [hblk j (by omega)]; exact hlt)
          simpa [cv] using this.le
        · have := (hS j (by omega)).hminc (some c) (by rw [hblk j (by omega)]; exact heq.symm)
          simpa [cv] using this.1
      have hcard := Finset.card_le_card hsub
      simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
      unfold poleOrd
      have : ((Finset.Icc 1 q).filter fun i => cv (cs i) ≤ p) = (Finset.Icc 1 q).filter
          fun i => (fun i => cv (cs i)) i ≤ p := rfl
      exact_mod_cast hcard
    · rw [coeff_unitU_notMem hL (by omega) hpC]
      refine (Regular.poleLE ?_).mono (by positivity)
      by_cases hp0 : p = 0
      · simp only [hp0, if_true, map_one]; exact ⟨1, map_one _⟩
      · simp only [hp0, if_false, map_zero]; exact ⟨0, map_zero _⟩
  · intro i hi hxm
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      have h := (h00 0 (Nat.zero_le _) rfl).2
      simp only [h, cv]
      have hc0 : coeff 0 (unitU m L jtSeries) = 1 := by
        have := constantCoeff_unitU L jtSeries (hL.row_eq_zero 0 h0)
        simpa using this
      rw [hc0, map_one]
      exact ⟨1, by simp, by simp⟩
    · obtain ⟨c, hc⟩ := hcsC i hi0 hi
      have := hLead i hi
      rw [hc] at this
      simp only [hc, cv]
      exact this
  · intro i h1 h2
    obtain ⟨c, hc, -, hcol, hmin⟩ := hopen i h1 h2
    exact ⟨c, by simp [hc, cv], colEps_eq_one_iff hcol, hmin⟩
  · intro c hass hmin
    set k := compIdx e c with hk
    have hcol : colEps e s k = 1 := by unfold colEps; simp [hass]
    set j := Ncol e s (k + 1) with hj
    have hjpos : 1 ≤ j := by
      rw [hj, Ncol_succ]; omega
    have hjq : j ≤ q := Ncol_mono e s (by have := compIdx_le_card e c; omega)
    obtain ⟨c', hc', ht', hcol', hmin'⟩ := hopen j hjpos hjq
    have htj : t j = k + 1 := by
      have hNj := hN j hjq
      obtain ⟨ht1, hcolj, -⟩ := h11 j hjq hjpos
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsplit := Finset.sum_range_add_sum_Ico (fun k => colEps e s k) (show t j ≤ k by omega)
        have hmem : k ∈ Finset.Ico (t j) (k + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle : colEps e s k ≤ ∑ k' ∈ Finset.Ico (t j) (k + 1), colEps e s k' :=
          Finset.single_le_sum (f := fun k => colEps e s k) (fun _ _ => Nat.zero_le _) hmem
        have hsplit2 := Finset.sum_range_add_sum_Ico (fun k => colEps e s k) (show t j ≤ k + 1 by omega)
        unfold Ncol at hNj hj
        omega
      · have hsplit := Finset.sum_range_add_sum_Ico (fun k => colEps e s k) (show k + 1 ≤ t j by omega)
        have hmem : t j - 1 ∈ Finset.Ico (k + 1) (t j) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        have hle : colEps e s (t j - 1) ≤ ∑ k' ∈ Finset.Ico (k + 1) (t j), colEps e s k' :=
          Finset.single_le_sum (f := fun k => colEps e s k) (fun _ _ => Nat.zero_le _) hmem
        unfold Ncol at hNj hj
        omega
    have hcc : c' = c := by
      have h1 := hmin' c (by omega)
      have h2 := hmin c' (by omega)
      exact le_antisymm h1 h2
    refine ⟨j, hjpos, hjq, ?_⟩
    simp [hc', cv, hcc]

end Chain

end SkewRestorationClock.Ribbon
