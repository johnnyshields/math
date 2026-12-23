/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedReturnWords
import SkewRestorationBash.Exit.AllEastPinsEqual
import SkewRestorationBash.Exit.MixedMarkedStationary
import SkewRestorationBash.Exit.MixedUpperMoves

/-!
# The marked return of the mixed (c) mate

The cap moves recovered from the upper agreement (`mixed_c_cap_move_tied`, with the flag lists tied
to the head and cap boards) give the legal mark `(insert s' (X.erase t'), Y)` of the deleting
reading; the keeping reading is the case-(d) read, whose words at the initial window, the terminal
window and every internal window are those of `MixedDMarkedReturn`
(`mixed_gate_of_boards`, `mixed_d_return_of_flags`).  `mixed_marked_return_of_upper` is the data of
`MixedMarkedReturnGate` for a chart of the covered shape; `mixed_marked_return_forward_of_upper`
and `mixed_marked_return_turned_of_upper` derive its stationarity premises.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

/-- Membership of a natural position in the integer image of a flag list of a board. -/
theorem mixed_mem_cast_iff {w : ℕ} (S : Finset (Fin (w + 1))) (x : ℕ) (hx : x ≤ w) :
    (x : ℤ) ∈ S.image (fun i : Fin (w + 1) => (i.val : ℤ)) ↔
      (⟨x, by omega⟩ : Fin (w + 1)) ∈ S := by
  constructor
  · intro h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
    have : i = ⟨x, by omega⟩ := Fin.ext (by exact_mod_cast e)
    rwa [this] at hi
  · intro h
    exact Finset.mem_image.mpr ⟨_, h, rfl⟩

/-- The words of a diagram at a window, as membership in the image of the flags of a board. -/
theorem mixed_cast_window_words {w o : ℕ} {D : Diagram}
    (Z : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h : ∀ x : Fin (w + 1), (x ∈ Z.rows ↔ Xw D ((o + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Z.cols ↔ Yw D ((o + x.val : ℕ) : ℤ) = 1)) :
    ∀ x : ℕ, x ≤ w →
      (Xw D ((o + x : ℕ) : ℤ) = 1 ↔ (x : ℤ) ∈ Z.rows.image (fun i : Fin (w + 1) => (i.val : ℤ))) ∧
      (Yw D ((o + x : ℕ) : ℤ) = 1 ↔ (x : ℤ) ∈ Z.cols.image (fun i : Fin (w + 1) => (i.val : ℤ))) :=
  fun x hx => ⟨((h ⟨x, by omega⟩).1.symm).trans (mixed_mem_cast_iff _ x hx).symm,
    ((h ⟨x, by omega⟩).2.symm).trans (mixed_mem_cast_iff _ x hx).symm⟩

/-- The words of a diagram on the cap window, as membership in the image of the flags of a board. -/
theorem mixed_cast_cap_words {w : ℕ} {D : Diagram}
    (C : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (h : ∀ x : Fin (w + 1), (x ∈ C.rows ↔ 1 ≤ x.val ∧ Xw D (x.val : ℤ) = 1) ∧
      (x ∈ C.cols ↔ 1 ≤ x.val ∧ Yw D (x.val : ℤ) = 1)) :
    ∀ x : ℕ, 1 ≤ x → x ≤ w →
      (Xw D (x : ℤ) = 1 ↔ (x : ℤ) ∈ C.rows.image (fun i : Fin (w + 1) => (i.val : ℤ))) ∧
      (Yw D (x : ℤ) = 1 ↔ (x : ℤ) ∈ C.cols.image (fun i : Fin (w + 1) => (i.val : ℤ))) := by
  intro x h1 hx
  refine ⟨?_, ?_⟩
  · rw [mixed_mem_cast_iff _ x hx, (h ⟨x, by omega⟩).1]
    exact ⟨fun h' => ⟨h1, h'⟩, fun h' => h'.2⟩
  · rw [mixed_mem_cast_iff _ x hx, (h ⟨x, by omega⟩).2]
    exact ⟨fun h' => ⟨h1, h'⟩, fun h' => h'.2⟩

/-- **The marked return of the case-(d) read from its boards.**  `Z` is the head board of the
keeping read `R` at the pin `q`, `Cd` its cap board, `Cc` the cap board of its half-turn; the flag
lists of the three are tied to `(Xc, Yc)`, the deleting head, as in the cap-move recovery. -/
theorem mixed_gate_of_boards {R : Diagram} (hR : IsConnectedSkew R) {N M p w q : ℕ}
    (hT : (cellProfile R).2.xi 0 = ((N + 1 : ℕ) : ℤ)) (hN : N + 1 = M * p + w) (hwp : w < p)
    (cR : OrdinaryRibbonGridCuts R M p w) (hq : 0 < q) (hqM : q < M)
    (hstab : ∀ j : ℕ, 0 < j → j < M → ∀ x y : Fin (w + 1), x ≤ y →
      oneTailBand (⟨R, hT⟩ : NoTailRead N) p w j x y =
        oneTailBand (⟨R, hT⟩ : NoTailRead N) p w q x y)
    (Z Cd Cc : OrdinaryGapBoard (physicalRawMatrix (w + 1)))
    (hZ : ∀ x : Fin (w + 1), (x ∈ Z.rows ↔ Xw R ((q * p + x.val : ℕ) : ℤ) = 1) ∧
      (x ∈ Z.cols ↔ Yw R ((q * p + x.val : ℕ) : ℤ) = 1))
    (hCd : ∀ x : Fin (w + 1), (x ∈ Cd.rows ↔ 1 ≤ x.val ∧ Xw R (x.val : ℤ) = 1) ∧
      (x ∈ Cd.cols ↔ 1 ≤ x.val ∧ Yw R (x.val : ℤ) = 1))
    (hCc : ∀ x : Fin (w + 1), (x ∈ Cc.rows ↔ 1 ≤ x.val ∧ Xw (rotate R) (x.val : ℤ) = 1) ∧
      (x ∈ Cc.cols ↔ 1 ≤ x.val ∧ Yw (rotate R) (x.val : ℤ) = 1))
    {Xc Yc C : Finset ℤ} {t' s' : ℤ}
    (ht' : t' ∈ Xc) (hs' : s' ∉ Xc) (hts : t' < s') (hs'w : s' ≤ (w : ℤ)) (ht'0 : 0 ≤ t')
    (hMark : MixedMarkedFlagProfile (insert s' (Xc.erase t')) Yc w)
    (hcap : (s' = w ∧ C = mixedReflectFlags w Xc) ∨
      (s' < w ∧ (w : ℤ) ∈ Xc ∧ C = insert ((w : ℤ) - s') ((mixedReflectFlags w Xc).erase 0)))
    (eZr : Z.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = mixedReflectFlags w Yc)
    (eZc : Z.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = mixedReflectFlags w Xc)
    (eCdr : Cd.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = mixedReflectFlags w Yc)
    (eCdc : Cd.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = C)
    (eCcr : Cc.rows.image (fun i : Fin (w + 1) => (i.val : ℤ)) = Xc.erase t')
    (eCcc : Cc.cols.image (fun i : Fin (w + 1) => (i.val : ℤ)) = Yc.erase 0) :
    ∃ (s t : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t ∧ t < s ∧ s ≤ (w : ℤ) ∧ MixedMarkedFlagProfile X Y w ∧ s ∉ Y ∧ t ∈ Y ∧
      MixedDMarkedReturn R p w M s t X Y live := by
  have hspR : span R = M * p + w := by
    have := (SkewRibbonPeriod.span_eq_xi_zero hR)
    rw [hT] at this
    have h2 : span R = N + 1 := by exact_mod_cast this
    omega
  refine mixed_gate_of_flags hR hspR ht' hs' hts hs'w ht'0 hMark hcap ?_ ?_ ?_
  · intro j hj hjM x hx
    have heq := one_tail_pin_words_eq_of_upper hR hT hN hwp cR hj hjM hq hqM
      (fun x y hxy => hstab j hj hjM x y hxy) x hx
    have hw := mixed_cast_window_words Z hZ x hx
    rw [heq.1, heq.2, ← eZr, ← eZc]
    exact hw
  · intro x h1 hx
    have hw := mixed_cast_cap_words Cd hCd x h1 hx
    rw [eCdr, eCdc] at hw
    exact hw
  · intro x h1 hx
    have hw := mixed_cast_cap_words Cc hCc x h1 hx
    rw [eCcr, eCcc] at hw
    exact hw

set_option maxHeartbeats 3200000 in
-- The recovered flag lists, the mark and both branches are assembled in one proof.
/-- **The marked return of the mixed (c) mate from the upper agreement, the marked stationarity and
the pin stationarity.**  The cap operations recovered from `hupper` (tied to the head and cap
boards of the two readings), the legal mark they give, and the words of the keeping reading are
the data of `MixedMarkedReturnGate` for this chart: the keeping reading is the case-(d) read,
`rotate H` when the deleting head is the forward one and `H` otherwise. -/
theorem mixed_marked_return_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false)
    (hM2 : 2 ≤ span χ.D)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1 =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - 1))
    (hMarkAll : ∀ (σ : Bool) (j k : ℕ), 0 < j → j < span χ.D → 0 < k → k < span χ.D →
      ∀ x y : Fin (χ.ω.width + 1), x ≤ y →
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width j x y =
          oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width k x y)
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) :
    ∃ (turn : Bool) (s' t' : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t' ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s' ∉ Y ∧ t' ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s' t' X Y live := by
  classical
  obtain ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2, hc1, hc2, wZ1, wZ2, wC1, wC2, hrefl, himp⟩ :=
    mixed_c_cap_move_tied hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE (by omega) hstat
  have hP := mixed_c_pair_rows hχ hW hc hI hph hF hNF hH hs hNH hAE (by omega)
  obtain ⟨X, Y, L, I', R, C, hsq, hx, hy, hb, hc0, hdel, hkeep, hZh, hLh, hRh, hweight, ties⟩ :=
    himp (fun i k hik hi => by
      rw [← hb1, ← hc1]
      exact sub_eq_zero.mp (hupper i k hi hik))
      (fun i k hik hi => by
        rw [← hb2, ← hc2, ← hstat]
        have h1 := hP i k hi
        have h2 := hupper i k hi hik
        rw [h2, zero_add] at h1
        exact sub_eq_zero.mp h1)
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hsource : t < s := hωn.phases_lt (Or.inl hc) hph
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hHc := isConnectedSkew_rotate hH
  obtain ⟨t', s', ht'X, hs'X, hL, hI, ht'0, hts', hs'w, -, -, -, -, hCcase, hMark, -⟩ :=
    mixed_mark_flags_of_cap_moves (w := (χ.ω.width : ℤ)) (t := t) (s := s) (by positivity)
      hsource hsq hx hy hb hc0 hdel hkeep hZh hLh hRh hweight
  have hrow := hkeep.rows_eq
  have e2 : rotate (rotate H) = H := SkewGluing.rotate_rotate
  rcases ties with ⟨hX, hY, hLt, hIt, hRt, hCt⟩ | ⟨hX, hY, hLt, hIt, hRt, hCt⟩
  · -- the forward head deletes: the case-(d) read is the half-turn
    obtain ⟨s'', t'', X', Y', live, h1, h2, h3, h4, h5, h6, h7⟩ := mixed_gate_of_boards hHc hHrT hN
      hwp cHr (q := span χ.D - 1) (by omega) (by omega)
      (fun j hj hjM x y hxy => hMarkAll true j (span χ.D - 1) hj hjM (by omega) (by omega) x y hxy)
      Z₂ C₂ C₁ (by simpa using wZ2) wC2 (by rw [e2]; exact wC1)
      (Xc := X) (Yc := Y) (C := C) (t' := t') (s' := s') ht'X hs'X hts' hs'w ht'0 hMark
      hCcase
      (by rw [hrefl.1, hY])
      (by rw [hrefl.2, hX])
      (by rw [← hRt, hrow])
      (by rw [← hCt])
      (by rw [← hLt, hL])
      (by rw [← hIt, hI])
    exact ⟨true, s'', t'', X', Y', live, h1, h2, h3, h4, h5, h6,
      by simpa [mixedCalibratedRead] using h7⟩
  · -- the half-turn deletes: the case-(d) read is `H`
    obtain ⟨s'', t'', X', Y', live, h1, h2, h3, h4, h5, h6, h7⟩ := mixed_gate_of_boards hH hHT hN
      hwp cH (q := 1) one_pos (by omega)
      (fun j hj hjM x y hxy => hMarkAll false j 1 hj hjM one_pos (by omega) x y hxy)
      Z₁ C₁ C₂ wZ1 wC1 wC2
      (Xc := X) (Yc := Y) (C := C) (t' := t') (s' := s') ht'X hs'X hts' hs'w ht'0 hMark
      hCcase
      (by rw [hY, hrefl.2, mixedReflectFlags_involutive])
      (by rw [hX, hrefl.1, mixedReflectFlags_involutive])
      (by rw [← hRt, hrow])
      (by rw [← hCt])
      (by rw [← hLt, hL])
      (by rw [← hIt, hI])
    exact ⟨false, s'', t'', X', Y', live, h1, h2, h3, h4, h5, h6,
      by simpa [mixedCalibratedRead] using h7⟩


set_option maxHeartbeats 3200000 in
-- The owner chain is rebuilt as in the cap-move statement.
/-- **The marked return of the mixed (c) mate, forward owner, from the upper agreement alone.**  The
interior stationarity is derived as in `mixed_c_cap_move_inputs_forward_of_upper`; the conclusion
is the data of `MixedMarkedReturnGate` for the chart (some reading, contacts, marked flags and
the words of that reading at every window). -/
theorem mixed_marked_return_forward_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val)
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) :
    ∃ (turn : Bool) (s' t' : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t' ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s' ∉ Y ∧ t' ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s' t' X Y live := by
  classical
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_forward hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    mixed_owner_package_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U σ hmin h1
    (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hexcl := mixed_marked_exclusion hχ hW hc hI hph hF hNF hH hs hNH hAE
    (d := χ.ω.width - cf.val) (by have := hcf.lt; omega) (by have := hcf.pos; omega) U hU hspanU
    hint (mixed_corner_regular_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut
      hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime)
  obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_forward hχ hW hc hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hexcl
  obtain ⟨-, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE
    hM3 grad hBias hgz hex
  have hAll := mixed_c_marked_stationary_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE grad
    hBias hgz hex
  exact mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE (by omega) hstat
    hAll
    hupper

set_option maxHeartbeats 3200000 in
-- The owner chain is rebuilt as in the cap-move statement.
/-- **The marked return of the mixed (c) mate, turned owner, from the upper agreement alone.**  The
interior stationarity is derived as in `mixed_c_cap_move_inputs_turned_of_upper`; the conclusion
is the data of `MixedMarkedReturnGate` for the chart (some reading, contacts, marked flags and
the words of that reading at every window). -/
theorem mixed_marked_return_turned_of_upper {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 3 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val)
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0) :
    ∃ (turn : Bool) (s' t' : ℤ) (X Y : Finset ℤ) (live : ℤ → Bool),
      0 ≤ t' ∧ t' < s' ∧ s' ≤ (χ.ω.width : ℤ) ∧ MixedMarkedFlagProfile X Y χ.ω.width ∧
      s' ∉ Y ∧ t' ∈ Y ∧
      MixedDMarkedReturn (mixedCalibratedRead H turn) χ.ω.period.toNat χ.ω.width (span χ.D)
        s' t' X Y live := by
  classical
  have hc1 := ct.isLt
  have hc0 := hct.pos
  have hcw := hct.lt
  have hexact := mixed_hexact_of_lists_turned hχ hW hI hF hNF hH hs hNH hcut hcutr hct
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_turned hχ hW hI hph hF hNF hcutr hct U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_turned hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime, σ, h1, hmin, hpair, -⟩ :=
    mixed_owner_package_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt
  have hint := mixed_occupancy_interior_stationary_of_pair hχ hW hI hNF hH hs hNH
    (d := χ.ω.width - ct.val) (by omega) (by omega) U σ hmin h1
    (hexact U hU hcN hwN hspanU hprime σ) hpair
  have hexcl := mixed_marked_exclusion hχ hW hc hI hph hF hNF hH hs hNH hAE
    (d := χ.ω.width - ct.val) (by omega) (by omega) U hU hspanU hint
    (mixed_corner_regular_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr
      hcf hct htf hst hlt U hU hcN hwN hspanU hprime)
  obtain ⟨grad, hBias, hgz, hex⟩ := mixed_c_marked_gradient_of_excluded_turned hχ hW hc hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hM3 hcut hcutr hcf hct htf hst hlt hexcl
  obtain ⟨-, hstat⟩ := mixed_c_stationary_inputs_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE
    hM3 grad hBias hgz hex
  have hAll := mixed_c_marked_stationary_of_gradient hχ hW hc hI hph hF hNF hH hs hNH hAE grad
    hBias hgz hex
  exact mixed_marked_return_of_upper hχ hW hc hI hph hF hNF hFTop hH hs hNH hAE (by omega) hstat
    hAll
    hupper

end SkewRestorationBash
