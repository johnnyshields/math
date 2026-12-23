/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedReturnC
import SkewRestorationBash.Exit.MixedTiedLive
import SkewRestorationBash.Exit.MixedPairRowsLive
import SkewRestorationBash.Exit.MixedReturnBoardsLive

/-!
# The marked return of the mixed (c) mate when every interior step is live

`mixed_marked_return_of_upper_live` is `mixed_marked_return_of_upper` for a source whose interior steps
are all live.  The heads of the mate carry the flags of the mark itself, the deleting head of the cap
moves is the candidate zero `insert t' (U.erase s')` of the live head `U`
(`mixed_c_cap_move_tied_live`), and every internal window of the case-(d) read is a live head
(`mixed_gate_of_boards_live` with `live = fun _ => true`).  The premises are those of
`mixed_marked_return_of_upper`: the upper agreement of the first two bands and the stationarity of
the interior bands.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 6400000 in
-- The live head boards, the caps and the candidate zero are assembled in one proof.
/-- **The marked return of the all-live mixed (c) mate from the upper agreement.** -/
theorem mixed_marked_return_of_upper_live {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hAL : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = true)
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
  obtain ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2, hc1, hc2, wZ1, wZ2, wC1, wC2, -, -, hrefl, himp⟩ :=
    mixed_c_cap_move_tied_live hχ hW hc hI hph hF hNF hFTop hH hs hNH (j := 1)
      (hAL 1 (by omega) (by omega)) (hAL (span χ.D - 1) (by omega) (by omega)) one_pos
      (by omega) hstat
  have hP := mixed_c_pair_rows_live hχ hW hc hI hph hF hNF hH hs hNH
    (hAL (span χ.D - 1) (by omega) (by omega)) (by omega)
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
  obtain ⟨t', s', ht'X, hs'X, hL, hI, ht'0, hts', hs'w, hdst, -, -, -, hCcase, hMark, -⟩ :=
    mixed_mark_flags_of_cap_moves (w := (χ.ω.width : ℤ)) (t := t) (s := s) (by positivity)
      hsource hsq hx hy hb hc0 hdel hkeep hZh hLh hRh hweight
  have hrow := hkeep.rows_eq
  have e2 : rotate (rotate H) = H := SkewGluing.rotate_rotate
  have hsrc : ∀ (U : Finset ℤ) (t₀ s₀ : ℤ), t₀ ∈ X → L = X.erase t₀ → s₀ - t₀ = s - t →
      insert s₀ (X.erase t₀) = U → insert s' (X.erase t') = U := by
    intro U t₀ s₀ ht₀ hLt hd hU
    have hteq : t₀ = t' := by
      by_contra hne
      have : t' ∈ L := by
        rw [hLt]; exact Finset.mem_erase.mpr ⟨fun h => hne h.symm, ht'X⟩
      rw [hL] at this
      exact (Finset.notMem_erase t' X) this
    have hseq : s₀ = s' := by omega
    rw [← hU, hteq, hseq]
  rcases ties with ⟨t₀, s₀, ht₀, hs₀, hLt₀, hd₀, hU₀, hY, hLt, hIt, hRt, hCt⟩ |
    ⟨t₀, s₀, ht₀, hs₀, hLt₀, hd₀, hU₀, hY, hLt, hIt, hRt, hCt⟩
  · -- the forward head deletes: the case-(d) read is the half-turn
    have hU := hsrc _ t₀ s₀ ht₀ hLt₀ hd₀ hU₀
    obtain ⟨s'', t'', X', Y', h1, h2, h3, h4, h5, h6, h7⟩ := mixed_gate_of_boards_live hHc
      (fun _ => true) hHrT hN hwp cHr C₂ C₁ wC2 (by rw [e2]; exact wC1)
      (Xc := X) (Yc := Y) (C := C) (t' := t') (s' := s') ht'X hs'X hts' hs'w ht'0 hMark
      hCcase
      (fun j hj hjM => ⟨span χ.D - 1, Z₂, by omega, by omega, rfl,
        fun x y hxy => hMarkAll true j (span χ.D - 1) hj hjM (by omega) (by omega) x y hxy,
        by simpa using wZ2, by rw [hrefl.1, hY], by simp only [↓reduceIte]; rw [hrefl.2, hU]⟩)
      (by rw [← hRt, hrow])
      (by rw [← hCt])
      (by rw [← hLt, hL])
      (by rw [← hIt, hI])
    exact ⟨true, s'', t'', X', Y', fun _ => true, h1, h2, h3, h4, h5, h6,
      by simpa [mixedCalibratedRead] using h7⟩
  · -- the half-turn deletes: the case-(d) read is `H`
    have hU := hsrc _ t₀ s₀ ht₀ hLt₀ hd₀ hU₀
    obtain ⟨s'', t'', X', Y', h1, h2, h3, h4, h5, h6, h7⟩ := mixed_gate_of_boards_live hH
      (fun _ => true) hHT hN hwp cH C₁ C₂ wC1 wC2
      (Xc := X) (Yc := Y) (C := C) (t' := t') (s' := s') ht'X hs'X hts' hs'w ht'0 hMark
      hCcase
      (fun j hj hjM => ⟨1, Z₁, one_pos, by omega, rfl,
        fun x y hxy => hMarkAll false j 1 hj hjM one_pos (by omega) x y hxy,
        wZ1, by rw [hY, hrefl.2, mixedReflectFlags_involutive],
        by simp only [↓reduceIte]; rw [hU, hrefl.1, mixedReflectFlags_involutive]⟩)
      (by rw [← hRt, hrow])
      (by rw [← hCt])
      (by rw [← hLt, hL])
      (by rw [← hIt, hI])
    exact ⟨false, s'', t'', X', Y', fun _ => true, h1, h2, h3, h4, h5, h6,
      by simpa [mixedCalibratedRead] using h7⟩

end SkewRestorationBash
