/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedReturnLive
import SkewRestorationBash.Exit.MixedPairBandGradient
import SkewRestorationBash.Exit.MixedLinkFlags
import SkewRestorationBash.Exit.MixedCapCuts

/-!
# The first-row connection difference of the all-live mate is the cap log-gradient

For the all-live mixed (c) mate, the first-row difference of the bands of the two readings at the
pin `1` is the logarithmic gradient of the ratio of the determinants of the two actual mate caps
(`mixed_all_live_gradient_link`).  The heads at the pins `1` and `M - 1` are boards `Z₁`, `Z₂` in
the cap gauges (`mixed_c_cap_move_tied_live`), their flags are reflected, and each actual cap is
included in its head: the deleting cap omits column zero and one row of the live head, the keeping
cap has all its rows and one column in place of column zero (`mixed_caps_included`).  The premises
are the stationarity of the turned band and the upper agreement of the first two forward bands, the
two band statements `MixedAllLiveBands` supplies.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)


/-- **The first-row connection difference of a mate with a live pin and its live mirror is the cap
log-gradient.**  At the live pin `j` whose mirror `M - j` is live, the first-row difference of the
bands of the two readings is the logarithmic gradient of the ratio of the determinants of the actual
caps `ofCut H` and `ofCut (rotate H)`.  The premises are the stationarity of the turned band between
the two pins and the upper agreement of each band with its cap band off row zero. -/
theorem mixed_live_gradient_link {χ : Chart} {H : Diagram} {N : ℕ} {j : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    (hbit₁ : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbit₂ : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (hj : 0 < j) (hjM : j < span χ.D)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - j))
    (hup₁ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0)
    (hup₂ : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - j) -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 0) i k = 0)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (q : Fin (χ.ω.width + 1)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j) 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
  classical
  obtain ⟨g₁, g₂, Z₁, Z₂, C₁, C₂, hb1, hb2, hc1, hc2, wZ1, wZ2, wC1, wC2, hcr₁, hcr₂, hrefl,
      himp⟩ :=
    mixed_c_cap_move_tied_live hχ hW hc hI hph hF hNF hFTop hH hs hNH (j := j) hbit₁ hbit₂ hj hjM
      hstat
  obtain ⟨X, Y, L, I', R, C, hsq, hx, hy, hb, hc0, hdel, hkeep, hZh, hLh, hRh, hweight, ties⟩ :=
    himp (fun i k hik hi => by
      rw [← hb1, ← hc1]
      exact sub_eq_zero.mp (hup₁ i k hi hik))
      (fun i k hik hi => by
        rw [← hb2, ← hc2]
        exact sub_eq_zero.mp (hup₂ i k hi hik))
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hsource : t < s := hωn.phases_lt (Or.inl hc) hph
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hMp : 0 < span χ.D * χ.ω.period.toNat := Nat.mul_pos (by omega) (by omega)
  have hwN : χ.ω.width < N + 1 := by omega
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hHc := isConnectedSkew_rotate hH
  obtain ⟨t', s', ht'X, hs'X, hL, hI, ht'0, hts', hs'w, hdst, -, -, -, hCcase, hMark, -⟩ :=
    mixed_mark_flags_of_cap_moves (w := (χ.ω.width : ℤ)) (t := t) (s := s) (by positivity)
      hsource hsq hx hy hb hc0 hdel hkeep hZh hLh hRh hweight
  have hsrc : ∀ t₀ s₀ : ℤ, t₀ ∈ X → L = X.erase t₀ → s₀ - t₀ = s - t → t₀ = t' ∧ s₀ = s' := by
    intro t₀ s₀ ht₀ hLt hd
    have hteq : t₀ = t' := by
      by_contra hne
      have : t' ∈ L := by
        rw [hLt]; exact Finset.mem_erase.mpr ⟨fun h => hne h.symm, ht'X⟩
      rw [hL] at this
      exact (Finset.notMem_erase t' X) this
    exact ⟨hteq, by omega⟩
  -- the reflection of the heads, on the seats
  have hrow : ∀ i, i ∈ Z₂.rows ↔ i.rev ∈ Z₁.cols := by
    intro i
    have h1 := fin_mem_img (S := Z₂.rows) (i := i)
    have h2 := fin_mem_img (S := Z₁.cols) (i := i.rev)
    rw [← h1, ← h2, hrefl.1, mem_mixedReflectFlags, fin_rev_val]
  have hcol : ∀ i, i ∈ Z₂.cols ↔ i.rev ∈ Z₁.rows := by
    intro i
    have h1 := fin_mem_img (S := Z₂.cols) (i := i)
    have h2 := fin_mem_img (S := Z₁.rows) (i := i.rev)
    rw [← h1, ← h2, hrefl.2, mem_mixedReflectFlags, fin_rev_val]
  have hZ1r : Z₁.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      mixedReflectFlags (χ.ω.width : ℤ) (Z₂.cols.image fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
    rw [hrefl.2, mixedReflectFlags_involutive]
  have hZ1c : Z₁.cols.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
      mixedReflectFlags (χ.ω.width : ℤ) (Z₂.rows.image fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
    rw [hrefl.1, mixedReflectFlags_involutive]
  have hne0 : ∀ i : Fin (χ.ω.width + 1), i ≠ 0 → (i.val : ℤ) ≠ 0 := fun i hi h => by
    have h' : i.val = 0 := by exact_mod_cast h
    exact hi (Fin.ext (by simpa using h'))
  have h0₁ : (0 : Fin (χ.ω.width + 1)) ∉ C₁.cols := fun h => by
    have := ((wC1 0).2.mp h).1; simp at this
  have h0₂ : (0 : Fin (χ.ω.width + 1)) ∉ C₂.cols := fun h => by
    have := ((wC2 0).2.mp h).1; simp at this
  -- each actual cap is included in its head
  have hmain : C₁.rows ⊆ Z₁.rows ∧ (∀ i ∈ Z₁.cols, i ≠ 0 → i ∈ C₁.cols) ∧
      C₂.rows ⊆ Z₂.rows ∧ (∀ i ∈ Z₂.cols, i ≠ 0 → i ∈ C₂.cols) := by
    rcases ties with ⟨t₀, s₀, ht₀, hs₀, hLt₀, hd₀', hU₀, hY, hLt, hIt, hRt, hCt⟩ |
      ⟨t₀, s₀, ht₀, hs₀, hLt₀, hd₀', hU₀, hY, hLt, hIt, hRt, hCt⟩
    · obtain ⟨hteq, hseq⟩ := hsrc t₀ s₀ ht₀ hLt₀ hd₀'
      rw [hseq] at hU₀
      rw [hseq, hteq] at *
      obtain ⟨h1, h2, h3, h4⟩ := mixed_caps_included hdel hkeep hLt₀ hU₀ hCcase
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply fin_sub_of_img
        rw [← hLt]; exact h1
      · intro i hi hne
        have hY' : (i.val : ℤ) ∈ Y := by rw [hY]; exact fin_mem_img.mpr hi
        have := h2 _ hY' (hne0 i hne)
        rw [hIt] at this
        exact fin_mem_img.mp this
      · apply fin_sub_of_img
        have e : C₂.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
            Z₂.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
          rw [← hRt, h3, hY, hrefl.1]
        exact Finset.subset_of_eq e
      · intro i hi hne
        have hr : (i.val : ℤ) ∈ mixedReflectFlags (χ.ω.width : ℤ)
            (Z₁.rows.image fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
          rw [← hrefl.2]; exact fin_mem_img.mpr hi
        have := h4 _ hr (hne0 i hne)
        rw [hCt] at this
        exact fin_mem_img.mp this
    · obtain ⟨hteq, hseq⟩ := hsrc t₀ s₀ ht₀ hLt₀ hd₀'
      rw [hseq] at hU₀
      rw [hseq, hteq] at *
      obtain ⟨h1, h2, h3, h4⟩ := mixed_caps_included hdel hkeep hLt₀ hU₀ hCcase
      refine ⟨?_, ?_, ?_, ?_⟩
      · apply fin_sub_of_img
        have e : C₁.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) =
            Z₁.rows.image (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
          rw [← hRt, h3, hY, hZ1r]
        exact Finset.subset_of_eq e
      · intro i hi hne
        have hr : (i.val : ℤ) ∈ mixedReflectFlags (χ.ω.width : ℤ)
            (Z₂.rows.image fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) := by
          rw [← hZ1c]; exact fin_mem_img.mpr hi
        have := h4 _ hr (hne0 i hne)
        rw [hCt] at this
        exact fin_mem_img.mp this
      · apply fin_sub_of_img
        rw [← hLt]; exact h1
      · intro i hi hne
        have hY' : (i.val : ℤ) ∈ Y := by rw [hY]; exact fin_mem_img.mpr hi
        have := h2 _ hY' (hne0 i hne)
        rw [hIt] at this
        exact fin_mem_img.mp this
  have hgr := mixed_pair_band_gradient g₁ g₂ Z₁ Z₂ C₁ C₂ hcr₁ hcr₂ h0₁ h0₂ hrow hcol hmain.1
    hmain.2.1 hmain.2.2.1 hmain.2.2.2 q
  have eR₁ : C₁.rows = (OneTailActualCap.ofCut H χ.ω.width hd₀).rows := by
    ext x; rw [(wC1 x).1, (cap_flags_of_words hH hHT hwN hd₀ x).1]
  have eC₁ : C₁.cols = (OneTailActualCap.ofCut H χ.ω.width hd₀).cols := by
    ext x; rw [(wC1 x).2, (cap_flags_of_words hH hHT hwN hd₀ x).2]
  have eR₂ : C₂.rows = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).rows := by
    ext x; rw [(wC2 x).1, (cap_flags_of_words hHc hHrT hwN hd₁ x).1]
  have eC₂ : C₂.cols = (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).cols := by
    ext x; rw [(wC2 x).2, (cap_flags_of_words hHc hHrT hwN hd₁ x).2]
  have hcap : capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q =
      biasLogGradient (ordinaryPhysicalBiasEval.comp (biasFixUnit χ.ω.width))
        C₁.toBias.coherentDet C₂.toBias.coherentDet q := by
    exact capLogGradient_eq_of_flags _ _ C₁ C₂ eR₁.symm eC₁.symm eR₂.symm eC₂.symm q
  rw [hcap, ← hgr, Matrix.sub_apply, hb1, hstat, hb2]


/-- **The first-row connection difference of the all-live mate is the cap log-gradient.**  The pin
`1` of `mixed_live_gradient_link`, with the upper agreement of the turned band from the pair rows. -/
theorem mixed_all_live_gradient_link {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hupper : ∀ i k : Fin (χ.ω.width + 1), i ≠ 0 → i ≤ k →
      (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) i k = 0)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
    (q : Fin (χ.ω.width + 1)) :
    (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) 0 q =
      capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard q := by
  have hP := mixed_c_pair_rows_live hχ hW hc hI hph hF hNF hH hs hNH
    (hAL (span χ.D - 1) (by omega) (by omega)) (by omega)
  exact mixed_live_gradient_link (j := 1) hχ hW hc hI hph hF hNF hFTop hH hs hNH
    (hAL 1 (by omega) (by omega)) (hAL (span χ.D - 1) (by omega) (by omega)) one_pos
    (by omega) hstat hupper
    (fun i k hi hik => by
      rw [← hstat]
      have h1 := hP i k hi
      have h2 := hupper i k hi hik
      rw [h2, zero_add] at h1
      exact h1) hd₀ hd₁ q

end SkewRestorationBash
