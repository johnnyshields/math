/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedPrivateExclusion
import SkewRestorationBash.Exit.MixedMarkedReturnFinal
import SkewRestorationBash.Exit.RibbonMixedCovered

/-!
# The exclusion of the private gradient on the covered mixed charts

The owner chain of the mixed (c) mate (the owner package, the exact counts from the cap-head
relation and the start lists, the corner regularity and the connection data at the outer sites)
feeds `private_excluded_of_owner`, once for the forward owner and once for the turned owner.
`mixed_private_excluded_covered` is the exclusion for every chart of the covered shape.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 6400000 in
-- The owner chain is rebuilt as in the marked-gradient statement.
/-- **The exclusion of the private gradient of the mixed (c) mate, forward owner.** -/
theorem mixed_private_excluded_forward {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 2 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH) := by
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime hF hNF hcut hcf
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec hχ hW hc hI hph ht0 hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr hcf hct
    hlt U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  have hstat := mixed_mate_stationary_above_offset hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - cf.val := by omega
  rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - cf.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - cf.val), h1⟩ : Fin (N + 1)) = ⟨cf.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, h1, -, hmin, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := mixed_pivot_row0_above_sites hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  obtain ⟨hzero, hnz, hsite⟩ := mixed_marked_connection_data_J hχ hW hI hF hNF hH hs hNH hM3 hsrc
    hd0 hdw U hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0
    (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2) (span χ.D - 1) (by omega) le_rfl
  have hexact := mixed_hexact_of_lists_forward hχ hW hI hF hNF hH hs hNH hcut hcutr hcf
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_forward hχ hW hI hph hF hNF hcut hcf U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_forward hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  have hab := mixed_occ_gap_of_owner hχ hW hI hH hs hNF hNH (d := χ.ω.width - cf.val)
    (by omega) (by omega) U σ h1 hmin
  have hcorner := mixed_corner_regular_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have h2p : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hfit : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
  refine private_excluded_of_owner hχ hW hI hF hNF hH hs hNH
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH) hs
    (d := χ.ω.width - cf.val) (by omega) (by omega) U hU hspanU' cU σ
    (hexact U hU hcN hwN hspanU hprime σ hab) ?_ hsite hzero hnz
  intro P hP cS hne
  obtain ⟨z, hz⟩ := hcorner P hP cS hne
  refine ⟨z, ?_⟩
  rw [hz, conn_eq_window hH hNH false hfit (by omega), conn_eq_window hH hNH true hfit (by omega)]
  simp only [Matrix.sub_apply]

set_option maxHeartbeats 6400000 in
-- The owner chain is rebuilt as in the marked-gradient statement.
/-- **The exclusion of the private gradient of the mixed (c) mate, turned owner.** -/
theorem mixed_private_excluded_turned {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM3 : 2 ≤ span χ.D)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val) :
    BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH) := by
  classical
  have hct1 := ct.isLt
  have hct0 := hct.pos
  have hctw := hct.lt
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hcutr hct
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_turned hχ hW hc hI hph ht0
    hF
    hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hct
    hlt U hU hcN hwN hspanU hprime
  obtain ⟨-, hYint, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  obtain ⟨hXint, -, -⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  have hstat := mixed_mate_stationary_above_offset hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst
  have hmax : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) = χ.ω.width - ct.val := by omega
  rw [hmax] at hstat
  have hor := mixed_occupancy_oriented hχ hW hI hF hNF hFTop hH hs hNH hHTop (χ.ω.width - ct.val)
    (by omega) (by omega) (fun j hj a b hab => hstat j hj a b hab) hXint hYint r y hrS hyS hr0 hy0
    hrs hys U hU hspec (fun h1 h2 => by
      have e : (⟨χ.ω.width - (χ.ω.width - ct.val), h1⟩ : Fin (N + 1)) = ⟨ct.val, hcN⟩ :=
        Fin.ext (by simp only; omega)
      rw [e]; exact hsum)
  obtain ⟨σ, h1, -, hmin, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := mixed_pivot_row0_above_sites hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  obtain ⟨hzero, hnz, hsite⟩ := mixed_marked_connection_data_J hχ hW hI hF hNF hH hs hNH hM3 hsrc
    hd0 hdw U hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0
    (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2) (span χ.D - 1) (by omega) le_rfl
  have hexact := mixed_hexact_of_lists_turned hχ hW hI hF hNF hH hs hNH hcut hcutr hct
    (fun U hU hcN hwN hspanU hprime =>
      mixed_lists_of_cap_head_turned hχ hW hI hph hF hNF hcutr hct U hU hcN hwN hspanU hprime
        (fun {a} h1 h2 =>
          mixed_cap_head_starts_turned hχ hW hc hI hph ht0 hF hNF hFTop hAE hcut hcutr hcf hct htf
            hst hlt U hU hcN hwN hspanU hprime h1 h2))
  have hab := mixed_occ_gap_of_owner hχ hW hI hH hs hNF hNH (d := χ.ω.width - ct.val)
    (by omega) (by omega) U σ h1 hmin
  have hcorner := mixed_corner_regular_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have h2p : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat := Nat.mul_le_mul_right _ hM
  have hfit : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
  refine private_excluded_of_owner hχ hW hI hF hNF hH hs hNH
    (balanced_grid_data_of_mixed_chart hχ hW hc hI hph hH hs hNF hNH) hs
    (d := χ.ω.width - ct.val) (by omega) (by omega) U hU hspanU' cU σ
    (hexact U hU hcN hwN hspanU hprime σ hab) ?_ hsite hzero hnz
  intro P hP cS hne
  obtain ⟨z, hz⟩ := hcorner P hP cS hne
  refine ⟨z, ?_⟩
  rw [hz, conn_eq_window hH hNH false hfit (by omega), conn_eq_window hH hNH true hfit (by omega)]
  simp only [Matrix.sub_apply]

/-- **The exclusion of the private gradient on every chart of the covered shape**, with three or
more grids or with two. -/
theorem mixed_private_excluded_covered :
    ∀ (F H : Diagram) (χ : Chart), χ.IsSourceMinimal F → IsConnectedSkew H →
      cellSchur F = cellSchur H → SkewRibbonPeriod.interior χ.D = ∅ → RibbonMixedCase χ →
      MixedCoveredC χ →
      ∀ {N : ℕ} (hH : IsConnectedSkew H) (hNH : span H = N + 1),
        BalancedGradientExcluded χ.ω χ.D H hH hNH (privateAvgGradient χ H hH hNH) := by
  classical
  intro F H χ hχ hH0 hs hI hmix hshape N hH hNH
  have hshape' : χ.ω.case = .c ∧ 2 ≤ span χ.D ∧
      (∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D (j : ℤ) = false) ∧
      MixedCoveredReaders χ := by
    rcases hshape with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · exact ⟨a, by omega, c, d⟩
    · exact ⟨a, by omega, c, d⟩
  obtain ⟨hc, hM3, hAE, hsh⟩ := hshape'
  have hωn : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hmix.1⟩
  obtain ⟨s, t, hph⟩ := hωn.exists_phases
  obtain ⟨ht0, hcut, hcutr, cf, ct, hcf, hct, htf, hst, hne⟩ := hsh hph
  obtain ⟨v, hv⟩ := hχ.2.1
  have hv' : F = translate v (χ.ω.compose χ.D) := hv
  have hχ₀ : χ.IsSourceMinimal (χ.ω.compose χ.D) :=
    isSourceMinimal_of_translate (v := v) (by rwa [← hv'])
  have hF₀ : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ₀
  have hEq₀ : cellSchur (χ.ω.compose χ.D) = cellSchur H := by
    have h := hs
    rw [hv', cellSchur_translate] at h
    exact h
  have hNF : span (χ.ω.compose χ.D) = N + 1 := (span_eq_of_cellSchur_eq hF₀ hH hEq₀).trans hNH
  have hFTop := cells_top_of_span hF₀ hNF
  have hHTop := cells_top_of_span hH hNH
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact mixed_private_excluded_forward hχ₀ hmix.1 hc hI hph ht0 hF₀ hNF hFTop hH hEq₀ hNH hHTop
      hAE hM3 hcut hcutr hcf hct htf hst hlt
  · exact mixed_private_excluded_turned hχ₀ hmix.1 hc hI hph ht0 hF₀ hNF hFTop hH hEq₀ hNH hHTop
      hAE hM3 hcut hcutr hcf hct htf hst hlt

end SkewRestorationBash
