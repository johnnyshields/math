/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AsymMateProduct
import SkewRestorationBash.OrdinaryOneTailCapFlags

/-!
# The two omitted slots separate, over the actual one-tail caps

The least outputs of the two actual mate cap slopes are read from the height of the common board,
their product vanishes through `w` by the polynomial cap product of the original whole, and the
omitted slots separate at a genuine pin.
-/

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

section Slopes

variable {n : ℕ}

/-- The least outputs of two slopes give the separation of the slots. -/
theorem e11_of_slopes (U : BetaDiagram (n + 1)) (hU : U.Connected) {w s' t' k0 kmax : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hsw : s' < w) (ht0 : 0 < t') (htw : t' < w)
    (hmax : IsGreatest {k : ℕ | k < s' ∧ heightU U k = 1} kmax)
    (hmin : IsLeast {k : ℕ | t' ≤ k ∧ heightU U k = 1} k0)
    {dl dh : Polynomial (markedCapLowerField w)}
    (hl : (∀ m : ℕ, m ≤ kmax → dl.coeff m = 0) ∧ dl.coeff (kmax + 1) ≠ 0)
    (hh : (∀ m : ℕ, m ≤ w - 1 - k0 → dh.coeff m = 0) ∧ dh.coeff (w - k0) ≠ 0)
    (hz : ∀ m ≤ w, (dl * dh).coeff m = 0) :
    t' ≤ k0 ∧ k0 < s' ∧ t' < s' ∧
      ∀ k, k < w → 0 ≤ heightU U k - (if t' ≤ k ∧ k < s' then 1 else 0) := by
  classical
  have hk0w : k0 < w := by
    by_contra h
    have h1 := hmin.1.2
    rw [heightU_eq, height_big U (by omega)] at h1
    omega
  have hpos : ∀ k, k < w → 1 ≤ heightU U k := fun k hk =>
    heightU_pos hU (by rw [← hw]; exact_mod_cast hk)
  have hord : w < (kmax + 1) + (w - 1 - k0 + 1) := by
    refine least_outputs_sum_gt (a := ((dl : Polynomial (markedCapLowerField w)) :
        PowerSeries (markedCapLowerField w)))
      (b := ((dh : Polynomial (markedCapLowerField w)) : PowerSeries (markedCapLowerField w)))
      (w := w) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      simpa using hl.1 k (by omega)
    · simpa using hl.2
    · intro k hk
      simpa using hh.1 k (by omega)
    · have : w - 1 - k0 + 1 = w - k0 := by omega
      rw [this]
      simpa using hh.2
    · intro k hk
      rw [← Polynomial.coe_mul, Polynomial.coeff_coe]
      exact hz k hk
  have hsum : (w : ℤ) < ((1 + kmax : ℕ) : ℤ) + ((w : ℤ) - (k0 : ℤ)) := by
    push_cast
    omega
  exact asym_slots_separate hmax hmin hsum hpos

/-- The last zero cut of the half-turn is the reflection of the first zero cut. -/
theorem e11_rotation_extremal (U : BetaDiagram (n + 1)) {w t' k0 : ℕ}
    (hw : (w : ℤ) = U.row 0 - U.col (Fin.last n)) (hU : U.Connected) (htw : t' < w)
    (hmin : IsLeast {k : ℕ | t' ≤ k ∧ heightU U k = 1} k0) :
    IsGreatest {k : ℕ | k < w - t' ∧ heightU U.rotation k = 1} (w - 1 - k0) := by
  have hk0w : k0 < w := by
    by_contra h
    have h1 := hmin.1.2
    rw [heightU_eq, height_big U (by omega)] at h1
    omega
  refine ⟨⟨by have := hmin.1.1; omega, ?_⟩, ?_⟩
  · rw [heightU_rotation U hw (by omega)]
    have : w - 1 - (w - 1 - k0) = k0 := by omega
    rw [this]
    exact hmin.1.2
  · intro k hk
    obtain ⟨hk1, hk2⟩ := hk
    rw [heightU_rotation U hw (by omega)] at hk2
    have := hmin.2 ⟨by omega, hk2⟩
    omega

end Slopes

section Chain

/-- **The two omitted slots separate at a genuine pin, over the actual one-tail data.**  The mate
`H` has the actual caps `Am` (forward) and `Ap` (turned); the closed flags of the common
occurrence `Ud` and its half-turn omit the rows `s0` and `s1` in them; the source `F` has the
original whole of the mate, the four first cuts, and a turned cap with no terminal row. -/
theorem e11_of_chain {F H Ud : Diagram} {w : ℕ} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hwhole : cellSchur F = cellSchur H) (hw₀ : 0 < w) (hwF : w < span F)
    (cFl : HasPhysicalSquareCutBefore F (w + 1)) (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cHl : HasPhysicalSquareCutBefore H (w + 1)) (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1))
    (hplus : ∀ i : MarkedCapSeat (rotate F) w, rowPos (nativeBeta (rotate F)) i.val ≠ w)
    (hUd : IsConnectedSkew Ud) (hUw : span Ud = w)
    (Am : OneTailActualCap H w) (Ap : OneTailActualCap (rotate H) w) (s0 s1 : Fin (w + 1))
    (hIm : (OneTailClosedFlags.ofSpan Ud hUd hUw).OmitsRow Am.physicalBoard s0)
    (hIp : (OneTailClosedFlags.ofSpan (rotate Ud) (isConnectedSkew_rotate hUd)
      (span_rotate.trans hUw)).OmitsRow Ap.physicalBoard s1)
    (hs0 : s0.val < w) (hs1 : 0 < s1.val) (hs1w : s1.val < w) {k0 kmax : ℕ}
    (hmax : IsGreatest {k : ℕ | k < s0.val ∧
      heightU (profileBetaDiagram (cellProfile Ud).2) k = 1} kmax)
    (hmin : IsLeast {k : ℕ | w - s1.val ≤ k ∧
      heightU (profileBetaDiagram (cellProfile Ud).2) k = 1} k0) :
    w - s1.val ≤ k0 ∧ k0 < s0.val ∧ w - s1.val < s0.val ∧
      ∀ k, k < w → 0 ≤ heightU (profileBetaDiagram (cellProfile Ud).2) k -
        (if w - s1.val ≤ k ∧ k < s0.val then 1 else 0) := by
  classical
  set U := profileBetaDiagram (cellProfile Ud).2 with hUdef
  have hU : U.Connected := profileBetaDiagram_connected _
  have hw : (w : ℤ) = U.row 0 - U.col (Fin.last _) := by
    have h1 : (span Ud : ℤ) = (cellProfile Ud).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hUd
    have h2 : U.col (Fin.last _) = 0 := Profile.zeta_last _
    rw [h2, sub_zero, ← hUw]
    exact h1
  have hwr : (w : ℤ) = U.rotation.row 0 - U.rotation.col (Fin.last _) := by
    rw [rotation_top_label]; exact hw
  -- the position sets of the rotated board
  have hrotX : Xpos (profileBetaDiagram (cellProfile (rotate Ud)).2) = Xpos U.rotation := by
    have h := congrArg (fun V : AnyProfile => Xpos (profileBetaDiagram V.2)) (cellProfile_rotate hUd)
    change Xpos (profileBetaDiagram (cellProfile (rotate Ud)).2) =
      Xpos (profileBetaDiagram (cellProfile Ud).2.rotate) at h
    rw [profileBetaDiagram_rotate] at h
    exact h
  have hrotY : Ypos (profileBetaDiagram (cellProfile (rotate Ud)).2) = Ypos U.rotation := by
    have h := congrArg (fun V : AnyProfile => Ypos (profileBetaDiagram V.2)) (cellProfile_rotate hUd)
    change Ypos (profileBetaDiagram (cellProfile (rotate Ud)).2) =
      Ypos (profileBetaDiagram (cellProfile Ud).2.rotate) at h
    rw [profileBetaDiagram_rotate] at h
    exact h
  have hs0X : (s0.val : ℤ) ∈ Xpos U := by
    have h := Finset.mem_image_of_mem (fun i : Fin (w + 1) => (i.val : ℤ)) hIm.1
    rw [(OneTailClosedFlags.ofSpan Ud hUd hUw).row_labels, ← Xpos_profile] at h
    exact h
  have hs1X : (s1.val : ℤ) ∈ Xpos U.rotation := by
    have h := Finset.mem_image_of_mem (fun i : Fin (w + 1) => (i.val : ℤ)) hIp.1
    rw [(OneTailClosedFlags.ofSpan (rotate Ud) (isConnectedSkew_rotate hUd)
      (span_rotate.trans hUw)).row_labels, ← Xpos_profile, hrotX] at h
    exact h
  obtain ⟨hRm, hCm⟩ := actual_cap_position_sets Am _ s0 hIm
  obtain ⟨hRp, hCp⟩ := actual_cap_position_sets Ap _ s1 hIp
  rw [hrotX] at hRp
  rw [hrotY] at hCp
  -- the terminal seats
  have hwm : (w : ℤ) ∈ (Xpos U).erase (s0.val : ℤ) := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    rw [hw]; exact top_mem_Xpos U
  have hwp : (w : ℤ) ∈ (Xpos U.rotation).erase (s1.val : ℤ) := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    rw [hwr]; exact top_mem_Xpos U.rotation
  obtain ⟨iw, hiw⟩ : ∃ i : MarkedCapSeat H w, rowPos (nativeBeta H) i.val = w := by
    rw [← hRm] at hwm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hwm
    exact ⟨i, by exact_mod_cast hi⟩
  obtain ⟨jw, hjw⟩ : ∃ i : MarkedCapSeat (rotate H) w, rowPos (nativeBeta (rotate H)) i.val = w := by
    rw [← hRp] at hwp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hwp
    exact ⟨i, by exact_mod_cast hi⟩
  have hmaxR := e11_rotation_extremal U hw hU (by omega : w - s1.val < w) hmin
  have hk0w : k0 < w := by
    by_contra h
    have h1 := hmin.1.2
    rw [heightU_eq, height_big U (by omega)] at h1
    omega
  have hl := e11_actual_cap_slope_order U hU hw hs0X hs0 hmax iw hiw hRm hCm
  have hh := e11_actual_cap_slope_order U.rotation hU.rotation (w := w) (s' := s1.val)
    (kmax := w - 1 - k0) hwr hs1X hs1w (by
      have : w - (w - s1.val) = s1.val := by omega
      rw [this] at hmaxR
      exact hmaxR) jw hjw hRp hCp
  have hz := mate_slope_product_zero hF hH hwhole hw₀ hwF cFl cFr cHl cHr hplus
  exact e11_of_slopes U hU hw hs0 (by omega : 0 < w - s1.val) (by omega : w - s1.val < w) hmax hmin
    hl (by
      have : w - 1 - k0 + 1 = w - k0 := by omega
      rw [this] at hh
      exact hh) hz

end Chain

end SkewRestorationBash
