/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastLegalityExtremal
import SkewRestorationBash.Exit.AllEastSlopeAlgebra
import SkewRestorationBash.Exit.AsymE11Chain
import SkewRestorationBash.Exit.TwoTailAllEastMate

/-!
# The product of the two mate cap slopes does not vanish through `w`

The two source cap slopes have least outputs \(c_- = k_{\max} + 1\) and \(c_+ = w - k_0\), read off
the extremal singletons of the mark, and \(c_- + c_+ \le w\).  The affine cap products of the source
and its mate agree through \(w\), so the quadratic coefficient, the product of the two slopes,
agrees too.  Hence the product of the two mate cap slopes does not vanish through \(w\).

The paper (`rs:spanning-zero`): "Thus \(c_-+c_+\le w\) and the coefficient of \(h_w^2\) in the full
original paired cap product through \(w\) is nonzero.  The same must hold for the mate's two
slopes."

Sorry-free.
-/

open Polynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCofactorIndependence (BetaDiagram)
open SkewCoframeRigidity.Coframe (rowPos colPos)
open SkewRibbonPeriod (betaX betaY)

local notation "nativeBeta" D => profileBetaDiagram (Sigma.snd (cellProfile D))

/-- **The affine cap products of the source and the mate agree through `w`, slope by slope.** -/
theorem mate_source_slope_product_eq {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H) {w : ℕ} (hw₀ : 0 < w)
    (hw : w < span F)
    (cFl : HasPhysicalSquareCutBefore F (w + 1))
    (cFr : HasPhysicalSquareCutBefore (rotate F) (w + 1))
    (cHl : HasPhysicalSquareCutBefore H (w + 1))
    (cHr : HasPhysicalSquareCutBefore (rotate H) (w + 1)) :
    ∀ n ≤ w, (directedMarkedCapSlope F w * directedMarkedCapSlope (rotate F) w).coeff n =
      (directedMarkedCapSlope H w * directedMarkedCapSlope (rotate H) w).coeff n := by
  have hspan := span_eq_of_cellSchur_eq hF hH hwhole
  have hwr : w < span (rotate F) := by rwa [span_rotate]
  have hwH : w < span H := by rwa [← hspan]
  have hwHr : w < span (rotate H) := by rwa [span_rotate]
  have hp := inclusive_affine_cap_product_of_cellSchur_eq hF hH hwhole hw₀ hw
    ((physical_square_cut_after_iff_word_height hF hw).mp cFl)
    ((physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hF) hwr).mp cFr)
    ((physical_square_cut_after_iff_word_height hH hwH).mp cHl)
    ((physical_square_cut_after_iff_word_height (isConnectedSkew_rotate hH) hwHr).mp cHr)
    0 (directed_marked_cap_affine F w 0) (directed_marked_cap_affine (rotate F) w 0)
    (directed_marked_cap_affine H w 0) (directed_marked_cap_affine (rotate H) w 0)
  intro n hn
  have h := congrArg (fun p : Polynomial (markedCapLowerField w) => p.coeff 2) (hp n hn)
  simp only [ordinary_raw_product_quadratic] at h
  exact h

set_option maxHeartbeats 3200000 in
-- The assembly runs through the exported cap and window data.
/-- **The product of the two mate cap slopes does not vanish through `w`.** -/
theorem tts_allEast_mate_product_ne_zero {H : Diagram} {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H) (hph : χ.ω.IsPhases s t)
    (hTT : TwoTailSectorSp χ.ω s t)
    (hNF : span (χ.ω.compose χ.D) = N + 1) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)) :
    ¬ ∀ n ≤ χ.ω.width,
      (directedMarkedCapSlope H χ.ω.width * directedMarkedCapSlope (rotate H) χ.ω.width).coeff n
        = 0 := by
  classical
  intro hz
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hp : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hZc, hZs, hZr, hZcol⟩ := spZ_spec χ.ω s t hTT.2.2
  have hZw : span (spZ χ.ω s t hTT.2.2) = χ.ω.width := hZs
  obtain ⟨hM, hw0, hpw, hSF, hSH, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := by rw [← hNF]; exact hSF
  have hMpos : 0 < span χ.D := by omega
  have hc₀ : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 hMpos
  have hc₁ : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cFr.2 0 hMpos
  have hwF : χ.ω.width < span (χ.ω.compose χ.D) := by
    rw [hNF]
    have := Nat.mul_le_mul_right χ.ω.period.toNat hM
    omega
  -- the product of the two mate slopes equals that of the two source slopes
  have hprod := mate_source_slope_product_eq hF hH hs hw0 hwF hc₀ hc₁ hd₀ hd₁
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hc₀
  let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hc₁
  obtain ⟨a, b₀, ha, hb, h₀, h₁, -, -⟩ := two_tail_source_cap_flags hω hHH hp hD hph hTT.2.1 hNF A B
  have hsw : s < χ.ω.widthZ := hTT.1
  have hs1 : 1 ≤ s := hph.1
  have htw : t < χ.ω.widthZ := hph.2.2.2.1
  have ht0 : 0 < t := hTT.2.1
  -- the extremal singletons
  have hContacts := ordinary_source_hh_live_contacts hω hD hHH hp hph
  have hsW : (a.val : ℤ) ∈ betaX χ.ω.W := by
    rw [ha, SkewRibbonPeriod.mem_betaX_iff_Xw hWc]
    exact ⟨hph.1, by change s ≤ (χ.ω.width : ℤ); exact hph.2.1, hContacts.1⟩
  have htW : ((χ.ω.width - b₀.val : ℕ) : ℤ) ∈ betaY χ.ω.W := by
    have : ((χ.ω.width - b₀.val : ℕ) : ℤ) = t := by
      have := b₀.isLt
      rw [Nat.cast_sub (by omega)]; omega
    rw [this, SkewRibbonPeriod.mem_betaY_iff_Yw hWc]
    exact ⟨hph.2.2.1, hph.2.2.2.1, hContacts.2⟩
  have hr' : ordinaryFullRows (spZ χ.ω s t hTT.2.2) =
      (ordinaryFullRows χ.ω.W).erase (a.val : ℤ) := by
    rw [ha]; exact hZr
  have hc' : ordinaryFullCols (spZ χ.ω s t hTT.2.2) =
      (ordinaryFullCols χ.ω.W).erase ((χ.ω.width - b₀.val : ℕ) : ℤ) := by
    have : ((χ.ω.width - b₀.val : ℕ) : ℤ) = t := by
      have := b₀.isLt
      rw [Nat.cast_sub (by omega)]; omega
    rw [this]; exact hZcol
  have has : 0 < a.val := by
    have : (a.val : ℤ) = s := ha
    omega
  have hasw : a.val < χ.ω.width := by
    have : (a.val : ℤ) = s := ha
    have : s < (χ.ω.width : ℤ) := hsw
    omega
  have hbw : b₀.val < χ.ω.width := by
    have : (b₀.val : ℤ) = (χ.ω.width : ℤ) - t := hb
    omega
  have hbpos : 0 < b₀.val := by
    have : (b₀.val : ℤ) = (χ.ω.width : ℤ) - t := hb
    have : t < (χ.ω.width : ℤ) := htw
    omega
  obtain ⟨kmax, k0, hmax, hmin, hlt⟩ := source_extremal_singletons hWc hZc rfl hZw hr' hc' hsW htW
    has hasw (by omega : χ.ω.width - b₀.val < χ.ω.width)
  -- the position sets
  set U := profileBetaDiagram (cellProfile χ.ω.W).2 with hUdef
  have hU : U.Connected := profileBetaDiagram_connected _
  have hw : (χ.ω.width : ℤ) = U.row 0 - U.col (Fin.last _) := by
    have h1 : (span χ.ω.W : ℤ) = (cellProfile χ.ω.W).2.xi 0 := SkewRibbonPeriod.span_eq_xi_zero hWc
    have h2 : U.col (Fin.last _) = 0 := Profile.zeta_last _
    rw [h2, sub_zero]
    exact h1
  have hwr : (χ.ω.width : ℤ) = U.rotation.row 0 - U.rotation.col (Fin.last _) := by
    rw [rotation_top_label]; exact hw
  have hrotX : Xpos (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) = Xpos U.rotation := by
    have h := congrArg (fun V : AnyProfile => Xpos (profileBetaDiagram V.2))
      (cellProfile_rotate hWc)
    change Xpos (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) =
      Xpos (profileBetaDiagram (cellProfile χ.ω.W).2.rotate) at h
    rw [profileBetaDiagram_rotate] at h
    exact h
  have hrotY : Ypos (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) = Ypos U.rotation := by
    have h := congrArg (fun V : AnyProfile => Ypos (profileBetaDiagram V.2))
      (cellProfile_rotate hWc)
    change Ypos (profileBetaDiagram (cellProfile (rotate χ.ω.W)).2) =
      Ypos (profileBetaDiagram (cellProfile χ.ω.W).2.rotate) at h
    rw [profileBetaDiagram_rotate] at h
    exact h
  have hs0X : (a.val : ℤ) ∈ Xpos U := by
    have h : (a.val : ℤ) ∈ betaX χ.ω.W := by
      rw [← (OneTailClosedFlags.ofSpan χ.ω.W hWc rfl).row_labels]
      exact Finset.mem_image_of_mem _ h₀.1
    rw [hUdef, Xpos_profile]
    exact h
  have hs1X : (b₀.val : ℤ) ∈ Xpos U.rotation := by
    have h : (b₀.val : ℤ) ∈ betaX (rotate χ.ω.W) := by
      rw [← (OneTailClosedFlags.ofSpan (rotate χ.ω.W) (isConnectedSkew_rotate hWc)
        span_rotate).row_labels]
      exact Finset.mem_image_of_mem _ h₁.1
    rw [← hrotX, Xpos_profile]
    exact h
  obtain ⟨hRm, hCm⟩ := actual_cap_position_sets A _ a h₀
  obtain ⟨hRp, hCp⟩ := actual_cap_position_sets B _ b₀ h₁
  rw [hrotX] at hRp
  rw [hrotY] at hCp
  have hwm : (χ.ω.width : ℤ) ∈ (Xpos U).erase (a.val : ℤ) := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    rw [hw]; exact top_mem_Xpos U
  have hwp : (χ.ω.width : ℤ) ∈ (Xpos U.rotation).erase (b₀.val : ℤ) := by
    refine Finset.mem_erase.mpr ⟨by omega, ?_⟩
    rw [hwr]; exact top_mem_Xpos U.rotation
  obtain ⟨iw, hiw⟩ : ∃ i : MarkedCapSeat (χ.ω.compose χ.D) χ.ω.width,
      rowPos (nativeBeta (χ.ω.compose χ.D)) i.val = χ.ω.width := by
    rw [← hRm] at hwm
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hwm
    exact ⟨i, by exact_mod_cast hi⟩
  obtain ⟨jw, hjw⟩ : ∃ i : MarkedCapSeat (rotate (χ.ω.compose χ.D)) χ.ω.width,
      rowPos (nativeBeta (rotate (χ.ω.compose χ.D))) i.val = χ.ω.width := by
    rw [← hRp] at hwp
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hwp
    exact ⟨i, by exact_mod_cast hi⟩
  have hbt : χ.ω.width - b₀.val = χ.ω.width - b₀.val := rfl
  have hmaxR := e11_rotation_extremal U hw hU (by omega : χ.ω.width - b₀.val < χ.ω.width) hmin
  have hk0w : k0 < χ.ω.width := by
    by_contra h
    have h1 := hmin.1.2
    rw [heightU_eq, height_big U (by omega)] at h1
    omega
  have hl := e11_actual_cap_slope_order U hU hw hs0X hasw hmax iw hiw hRm hCm
  have hh := e11_actual_cap_slope_order U.rotation hU.rotation (w := χ.ω.width) (s' := b₀.val)
    (kmax := χ.ω.width - 1 - k0) hwr hs1X hbw (by
      have : χ.ω.width - (χ.ω.width - b₀.val) = b₀.val := by omega
      rw [this] at hmaxR
      exact hmaxR) jw hjw hRp hCp
  -- the source product does not vanish
  have hsrc := slope_product_ne_zero_of_orders (K := markedCapLowerField χ.ω.width)
    (a := directedMarkedCapSlope (χ.ω.compose χ.D) χ.ω.width)
    (b := directedMarkedCapSlope (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (ca := kmax + 1) (cb := χ.ω.width - k0) (w := χ.ω.width)
    (fun m hm => hl.1 m (by omega)) hl.2
    (fun m hm => hh.1 m (by omega)) (by
      have : χ.ω.width - 1 - k0 + 1 = χ.ω.width - k0 := by omega
      rw [this] at hh
      exact hh.2) (by omega)
  exact hsrc fun n hn => (hprod n hn).trans (hz n hn)

end SkewRestorationBash
