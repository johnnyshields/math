/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMateHeadsTurnedLive

/-!
# The heads of the mixed (c) mate at a live reflected pair of pins

`mixed_c_mate_heads_live` is `mixed_c_mate_heads` for a pair of pins whose coarse bits are both live:
the forward band at pin \(j\) and the turned band at pin \(M-j\) are read by boards \(Z_1,Z_2\)
with reflected opposite flags, both of rank \(\#\beta^Y(W)\), and \(Z_1\) has the weight of the
mark itself, with no \(-s+t\) shift.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
/-- **The mate's head boards at a reflected pair of interior pins.**  The forward band at pin
\(j\) and the turned band at pin \(M-j\) are read by boards \(Z_1,Z_2\) in the cap gauges of
their wholes; the flags of \(Z_2\) are the reflected opposite flags of \(Z_1\); and, when the
turned band is the same at pins \(j\) and \(M-j\), both have rank \(r=\#\beta^Y(W)\) and \(Z_1\) has
the weight \(\mathrm{wt}(X,Y)-s+t\) of the source zero board. -/
theorem mixed_c_mate_heads_live {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1)
    {j : ℕ} (hj : 0 < j) (hjM : j < span χ.D)
    (hbit₁ : ordinarySourceLiveBit χ.D (j : ℤ) = true)
    (hbit₂ : ordinarySourceLiveBit χ.D ((span χ.D - j : ℕ) : ℤ) = true)
    (hstat : oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
        (span χ.D - j)) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j =
        normalizedInverse (capSeriesGauge χ.ω.width g₁) Z₁.physicalInverse ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width
          (span χ.D - j) =
        normalizedInverse (capSeriesGauge χ.ω.width g₂) Z₂.physicalInverse ∧
      (∀ hg : wholeCreationCoefficients (cellProfile H).2
          (oneTailOriginalRead H hH hNH false).top 0 = 1,
        capSeriesGauge χ.ω.width g₁ = toeplitzGaugeUnit (χ.ω.width + 1) hg) ∧
      (∀ hg : wholeCreationCoefficients (cellProfile (rotate H)).2
          (oneTailOriginalRead H hH hNH true).top 0 = 1,
        capSeriesGauge χ.ω.width g₂ = toeplitzGaugeUnit (χ.ω.width + 1) hg) ∧
      ((Z₂.rows.image fun i => (i.val : ℤ)) =
          mixedReflectFlags (χ.ω.width : ℤ) (Z₁.cols.image fun i => (i.val : ℤ)) ∧
        (Z₂.cols.image fun i => (i.val : ℤ)) =
          mixedReflectFlags (χ.ω.width : ℤ) (Z₁.rows.image fun i => (i.val : ℤ))) ∧
      Z₁.rows.card = (betaY χ.ω.W).card ∧ Z₂.rows.card = (betaY χ.ω.W).card ∧
      mixedFlagWeight (Z₁.rows.image fun i => (i.val : ℤ)) (Z₁.cols.image fun i => (i.val : ℤ)) =
        mixedFlagWeight (betaX χ.ω.W) (betaY χ.ω.W) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hFT : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  have hFrT : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hHT : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH false).top
  have hHrT : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hHc := isConnectedSkew_rotate hH
  have hFc := isConnectedSkew_rotate hF
  obtain ⟨gH, hgH, hgH'⟩ := gauge_series hHT hN hwp hM0
  obtain ⟨gHr, hgHr, hgHr'⟩ := gauge_series_rotate hH hHT hHrT hN hwp hM0
  obtain ⟨gF, -, hgF'⟩ := gauge_series hFT hN hwp hM0
  obtain ⟨gFr, -, hgFr'⟩ := gauge_series hFrT hN hwp hM0
  have hjM' : span χ.D - j < span χ.D := by omega
  have hj' : 0 < span χ.D - j := by omega
  obtain ⟨Z₁, hZ₁f, hZ₁⟩ := pin_board hH hHT hN hwp cH hj hjM gH hgH'
  obtain ⟨Z₂, hZ₂f, hZ₂⟩ := pin_board hHc hHrT hN hwp cHr hj' hjM' gHr hgHr'
  obtain ⟨T₁, hT₁f, hT₁⟩ := pin_board hF hFT hN hwp cF hj hjM gF hgF'
  obtain ⟨T₂, hT₂f, hT₂⟩ := pin_board hFc hFrT hN hwp cFr hj hjM gFr hgFr'
  have hfit : j * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show j + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hpair := cells_head_pair_sum hF hH hs hFT hFrT hHT hHrT (i := j)
    (p := χ.ω.period.toNat) (w := χ.ω.width) (by omega)
  rw [headWin_eq_band hHT hfit, headWin_eq_band hHrT hfit, headWin_eq_band hFT hfit,
    headWin_eq_band hFrT hfit] at hpair
  change oneTailBand (⟨H, hHT⟩ : NoTailRead N) _ _ j + oneTailBand (⟨rotate H, hHrT⟩ : NoTailRead N) _ _ j = _ at hpair
  have hstat' : oneTailBand (⟨rotate H, hHrT⟩ : NoTailRead N) χ.ω.period.toNat χ.ω.width j =
      oneTailBand (⟨rotate H, hHrT⟩ : NoTailRead N) χ.ω.period.toNat χ.ω.width
        (span χ.D - j) := hstat
  rw [hstat', hZ₁, hZ₂, hT₁, hT₂] at hpair
  have hWin := pin_boards_reflect hH hHT hHrT hN hwp cH cHr hj hjM gH gHr hgH hgHr Z₁ Z₂ hZ₁ hZ₂
  obtain ⟨hr, hcc⟩ := head_flags_reflect_int Z₁ Z₂ gH gHr hWin
  beta_reduce at hr hcc
  obtain ⟨hrank, -⟩ := board_pair_rank_weight_sum Z₁ Z₂ T₁ T₂ gH gHr gF gFr hpair
  -- the source zero boards
  obtain ⟨f1, f2⟩ := mixed_c_interior_flags_live hχ hW hc hI hph hj hjM hbit₁ T₁ hT₁f
  obtain ⟨f3, f4⟩ := mixed_c_interior_flags_turned_live hχ hW hc hI hph hF hj hjM hbit₂ T₂ hT₂f
  have hph1 := hph.1
  have hph2 : s ≤ (χ.ω.width : ℤ) := hph.2.1
  have hph4 : t < (χ.ω.width : ℤ) := hph.2.2.2.1
  have hph3 := hph.2.2.1
  obtain ⟨hXs, hXt⟩ := mixed_c_mark_contacts hω hc hph
  have hXm := fun x => mem_betaX_iff_Xw hWc x
  have hwz : (χ.ω.width : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hsX : s ∈ betaX χ.ω.W := (hXm s).mpr ⟨hph1, by omega, hXs⟩
  have htX : t ∉ betaX χ.ω.W := fun h => by have := ((hXm t).mp h).2.2; omega
  have hcardXY := card_betaX_eq_card_betaY χ.ω.W
  have hinj : Function.Injective (fun i : Fin (χ.ω.width + 1) => (i.val : ℤ)) :=
    fun a b h => Fin.ext (by exact_mod_cast (show (a.val : ℤ) = b.val from h))
  have hcr : ∀ S : Finset ℤ, (mixedReflectFlags (χ.ω.width : ℤ) S).card = S.card := fun S => by
    unfold mixedReflectFlags
    exact Finset.card_image_of_injective _ (fun a b h => by
      change (χ.ω.width : ℤ) - a = (χ.ω.width : ℤ) - b at h; omega)
  have hcc' : ∀ S : Finset (Fin (χ.ω.width + 1)),
      (S.image fun i => (i.val : ℤ)).card = S.card := fun S =>
    Finset.card_image_of_injective _ hinj
  have hT1r : T₁.rows.card = (betaY χ.ω.W).card := by
    rw [← hcc', f1, hcardXY]
  have hT2r : T₂.rows.card = (betaY χ.ω.W).card := by
    rw [← hcc', f3, hcr]
  have hZ2r : Z₂.rows.card = Z₁.rows.card := by
    rw [← hcc', hr, hcr, hcc', Z₁.card_rows_eq_card_cols.symm]
  have hZ1r : Z₁.rows.card = (betaY χ.ω.W).card := by omega
  have hweight := mixed_head_weight_of_pair (XW := betaX χ.ω.W) (YW := betaY χ.ω.W) (s := 0)
    (t := 0) Z₁ Z₂ T₁ T₂ gH gHr gF gFr hpair hWin
    (by rw [f1, f2]; simp)
    (by rw [f3, f4, mixedFlagWeight_reflect (by rw [hcardXY]) _]; simp)
  exact ⟨gH, gHr, Z₁, Z₂, hZ₁, hZ₂, hgH', hgHr', ⟨hr, hcc⟩, hZ1r, by omega, by simpa using hweight⟩

end SkewRestorationBash
