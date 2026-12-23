/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.AllEastMarkedGradientData
import SkewRestorationBash.Exit.MixedMarkedStationary
import SkewRestorationBash.Exit.MixedOrientedOfCaps
import SkewRestorationBash.Exit.MixedOrientedOfCapsTurned
import SkewRestorationBash.Exit.MixedPivots
import SkewRestorationBash.Exit.MixedMateStationary
import SkewRestorationBash.Exit.MixedCapBitSum
import SkewRestorationBash.Exit.MixedOwnerSpec

/-!
# The first-row connection of the mixed (c) mate at the owner offset, at every marked site

The residue computation of `all_east_marked_connection_data` does not use the all-east structure of
the entrance beyond four inputs, which `mixed_marked_connection_data` takes as premises: the source
windows are constant on the interior sites, the first rows of the interior marked windows vanish
above the offset, the pair of corner bits at the first site sums to one, and one reading carries no
corner bit at any site.  For the mixed (c) chain these are `mixed_c_source_marked_const`,
`mixed_pivot_row0_above_sites`, the first-edge owner data `MixedOwnerSpec`, and the orientation
`mixed_occupancy_oriented`.

For the interior marked site `s` with `1 ≤ s ≤ M - 1` and the owner offset `d`, the first-row
connection difference of the two readings vanishes at every `q > d`, and the sum of the two
outer-stride differences at `q = d` is nonzero: its image at the terminal prime has residue `±2`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

-- The elaborated terms of the site-by-site residue bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **The first-row connection difference at the offset `d`, at every interior marked site, from
the owner data.** -/
theorem mixed_marked_connection_data {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hM3 : 3 ≤ span χ.D)
    (hsrc : ∀ σ j, j < span χ.D - 1 →
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ)
          (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1) =
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF σ) χ.ω.period.toNat
          (χ.ω.width + 1))
    {d : ℕ} (hdpos : 0 < d) (hdlt : d < χ.ω.width)
    (U : Diagram) (hU : IsConnectedSkew U) (hspanU : span U = d)
    (cU : SelectedCoordinate U hU)
    (hbit1 : ∀ (h1 : 1 * χ.ω.period.toNat < N + 1) (h2 : 1 * χ.ω.period.toNat + d < N + 1),
      placedBit (oneTailOriginalRead H hH hNH false) ⟨1 * χ.ω.period.toNat, h1⟩
          ⟨1 * χ.ω.period.toNat + d, h2⟩ (cellSchur U) +
        placedBit (oneTailOriginalRead H hH hNH true) ⟨1 * χ.ω.period.toNat, h1⟩
          ⟨1 * χ.ω.period.toNat + d, h2⟩ (cellSchur U) = 1)
    (σ : Bool)
    (hcor0 : ∀ j ≤ span χ.D,
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat d (cellSchur U) j d = 0)
    (hrowAll : ∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ τ : Bool, ∀ b : Fin (χ.ω.width + 1), d < b.val →
      noTailWindow (oneTailOriginalRead H hH hNH τ) (s * χ.ω.period.toNat) (χ.ω.width + 1) 0 b =
        0) :
    (∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ q, d < q →
      noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0 = 0) ∧
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) d 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) d 0) ≠ 0) := by
  classical
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hd0 : 0 < d := hdpos
  have hdw : d < w + 1 := by omega
  have hMp : (M - 1) * p + p = M * p := by
    have := Nat.add_mul (M - 1) 1 p
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M), one_mul] at this
    exact this.symm
  have hfitS : ∀ s, s ≤ M - 1 → s * p + (w + 1) ≤ N + 1 := by
    intro s hs
    have := Nat.mul_le_mul_right p hs
    omega
  have hGrid : ∀ τ : Bool, OrdinaryRibbonGridCuts (h τ).diagram M p w := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  have hcutsS : ∀ s, 1 ≤ s → s ≤ M - 1 → ∀ τ : Bool,
      HasPhysicalSquareCutBefore (h τ).diagram (s * p) ∧
      HasPhysicalSquareCutBefore (h τ).diagram (s * p + (w + 1)) := by
    intro s hs1 hsM τ
    refine ⟨(hGrid τ).1 s (by omega) (by omega), ?_⟩
    have := (hGrid τ).2 s (by omega)
    rwa [show s * p + w + 1 = s * p + (w + 1) by omega] at this
  have hrowS : ∀ s, 1 ≤ s → s ≤ M - 1 → ∀ τ : Bool, ∀ b : Fin (w + 1), d < b.val →
      noTailWindow (h τ) (s * p) (w + 1) 0 b = 0 := by
    intro s hs1 hsM τ b hb
    exact hrowAll s (by omega) (by omega) τ b hb
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  -- part 1: the connection vanishes above `d`
  have part1 : ∀ s, 1 ≤ s → s ≤ M - 1 → ∀ q, d < q →
      noTailConnection (h false) (s * p) q 0 - noTailConnection (h true) (s * p) q 0 = 0 := by
    intro s hs1 hsM q hq
    have hz : ∀ τ : Bool, noTailConnection (h τ) (s * p) q 0 = 0 := by
      intro τ
      by_cases hqw : q ≤ w
      · have hlt : s * p + q < N + 1 := by have := hfitS s hsM; omega
        rw [noTailConnection_eq_Q (h τ) hlt]
        have hr := hrowS s hs1 hsM τ ⟨q, by omega⟩ hq
        rw [noTailWindow_apply' (h τ) (hfitS s hsM) 0 ⟨q, by omega⟩] at hr
        exact hr
      · apply noTailConnection_zero_of_cut (h τ) (not_le.mp hqw)
        have := (hGrid τ).2 s (by omega)
        exact this
    rw [hz false, hz true, sub_zero]
  -- part 2: the residue of the connection difference at the offset `d`, at every site
  have hπS : SkewGluing.cellSchur U = CornerGluing.cellSchur U hU.1 :=
    SkewRibbonPeriod.cellSchur_eq_corner hU
  have hspanU' : CornerGluing.span U = d := hspanU
  have hQ : (h false).Q + (h true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hs _ _ _ _
  -- the sum of the two corners is the same at every site
  have winsum : ∀ s, 1 ≤ s → s ≤ M - 1 →
      noTailWindow (h false) (s * p) (w + 1) 0 ⟨d, hdw⟩ +
        noTailWindow (h true) (s * p) (w + 1) 0 ⟨d, hdw⟩ =
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p (w + 1) 0
          ⟨d, hdw⟩ +
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) p (w + 1) 0
          ⟨d, hdw⟩ := by
    intro s hs1 hsM
    have hfit := hfitS s hsM
    have e := congrFun (congrFun hQ (strideWindow hfit 0)) (strideWindow hfit ⟨d, hdw⟩)
    simp only [Matrix.add_apply] at e
    have hsr : ∀ τ : Bool,
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF τ) (s * p) (w + 1) =
          noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF τ) p (w + 1) := by
      intro τ
      have := hsrc τ (s - 1) (by omega)
      rwa [show p + (s - 1) * p = s * p by
        have h2 : s = (s - 1) + 1 := by omega
        conv_rhs => rw [h2]
        rw [Nat.add_mul, one_mul]; ring] at this
    rw [noTailWindow_apply' (h false) hfit, noTailWindow_apply' (h true) hfit, e,
      ← noTailWindow_apply' (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) hfit,
      ← noTailWindow_apply' (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) hfit,
      hsr false, hsr true]
  -- the local elements at every site
  have raws : ∀ s (hs1 : 1 ≤ s) (hsM : s ≤ M - 1), ∃ zf zt : cU.RegularRing,
      privatePhysicalLocal cU zf = privatePhysicalLocal cU (selectedBirthMonic cU) *
        noTailWindow (h false) (s * p) (w + 1) 0 ⟨d, hdw⟩ ∧
      privatePhysicalLocal cU zt = privatePhysicalLocal cU (selectedBirthMonic cU) *
        noTailWindow (h true) (s * p) (w + 1) 0 ⟨d, hdw⟩ ∧
      cU.regularResidue zf = -((placedBit (h false) (strideWindow (hfitS s hsM) 0)
        (strideWindow (hfitS s hsM) ⟨d, hdw⟩)
        (CornerGluing.cellSchur U hU.1) : ℤ) : OtherField cU.top) ∧
      cU.regularResidue zt = -((placedBit (h true) (strideWindow (hfitS s hsM) 0)
        (strideWindow (hfitS s hsM) ⟨d, hdw⟩)
        (CornerGluing.cellSchur U hU.1) : ℤ) : OtherField cU.top) ∧
      placedBit (h σ) (strideWindow (hfitS s hsM) 0)
        (strideWindow (hfitS s hsM) ⟨d, hdw⟩)
        (CornerGluing.cellSchur U hU.1) = 0 := by
    intro s hs1 hsM
    have hfit := hfitS s hsM
    have hi : 0 < (strideWindow hfit 0 : Fin (N + 1)).val := by
      change 0 < s * p + 0
      have : 0 < s * p := Nat.mul_pos (by omega) hpos
      omega
    have hjv : (strideWindow hfit ⟨d, hdw⟩ : Fin (N + 1)).val =
        (strideWindow hfit 0 : Fin (N + 1)).val + CornerGluing.span U := by
      change s * p + (d) = s * p + 0 + _
      rw [hspanU']; omega
    obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cU (h false) (hhR false) _ _ hi hjv
    obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cU (h true) (hhR true) _ _ hi hjv
    have hE : ∀ τ : Bool, noTailWindow (h τ) (s * p) (w + 1) 0 ⟨d, hdw⟩ =
        ordinaryPrivateRaw (h τ) (strideWindow hfit 0) (strideWindow hfit ⟨d, hdw⟩) :=
      fun τ => band_first_row_entry_eq_raw (h τ) hfit (hcutsS s hs1 hsM τ).1
        (hcutsS s hs1 hsM τ).2 hdw (hrowS s hs1 hsM τ)
    refine ⟨zf, zt, by rw [hzf, hE], by rw [hzt, hE], ?_, ?_, ?_⟩
    · rw [hrf]; unfold placedBit; split_ifs <;> simp
    · rw [hrt]; unfold placedBit; split_ifs <;> simp
    · have hc := hcor0 s (by omega)
      rw [occBit_site_corner _ _ _ _ _ (by omega), hπS] at hc
      rw [placedBit_eq_seatBit (h σ) (s * p) (s * p + (d)) (by omega) (by omega)
        (CornerGluing.cellSchur U hU.1) _ _ (by change s * p + 0 = s * p; omega)
        (by change s * p + (d) = _; omega)]
      exact hc
  -- the corner bits sum to one at every site
  have hsum1 : ∀ s (hs1 : 1 ≤ s) (hsM : s ≤ M - 1),
      placedBit (h false) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) +
        placedBit (h true) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) = 1 := by
    intro s hs1 hsM
    obtain ⟨zf, zt, hzf, hzt, hrf, hrt, -⟩ := raws s hs1 hsM
    obtain ⟨zf1, zt1, hzf1, hzt1, hrf1, hrt1, -⟩ := raws 1 le_rfl (by omega)
    have hz : zf + zt = zf1 + zt1 := by
      apply private_physical_local_injective cU
      rw [map_add, map_add, hzf, hzt, hzf1, hzt1, ← mul_add, ← mul_add, winsum s hs1 hsM,
        winsum 1 le_rfl (by omega)]
    have hr : cU.regularResidue (zf + zt) = cU.regularResidue (zf1 + zt1) := by rw [hz]
    rw [map_add, map_add, hrf, hrt, hrf1, hrt1] at hr
    have h1b : 1 * p < N + 1 := by have := hfitS 1 (by omega); omega
    have h2b : 1 * p + (d) < N + 1 := by have := hfitS 1 (by omega); omega
    have e1 : strideWindow (hfitS 1 (by omega)) 0 = ⟨1 * p, h1b⟩ :=
      Fin.ext (by simp [strideWindow])
    have e2 : strideWindow (hfitS 1 (by omega)) ⟨d, hdw⟩ = ⟨1 * p + (d), h2b⟩ :=
      Fin.ext (by simp [strideWindow])
    have hb1 := hbit1 h1b h2b
    rw [hπS] at hb1
    have hb1' : placedBit (h false) (strideWindow (hfitS 1 (by omega)) 0)
          (strideWindow (hfitS 1 (by omega)) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) +
        placedBit (h true) (strideWindow (hfitS 1 (by omega)) 0)
          (strideWindow (hfitS 1 (by omega)) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1)
          = 1 := by
      rw [e1, e2]; exact hb1
    have hcast : (((placedBit (h false) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) +
        placedBit (h true) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) : ℤ) :
          ℤ) : OtherField cU.top) = ((1 : ℤ) : OtherField cU.top) := by
      rw [← hb1']
      push_cast at hr ⊢
      linear_combination -hr
    exact_mod_cast hcast
  -- the residue of the difference at every site
  have site : ∀ s (hs1 : 1 ≤ s) (hsM : s ≤ M - 1), ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (noTailWindow (h false) (s * p) (w + 1) 0 ⟨d, hdw⟩ -
          noTailWindow (h true) (s * p) (w + 1) 0 ⟨d, hdw⟩) ∧
      cU.regularResidue z = if σ = true then (-1 : OtherField cU.top) else 1 := by
    intro s hs1 hsM
    obtain ⟨zf, zt, hzf, hzt, hrf, hrt, hbσ⟩ := raws s hs1 hsM
    have hsm := hsum1 s hs1 hsM
    refine ⟨zf - zt, by rw [map_sub, hzf, hzt, mul_sub], ?_⟩
    rw [map_sub, hrf, hrt]
    cases σ
    · simp only [Bool.false_eq_true, ite_false] at hbσ ⊢
      have hbt : placedBit (h true) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) = 1 := by
        omega
      rw [hbσ, hbt]; simp
    · simp only [ite_true] at hbσ ⊢
      have hbf : placedBit (h false) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨d, hdw⟩) (CornerGluing.cellSchur U hU.1) = 1 := by
        omega
      rw [hbσ, hbf]; simp
  have connWin : ∀ s (hsM : s ≤ M - 1) (τ : Bool),
      noTailConnection (h τ) (s * p) (d) 0 =
        noTailWindow (h τ) (s * p) (w + 1) 0 ⟨d, hdw⟩ := by
    intro s hsM τ
    have hlt : s * p + (d) < N + 1 := by have := hfitS s hsM; omega
    rw [noTailConnection_eq_Q (h τ) hlt, noTailWindow_apply' (h τ) (hfitS s hsM) 0 ⟨_, hdw⟩]
    rfl
  refine ⟨fun s hs1 hsM q hq => part1 s hs1 hsM q hq, ?_⟩
  intro hz0
  have hJ1 : 1 ≤ M - 1 - 1 := by omega
  have hJM : M - 1 - 1 ≤ M - 1 := by omega
  obtain ⟨z1, hz1, hr1⟩ := site 1 le_rfl (by omega)
  obtain ⟨zJ, hzJ, hrJ⟩ := site (M - 1 - 1) hJ1 hJM
  rw [connWin 1 (by omega) false, connWin 1 (by omega) true, connWin (M - 1 - 1) hJM false,
    connWin (M - 1 - 1) hJM true] at hz0
  have hzero : z1 + zJ = 0 := by
    apply private_physical_local_injective cU
    rw [map_add, hz1, hzJ, ← mul_add, map_zero]
    have : (noTailWindow (h false) (1 * p) (w + 1) 0 ⟨d, hdw⟩ -
          noTailWindow (h true) (1 * p) (w + 1) 0 ⟨d, hdw⟩) +
        (noTailWindow (h false) ((M - 1 - 1) * p) (w + 1) 0 ⟨d, hdw⟩ -
          noTailWindow (h true) ((M - 1 - 1) * p) (w + 1) 0 ⟨d, hdw⟩) = 0 := hz0
    rw [this, mul_zero]
  have hr : cU.regularResidue (z1 + zJ) = 0 := by rw [hzero, map_zero]
  rw [map_add, hr1, hrJ] at hr
  cases σ
  · simp at hr
  · simp at hr

set_option maxHeartbeats 3200000 in
/-- **Row 0 of the interior marked windows of the mixed (c) mate vanishes above the terminal
offset**, at every interior site and in both readings.  The offset is
`max (w - c_f) (w - c_t)`, the larger of the two cap offsets. -/
theorem mixed_pivot_row0_above_sites {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hc : χ.ω.case = .c) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s t : ℤ} (hph : χ.ω.IsPhases s t) (ht0 : 0 < t)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1))
    {cf ct : Fin (χ.ω.width + 1)}
    (hcf : BlockCorner.ReaderStart (OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut) cf)
    (hct : BlockCorner.ReaderStart
      (OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr) ct)
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) :
    ∀ j, 1 ≤ j → j < span χ.D → ∀ b : Fin (χ.ω.width + 1),
      max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val →
      oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j 0 b = 0 ∧
      oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j 0 b = 0 := by
  classical
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  have hstat := mixed_mate_stationary_above_offset hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hcut hcutr hcf hct htf hst
  obtain ⟨-, -, hinc⟩ := mixed_c_source_window_increments_of_caps hχ hW hc hI hph ht0 hF hNF hFTop
    hGr hAE hcut hcutr hcf hct htf hst
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hM0 : 0 < span χ.D := by omega
  have hHT := hHTop
  have hSchur : (cellProfile (χ.ω.compose χ.D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hF).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hfit : ∀ i, i < span χ.D → i * χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by
    intro i hi
    have := Nat.mul_le_mul_right χ.ω.period.toNat (show i + 1 ≤ span χ.D by omega)
    rw [Nat.add_mul, one_mul] at this
    omega
  have hHrT' : (cellProfile (rotate H)).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead H hH hNH true).top
  have hn0 := padWin_add_eq (a := 0 * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  intro j hj1 hjM
  have hnj := padWin_add_eq (a := j * χ.ω.period.toNat) (w := χ.ω.width)
    (padded_whole_normalized_pair _ _ hFTop hHTop hSchur)
  have hbf : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_false hH hNH hHTop (hfit j hj)
  have hbt : ∀ j, j < span χ.D →
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width =
        oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width j :=
    fun j hj => padWin_eq_band_true hH hNH hHTop (hfit j hj)
  have r0f := cap_band_row_zero hH hHTop hN hwp hM0 cH
  have r0t := cap_band_row_zero (isConnectedSkew_rotate hH) hHrT' hN hwp hM0 cHr
  intro b hb
  have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := hb
  have a1 := hstat j (by omega) 0 b (by simpa using hb')
  have e1 : padWin (padSource (cellProfile H).2 hHTop false) (j * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (j * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (j * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (j * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hnj 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have e0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop false)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b +
      padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop true)
        (0 * χ.ω.period.toNat) χ.ω.width 0 b := by
    have := congrFun (congrFun hn0 0) b
    rw [Matrix.add_apply, Matrix.add_apply] at this
    exact this
  have f := hinc false 0 j (by omega) 0 b (by simpa using hb')
  have ft := hinc true 0 j (by omega) 0 b (by simpa using hb')
  have r0f' := r0f b
  have r0t' := r0t b
  have bf0 := hbf 0 hM0
  have bt0 := hbt 0 hM0
  have bf1 := hbf j hjM
  have bt1 := hbt j hjM
  have hf0 : padWin (padSource (cellProfile H).2 hHTop false) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      0 := by
    rw [bf0]; exact r0f'
  have ht0' : padWin (padSource (cellProfile H).2 hHTop true) (0 * χ.ω.period.toNat) χ.ω.width 0 b =
      0 := by
    rw [bt0]; exact r0t'
  simp only [Matrix.sub_apply, zero_add] at f ft
  rw [← bf1, ← bt1]
  constructor
  · rw [a1]; exact hf0
  · linear_combination e1 - a1 + f + ft + ht0' - e0


set_option maxHeartbeats 3200000 in
/-- **The marked gradient of the mixed (c) mate, forward owner, from the exclusion at the owner
offset.**  The gradient is half the sum of the two outer-stride first-row connection differences,
so the outer-stride bias holds by definition at every `q`.  It vanishes above the width (square cut
beyond the window), vanishes at every `q > d = w - c_f` (rows vanish above `d`), and is nonzero at
`d`: the residues at the terminal prime of the two differences are equal and nonzero
(`mixed_marked_connection_data`).  So its greatest nonzero index is `d`, and the exclusion required
is exactly `hMarkedExcluded`, the exclusion of a change of the marked windows at the offset `d`.

**Conditional on that exclusion, which is not proved here.** -/
theorem mixed_c_marked_gradient_of_excluded_forward {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - cf.val)) :
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      (∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) := by
  classical
  have hcf1 := cf.isLt
  have hcf0 := hcf.pos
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
  obtain ⟨σ, -, -, -, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := mixed_pivot_row0_above_sites hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  obtain ⟨hzero, hnz⟩ := mixed_marked_connection_data hχ hW hI hF hNF hH hs hNH hM3 hsrc hd0 hdw U
    hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0 (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2)
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2, ?_, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    have hGrid : ∀ τ : Bool,
        OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
          χ.ω.period.toNat χ.ω.width := by
      intro τ; cases τ
      · exact cH
      · exact cHr
    simp only
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hGrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp
  · intro B hB hne habove
    have hBd : B = χ.ω.width - cf.val := by
      by_contra hBd
      rcases lt_or_gt_of_ne hBd with hlt' | hgt
      · apply hnz
        have h0 := habove (χ.ω.width - cf.val) hlt'
        simp only at h0
        have := h0
        field_simp at this
        linear_combination this
      · apply hne
        have h1 := hzero 1 le_rfl (by omega) B hgt
        have h2 := hzero (span χ.D - 1 - 1) (by omega) (by omega) B hgt
        simp only
        rw [h1, h2]
        simp
    subst hBd
    exact hMarkedExcluded

set_option maxHeartbeats 3200000 in
/-- **The marked gradient of the mixed (c) mate, turned owner, from the exclusion at the owner
offset.**  The gradient is half the sum of the two outer-stride first-row connection differences,
so the outer-stride bias holds by definition at every `q`.  It vanishes above the width (square cut
beyond the window), vanishes at every `q > d = w - c_t` (rows vanish above `d`), and is nonzero at
`d`: the residues at the terminal prime of the two differences are equal and nonzero
(`mixed_marked_connection_data`).  So its greatest nonzero index is `d`, and the exclusion required
is exactly `hMarkedExcluded`, the exclusion of a change of the marked windows at the offset `d`.

**Conditional on that exclusion, which is not proved here.** -/
theorem mixed_c_marked_gradient_of_excluded_turned {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hMarkedExcluded : BalancedOffsetExcluded
      (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
        (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1))
      (span χ.D - 1) (χ.ω.width - ct.val)) :
    ∃ grad : ℕ → CohField,
      (∀ q, (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
          (noTailConnection (oneTailOriginalRead H hH hNH false)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
            noTailConnection (oneTailOriginalRead H hH hNH true)
              ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0) = 2 * grad q) ∧
      (∀ q, χ.ω.width < q → grad q = 0) ∧
      (∀ B, B ≤ χ.ω.width → grad B ≠ 0 → (∀ q, B < q → grad q = 0) →
        BalancedOffsetExcluded
          (fun j => noTailWindow (oneTailOriginalRead H hH hNH false)
            (χ.ω.period.toNat + j * χ.ω.period.toNat) (χ.ω.width + 1)) (span χ.D - 1) B) := by
  classical
  have hct1 := ct.isLt
  have hct0 := hct.pos
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨U, hU, hcN, hwN, hspanU, hprime⟩ := BlockCorner.source_terminal_prime
    (isConnectedSkew_rotate hF) (span_rotate.trans hNF) hcutr hct
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_turned hχ hW hc hI hph ht0
    hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  have hsum := mixed_cap_bit_sum_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hcut hcutr
    hcf hct hlt U hU hcN hwN hspanU hprime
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
  obtain ⟨σ, -, -, -, -, hcor0⟩ := hor
  obtain ⟨-, hd0, hdw, hspanU', cU, hall⟩ := hspec
  have hrow := mixed_pivot_row0_above_sites hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hcut hcutr hcf hct htf hst
  have hsrc := mixed_c_source_marked_const hχ hW hc hI hph hF hNF hAE
  obtain ⟨hzero, hnz⟩ := mixed_marked_connection_data hχ hW hI hF hNF hH hs hNH hM3 hsrc hd0 hdw U
    hU hspanU' cU (fun h1 h2 => (hall h1 h2).1) σ hcor0 (fun s' hs1 hsM τ b hb => by
      have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
      cases τ
      · exact (hrow s' hs1 (by omega) b hb').1
      · exact (hrow s' hs1 (by omega) b hb').2)
  refine ⟨fun q =>
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) q 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          ((span χ.D - 1 - 1) * χ.ω.period.toNat) q 0)) / 2, ?_, ?_, ?_⟩
  · intro q
    field_simp
  · intro q hq
    have hz : ∀ (e : ℕ), (∀ τ : Bool, HasPhysicalSquareCutBefore
        (oneTailOriginalRead H hH hNH τ).diagram (e + χ.ω.width + 1)) →
        noTailConnection (oneTailOriginalRead H hH hNH false) e q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) e q 0 = 0 := by
      intro e he
      rw [noTailConnection_zero_of_cut _ hq (he false), noTailConnection_zero_of_cut _ hq (he true),
        sub_zero]
    have hGrid : ∀ τ : Bool,
        OrdinaryRibbonGridCuts (oneTailOriginalRead H hH hNH τ).diagram (span χ.D)
          χ.ω.period.toNat χ.ω.width := by
      intro τ; cases τ
      · exact cH
      · exact cHr
    simp only
    rw [hz (1 * χ.ω.period.toNat) (fun τ => by simpa using (hGrid τ).2 1 (by omega)),
      hz ((span χ.D - 1 - 1) * χ.ω.period.toNat)
        (fun τ => (hGrid τ).2 (span χ.D - 1 - 1) (by omega))]
    simp
  · intro B hB hne habove
    have hBd : B = χ.ω.width - ct.val := by
      by_contra hBd
      rcases lt_or_gt_of_ne hBd with hlt' | hgt
      · apply hnz
        have h0 := habove (χ.ω.width - ct.val) hlt'
        simp only at h0
        have := h0
        field_simp at this
        linear_combination this
      · apply hne
        have h1 := hzero 1 le_rfl (by omega) B hgt
        have h2 := hzero (span χ.D - 1 - 1) (by omega) (by omega) B hgt
        simp only
        rw [h1, h2]
        simp
    subst hBd
    exact hMarkedExcluded

end SkewRestorationBash
