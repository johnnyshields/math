/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedMarkedGradient

/-!
# The connection difference at the owner offset, at an arbitrary second site

`mixed_marked_connection_data` with the second site `J` an arbitrary interior site rather than the
second-to-last one, and with the residue of the stride-one difference returned: the difference at
index `d` has the local element `z` with residue `\pm 1` at the owner prime.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 6400000 in
-- The elaborated terms of the site-by-site residue bookkeeping are large.
/-- **The first-row connection difference at the offset `d`, at every interior marked site, from
the owner data.** -/
theorem mixed_marked_connection_data_J {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hM3 : 2 ≤ span χ.D)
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
        0)
    (J : ℕ) (hJ1 : 1 ≤ J) (hJM : J ≤ span χ.D - 1) :
    (∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ q, d < q →
      noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0 = 0) ∧
    ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) +
      (noTailConnection (oneTailOriginalRead H hH hNH false)
          (J * χ.ω.period.toNat) d 0 -
        noTailConnection (oneTailOriginalRead H hH hNH true)
          (J * χ.ω.period.toNat) d 0) ≠ 0) ∧
    ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat) d 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat) d 0) ∧
      cU.regularResidue z = if σ = true then (-1 : OtherField cU.top) else 1 := by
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
  refine ⟨fun s hs1 hsM q hq => part1 s hs1 hsM q hq, ?_, ?_⟩
  · intro hz0
    obtain ⟨z1, hz1, hr1⟩ := site 1 le_rfl (by omega)
    obtain ⟨zJ, hzJ, hrJ⟩ := site J hJ1 hJM
    rw [connWin 1 (by omega) false, connWin 1 (by omega) true, connWin J hJM false,
      connWin J hJM true] at hz0
    have hzero : z1 + zJ = 0 := by
      apply private_physical_local_injective cU
      rw [map_add, hz1, hzJ, ← mul_add, map_zero]
      have : (noTailWindow (h false) (1 * p) (w + 1) 0 ⟨d, hdw⟩ -
            noTailWindow (h true) (1 * p) (w + 1) 0 ⟨d, hdw⟩) +
          (noTailWindow (h false) (J * p) (w + 1) 0 ⟨d, hdw⟩ -
            noTailWindow (h true) (J * p) (w + 1) 0 ⟨d, hdw⟩) = 0 := hz0
      rw [this, mul_zero]
    have hr : cU.regularResidue (z1 + zJ) = 0 := by rw [hzero, map_zero]
    rw [map_add, hr1, hrJ] at hr
    cases σ
    · simp at hr
    · simp at hr
  · obtain ⟨z1, hz1, hr1⟩ := site 1 le_rfl (by omega)
    refine ⟨z1, ?_, hr1⟩
    rw [hz1, connWin 1 (by omega) false, connWin 1 (by omega) true]


end SkewRestorationBash
