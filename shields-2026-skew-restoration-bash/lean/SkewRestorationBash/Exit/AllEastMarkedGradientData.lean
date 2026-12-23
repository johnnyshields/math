/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeOccupancy
import SkewRestorationBash.Exit.AllEastCapEdgeHcc
import SkewRestorationBash.Exit.MarkedStationary
import SkewRestorationBash.Exit.ConnectionBias

/-!
# The first-row connection at the offset `d`, at every marked site

For an all-east entrance with `M = span D ≥ 3`, `c` and `U` the data of `FirstRowSpec`, and
`d = w - c`, the first-row connection difference of the two readings of the mate, at any interior
marked site `s` with `1 ≤ s ≤ M - 1`:

* vanishes at every offset `q > d` (rows vanish above `d`; beyond the window by the square cut);
* at the offset `d`, cleared by the monic of the terminal prime, is the image of a local element at
  the terminal prime of residue `1` if the minus reading is the false reading and `-1` if it is the
  true reading.  The minus reading carries the prime at no first-band corner at any site, and the
  two corner bits at every site sum to one, since the pair of windows has the same sum at every
  marked site.

So at the two outer strides `s = 1` and `s = M - 2` the residues have the same sign and the sum of
the two differences at `d` is nonzero.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The corner bit of the first row at the grid site `s ≠ 0` is the seat bit at `(sp, sp + d)`. -/
theorem occBit_site_corner {N : ℕ} (R : NoTailRead N) (π : Lambda) (p d s : ℕ) (hs : s ≠ 0) :
    occBit R p d π s d = seatBit R (s * p) (s * p + d) π := by
  unfold occBit
  simp [hs]

-- The elaborated terms of the site-by-site residue bookkeeping are large.
set_option maxHeartbeats 6400000 in
/-- **The first-row connection difference at the offset `d`, at every interior marked site.** -/
theorem all_east_marked_connection_data_at {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s₀ : ℤ} (hph : χ.ω.IsPhases s₀ 0) (hshort : s₀ < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) (J : ℕ) (hJ1 : 1 ≤ J) (hJM : J ≤ span χ.D - 1) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      (∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ q, χ.ω.width - c.val < q →
        noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0 = 0) ∧
      ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
            (χ.ω.width - c.val) 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
            (χ.ω.width - c.val) 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            (J * χ.ω.period.toNat) (χ.ω.width - c.val) 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            (J * χ.ω.period.toNat) (χ.ω.width - c.val) 0) ≠ 0) := by
  classical
  obtain ⟨c, U, hU, hspec, σ, h1, h0, hmon, hmax, hcor0⟩ :=
    mate_occupancy_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, ?_⟩
  have hspec' := hspec
  obtain ⟨hcR, -, hc0, hcw, hspanU, cU, hbits⟩ := hspec'
  obtain ⟨c₁, hcR₁, -, -, hrowAll, -⟩ := mate_first_row_zero_above_terminal_span hχ hW hHH hI hph
    hshort hF hNF hFTop hH hs hNH hHTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc₁ : c₁ = c := BlockCorner.ReaderStart.unique (hcR₁ hcutF) (hcR hcutF)
  subst hcc₁
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let M := span χ.D
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hpos : 0 < p := by omega
  have hd0 : 0 < w - c₁.val := by omega
  have hdw : w - c₁.val < w + 1 := by omega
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
  have hrowS : ∀ s, 1 ≤ s → s ≤ M - 1 → ∀ τ : Bool, ∀ b : Fin (w + 1), w - c₁.val < b.val →
      noTailWindow (h τ) (s * p) (w + 1) 0 b = 0 := by
    intro s hs1 hsM τ b hb
    exact hrowAll s (by omega) (by omega) τ b hb
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  -- part 1: the connection vanishes above `d`
  have part1 : ∀ s, 1 ≤ s → s ≤ M - 1 → ∀ q, w - c₁.val < q →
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
  have hspanU' : CornerGluing.span U = w - c₁.val := hspanU
  have hQ : (h false).Q + (h true).Q =
      (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).Q +
        (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).Q :=
    no_tail_q_pair hF hH hs _ _ _ _
  have hsrc := all_east_source_marked_const hχ hW hHH hI hph hshort hF hNF hH hs hAE
  -- the sum of the two corners is the same at every site
  have winsum : ∀ s, 1 ≤ s → s ≤ M - 1 →
      noTailWindow (h false) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ +
        noTailWindow (h true) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ =
      noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false) p (w + 1) 0
          ⟨w - c₁.val, hdw⟩ +
        noTailWindow (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true) p (w + 1) 0
          ⟨w - c₁.val, hdw⟩ := by
    intro s hs1 hsM
    have hfit := hfitS s hsM
    have e := congrFun (congrFun hQ (strideWindow hfit 0)) (strideWindow hfit ⟨w - c₁.val, hdw⟩)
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
        noTailWindow (h false) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ ∧
      privatePhysicalLocal cU zt = privatePhysicalLocal cU (selectedBirthMonic cU) *
        noTailWindow (h true) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ ∧
      cU.regularResidue zf = -((placedBit (h false) (strideWindow (hfitS s hsM) 0)
        (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩)
        (CornerGluing.cellSchur U hU.1) : ℤ) : OtherField cU.top) ∧
      cU.regularResidue zt = -((placedBit (h true) (strideWindow (hfitS s hsM) 0)
        (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩)
        (CornerGluing.cellSchur U hU.1) : ℤ) : OtherField cU.top) ∧
      placedBit (h σ) (strideWindow (hfitS s hsM) 0)
        (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩)
        (CornerGluing.cellSchur U hU.1) = 0 := by
    intro s hs1 hsM
    have hfit := hfitS s hsM
    have hi : 0 < (strideWindow hfit 0 : Fin (N + 1)).val := by
      change 0 < s * p + 0
      have : 0 < s * p := Nat.mul_pos (by omega) hpos
      omega
    have hjv : (strideWindow hfit ⟨w - c₁.val, hdw⟩ : Fin (N + 1)).val =
        (strideWindow hfit 0 : Fin (N + 1)).val + CornerGluing.span U := by
      change s * p + (w - c₁.val) = s * p + 0 + _
      rw [hspanU']; omega
    obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cU (h false) (hhR false) _ _ hi hjv
    obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cU (h true) (hhR true) _ _ hi hjv
    have hE : ∀ τ : Bool, noTailWindow (h τ) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ =
        ordinaryPrivateRaw (h τ) (strideWindow hfit 0) (strideWindow hfit ⟨w - c₁.val, hdw⟩) :=
      fun τ => band_first_row_entry_eq_raw (h τ) hfit (hcutsS s hs1 hsM τ).1
        (hcutsS s hs1 hsM τ).2 hdw (hrowS s hs1 hsM τ)
    refine ⟨zf, zt, by rw [hzf, hE], by rw [hzt, hE], ?_, ?_, ?_⟩
    · rw [hrf]; unfold placedBit; split_ifs <;> simp
    · rw [hrt]; unfold placedBit; split_ifs <;> simp
    · have hc := hcor0 s (by omega)
      rw [occBit_site_corner _ _ _ _ _ (by omega), hπS] at hc
      rw [placedBit_eq_seatBit (h σ) (s * p) (s * p + (w - c₁.val)) (by omega) (by omega)
        (CornerGluing.cellSchur U hU.1) _ _ (by change s * p + 0 = s * p; omega)
        (by change s * p + (w - c₁.val) = _; omega)]
      exact hc
  -- the corner bits sum to one at every site
  have hsum1 : ∀ s (hs1 : 1 ≤ s) (hsM : s ≤ M - 1),
      placedBit (h false) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) +
        placedBit (h true) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) = 1 := by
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
    have h2b : 1 * p + (w - c₁.val) < N + 1 := by have := hfitS 1 (by omega); omega
    have e1 : strideWindow (hfitS 1 (by omega)) 0 = ⟨1 * p, h1b⟩ :=
      Fin.ext (by simp [strideWindow])
    have e2 : strideWindow (hfitS 1 (by omega)) ⟨w - c₁.val, hdw⟩ = ⟨1 * p + (w - c₁.val), h2b⟩ :=
      Fin.ext (by simp [strideWindow])
    obtain ⟨hb1, -⟩ := hbits h1b h2b
    rw [hπS] at hb1
    have hb1' : placedBit (h false) (strideWindow (hfitS 1 (by omega)) 0)
          (strideWindow (hfitS 1 (by omega)) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) +
        placedBit (h true) (strideWindow (hfitS 1 (by omega)) 0)
          (strideWindow (hfitS 1 (by omega)) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1)
          = 1 := by
      rw [e1, e2]; exact hb1
    have hcast : (((placedBit (h false) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) +
        placedBit (h true) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) : ℤ) :
          ℤ) : OtherField cU.top) = ((1 : ℤ) : OtherField cU.top) := by
      rw [← hb1']
      push_cast at hr ⊢
      linear_combination -hr
    exact_mod_cast hcast
  -- the residue of the difference at every site
  have site : ∀ s (hs1 : 1 ≤ s) (hsM : s ≤ M - 1), ∃ z : cU.RegularRing,
      privatePhysicalLocal cU z = privatePhysicalLocal cU (selectedBirthMonic cU) *
        (noTailWindow (h false) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ -
          noTailWindow (h true) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩) ∧
      cU.regularResidue z = if σ = true then (-1 : OtherField cU.top) else 1 := by
    intro s hs1 hsM
    obtain ⟨zf, zt, hzf, hzt, hrf, hrt, hbσ⟩ := raws s hs1 hsM
    have hsm := hsum1 s hs1 hsM
    refine ⟨zf - zt, by rw [map_sub, hzf, hzt, mul_sub], ?_⟩
    rw [map_sub, hrf, hrt]
    cases σ
    · simp only [Bool.false_eq_true, ite_false] at hbσ ⊢
      have hbt : placedBit (h true) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) = 1 := by
        omega
      rw [hbσ, hbt]; simp
    · simp only [ite_true] at hbσ ⊢
      have hbf : placedBit (h false) (strideWindow (hfitS s hsM) 0)
          (strideWindow (hfitS s hsM) ⟨w - c₁.val, hdw⟩) (CornerGluing.cellSchur U hU.1) = 1 := by
        omega
      rw [hbσ, hbf]; simp
  have connWin : ∀ s (hsM : s ≤ M - 1) (τ : Bool),
      noTailConnection (h τ) (s * p) (w - c₁.val) 0 =
        noTailWindow (h τ) (s * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ := by
    intro s hsM τ
    have hlt : s * p + (w - c₁.val) < N + 1 := by have := hfitS s hsM; omega
    rw [noTailConnection_eq_Q (h τ) hlt, noTailWindow_apply' (h τ) (hfitS s hsM) 0 ⟨_, hdw⟩]
    rfl
  refine ⟨fun s hs1 hsM q hq => part1 s hs1 hsM q hq, ?_⟩
  intro hz0
  obtain ⟨z1, hz1, hr1⟩ := site 1 le_rfl (by omega)
  obtain ⟨zJ, hzJ, hrJ⟩ := site J hJ1 hJM
  rw [connWin 1 (by omega) false, connWin 1 (by omega) true, connWin J hJM false,
    connWin J hJM true] at hz0
  have hzero : z1 + zJ = 0 := by
    apply private_physical_local_injective cU
    rw [map_add, hz1, hzJ, ← mul_add, map_zero]
    have : (noTailWindow (h false) (1 * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ -
          noTailWindow (h true) (1 * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩) +
        (noTailWindow (h false) (J * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩ -
          noTailWindow (h true) (J * p) (w + 1) 0 ⟨w - c₁.val, hdw⟩) = 0 := hz0
    rw [this, mul_zero]
  have hr : cU.regularResidue (z1 + zJ) = 0 := by rw [hzero, map_zero]
  rw [map_add, hr1, hrJ] at hr
  cases σ
  · simp at hr
  · simp at hr

/-- **The first-row connection difference at the offset `d`, at every interior marked site**
(the two outer strides `1` and `M - 2`). -/
theorem all_east_marked_connection_data {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s₀ : ℤ} (hph : χ.ω.IsPhases s₀ 0) (hshort : s₀ < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) (hM3 : 3 ≤ span χ.D) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      (∀ s, 1 ≤ s → s ≤ span χ.D - 1 → ∀ q, χ.ω.width - c.val < q →
        noTailConnection (oneTailOriginalRead H hH hNH false) (s * χ.ω.period.toNat) q 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (s * χ.ω.period.toNat) q 0 = 0) ∧
      ((noTailConnection (oneTailOriginalRead H hH hNH false) (1 * χ.ω.period.toNat)
            (χ.ω.width - c.val) 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true) (1 * χ.ω.period.toNat)
            (χ.ω.width - c.val) 0) +
        (noTailConnection (oneTailOriginalRead H hH hNH false)
            ((span χ.D - 1 - 1) * χ.ω.period.toNat) (χ.ω.width - c.val) 0 -
          noTailConnection (oneTailOriginalRead H hH hNH true)
            ((span χ.D - 1 - 1) * χ.ω.period.toNat) (χ.ω.width - c.val) 0) ≠ 0) :=
  all_east_marked_connection_data_at hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
    (span χ.D - 1 - 1) (by omega) (by omega)

end SkewRestorationBash
