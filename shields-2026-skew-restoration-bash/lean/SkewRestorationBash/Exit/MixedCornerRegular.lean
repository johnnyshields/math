/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MixedListsOfCapHead
import SkewRestorationBash.Exit.AllEastCapEdgeHcc
import SkewRestorationBash.Exit.MixedSourceOwner
import SkewRestorationBash.Exit.MixedOwnerSpec

/-!
# The first-row corner difference of the mixed (c) mate is regular away from the owner prime

Mixed analog of `all_east_cap_edge_hcc`, for either owner order (`mixed_corner_regular_forward`,
`mixed_corner_regular_turned`).  The two mate corners at the first
marked band are the raw entries at `(p, p + d)`, since the first rows of both readings vanish above
`d` (`mixed_pivot_row0_above_sites`).  Their sum is the sum of the two source corners.  The forward
source corner is zero (`mixed_source_owner_data`: the forward increment has no entry at `d`), and
the turned source corner is the corner `(c_f, w)` of the forward cap, a placed copy of the owner
prime (`MixedOwnerSpec`: the residues of the two source corners sum to minus one and the forward one
is zero).  So the sum is regular at every prime other than the owner prime, and no placed copy of
another prime sits at the corner in either reading, which makes each corner regular there.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 6400000 in
/-- **The first-row corner difference of the mixed (c) mate is regular at every selected prime other
than the forward owner prime.** -/
theorem mixed_corner_regular_forward {χ : Chart} {H : Diagram} {N : ℕ}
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : cf.val < ct.val) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨χ.ω.width - cf.val, by have := cf.isLt; omega⟩ := by
  classical
  intro U hU hcN hwN hspanU hprime P hP cS hne
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec hχ hW hc hI hph ht0 hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  obtain ⟨r', y', hrS', hyS', -, -, -, -, hrd'⟩ := mixed_source_owner_data hχ hW hc hI hph ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt
  have hrow := mixed_pivot_row0_above_sites hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hcf.pos
  have hcfw := hcf.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have hfit : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hd0 : 0 < w - cf.val := by omega
  have hdw : w - cf.val < w + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_⟩
    have := (hGrid D hD).2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have hm : ∀ τ : Bool, h τ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro τ; cases τ <;> simp
  have hms : ∀ τ : Bool, f τ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro τ; cases τ <;> simp
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  -- the first rows of the mate bands above the terminal span
  have hrowh : ∀ τ : Bool, ∀ b : Fin (w + 1), w - cf.val < b.val →
      noTailWindow (h τ) p (w + 1) 0 b = 0 := by
    intro τ b hb
    have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
    have := hrow 1 le_rfl (by omega) b hb'
    cases τ
    · have h1 := this.1
      rwa [show oneTailBand (h false) p w 1 = noTailWindow (h false) p (w + 1) from band1 _] at h1
    · have h1 := this.2
      rwa [show oneTailBand (h true) p w 1 = noTailWindow (h true) p (w + 1) from band1 _] at h1
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hfR : ∀ τ : Bool, IsConnectedSkew (f τ).diagram := by
    intro τ; cases τ
    · simpa [f, oneTailOriginalRead] using hF
    · simpa [f, oneTailOriginalRead] using isConnectedSkew_rotate hF
  let iS : Fin (N + 1) := strideWindow hfit 0
  let jS : Fin (N + 1) := strideWindow hfit ⟨w - cf.val, hdw⟩
  have hi : 0 < iS.val := by change 0 < p + 0; omega
  have hij : iS.val < jS.val := by change p + 0 < p + (w - cf.val); omega
  have hjv : jS.val = iS.val + (w - cf.val) := by change p + (w - cf.val) = p + 0 + _; omega
  have hEraw : ∀ τ : Bool, noTailWindow (h τ) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    band_first_row_entry_eq_raw (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 hdw (hrowh τ)
  have hrowraw : ∀ τ : Bool, ∀ b : Fin (N + 1), jS < b → ordinaryPrivateRaw (h τ) iS b = 0 :=
    fun τ b hb => raw_row_beyond (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 (hrowh τ) b
      (by rw [Fin.lt_def] at hb; change p + (w - cf.val) < b.val at hb; omega)
  have hcutI : ∀ τ : Bool, HasPhysicalSquareCutBefore (h τ).diagram iS.val :=
    fun τ => (hcuts _ (hm τ)).1
  -- the source: the forward corner at the offset vanishes and the turned first row is `y`
  have hrr : ∀ b, r b = r' b := fun b => by
    have e1 := congrFun (congrFun hrS 0) b
    have e2 := congrFun (congrFun hrS' 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1 e2
    rw [← e1, ← e2]
  have e1f : ∀ b : Fin (w + 1), noTailWindow (f false) p (w + 1) 0 b = r b := by
    intro b
    have e1 := congrFun (congrFun hrS 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1
    have h1 : noTailWindow (f false) p (w + 1) = padWin (padSource (cellProfile (χ.ω.compose
        χ.D)).2 hFTop false) p w := by
      have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop (show 1 * p + (w + 1)
          ≤ N + 1 by omega)).symm
      rw [Nat.one_mul] at this
      exact this
    have hz := hr0 b
    rw [h1]
    linear_combination e1 + hz
  have e1t : ∀ b : Fin (w + 1), noTailWindow (f true) p (w + 1) 0 b = y b := by
    intro b
    have e1 := congrFun (congrFun hyS 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1
    have h1 : noTailWindow (f true) p (w + 1) = padWin (padSource (cellProfile (χ.ω.compose χ.D)).2
        hFTop true) p w := by
      have := (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop (show 1 * p + (w + 1) ≤
          N + 1 by omega)).symm
      rw [Nat.one_mul] at this
      exact this
    have hz := hy0 b
    rw [h1]
    linear_combination e1 + hz
  have hrows : ∀ b : Fin (w + 1), w - cf.val < b.val → noTailWindow (f true) p (w + 1) 0 b = 0 := by
    intro b hb
    rw [e1t b]; exact hys b hb
  have hsf0 : noTailWindow (f false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ = 0 := by
    rw [e1f, hrr, hrd' _ rfl]
  have hZpair : noTailWindow (h false) p (w + 1) 0 ⟨w - cf.val, hdw⟩ +
      noTailWindow (h true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      noTailWindow (f true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ := by
    have hP : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
        noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
      rw [win _ p hfit, win _ p hfit, win _ p hfit, win _ p hfit]
      exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
        X.submatrix (strideWindow hfit) (strideWindow hfit)) hEq
    have e := congrFun (congrFun hP 0) ⟨w - cf.val, hdw⟩
    simp only [Matrix.add_apply] at e
    rw [e, hsf0, zero_add]
  have hζraw : noTailWindow (f true) p (w + 1) 0 ⟨w - cf.val, hdw⟩ =
      ordinaryPrivateRaw (f true) iS jS :=
    band_first_row_entry_eq_raw (f true) hfit (hcuts _ (hms true)).1 (hcuts _ (hms true)).2 hdw
      hrows
  -- the turned source corner is a placed copy of the terminal prime
  have hspanU' : CornerGluing.span U = w - cf.val := hspanU
  have h1b : 1 * p < N + 1 := by omega
  have h2b : 1 * p + (w - cf.val) < N + 1 := by omega
  obtain ⟨-, -, -, -, cU, hbits⟩ := hspec
  obtain ⟨-, hrest⟩ := hbits h1b h2b
  obtain ⟨zmf, zmt, zsf, zst, -, -, hzsf, hzst, -, -, hsum, -⟩ := hrest ⟨w - cf.val, hdw⟩ rfl
  have hzsf0 : zsf = 0 := by
    apply private_physical_local_injective cU
    rw [hzsf, hrr, hrd' _ rfl, mul_zero, map_zero]
  have hzst_res : cU.regularResidue zst = -1 := by
    rw [hzsf0, map_zero, zero_add] at hsum
    exact hsum
  have hplU : OrdinaryPlacedPrivatePrime (f true) iS jS (CornerGluing.cellSchur U hU.1) := by
    obtain ⟨z', hz', hr'⟩ := ordinary_private_raw_span_residue cU (f true) (hfR true) iS jS hi
      (by rw [hspanU']; exact hjv)
    have hzz : zst = z' := by
      apply private_physical_local_injective cU
      rw [hzst, hz', ← hζraw, e1t]
    rw [← hzz, hzst_res] at hr'
    by_contra hnp
    rw [if_neg hnp] at hr'
    exact one_ne_zero (neg_eq_zero.mp hr')
  obtain ⟨yreg, hy⟩ := raw_regular_of_placed_distinct cS (f true) (hfR true) iS jS hi _ hplU hne
  -- no placed copy of the prime of `P` at the corner in either reading
  have hnp : ∀ τ : Bool,
      ¬ OrdinaryPlacedPrivatePrime (h τ) iS jS (CornerGluing.cellSchur P hP.1) := by
    intro τ hpl
    have hpl0 := hpl
    obtain ⟨U'', hU'', hπ'', hLast'', -⟩ := hpl0
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    have hspanP : span U'' = CornerGluing.span P :=
      span_eq_of_cellSchur_eq hU'' hP (hπ''.trans hPs.symm)
    have hjP : jS.val = iS.val + CornerGluing.span P := by rw [← hspanP]; exact hLast''
    obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cS (h false) (hhR false) iS jS hi hjP
    obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cS (h true) (hhR true) iS jS hi hjP
    have hsr : ordinaryPrivateRaw (h false) iS jS + ordinaryPrivateRaw (h true) iS jS =
        ordinaryPrivateRaw (f true) iS jS := by
      rw [← hEraw, ← hEraw, ← hζraw]; exact hZpair
    have hsum : zf + zt = selectedBirthMonic cS * yreg := by
      apply private_physical_local_injective cS
      rw [map_add, hzf, hzt, ← mul_add, hsr, map_mul, hy]
    have hres0 : cS.regularResidue (zf + zt) = 0 := by
      rw [hsum, map_mul, selected_birth_monic_residue, zero_mul]
    rw [map_add, hrf, hrt] at hres0
    cases τ
    · rw [if_pos hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h true) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [if_pos hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [if_neg hq, add_zero] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
    · rw [if_pos hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h false) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [if_pos hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [if_neg hq, zero_add] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
  have hreg : ∀ τ : Bool, ∃ z : cS.RegularRing,
      privatePhysicalLocal cS z = ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    raw_regular_of_not_placed cS (h τ) (hhR τ) iS jS hi hij (hcutI τ) (hrowraw τ) (hnp τ)
  obtain ⟨zσ, hzσ⟩ := hreg false
  obtain ⟨zσ', hzσ'⟩ := hreg true
  refine ⟨zσ - zσ', ?_⟩
  rw [Matrix.sub_apply, hEraw false, hEraw true, ← hzσ, ← hzσ', ← map_sub]
  rfl

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, forward owner, from the ceiling and the cap-head
relation alone.**  The corner regularity is derived (`mixed_corner_regular_forward`); the premises
are `hceil`, `hmid` (empty when the owner start is at most `d`) and the cap-head relation
`hCapHead`,
which is not proved for the mixed source. -/
theorem mixed_c_cap_move_inputs_forward_of_cap_head {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 cf
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) cf (Fin.last χ.ω.width))
    (hmid : (χ.ω.width - cf.val) < cf.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width cf.val (χ.ω.width - cf.val))
    (hCapHead : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : cf.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - cf.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false)
        ⟨cf.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)) {a : ℤ}, 1 ≤ a → a ≤ χ.ω.width →
      (a ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2) ↔
        a + χ.ω.period.toNat ∈ selectedNativeBirthStarts (hD := hU)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (χ.ω.compose χ.D)).2))) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) 
  
  
  := by
  exact mixed_c_cap_move_inputs_of_cap_head_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop
    hAE hM3 hcut hcutr hcf hct htf hst hlt hceil hmid hCapHead
    (mixed_corner_regular_forward hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr
        hcf
      hct htf hst hlt)

set_option maxHeartbeats 6400000 in
/-- **The first-row corner difference of the mixed (c) mate is regular at every selected prime other
than the turned owner prime.** -/
theorem mixed_corner_regular_turned {χ : Chart} {H : Diagram} {N : ℕ}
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
    (htf : t < (cf.val : ℤ)) (hst : (χ.ω.width : ℤ) - s < ct.val) (hlt : ct.val < cf.val) :
    ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U))
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat (χ.ω.width + 1))
          0 ⟨χ.ω.width - ct.val, by have := cf.isLt; omega⟩ := by
  classical
  intro U hU hcN hwN hspanU hprime P hP cS hne
  have hGr : (cellProfile (rotate (χ.ω.compose χ.D))).2.xi 0 = ((N + 1 : ℕ) : ℤ) :=
    (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true).top
  obtain ⟨r, y, hrS, hyS, hr0, hy0, hrs, hys, hspec⟩ := mixed_owner_spec_turned hχ hW hc hI hph ht0
      hF hNF
    hFTop hH hs hNH hHTop hAE hcut hcutr hcf hct htf hst hlt U hU hcN hwN hspanU hprime
  obtain ⟨r', y', hrS', hyS', -, -, -, -, hrd'⟩ := mixed_source_owner_data_turned hχ hW hc hI hph
      ht0 hF
    hNF hFTop hGr hAE hcut hcutr hcf hct htf hst hlt
  have hrow := mixed_pivot_row0_above_sites hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
      hcut
    hcutr hcf hct htf hst
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcf0 := hct.pos
  have hcfw := hct.lt
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have hfit : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hd0 : 0 < w - ct.val := by omega
  have hdw : w - ct.val < w + 1 := by omega
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram (span χ.D) p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have hcuts : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p ∧
        HasPhysicalSquareCutBefore D.diagram (p + (w + 1)) := by
    intro D hD
    refine ⟨by simpa using (hGrid D hD).1 1 (by omega) (by omega), ?_⟩
    have := (hGrid D hD).2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have hm : ∀ τ : Bool, h τ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro τ; cases τ <;> simp
  have hms : ∀ τ : Bool, f τ ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)) := by
    intro τ; cases τ <;> simp
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have win : ∀ (R : NoTailRead N) (a : ℕ) (hb : a + (w + 1) ≤ N + 1),
      noTailWindow R a (w + 1) = R.Q.submatrix (strideWindow hb) (strideWindow hb) :=
    fun R a hb => dite_eq_left hb
  -- the first rows of the mate bands above the terminal span
  have hrowh : ∀ τ : Bool, ∀ b : Fin (w + 1), w - ct.val < b.val →
      noTailWindow (h τ) p (w + 1) 0 b = 0 := by
    intro τ b hb
    have hb' : max (χ.ω.width - cf.val) (χ.ω.width - ct.val) < b.val := by omega
    have := hrow 1 le_rfl (by omega) b hb'
    cases τ
    · have h1 := this.1
      rwa [show oneTailBand (h false) p w 1 = noTailWindow (h false) p (w + 1) from band1 _] at h1
    · have h1 := this.2
      rwa [show oneTailBand (h true) p w 1 = noTailWindow (h true) p (w + 1) from band1 _] at h1
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hfR : ∀ τ : Bool, IsConnectedSkew (f τ).diagram := by
    intro τ; cases τ
    · simpa [f, oneTailOriginalRead] using hF
    · simpa [f, oneTailOriginalRead] using isConnectedSkew_rotate hF
  let iS : Fin (N + 1) := strideWindow hfit 0
  let jS : Fin (N + 1) := strideWindow hfit ⟨w - ct.val, hdw⟩
  have hi : 0 < iS.val := by change 0 < p + 0; omega
  have hij : iS.val < jS.val := by change p + 0 < p + (w - ct.val); omega
  have hjv : jS.val = iS.val + (w - ct.val) := by change p + (w - ct.val) = p + 0 + _; omega
  have hEraw : ∀ τ : Bool, noTailWindow (h τ) p (w + 1) 0 ⟨w - ct.val, hdw⟩ =
      ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    band_first_row_entry_eq_raw (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 hdw (hrowh τ)
  have hrowraw : ∀ τ : Bool, ∀ b : Fin (N + 1), jS < b → ordinaryPrivateRaw (h τ) iS b = 0 :=
    fun τ b hb => raw_row_beyond (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 (hrowh τ) b
      (by rw [Fin.lt_def] at hb; change p + (w - ct.val) < b.val at hb; omega)
  have hcutI : ∀ τ : Bool, HasPhysicalSquareCutBefore (h τ).diagram iS.val :=
    fun τ => (hcuts _ (hm τ)).1
  -- the source: the forward corner at the offset vanishes and the turned first row is `y`
  have hyy : ∀ b, y b = y' b := fun b => by
    have e1 := congrFun (congrFun hyS 0) b
    have e2 := congrFun (congrFun hyS' 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1 e2
    rw [← e1, ← e2]
  have e1f : ∀ b : Fin (w + 1), noTailWindow (f false) p (w + 1) 0 b = r b := by
    intro b
    have e1 := congrFun (congrFun hrS 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1
    have h1 : noTailWindow (f false) p (w + 1) = padWin (padSource (cellProfile (χ.ω.compose
        χ.D)).2 hFTop false) p w := by
      have := (band1 (f false)).symm.trans (padWin_eq_band_false hF hNF hFTop (show 1 * p + (w + 1)
          ≤ N + 1 by omega)).symm
      rw [Nat.one_mul] at this
      exact this
    have hz := hr0 b
    rw [h1]
    linear_combination e1 + hz
  have e1t : ∀ b : Fin (w + 1), noTailWindow (f true) p (w + 1) 0 b = y b := by
    intro b
    have e1 := congrFun (congrFun hyS 0) b
    simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.single_eq_same, one_mul] at e1
    have h1 : noTailWindow (f true) p (w + 1) = padWin (padSource (cellProfile (χ.ω.compose χ.D)).2
        hFTop true) p w := by
      have := (band1 (f true)).symm.trans (padWin_eq_band_true hF hNF hFTop (show 1 * p + (w + 1) ≤
          N + 1 by omega)).symm
      rw [Nat.one_mul] at this
      exact this
    have hz := hy0 b
    rw [h1]
    linear_combination e1 + hz
  have hrows : ∀ b : Fin (w + 1), w - ct.val < b.val → noTailWindow (f false) p (w + 1) 0 b = 0 :=
      by
    intro b hb
    rw [e1f b]; exact hrs b hb
  have hst0 : noTailWindow (f true) p (w + 1) 0 ⟨w - ct.val, hdw⟩ = 0 := by
    rw [e1t, hyy, hrd' _ rfl]
  have hZpair : noTailWindow (h false) p (w + 1) 0 ⟨w - ct.val, hdw⟩ +
      noTailWindow (h true) p (w + 1) 0 ⟨w - ct.val, hdw⟩ =
      noTailWindow (f false) p (w + 1) 0 ⟨w - ct.val, hdw⟩ := by
    have hP : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
        noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
      rw [win _ p hfit, win _ p hfit, win _ p hfit, win _ p hfit]
      exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
        X.submatrix (strideWindow hfit) (strideWindow hfit)) hEq
    have e := congrFun (congrFun hP 0) ⟨w - ct.val, hdw⟩
    simp only [Matrix.add_apply] at e
    rw [e, hst0, add_zero]
  have hζraw : noTailWindow (f false) p (w + 1) 0 ⟨w - ct.val, hdw⟩ =
      ordinaryPrivateRaw (f false) iS jS :=
    band_first_row_entry_eq_raw (f false) hfit (hcuts _ (hms false)).1 (hcuts _ (hms false)).2 hdw
      hrows
  -- the turned source corner is a placed copy of the terminal prime
  have hspanU' : CornerGluing.span U = w - ct.val := hspanU
  have h1b : 1 * p < N + 1 := by omega
  have h2b : 1 * p + (w - ct.val) < N + 1 := by omega
  obtain ⟨-, -, -, -, cU, hbits⟩ := hspec
  obtain ⟨-, hrest⟩ := hbits h1b h2b
  obtain ⟨zmf, zmt, zsf, zst, -, -, hzsf, hzst, -, -, hsum, -⟩ := hrest ⟨w - ct.val, hdw⟩ rfl
  have hzst0 : zst = 0 := by
    apply private_physical_local_injective cU
    rw [hzst, hyy, hrd' _ rfl, mul_zero, map_zero]
  have hzsf_res : cU.regularResidue zsf = -1 := by
    rw [hzst0, map_zero, add_zero] at hsum
    exact hsum
  have hplU : OrdinaryPlacedPrivatePrime (f false) iS jS (CornerGluing.cellSchur U hU.1) := by
    obtain ⟨z', hz', hr'⟩ := ordinary_private_raw_span_residue cU (f false) (hfR false) iS jS hi
      (by rw [hspanU']; exact hjv)
    have hzz : zsf = z' := by
      apply private_physical_local_injective cU
      rw [hzsf, hz', ← hζraw, e1f]
    rw [← hzz, hzsf_res] at hr'
    by_contra hnp
    rw [if_neg hnp] at hr'
    exact one_ne_zero (neg_eq_zero.mp hr')
  obtain ⟨yreg, hy⟩ := raw_regular_of_placed_distinct cS (f false) (hfR false) iS jS hi _ hplU hne
  -- no placed copy of the prime of `P` at the corner in either reading
  have hnp : ∀ τ : Bool,
      ¬ OrdinaryPlacedPrivatePrime (h τ) iS jS (CornerGluing.cellSchur P hP.1) := by
    intro τ hpl
    have hpl0 := hpl
    obtain ⟨U'', hU'', hπ'', hLast'', -⟩ := hpl0
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    have hspanP : span U'' = CornerGluing.span P :=
      span_eq_of_cellSchur_eq hU'' hP (hπ''.trans hPs.symm)
    have hjP : jS.val = iS.val + CornerGluing.span P := by rw [← hspanP]; exact hLast''
    obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cS (h false) (hhR false) iS jS hi hjP
    obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cS (h true) (hhR true) iS jS hi hjP
    have hsr : ordinaryPrivateRaw (h false) iS jS + ordinaryPrivateRaw (h true) iS jS =
        ordinaryPrivateRaw (f false) iS jS := by
      rw [← hEraw, ← hEraw, ← hζraw]; exact hZpair
    have hsum : zf + zt = selectedBirthMonic cS * yreg := by
      apply private_physical_local_injective cS
      rw [map_add, hzf, hzt, ← mul_add, hsr, map_mul, hy]
    have hres0 : cS.regularResidue (zf + zt) = 0 := by
      rw [hsum, map_mul, selected_birth_monic_residue, zero_mul]
    rw [map_add, hrf, hrt] at hres0
    cases τ
    · rw [if_pos hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h true) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [if_pos hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [if_neg hq, add_zero] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
    · rw [if_pos hpl] at hres0
      by_cases hq : OrdinaryPlacedPrivatePrime (h false) iS jS (CornerGluing.cellSchur P hP.1)
      · rw [if_pos hq] at hres0
        have : (2 : OtherField cS.top) = 0 := by linear_combination -hres0
        exact two_ne_zero this
      · rw [if_neg hq, zero_add] at hres0
        exact one_ne_zero (neg_eq_zero.mp hres0)
  have hreg : ∀ τ : Bool, ∃ z : cS.RegularRing,
      privatePhysicalLocal cS z = ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    raw_regular_of_not_placed cS (h τ) (hhR τ) iS jS hi hij (hcutI τ) (hrowraw τ) (hnp τ)
  obtain ⟨zσ, hzσ⟩ := hreg false
  obtain ⟨zσ', hzσ'⟩ := hreg true
  refine ⟨zσ - zσ', ?_⟩
  rw [Matrix.sub_apply, hEraw false, hEraw true, ← hzσ, ← hzσ', ← map_sub]
  rfl

set_option maxHeartbeats 3200000 in
/-- **The cap-move inputs of the mixed (c) mate, turned owner, from the ceiling and the source start
lists alone.**  The corner regularity is derived (`mixed_corner_regular_turned`); the premises are
`hceil`, `hmid` and the start lists `hLists`, which are not proved for the mixed source. -/
theorem mixed_c_cap_move_inputs_turned_of_lists {χ : Chart} {H : Diagram} {N : ℕ}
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
    (hceil : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 ct
          (Fin.last χ.ω.width) =
        noTailWindow (oneTailOriginalRead H hH hNH σ) 0 (χ.ω.width + 1) ct (Fin.last χ.ω.width))
    (hmid : (χ.ω.width - ct.val) < ct.val → CapDefectMid (oneTailOriginalRead H hH hNH false)
      χ.ω.period.toNat χ.ω.width ct.val (χ.ω.width - ct.val))
    (hLists : ∀ (U : Diagram) (hU : IsConnectedSkew U) (hcN : ct.val < N + 1)
      (hwN : χ.ω.width < N + 1) (hspanU : span U = χ.ω.width - ct.val)
      (hprime : OrdinaryPlacedPrivatePrime (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF true)
        ⟨ct.val, hcN⟩ ⟨χ.ω.width, hwN⟩ (cellSchur U)),
      SourceListsAt U hU (rotate (χ.ω.compose χ.D)) ct.val) :
    ∃ (g₁ g₂ : (PowerSeries CohField)ˣ)
      (Z₁ Z₂ C₁ C₂ : OrdinaryGapBoard (physicalRawMatrix (χ.ω.width + 1))),
      ∃ X Y L I R C : Finset ℤ, X.card = Y.card ∧
          (∀ i ∈ X, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (∀ i ∈ Y, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧
          (∀ i ∈ C, 0 ≤ i ∧ i ≤ (χ.ω.width : ℤ)) ∧ (0 : ℤ) ∉ C ∧
          MixedCapDeletes X Y L I ∧
          MixedCapKeepsRows (mixedReflectFlags (χ.ω.width : ℤ) Y)
            (mixedReflectFlags (χ.ω.width : ℤ) X) R C ∧
          (∀ k, 0 ≤ height X Y k) ∧ (∀ k, 0 ≤ height L I k) ∧ (∀ k, 0 ≤ height R C k) ∧
          mixedFlagWeight L I + mixedFlagWeight R C =
            mixedFlagWeight X Y +
              mixedFlagWeight (mixedReflectFlags (χ.ω.width : ℤ) Y)
                (mixedReflectFlags (χ.ω.width : ℤ) X) + (s - t - (χ.ω.width : ℤ)) 
  
  := by
  exact mixed_c_cap_move_inputs_of_lists_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE
    hM3 hcut hcutr hcf hct htf hst hlt hceil hmid hLists
    (mixed_corner_regular_turned hχ hW hc hI hph ht0 hF hNF hFTop hH hs hNH hHTop hAE hcut hcutr hcf
      hct htf hst hlt)

end SkewRestorationBash
