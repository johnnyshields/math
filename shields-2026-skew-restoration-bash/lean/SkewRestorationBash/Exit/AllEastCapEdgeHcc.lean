/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RawEntryRegular
import SkewRestorationBash.Exit.CapEdgeOccupancy

/-!
# The first-row corner difference is regular away from the terminal prime

At an all-east one-tail entrance, the difference `(Z_σ - Z_{!σ})_{0,d}` of the first-row corner
entries of the two readings of the mate at the first marked band is regular at every selected prime
coordinate of a prime other than the terminal prime.  Each corner is the raw entry at `(p, p + d)`.
At a prime other than the terminal one it has a pole only at the corner of a placed copy of that
prime.  The paired sum of the two corners is the corner of the turned source, which is placed only
at the terminal prime and is regular at every other prime, so the two placed indicators of the
other prime sum to zero and both vanish.

The paper (`subsec:private-suffix-e31`): "At every other such prime the moving coefficient
\(1/\chi_T\) is regular".

Sorry-free.
-/

namespace SkewRestorationBash

open scoped Matrix
open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The first-row entry of a band at the offset `d` is the raw entry when the raw first row vanishes
above `d`. -/
theorem band_first_row_entry_eq_raw {N w p d : ℕ} (R : NoTailRead N) (hfit : p + (w + 1) ≤ N + 1)
    (c₀ : HasPhysicalSquareCutBefore R.diagram p)
    (c₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1))) (hd : d < w + 1)
    (hrow : ∀ b : Fin (w + 1), d < b.val → noTailWindow R p (w + 1) 0 b = 0) :
    noTailWindow R p (w + 1) 0 ⟨d, hd⟩ =
      ordinaryPrivateRaw R (strideWindow hfit 0) (strideWindow hfit ⟨d, hd⟩) := by
  obtain ⟨hg, hwin⟩ := ordinary_private_raw_window R hfit c₀ c₁
  have hvan := raw_first_row_zero R hfit c₀ c₁ hrow
  rw [hwin, normalized_first_row_apply hg, Finset.sum_eq_single ⟨d, hd⟩]
  · have hdiag : (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
        ⟨d, hd⟩ ⟨d, hd⟩ = 1 := by
      change Shields.toeplitzLower _ (w + 1) _ _ = 1
      rw [Shields.toeplitzLower_apply, if_pos le_rfl]
      simpa using hg
    rw [hdiag, mul_one]; rfl
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · have hz : (toeplitzGaugeUnit (w + 1) hg : Matrix (Fin (w + 1)) (Fin (w + 1)) CohField)
          m ⟨d, hd⟩ = 0 := by
        change Shields.toeplitzLower _ (w + 1) _ _ = 0
        rw [Shields.toeplitzLower_apply, if_neg (by exact not_le.mpr hlt)]
      rw [hz, mul_zero]
    · have : (ordinaryPrivateRaw R) (strideWindow hfit 0) (strideWindow hfit m) = 0 :=
        hvan m (by exact hgt)
      change (ordinaryPrivateRaw R) (strideWindow hfit 0) (strideWindow hfit m) * _ = 0
      rw [this, zero_mul]
  · intro h0; exact absurd (Finset.mem_univ _) h0

/-- The raw first row of a window beyond the offset `d` vanishes, also beyond the window. -/
theorem raw_row_beyond {N w p d : ℕ} (R : NoTailRead N) (hfit : p + (w + 1) ≤ N + 1)
    (c₀ : HasPhysicalSquareCutBefore R.diagram p)
    (c₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1)))
    (hrow : ∀ b : Fin (w + 1), d < b.val → noTailWindow R p (w + 1) 0 b = 0) :
    ∀ b : Fin (N + 1), p + d < b.val →
      ordinaryPrivateRaw R (strideWindow hfit 0) b = 0 := by
  intro b hb
  by_cases hbw : b.val < p + (w + 1)
  · have hv := raw_first_row_zero R hfit c₀ c₁ hrow ⟨b.val - p, by omega⟩ (by simp only; omega)
    have e : strideWindow hfit ⟨b.val - p, by omega⟩ = b := Fin.ext (by
      change p + (b.val - p) = b.val; omega)
    rw [e] at hv
    exact hv
  · exact ordinary_private_raw_cut R c₁ _ b (by change p + 0 < p + (w + 1); omega) (by omega)

set_option maxHeartbeats 3200000 in
/-- **The first-row corner difference is regular away from the terminal prime.** -/
theorem all_east_cap_edge_hcc {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU → ∀ (σ : Bool)
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩ := by
  classical
  intro c U hU hspec σ P hP cS hne
  have hspec' := hspec
  obtain ⟨hcR, hstat, hc0, hcw, hspanU, cU, hbits⟩ := hspec'
  obtain ⟨c₁, hcR₁, -, -, hrowAll, -⟩ := mate_first_row_zero_above_terminal_span hχ hW hHH hI hph
    hshort hF hNF hFTop hH hs hNH hHTop hAE
  obtain ⟨c₃, hcR₃, -, -, hXint, -, -, hnf, -, hYsupp, hSrc⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc₁ : c₁ = c := BlockCorner.ReaderStart.unique (hcR₁ hcutF) (hcR hcutF)
  have hcc₃ : c₃ = c := BlockCorner.ReaderStart.unique (hcR₃ hcutF) (hcR hcutF)
  subst hcc₁ hcc₃
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have hfit : p + (w + 1) ≤ N + 1 := by omega
  have hfit0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hd0 : 0 < w - c₃.val := by omega
  have hdw : w - c₃.val < w + 1 := by omega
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
  have hrowh : ∀ τ : Bool, ∀ b : Fin (w + 1), w - c₃.val < b.val →
      noTailWindow (h τ) p (w + 1) 0 b = 0 := by
    intro τ b hb
    have := hrowAll 1 (by omega) (by omega) τ b hb
    rwa [band1] at this
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hfR : ∀ τ : Bool, IsConnectedSkew (f τ).diagram := by
    intro τ; cases τ
    · simpa [f, oneTailOriginalRead] using hF
    · simpa [f, oneTailOriginalRead] using isConnectedSkew_rotate hF
  let iS : Fin (N + 1) := strideWindow hfit 0
  let jS : Fin (N + 1) := strideWindow hfit ⟨w - c₃.val, hdw⟩
  have hi : 0 < iS.val := by change 0 < p + 0; omega
  have hij : iS.val < jS.val := by change p + 0 < p + (w - c₃.val); omega
  have hjv : jS.val = iS.val + (w - c₃.val) := by change p + (w - c₃.val) = p + 0 + _; omega
  have hEraw : ∀ τ : Bool, noTailWindow (h τ) p (w + 1) 0 ⟨w - c₃.val, hdw⟩ =
      ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    band_first_row_entry_eq_raw (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 hdw (hrowh τ)
  have hrowraw : ∀ τ : Bool, ∀ b : Fin (N + 1), jS < b → ordinaryPrivateRaw (h τ) iS b = 0 :=
    fun τ b hb => raw_row_beyond (h τ) hfit (hcuts _ (hm τ)).1 (hcuts _ (hm τ)).2 (hrowh τ) b
      (by rw [Fin.lt_def] at hb; change p + (w - c₃.val) < b.val at hb; omega)
  have hcutI : ∀ τ : Bool, HasPhysicalSquareCutBefore (h τ).diagram iS.val :=
    fun τ => (hcuts _ (hm τ)).1
  -- the source
  have hrows : ∀ b : Fin (w + 1), w - c₃.val < b.val → noTailWindow (f true) p (w + 1) 0 b = 0 := by
    intro b hb
    have e1 := padWin_eq_band_true hF hNF hFTop (show 1 * p + (w + 1) ≤ N + 1 by omega)
    have h1 : oneTailBand (f true) p w 1 0 b = 0 := by
      rw [← e1]; exact hYsupp b hb
    rwa [band1] at h1
  have hsrcF : noTailWindow (f false) p (w + 1) = noTailWindow (f false) 0 (w + 1) := by
    have e1 := padWin_eq_band_false hF hNF hFTop (show 1 * p + (w + 1) ≤ N + 1 by omega)
    have e0 := padWin_eq_band_false hF hNF hFTop (show 0 * p + (w + 1) ≤ N + 1 by omega)
    have h1 := hXint 1 (by omega) (by omega)
    have h1' : oneTailBand (f false) p w 1 = oneTailBand (f false) p w 0 := by
      rw [← e1, ← e0]; exact h1
    have b0 : oneTailBand (f false) p w 0 = noTailWindow (f false) 0 (w + 1) := by
      simp [oneTailBand]
    rw [← band1, h1', b0]
  have hFrow0 : ∀ τ : Bool, ∀ b : Fin (w + 1), noTailWindow (f τ) 0 (w + 1) 0 b = 0 := fun τ b =>
    window_zero_first_row (f τ) hfit0 (by simpa using (hGrid _ (hms τ)).2 0 (by omega)) b
  have hZpair : noTailWindow (h false) p (w + 1) 0 ⟨w - c₃.val, hdw⟩ +
      noTailWindow (h true) p (w + 1) 0 ⟨w - c₃.val, hdw⟩ =
      noTailWindow (f true) p (w + 1) 0 ⟨w - c₃.val, hdw⟩ := by
    have hP : noTailWindow (h false) p (w + 1) + noTailWindow (h true) p (w + 1) =
        noTailWindow (f false) p (w + 1) + noTailWindow (f true) p (w + 1) := by
      rw [win _ p hfit, win _ p hfit, win _ p hfit, win _ p hfit]
      exact congrArg (fun X : Matrix (Fin (N + 1)) (Fin (N + 1)) CohField =>
        X.submatrix (strideWindow hfit) (strideWindow hfit)) hEq
    have e := congrFun (congrFun hP 0) ⟨w - c₃.val, hdw⟩
    simp only [Matrix.add_apply] at e
    rw [e, hsrcF, hFrow0 false, zero_add]
  have hζraw : noTailWindow (f true) p (w + 1) 0 ⟨w - c₃.val, hdw⟩ =
      ordinaryPrivateRaw (f true) iS jS :=
    band_first_row_entry_eq_raw (f true) hfit (hcuts _ (hms true)).1 (hcuts _ (hms true)).2 hdw
      hrows
  -- the turned source corner is a placed copy of the terminal prime
  have hspanU' : CornerGluing.span U = w - c₃.val := hspanU
  have h1b : 1 * p < N + 1 := by omega
  have h2b : 1 * p + (w - c₃.val) < N + 1 := by omega
  obtain ⟨-, hrest⟩ := hbits h1b h2b
  obtain ⟨zmf, zmt, zst, -, -, -, -, hzst, hzst_res⟩ := hrest ⟨w - c₃.val, hdw⟩ rfl
  have hplU : OrdinaryPlacedPrivatePrime (f true) iS jS (CornerGluing.cellSchur U hU.1) := by
    obtain ⟨z', hz', hr'⟩ := ordinary_private_raw_span_residue cU (f true) (hfR true) iS jS hi
      (by rw [hspanU']; exact hjv)
    have hzz : zst = z' := by
      apply private_physical_local_injective cU
      rw [hzst, hz', Nat.one_mul, ← hζraw]
    rw [← hzz, hzst_res] at hr'
    by_contra hnp
    rw [if_neg hnp] at hr'
    exact one_ne_zero (neg_eq_zero.mp hr')
  obtain ⟨y, hy⟩ := raw_regular_of_placed_distinct cS (f true) (hfR true) iS jS hi _ hplU hne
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
    have hsum : zf + zt = selectedBirthMonic cS * y := by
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
  obtain ⟨zσ, hzσ⟩ := hreg σ
  obtain ⟨zσ', hzσ'⟩ := hreg (!σ)
  refine ⟨zσ - zσ', ?_⟩
  rw [Matrix.sub_apply, hEraw σ, hEraw (!σ), ← hzσ, ← hzσ', ← map_sub]
  rfl

end SkewRestorationBash
