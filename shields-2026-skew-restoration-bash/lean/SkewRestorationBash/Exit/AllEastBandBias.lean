/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapEdgeOccupancy
import SkewRestorationBash.Exit.BiasEntryEq
import SkewRestorationBash.Exit.BiasRegularAssembly
import SkewRestorationBash.CapCountsBridge
import SkewRestorationBash.Exit.OccupancyPlacedCount

/-!
# The first-row corner difference of the mate is the cap log-gradient at the terminal span

At an all-east entrance, the difference of the first-row corners `(0, d)`, `d = w - c`, of the first
marked bands of the two readings of the mate is the cap log-gradient of the two actual caps at `d`.
The difference of the two is regular at every selected prime:

* at the terminal prime the two residues agree, since the minus reading carries the prime at no
  first-band corner and the other reading at its corner (the bits sum to one), while its cap count
  exceeds the other's by one;
* at every other prime the corner difference is regular (`all_east_cap_edge_hcc`), the cap
  log-gradient is regular below `d`, and from `d` up it is regular by the premise `hSpanDBalanced` (equal multiplicities).

**Conditional on `hSpanDBalanced`, and not a delivered closer.**  The premise says that the two
cap determinants carry every selected prime of top raw at least `d`, other than the terminal prime,
to the same power.  Nothing in the tree proves it: the start-list and exact-count theorems are
stated at a prime with a start at `c`.  Any result built on `all_east_band_bias` inherits it.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- The corner bit of the first row at the second grid site is the seat bit at `(p, p + d)`. -/
theorem occBit_one_corner {N : ℕ} (R : NoTailRead N) (π : Lambda) (p d : ℕ) :
    occBit R p d π 1 d = seatBit R p (p + d) π := by
  unfold occBit
  simp

set_option maxHeartbeats 6400000 in
/-- **The bias at the terminal span, conditional on `hSpanDBalanced`.**
Superseded for the exit: `all_east_private_input` needs only the average gradient, not this identification. -/
theorem all_east_band_bias {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hSpanDBalanced : ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU →
      ∀ (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1))
        (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP), χ.ω.width - c.val ≤ cS.top.val →
        CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
        ∀ (rK rL : ℕ) (K' L' : Lambda),
          capRational (((OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard.mapBy
            (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
            (one_tail_raw_before_pole_map χ.ω.width)).toBias.coherentDet) =
              CornerGluing.cellSchur P hP.1 ^ rK * K' →
          ¬ CornerGluing.cellSchur P hP.1 ∣ K' →
          capRational (((OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard.mapBy
            (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
            (one_tail_raw_before_pole_map χ.ω.width)).toBias.coherentDet) =
              CornerGluing.cellSchur P hP.1 ^ rL * L' →
          ¬ CornerGluing.cellSchur P hP.1 ∣ L' → rK = rL) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ∀ (hd₀ : HasPhysicalSquareCutBefore H (χ.ω.width + 1))
        (hd₁ : HasPhysicalSquareCutBefore (rotate H) (χ.ω.width + 1)),
        (noTailWindow (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat (χ.ω.width + 1) -
            noTailWindow (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat
              (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩ =
          capLogGradient (OneTailActualCap.ofCut H χ.ω.width hd₀).physicalBoard
            (OneTailActualCap.ofCut (rotate H) χ.ω.width hd₁).physicalBoard
            ⟨χ.ω.width - c.val, by omega⟩ := by
  classical
  obtain ⟨c, U, hU, hspec, σ, h1, h0, hmon, hmax, hcor0⟩ :=
    mate_occupancy_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  have hex := mate_exact_of_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec σ h1 hmon
  refine ⟨c, U, hU, hspec, fun hd₀ hd₁ => ?_⟩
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
  have hcc := all_east_cap_edge_hcc hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  let p := χ.ω.period.toNat
  let w := χ.ω.width
  let h := oneTailOriginalRead H hH hNH
  have hN : N + 1 = span χ.D * p + w := hNF.symm.trans hFspan
  have h2p : 2 * p ≤ span χ.D * p := Nat.mul_le_mul_right p hM
  have hpos : 0 < p := by omega
  have hfit : p + (w + 1) ≤ N + 1 := by omega
  have hd0 : 0 < w - c₁.val := by omega
  have hdw : w - c₁.val < w + 1 := by omega
  have hGrid : ∀ τ : Bool, OrdinaryRibbonGridCuts (h τ).diagram (span χ.D) p w := by
    intro τ; cases τ
    · exact cH
    · exact cHr
  have hcuts : ∀ τ : Bool, HasPhysicalSquareCutBefore (h τ).diagram p ∧
      HasPhysicalSquareCutBefore (h τ).diagram (p + (w + 1)) := by
    intro τ
    refine ⟨by simpa using (hGrid τ).1 1 (by omega) (by omega), ?_⟩
    have := (hGrid τ).2 1 (by omega)
    rwa [show 1 * p + w + 1 = p + (w + 1) by omega] at this
  have band1 : ∀ R : NoTailRead N, oneTailBand R p w 1 = noTailWindow R p (w + 1) := by
    intro R; simp [oneTailBand]
  have hrowh : ∀ τ : Bool, ∀ b : Fin (w + 1), w - c₁.val < b.val →
      noTailWindow (h τ) p (w + 1) 0 b = 0 := by
    intro τ b hb
    have := hrowAll 1 (by omega) (by omega) τ b hb
    rwa [band1] at this
  have hhR : ∀ τ : Bool, IsConnectedSkew (h τ).diagram := by
    intro τ; cases τ
    · simpa [h, oneTailOriginalRead] using hH
    · simpa [h, oneTailOriginalRead] using isConnectedSkew_rotate hH
  -- the two readings carry the diagrams `H` and `rotate H`
  have hdiag0 : (h false).diagram = H := rfl
  have hdiag1 : (h true).diagram = rotate H := rfl
  let iS : Fin (N + 1) := strideWindow hfit 0
  let jS : Fin (N + 1) := strideWindow hfit ⟨w - c₁.val, hdw⟩
  have hi : 0 < iS.val := by change 0 < p + 0; omega
  have hjv : jS.val = iS.val + (w - c₁.val) := by
    change p + (w - c₁.val) = p + 0 + _; omega
  have hEraw : ∀ τ : Bool, noTailWindow (h τ) p (w + 1) 0 ⟨w - c₁.val, hdw⟩ =
      ordinaryPrivateRaw (h τ) iS jS := fun τ =>
    band_first_row_entry_eq_raw (h τ) hfit (hcuts τ).1 (hcuts τ).2 hdw (hrowh τ)
  -- the cap cuts
  have hw₁ : HasPhysicalSquareCutBefore (h false).diagram (w + 1) := hd₀
  have hw₂ : HasPhysicalSquareCutBefore (h true).diagram (w + 1) := hd₁
  -- the terminal span is the span of every selected coordinate of the terminal cell function
  have hspanP : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P),
      CornerGluing.cellSchur P hP.1 = CornerGluing.cellSchur U hU.1 →
        CornerGluing.span P = w - c₁.val := by
    intro P hP hPU
    have h2 := congrArg polynomialSpan hPU
    rw [CornerGluing.polynomialSpan_cellSchur hP,
      CornerGluing.polynomialSpan_cellSchur (show CornerGluing.IsConnectedSkew U from hU)] at h2
    exact h2.trans hspanU
  have key := band_diff_eq_cap_gradient (h false) (h true) hfit (hcuts false).1 (hcuts false).2
    (hcuts true).1 (hcuts true).2 hdw hd0 (hrowh false) (hrowh true) hw₁ hw₂
  refine key ?_
  refine bias_regular_everywhere (d := w - c₁.val) (CornerGluing.cellSchur U hU.1) ?_ ?_ ?_ ?_
  · -- regular first quantity away from the terminal prime
    intro P hP cS hne
    exact hcc c₁ U hU hspec false P hP cS hne
  · intro P hP cS hlt
    exact cap_log_gradient_regular_of_top_lt hd₀ hd₁ ⟨w - c₁.val, hdw⟩ hd0 cS (by
      have : cS.top.val < w - c₁.val := hlt
      exact this)
  · intro P hP cS hge hne
    exact cap_log_gradient_regular_of_eq_mult hd₀ hd₁ ⟨w - c₁.val, hdw⟩ hd0 cS
      (hSpanDBalanced c₁ U hU hspec hd₀ hd₁ P hP cS hge hne)
  · -- the residue match at the terminal prime
    intro P hP cS hPU
    have hsp : CornerGluing.span P = w - c₁.val := hspanP P hP hPU
    have hjP : jS.val = iS.val + CornerGluing.span P := by rw [hsp]; exact hjv
    obtain ⟨zf, hzf, hrf⟩ := ordinary_private_raw_span_residue cS (h false) (hhR false) iS jS hi hjP
    obtain ⟨zt, hzt, hrt⟩ := ordinary_private_raw_span_residue cS (h true) (hhR true) iS jS hi hjP
    -- the cap side
    have hK0 := cap_fixUnit_ne_zero (OneTailActualCap.ofCut H w hd₀).physicalBoard
    have hL0 := cap_fixUnit_ne_zero (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard
    have hitop : cS.top.val = (⟨w - c₁.val, hdw⟩ : Fin (w + 1)).val := by
      rw [cS.span_eq]; exact hsp
    obtain ⟨rK, rL, K', L', zy, hK, hKn, hL, hLn, hzy, hry⟩ :=
      cap_log_gradient_local cS _ _ hK0 hL0 ⟨w - c₁.val, hdw⟩ hitop
    have hBw : CornerGluing.span P ≤ w := by omega
    obtain ⟨hrK, hrL⟩ := cap_exponents_eq_placed hH hNH hd₀ hd₁ (P := P) (hP := hP) hBw hK hKn hL hLn
    -- the occupancy counts are the placed counts
    have hπS : SkewGluing.cellSchur U = CornerGluing.cellSchur P hP.1 :=
      (SkewRibbonPeriod.cellSchur_eq_corner hU).trans hPU.symm
    have hspanS : ∀ U' : Diagram, IsConnectedSkew U' →
        SkewGluing.cellSchur U' = CornerGluing.cellSchur P hP.1 → span U' = w - c₁.val := by
      intro U' hU' hUπ
      have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
        SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
      have := span_eq_of_cellSchur_eq hU' hP (hUπ.trans hPs.symm)
      rw [this]; exact hsp
    have hocc : ∀ τ : Bool, occCount (h τ) p (w - c₁.val) (CornerGluing.cellSchur P hP.1) w 0 =
        (placedCount (h τ) (CornerGluing.cellSchur P hP.1) (w - CornerGluing.span P) : ℤ) := by
      intro τ
      rw [hsp]
      exact occCount_zero_eq_placedCount (h τ) p w (w - c₁.val) _ (by omega) hspanS
    have hrKz : (rK : ℤ) = occCount (h false) p (w - c₁.val) (CornerGluing.cellSchur P hP.1) w 0 := by
      rw [hocc false, hrK]
    have hrLz : (rL : ℤ) = occCount (h true) p (w - c₁.val) (CornerGluing.cellSchur P hP.1) w 0 := by
      rw [hocc true, hrL]
    have hexP : occCount (h σ) p (w - c₁.val) (CornerGluing.cellSchur P hP.1) w 0 =
        occCount (h (!σ)) p (w - c₁.val) (CornerGluing.cellSchur P hP.1) w 0 + 1 := by
      rw [← hπS]; exact hex
    -- the first-band corner bits
    have h1b : 1 * p < N + 1 := by omega
    have h2b : 1 * p + (w - c₁.val) < N + 1 := by omega
    have hiS : iS = ⟨1 * p, h1b⟩ := Fin.ext (by change p + 0 = 1 * p; omega)
    have hjS : jS = ⟨1 * p + (w - c₁.val), h2b⟩ :=
      Fin.ext (by change p + (w - c₁.val) = 1 * p + (w - c₁.val); omega)
    obtain ⟨hbsum, -⟩ := hbits h1b h2b
    rw [← hiS, ← hjS, hπS] at hbsum
    have hbσ : placedBit (h σ) iS jS (CornerGluing.cellSchur P hP.1) = 0 := by
      have hM1 : 1 ≤ span χ.D := le_trans (by norm_num) hM
      have hc := hcor0 1 hM1
      rw [occBit_one_corner, hπS] at hc
      rw [placedBit_eq_seatBit (h σ) p (p + (w - c₁.val)) (by omega) (by omega) (CornerGluing.cellSchur P hP.1) iS jS
        (by change p + 0 = p; omega) (by change p + (w - c₁.val) = _; omega)]
      exact hc
    -- the residues of the two raw corners
    have hrf' : cS.regularResidue zf =
        -((placedBit (h false) iS jS (CornerGluing.cellSchur P hP.1) : ℤ) : OtherField cS.top) := by
      rw [hrf]; unfold placedBit; split_ifs <;> simp
    have hrt' : cS.regularResidue zt =
        -((placedBit (h true) iS jS (CornerGluing.cellSchur P hP.1) : ℤ) : OtherField cS.top) := by
      rw [hrt]; unfold placedBit; split_ifs <;> simp
    have hbsum' : placedBit (h false) iS jS (CornerGluing.cellSchur P hP.1) +
        placedBit (h true) iS jS (CornerGluing.cellSchur P hP.1) = 1 := hbsum
    have hInt : placedBit (h true) iS jS (CornerGluing.cellSchur P hP.1) -
        placedBit (h false) iS jS (CornerGluing.cellSchur P hP.1) = (rK : ℤ) - rL := by
      cases σ
      · simp only [Bool.not_false] at hexP hbσ
        omega
      · simp only [Bool.not_true] at hexP hbσ
        omega
    have hres : cS.regularResidue (zf - zt - zy) = 0 := by
      rw [map_sub, map_sub, hrf', hrt', hry]
      have := congrArg (Int.cast : ℤ → OtherField cS.top) hInt
      push_cast at this
      linear_combination this
    -- the two quantities as images of original-field elements
    obtain ⟨Nx, m, cx, qx, hqx, hdetx, hselx, hwdx, hwNx, hnzx, hxe⟩ :=
      band_diff_form (h false) (h true) hfit (hcuts false).1 (hcuts false).2
        (hcuts true).1 (hcuts true).2 hdw (hrowh false) (hrowh true)
    obtain ⟨cg, pg, Ng, Dg, m', hpg, hdetg, hselg, hwdg, hwNg, hnzg, hye⟩ :=
      cap_log_gradient_form hw₁ hw₂ ⟨w - c₁.val, hdw⟩ hd0
    have hxa : positiveRawEmbedding (originalMap Nx /
          originalMap ((properJT (h false)).det * (properJT (h true)).det) -
        originalMap Ng / originalMap Dg) =
        (noTailWindow (h false) p (w + 1) - noTailWindow (h true) p (w + 1)) 0 ⟨w - c₁.val, hdw⟩ -
          capLogGradient (OneTailActualCap.ofCut (h false).diagram w hw₁).physicalBoard
            (OneTailActualCap.ofCut (h true).diagram w hw₂).physicalBoard ⟨w - c₁.val, hdw⟩ := by
      rw [map_sub, ← hxe, ← hye]
    have hloc : privatePhysicalLocal cS (zf - zt - zy) = privatePhysicalLocal cS (selectedBirthMonic cS) *
        ((noTailWindow (h false) p (w + 1) - noTailWindow (h true) p (w + 1)) 0 ⟨w - c₁.val, hdw⟩ -
          capLogGradient (OneTailActualCap.ofCut (h false).diagram w hw₁).physicalBoard
            (OneTailActualCap.ofCut (h true).diagram w hw₂).physicalBoard
            ⟨w - c₁.val, hdw⟩) := by
      rw [map_sub, map_sub, hzf, hzt, hzy, Matrix.sub_apply, hEraw false, hEraw true]
      rw [mul_sub, mul_sub]
      rfl
    obtain ⟨z', hz'⟩ := regular_of_residue_zero cS (originalMap Nx /
          originalMap ((properJT (h false)).det * (properJT (h true)).det) -
        originalMap Ng / originalMap Dg) (zf - zt - zy) (by
      apply positiveRawEmbedding.injective
      rw [map_mul, hxa]
      exact hloc) hres
    exact ⟨z', by rw [hz', hxa]⟩

end SkewRestorationBash
