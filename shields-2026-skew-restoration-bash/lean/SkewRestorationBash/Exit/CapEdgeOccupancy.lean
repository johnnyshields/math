/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailCapOccupancy
import SkewRestorationBash.Exit.OneTailFirstEdgeEAN
import SkewRestorationBash.Exit.OneTailOccupancyCount
import SkewRestorationBash.Exit.OneTailFirstRowResidue
import SkewRestorationBash.Exit.PoleOfEntries
import SkewRestorationBash.Exit.WindowEntryForm
import SkewRestorationBash.Exit.CapEdgeCeiling
import SkewRestorationBash.Exit.AllEastExactOfOriented

/-!
# The minus occupancy is unchanged on the cap-to-first-marked edge

For the all-east one-tail source and its specified mate, let `σ` be the minus reading of
`mate_occupancy_oriented` and `n_j` its occupancy count at grid site `j`.  The first-edge relation
says that the changes of the two readings on the edge `0 → 1` sum to the indicator of the first-row
slot; the half-turn reflects the changes of the other reading into the drops of `σ` on the last
edge.  With the monotonicity of `σ` and the exact count `n_0 = n_M + 1` of the cap occupancies,
the first edge has no drop at all: the occupancy of `σ` at every position is the same at the cap
window and at the first marked window.

From `subsec:private-suffix-e30`: "the true \(c\)-th minus occupancy goes from one at cap 0 to zero
at cap \(M\) ... The one sure loss at \(c\) is therefore the \emph{only} physical minus occupancy
change across all marked sites."

The exact cap counts `n_0 = n_M + 1` come from `mate_exact_of_oriented`.

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewCornerDescent.Matrix
open SkewCoframeRigidity.Coframe (CohField)

set_option maxHeartbeats 1600000 in
/-- **The minus occupancy is unchanged on the first edge.** -/
theorem mate_first_edge_unchanged {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ) :
    ∃ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU ∧
      ∃ σ : Bool,
        (∀ j ≤ span χ.D,
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
            (cellSchur U) j (χ.ω.width - c.val) = 0) ∧
        ∀ i : Fin (χ.ω.width + 1),
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) 1 i.val =
            occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width - c.val)
              (cellSchur U) 0 i.val := by
  classical
  obtain ⟨c, U, hU, hspec, σ, h1, h0, hmin, hmax, hcorner⟩ :=
    mate_occupancy_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE
  refine ⟨c, U, hU, hspec, σ, hcorner, ?_⟩
  have hex := mate_exact_of_oriented hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec σ h1 hmin
  obtain ⟨hM, hw, hwp, hFspan, hHspan, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
  have hspec' := hspec
  obtain ⟨-, -, hc0, hcw, -⟩ := hspec'
  have hrel : (oneTailOriginalRead H hH hNH (!σ)).diagram =
      rotate (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simp [oneTailOriginalRead]
    · simp [oneTailOriginalRead, rotate_rotate]
  have hcσ : IsConnectedSkew (oneTailOriginalRead H hH hNH σ).diagram := by
    cases σ
    · simpa [oneTailOriginalRead] using hH
    · simpa [oneTailOriginalRead] using isConnectedSkew_rotate hH
  have hspσ : span (oneTailOriginalRead H hH hNH σ).diagram = N + 1 := by
    cases σ
    · simpa [oneTailOriginalRead] using hNH
    · simpa [oneTailOriginalRead, span_rotate] using hNH
  have hd0 : 0 < χ.ω.width - c.val := by omega
  have hdw : χ.ω.width - c.val < χ.ω.width := by omega
  have eF := mate_first_edge_ean hχ hW hHH hI hph hshort hF hNF hFTop hH hs hNH hHTop hAE c U hU
    hspec
  -- the pair relation on the first edge, in terms of the oriented reading
  have hpair : ∀ i : Fin (χ.ω.width + 1),
      (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) 1 i.val -
          occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
            c.val) (cellSchur U) 0 i.val) +
        (occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) 1 i.val -
          occBit (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
            c.val) (cellSchur U) 0 i.val) =
      if i.val = (χ.ω.width - c.val) then 1 else 0 := by
    intro i
    have h := eF.2 i
    rw [← occBit_first_edge, ← occBit_first_edge] at h
    cases σ
    · simpa using h
    · simp only [Bool.not_true] at *
      linarith
  have hsum : (occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
    c.val) (cellSchur U) χ.ω.width 1 -
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) χ.ω.width 0) +
      (occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width 1 -
        occCount (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) χ.ω.width 0) = 1 := by
    unfold occCount
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun i hi => ?_)]
    · rw [Finset.sum_ite_eq' (Finset.range (χ.ω.width + 1)) (χ.ω.width - c.val) (fun _ => (1 : ℤ))]
      simp [show (χ.ω.width - c.val) < χ.ω.width + 1 by omega]
    · have := hpair ⟨i, Finset.mem_range.mp hi⟩
      simpa using this
  have hr1 := occCount_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
    (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw (j := 1) (by omega)
  have hr0 := occCount_reflect (oneTailOriginalRead H hH hNH σ) (oneTailOriginalRead H hH hNH (!σ))
    (cellSchur U) hrel hcσ hspσ hN hM hwp hd0 hdw (j := 0) (by omega)
  rw [Nat.sub_zero] at hr0
  -- monotone chain
  have hchain : ∀ (k j : ℕ), j + k ≤ (span χ.D) → ∀ i : Fin (χ.ω.width + 1),
      occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) (j + k) i.val ≤
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) j i.val := by
    intro k
    induction k with
    | zero => intro j _ i; exact le_rfl
    | succ k ih =>
      intro j hjk i
      exact (hmin (j + k) (by omega) i).trans (ih j (by omega) i)
  have hcount_le : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → j₂ ≤ (span χ.D) →
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width j₂ ≤
        occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) χ.ω.width j₁ := by
    intro j₁ j₂ hj hj₂
    unfold occCount
    refine Finset.sum_le_sum fun i hi => ?_
    have := hchain (j₂ - j₁) j₁ (by omega) ⟨i, Finset.mem_range.mp hi⟩
    rwa [show j₁ + (j₂ - j₁) = j₂ by omega] at this
  have a1 := hcount_le 0 1 (by omega) (by omega)
  have a2 := hcount_le 1 ((span χ.D) - 1) (by omega) (by omega)
  have a3 := hcount_le ((span χ.D) - 1) (span χ.D) (by omega) le_rfl
  rw [hr1, hr0] at hsum
  have hzero : occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
    c.val) (cellSchur U) χ.ω.width 1 =
      occCount (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) χ.ω.width 0 := by
    have hM0 : (span χ.D) - 1 + 1 = (span χ.D) := by omega
    omega
  -- pointwise
  have hnn : ∀ i ∈ Finset.range (χ.ω.width + 1),
      0 ≤ occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) 0 i -
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) 1 i := by
    intro i hi
    have := hmin 0 (by omega) ⟨i, Finset.mem_range.mp hi⟩
    simp only at this
    linarith
  have hsz : ∑ i ∈ Finset.range (χ.ω.width + 1),
      (occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
        c.val) (cellSchur U) 0 i -
        occBit (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width -
          c.val) (cellSchur U) 1 i) = 0 := by
    rw [Finset.sum_sub_distrib]
    unfold occCount at hzero
    linarith
  intro i
  have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsz i.val (Finset.mem_range.mpr i.isLt)
  linarith

/-- **The offset-`d` entry of the change from the cap window to the first window, at the selected
prime.**  Cleared by the monic, the entry in position `(i, i + d)` lies in the local ring with
residue the negative change of the placed-prime indicators of its two corners (the cap window has
no corner in its first row). -/
theorem cap_edge_entry_residue {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {N w p : ℕ} (R : NoTailRead N) (hR : IsConnectedSkew R.diagram)
    (hp : 0 < p) (ha : p + (w + 1) ≤ N + 1) (hfit0 : 0 + (w + 1) ≤ N + 1)
    (a₁ : HasPhysicalSquareCutBefore R.diagram (0 + (w + 1)))
    (b₀ : HasPhysicalSquareCutBefore R.diagram p)
    (b₁ : HasPhysicalSquareCutBefore R.diagram (p + (w + 1)))
    (hcut : BalancedPrivateUpperCut (CornerGluing.span D)
      (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)))
    (i j : Fin (w + 1)) (hij : j.val = i.val + CornerGluing.span D) :
    ∃ z : c.RegularRing, privatePhysicalLocal c z =
        privatePhysicalLocal c (selectedBirthMonic c) *
          (noTailWindow R p (w + 1) - noTailWindow R 0 (w + 1)) i j ∧
      c.regularResidue z =
        -((placedBit R (strideWindow ha i) (strideWindow ha j) (CornerGluing.cellSchur D hD.1) -
            (if i = 0 then 0 else placedBit R (strideWindow hfit0 i) (strideWindow hfit0 j)
              (CornerGluing.cellSchur D hD.1)) : ℤ) : OtherField c.top) := by
  have cut0 : HasPhysicalSquareCutBefore R.diagram 0 := fun i =>
    ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩
  obtain ⟨-, hd⟩ := ordinary_balanced_actual_raw_diagonal R hfit0 ha cut0 a₁ b₀ b₁ hcut
  rw [hd i j hij]
  by_cases hi : i = 0
  · subst hi
    have hz : ordinaryPrivateRaw R (strideWindow hfit0 0) (strideWindow hfit0 j) = 0 :=
      ordinaryPrivateRaw_row_zero R _
    obtain ⟨z, hz1, hz2⟩ := ordinary_private_raw_span_residue c R hR (strideWindow ha 0)
      (strideWindow ha j) (by change 0 < p + 0; omega)
      (by change p + j.val = p + (0 : Fin (w + 1)).val +
        _; simp only [Fin.val_zero] at hij ⊢; omega)
    refine ⟨z, ?_, ?_⟩
    · simp only [Matrix.sub_apply, Matrix.submatrix_apply]
      rw [hz, sub_zero]; exact hz1
    · rw [hz2]
      simp only [ite_true, sub_zero]
      unfold placedBit
      by_cases a : OrdinaryPlacedPrivatePrime R (strideWindow ha 0) (strideWindow ha j)
          (CornerGluing.cellSchur D hD.1) <;> simp [a]
  · have := raw_pair_residue c R hR (strideWindow hfit0 i) (strideWindow hfit0 j)
      (strideWindow ha i) (strideWindow ha j)
      (by change 0 < 0 +
        i.val; exact Nat.pos_of_ne_zero (fun h0 => hi (Fin.ext (by simpa using h0))))
      (by change 0 < p + i.val; omega)
      (by change 0 + j.val = 0 + i.val + _; omega) (by change p + j.val = p + i.val + _; omega)
    obtain ⟨z, hz1, hz2⟩ := this
    refine ⟨z, ?_, ?_⟩
    · simpa using hz1
    · rw [hz2]
      simp only [hi, ite_false]

/-- A placed-prime indicator at two window seats is the seat bit at their positions. -/
theorem placedBit_eq_seatBit {N : ℕ} (R : NoTailRead N) (x y : ℕ) (hx : x < N + 1) (hy : y < N + 1)
    (π : Lambda) (X Y : Fin (N + 1)) (hX : X.val = x) (hY : Y.val = y) :
    placedBit R X Y π = seatBit R x y π := by
  unfold seatBit
  rw [dif_pos ⟨hx, hy⟩]
  have e1 : X = ⟨x, hx⟩ := Fin.ext hX
  have e2 : Y = ⟨y, hy⟩ := Fin.ext hY
  rw [e1, e2]

set_option maxHeartbeats 1600000 in
/-- **The pole facts on the cap edge.**  With the exact cap counts and the regularity of the
first-row coefficient away from the terminal prime, the reading `σ₀` of
`mate_first_edge_unchanged` satisfies the premise `hpole` of `all_east_cap_edge_ceiling`: at the
terminal prime every offset-`d` entry of `Z_{σ₀} - I_{σ₀}` is regular, since its residue is the
negative change of the occupancy, which vanishes on the first edge; at every other prime the
first-row coefficient `hcc` is regular. -/
theorem all_east_cap_edge_pole {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hFTop : (cellProfile (χ.ω.compose χ.D)).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hHTop : (cellProfile H).2.xi 0 = ((N + 1 : ℕ) : ℤ))
    (hAE : OneTailAllEast χ)
    (hcc : ∀ (c : Fin (χ.ω.width + 1)) (U : Diagram) (hU : IsConnectedSkew U),
      FirstRowSpec hF hNF hH hNH hHTop c U hU → ∀ (σ : Bool)
      (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP),
      CornerGluing.cellSchur P hP.1 ≠ CornerGluing.cellSchur U hU.1 →
      ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) :
    ∀ c : Fin (χ.ω.width + 1),
      (∀ hcF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1),
        BlockCorner.ReaderStart (OneTailActualCap.ofCut _ χ.ω.width hcF) c) →
      0 < c.val → c.val < χ.ω.width → ∃ σ₀ : Bool,
      ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
        (cS : SelectedCoordinate P hP),
      (∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
        (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
          noTailWindow (oneTailOriginalRead H hH hNH (!σ₀)) χ.ω.period.toNat
            (χ.ω.width + 1)) 0 ⟨χ.ω.width - c.val, by omega⟩) ∨
        ∀ i k : Fin (χ.ω.width + 1), k.val = i.val + (χ.ω.width - c.val) →
          ∃ z, positiveRawEmbedding (cS.regularEmbedding z) =
            (noTailWindow (oneTailOriginalRead H hH hNH σ₀) χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow (oneTailOriginalRead H hH hNH σ₀) 0 (χ.ω.width + 1)) i k := by
  classical
  intro c hcR hc0 hcw
  obtain ⟨c₁, U, hU, hspec, σ, hcorner, hunch⟩ := mate_first_edge_unchanged hχ hW hHH hI hph hshort
    hF hNF hFTop hH hs hNH hHTop hAE
  obtain ⟨hM, hw0, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hcutF : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1) := by
    simpa only [Nat.zero_mul, Nat.zero_add] using cF.2 0 (by omega)
  have hcc₁ : c₁ = c := BlockCorner.ReaderStart.unique (hspec.1 hcutF) (hcR hcutF)
  subst hcc₁
  refine ⟨σ, fun P hP cS => ?_⟩
  by_cases hπ : CornerGluing.cellSchur P hP.1 = CornerGluing.cellSchur U hU.1
  · right
    intro i k hik
    obtain ⟨c₂, hcR₂, -, -, hst⟩ := mate_band_stationary_above hχ hW hHH hI hph hshort hF hNF
      hFTop hH hs hNH hHTop hAE
    have hcc₂ : c₂ = c₁ := BlockCorner.ReaderStart.unique (hcR₂ hcutF) (hspec.1 hcutF)
    subst hcc₂
    have hspanU : CornerGluing.span U = χ.ω.width - c₂.val := hspec.2.2.2.2.1
    have hspan : CornerGluing.span P = χ.ω.width - c₂.val := by
      have hp' : CornerGluing.cellSchur P hP.1 = SkewGluing.cellSchur U :=
        hπ.trans (SkewRibbonPeriod.cellSchur_eq_corner hU).symm
      have h2 := congrArg polynomialSpan hp'
      rw [CornerGluing.polynomialSpan_cellSchur hP, SkewRibbonPeriod.cellSchur_eq_corner hU,
        CornerGluing.polynomialSpan_cellSchur (show CornerGluing.IsConnectedSkew U from hU)] at h2
      exact h2.trans hspanU
    have hN : N + 1 = span χ.D * χ.ω.period.toNat + χ.ω.width := hNF.symm.trans hFspan
    have h2p : 2 * χ.ω.period.toNat ≤ span χ.D * χ.ω.period.toNat :=
      Nat.mul_le_mul_right _ hM
    have hpos : 0 < χ.ω.period.toNat := by omega
    have ha : χ.ω.period.toNat + (χ.ω.width + 1) ≤ N + 1 := by omega
    have hfit0 : 0 + (χ.ω.width + 1) ≤ N + 1 := by omega
    set R := oneTailOriginalRead H hH hNH σ with hRdef
    have hR : IsConnectedSkew R.diagram := by
      cases σ
      · simpa [hRdef, oneTailOriginalRead] using hH
      · simpa [hRdef, oneTailOriginalRead] using isConnectedSkew_rotate hH
    have hg : OrdinaryRibbonGridCuts R.diagram (span χ.D) χ.ω.period.toNat χ.ω.width := by
      cases σ
      · exact cH
      · exact cHr
    have a₁ : HasPhysicalSquareCutBefore R.diagram (0 + (χ.ω.width + 1)) := by
      have := hg.2 0 (by omega)
      rwa [show 0 * χ.ω.period.toNat + χ.ω.width + 1 = 0 + (χ.ω.width + 1) by omega] at this
    have b₀ : HasPhysicalSquareCutBefore R.diagram χ.ω.period.toNat := by
      simpa using hg.1 1 (by omega) (by omega)
    have b₁ : HasPhysicalSquareCutBefore R.diagram (χ.ω.period.toNat + (χ.ω.width + 1)) := by
      have := hg.2 1 (by omega)
      rwa [show 1 * χ.ω.period.toNat + χ.ω.width + 1 = χ.ω.period.toNat + (χ.ω.width + 1) by
        omega] at this
    have hcut : BalancedPrivateUpperCut (χ.ω.width - c₂.val)
        (noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) - noTailWindow R 0 (χ.ω.width + 1)) := by
      intro a b hab
      have := hst 1 (by omega) (by omega) σ a b hab
      have e1 : oneTailBand R χ.ω.period.toNat χ.ω.width 1 =
          noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) := by simp [oneTailBand]
      have e0 : oneTailBand R χ.ω.period.toNat χ.ω.width 0 = noTailWindow R 0 (χ.ω.width + 1) := by
        simp [oneTailBand]
      rw [Matrix.sub_apply, ← e1, ← e0, this, sub_self]
    have hcut' : BalancedPrivateUpperCut (CornerGluing.span P)
        (noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) - noTailWindow R 0 (χ.ω.width + 1)) := by
      rw [hspan]; exact hcut
    have hik' : k.val = i.val + CornerGluing.span P := by rw [hspan]; exact hik
    obtain ⟨z, hz1, hz2⟩ := cap_edge_entry_residue cS R hR hpos ha hfit0 a₁ b₀ b₁ hcut' i k hik'
    have hres : cS.regularResidue z = 0 := by
      rw [hz2]
      have hz0 : ((placedBit R (strideWindow ha i) (strideWindow ha k)
            (CornerGluing.cellSchur P hP.1) -
          (if i = 0 then 0 else placedBit R (strideWindow hfit0 i) (strideWindow hfit0 k)
            (CornerGluing.cellSchur P hP.1)) : ℤ)) = 0 := by
        rw [hπ, ← SkewRibbonPeriod.cellSchur_eq_corner hU]
        have hkN : k.val < N + 1 := by have := k.isLt; omega
        have hiN : i.val < N + 1 := by have := i.isLt; omega
        rw [placedBit_eq_seatBit R (χ.ω.period.toNat + i.val) (χ.ω.period.toNat + k.val)
          (by have := i.isLt; omega) (by have := k.isLt; omega) _ _ _ rfl rfl]
        by_cases hi0 : i = 0
        · subst hi0
          simp only [ite_true, sub_zero]
          have := hcorner 1 (by omega)
          unfold occBit at this
          have hkd : k.val = χ.ω.width - c₂.val := by simpa using hik
          simp only [le_refl, ↓reduceIte, one_ne_zero, Nat.sub_self, add_zero, one_mul] at this
          simpa [hkd] using this
        · simp only [hi0, ite_false]
          rw [placedBit_eq_seatBit R i.val k.val hiN hkN _ _ _ (by change 0 + i.val = i.val; omega)
            (by change 0 + k.val = k.val; omega)]
          have h1 := hunch k
          unfold occBit at h1
          have hdk : χ.ω.width - c₂.val ≤ k.val := by omega
          have hkne : k.val ≠ χ.ω.width - c₂.val := by
            intro h0; apply hi0; apply Fin.ext; simp only [Fin.val_zero]; omega
          simp only [hdk, ↓reduceIte, one_ne_zero, hkne] at h1
          have e : k.val - (χ.ω.width - c₂.val) = i.val := by omega
          rw [e] at h1
          have e2 : 1 * χ.ω.period.toNat + i.val = χ.ω.period.toNat + i.val := by omega
          have e3 : 1 * χ.ω.period.toNat + k.val = χ.ω.period.toNat + k.val := by omega
          rw [e2, e3] at h1
          linarith
      rw [hz0]; simp
    obtain ⟨Num, hNum, -, -⟩ := window_entry_form R (B := χ.ω.width - c₂.val) hfit0 ha
      (fun i => ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩)
      a₁ b₀ b₁ hcut i k hik
    have hz' : cS.regularEmbedding z = cS.regularEmbedding (selectedBirthMonic cS) *
        (originalMap Num / originalMap (properJT R).det) := by
      apply positiveRawEmbedding.injective
      rw [map_mul]
      have h1 : positiveRawEmbedding (cS.regularEmbedding z) =
          positiveRawEmbedding (cS.regularEmbedding (selectedBirthMonic cS)) *
            (noTailWindow R χ.ω.period.toNat (χ.ω.width + 1) -
              noTailWindow R 0 (χ.ω.width + 1)) i k := hz1
      rw [h1, hNum]
    obtain ⟨z', hz''⟩ := regular_of_residue_zero cS _ z hz' hres
    exact ⟨z', by rw [hz'']; exact hNum.symm⟩
  · left
    exact hcc c₁ U hU hspec σ P hP cS hπ

end SkewRestorationBash
