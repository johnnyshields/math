/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.BalancedBirthAssembly
import SkewRestorationBash.CapCountsBridge
import SkewRestorationBash.Exit.BalancedOffsetBirthExtract
import SkewRestorationBash.BalancedExclusionCap
import SkewRestorationBash.SourcePrivateCounts
import SkewRestorationBash.HeadEndStartsProof
import SkewRestorationBash.Exit.OccupancyPlacedCount
import SkewRestorationBash.Exit.PrivatePairCount

/-!
# The product-birth data of a changing prime for the cap log-gradient

`BalancedChangingPrimeBirth` for the cap log-gradient of the two actual caps of the mate, from the
extraction of the changing prime of span `B` (`balanced_offset_birth_counts_of_nonzero`), the
identification of the cap multiplicities with the placed counts (`cap_exponents_eq_placed`) and the
assembly of the two orientations (`balanced_birth_side_of_counts`).

**Open inputs, as hypotheses, with their owners.**
* nothing about the head windows: `OrdinaryCapHeadSuffix` is `ordinary_cap_head_suffix` for a
  legal nonempty mark and a connected outer.
* the grid data (`BalancedGridData`, from the source-minimal chart in the exit).

The span of the changing prime is below the private width `p - w - 1` because the index `k` of the
nonzero entry lies in `Fin (p - w - 1)` with `k = i + B`.  The paired private count is
`private_pair_sum_eq_source` together with the equality of the two private counts of the source
(`private_counts_rotate_eq_of_lists`), and the cap counts of the mate and the source have the same
total by `hr_of_cap_products`.

Sorry-free.  An intermediate form: it does not move a README row.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **`BalancedChangingPrimeBirth` for the cap log-gradient.** -/
theorem balanced_changing_prime_birth_of_cap {N : ℕ} {ω : MarkedInner} {D H : Diagram}
    (hH : IsConnectedSkew H) (hNH : span H = N + 1)
    (hd₀ : HasPhysicalSquareCutBefore H (ω.width + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (ω.width + 1))
    (hω : ω.IsLegalNonempty) (hD : IsConnectedSkew D) :
    BalancedChangingPrimeBirth ω D H hH hNH
      (fun q => capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard q) := by
  intro g hF hwhole B hB hB0 hdB hAbove hlinkB hUpper j hj i k hik hne
  have hsuf : OrdinaryCapHeadSuffix ω D := ordinary_cap_head_suffix hω hD
  have hpZ : ((ω.period.toNat : ℕ) : ℤ) = ω.period :=
    Int.toNat_of_nonneg (by
      by_contra h
      have := Int.toNat_of_nonpos (not_le.mp h).le
      have := g.hp
      omega)
  have hMg := g.hM
  have hBd' : B < ω.period.toNat - ω.width - 1 := by
    have := k.isLt
    omega
  -- the data for the extraction
  have hAbove' : ∀ q (hq : q < ω.width + 1), B < q →
      capLogGradient (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
        (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard ⟨q, hq⟩ = 0 :=
    fun q hq hBq => hAbove q (Nat.lt_succ_iff.mp hq) hBq
  have hnz : ∃ j, j + 1 < span D ∧ ∃ i k : Fin (ω.period.toNat - ω.width - 1),
      k.val = i.val + B ∧
      (noTailWindow (oneTailOriginalRead H hH hNH false)
          (ω.width + 1 + (j + 1) * ω.period.toNat) (ω.period.toNat - ω.width - 1) -
        noTailWindow (oneTailOriginalRead H hH hNH false)
          (ω.width + 1 + j * ω.period.toNat) (ω.period.toNat - ω.width - 1)) i k ≠ 0 :=
    ⟨j, hj, i, k, hik, hne⟩
  have hFr : IsConnectedSkew (rotate (ω.compose D)) := isConnectedSkew_rotate hF
  have cutW : ∀ X : Diagram,
      OrdinaryRibbonGridCuts X (span D) ω.period.toNat ω.width →
        HasPhysicalSquareCutBefore X (ω.width + 1) := fun X cx => by
    simpa using cx.2 0 (by omega)
  have cutP : ∀ X : Diagram,
      OrdinaryRibbonGridCuts X (span D) ω.period.toNat ω.width →
        HasPhysicalSquareCutBefore X ω.period.toNat := fun X cx => by
    simpa using cx.1 1 (by omega) (by omega)
  -- the paired private count is twice the private placed count of the source
  have hPair : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (c : SelectedCoordinate P hP), CornerGluing.span P = B →
      ∃ n : ℕ, ∑ k : Fin (ω.period.toNat - ω.width - 1),
          windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
            (ω.width + 1) (CornerGluing.span P) k.val +
        ∑ k : Fin (ω.period.toNat - ω.width - 1),
          windowBit (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
            (ω.width + 1 + (span D - 1) * ω.period.toNat) (CornerGluing.span P) k.val =
          2 * (n : ℤ) ∧
        n = privatePlacedCount (oneTailOriginalRead (ω.compose D) hF g.hNF false)
          (CornerGluing.cellSchur P hP.1) (ω.width + 1)
          (ω.period.toNat - 1 - CornerGluing.span P) := by
    intro P hP c hspan
    have hB0' : 0 < CornerGluing.span P := by rw [hspan]; exact hB0
    have hBw' : CornerGluing.span P ≤ ω.width := by rw [hspan]; exact hB
    have hBd'' : CornerGluing.span P < ω.period.toNat - ω.width - 1 := by rw [hspan]; exact hBd'
    have hL0 := source_start_lists_of_suffix hF g.toOrdinarySourceGrid hsuf c hB0' hBw'
    have hL1 : SourceStartLists (ω.period.toNat : ℤ) (ω.width : ℤ) (CornerGluing.span P : ℤ)
        (selectedNativeBirthStarts (hD := hP)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2))
        (selectedNativeBirthStarts (hD := hP)
          (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) := by
      rw [hpZ]; exact hL0
    have heq := private_counts_rotate_eq_of_lists hF g.hNF hL1 (cutP _ g.cF) (cutP _ g.cFr)
    have hsum := private_pair_sum_eq_source hF hH hwhole.symm g.hNF hNH g.hN g.hp g.hM g.cF g.cFr
      g.cH g.cHr (hP := hP) hBw' hBd''
    refine ⟨privatePlacedCount (oneTailOriginalRead (ω.compose D) hF g.hNF false)
      (CornerGluing.cellSchur P hP.1) (ω.width + 1)
      (ω.period.toNat - 1 - CornerGluing.span P), ?_, rfl⟩
    rw [hsum, heq]
    push_cast
    omega
  obtain ⟨P, hP, c, n, hspan, hpair, rK, rL, K', L', hK, hK', hL, hL', hcnt⟩ :=
    balanced_offset_birth_counts_of_nonzero_at (M := span D) (p := ω.period.toNat) (w := ω.width)
      hF hH hwhole g.hNF hNH g.hN g.hp g.hM g.cF g.cFr g.cH g.cHr (g.hSource hF) hB0 hB hBd'
      (OneTailActualCap.ofCut H ω.width hd₀).physicalBoard
      (OneTailActualCap.ofCut (rotate H) ω.width hd₁).physicalBoard hlinkB hAbove' hUpper hnz
      (fun P hP c hs => (hPair P hP c hs).imp fun _ h => h.1)
  obtain ⟨n0, hn0, hn0eq⟩ := hPair P hP c hspan
  have hnn : n = privatePlacedCount (oneTailOriginalRead (ω.compose D) hF g.hNF false)
      (CornerGluing.cellSchur P hP.1) (ω.width + 1)
      (ω.period.toNat - 1 - CornerGluing.span P) := by
    have h1 : (n : ℤ) = n0 := by linarith
    have h2 : n = n0 := by exact_mod_cast h1
    rw [h2]
    exact hn0eq
  subst hspan
  -- the cap multiplicities are the placed counts of the mate
  obtain ⟨hrK, hrL⟩ := cap_exponents_eq_placed (hP := hP) hH hNH hd₀ hd₁ hB hK hK' hL hL'
  -- the window data of the source
  have hL0 := source_start_lists_of_suffix hF g.toOrdinarySourceGrid hsuf c hB0 hB
  have hL1 : SourceStartLists (ω.period.toNat : ℤ) (ω.width : ℤ)
      (CornerGluing.span P : ℤ)
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (rotate (ω.compose D))).2))
      (selectedNativeBirthStarts (hD := hP)
        (SkewRibbonPeriod.toCornerProfile (cellProfile (ω.compose D)).2)) := by
    rw [hpZ]; exact hL0
  have hcounts : ∀ _ : True,
      (placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (ω.width - CornerGluing.span P) <
        placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (ω.width - CornerGluing.span P) ∧
        n < privatePlacedCount (oneTailOriginalRead H hH hNH false)
          (CornerGluing.cellSchur P hP.1) (ω.width + 1)
          (ω.period.toNat - 1 - CornerGluing.span P)) ∨
      (placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
          (ω.width - CornerGluing.span P) <
        placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
          (ω.width - CornerGluing.span P) ∧
        n < privatePlacedCount (oneTailOriginalRead H hH hNH true)
          (CornerGluing.cellSchur P hP.1) (ω.width + 1)
          (ω.period.toNat - 1 - CornerGluing.span P)) := fun _ => by
    rcases hcnt with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; rw [← hrK, ← hrL]; exact ⟨h1, h2⟩
    · right; rw [← hrK, ← hrL]; exact ⟨h1, h2⟩
  have hwN : ω.width ≤ N := by
    have h1 := g.hN
    have h2 : 0 < span D * ω.period.toNat := Nat.mul_pos (by have := g.hM; omega) (by have := g.hp; omega)
    omega
  have hr' := fun (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P) =>
    hr_of_cap_products (F := ω.compose D) (H := H) hF hH hwhole.symm hwN g.hNF hNH
      (cutW _ g.cH) (cutW _ g.cF) (cutW _ g.cHr) (cutW _ g.cFr) (P := P) (hP := hP)
  have hres := balanced_birth_side_of_counts (M := span D) (p := ω.period.toNat)
    (w := ω.width) hF hH g.hNF hNH g.hN g.hM g.hp c hB0 hB hL1 (cutW _ g.cF) (cutP _ g.cF)
    (cutW _ g.cFr) (cutP _ g.cFr) n hnn (hr' P hP hB) (hcounts trivial)
  rw [hpZ] at hres
  exact hres

end SkewRestorationBash
