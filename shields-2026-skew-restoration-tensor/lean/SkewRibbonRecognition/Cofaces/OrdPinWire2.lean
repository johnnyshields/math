-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/OrdPinWire2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/OrdPinWire2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/OrdPinWire2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.OrdPinWire

/-!
# Removing the nonemptiness arguments

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient`.  The mate maps of the
`F_0` decomposition are total maps `ℕ → OutsideP`, `ℕ → OutsideG`.  The index type `OutsideP` is
nonempty at an ordinary landing (`0` is a missing low row whose mate is a numerator), and when
`OutsideG` is empty there are only numerator rows, for which `F_0` is a rational constant by a
direct argument (`fineF_zero_inl_const_of_noG`).

* `outsideP_nonempty`, `fineF_zero_inl_const_of_noG`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial PowerSeries SkewGluing Endpoints

attribute [local instance] Classical.propDecidable

noncomputable local instance (priority := 2000) oreAlgOPW2 {ι : Type*} :
    Algebra ℚ (CoordField ι) := OreLocalization.instAlgebra

variable {L : LandingData} {s t : ℕ}

/-- **`OutsideP` is nonempty** when the contact `s ≥ 1`: the row `0` is a missing low row, and its
mate is an outside numerator. -/
theorem outsideP_nonempty (hm : FineMates L s t) (hs1 : 1 ≤ s) :
    Nonempty (OutsideP L.μ.E L.μ.width) := by
  have h0 : 0 ∈ lowPPositions L := by
    unfold lowPPositions
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, fun h => ?_⟩
    have := betaX_pos h
    simp at this
  obtain ⟨p, -⟩ := hm.lowP 0 h0 (by omega)
  exact ⟨p⟩

/-- **When there is no outside denominator, `F_0` at a numerator row is a rational constant**,
given the `PP` block vanishes. -/
theorem fineF_zero_inl_const_of_noG [IsEmpty (OutsideG L.μ.E L.μ.width)]
    (bd : OrdLandingBundle L s t)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0)
    (p : OutsideP L.μ.E L.μ.width) :
    ∃ q : ℚ, fineF L t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 (.inl p) = (q : CoordField (FineCoords L)) := by
  classical
  set B := listOf (landingRows L) (landingRows L).card with hB
  set C := listOf (landingColsOrd L t) (landingRows L).card with hC
  set o : OutIn L := .inl p with ho
  have hk : inKind L o = true := rfl
  have hpar : ∀ c, c ≠ clockCoord L s →
      partialField c (fineF L t L.μ.period.toNat s L.δ B C 0 o) = 0 := by
    intro c hc
    rcases c with (p' | g) | w | k₀ | k₀
    · exact bd.h0 o (.inl p')
    · exact (IsEmpty.false g).elim
    · exact partialField_fineF_of_zero bd.hD _ (by simp [eulerSet]) (by simp [gSet]) _ o
    · by_cases hk' : k₀ ∈ lowPPositions L
      · have hks : k₀ ≠ s := fun h => hc (by rw [h]; rfl)
        obtain ⟨p', hp'⟩ := bd.mates.lowP k₀ hk' hks
        have hP0 := serDer_partialField_fineH_P (t := t) (lowPC k₀ : FineCoords L) k₀
          (partial_P_lowP hk') (fun n => partial_G_of_not_mem t _
            (eulerSet_disjoint_gSet t (lowPC_mem_eulerSet hk')) n)
        have hP1 := serDer_partialField_fineH_P (t := t) (outPC p' : FineCoords L) p'.val.toNat
          (partial_P_outP p') (fun n => partial_G_of_not_mem t _
            (eulerSet_disjoint_gSet t (outPC_mem_eulerSet p')) n)
        rw [hp'] at hP1
        have hal := partialField_fineF_alias (s := s) (δ := L.δ) bd.lists bd.hD bd.hin
          (lowPC k₀ : FineCoords L) (outPC p') k₀ _ hP0 hP1 (0 : ℤ) o
        rw [← hal]
        have := hPP p p'
        unfold fineA at this
        exact this
      · exact partialField_fineF_of_zero bd.hD _ (by simp [eulerSet]; exact fun h => hk' h)
          (by simp [gSet]) _ o
    · by_cases hk' : k₀ ∈ lowGPositions L t
      · obtain ⟨g, -⟩ := bd.mates.lowG k₀ hk'
        exact (IsEmpty.false g).elim
      · exact partialField_fineF_of_zero bd.hD _ (lowGC_not_mem_eulerSet k₀)
          (by simp [gSet]; exact fun h => hk' h) _ o
  have hEul : fineEuler L (fineF L t L.μ.period.toNat s L.δ B C 0 o) = 0 := by
    rw [fineEuler_fineF t _ s L.δ B C bd.hD 0 o, hk]; simp
  have hclk : partialField (clockCoord L s) (fineF L t L.μ.period.toNat s L.δ B C 0 o) = 0 := by
    rw [fineEuler_apply, Finset.sum_eq_single (clockCoord L s)] at hEul
    · exact (mul_eq_zero.mp hEul).resolve_left (coordElt_ne_zero' _)
    · intro c _ hc
      rw [hpar c hc, mul_zero]
    · intro hn
      exact absurd (clockCoord_mem_eulerSet bd.hs) hn
  exact exists_rat_of_partialField_eq_zero _ fun c => by
    by_cases hc : c = clockCoord L s
    · rw [hc]; exact hclk
    · exact hpar c hc

/-- **`F_0` of an ordinary landing is twist-constant, without nonemptiness hypotheses.** -/
theorem twistConst_fineF_zero' {s t : ℕ} (bd : OrdLandingBundle L s t) (hs1 : 1 ≤ s)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L t) (landingRows L).card) (.inr g) (.inr g') = 0)
    (hδt : L.δ + t ≤ (L.μ.width : ℤ)) (o' : OutIn L) :
    TwistConst L s (fineF L t L.μ.period.toNat s L.δ (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L t) (landingRows L).card) 0 o') := by
  rcases isEmpty_or_nonempty (OutsideG L.μ.E L.μ.width) with hG | hG
  · rcases o' with p | g
    · obtain ⟨q, hq⟩ := fineF_zero_inl_const_of_noG bd hPP p
      rw [hq]; exact TwistConst.rat q
    · exact (IsEmpty.false g).elim
  · haveI := outsideP_nonempty bd.mates hs1
    exact twistConst_fineF_zero bd hPP hGG hδt o'

/-- **`hPG` at an ordinary endpoint landing.**  With the pure blocks `PP = GG = 0` and the
nonemptiness of the outside index types, the cutoff input `PurePGCutoffInput1` holds: the constants
of the whole response at the orders `n ≥ 2` are `d₁ R_{n-1}` termwise (`wholeConst_ordinary_landing`),
so the residue of the cutoff sum vanishes. -/
theorem purePGCutoffInput1_of_landing (o : OriginalMark L) (hc : L.μ.case = .a)
    (hph : L.μ.HasPhases (L.μ.width : ℤ) ((0 : ℕ) : ℤ))
    (hwv : L.w < L.μ.width) (μ : ℕ)
    (hμ : ∃ j k, gradeDiff μ (cellProfile L.V).2 (cellProfile L.V').2 j k ≠ 0)
    (hfirst : ∀ g < μ, ∀ j k, gradeDiff g (cellProfile L.V).2 (cellProfile L.V').2 j k = 0)
    (hcur : LandingWaveCurrents L L.μ.width 0 μ)
    (hPP : ∀ p p' : OutsideP L.μ.E L.μ.width,
      fineA 0 L.μ.period.toNat L.μ.width L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L 0) (landingRows L).card) (.inl p) (.inl p') = 0)
    (hGG : ∀ g g' : OutsideG L.μ.E L.μ.width,
      fineA 0 L.μ.period.toNat L.μ.width L.δ (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsOrd L 0) (landingRows L).card) (.inr g) (.inr g') = 0)
    (o' : OutIn L) (a : ℕ) : PurePGCutoffInput1 L o' a := by
  classical
  have bd := ordinary_landing_bundle o hc hph μ hμ hfirst hcur
  have nl := natListFacts hc hph
  have d := wholeData_ordinary_landing o hc hph μ hμ hfirst hcur
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hT : ∀ o'' : OutIn L, TwistConst L L.μ.width (fineF L 0 L.μ.period.toNat L.μ.width L.δ
      (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L 0) (landingRows L).card) 0 o'') :=
    twistConst_fineF_zero' bd (by omega) hPP hGG (by omega)
  have hconst : ConstResidue L L.μ.width 0 (listOf (landingRows L) (landingRows L).card)
      (listOf (landingColsOrd L 0) (landingRows L).card) (fun _ => 0)
      (fun o => fineMap L (partialField (inFine L o)
        (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o' := by
    unfold ConstResidue
    refine Finset.sum_eq_zero fun n hn => ?_
    obtain ⟨hn2, hnM⟩ := Finset.mem_Icc.mp hn
    rw [wholeConst_ordinary_landing bd nl hT (by omega) (by omega) n hn2 hnM o']
    simp
  have key := purePG_of_constResidue d hPP hGG (fun _ => 0)
    (fun o => fineMap L (partialField (inFine L o)
      (fineGz L 0 (L.μ.period.toNat + L.δ + (0 : ℕ))))) a o' hconst
  unfold PurePGCutoffInput1
  have e1 : (fun b => (natRows L b : ℤ)) = listOf (landingRows L) (landingRows L).card :=
    funext nl.hB
  have e2 : (fun c => (natCols L 0 c : ℤ)) = listOf (landingColsOrd L 0) (landingRows L).card :=
    funext nl.hC
  rw [e1, e2]
  exact key


end SkewRibbonRecognition.Comparison
