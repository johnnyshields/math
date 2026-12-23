/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CapGradientPoles
import SkewRestorationBash.Exit.CapGradientEmbedding
import SkewRestorationBash.Exit.CapGradientForm

/-!
# Regularity of a log-gradient at primes below the differentiated raw

For a selected connected prime whose top raw is below the raw \(i\) being differentiated, the prime
does not involve \(h_i\), so \(\partial_i\pi=0\) and the pole of each logarithmic derivative is
absent from the log-gradient of any ratio.  This is the part of `logGradient_regular` that needs no
vanishing above \(i\).

Sorry-free.
-/

open MvPolynomial

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix
  SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- **A log-gradient is regular at a prime whose top raw is below the differentiated raw.** -/
theorem logGradient_regular_of_lt {D : CornerGluing.Diagram} {hD : CornerGluing.IsConnectedSkew D}
    (c : SelectedCoordinate D hD) {P Q : Lambda} (hP : P ≠ 0) (hQ : Q ≠ 0) (i : ℕ+)
    (hlt : c.top < i) : ∃ z : c.RegularRing, c.regularEmbedding z = logGradient₀ P Q i := by
  classical
  have hirr0 := CornerGluing.irreducible_cellSchur hD
  have hspanle : polynomialSpan (CornerGluing.cellSchur D hD.1) ≤ CornerGluing.span D :=
    CornerGluing.polynomialSpan_cellSchur_le D hD.1
  obtain ⟨π, hπdef⟩ : ∃ π, π = CornerGluing.cellSchur D hD.1 := ⟨_, rfl⟩
  rw [← hπdef] at hirr0 hspanle
  have hirr : Irreducible π := hirr0
  have hπ0 : π ≠ 0 := hirr.ne_zero
  obtain ⟨rK, P', hndP, hPe⟩ := WfDvdMonoid.max_power_factor hP hirr
  obtain ⟨rL, Q', hndQ, hQe⟩ := WfDvdMonoid.max_power_factor hQ hirr
  have hP'0 : P' ≠ 0 := fun h => hP (by rw [hPe, h, mul_zero])
  have hQ'0 : Q' ≠ 0 := fun h => hQ (by rw [hQe, h, mul_zero])
  have hδ : pderiv i π = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hm
    have h1 : (i : ℕ) ≤ polynomialSpan π := Finset.le_sup (f := fun k : ℕ+ => (k : ℕ)) hm
    have h3 := c.span_eq
    have h4 : (c.top : ℕ) < (i : ℕ) := hlt
    omega
  have hsplit : logGradient₀ P Q i =
      originalMap (pderiv i P') / originalMap P' - originalMap (pderiv i Q') / originalMap Q' := by
    unfold logGradient₀
    rw [hPe, hQe, logderiv_split hπ0 hP'0, logderiv_split hπ0 hQ'0, hδ]
    simp
  obtain ⟨z1, h1⟩ := regular_div c (pderiv i P') P' (by rw [← hπdef] at *; exact hndP)
  obtain ⟨z2, h2⟩ := regular_div c (pderiv i Q') Q' (by rw [← hπdef] at *; exact hndQ)
  exact ⟨z1 - z2, by rw [map_sub, h1, h2, hsplit]⟩

/-- **The cap log-gradient is regular at a selected prime whose top raw is below the index.** -/
theorem cap_log_gradient_regular_of_top_lt {w : ℕ} {H H' : SkewGluing.Diagram}
    (hd₀ : HasPhysicalSquareCutBefore H (w + 1)) (hd₁ : HasPhysicalSquareCutBefore H' (w + 1))
    (d : Fin (w + 1)) (hd : 0 < d.val) {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    (hlt : c.top.val < d.val) :
    ∃ z : c.RegularRing, positiveRawEmbedding (c.regularEmbedding z) =
      capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
        (OneTailActualCap.ofCut H' w hd₁).physicalBoard d := by
  classical
  have hK0 : capRational (((OneTailActualCap.ofCut H w hd₀).physicalBoard.mapBy
      (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)).toBias.coherentDet) ≠ 0 :=
    capRational_ne_zero (cap_fixUnit_ne_zero (OneTailActualCap.ofCut H w hd₀).physicalBoard)
  have hL0 : capRational (((OneTailActualCap.ofCut H' w hd₁).physicalBoard.mapBy
      (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
      (one_tail_raw_before_pole_map w)).toBias.coherentDet) ≠ 0 :=
    capRational_ne_zero (cap_fixUnit_ne_zero (OneTailActualCap.ofCut H' w hd₁).physicalBoard)
  obtain ⟨z, hz⟩ := logGradient_regular_of_lt c hK0 hL0 ⟨d.val, hd⟩ hlt
  refine ⟨z, ?_⟩
  rw [hz]
  exact positive_logGradient₀ _ _ d ⟨d.val, hd⟩ rfl

/-- **Regularity at every selected prime, from the four prime-by-prime facts.**  At a prime of the
terminal cell function the difference is regular by the residue match; at every other prime the
first quantity is regular, and the second is regular below the span `d` and, by the premise, from
`d` up. -/
theorem bias_regular_everywhere {x y : CohField} {d : ℕ} (π : SkewGluing.Lambda)
    (hxreg : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP), CornerGluing.cellSchur P hP.1 ≠ π →
        ∃ z, positiveRawEmbedding (cS.regularEmbedding z) = x)
    (hlow : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP), cS.top.val < d →
        ∃ z, positiveRawEmbedding (cS.regularEmbedding z) = y)
    (hother : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP), d ≤ cS.top.val → CornerGluing.cellSchur P hP.1 ≠ π →
        ∃ z, positiveRawEmbedding (cS.regularEmbedding z) = y)
    (hterm : ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP), CornerGluing.cellSchur P hP.1 = π →
        ∃ z, positiveRawEmbedding (cS.regularEmbedding z) = x - y) :
    ∀ (P : CornerGluing.Diagram) (hP : CornerGluing.IsConnectedSkew P)
      (cS : SelectedCoordinate P hP), ∃ z, positiveRawEmbedding (cS.regularEmbedding z) = x - y := by
  intro P hP cS
  by_cases hπ : CornerGluing.cellSchur P hP.1 = π
  · exact hterm P hP cS hπ
  · obtain ⟨zx, hzx⟩ := hxreg P hP cS hπ
    have hy : ∃ zy, positiveRawEmbedding (cS.regularEmbedding zy) = y := by
      by_cases hlt : cS.top.val < d
      · exact hlow P hP cS hlt
      · exact hother P hP cS (not_lt.mp hlt) hπ
    obtain ⟨zy, hzy⟩ := hy
    exact ⟨zx - zy, by rw [map_sub, map_sub, hzx, hzy]⟩

/-- **A log-gradient is regular at a prime that divides the two determinants to the same power.** -/
theorem logGradient_regular_of_eq_mult {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD) {P Q : Lambda}
    (hP : P ≠ 0) (hQ : Q ≠ 0) (i : ℕ+) {rK rL : ℕ} {P' Q' : Lambda}
    (hPe : P = CornerGluing.cellSchur D hD.1 ^ rK * P') (hndP : ¬ CornerGluing.cellSchur D hD.1 ∣ P')
    (hQe : Q = CornerGluing.cellSchur D hD.1 ^ rL * Q') (hndQ : ¬ CornerGluing.cellSchur D hD.1 ∣ Q')
    (hr : rK = rL) : ∃ z : c.RegularRing, c.regularEmbedding z = logGradient₀ P Q i := by
  classical
  have hπ0 : CornerGluing.cellSchur D hD.1 ≠ 0 := (CornerGluing.irreducible_cellSchur hD).ne_zero
  have hP'0 : P' ≠ 0 := fun h => hP (by rw [hPe, h, mul_zero])
  have hQ'0 : Q' ≠ 0 := fun h => hQ (by rw [hQe, h, mul_zero])
  have hsplit : logGradient₀ P Q i =
      originalMap (pderiv i P') / originalMap P' - originalMap (pderiv i Q') / originalMap Q' := by
    unfold logGradient₀
    rw [hPe, hQe, logderiv_split hπ0 hP'0, logderiv_split hπ0 hQ'0, hr]
    ring
  obtain ⟨z1, h1⟩ := regular_div c (pderiv i P') P' hndP
  obtain ⟨z2, h2⟩ := regular_div c (pderiv i Q') Q' hndQ
  exact ⟨z1 - z2, by rw [map_sub, h1, h2, hsplit]⟩

/-- **The cap log-gradient is regular at a selected prime that divides the two cap determinants
to the same power.** -/
theorem cap_log_gradient_regular_of_eq_mult {w : ℕ} {H H' : SkewGluing.Diagram}
    (hd₀ : HasPhysicalSquareCutBefore H (w + 1)) (hd₁ : HasPhysicalSquareCutBefore H' (w + 1))
    (d : Fin (w + 1)) (hd : 0 < d.val) {D : CornerGluing.Diagram}
    {hD : CornerGluing.IsConnectedSkew D} (c : SelectedCoordinate D hD)
    (hbal : ∀ (rK rL : ℕ) (K' L' : Lambda),
      capRational (((OneTailActualCap.ofCut H w hd₀).physicalBoard.mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
          CornerGluing.cellSchur D hD.1 ^ rK * K' → ¬ CornerGluing.cellSchur D hD.1 ∣ K' →
      capRational (((OneTailActualCap.ofCut H' w hd₁).physicalBoard.mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
          CornerGluing.cellSchur D hD.1 ^ rL * L' → ¬ CornerGluing.cellSchur D hD.1 ∣ L' →
      rK = rL) :
    ∃ z : c.RegularRing, positiveRawEmbedding (c.regularEmbedding z) =
      capLogGradient (OneTailActualCap.ofCut H w hd₀).physicalBoard
        (OneTailActualCap.ofCut H' w hd₁).physicalBoard d := by
  classical
  have hK0 := capRational_ne_zero (cap_fixUnit_ne_zero (OneTailActualCap.ofCut H w hd₀).physicalBoard)
  have hL0 := capRational_ne_zero (cap_fixUnit_ne_zero (OneTailActualCap.ofCut H' w hd₁).physicalBoard)
  have hirr := CornerGluing.irreducible_cellSchur hD
  obtain ⟨rK, K', hndK, hKe⟩ := WfDvdMonoid.max_power_factor hK0 hirr
  obtain ⟨rL, L', hndL, hLe⟩ := WfDvdMonoid.max_power_factor hL0 hirr
  obtain ⟨z, hz⟩ := logGradient_regular_of_eq_mult c hK0 hL0 ⟨d.val, hd⟩ hKe hndK hLe hndL
    (hbal rK rL K' L' hKe hndK hLe hndL)
  refine ⟨z, ?_⟩
  rw [hz]
  exact positive_logGradient₀ _ _ d ⟨d.val, hd⟩ rfl

end SkewRestorationBash
