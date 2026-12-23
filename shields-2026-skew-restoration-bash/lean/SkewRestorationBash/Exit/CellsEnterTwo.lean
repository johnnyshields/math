/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterEdge
import SkewRestorationBash.Exit.CellsEnterFinal
import SkewRestorationBash.Exit.CellsEnterFull
import SkewRestorationBash.Exit.CellsExitAlgebra

/-!
# The entering equation of a run at the first grid

When the run enters at the second grid, the predecessor grid and the first grid coincide.  The cut
before `p` is then the first-grid cut, and the exceptional row of `cells_entering_edge` does not
arise: each read has strict cuts at `p` and at `2 p + w + 1`, and the tested edge is read from the
three-band equation with `s = t = 1`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

/-- **The entering equation at the second grid.**  Strict cuts of the four reads at `p` and at
`2 p + w + 1`, and one vector `v` on which the predecessor windows at grid `1` of each direction
agree, give the entering equation at the target `2`. -/
theorem cells_entering_edge_one {F H : Diagram} {n p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (a : Fin (w + 1)) (hp : 0 < p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + 1) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (v : Fin (w + 1) → CohField)
    (hpredN : headWin hHT p w 1 *ᵥ v = headWin hFT p w 1 *ᵥ v)
    (hpredO : headWin hHrT p w 1 *ᵥ v = headWin hFrT p w 1 *ᵥ v) :
    let T := ordinaryStrideShift CohField (w + 1) a.val
    let B := fun (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)) =>
      headWin hD p w (1 + 1)
    (B H hHT - B F hFT) *ᵥ (T *ᵥ (headWin hHT p w 1 *ᵥ v - headWin hHrT p w 1 *ᵥ v)) +
        (B F hFT - B (rotate F) hFrT) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ v) +
        (B H hHT - B F hFT) *ᵥ
          ((connMat (fun j => (headWin hFT p w 1 - headWin hFrT p w 1) j a)) *ᵥ v) +
        (2 : CohField) • ((B H hHT - B F hFT) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ v)) -
        (connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j a)) *ᵥ
          (headWin hHT p w 1 *ᵥ v - headWin hHrT p w 1 *ᵥ v) = 0 := by
  intro T B
  have hc₀ : 0 < 1 * p := by omega
  have exc : ∀ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField,
      CutLower {1 * p, (1 + 1) * p + w + 1} Q →
      CutLowerExc {1 * p, 1 * p, (1 + 1) * p + w + 1} 0 (1 * p) w Q := by
    intro Q hQ x z c hc h1 h2 hne
    refine absurd (hQ x z ⟨c, ?_, h1, h2⟩) hne
    simpa using hc
  have strict : ∀ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField,
      CutLower {1 * p, (1 + 1) * p + w + 1} Q →
      ∀ x z : Fin (n + 1), x.val < 1 * p → 1 * p ≤ z.val → Q x z = 0 :=
    fun Q hQ x z h1 h2 => hQ x z ⟨1 * p, by simp, h1, h2⟩
  have ker : ∀ Q : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField,
      CutLower {1 * p, (1 + 1) * p + w + 1} Q →
      ∑ l : Fin (w + 1), Q ⟨0, by omega⟩ (strideWindow hs l) * v l = 0 := by
    intro Q hQ
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [strict Q hQ ⟨0, by omega⟩ (strideWindow hs l) (by show 0 < 1 * p; omega)
      (by show 1 * p ≤ 1 * p + 0 + l.val; omega), zero_mul]
  exact cells_entering_of_edge hF hH hwhole hFT hFrT hHT hHrT a hs hm v hpredN hpredO
    (cells_edge_sum_ker hF hH hwhole hFT hFrT hHT hHrT a (s := 1) (t := 1) (c₀ := 0)
      (by omega) hc₀ hs hs hm (exc _ cH) (exc _ cHr) (exc _ cF) (exc _ cFr)
      (strict _ cH) (strict _ cHr) (strict _ cF) (strict _ cFr)
      v (ker _ cH) (ker _ cHr) (ker _ cF) (ker _ cFr))

/-- **The exact entering equation at the second grid.**  `cells_entering_exact` for the run whose
first bad grid is `2`: the predecessor is grid `1`, and the four reads carry strict cuts at `p` and
at `2 p + w + 1`. -/
theorem cells_entering_exact_one {F H : Diagram} {n p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + 1) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (v : Fin (w + 1) → CohField)
    (hpredN : headWin hHT p w 1 *ᵥ v = headWin hFT p w 1 *ᵥ v)
    (hpredO : headWin hHrT p w 1 *ᵥ v = headWin hFrT p w 1 *ᵥ v)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρd : ρ ⟨d, hd⟩ ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hvK : ∀ j, v j ∈ centralOtherRaws S)
    (hFt : headWin hFT p w 1 *ᵥ v = N.zeroModel *ᵥ v)
    (hFrt : headWin hFrT p w 1 *ᵥ v = O.zeroModel *ᵥ v)
    (hFm : headWin hFT p w (1 + 1) = N.zeroModel) (hFrm : headWin hFrT p w (1 + 1) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1) :
    let T' := ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w
    let X := headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)
    let D0 := N.zeroModel - O.zeroModel
    X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + X *ᵥ (connMat (D0 *ᵥ tdVec w d hd ρ) *ᵥ v) = 0 := by
  intro T' X D0
  have hEd := cells_entering_edge_one (a := ⟨d, hd⟩) hF hH hwhole hFT hFrT hHT hHrT hp hs hm
    cH cHr cF cFr v hpredN hpredO
  have hEw := cells_entering_edge_one (a := Fin.last w) hF hH hwhole hFT hFrT hHT hHrT hp hs hm
    cH cHr cF cFr v hpredN hpredO
  dsimp only at hEd hEw
  exact cells_entering_exact_of_edges (t := 1) hFT hFrT hHT hHrT v hpredN hpredO d hd S N O ρ hρd
    hXK hD0K hvK hFt hFrt hFm hFrm hcal hΔ hEd hEw

/-- **The entering matrix equation at the second grid.** -/
theorem cells_entering_matrix_one {F H : Diagram} {n p w : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + 1) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (ρ : Fin (w + 1) → CohField) (hρw : ρ (Fin.last w) = 1)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT p w 1 *ᵥ tdVec w d' hd' ρ = headWin hFT p w 1 *ᵥ tdVec w d' hd' ρ)
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT p w 1 *ᵥ tdVec w d' hd' ρ = headWin hFrT p w 1 *ᵥ tdVec w d' hd' ρ)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT p w 1 *ᵥ tdVec w d' hd' ρ = N.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT p w 1 *ᵥ tdVec w d' hd' ρ = O.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFm : headWin hFT p w (1 + 1) = N.zeroModel) (hFrm : headWin hFrT p w (1 + 1) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hlast : (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) *ᵥ
        (((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) + connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0) :
    (headWin hHT p w (1 + 1) - headWin hFT p w (1 + 1)) *
      ((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N.zeroModel - O.zeroModel) + connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) = 0 := by
  refine matrix_zero_of_td _ ρ (fun d' hd' hlt => ?_) ?_
  · have := cells_entering_exact_one hF hH hwhole hFT hFrT hHT hHrT hp hs hm cH cHr cF cFr
      (tdVec w d' hd' ρ) (hpredN d' hd' hlt) (hpredO d' hd' hlt) d hd S N O ρ (hρK _) hXK hD0K
      (tdVec_mem _ ρ hρK d' hd') (hFt d' hd' hlt) (hFrt d' hd' hlt) hFm hFrm hcal hΔ
    simp only at this
    simpa only [← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.mulVec_add] using this
  · rw [← Matrix.mulVec_mulVec]; exact hlast

/-- **The exit equation of a run ending at `M - 2`.**  The reflection of `cells_entering_matrix_one`:
the half-turned chart is entered at its second grid, the node of the run at `r = M - 2` is the frame
turn of the entering node, and the four reads of the node carry the cuts of `head_window_turn`.
The grid `r + 1 = M - 1` after the run is the predecessor of the half-turned chart. -/
theorem cells_exit_matrix_one {F H F' H' : Diagram} {n p w M r : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hF'e : F' = rotate F) (hH'e : H' = rotate H)
    (hwhole' : cellSchur F' = cellSchur H')
    (hSpan : n + 1 = M * p + w) (hr : 1 ≤ r) (hrt : 1 + 1 + r = M)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFT' : (cellProfile F').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT' : (cellProfile (rotate F')).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT' : (cellProfile H').2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT' : (cellProfile (rotate H')).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hF₁ : IsConnectedSkew F') (hH₁ : IsConnectedSkew H')
    (hp : 0 < p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (hm : (1 + 1) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile H').2 hHT').normalized)
    (cHr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate H')).2 hHrT').normalized)
    (cF : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile F').2 hFT').normalized)
    (cFr : CutLower {1 * p, (1 + 1) * p + w + 1}
      (wholePhysicalCoframeCap (cellProfile (rotate F')).2 hFrT').normalized)
    (ρ : Fin (w + 1) → CohField) (hρw : ρ (Fin.last w) = 1)
    (hpredN : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHT' p w 1 *ᵥ tdVec w d' hd' ρ = headWin hFT' p w 1 *ᵥ tdVec w d' hd' ρ)
    (hpredO : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hHrT' p w 1 *ᵥ tdVec w d' hd' ρ = headWin hFrT' p w 1 *ᵥ tdVec w d' hd' ρ)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O N' O' : H8NativeRead w)
    (hρK : ∀ j, ρ j ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT' p w (1 + 1) - headWin hFT' p w (1 + 1)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N'.zeroModel - O'.zeroModel) i j ∈ centralOtherRaws S)
    (hFt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFT' p w 1 *ᵥ tdVec w d' hd' ρ = N'.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFrt : ∀ d' (hd' : d' < w + 1), d' < w →
      headWin hFrT' p w 1 *ᵥ tdVec w d' hd' ρ = O'.zeroModel *ᵥ tdVec w d' hd' ρ)
    (hFm : headWin hFT' p w (1 + 1) = N'.zeroModel)
    (hFrm : headWin hFrT' p w (1 + 1) = O'.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N'.zeroModel - O'.zeroModel) -
      (headWin hFT' p w 1 - headWin hFrT' p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT' p w 1 - headWin hFT' p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hlast : (headWin hHT' p w (1 + 1) - headWin hFT' p w (1 + 1)) *ᵥ
        (((ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) *
          (N'.zeroModel - O'.zeroModel) + connMat ((N'.zeroModel - O'.zeroModel) *ᵥ tdVec w d hd ρ)) *ᵥ
        (Pi.single (Fin.last w) 1 : Fin (w + 1) → CohField)) = 0)
    (cHa : HasPhysicalSquareCutBefore H (r * p)) (cHb : HasPhysicalSquareCutBefore H (r * p + (w + 1)))
    (cHa' : HasPhysicalSquareCutBefore (rotate H) ((M - r) * p))
    (cHb' : HasPhysicalSquareCutBefore (rotate H) ((M - r) * p + (w + 1)))
    (cFa : HasPhysicalSquareCutBefore F (r * p)) (cFb : HasPhysicalSquareCutBefore F (r * p + (w + 1)))
    (cFa' : HasPhysicalSquareCutBefore (rotate F) ((M - r) * p))
    (cFb' : HasPhysicalSquareCutBefore (rotate F) ((M - r) * p + (w + 1)))
    (g g' : (PowerSeries CohField)ˣ)
    (hgH : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile H).2 hHT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hhH : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile H).2.rotate
      ((profile_rotate_top (cellProfile H).2).trans hHT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (hgF : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile F).2 hFT).coefficients i =
      PowerSeries.coeff i (g : PowerSeries CohField))
    (hhF : ∀ i ≤ w, (paddedWholeCoframeCap (cellProfile F).2.rotate
      ((profile_rotate_top (cellProfile F).2).trans hFT)).coefficients i =
      PowerSeries.coeff i (g' : PowerSeries CohField))
    (hΨ : ordinaryCapFrameTurn g' g (N.zeroModel - O.zeroModel) = -(N.zeroModel - O.zeroModel))
    (hD0' : N'.zeroModel - O'.zeroModel = -(N.zeroModel - O.zeroModel)) :
    ((N.zeroModel - O.zeroModel) *
          (ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w) -
        connMat ((N.zeroModel - O.zeroModel) *ᵥ tdVec w d hd ρ)) *
      (headWin hHT p w r - headWin hFT p w r) = 0 := by
  subst hF'e hH'e
  have hent := cells_entering_matrix_one hF₁ hH₁ hwhole' hFT' hFrT' hHT' hHrT' hp hs hm cH cHr
    cF cFr ρ hρw hpredN hpredO d hd S N' O' hρK hXK hD0K hFt hFrt hFm hFrm hcal hΔ hlast
  have hMr : M - r = 1 + 1 := by omega
  have hrM : r < M := by omega
  have tH := head_window_turn hH hSpan hp hr hrM hHT hHrT cHa cHb cHa' cHb' g g' hgH hhH
  have tF := head_window_turn hF hSpan hp hr hrM hFT hFrT cFa cFb cFa' cFb' g g' hgF hhF
  rw [hMr] at tH tF
  have hXY : ordinaryCapFrameTurn g' g (headWin hHT p w r - headWin hFT p w r) =
      headWin hHrT p w (1 + 1) - headWin hFrT p w (1 + 1) := by
    rw [ordinaryCapFrameTurn_sub, tH, tF]
  exact exit_of_reflected_entering g' g (N.zeroModel - O.zeroModel) (N'.zeroModel - O'.zeroModel) _ _ _
    (tdVec w d hd ρ) hΨ hD0' (frame_turn_strideDiff g' g d _) hXY hent

end SkewRestorationBash
