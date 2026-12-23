/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsEnterTd

/-!
# The exact entering equation of a run on the tangent

`cells_entering_edge` at the raws `d` and `w`, combined into the tangent `t_d` (`enter_comb_algebra`),
with the source windows at the predecessor and at the target equal to the native zero models, the
first-grid difference column of the source equal to the zero-reference column up to decaying terms,
and the grid-1 defect decaying.  The decaying terms drop out (`entering_exact_abstract`) and the
entering equation `X (T D_0 + Ω) v = 0` holds exactly, with `D_0 = N.zeroModel - O.zeroModel`.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

theorem stride_mem_other (K : Subfield CohField) {w : ℕ} (q : ℕ) (i j : Fin (w + 1)) :
    ordinaryStrideShift CohField (w + 1) q i j ∈ K := by
  unfold ordinaryStrideShift
  simp only [Matrix.of_apply]
  split_ifs
  · exact K.one_mem
  · exact K.zero_mem

/-- **The exact entering equation from the two tested-edge equations.**  The edge equations at the
raws `d` and `w`, combined into the tangent `t_d`, with the source windows equal to the native zero
models and the decaying terms dropped. -/
theorem cells_entering_exact_of_edges {F H : Diagram} {n p w t : ℕ}
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (v : Fin (w + 1) → CohField)
    (hpredN : headWin hHT p w t *ᵥ v = headWin hFT p w t *ᵥ v)
    (hpredO : headWin hHrT p w t *ᵥ v = headWin hFrT p w t *ᵥ v)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρd : ρ ⟨d, hd⟩ ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hvK : ∀ j, v j ∈ centralOtherRaws S)
    (hFt : headWin hFT p w t *ᵥ v = N.zeroModel *ᵥ v)
    (hFrt : headWin hFrT p w t *ᵥ v = O.zeroModel *ᵥ v)
    (hFm : headWin hFT p w (1 + t) = N.zeroModel) (hFrm : headWin hFrT p w (1 + t) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1)
    (hEd : (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
          (ordinaryStrideShift CohField (w + 1) d *ᵥ
            (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v)) +
        (headWin hFT p w (1 + t) - headWin hFrT p w (1 + t)) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j ⟨d, hd⟩)) *ᵥ v) +
        (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
          ((connMat (fun j => (headWin hFT p w 1 - headWin hFrT p w 1) j ⟨d, hd⟩)) *ᵥ v) +
        (2 : CohField) • ((headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j ⟨d, hd⟩)) *ᵥ v)) -
        (connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j ⟨d, hd⟩)) *ᵥ
          (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v) = 0)
    (hEw : (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
          (ordinaryStrideShift CohField (w + 1) w *ᵥ
            (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v)) +
        (headWin hFT p w (1 + t) - headWin hFrT p w (1 + t)) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j (Fin.last w))) *ᵥ v) +
        (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
          ((connMat (fun j => (headWin hFT p w 1 - headWin hFrT p w 1) j (Fin.last w))) *ᵥ v) +
        (2 : CohField) • ((headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) *ᵥ
          ((connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j (Fin.last w))) *ᵥ v)) -
        (connMat (fun j => (headWin hHT p w 1 - headWin hFT p w 1) j (Fin.last w))) *ᵥ
          (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v) = 0) :
    let T' := ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w
    let X := headWin hHT p w (1 + t) - headWin hFT p w (1 + t)
    let D0 := N.zeroModel - O.zeroModel
    X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + X *ᵥ (connMat (D0 *ᵥ tdVec w d hd ρ) *ᵥ v) = 0 := by
  intro T' X D0
  have hcomb := enter_comb_algebra (headWin hHT p w (1 + t) - headWin hFT p w (1 + t))
    (headWin hFT p w (1 + t) - headWin hFrT p w (1 + t))
    (headWin hHT p w 1 - headWin hFT p w 1) (headWin hFT p w 1 - headWin hFrT p w 1)
    (ordinaryStrideShift CohField (w + 1) d) (ordinaryStrideShift CohField (w + 1) w) v
    (headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v) ρ d hd hEd hEw
  have hδ : headWin hHT p w t *ᵥ v - headWin hHrT p w t *ᵥ v = (N.zeroModel - O.zeroModel) *ᵥ v := by
    rw [hpredN, hpredO, hFt, hFrt, Matrix.sub_mulVec]
  have hDB : headWin hFT p w (1 + t) - headWin hFrT p w (1 + t) = N.zeroModel - O.zeroModel := by
    rw [hFm, hFrm]
  rw [hδ] at hcomb
  have htt : ∀ j, tdVec w d hd ρ j ∈ centralOtherRaws S := by
    intro j
    unfold tdVec
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    refine (centralOtherRaws S).sub_mem ?_ ((centralOtherRaws S).mul_mem hρd ?_)
    · rw [Pi.single_apply]; split_ifs
      · exact (centralOtherRaws S).one_mem
      · exact (centralOtherRaws S).zero_mem
    · rw [Pi.single_apply]; split_ifs
      · exact (centralOtherRaws S).one_mem
      · exact (centralOtherRaws S).zero_mem
  have hT' : ∀ i j, T' i j ∈ centralOtherRaws S := by
    intro i j
    simp only [T', Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    exact (centralOtherRaws S).sub_mem (stride_mem_other _ _ i j)
      ((centralOtherRaws S).mul_mem hρd (stride_mem_other _ _ i j))
  refine entering_exact_abstract S X D0 (headWin hFT p w (1 + t) - headWin hFrT p w (1 + t)) T'
    (tdVec w d hd ρ) v _ ((headWin hFT p w 1 - headWin hFrT p w 1) *ᵥ tdVec w d hd ρ)
    (-(((N.zeroModel - O.zeroModel) - (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ))
    hXK hD0K hT' hvK htt hΔ ?_ ?_ hDB hcomb
  · intro j
    rw [Pi.neg_apply, Valuation.map_neg]
    exact hcal j
  · simp only [D0, Matrix.sub_mulVec]
    abel

theorem cells_entering_exact {F H : Diagram} {n p w t c₀ : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hwhole : cellSchur F = cellSchur H)
    (hFT : (cellProfile F).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hFrT : (cellProfile (rotate F)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHT : (cellProfile H).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hHrT : (cellProfile (rotate H)).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    (hp : 0 < p) (ht : 2 ≤ t) (hc₀ : c₀ < t * p)
    (hs : 1 * p + 0 + (w + 1) ≤ n + 1) (htw : t * p + 0 + (w + 1) ≤ n + 1)
    (hm : (1 + t) * p + 0 + (w + 1) ≤ n + 1)
    (cH : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized)
    (cHr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized)
    (cF : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized)
    (cFr : CutLowerExc {1 * p, t * p, (1 + t) * p + w + 1} c₀ (t * p) w
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized)
    (v : Fin (w + 1) → CohField)
    (vH : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile H).2 hHT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (vHr : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate H)).2 hHrT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (vF : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile F).2 hFT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (vFr : ∑ l : Fin (w + 1),
      (wholePhysicalCoframeCap (cellProfile (rotate F)).2 hFrT).normalized ⟨c₀, by omega⟩
        (strideWindow htw l) * v l = 0)
    (hpredN : headWin hHT p w t *ᵥ v = headWin hFT p w t *ᵥ v)
    (hpredO : headWin hHrT p w t *ᵥ v = headWin hFrT p w t *ᵥ v)
    (d : ℕ) (hd : d < w + 1) (S : ℕ) (N O : H8NativeRead w) (ρ : Fin (w + 1) → CohField)
    (hρd : ρ ⟨d, hd⟩ ∈ centralOtherRaws S)
    (hXK : ∀ i j, (headWin hHT p w (1 + t) - headWin hFT p w (1 + t)) i j ∈ centralOtherRaws S)
    (hD0K : ∀ i j, (N.zeroModel - O.zeroModel) i j ∈ centralOtherRaws S)
    (hvK : ∀ j, v j ∈ centralOtherRaws S)
    (hFt : headWin hFT p w t *ᵥ v = N.zeroModel *ᵥ v)
    (hFrt : headWin hFrT p w t *ᵥ v = O.zeroModel *ᵥ v)
    (hFm : headWin hFT p w (1 + t) = N.zeroModel) (hFrm : headWin hFrT p w (1 + t) = O.zeroModel)
    (hcal : ∀ i, centralInfinity S ((((N.zeroModel - O.zeroModel) -
      (headWin hFT p w 1 - headWin hFrT p w 1)) *ᵥ tdVec w d hd ρ) i) < 1)
    (hΔ : ∀ i, centralInfinity S (((headWin hHT p w 1 - headWin hFT p w 1) *ᵥ tdVec w d hd ρ) i) < 1) :
    let T' := ordinaryStrideShift CohField (w + 1) d - ρ ⟨d, hd⟩ • ordinaryStrideShift CohField (w + 1) w
    let X := headWin hHT p w (1 + t) - headWin hFT p w (1 + t)
    let D0 := N.zeroModel - O.zeroModel
    X *ᵥ (T' *ᵥ (D0 *ᵥ v)) + X *ᵥ (connMat (D0 *ᵥ tdVec w d hd ρ) *ᵥ v) = 0 := by
  intro T' X D0
  have hEd := cells_entering_edge (a := ⟨d, hd⟩) hF hH hwhole hFT hFrT hHT hHrT hp ht hc₀ hs htw hm
    cH cHr cF cFr v vH vHr vF vFr hpredN hpredO
  have hEw := cells_entering_edge (a := Fin.last w) hF hH hwhole hFT hFrT hHT hHrT hp ht hc₀ hs htw hm
    cH cHr cF cFr v vH vHr vF vFr hpredN hpredO
  dsimp only at hEd hEw
  exact cells_entering_exact_of_edges hFT hFrT hHT hHrT v hpredN hpredO d hd S N O ρ hρd hXK hD0K hvK
    hFt hFrt hFm hFrm hcal hΔ hEd hEw

end SkewRestorationBash
