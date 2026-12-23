/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MarkedEdges
import SkewRestorationBash.Exit.MarkedTraces

/-!
# The interior edge equation of the all-east mate

At an all-east source with three or more grids, the difference of the internal-to-internal edge and
the cap-to-first-internal edge, summed over the two readings, equals the same sum for the source,
which is zero.  With the interior boards literally stationary this gives the paper's
"Decomposing \(A_\sigma=e_0(e_0^{\mathsf T}A_\sigma)+E_\sigma\) gives \(E_+=-E_-\) by the exact paired
sum, and the genuine whole comparison is \((DT_q-M_{De_q})E_-=0\)" (`rs:interior-cap-separation`).

**Conditional on** the literal stationarity of the interior boards of each reading
(`hZ : Z_σ` at site `1` equals at site `2`), the paper's "already literal actual stationary \(Z_\sigma\)
on all internal marked windows".

Sorry-free.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewGluing SkewGluing.MarkedInner SkewAreaInduction SkewRibbonPeriod
open SkewCoframeRigidity.Coframe (CohField)

private theorem cut_zero (D : Diagram) : HasPhysicalSquareCutBefore D 0 := by
  unfold HasPhysicalSquareCutBefore
  intro B i
  exact ⟨fun h => (Nat.not_lt_zero _ h).elim, fun h => (Nat.not_lt_zero _ h).elim⟩

/-- `pathEdge` of the diagonal minus the cap edge. -/
theorem pathEdge_diag_sub {n : ℕ} (T W Z I : Matrix (Fin n) (Fin n) CohField) :
    pathEdge T W Z Z - pathEdge T W I Z = (Z * T - W) * (Z - I) := by
  unfold pathEdge
  noncomm_ring

/-- **The first column of `Z T_q - W` vanishes** when `W` is the connection of the window `Z`. -/
theorem window_connection_first_column {N : ℕ} (D : NoTailRead N) {a p w q : ℕ} (hq : q ≤ w)
    (hp : a = p) (ha : p + (w + 1) ≤ N + 1) (i : Fin (w + 1)) :
    (noTailWindow D p (w + 1) * ordinaryStrideShift CohField (w + 1) q -
      Shields.toeplitzLower (noTailConnection D p q) (w + 1)) i 0 = 0 := by
  classical
  have hq' : q < w + 1 := by omega
  have hue : p + q < N + 1 := by omega
  rw [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_eq_single (⟨q, hq'⟩ : Fin (w + 1))]
  · simp only [ordinaryStrideShift, Matrix.of_apply, Shields.toeplitzLower_apply]
    simp only [Fin.val_zero, Nat.zero_add, ↓reduceIte, Fin.val_mk, Nat.zero_le, Nat.sub_zero]
    rw [noTailWindow, dif_pos ha]
    simp only [Matrix.submatrix_apply, mul_one]
    unfold noTailConnection
    rw [dif_pos hue]
    have hip : p + i.val < N + 1 := by have := i.isLt; omega
    rw [show columnCoefficients (D.Q *ᵥ Pi.single (⟨p + q, hue⟩ : Fin (N + 1)) 1) (p + i.val) =
        (D.Q *ᵥ Pi.single (⟨p + q, hue⟩ : Fin (N + 1)) 1) ⟨p + i.val, hip⟩ from dite_eq_left hip,
      Matrix.mulVec_single_one]
    exact sub_eq_zero.mpr rfl
  · intro k _ hk
    simp only [ordinaryStrideShift, Matrix.of_apply, Fin.val_zero, Nat.zero_add]
    have : k.val ≠ q := fun h => hk (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The interior edge equation of the all-east mate.** -/
theorem all_east_interior_eto {χ : Chart} {H : Diagram} {N : ℕ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D))
    (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a) (hI : SkewRibbonPeriod.interior χ.D = ∅)
    {s : ℤ} (hph : χ.ω.IsPhases s 0) (hshort : s < χ.ω.widthZ)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hH : IsConnectedSkew H) (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hNH : span H = N + 1) (hAE : OneTailAllEast χ) (hM3 : 3 ≤ span χ.D) {q : ℕ}
    (hq : q ≤ χ.ω.width)
    (hZ : ∀ σ : Bool,
      oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 1 =
        oneTailBand (oneTailOriginalRead H hH hNH σ) χ.ω.period.toNat χ.ω.width 2) :
    ((oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
          oneTailBand (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat χ.ω.width 1) *
        ordinaryStrideShift CohField (χ.ω.width + 1) q -
      (Shields.toeplitzLower
          (noTailConnection (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat q)
          (χ.ω.width + 1) -
        Shields.toeplitzLower
          (noTailConnection (oneTailOriginalRead H hH hNH true) χ.ω.period.toNat q)
          (χ.ω.width + 1))) *
      dropFirstRow (oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 1 -
        oneTailBand (oneTailOriginalRead H hH hNH false) χ.ω.period.toNat χ.ω.width 0) = 0 := by
  classical
  set p := χ.ω.period.toNat with hp
  set w := χ.ω.width with hw'
  set M := span χ.D with hMdef
  obtain ⟨hM, hw, hwp, hFspan, -, cF, cFr, cH, cHr⟩ :=
    ordinary_one_tail_original_grid hχ hW hI hH hs
  have hN : N + 1 = M * p + w := hNF.symm.trans hFspan
  have hFTop := (oneTailOriginalRead (χ.ω.compose χ.D) hF hNF false).top
  obtain ⟨c, hcR, hc0, hcw, hfalse, -, htrue, h6, -, -, -⟩ :=
    source_window_increments hχ hW hHH hI hph hshort hF hNF hFTop hAE
  have hpos : 0 < p := by omega
  let f := oneTailOriginalRead (χ.ω.compose χ.D) hF hNF
  let h := oneTailOriginalRead H hH hNH
  have hEq : (h false).Q + (h true).Q = (f false).Q + (f true).Q :=
    no_tail_q_pair hF hH hs (f false).top (f true).top (h false).top (h true).top
  have h3p : 3 * p ≤ M * p := Nat.mul_le_mul_right p hM3
  have ha0 : 0 + (w + 1) ≤ N + 1 := by omega
  have hb1 : 0 + p + (w + 1) ≤ N + 1 := by omega
  have ha1 : p + (w + 1) ≤ N + 1 := by omega
  have hb2 : p + p + (w + 1) ≤ N + 1 := by omega
  have hGrid : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      OrdinaryRibbonGridCuts D.diagram M p w := by
    intro D hD
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    rcases hD with rfl | rfl | rfl | rfl
    · exact cH
    · exact cHr
    · exact cF
    · exact cFr
  have c_p : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram p := by
    intro D hD
    simpa using (hGrid D hD).1 1 (by omega) (by omega)
  have c_01 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (0 + p + (w + 1)) := by
    intro D hD
    have := (hGrid D hD).2 1 (by omega)
    rwa [show 0 + p + (w + 1) = 1 * p + w + 1 by omega]
  have c_12 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      HasPhysicalSquareCutBefore D.diagram (p + p + (w + 1)) := by
    intro D hD
    have := (hGrid D hD).2 2 (by omega)
    rwa [show p + p + (w + 1) = 2 * p + w + 1 by omega]
  have e01 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      (matrixDerivative (rawLetterDerivation (p + q)) D.Q).submatrix (strideWindow hb1)
          (strideWindow ha0) =
        pathEdge (ordinaryStrideShift CohField (w + 1) q)
          (Shields.toeplitzLower (noTailConnection D p q) (w + 1))
          (noTailWindow D 0 (w + 1)) (noTailWindow D (0 + p) (w + 1)) :=
    fun D hD => marked_edge D hpos hq ha0 hb1 (cut_zero _) (c_01 D hD) (c_p D hD)
  have e12 : ∀ D ∈ ({h false, h true, f false, f true} : Set (NoTailRead N)),
      (matrixDerivative (rawLetterDerivation (p + q)) D.Q).submatrix (strideWindow hb2)
          (strideWindow ha1) =
        pathEdge (ordinaryStrideShift CohField (w + 1) q)
          (Shields.toeplitzLower (noTailConnection D p q) (w + 1))
          (noTailWindow D p (w + 1)) (noTailWindow D (p + p) (w + 1)) :=
    fun D hD => marked_edge D hpos hq ha1 hb2 (c_p D hD) (c_12 D hD) (c_p D hD)
  have o01 := no_tail_differentiate_pair h f hEq (p + q) (strideWindow ha0) (strideWindow hb1)
  have o12 := no_tail_differentiate_pair h f hEq (p + q) (strideWindow ha1) (strideWindow hb2)
  dsimp only at o01 o12
  rw [e01 (h false) (by simp), e01 (h true) (by simp), e01 (f false) (by simp),
    e01 (f true) (by simp)] at o01
  rw [e12 (h false) (by simp), e12 (h true) (by simp), e12 (f false) (by simp),
    e12 (f true) (by simp)] at o12
  have w0 : ∀ D : NoTailRead N, noTailWindow D 0 (w + 1) = oneTailBand D p w 0 := by
    intro D; simp [oneTailBand]
  have w1 : ∀ D : NoTailRead N, noTailWindow D (0 + p) (w + 1) = oneTailBand D p w 1 := by
    intro D; simp [oneTailBand]
  have w1' : ∀ D : NoTailRead N, noTailWindow D p (w + 1) = oneTailBand D p w 1 := by
    intro D; simp [oneTailBand]
  have w2 : ∀ D : NoTailRead N, noTailWindow D (p + p) (w + 1) = oneTailBand D p w 2 := by
    intro D; unfold oneTailBand; rw [two_mul]
  simp only [w0, w1] at o01
  simp only [w1', w2] at o12
  -- the source windows
  have fit : ∀ k, k ≤ 2 → k * p + (w + 1) ≤ N + 1 := by
    intro k hk
    have := Nat.mul_le_mul_right p hk
    omega
  have conv : ∀ (σ : Bool) (k : ℕ), k * p + (w + 1) ≤ N + 1 →
      oneTailBand (f σ) p w k =
        padWin (padSource (cellProfile (χ.ω.compose χ.D)).2 hFTop σ) (k * p) w := by
    intro σ k hk
    cases σ
    · exact (padWin_eq_band_false hF hNF hFTop hk).symm
    · exact (padWin_eq_band_true hF hNF hFTop hk).symm
  have sf1 : oneTailBand (f false) p w 1 = oneTailBand (f false) p w 0 := by
    rw [conv false 1 (fit 1 (by omega)), conv false 0 (fit 0 (by omega))]
    exact hfalse 1 one_pos (by omega)
  have sf2 : oneTailBand (f false) p w 2 = oneTailBand (f false) p w 1 := by
    rw [sf1, conv false 2 (fit 2 le_rfl), conv false 0 (fit 0 (by omega))]
    exact hfalse 2 (by omega) (by omega)
  have st2 : oneTailBand (f true) p w 2 = oneTailBand (f true) p w 1 := by
    rw [conv true 2 (fit 2 le_rfl), conv true 1 (fit 1 (by omega))]
    exact htrue 2 1 (by omega) (by omega) (by omega) (by omega)
  have st0 : ∀ a b : Fin (w + 1), a ≠ 0 →
      oneTailBand (f true) p w 1 a b = oneTailBand (f true) p w 0 a b := by
    intro a b hab
    rw [conv true 1 (fit 1 (by omega)), conv true 0 (fit 0 (by omega))]
    exact (h6 a b hab).symm
  -- the paired window sums
  have hwsum : ∀ j, j * p + (w + 1) ≤ N + 1 →
      oneTailBand (h false) p w j + oneTailBand (h true) p w j =
        oneTailBand (f false) p w j + oneTailBand (f true) p w j := by
    intro j hj
    ext x y
    have := congrFun (congrFun hEq (strideWindow hj x)) (strideWindow hj y)
    simp only [oneTailBand, Matrix.add_apply, noTailWindow_apply' _ hj]
    simpa only [Matrix.add_apply] using this
  have hB1 := hwsum 1 (fit 1 (by omega))
  have hB0 := hwsum 0 (fit 0 (by omega))
  have hZ' := hZ
  rw [← hZ false, ← hZ true] at o12
  rw [sf2] at o12
  rw [st2] at o12
  refine eto_of_edges (ordinaryStrideShift CohField (w + 1) q)
    (oneTailBand (h false) p w 1) (oneTailBand (h false) p w 0)
    (Shields.toeplitzLower (noTailConnection (h false) p q) (w + 1))
    (oneTailBand (h true) p w 1) (oneTailBand (h true) p w 0)
    (Shields.toeplitzLower (noTailConnection (h true) p q) (w + 1))
    (oneTailBand (f false) p w 1) (oneTailBand (f false) p w 0)
    (Shields.toeplitzLower (noTailConnection (f false) p q) (w + 1))
    (oneTailBand (f true) p w 1) (oneTailBand (f true) p w 0)
    (Shields.toeplitzLower (noTailConnection (f true) p q) (w + 1)) ?_ ?_ ?_ ?_
  · rw [← pathEdge_diag_sub, ← pathEdge_diag_sub, ← pathEdge_diag_sub, ← pathEdge_diag_sub]
    calc _ = (pathEdge _ _ (oneTailBand (h false) p w 1) (oneTailBand (h false) p w 1) +
              pathEdge _ _ (oneTailBand (h true) p w 1) (oneTailBand (h true) p w 1)) -
            (pathEdge _ _ (oneTailBand (h false) p w 0) (oneTailBand (h false) p w 1) +
              pathEdge _ _ (oneTailBand (h true) p w 0) (oneTailBand (h true) p w 1)) := by abel
      _ = _ := by rw [o12, o01]; abel
  · intro i
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← w1']; exact window_connection_first_column (h false) (a := p) hq rfl ha1 i
    · rw [← w1']; exact window_connection_first_column (h true) (a := p) hq rfl ha1 i
    · rw [← w1']; exact window_connection_first_column (f false) (a := p) hq rfl ha1 i
    · rw [← w1']; exact window_connection_first_column (f true) (a := p) hq rfl ha1 i
  · intro i j hi
    refine ⟨?_, ?_⟩
    · rw [sf1]; simp
    · rw [Matrix.sub_apply, st0 i j hi]; simp
  · have e1 := hB1
    have e0 := hB0
    calc _ = (oneTailBand (h false) p w 1 + oneTailBand (h true) p w 1) -
          (oneTailBand (h false) p w 0 + oneTailBand (h true) p w 0) := by abel
      _ = _ := by rw [e1, e0]; abel

end SkewRestorationBash
