/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.OrdinaryNoTailsOriginalRegular
import SkewRestorationBash.OrdinaryNoTailsRegularEnergy

/-!
# Internal marked regular stationarity in the original readings

At every genuine internal grid compare the full Laurent node and self
trace; at every original edge compare both actual moving terms before
extracting the regular coefficient. This leaves strictly lower regular
connections, so the same upper-diagonal energy applies without a pole
error. The end cap flags are handled separately, not by adding an
unobserved terminal row to the proper whole.
-/

open scoped Matrix

namespace SkewRestorationBash

open Polynomial SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (CohField)

variable {w : ℕ}
local notation "Low" => markedCapLowerField w
local notation "Seat" => Fin (w + 1)
local notation "Mat" K => Matrix Seat Seat K

private theorem no_tail_reg_shift_map {K L : Type*} [Field K] [Field L]
    (f : L →+* K) (q : ℕ) : (ordinaryStrideShift L (w + 1) q).map f =
      ordinaryStrideShift K (w + 1) q := by
  ext i j
  simp only [Matrix.map_apply, ordinaryStrideShift, Matrix.of_apply]
  split_ifs <;> simp only [map_one, map_zero]

private theorem no_tail_reg_column_toeplitz {K : Type*} [Field K]
    (A : Mat K) (q : Seat) :
    Shields.toeplitzLower (columnCoefficients (A *ᵥ Pi.single q 1)) (w + 1) =
      noTailColumnMultiplier A q := by
  rw [Matrix.mulVec_single_one]
  apply Matrix.ext
  intro i j
  rw [Shields.toeplitzLower_apply]
  change (if j.val ≤ i.val then columnCoefficients (fun k => A k q) (i.val - j.val) else 0) =
    (if j.val ≤ i.val then A ⟨i.val - j.val, (Nat.sub_le _ _).trans_lt i.isLt⟩ q else 0)
  by_cases h : j.val ≤ i.val
  · rw [ite_eq_left h, ite_eq_left h, columnCoefficients,
      dite_eq_left ((Nat.sub_le _ _).trans_lt i.isLt)]
  · rw [ite_eq_right h, ite_eq_right h]

private theorem no_tail_reg_column_map {K L : Type*} [Field K] [Field L]
    (f : L →+* K) (u : K) (A B : Mat L) (q : Seat) :
    noTailColumnMultiplier (A.map f + u • B.map f) q =
      (noTailColumnMultiplier A q).map f + u • (noTailColumnMultiplier B q).map f := by
  ext i j
  simp only [noTailColumnMultiplier, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply]
  split_ifs <;> simp only [map_zero, smul_zero, add_zero]

private theorem no_tail_reg_column_toeplitz_map {K L : Type*} [Field K] [Field L]
    (f : L →+* K) (A : Mat L) (q : Seat) :
    (noTailColumnMultiplier A q).map f =
      Shields.toeplitzLower (columnCoefficients (A.map f *ᵥ Pi.single q 1)) (w + 1) := by
  rw [no_tail_reg_column_toeplitz]
  ext i j
  simp only [noTailColumnMultiplier, Matrix.of_apply, Matrix.map_apply]
  split_ifs <;> simp only [map_zero]

private theorem no_tail_reg_col_zero {K : Type*} [Field K] (A : Mat K)
    (hA : ∀ q, A 0 q = 0) (q : Seat) :
    columnCoefficients (A *ᵥ Pi.single q 1) 0 = 0 := by
  rw [Matrix.mulVec_single_one, columnCoefficients, dite_eq_left (Nat.succ_pos w)]
  exact hA q

private theorem no_tail_reg_original_bound {N M p j : ℕ}
    (hN : N + 1 = M * p + w) (hp : w < p) (hj : j < M) :
    j * p + (w + 1) ≤ N + 1 := by
  have h := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hj)
  rw [Nat.succ_mul] at h
  omega

private theorem no_tail_reg_original_band {N p j : ℕ} (D : NoTailRead N)
    (h : j * p + (w + 1) ≤ N + 1) :
    oneTailBand D p w j = D.Q.submatrix (strideWindow h) (strideWindow h) :=
  dite_eq_left h

private theorem no_tail_reg_actual_projection {N M p j t : ℕ} (R : NoTailRead N)
    (hN : N + 1 = M * p + w) (hp : w < p) (ht : 0 < t) (hjt : j + t < M)
    (c₀ : HasPhysicalSquareCutBefore R.diagram (j * p))
    (c₁ : HasPhysicalSquareCutBefore R.diagram ((j + t) * p + (w + 1)))
    (cu : HasPhysicalSquareCutBefore R.diagram (t * p)) (q : Seat) :
    let hl := no_tail_reg_original_bound hN hp (show j < M by omega)
    let hr := no_tail_reg_original_bound hN hp hjt
    (matrixDerivative (rawLetterDerivation (t * p + q.val)) R.Q).submatrix
      (strideWindow hr) (strideWindow hl) = oneTailMarkedEdge R p w j t q := by
  intro hl hr
  have hu := no_tail_reg_original_bound hN hp (show t < M by omega)
  let u := strideWindow hu q
  have hshift : j * p + t * p = (j + t) * p := (Nat.add_mul j t p).symm
  have hb : j * p + t * p + (w + 1) ≤ N + 1 := by rw [hshift]; exact hr
  have hWin : strideWindow hb = strideWindow hr := by
    funext k
    apply Fin.ext
    change j * p + t * p + k.val = (j + t) * p + k.val
    rw [hshift]
  have hc : HasPhysicalSquareCutBefore R.diagram (j * p + t * p + (w + 1)) := by rwa [hshift]
  have hpos : 0 < t * p := Nat.mul_pos ht (by omega)
  have hproj := ordinary_no_tail_projected_physical R.diagram R.top hl hb u rfl
    (by change 0 < t * p + q.val; omega) c₀ hc cu
  let X := R.Q.submatrix (strideWindow hu) (strideWindow hu)
  have hCol := (ordinary_no_tail_actual_marked_column R hu cu q).2
  have hGauge : Shields.toeplitzLower
      (fun k => columnCoefficients (R.Q *ᵥ Pi.single u 1) (t * p + k)) (w + 1) =
      noTailColumnMultiplier X q := by
    ext i k
    rw [Shields.toeplitzLower_apply]
    change (if k.val ≤ i.val then
      columnCoefficients (R.Q *ᵥ Pi.single u 1) (t * p + (i.val - k.val)) else 0) =
      if k.val ≤ i.val then X ⟨i.val - k.val, (Nat.sub_le _ _).trans_lt i.isLt⟩ q else 0
    by_cases h : k.val ≤ i.val
    · rw [ite_eq_left h, ite_eq_left h]
      exact hCol ⟨i.val - k.val, (Nat.sub_le _ _).trans_lt i.isLt⟩
    · rw [ite_eq_right h, ite_eq_right h]
  change (matrixDerivative (rawLetterDerivation (t * p + q.val)) R.Q).submatrix
      (strideWindow hb) (strideWindow hl) =
      pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
        (Shields.toeplitzLower
          (fun k => columnCoefficients (R.Q *ᵥ Pi.single u 1) (t * p + k)) (w + 1))
        (R.Q.submatrix (strideWindow hl) (strideWindow hl))
        (R.Q.submatrix (strideWindow hb) (strideWindow hb)) at hproj
  rw [hWin, hGauge] at hproj
  rw [oneTailMarkedEdge, no_tail_reg_column_toeplitz, no_tail_reg_original_band R hu,
    no_tail_reg_original_band R hl, no_tail_reg_original_band R hr]
  exact hproj

private theorem no_tail_reg_map_add (f : Low →+* CohField) (A B : Mat Low) :
    (A + B).map f = A.map f + B.map f := f.mapMatrix.map_add A B

set_option maxHeartbeats 1000000 in
-- The four intact projections are all compared before extracting the regular part.
/-- On the unchanged mate the actual regular upper entries are constant
from the true initial cap through the internal marked windows. In each
source direction the regular inverse is the same native proper square.
All observations are taken on the intact original parent. -/
theorem ordinary_no_tail_regular_stationarity {F H : Diagram} {N M p : ℕ}
    (hF : IsConnectedSkew F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hNF : span F = N + 1) (hNH : span H = N + 1)
    (hN : N + 1 = M * p + w) (hw : 0 < w) (hp : w < p) (hM : 2 ≤ M)
    (cf : OrdinaryRibbonGridCuts F M p w) (cfr : OrdinaryRibbonGridCuts (rotate F) M p w)
    (ch : OrdinaryRibbonGridCuts H M p w) (chr : OrdinaryRibbonGridCuts (rotate H) M p w)
    (α : Low) (C : Bool → ℕ → Mat Low) (S : Bool → Mat Low)
    (hpole spole : Bool → ℕ → Mat Low)
    (hFirst : ∀ σ j, 0 < j → j < M → ∀ q, C σ j 0 q = 0)
    (hm : let h := oneTailOriginalRead H hH hNH
      ∀ σ j, j < M → oneTailBand (h σ) p w j =
        (C σ j).map (noTailLowerEmbedding w) +
          (noTailTopEval w (X - Polynomial.C α))⁻¹ • (hpole σ j).map (noTailLowerEmbedding w))
    (hf : let f := oneTailOriginalRead F hF hNF
      ∀ σ j, j < M → oneTailBand (f σ) p w j =
        (S σ).map (noTailLowerEmbedding w) +
          (noTailTopEval w (X - Polynomial.C α))⁻¹ • (spole σ j).map (noTailLowerEmbedding w)) :
    ∀ σ j, j < M → ∀ i k : Seat, i ≤ k → C σ j i k = C σ 0 i k := by
  classical
  let m := oneTailOriginalRead H hH hNH
  let s := oneTailOriginalRead F hF hNF
  let e := noTailTopEval w
  let f := noTailLowerEmbedding w
  let u := (e (X - Polynomial.C α))⁻¹
  let L := M - 1
  have hL : 0 < L := by dsimp only [L]; omega
  have he : Function.Injective e := positiveRawEmbedding.injective.comp (marked_cap_raw_eval_injective hw)
  have hConst : e.comp Polynomial.C = f := by
    ext c
    change positiveRawEmbedding (markedCapRawEval w (Polynomial.C c)) =
      positiveRawEmbedding ((algebraMap Low PhysicalCoframeField) c)
    exact congrArg positiveRawEmbedding (Polynomial.aeval_C (physicalCoframeLetters w) c)
  have hPair : (m false).Q + (m true).Q = (s false).Q + (s true).Q :=
    no_tail_q_pair hF hH hs (s false).top (s true).top (m false).top (m true).top
  have hPos : 1 < N + 1 := by
    have hle : p ≤ M * p := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have node (j : ℕ) (hjM : j < M) : C false j + C true j = S false + S true := by
    apply ordinary_no_tail_original_regular_node e he α (fun σ => C σ j) (fun σ => hpole σ j)
      S (fun σ => spole σ j)
    dsimp only
    rw [hConst, ← hm false j hjM, ← hm true j hjM, ← hf false j hjM, ← hf true j hjM]
    exact ordinary_one_tail_original_band_pair hF hH hs hNF hNH hN hp hjM
  have qcut (j : ℕ) (hjM : j < M) (R : NoTailRead N)
      (hR : R ∈ ({m false, m true, s false, s true} : Set (NoTailRead N))) :
      HasPhysicalSquareCutBefore R.diagram (j * p) ∧
        HasPhysicalSquareCutBefore R.diagram (j * p + (w + 1)) := by
    have receipt (D : Diagram) (h : OrdinaryRibbonGridCuts D M p w) :
        HasPhysicalSquareCutBefore D (j * p) ∧ HasPhysicalSquareCutBefore D (j * p + (w + 1)) := by
      refine ⟨?_, by simpa only [Nat.add_assoc] using h.2 j hjM⟩
      by_cases hj : j = 0
      · rw [hj, Nat.zero_mul]
        intro i
        exact ⟨fun hh => (Nat.not_lt_zero _ hh).elim, fun hh => (Nat.not_lt_zero _ hh).elim⟩
      · exact h.1 j (Nat.pos_of_ne_zero hj) hjM.le
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
    rcases hR with rfl | rfl | rfl | rfl
    · exact receipt _ ch
    · exact receipt _ chr
    · exact receipt _ cf
    · exact receipt _ cfr
  have self (j : ℕ) (hjM : j < M) (q : Seat) :
      let T := ordinaryStrideShift Low (w + 1) q.val
      tracePair T T (C false j) (C false j) + tracePair T T (C true j) (C true j) =
        tracePair T T (S false) (S false) + tracePair T T (S true) (S true) := by
    intro T
    have b := no_tail_reg_original_bound hN hp hjM
    have hT : T.map f = ordinaryStrideShift CohField (w + 1) q.val := no_tail_reg_shift_map f q.val
    apply ordinary_no_tail_original_regular_self e he α T (fun σ => C σ j) (fun σ => hpole σ j)
      S (fun σ => spole σ j)
    dsimp only
    rw [hConst, hT, ← hm false j hjM, ← hm true j hjM, ← hf false j hjM, ← hf true j hjM]
    have hh := no_tail_self_of_original_pair m s hPair b hPos
      (fun D hd => (qcut j hjM D hd).1) (fun D hd => (qcut j hjM D hd).2) q.isLt
    simpa only [← no_tail_reg_original_band _ b] using hh
  have edge (j t : ℕ) (ht : 0 < t) (hjt : j + t < M) (q : Seat) :
      let T := ordinaryStrideShift Low (w + 1) q.val
      let W (σ : Bool) := noTailColumnMultiplier (C σ t) q
      let Z (σ : Bool) := noTailColumnMultiplier (S σ) q
      pathEdge T (W false) (C false j) (C false (j + t)) +
        pathEdge T (W true) (C true j) (C true (j + t)) =
        pathEdge T (Z false) (S false) (S false) + pathEdge T (Z true) (S true) (S true) := by
    intro T W Z
    have hjM : j < M := by omega
    have htM : t < M := by omega
    have hT : T.map f = ordinaryStrideShift CohField (w + 1) q.val := no_tail_reg_shift_map f q.val
    apply ordinary_no_tail_original_regular_edge e he α T W
      (fun σ => noTailColumnMultiplier (hpole σ t) q) (fun σ => C σ j) (fun σ => hpole σ j)
      (fun σ => C σ (j + t)) (fun σ => hpole σ (j + t)) Z
      (fun σ => noTailColumnMultiplier (spole σ t) q) S (fun σ => spole σ j)
      S (fun σ => spole σ (j + t))
    dsimp only [W, Z]
    rw [hConst, hT, ← hm false j hjM, ← hm true j hjM, ← hf false j hjM, ← hf true j hjM,
      ← hm false (j + t) hjt, ← hm true (j + t) hjt, ← hf false (j + t) hjt, ← hf true (j + t) hjt]
    rw [← no_tail_reg_column_map, ← no_tail_reg_column_map, ← no_tail_reg_column_map,
      ← no_tail_reg_column_map, ← hm false t htM, ← hm true t htM, ← hf false t htM, ← hf true t htM]
    have hJ := no_tail_reg_original_bound hN hp hjM
    have hK := no_tail_reg_original_bound hN hp hjt
    have hpj (R : NoTailRead N) (hR : R ∈ ({m false, m true, s false, s true} : Set (NoTailRead N))) :
        (matrixDerivative (rawLetterDerivation (t * p + q.val)) R.Q).submatrix
          (strideWindow hK) (strideWindow hJ) = oneTailMarkedEdge R p w j t q :=
      no_tail_reg_actual_projection R hN hp ht hjt (qcut j hjM R hR).1
        (qcut (j + t) hjt R hR).2 (qcut t htM R hR).1 q
    have hh := no_tail_differentiate_pair m s hPair (t * p + q.val)
      (strideWindow hJ) (strideWindow hK)
    dsimp only at hh
    rw [hpj (m false) (by simp), hpj (m true) (by simp),
      hpj (s false) (by simp), hpj (s true) (by simp)] at hh
    simpa only [oneTailMarkedEdge, no_tail_reg_column_toeplitz] using hh
  let B (σ : Bool) (j : ℕ) := (C σ j).map f
  let D (σ : Bool) := (S σ).map f
  let c (σ : Bool) (t q : ℕ) : ℕ → CohField := if h : q < w + 1 then
    columnCoefficients ((C σ t).map f *ᵥ Pi.single (⟨q, h⟩ : Seat) 1) else 0
  let d (σ : Bool) (_t q : ℕ) : ℕ → CohField := if h : q < w + 1 then
    columnCoefficients ((S σ).map f *ᵥ Pi.single (⟨q, h⟩ : Seat) 1) else 0
  have hn (r : ℕ) (hr : r ≤ L) : B false r + B true r = D false + D true := by
    have h := congrArg (fun A : Mat Low => A.map f) (node r (by dsimp only [L] at hr; omega))
    simpa only [B, D, no_tail_reg_map_add] using h
  have hSelf (r : ℕ) (hr : r ≤ L) (q : ℕ) (hq : q < w + 1) :
      let T := ordinaryStrideShift CohField (w + 1) q
      tracePair T T (B false r) (B false r) + tracePair T T (B true r) (B true r) =
        tracePair T T (D false) (D false) + tracePair T T (D true) (D true) := by
    have hx := self r (by dsimp only [L] at hr; omega) ⟨q, hq⟩
    have h := congrArg f hx
    simpa only [B, D, map_add, ← no_tail_map_trace_pair, no_tail_reg_shift_map] using h
  have hEdge (r t q : ℕ) (ht : t = 1 ∨ t = L) (hrt : r + t ≤ L) (hq : q < w + 1) :
      let T := ordinaryStrideShift CohField (w + 1) q
      pathEdge T (Shields.toeplitzLower (c false t q) (w + 1)) (B false r) (B false (r + t)) +
        pathEdge T (Shields.toeplitzLower (c true t q) (w + 1)) (B true r) (B true (r + t)) =
        pathEdge T (Shields.toeplitzLower (d false t q) (w + 1)) (D false) (D false) +
        pathEdge T (Shields.toeplitzLower (d true t q) (w + 1)) (D true) (D true) := by
    have ht₀ : 0 < t := by rcases ht with ht | ht <;> omega
    have hrt' : r + t < M := by dsimp only [L] at hrt; omega
    have h := congrArg (fun A : Mat Low => A.map f) (edge r t ht₀ hrt' ⟨q, hq⟩)
    simpa only [B, D, c, d, dite_eq_left hq, no_tail_reg_map_add, ← no_tail_map_path_edge,
      no_tail_reg_shift_map, no_tail_reg_column_toeplitz_map] using h
  have hOpp (q : ℕ) (hq : q < w + 1) : c false L q 0 - c true L q 0 =
      -(c false 1 q 0 - c true 1 q 0) := by
    have hc (σ : Bool) (t : ℕ) (ht : 0 < t) (htM : t < M) : c σ t q 0 = 0 := by
      dsimp only [c]
      rw [dite_eq_left hq]
      exact no_tail_reg_col_zero _ (fun y => by rw [Matrix.map_apply, hFirst σ t ht htM, map_zero]) ⟨q, hq⟩
    have hLM : L < M := by dsimp only [L]; omega
    rw [hc false L hL hLM, hc true L hL hLM, hc false 1 (by decide) (by omega),
      hc true 1 (by decide) (by omega), sub_self, neg_zero]
  intro σ j hjM i k hik
  have hu := ordinary_no_tail_stationary_upper B D c d hL hn hSelf hEdge hOpp
    j (by dsimp only [L]; omega) i k hik
  have h₀ : C false j i k = C false 0 i k := f.injective hu
  cases σ
  · exact h₀
  · have hNode := congrArg (fun A : Mat Low => A i k) ((node j hjM).trans (node 0 (by omega)).symm)
    change C false j i k + C true j i k = C false 0 i k + C true 0 i k at hNode
    rw [h₀] at hNode
    exact add_left_cancel hNode

end SkewRestorationBash
