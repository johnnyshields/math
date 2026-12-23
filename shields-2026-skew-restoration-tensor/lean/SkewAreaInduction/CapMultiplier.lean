-- TODO-COPIED: skew-area-induction/lean/SkewAreaInduction/CapMultiplier.lean (imported by the absorbed window-exit modules)
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewAreaInduction/CapMultiplier.lean (dependency closure of the cell admission)
import SkewCofactorIndependence.CornerMinors
import SkewCofactorIndependence.OrdinaryReadings
import SkewCoframeRigidity.Splice
import SkewCoframeRigidity.Stationary.BCell
import SkewGluing.OlsonHarris.Plan.Kernel.Independence
import SkewGluing.OlsonHarris.Plan.MurnaghanNakayama.Beta
import SkewGluing.TransposeSchur

/-!
# Degree and support bounds for a fixed-cap multiplier

A complete literal splice has one fewer row than the sum of the input ranks. Transposition
takes it to the reverse-order scalar attachment, whose determinant differs from the product
of the two whole determinants by the genuine splice. These two ordinary degree bounds
confine the Schur expansion to a rectangle, by the least-squared-index straight diagonals.
-/

namespace SkewAreaInduction

open MvPolynomial SkewCofactorIndependence SkewCoframeRigidity SkewGluing

/-- A polynomial quotient of a difference inherits the greater ordinary-degree bound, less the
ordinary degree of its nonzero divisor. This includes a zero quotient. -/
theorem totalDegree_factor_le_of_sub {f j a b : Lambda} {d : ℕ}
    (hf : f ≠ 0) (heq : a - b = f * j)
    (ha : a.totalDegree ≤ f.totalDegree + d) (hb : b.totalDegree ≤ f.totalDegree + d) :
    j.totalDegree ≤ d := by
  by_cases hj : j = 0
  · simp [hj]
  have h := (totalDegree_sub a b).trans (max_le ha hb)
  rw [heq, totalDegree_mul_of_isDomain hf hj] at h
  exact Nat.le_of_add_le_add_left h

/-- The ordinary complete-generator degree of the quotient in an actual fixed-cap comparison
is at most the number of rows of the cap minus one. All flags and units remain in `splice`. -/
theorem splice_multiplier_totalDegree_le {k u v : ℕ}
    {K : BetaDiagram (k + 1)} {U : BetaDiagram (u + 1)} {V : BetaDiagram (v + 1)}
    (hK : IsNorm K) (hU : IsNorm U) (hV : IsNorm V)
    (hown : U.schur = V.schur) {J : Lambda}
    (hquot : (splice K U hK hU).schur - (splice K V hK hV).schur = U.schur * J) :
    J.totalDegree ≤ k := by
  apply totalDegree_factor_le_of_sub U.schur_ne_zero hquot
  · rw [(splice K U hK hU).schur_totalDegree, U.schur_totalDegree]
    omega
  · rw [(splice K V hK hV).schur_totalDegree, hown, V.schur_totalDegree]
    omega

private theorem complete_eq_hh (d : ℤ) : complete d = hh d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · rw [complete_of_neg hd, hh_of_neg hd]
  · rw [complete_zero, hh_zero]
  · let t : ℕ+ := ⟨d.toNat, by omega⟩
    have ht : ((t : ℕ) : ℤ) = d := by
      change (d.toNat : ℤ) = d
      omega
    rw [← ht, complete_nat, hh_pnat]

private def connectedBetaPair {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) : Profile.BetaPair n where
  xi := D.row
  zeta := D.col
  xi_strictAnti := D.row_strictAnti
  zeta_strictAnti := D.col_strictAnti
  zeta_last := hN
  zeta_le_xi_succ i := hD.2 i.castSucc (Nat.succ_lt_succ i.isLt)
  xi_last_pos := by simpa only [hN] using D.row_nonempty (Fin.last n)

/-- The profile with the same full flags as the normalized connected beta diagram. -/
def connectedBetaProfile {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) : Profile n :=
  (Profile.equivBetaPair (n := n)).symm (connectedBetaPair D hN hD)

private theorem connectedBetaProfile_pair {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) :
    (connectedBetaProfile D hN hD).toBetaPair = connectedBetaPair D hN hD :=
  (Profile.equivBetaPair (n := n)).apply_symm_apply _

/-- A profile supplies its actual full beta diagram, before taking any determinant. -/
private def capBetaOfProfile {n : ℕ} (P : Profile n) : BetaDiagram (n + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty := P.toBetaPair.zeta_lt_xi

/-- Both readings are the same physical determinant over the rational complete generators. -/
private theorem capBetaOfProfile_schur {n : ℕ} (P : Profile n) :
    (capBetaOfProfile P).schur = P.schur := by
  unfold BetaDiagram.schur Profile.schur
  congr 1
  apply Matrix.ext
  intro i j
  exact complete_eq_hh _

/-- The profile conversion preserves the entire own function. -/
theorem connectedBetaProfile_schur {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) : (connectedBetaProfile D hN hD).schur = D.schur := by
  rw [← capBetaOfProfile_schur]
  have h := connectedBetaProfile_pair D hN hD
  have hx := congrArg Profile.BetaPair.xi h
  have hy := congrArg Profile.BetaPair.zeta h
  change (connectedBetaProfile D hN hD).xi = D.row at hx
  change (connectedBetaProfile D hN hD).zeta = D.col at hy
  unfold BetaDiagram.schur
  congr 1
  apply Matrix.ext
  intro i j
  change complete ((connectedBetaProfile D hN hD).xi i - (connectedBetaProfile D hN hD).zeta j) =
    complete (D.row i - D.col j)
  rw [hx, hy]

/-- For a normalized connected diagram, the column count minus one is the span minus the row
count. In particular `k + lastCol - 1` is the signed `span - 2` ceiling for a nonconstant
multiplier. -/
theorem connectedBetaProfile_lastCol {k : ℕ} (K : BetaDiagram (k + 1))
    (hK : IsNorm K) (hKc : K.Connected) :
    ((connectedBetaProfile K hK hKc).lastCol : ℤ) = K.row 0 - k - 1 := by
  have hx := congrArg Profile.BetaPair.xi (connectedBetaProfile_pair K hK hKc)
  change (connectedBetaProfile K hK hKc).xi = K.row at hx
  rw [Profile.lastCol_eq, hx]

/-- The reverse-order actual genuine splice of the conjugates of the two normalized diagrams.
This is not the whole function of the transpose of their original genuine splice. -/
noncomputable def conjugateGenuineSplice {k u : ℕ}
    (K : BetaDiagram (k + 1)) (U : BetaDiagram (u + 1))
    (hK : IsNorm K) (hU : IsNorm U) (hKc : K.Connected) (hUc : U.Connected) : Lambda :=
  let A := (connectedBetaProfile K hK hKc).transpose
  let B := (connectedBetaProfile U hU hUc).transpose
  (splice (capBetaOfProfile B) (capBetaOfProfile A) B.zeta_last A.zeta_last).schur

private def scalarSpliceRows {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) : Fin ((k + 1) + (u + 1)) → ℤ :=
  Fin.append (fun i => U.row 0 + K.row i) U.row

private def scalarSpliceCols {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) : Fin ((k + 1) + (u + 1)) → ℤ :=
  Fin.append (fun j => U.row 0 + K.col j) U.col

/-- The native scalar seam retains the two flags at the cut that the genuine splice deletes. -/
noncomputable def scalarSpliceSchur {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) : Lambda :=
  (betaBoard (scalarSpliceRows K U) (scalarSpliceCols K U)).det

private theorem strictAnti_scalar_append {n m : ℕ} {r : Fin n → ℤ} {s : Fin m → ℤ}
    (hr : StrictAnti r) (hs : StrictAnti s) (hsep : ∀ i j, s j < r i) :
    StrictAnti (Fin.append r s) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;>
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;> intro h
  · simpa only [Fin.append_left] using hr (show i < j from h)
  · simpa only [Fin.append_left, Fin.append_right] using hsep i j
  · have hj := j.isLt
    change n + i.val < j.val at h
    omega
  · have h' : i < j := by
      change n + i.val < n + j.val at h
      change i.val < j.val
      omega
    simpa only [Fin.append_right] using hs h'

/-- Scalar concatenation is a connected native diagram; its actual common
index-zero seam is retained. Its span is the sum of the two original spans. -/
theorem scalarSpliceSchur_connected {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U)
    (hKc : K.Connected) (hUc : U.Connected) :
    ∃ B : BetaDiagram ((k + 1) + (u + 1)), B.Connected ∧
      B.schur = scalarSpliceSchur K U ∧ B.largestLabel = K.largestLabel + U.largestLabel := by
  let B : BetaDiagram ((k + 1) + (u + 1)) :=
    { row := scalarSpliceRows K U
      col := scalarSpliceCols K U
      row_strictAnti := strictAnti_scalar_append
        (fun _ _ h => add_lt_add_right (K.row_strictAnti h) _)
        U.row_strictAnti (fun i j =>
          (U.row_strictAnti.antitone (Fin.zero_le j)).trans_lt
            (lt_add_of_pos_right _ ((col_nonneg K hK i).trans_lt (K.row_nonempty i))))
      col_strictAnti := strictAnti_scalar_append
        (fun _ _ h => add_lt_add_right (K.col_strictAnti h) _)
        U.col_strictAnti (fun i j =>
          (U.col_strictAnti.antitone (Fin.zero_le j)).trans_lt
            ((U.row_nonempty 0).trans_le (le_add_of_nonneg_right (col_nonneg K hK i))))
      row_nonempty := fun i => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) i
        · simpa only [scalarSpliceRows, scalarSpliceCols, Fin.append_left] using
            add_lt_add_right (K.row_nonempty j) (U.row 0)
        · simpa only [scalarSpliceRows, scalarSpliceCols, Fin.append_right] using U.row_nonempty j }
  refine ⟨B, ⟨by omega, ?_⟩, rfl, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · intro hj
      by_cases h : j.val + 1 < k + 1
      · let j' : Fin (k + 1) := ⟨j.val + 1, h⟩
        have he : (⟨(Fin.castAdd (u + 1) j).val + 1, hj⟩ : Fin ((k + 1) + (u + 1))) =
            Fin.castAdd (u + 1) j' := Fin.ext rfl
        rw [he]
        simpa only [B, scalarSpliceRows, scalarSpliceCols, Fin.append_left] using
          add_le_add_right (hKc.2 j h) (U.row 0)
      · have hlast : j = Fin.last k := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
        subst j
        have he : (⟨(Fin.castAdd (u + 1) (Fin.last k)).val + 1, hj⟩ :
            Fin ((k + 1) + (u + 1))) = Fin.natAdd (k + 1) 0 := Fin.ext rfl
        rw [he]
        simpa only [B, scalarSpliceRows, scalarSpliceCols, Fin.append_left, Fin.append_right,
          hK, add_zero] using (le_refl (U.row 0))
    · intro hj
      have h' : j.val + 1 < u + 1 := by change k + 1 + j.val + 1 < _ at hj; omega
      let j' : Fin (u + 1) := ⟨j.val + 1, h'⟩
      have he : (⟨(Fin.natAdd (k + 1) j).val + 1, hj⟩ : Fin ((k + 1) + (u + 1))) =
          Fin.natAdd (k + 1) j' := Fin.ext (by simp [Fin.val_natAdd, j', Nat.add_assoc])
      rw [he]
      simpa only [B, scalarSpliceRows, scalarSpliceCols, Fin.append_right] using hUc.2 j h'
  · have hzero : (0 : Fin ((k + 1) + (u + 1))) = Fin.castAdd (u + 1) 0 := Fin.ext rfl
    have hlast : Fin.last (k + 1 + u) = Fin.natAdd (k + 1) (Fin.last u) := Fin.ext rfl
    change scalarSpliceRows K U 0 - scalarSpliceCols K U (Fin.last (k + 1 + u)) =
      (K.row 0 - K.col (Fin.last k)) + (U.row 0 - U.col (Fin.last u))
    rw [hzero, hlast]
    simp only [scalarSpliceRows, scalarSpliceCols, Fin.append_left, Fin.append_right,
      hK, hU, sub_zero]
    ring

private theorem scalarSplice_minor {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U) :
    let r : Fin ((k + 1) + (u + 1)) := Fin.natAdd (k + 1) (0 : Fin (u + 1))
    let s : Fin ((k + 1) + (u + 1)) := Fin.castAdd (u + 1) (Fin.last k)
    ((betaBoard (scalarSpliceRows K U) (scalarSpliceCols K U)).submatrix
      r.succAbove s.succAbove).det = (splice K U hK hU).schur := by
  dsimp only
  let e : Fin (k + u + 1) ≃ Fin ((k + 1) + u) := finCongr (by omega)
  rw [← Matrix.det_submatrix_equiv_self e]
  unfold BetaDiagram.schur
  congr 1
  refine Matrix.ext fun i j => ?_
  change complete
    (scalarSpliceRows K U ((Fin.natAdd (k + 1) (0 : Fin (u + 1))).succAbove (e i)) -
      scalarSpliceCols K U ((Fin.castAdd (u + 1) (Fin.last k)).succAbove (e j))) =
    complete (spliceRow K U i - spliceCol K U j)
  have hv (x : Fin (k + u + 1)) : (e x : ℕ) = (x : ℕ) := rfl
  congr 1
  congr 1
  · by_cases hi : i.val < k + 1
    · rw [spliceRow_top _ _ _ hi, Fin.succAbove_of_castSucc_lt _ _ (by
        change (e i : ℕ) < k + 1
        rwa [hv])]
      have he : (e i).castSucc =
          Fin.castAdd (u + 1) (⟨i.val, hi⟩ : Fin (k + 1)) := Fin.ext (hv i)
      rw [he, scalarSpliceRows, Fin.append_left]
    · rw [spliceRow_bot _ _ _ hi, Fin.succAbove_of_le_castSucc _ _ (by
        change k + 1 ≤ (e i : ℕ)
        rw [hv]
        omega)]
      have he : (e i).succ =
          Fin.natAdd (k + 1) (⟨i.val - k, by have := i.isLt; omega⟩ : Fin (u + 1)) := by
        apply Fin.ext
        change (e i : ℕ) + 1 = k + 1 + (i.val - k)
        rw [hv]
        omega
      rw [he, scalarSpliceRows, Fin.append_right]
  · by_cases hj : j.val < k
    · rw [spliceCol_top _ _ _ hj, Fin.succAbove_of_castSucc_lt _ _ (by
        change (e j : ℕ) < k
        rwa [hv])]
      have he : (e j).castSucc =
          Fin.castAdd (u + 1) (⟨j.val, by omega⟩ : Fin (k + 1)) := Fin.ext (hv j)
      rw [he, scalarSpliceCols, Fin.append_left]
    · rw [spliceCol_bot _ _ _ hj, Fin.succAbove_of_le_castSucc _ _ (by
        change k ≤ (e j : ℕ)
        rw [hv]
        omega)]
      have he : (e j).succ =
          Fin.natAdd (k + 1) (⟨j.val - k, by have := j.isLt; omega⟩ : Fin (u + 1)) := by
        apply Fin.ext
        change (e j : ℕ) + 1 = k + 1 + (j.val - k)
        rw [hv]
        omega
      rw [he, scalarSpliceCols, Fin.append_right]

/-- The complete scalar determinant is the product of the two own determinants minus the
genuine splice. The sole lower-left crossing is the actual index-zero unit at the cut. -/
theorem scalarSpliceSchur_eq_mul_sub {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U) :
    scalarSpliceSchur K U = K.schur * U.schur - (splice K U hK hU).schur := by
  classical
  let M := betaBoard (scalarSpliceRows K U) (scalarSpliceCols K U)
  let r : Fin ((k + 1) + (u + 1)) := Fin.natAdd (k + 1) (0 : Fin (u + 1))
  let s : Fin ((k + 1) + (u + 1)) := Fin.castAdd (u + 1) (Fin.last k)
  let v : Fin ((k + 1) + (u + 1)) → Lambda := fun i => if i = r then 1 else 0
  let t : Fin ((k + 1) + (u + 1)) → Lambda :=
    Fin.append (fun i => K.matrix i (Fin.last k)) (fun _ => 0)
  have hcast_ne (i : Fin (k + 1)) : Fin.castAdd (u + 1) i ≠ r := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = k + 1 at hv
    omega
  have hnat_ne (i : Fin (u + 1)) : Fin.natAdd (k + 1) i ≠ s := by
    intro he
    have hv := congrArg Fin.val he
    change k + 1 + i.val = k at hv
    omega
  have hcast (j : Fin (k + 1)) :
      Fin.castAdd (u + 1) j = s ↔ j = Fin.last k := by
    constructor
    · intro h
      exact Fin.ext (congrArg (fun x : Fin ((k + 1) + (u + 1)) => x.val) h)
    · rintro rfl
      rfl
  have hnat (i : Fin (u + 1)) : Fin.natAdd (k + 1) i = r ↔ i = 0 := by
    constructor
    · intro h
      have hv := congrArg (fun x : Fin ((k + 1) + (u + 1)) => x.val) h
      change (k + 1) + i.val = (k + 1) + (0 : Fin (u + 1)).val at hv
      exact Fin.ext (Nat.add_left_cancel hv)
    · rintro rfl
      rfl
  have hsplit : (fun i => M i s) = t + v := by
    funext i
    induction i using Fin.addCases with
    | left j =>
        simp only [M, s, t, v, Pi.add_apply, scalarSpliceRows, scalarSpliceCols, betaBoard,
          Matrix.of_apply, Fin.append_left, ite_eq_right (hcast_ne j), add_zero, BetaDiagram.matrix]
        congr 1
        ring
    | right j =>
        simp only [M, s, t, v, Pi.add_apply, scalarSpliceRows, scalarSpliceCols, betaBoard,
          Matrix.of_apply, Fin.append_left, Fin.append_right, hnat, hK, add_zero, zero_add]
        by_cases hj : j = 0
        · simp [hj]
        · have hlt := U.row_strictAnti (Fin.pos_iff_ne_zero.mpr hj)
          rw [complete_of_neg (sub_neg.mpr hlt), ite_eq_right hj]
  have hM : M.updateCol s (t + v) = M := by
    rw [← hsplit, Matrix.updateCol_eq_self]
  have hT : (M.updateCol s t).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks K.matrix
        (Matrix.of fun (i : Fin (k + 1)) (j : Fin (u + 1)) =>
          complete (U.row 0 + K.row i - U.col j)) 0 U.matrix := by
    apply Matrix.ext
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, Matrix.updateCol_apply, hcast,
        Matrix.fromBlocks_apply₁₁]
      by_cases hj : j = Fin.last k
      · subst j
        simp [t]
      · simp only [ite_eq_right hj, M, scalarSpliceRows, scalarSpliceCols, betaBoard,
          Matrix.of_apply, Fin.append_left, BetaDiagram.matrix]
        congr 1
        ring
    · simp [M, hnat_ne j, scalarSpliceRows, scalarSpliceCols, betaBoard]
    · simp only [Matrix.submatrix_apply, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
        Matrix.updateCol_apply, hcast, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      by_cases hj : j = Fin.last k
      · simp [hj, t]
      · have hpos := col_pos_of_ne_last K hK j hj
        have hle := U.row_strictAnti.antitone (Fin.zero_le i)
        simp only [ite_eq_right hj, M, scalarSpliceRows, scalarSpliceCols, betaBoard,
          Matrix.of_apply, Fin.append_left, Fin.append_right]
        have hneg : U.row i - (U.row 0 + K.col j) < 0 := by linarith
        exact complete_of_neg hneg
    · simp [M, hnat_ne j, scalarSpliceRows, scalarSpliceCols, betaBoard, BetaDiagram.matrix]
  have hdetT : (M.updateCol s t).det = K.schur * U.schur := by
    rw [← Matrix.det_submatrix_equiv_self finSumFinEquiv, hT,
      Matrix.det_fromBlocks_zero₂₁, BetaDiagram.schur, BetaDiagram.schur]
  have hdetV : (M.updateCol s v).det = -(splice K U hK hU).schur := by
    let term (i : Fin ((k + 1) + (u + 1))) : Lambda :=
      (-1) ^ (i + s : ℕ) * (M.updateCol s v) i s *
        ((M.updateCol s v).submatrix i.succAbove s.succAbove).det
    have hzero (i : Fin ((k + 1) + (u + 1))) (_ : i ∈ Finset.univ) (hi : i ≠ r) :
        term i = 0 := by
      simp [term, v, hi]
    have hsingle : (∑ i, term i) = term r :=
      Finset.sum_eq_single_of_mem r (Finset.mem_univ r) hzero
    calc
      (M.updateCol s v).det = ∑ i, term i :=
        Matrix.det_succ_column (R := Lambda) (M.updateCol s v) s
      _ = term r := hsingle
      _ = -(splice K U hK hU).schur := by
        have hm : (M.updateCol s v).submatrix r.succAbove s.succAbove =
            M.submatrix r.succAbove s.succAbove := by
          apply Matrix.ext
          intro a b
          simp
        dsimp only [term]
        have hminor : (M.submatrix r.succAbove s.succAbove).det = (splice K U hK hU).schur :=
          scalarSplice_minor K U hK hU
        rw [hm, hminor]
        simp only [Matrix.updateCol_self, v, ite_true, mul_one]
        have hr : r.val = k + 1 := rfl
        have hs : s.val = k := rfl
        rw [hr, hs, show k + 1 + k = 2 * k + 1 by omega, pow_succ, pow_mul]
        simp
  change M.det = _
  rw [← hM, Matrix.det_updateCol_add, hdetT, hdetV, sub_eq_add_neg]

private def capBoundary {n : ℕ} (P : Profile n) (outer : Bool) : YoungDiagram :=
  if outer then P.lam else P.mu

private def capFlag {n : ℕ} (D : BetaDiagram (n + 1)) (outer : Bool)
    (i : Fin (n + 1)) : ℤ :=
  if outer then D.row i else D.col i

private theorem connectedBetaProfile_row {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) (i : Fin (n + 1)) :
    (connectedBetaProfile D hN hD).xi i = D.row i :=
  congrArg (fun p : Profile.BetaPair n => p.xi i) (connectedBetaProfile_pair D hN hD)

private theorem connectedBetaProfile_col {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) (i : Fin (n + 1)) :
    (connectedBetaProfile D hN hD).zeta i = D.col i :=
  congrArg (fun p : Profile.BetaPair n => p.zeta i) (connectedBetaProfile_pair D hN hD)

private theorem mem_connectedBetaProfile_boundary {n : ℕ} (D : BetaDiagram (n + 1))
    (hN : IsNorm D) (hD : D.Connected) (outer : Bool) (i c : ℕ) :
    (i, c) ∈ capBoundary (connectedBetaProfile D hN hD) outer ↔
      ∃ hi : i < n + 1, (c : ℤ) < capFlag D outer ⟨i, hi⟩ + i := by
  cases outer <;> simp [capBoundary, capFlag, Profile.mem_lam, Profile.mem_mu,
    connectedBetaProfile_row, connectedBetaProfile_col]

private theorem columnLen_of_mem_iff {D : YoungDiagram} {c n : ℕ}
    (h : ∀ i : ℕ, (i, c) ∈ D ↔ i < n) : D.colLen c = n := by
  apply le_antisymm
  · by_contra hn
    exact (Nat.lt_irrefl n) ((h n).mp
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hn)))
  · by_contra hn
    exact (Nat.lt_irrefl (D.colLen c)) (YoungDiagram.mem_iff_lt_colLen.mp
      ((h (D.colLen c)).mpr (Nat.lt_of_not_ge hn)))

private theorem capCol_floor {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hD : D.Connected) (i : Fin (n + 1)) : (n : ℤ) ≤ D.col i + (i : ℕ) := by
  let P := connectedBetaProfile D hN hD
  have h := P.muRows_antitone (Fin.le_last i)
  simp only [Profile.muRows, Fin.val_last, P.zeta_last, zero_add, Int.toNat_natCast] at h
  have hn := P.zeta_nonneg i
  have he : P.zeta i = D.col i := connectedBetaProfile_col D hN hD i
  omega

private theorem capFlag_le_top {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hD : D.Connected) (outer : Bool) (i : Fin (n + 1)) :
    capFlag D outer i + (i : ℕ) ≤ D.row 0 := by
  have h := (connectedBetaProfile D hN hD).xi_add_le_xi_zero i
  rw [connectedBetaProfile_row, connectedBetaProfile_row] at h
  have hn := D.row_nonempty i
  cases outer <;> simp only [capFlag, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem capFlag_lower {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hD : D.Connected) (outer : Bool) (i : Fin (n + 1)) :
    (n : ℤ) ≤ capFlag D outer i + (i : ℕ) := by
  have h := capCol_floor D hN hD i
  have hp := D.row_nonempty i
  cases outer <;> simp only [capFlag, Bool.false_eq_true, ite_false, ite_true] <;> omega

private theorem splice_columnLen_left {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U)
    (hKc : K.Connected) (hUc : U.Connected) (outer : Bool) (c : ℕ)
    (hc : (c : ℤ) < U.row 0) :
    (capBoundary (connectedBetaProfile (splice K U hK hU) (splice_norm K U hK hU)
      (splice_connected K U hK hU hKc hUc)) outer).colLen (k + c) =
      k + (capBoundary (connectedBetaProfile U hU hUc) outer).colLen c := by
  apply columnLen_of_mem_iff
  intro i
  rw [mem_connectedBetaProfile_boundary]
  by_cases hi : i < k
  · refine iff_of_true ⟨by omega, ?_⟩ (by omega)
    have hflag : capFlag (splice K U hK hU) outer ⟨i, by omega⟩ =
        U.row 0 + capFlag K outer ⟨i, by omega⟩ := by
      cases outer
      · exact spliceCol_top K U _ hi
      · exact spliceRow_top K U _ (Nat.lt_succ_of_lt hi)
    rw [hflag]
    have h := capFlag_lower K hK hKc outer (⟨i, by omega⟩ : Fin (k + 1))
    change (k : ℤ) ≤ capFlag K outer ⟨i, by omega⟩ + (i : ℤ) at h
    omega
  · rw [show i < k + (capBoundary (connectedBetaProfile U hU hUc) outer).colLen c ↔
        i - k < (capBoundary (connectedBetaProfile U hU hUc) outer).colLen c by omega,
      ← YoungDiagram.mem_iff_lt_colLen, mem_connectedBetaProfile_boundary]
    by_cases hs : i = k ∧ outer = true
    · obtain ⟨hik, ho⟩ := hs
      subst outer
      subst i
      have hp := K.row_nonempty (Fin.last k)
      rw [hK] at hp
      refine iff_of_true ⟨by omega, ?_⟩ ⟨by omega, ?_⟩
      · change ((k + c : ℕ) : ℤ) < spliceRow K U ⟨k, by omega⟩ + k
        rw [spliceRow_top _ _ _ (by change k < k + 1; omega)]
        change ((k + c : ℕ) : ℤ) < U.row 0 + K.row (Fin.last k) + k
        omega
      · have hz : (⟨k - k, by omega⟩ : Fin (u + 1)) = 0 := by
          apply Fin.ext
          change k - k = 0
          exact Nat.sub_self k
        change (c : ℤ) < U.row ⟨k - k, by omega⟩ + ((k - k : ℕ) : ℤ)
        rw [hz]
        simpa using hc
    · have heq (hig : i < k + u + 1) (hiu : i - k < u + 1) :
          capFlag (splice K U hK hU) outer ⟨i, hig⟩ =
            capFlag U outer ⟨i - k, hiu⟩ := by
        cases outer
        · exact spliceCol_bot K U _ hi
        · have hne : i ≠ k := fun h => hs ⟨h, rfl⟩
          exact spliceRow_bot K U _ (by change ¬ i < k + 1; omega)
      constructor
      · rintro ⟨hig, h⟩
        have hiu : i - k < u + 1 := by omega
        refine ⟨hiu, ?_⟩
        rw [heq hig hiu] at h
        omega
      · rintro ⟨hiu, h⟩
        have hig : i < k + u + 1 := by omega
        refine ⟨hig, ?_⟩
        rw [heq hig hiu]
        omega

private theorem splice_columnLen_right {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U)
    (hKc : K.Connected) (hUc : U.Connected) (outer : Bool) (c : ℕ) (hc : k ≤ c) :
    (capBoundary (connectedBetaProfile (splice K U hK hU) (splice_norm K U hK hU)
      (splice_connected K U hK hU hKc hUc)) outer).colLen ((U.row 0).toNat + c) =
      (capBoundary (connectedBetaProfile K hK hKc) outer).colLen c := by
  have hp : ((U.row 0).toNat : ℤ) = U.row 0 := Int.toNat_of_nonneg (top_pos U hU).le
  apply columnLen_of_mem_iff
  intro i
  rw [mem_connectedBetaProfile_boundary, ← YoungDiagram.mem_iff_lt_colLen,
    mem_connectedBetaProfile_boundary]
  by_cases hi : i < k + 1
  · by_cases hs : i = k ∧ outer = false
    · obtain ⟨hik, ho⟩ := hs
      subst outer
      subst i
      refine iff_of_false ?_ ?_
      · rintro ⟨hig, h⟩
        change (((U.row 0).toNat + c : ℕ) : ℤ) < spliceCol K U ⟨k, hig⟩ + k at h
        rw [spliceCol_bot _ _ _ (by change ¬ k < k; omega)] at h
        change (((U.row 0).toNat + c : ℕ) : ℤ) <
          U.col (⟨k - k, by omega⟩ : Fin (u + 1)) + k at h
        have hz : (⟨k - k, by omega⟩ : Fin (u + 1)) = 0 := by
          apply Fin.ext
          change k - k = 0
          exact Nat.sub_self k
        rw [hz] at h
        have hrow := U.row_nonempty 0
        omega
      · rintro ⟨_, h⟩
        change (c : ℤ) < K.col (Fin.last k) + k at h
        rw [hK] at h
        omega
    · have hig : i < k + u + 1 := by omega
      have hflag : capFlag (splice K U hK hU) outer ⟨i, hig⟩ =
          U.row 0 + capFlag K outer ⟨i, hi⟩ := by
        cases outer
        · have hne : i ≠ k := fun h => hs ⟨h, rfl⟩
          exact spliceCol_top K U _ (by change i < k; omega)
        · exact spliceRow_top K U _ hi
      constructor
      · rintro ⟨_, h⟩
        refine ⟨hi, ?_⟩
        rw [hflag] at h
        omega
      · rintro ⟨_, h⟩
        refine ⟨hig, ?_⟩
        rw [hflag]
        omega
  · refine iff_of_false ?_ (fun ⟨hn, _⟩ => hi hn)
    rintro ⟨hig, h⟩
    have hiu : i - k < u + 1 := by omega
    have heq : capFlag (splice K U hK hU) outer ⟨i, hig⟩ =
        capFlag U outer ⟨i - k, hiu⟩ := by
      cases outer
      · exact spliceCol_bot K U _ (by change ¬ i < k; omega)
      · exact spliceRow_bot K U _ hi
    rw [heq] at h
    have hle := capFlag_le_top U hU hUc outer (⟨i - k, hiu⟩ : Fin (u + 1))
    change capFlag U outer ⟨i - k, hiu⟩ + ((i - k : ℕ) : ℤ) ≤ U.row 0 at hle
    omega

private theorem capTranspose_flag {n : ℕ} (P : Profile n) (outer : Bool)
    (i : Fin (P.lastCol + 1)) :
    capFlag (capBetaOfProfile P.transpose) outer i =
      (((capBoundary P outer).colLen (n + i) : ℕ) : ℤ) - (i : ℕ) + P.lastCol := by
  cases outer
  · exact P.zeta_transpose i
  · exact P.xi_transpose i

private theorem capTranspose_top {n : ℕ} (D : BetaDiagram (n + 1)) (hN : IsNorm D)
    (hD : D.Connected) : (capBetaOfProfile (connectedBetaProfile D hN hD).transpose).row 0 =
      D.row 0 := by
  have hc : (connectedBetaProfile D hN hD).lam.colLen n = n + 1 := by
    apply columnLen_of_mem_iff
    intro i
    change (i, n) ∈ capBoundary (connectedBetaProfile D hN hD) true ↔ i < n + 1
    rw [mem_connectedBetaProfile_boundary]
    constructor
    · exact fun ⟨hi, _⟩ => hi
    · intro hi
      refine ⟨hi, ?_⟩
      change (n : ℤ) < D.row ⟨i, hi⟩ + i
      have hf := capCol_floor D hN hD (⟨i, hi⟩ : Fin (n + 1))
      have hr := D.row_nonempty ⟨i, hi⟩
      change (n : ℤ) ≤ D.col ⟨i, hi⟩ + (i : ℤ) at hf
      omega
  change (connectedBetaProfile D hN hD).transpose.xi 0 = D.row 0
  rw [Profile.xi_transpose]
  simp only [Fin.val_zero, add_zero, Nat.cast_zero, sub_zero, hc]
  have hl := connectedBetaProfile_lastCol D hN hD
  omega

/-- Transposition of the genuine splice gives exactly the reverse-order scalar seam.
The two column ranges are read in the original full flags, including the seam row. -/
theorem schurInvolution_splice_eq_scalar {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U)
    (hKc : K.Connected) (hUc : U.Connected) :
    schurInvolution (splice K U hK hU).schur =
      scalarSpliceSchur (capBetaOfProfile (connectedBetaProfile U hU hUc).transpose)
        (capBetaOfProfile (connectedBetaProfile K hK hKc).transpose) := by
  let P := connectedBetaProfile K hK hKc
  let Q := connectedBetaProfile U hU hUc
  let G := splice K U hK hU
  let hGN := splice_norm K U hK hU
  let hGc := splice_connected K U hK hU hKc hUc
  let A := connectedBetaProfile G hGN hGc
  let e : Fin ((Q.lastCol + 1) + (P.lastCol + 1)) ≃ Fin (A.lastCol + 1) :=
    finCongr (by
      have hP : (P.lastCol : ℤ) = K.row 0 - k - 1 := connectedBetaProfile_lastCol K hK hKc
      have hQ : (Q.lastCol : ℤ) = U.row 0 - u - 1 := connectedBetaProfile_lastCol U hU hUc
      have hA : (A.lastCol : ℤ) = G.row 0 - (k + u) - 1 :=
        connectedBetaProfile_lastCol G hGN hGc
      have hG : G.row 0 = U.row 0 + K.row 0 := splice_span K U hK hU
      omega)
  have hP : (P.lastCol : ℤ) = K.row 0 - k - 1 := connectedBetaProfile_lastCol K hK hKc
  have hQ : (Q.lastCol : ℤ) = U.row 0 - u - 1 := connectedBetaProfile_lastCol U hU hUc
  have hA : (A.lastCol : ℤ) = G.row 0 - (k + u) - 1 :=
    connectedBetaProfile_lastCol G hGN hGc
  have hG : G.row 0 = U.row 0 + K.row 0 := splice_span K U hK hU
  have htop : (capBetaOfProfile P.transpose).row 0 = K.row 0 :=
    capTranspose_top K hK hKc
  have hp : ((U.row 0).toNat : ℤ) = U.row 0 := Int.toNat_of_nonneg (top_pos U hU).le
  have he (i : Fin ((Q.lastCol + 1) + (P.lastCol + 1))) : (e i : ℕ) = (i : ℕ) := rfl
  have hflags (outer : Bool) (i : Fin ((Q.lastCol + 1) + (P.lastCol + 1))) :
      capFlag (capBetaOfProfile A.transpose) outer (e i) =
        Fin.append (fun j => (capBetaOfProfile P.transpose).row 0 +
          capFlag (capBetaOfProfile Q.transpose) outer j)
          (capFlag (capBetaOfProfile P.transpose) outer) i := by
    induction i using Fin.addCases with
    | left j =>
        have hj := j.isLt
        have hc : ((u + (j : ℕ) : ℕ) : ℤ) < U.row 0 := by omega
        have hc' : k + u + (e (Fin.castAdd (P.lastCol + 1) j) : ℕ) =
            k + (u + (j : ℕ)) := by rw [he]; simp [Nat.add_assoc]
        rw [capTranspose_flag, Fin.append_left, capTranspose_flag, htop, hc']
        have hleft : (capBoundary A outer).colLen (k + (u + (j : ℕ))) =
            k + (capBoundary Q outer).colLen (u + (j : ℕ)) :=
          splice_columnLen_left K U hK hU hKc hUc outer _ hc
        rw [hleft, he]
        simp only [Fin.val_castAdd]
        omega
    | right j =>
        have hc' : k + u + (e (Fin.natAdd (Q.lastCol + 1) j) : ℕ) =
            (U.row 0).toNat + (k + (j : ℕ)) := by
          rw [he]
          simp only [Fin.val_natAdd]
          omega
        rw [capTranspose_flag, Fin.append_right, capTranspose_flag, hc']
        have hright : (capBoundary A outer).colLen ((U.row 0).toNat + (k + (j : ℕ))) =
            (capBoundary P outer).colLen (k + (j : ℕ)) :=
          splice_columnLen_right K U hK hU hKc hUc outer _ (by omega)
        rw [hright, he]
        simp only [Fin.val_natAdd]
        omega
  change schurInvolution G.schur =
    scalarSpliceSchur (capBetaOfProfile Q.transpose) (capBetaOfProfile P.transpose)
  rw [← connectedBetaProfile_schur G hGN hGc, schurInvolution_schur_transpose,
    ← capBetaOfProfile_schur]
  change (capBetaOfProfile A.transpose).matrix.det = _
  rw [scalarSpliceSchur, ← Matrix.det_submatrix_equiv_self e]
  congr 1
  apply Matrix.ext
  intro i j
  change complete (capFlag (capBetaOfProfile A.transpose) true (e i) -
      capFlag (capBetaOfProfile A.transpose) false (e j)) =
    complete (scalarSpliceRows (capBetaOfProfile Q.transpose) (capBetaOfProfile P.transpose) i -
      scalarSpliceCols (capBetaOfProfile Q.transpose) (capBetaOfProfile P.transpose) j)
  rw [hflags true i, hflags false j]; rfl

/-- The full transposed genuine cap is the product of the conjugate own wholes minus the
reverse-order genuine cap. -/
theorem schurInvolution_splice_eq_mul_sub {k u : ℕ} (K : BetaDiagram (k + 1))
    (U : BetaDiagram (u + 1)) (hK : IsNorm K) (hU : IsNorm U)
    (hKc : K.Connected) (hUc : U.Connected) :
    schurInvolution (splice K U hK hU).schur =
      schurInvolution K.schur * schurInvolution U.schur -
        conjugateGenuineSplice K U hK hU hKc hUc := by
  rw [schurInvolution_splice_eq_scalar K U hK hU hKc hUc,
    scalarSpliceSchur_eq_mul_sub _ _
      (connectedBetaProfile U hU hUc).transpose.zeta_last
      (connectedBetaProfile K hK hKc).transpose.zeta_last]
  simp only [capBetaOfProfile_schur, ← schurInvolution_schur_transpose,
    connectedBetaProfile_schur, conjugateGenuineSplice]
  rw [mul_comm]

/-- Equal entire own wholes cancel the two scalar product terms, with the sign reversed
between the genuine conjugate caps and their original full difference. -/
theorem schurInvolution_splice_sub {k u v : ℕ}
    {K : BetaDiagram (k + 1)} {U : BetaDiagram (u + 1)} {V : BetaDiagram (v + 1)}
    (hK : IsNorm K) (hU : IsNorm U) (hV : IsNorm V)
    (hKc : K.Connected) (hUc : U.Connected) (hVc : V.Connected)
    (hown : U.schur = V.schur) :
    schurInvolution ((splice K U hK hU).schur - (splice K V hK hV).schur) =
      conjugateGenuineSplice K V hK hV hKc hVc - conjugateGenuineSplice K U hK hU hKc hUc := by
  rw [map_sub, schurInvolution_splice_eq_mul_sub K U hK hU hKc hUc,
    schurInvolution_splice_eq_mul_sub K V hK hV hKc hVc, hown]
  ring

/-- The entire quotient in an actual fixed-cap comparison satisfies both complete-generator
degree bounds: cap rows minus one, and cap columns minus one after conjugation. -/
theorem splice_multiplier_degrees {k u v : ℕ}
    {K : BetaDiagram (k + 1)} {U : BetaDiagram (u + 1)} {V : BetaDiagram (v + 1)}
    (hK : IsNorm K) (hU : IsNorm U) (hV : IsNorm V)
    (hKc : K.Connected) (hUc : U.Connected) (hVc : V.Connected)
    (hown : U.schur = V.schur) {J : Lambda}
    (hquot : (splice K U hK hU).schur - (splice K V hK hV).schur = U.schur * J) :
    J.totalDegree ≤ k ∧ (schurInvolution J).totalDegree ≤ (connectedBetaProfile K hK hKc).lastCol := by
  refine ⟨splice_multiplier_totalDegree_le hK hU hV hown hquot, ?_⟩
  have hUdual : schurInvolution U.schur = (connectedBetaProfile U hU hUc).transpose.schur := by
    rw [← connectedBetaProfile_schur U hU hUc, schurInvolution_schur_transpose]
  have hVdual : schurInvolution V.schur = (connectedBetaProfile V hV hVc).transpose.schur := by
    rw [← connectedBetaProfile_schur V hV hVc, schurInvolution_schur_transpose]
  have hn : schurInvolution U.schur ≠ 0 := by
    intro hz
    apply U.schur_ne_zero
    apply schurInvolution_involutive.injective
    simpa only [map_zero] using hz
  have htranspose := schurInvolution_splice_sub hK hU hV hKc hUc hVc hown
  have heq := (congrArg schurInvolution hquot).symm
  rw [map_mul, htranspose] at heq
  apply totalDegree_factor_le_of_sub hn heq.symm
  · rw [hown, hVdual, ← capBetaOfProfile_schur]
    unfold conjugateGenuineSplice
    simp only [BetaDiagram.schur_totalDegree]
    omega
  · rw [hUdual, ← capBetaOfProfile_schur]
    unfold conjugateGenuineSplice
    simp only [BetaDiagram.schur_totalDegree]
    omega

/-- Straight Jacobi–Trudi with exactly the nonempty rows of the partition. This definition
also represents the empty diagram by the determinant of the empty matrix. -/
noncomputable def straightSchurJT (lam : YoungDiagram) : Lambda :=
  (betaBoard (n := lam.colLen 0)
    (fun i => (lam.rowLen i : ℤ) - (i : ℕ)) (fun j => -((j : ℕ) : ℤ))).det

private theorem rowLen_eq_zero_of_colLen_le (lam : YoungDiagram) (i : ℕ)
    (hi : lam.colLen 0 ≤ i) : lam.rowLen i = 0 := by
  apply Nat.eq_zero_of_not_pos
  intro hp
  exact (not_lt_of_ge hi) (YoungDiagram.mem_iff_lt_colLen.mp
    (YoungDiagram.mem_iff_lt_rowLen.mpr hp))

private theorem eval_straightSchurJT {R : Type*} [CommRing R] [Algebra ℚ R]
    (f : Lambda →ₐ[ℚ] R) (d : ℕ → R)
    (hf : ∀ j : ℤ, f (hh j) = if j < 0 then 0 else d j.toNat) (lam : YoungDiagram) :
    f (straightSchurJT lam) = Shields.jacobiTrudiDet d lam ⊥ (lam.colLen 0) := by
  rw [straightSchurJT, AlgHom.map_det, betaBoard, Shields.jacobiTrudiDet]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, complete_eq_hh,
    hf, Shields.jtCoeff, Shields.rowLen_bot, zero_add]
  split_ifs with hneg hle hle
  · omega
  · rfl
  · congr 1
    omega
  · omega

/-- The ordinary involution transposes the straight Schur determinants, including the empty
partition. The proof uses complete and dual Jacobi–Trudi in the same finite alphabets. -/
theorem schurInvolution_straightSchurJT (lam : YoungDiagram) :
    schurInvolution (straightSchurJT lam) = straightSchurJT lam.transpose := by
  have hbot : (⊥ : YoungDiagram).transpose = ⊥ :=
    YoungDiagram.transposeOrderIso.map_bot
  refine eq_of_evalComplete_eq fun a => ?_
  let x := varAlphabet a
  rw [evalComplete_schurInvolution]
  change evalElem a x (straightSchurJT lam) = evalComplete a x (straightSchurJT lam.transpose)
  rw [eval_straightSchurJT (evalElem a x) (fun j => Shields.elemHom a j x)
      (evalElem_hh a x) lam,
    eval_straightSchurJT (evalComplete a x) (fun j => Shields.completeHom a j x)
      (evalComplete_hh a x) lam.transpose,
    dualJacobiTrudi a _ x lam ⊥ bot_le (rowLen_eq_zero_of_colLen_le lam),
    hbot, Shields.jacobiTrudiDet_eq_skewSchur x _ ⊥ bot_le
      (rowLen_eq_zero_of_colLen_le lam.transpose)]

private abbrev straightRows (lam : YoungDiagram) (i : Fin (lam.colLen 0)) : ℤ :=
  (lam.rowLen i : ℤ) - (i : ℕ)

private abbrev straightCols (lam : YoungDiagram) (j : Fin (lam.colLen 0)) : ℤ :=
  -((j : ℕ) : ℤ)

private theorem straightSchurJT_eq_betaDet (lam : YoungDiagram) :
    straightSchurJT lam = betaDet (straightRows lam) (straightCols lam) := by
  unfold straightSchurJT betaBoard betaDet
  congr 1
  exact Matrix.ext fun i j => complete_eq_hh _

private theorem straightSchurJT_eq_ferrers (lam : YoungDiagram) :
    straightSchurJT lam = Plan.KernelAux.ferrersSchur lam := by
  unfold Plan.KernelAux.ferrersSchur
  rw [Plan.MN.cellSchur_skewDiagram_eq_jtDet bot_le (rowLen_eq_zero_of_colLen_le lam),
    straightSchurJT_eq_betaDet]
  simp only [Plan.MN.jtDet, Shields.rowLen_bot, betaDet, straightRows, straightCols, Nat.cast_zero,
    zero_sub]

private noncomputable def straightDiag (lam : YoungDiagram) : ℕ+ →₀ ℕ :=
  betaMon (straightRows lam) (straightCols lam)

private theorem straightDiag_eq_exponent (lam : YoungDiagram) :
    straightDiag lam = Base.exponentVector lam.rowLens := by
  have hrows : (List.ofFn fun i : Fin (lam.colLen 0) => lam.rowLen i) = lam.rowLens := by
    apply List.ext_getElem
    · simp [YoungDiagram.length_rowLens]
    · intro i hi hj
      rw [List.getElem_ofFn, YoungDiagram.get_rowLens]
  have hidx (i : Fin (lam.colLen 0)) : (straightRows lam i - straightCols lam i).toNat =
      lam.rowLen i := by
    have h : straightRows lam i - straightCols lam i = (lam.rowLen i : ℤ) := by
      dsimp [straightRows, straightCols]
      ring
    rw [h, Int.toNat_natCast]
  simp only [straightDiag, betaMon, hidx]
  rw [Base.exponentVector, ← hrows, List.map_ofFn, Fin.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold hExp Base.completeIndexExponent
  rfl

private theorem straightDiag_injective : Function.Injective straightDiag := by
  intro lam mu h
  rw [straightDiag_eq_exponent, straightDiag_eq_exponent, Base.exponentVector_eq_iff,
    Base.positiveIndexMultiset_of_pos _ lam.pos_of_mem_rowLens,
    Base.positiveIndexMultiset_of_pos _ mu.pos_of_mem_rowLens, Multiset.coe_eq_coe] at h
  have he := h.eq_of_sortedGE (YoungDiagram.rowLens_sorted lam) (YoungDiagram.rowLens_sorted mu)
  rw [← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := lam),
    ← YoungDiagram.ofRowLens_to_rowLens_eq_self (μ := mu)]
  congr 1

private theorem straightDiag_degree (lam : YoungDiagram) :
    Finsupp.degree (straightDiag lam) = lam.colLen 0 := by
  rw [straightDiag_eq_exponent, exponentVector_degree_of_pos _ lam.pos_of_mem_rowLens,
    YoungDiagram.length_rowLens]

private theorem straightSchurJT_extremal (lam : YoungDiagram) :
    (straightSchurJT lam).coeff (straightDiag lam) = 1 ∧
      ∀ m, (straightSchurJT lam).coeff m ≠ 0 → m ≠ straightDiag lam →
        sqWeight (straightDiag lam) < sqWeight m := by
  rw [straightSchurJT_eq_betaDet]
  apply betaDet_extremal
  · intro i j hij
    change (i : ℕ) < (j : ℕ) at hij
    have h := lam.rowLen_anti (i : ℕ) (j : ℕ) hij.le
    dsimp [straightRows]
    omega
  · intro i j hij
    change (i : ℕ) < (j : ℕ) at hij
    dsimp [straightCols]
    omega
  · intro i
    dsimp [straightRows, straightCols]
    omega

private theorem straightSchurJT_totalDegree_le (lam : YoungDiagram) :
    (straightSchurJT lam).totalDegree ≤ lam.colLen 0 :=
  BCell.betaBoard_det_totalDegree_le _ _

/-- In a straight Schur expansion with nonzero coefficients, a bound on complete-generator
degree bounds the number of rows of every supported partition. Among overlarge partitions,
choose a smallest squared-index diagonal. Its coefficient cannot be canceled by any other
overlarge partition, and smaller partitions have insufficient ordinary degree. -/
theorem height_le_of_schur_expansion {J : Lambda} {a : ℕ}
    {S : Finset YoungDiagram} {f : YoungDiagram → ℚ}
    (hJ : J = ∑ lam ∈ S, C (f lam) * straightSchurJT lam)
    (hf : ∀ lam ∈ S, f lam ≠ 0) (ha : J.totalDegree ≤ a) :
    ∀ lam ∈ S, lam.colLen 0 ≤ a := by
  classical
  intro lam hlam
  by_contra h
  let T := S.filter fun mu => a < mu.colLen 0
  have hT : T.Nonempty := ⟨lam, Finset.mem_filter.mpr ⟨hlam, Nat.lt_of_not_ge h⟩⟩
  obtain ⟨mu, hmu, hmin⟩ := Finset.exists_min_image T (fun nu => sqWeight (straightDiag nu)) hT
  obtain ⟨hmuS, hmuh⟩ := Finset.mem_filter.mp hmu
  have hzero (nu : YoungDiagram) (hnu : nu ∈ S) (hne : nu ≠ mu) :
      (straightSchurJT nu).coeff (straightDiag mu) = 0 := by
    by_contra hnz
    by_cases hh : a < nu.colLen 0
    · have hlt := (straightSchurJT_extremal nu).2 _ hnz
        (fun he => hne (straightDiag_injective he).symm)
      exact (not_lt_of_ge (hmin nu (Finset.mem_filter.mpr ⟨hnu, hh⟩))) hlt
    · have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
      change Finsupp.degree (straightDiag mu) ≤ (straightSchurJT nu).totalDegree at hd
      rw [straightDiag_degree] at hd
      have hle := hd.trans (straightSchurJT_totalDegree_le nu)
      omega
  have hcoeff : J.coeff (straightDiag mu) = f mu := by
    rw [hJ, coeff_sum, Finset.sum_eq_single_of_mem mu hmuS]
    · rw [coeff_C_mul, (straightSchurJT_extremal mu).1, mul_one]
    · intro nu hnu hne
      rw [coeff_C_mul, hzero nu hnu hne, mul_zero]
  have hnz : J.coeff (straightDiag mu) ≠ 0 := by
    rw [hcoeff]
    exact hf mu hmuS
  have hd := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr hnz)
  change Finsupp.degree (straightDiag mu) ≤ J.totalDegree at hd
  rw [straightDiag_degree] at hd
  omega

private theorem exists_straightSchur_expansion (J : Lambda) :
    ∃ (S : Finset YoungDiagram) (f : YoungDiagram → ℚ),
      (∀ lam ∈ S, f lam ≠ 0) ∧ J = ∑ lam ∈ S, C (f lam) * straightSchurJT lam := by
  classical
  let W := Submodule.span ℚ (Set.range Plan.KernelAux.ferrersSchur)
  have hp (l : List ℕ) (hl : ∀ m ∈ l, 0 < m) : Plan.pProd l ∈ W := by
    exact (Submodule.span_mono (Set.image_subset_range _ _))
      (Plan.KernelAux.pProd_mem_ferrersSpan hl)
  have hmem : J ∈ W := by
    obtain ⟨l, hpos, hj⟩ := Plan.exists_pProd_expansion J
    rw [hj]
    clear hj
    induction l with
    | nil => simp
    | cons p l ih =>
      rw [List.map_cons, List.sum_cons]
      exact W.add_mem (W.smul_mem _ (hp _ (hpos p List.mem_cons_self)))
        (ih fun q hq => hpos q (List.mem_cons_of_mem _ hq))
  change J ∈ Submodule.span ℚ (Set.range Plan.KernelAux.ferrersSchur) at hmem
  rw [← Finsupp.range_linearCombination] at hmem
  obtain ⟨f, he⟩ := hmem
  refine ⟨f.support, f, fun lam hlam => Finsupp.mem_support_iff.mp hlam, ?_⟩
  rw [← he, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [straightSchurJT_eq_ferrers, Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Bounds on the two ordinary filtrations give the full Schur-support rectangle, including
signed coefficients. No connected-source or nonzero-quotient assumption is needed. -/
theorem exists_rectangular_schur_expansion {J : Lambda} {a b : ℕ}
    (ha : J.totalDegree ≤ a) (hb : (schurInvolution J).totalDegree ≤ b) :
    ∃ (S : Finset YoungDiagram) (f : YoungDiagram → ℚ),
      J = (∑ lam ∈ S, C (f lam) * straightSchurJT lam) ∧
      ∀ lam ∈ S, lam.colLen 0 ≤ a ∧ lam.rowLen 0 ≤ b := by
  classical
  obtain ⟨S, f, hf, he⟩ := exists_straightSchur_expansion J
  let e : YoungDiagram ↪ YoungDiagram := YoungDiagram.transposeOrderIso.toEquiv.toEmbedding
  have het : schurInvolution J = ∑ lam ∈ S.map e,
      C (f lam.transpose) * straightSchurJT lam := by
    rw [he, map_sum, Finset.sum_map]
    refine Finset.sum_congr rfl fun lam _ => ?_
    have hc : schurInvolution (C (f lam)) = C (f lam) := by
      exact schurInvolution.commutes (f lam)
    rw [map_mul, hc, schurInvolution_straightSchurJT]
    simp [e]
  have hft (lam : YoungDiagram) (hlam : lam ∈ S.map e) : f lam.transpose ≠ 0 := by
    obtain ⟨nu, hnu, rfl⟩ := Finset.mem_map.mp hlam
    simpa [e] using hf nu hnu
  have hrt := height_le_of_schur_expansion het hft hb
  refine ⟨S, f, he, fun lam hlam => ⟨height_le_of_schur_expansion he hf ha lam hlam, ?_⟩⟩
  have hw := hrt (e lam) (Finset.mem_map.mpr ⟨lam, hlam, rfl⟩)
  simpa [e] using hw

/-- The physical variables in a straight Schur function in an `a` by `b` rectangle lie below
`a + b - 1`; the empty shape has no variables. -/
theorem straightSchurJT_vars_le {lam : YoungDiagram} {a b : ℕ}
    (ha : lam.colLen 0 ≤ a) (hb : lam.rowLen 0 ≤ b) {q : ℕ+}
    (hq : q ∈ (straightSchurJT lam).vars) : (q : ℕ) ≤ a + b - 1 := by
  classical
  by_contra h
  unfold straightSchurJT at hq
  apply (not_mem_vars_det _ q ?_) hq
  intro i j hj
  change q ∈ (complete ((lam.rowLen i : ℤ) - (i : ℕ) - (-((j : ℕ) : ℤ)))).vars at hj
  have he := (mem_vars_complete_iff _ q).mp hj
  have hi := lam.rowLen_anti 0 (i : ℕ) (Nat.zero_le _)
  have hj' := j.isLt
  omega

/-- A finite Schur expansion supported on a rectangle, with arbitrary signed rational
coefficients, has the same raw ceiling as its straight Jacobi–Trudi summands. -/
theorem vars_le_of_rectangular_schur_expansion {J : Lambda} {a b : ℕ}
    {S : Finset YoungDiagram} {f : YoungDiagram → ℚ}
    (hJ : J = ∑ lam ∈ S, C (f lam) * straightSchurJT lam)
    (hS : ∀ lam ∈ S, lam.colLen 0 ≤ a ∧ lam.rowLen 0 ≤ b)
    {q : ℕ+} (hq : q ∈ J.vars) : (q : ℕ) ≤ a + b - 1 := by
  classical
  rw [hJ] at hq
  obtain ⟨lam, hlam, hq⟩ := Finset.mem_biUnion.mp (vars_sum_subset S _ hq)
  have hv : q ∈ (straightSchurJT lam).vars := by
    simpa only [vars_C, Finset.empty_union] using vars_mul _ _ hq
  exact straightSchurJT_vars_le (hS lam hlam).1 (hS lam hlam).2 hv

/-- For the fixed cap's rectangle, the signed raw ceiling is its span minus two. No
positivity of the span minus two is required: a constant has no positive generators. -/
theorem vars_le_span_sub_two_of_rectangular_schur_expansion {k : ℕ}
    {K : BetaDiagram (k + 1)} (hK : IsNorm K) (hKc : K.Connected)
    {J : Lambda} {S : Finset YoungDiagram} {f : YoungDiagram → ℚ}
    (hJ : J = ∑ lam ∈ S, C (f lam) * straightSchurJT lam)
    (hS : ∀ lam ∈ S,
      lam.colLen 0 ≤ k ∧ lam.rowLen 0 ≤ (connectedBetaProfile K hK hKc).lastCol)
    {q : ℕ+} (hq : q ∈ J.vars) : ((q : ℕ) : ℤ) ≤ K.row 0 - 2 := by
  have hb := vars_le_of_rectangular_schur_expansion hJ hS hq
  have hcols := connectedBetaProfile_lastCol K hK hKc
  have hpos := q.pos
  omega

/-- The whole quotient of two genuine caps in the same literal connected context has raw
ceiling `p - 2`, with no bound on the child ranks and no omitted units. -/
theorem splice_multiplier_vars_le {k u v : ℕ}
    {K : BetaDiagram (k + 1)} {U : BetaDiagram (u + 1)} {V : BetaDiagram (v + 1)}
    (hK : IsNorm K) (hU : IsNorm U) (hV : IsNorm V)
    (hKc : K.Connected) (hUc : U.Connected) (hVc : V.Connected)
    (hown : U.schur = V.schur) {J : Lambda}
    (hquot : (splice K U hK hU).schur - (splice K V hK hV).schur = U.schur * J)
    {q : ℕ+} (hq : q ∈ J.vars) : ((q : ℕ) : ℤ) ≤ K.row 0 - 2 := by
  obtain ⟨ha, hb⟩ :=
    splice_multiplier_degrees hK hU hV hKc hUc hVc hown hquot
  obtain ⟨S, f, he, hs⟩ := exists_rectangular_schur_expansion ha hb
  exact vars_le_span_sub_two_of_rectangular_schur_expansion hK hKc he hs hq

/-- The proper signed corner has the same raw ceiling independently of any quotient:
its rows omit the top flag, and its columns omit the normalized zero flag. -/
theorem cornerCoefficient_vars_le_span_sub_two {k : ℕ} {K : BetaDiagram (k + 1)}
    (hK : IsNorm K) {q : ℕ+} (hq : q ∈ K.cornerCoefficient.vars) :
    ((q : ℕ) : ℤ) ≤ K.row 0 - 2 := by
  classical
  have hs : (-1 : Lambda) ^ k = C ((-1 : ℚ) ^ k) := by simp
  unfold BetaDiagram.cornerCoefficient at hq
  rw [hs, vars_C_mul _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))] at hq
  unfold BetaDiagram.cornerPolynomial BetaDiagram.cornerBoard at hq
  by_contra h
  apply (not_mem_vars_det _ q ?_) hq
  intro i j hj
  change q ∈ (complete (K.row i.succ - K.col j.castSucc)).vars at hj
  have he := (mem_vars_complete_iff _ q).mp hj
  have hr := K.row_strictAnti (Fin.succ_pos i)
  have hc := K.col_strictAnti (Fin.castSucc_lt_last j)
  rw [hK] at hc
  omega

end SkewAreaInduction
