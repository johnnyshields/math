/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.AnchorHeadResidue
import SkewAreaInduction.PathContinuant

/-!
# Directed edge readout for an original path

The high-raw band of a supplied physical edge returns its next literal run.
The same band proves that the inherited edge is nonzero. The directed first
run and the two continuants are observations, not inferred from path admission.
-/

namespace SkewAreaInduction

open CornerGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
open SkewCornerDescent.Matrix
open SkewCoframeRigidity SkewCoframeRigidity.FixedCap

/-- A connected normalized native run of the common physical span. -/
structure PathRun (N : ℕ+) where
  rank : ℕ
  board : BetaDiagram (rank + 1)
  norm : SkewCoframeRigidity.IsNorm board
  connected : board.Connected
  top : board.largestLabel = (N : ℤ)

namespace PathRun

private theorem eq_of_board {N : ℕ+} {u v : PathRun N}
    (h : u.rank = v.rank ∧ HEq u.board v.board) : u = v := by
  rcases u with ⟨r, A, hAn, hAc, hAt⟩
  rcases v with ⟨s, B, hBn, hBc, hBt⟩
  obtain ⟨h, hAB⟩ := h
  change r = s at h
  subst s
  cases eq_of_heq hAB
  rfl

/-- The opposite directed coframe uses the whole native half-turn. -/
def rotate {N : ℕ+} (u : PathRun N) : PathRun N :=
  ⟨u.rank, u.board.rotation, u.board.rotation_col_last u.norm, u.connected.rotation,
    u.board.rotation_largestLabel.trans u.top⟩

private theorem rotate_injective {N : ℕ+} : Function.Injective (@rotate N) := by
  intro u v h
  have hr (w : PathRun N) : w.rotate.rotate = w :=
    eq_of_board ⟨rfl, heq_of_eq w.board.rotation_rotation⟩
  exact (hr u).symm.trans ((congrArg rotate h).trans (hr v))

variable {Y : Diagram} {hY : IsConnectedSkew Y}

/-- The finite coframe evaluated in the prime's actual residue alphabet. -/
noncomputable def residueCoframe (c : SelectedCoordinate Y hY) (u : PathRun c.top) :
    Polynomial (OtherField c.top) :=
  coframeOf (fun i : ℕ => c.residueMap (hh (i : ℤ))) u.board

private theorem coframe_constant (c : SelectedCoordinate Y hY) (u : PathRun c.top) :
    (residueCoframe c u).coeff 0 = 1 := by
  unfold residueCoframe
  rw [coframeOf_eq_uniPoly]
  apply uniPoly_coeff_zero_of_pos
  exact colPos_pos u.board

private theorem board_span (c : SelectedCoordinate Y hY) (u : PathRun c.top) :
    SkewCoframeRigidity.Coframe.span u.board = (c.top : ℕ) := by
  unfold SkewCoframeRigidity.Coframe.span
  rw [u.top]
  rfl

/-- The raw at degree `k` in the tied bridge exceeds the selected raw. -/
def edgeRaw (N : ℕ+) (d : ℕ) (k : Fin (N : ℕ)) : {j : ℕ+ // j ≠ N} :=
  let j : ℕ+ := ⟨2 * (N : ℕ) + d - k, by have := k.isLt; have := N.pos; omega⟩
  ⟨j, by
    intro h
    have he := congrArg (fun i : ℕ+ => (i : ℕ)) h
    change 2 * (N : ℕ) + d - k = (N : ℕ) at he
    have := k.isLt
    omega⟩

/-- An exact tied bridge derivative band gives fixed-predecessor faithfulness
and nonvanishing of every edge. The scale is common, independent of the run pair. -/
theorem edge_faithful {V : Type*} (c : SelectedCoordinate Y hY) (d : ℕ)
    (run : V ↪ PathRun c.top) (edge : V → V → OtherField c.top)
    (γ : OtherField c.top) (hγ : γ ≠ 0)
    (hraw : ∀ u v (k : Fin (c.top : ℕ)),
      residueGeneratorDeriv c.top (edgeRaw c.top d k) (edge u v) =
        γ * (residueCoframe c (run u) * residueCoframe c (run v).rotate).coeff k) :
    (∀ u, Function.Injective (edge u)) ∧ ∀ u v, edge u v ≠ 0 := by
  constructor
  · intro u v w he
    have hprod (k : ℕ) (hk : k < (c.top : ℕ)) :
        (residueCoframe c (run u) * residueCoframe c (run v).rotate).coeff k =
        (residueCoframe c (run u) * residueCoframe c (run w).rotate).coeff k := by
      have h := congrArg (residueGeneratorDeriv c.top (edgeRaw c.top d ⟨k, hk⟩)) he
      rw [hraw u v ⟨k, hk⟩, hraw u w ⟨k, hk⟩] at h
      exact mul_left_cancel₀ hγ h
    have hband := series_eq_of_mul_eq_trunc (c.top : ℕ) (residueCoframe c (run u))
      (coframe_constant c (run u)) (residueCoframe c (run v).rotate)
      (residueCoframe c (run w).rotate) (fun k hk => by
        have h := hprod k hk
        rw [mul_comm (residueCoframe c (run u)) (residueCoframe c (run v).rotate),
          mul_comm (residueCoframe c (run u)) (residueCoframe c (run w).rotate)] at h
        simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using h)
    apply run.injective
    apply rotate_injective
    apply eq_of_board
    let A := (run v).rotate
    let B := (run w).rotate
    exact literal_of_low_coframe_residue_band c A.board B.board A.norm B.norm
      A.connected B.connected A.top.le B.top.le (A.top.trans B.top.symm)
      (fun k hk => by
        have hk' : k < (c.top : ℕ) := (board_span c A) ▸ hk
        change (residueCoframe c (run v).rotate).coeff k = (residueCoframe c (run w).rotate).coeff k
        simpa only [Polynomial.coeff_coe] using hband k hk')
  · intro u v he
    let k : Fin (c.top : ℕ) := ⟨0, c.top.pos⟩
    have h := hraw u v k
    rw [he, map_zero] at h
    change 0 = γ * (residueCoframe c (run u) * residueCoframe c (run v).rotate).coeff 0 at h
    rw [Polynomial.mul_coeff_zero, coframe_constant, coframe_constant, mul_one, mul_one] at h
    exact hγ h.symm

private theorem edges_nonzero {K V : Type*} [Field K] (edge : V → V → K)
    (hne : ∀ u v, edge u v ≠ 0) (first : V) (a : K) (xs : List (V × K)) :
    (ContinuantPath.ofRuns edge first a xs).EdgesNonzero := by
  induction xs generalizing first a with
  | nil => trivial
  | cons v xs ih => exact ⟨hne first v.1, ih v.1 v.2⟩

/-- The two complete oriented continuants return the literal ordered run list
at a supplied common first run and a complete physical high-raw edge band. -/
theorem runs_eq_of_physical_minors {V : Type*} (c : SelectedCoordinate Y hY) (d : ℕ)
    (run : V ↪ PathRun c.top) (edge : V → V → OtherField c.top)
    (γ : OtherField c.top) (hγ : γ ≠ 0)
    (hraw : ∀ u v (k : Fin (c.top : ℕ)),
      residueGeneratorDeriv c.top (edgeRaw c.top d k) (edge u v) =
        γ * (residueCoframe c (run u) * residueCoframe c (run v).rotate).coeff k)
    (v : V) {a b : OtherField c.top} {xs ys : List (V × OtherField c.top)}
    (h : (ContinuantPath.ofRuns edge v a xs).minors =
      (ContinuantPath.ofRuns edge v b ys).minors) : a = b ∧ xs = ys := by
  obtain ⟨hinj, hnz⟩ := edge_faithful c d run edge γ hγ hraw
  exact ContinuantPath.runs_eq_of_minors_eq edge hinj v
    (edges_nonzero edge hnz v a xs) (edges_nonzero edge hnz v b ys) h

private def rowBoard (d : ℕ+) : BetaDiagram 1 where
  row _ := (d : ℤ)
  col _ := 0
  row_strictAnti := by intro i j h; exact (h.ne (Subsingleton.elim i j)).elim
  col_strictAnti := by intro i j h; exact (h.ne (Subsingleton.elim i j)).elim
  row_nonempty _ := by exact_mod_cast d.pos

private theorem rowBoard_norm (d : ℕ+) : IsNorm (rowBoard d) := rfl

private def joinRow {N : ℕ+} (u : PathRun N) (d : ℕ+) : BetaDiagram (u.rank + 1) where
  row i := if i = 0 then u.board.row i + (d : ℤ) else u.board.row i
  col := u.board.col
  row_strictAnti := by
    intro i j hij
    have hd : 0 < (d : ℤ) := by exact_mod_cast d.pos
    have hj : j ≠ 0 := (Fin.zero_le i).trans_lt hij |>.ne'
    have h := u.board.row_strictAnti hij
    change (if j = 0 then u.board.row j + (d : ℤ) else u.board.row j) <
      (if i = 0 then u.board.row i + (d : ℤ) else u.board.row i)
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl, ite_eq_right hj]
      omega
    · rwa [ite_eq_right hi, ite_eq_right hj]
  col_strictAnti := u.board.col_strictAnti
  row_nonempty i := by
    have hd : 0 < (d : ℤ) := by exact_mod_cast d.pos
    have h := u.board.row_nonempty i
    split <;> omega

private theorem joinRow_norm {N : ℕ+} (u : PathRun N) (d : ℕ+) : IsNorm (joinRow u d) := u.norm

private theorem joinRow_corner {N : ℕ+} (u : PathRun N) (d : ℕ+) :
    (joinRow u d).cornerCoefficient = u.board.cornerCoefficient := by
  have h : (joinRow u d).cornerBoard = u.board.cornerBoard := by
    ext i j : 1
    simp only [BetaDiagram.cornerBoard, betaBoard, Matrix.of_apply, joinRow,
      ite_eq_right (Fin.succ_ne_zero i)]
  simp only [BetaDiagram.cornerCoefficient, BetaDiagram.cornerPolynomial, h]

private theorem joinRow_coframe {L : Type*} [Field L] (h : ℕ → L)
    {N : ℕ+} (u : PathRun N) (d : ℕ+) :
    coframeOf h (joinRow u d) = coframeOf h u.board := by
  have hr (i : Fin u.rank) : (joinRow u d).row i.succ = u.board.row i.succ := by
    change (if i.succ = 0 then u.board.row i.succ + (d : ℤ) else u.board.row i.succ) = _
    rw [ite_eq_right (Fin.succ_ne_zero i)]
  have hc : (joinRow u d).col = u.board.col := rfl
  have hM : properMatrixOf h (joinRow u d) = properMatrixOf h u.board := by
    ext i j : 1
    change letterOf h ((joinRow u d).row i.succ - (joinRow u d).col j.castSucc) = _
    rw [hr, hc]
    rfl
  have hT : topVecOf h (joinRow u d) = topVecOf h u.board := by
    funext i
    change letterOf h ((joinRow u d).row i.succ - (joinRow u d).col (Fin.last _)) = _
    rw [hr, hc]
    rfl
  have hp : colPos (joinRow u d) = colPos u.board := by funext i; unfold colPos; rw [hc]
  simp only [coframeOf_eq_uniPoly, coframeVecOf, hM, hT, hp]

private theorem joinRow_schur {N : ℕ+} (u : PathRun N) (d : ℕ+) :
    (joinRow u d).schur = (splice (rowBoard d) u.board (rowBoard_norm d) u.norm).schur := by
  let B := splice (rowBoard d) u.board (rowBoard_norm d) u.norm
  let e : Fin (u.rank + 1) ≃ Fin (0 + u.rank + 1) := finCongr (by omega)
  have hr (i : Fin (u.rank + 1)) : (joinRow u d).row i = B.row (e i) := by
    have he : (e i).val = i.val := rfl
    by_cases hi : i = 0
    · subst i
      change (if (0 : Fin (u.rank + 1)) = 0 then u.board.row 0 + (d : ℤ) else u.board.row 0) =
        spliceRow (rowBoard d) u.board (e 0)
      have hh : (e 0).val < 0 + 1 := by rw [he]; exact Nat.zero_lt_succ 0
      rw [ite_eq_left rfl, spliceRow_top _ _ _ hh]
      rfl
    · have hj : ¬ (e i).val < 0 + 1 := by
        rw [he]
        intro h
        exact hi (Fin.ext (Nat.lt_one_iff.mp h))
      change (if i = 0 then u.board.row i + (d : ℤ) else u.board.row i) =
        spliceRow (rowBoard d) u.board (e i)
      rw [ite_eq_right hi, spliceRow_bot _ _ _ hj]
      exact congrArg u.board.row (Fin.ext he.symm)
  have hc (i : Fin (u.rank + 1)) : (joinRow u d).col i = B.col (e i) := by
    change u.board.col i = spliceCol (rowBoard d) u.board (e i)
    rw [spliceCol_bot _ _ _ (Nat.not_lt_zero _)]
    rfl
  have hm : (joinRow u d).matrix = B.matrix.submatrix e e := by
    ext i j : 1
    change complete ((joinRow u d).row i - (joinRow u d).col j) =
      complete (B.row (e i) - B.col (e j))
    rw [hr, hc]
  rw [BetaDiagram.schur, hm, Matrix.det_submatrix_equiv_self]
  rfl

/-- The complete outgoing cap of the run at the low-content endpoint. -/
noncomputable def rightCap (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u : PathRun c.top) : OtherField c.top :=
  c.residueMap (joinRow u d).schur

private theorem rowBoard_connected (d : ℕ+) : (rowBoard d).Connected := by
  refine ⟨by decide, ?_⟩
  intro i hi
  have := i.isLt
  omega

/-- Equality of the full endpoint cap residues returns the first actual run,
using the cap with the fixed row and each run's own whole as divisor. -/
theorem eq_of_rightCap_eq (c : SelectedCoordinate Y hY) (d : ℕ+)
    {u v : PathRun c.top} (hu : u.board.schur = cellSchur Y hY.1)
    (hv : v.board.schur = cellSchur Y hY.1)
    (h : rightCap c d u = rightCap c d v) : u = v := by
  have hdiv : cellSchur Y hY.1 ∣ (joinRow u d).schur - (joinRow v d).schur := by
    apply (c.residueMap_eq_zero_iff _).1
    rw [map_sub, sub_eq_zero]
    exact h
  rw [joinRow_schur, joinRow_schur, ← hu] at hdiv
  exact eq_of_board (fixed_cap_rigidity_of_dvd (rowBoard d) u.board v.board
    (rowBoard_norm d) u.norm v.norm (rowBoard_connected d) u.connected v.connected
    (hu.trans hv.symm) hdiv)

private def rowCap {N : ℕ+} (d : ℕ+) (u : PathRun N) :
    BetaDiagram (u.rank + 1) := splice u.board (rowBoard d) u.norm (rowBoard_norm d)

/-- The complete incoming cap of a run at the high-content endpoint. -/
noncomputable def leftCap (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u : PathRun c.top) : OtherField c.top :=
  c.residueMap (rowCap d u).schur

/-- The actual path interaction edge is the complete two-run row bridge times
the original row generator, minus the two incident complete cap wholes. -/
noncomputable def physicalEdge (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u v : PathRun c.top) : OtherField c.top :=
  let E := joinRow u d
  let hE := joinRow_norm u d
  c.residueMap (MvPolynomial.X d * (splice v.board E v.norm hE).schur -
    (joinRow u d).schur * (rowCap d v).schur)

private theorem joinRow_top {N : ℕ+} (u : PathRun N) (d : ℕ+) :
    (joinRow u d).largestLabel = (N : ℤ) + (d : ℤ) := by
  rw [← u.top]
  change (if (0 : Fin (u.rank + 1)) = 0 then u.board.row 0 + (d : ℤ) else u.board.row 0) -
    u.board.col (Fin.last _) = u.board.row 0 - u.board.col (Fin.last _) + (d : ℤ)
  rw [ite_eq_left rfl]
  ring

private theorem rowCap_top {N : ℕ+} (u : PathRun N) (d : ℕ+) :
    (rowCap d u).largestLabel = (N : ℤ) + (d : ℤ) := by
  unfold rowCap
  rw [largestLabel_splice, u.top]
  rfl

private theorem lower_whole (c : SelectedCoordinate Y hY)
    {n : ℕ} (B : BetaDiagram (n + 1)) (j : ℕ+) (hj : c.top < j)
    (h : B.largestLabel < (j : ℤ)) :
    c.residueMap B.schur ∈ residueLowerField c.top j := by
  apply c.residue_supported_below j hj
  apply MvPolynomial.mem_supported.mpr
  intro i hi
  have he := B.vars_le_largestLabel i hi
  change (i : ℕ) < (j : ℕ)
  omega

set_option maxHeartbeats 1500000 in
/-- The actual row-bridge edge has the complete protected derivative band.
The two cap wholes omit every differentiated raw in this band. -/
theorem physicalEdge_deriv (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u v : PathRun c.top) (k : Fin (c.top : ℕ)) :
    residueGeneratorDeriv c.top (edgeRaw c.top d k) (physicalEdge c d u v) =
      (c.residueMap (MvPolynomial.X d) * c.residueMap u.board.cornerCoefficient *
        c.residueMap v.board.cornerCoefficient) *
        (residueCoframe c u * residueCoframe c v.rotate).coeff k := by
  let E := joinRow u d
  let hE := joinRow_norm u d
  let W := splice v.board E v.norm hE
  let j := (edgeRaw c.top d k).val
  have hjn : (j : ℕ) = 2 * (c.top : ℕ) + d - k := rfl
  have hk := k.isLt
  have hj : c.top < j := by change (c.top : ℕ) < (j : ℕ); omega
  have hjz : (c.top : ℤ) + d < (j : ℤ) := by omega
  have hdj : d < j := by change (d : ℕ) < (j : ℕ); omega
  have hx : c.residueMap (MvPolynomial.X d) ∈ residueLowerField c.top j :=
    c.residue_supported_below j hj (MvPolynomial.mem_supported.mpr (by simpa using hdj))
  have hu := residue_corner_ne_of_short c u.board u.connected u.top.le
  have hv := residue_corner_ne_of_short c v.board v.connected v.top.le
  have hv' := residue_corner_ne_of_short c v.rotate.board v.rotate.connected v.rotate.top.le
  have hEc := congrArg c.residueMap (joinRow_corner u d)
  have hEn : c.residueMap E.cornerCoefficient ≠ 0 := by
    change c.residueMap (joinRow u d).cornerCoefficient ≠ 0
    rwa [hEc]
  have hleft := leftCoframeOf_eq_rotated_coframeOf _ v.board
    (proper_residue_det_ne c v.board hv) (proper_residue_det_ne c v.rotate.board hv')
  let L := leftCoframeOf (fun i : ℕ => c.residueMap (hh (i : ℤ))) v.board
  let R := coframeOf (fun i : ℕ => c.residueMap (hh (i : ℤ))) E
  have hVlo := residue_beta_coframes_mem_lower c v.board j hj
    (by rw [v.top]; omega) hv
  have hElo := residue_beta_coframes_mem_lower c E j hj (by rw [joinRow_top]; exact hjz.le)
    hEn
  have hprod (i : ℕ) : (L * R).coeff i ∈ residueLowerField c.top j := by
    rw [Polynomial.coeff_mul]
    exact Subfield.sum_mem _ fun e _ => Subfield.mul_mem _ (hVlo e.1).1 (hElo e.2).2
  have hjoint : (E.row 0 + v.board.row 0).toNat = (j : ℕ) + k := by
    have h₁ : E.row 0 = (c.top : ℤ) + d := by
      have he := joinRow_top u d
      simpa only [BetaDiagram.largestLabel, hE, sub_zero] using he
    have h₂ : v.board.row 0 = (c.top : ℤ) := by
      simpa only [BetaDiagram.largestLabel, v.norm, sub_zero] using v.top
    omega
  have hconv := residue_splice_convolution c v.board E v.norm hE hv hEn
  change c.residueMap W.schur = c.residueMap v.board.cornerCoefficient *
    c.residueMap E.cornerCoefficient * _ at hconv
  have hcorner (B : PathRun c.top) :
      c.residueMap B.board.cornerCoefficient ∈ residueLowerField c.top j := by
    apply c.residue_supported_below j hj
    apply MvPolynomial.mem_supported.mpr
    intro i hi
    have he := vars_cornerCoefficient_le B.board hi
    rw [B.top] at he
    change (i : ℕ) < (j : ℕ)
    omega
  let D := residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
  have hx0 : D (c.residueMap (MvPolynomial.X d)) = 0 := residueGeneratorDeriv_lower _ _ hx
  have hK0 : D (c.residueMap v.board.cornerCoefficient *
      c.residueMap u.board.cornerCoefficient) = 0 :=
    residueGeneratorDeriv_lower _ _ (Subfield.mul_mem _ (hcorner v) (hcorner u))
  have hprod0 : D (c.residueMap E.schur * c.residueMap (rowCap d v).schur) = 0 :=
    residueGeneratorDeriv_lower _ _ (Subfield.mul_mem _
      (lower_whole c E j hj (by rw [joinRow_top]; exact hjz))
      (lower_whole c (rowCap d v) j hj (by rw [rowCap_top]; exact hjz)))
  have hread := residue_coeff_readout c j hj (L * R) hprod k
  change D _ = _ at hread
  change D (c.residueMap (MvPolynomial.X d * W.schur - E.schur * (rowCap d v).schur)) = _
  rw [map_sub, map_mul, map_mul, map_sub, hprod0, sub_zero, hconv, hEc]
  rw [Derivation.leibniz, hx0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero,
    Derivation.leibniz, hK0, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, hjoint, hread]
  change _ * (_ * _ * (L * R).coeff _) = _
  have hl : L = residueCoframe c v.rotate := hleft
  have hr : R = residueCoframe c u := joinRow_coframe _ u d
  rw [hl, hr, mul_comm (residueCoframe c v.rotate) (residueCoframe c u)]
  ring

end PathRun
end SkewAreaInduction

namespace SkewAreaInduction.PathRun

open CornerGluing SkewCofactorIndependence SkewCornerDescent.Matrix

variable {Y : Diagram} {hY : IsConnectedSkew Y}

/-- The actual run types in the selected own-whole class. -/
abbrev OwnRun (c : SelectedCoordinate Y hY) :=
  {u : PathRun c.top // u.board.schur = cellSchur Y hY.1}

/-- The protected edge derivative has one common nonzero scale on the actual
own-whole class. In particular no distinctness or independence of edges is needed. -/
theorem own_edge_faithful (c : SelectedCoordinate Y hY) (d : ℕ+)
    (hd : d < c.top) (u : OwnRun c) :
    (∀ v : OwnRun c, Function.Injective (fun w : OwnRun c => physicalEdge c d v.val w.val)) ∧
      ∀ v w : OwnRun c, physicalEdge c d v.val w.val ≠ 0 := by
  have hX : c.residueMap (MvPolynomial.X d) ≠ 0 := by
    apply (c.residueMap_ne_zero_iff _).2
    exact c.not_dvd_lower (MvPolynomial.X_ne_zero d)
      (MvPolynomial.mem_supported.mpr (by simpa using hd))
  let a := c.residueMap u.val.board.cornerCoefficient
  have ha : a ≠ 0 := residue_corner_ne_of_short c u.val.board u.val.connected u.val.top.le
  have hK (v : OwnRun c) : c.residueMap v.val.board.cornerCoefficient = a :=
    congrArg c.residueMap (cornerCoefficient_eq_of_whole_eq v.val.connected u.val.connected
      (v.property.trans u.property.symm))
  let run : OwnRun c ↪ PathRun c.top := ⟨Subtype.val, Subtype.val_injective⟩
  apply edge_faithful c (d : ℕ) run (fun v w => physicalEdge c d v.val w.val)
    (c.residueMap (MvPolynomial.X d) * a * a) (mul_ne_zero (mul_ne_zero hX ha) ha)
  intro v w k
  change _ = _ * (residueCoframe c v.val * residueCoframe c w.val.rotate).coeff _
  rw [physicalEdge_deriv, hK, hK]

end SkewAreaInduction.PathRun
