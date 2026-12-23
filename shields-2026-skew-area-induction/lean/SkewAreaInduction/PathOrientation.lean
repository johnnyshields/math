/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.AnchorCapDeterminant
import SkewAreaInduction.PathOriginal
import SkewRibbonPeriod.Aligned.LiftSection.QuotientLists
import SkewRibbonPeriod.Aligned.LiftSection.SourceLists

/-!
# Whole orientation of a physical path

The complete native row bridge is invariant under simultaneous reversal and
half-turn. The endpoint caps exchange roles, with no change to the edge sign.
The corresponding continuant reverses its inherited one-end minors, as used
in `r92:common:paid-boundary`; its edge symmetry is `r92:common:physical-types`.
-/

namespace SkewAreaInduction.ContinuantPath

open Polynomial

variable {K : Type*} [Field K]

/-- Reverse the whole interval, preserving each diagonal and the edge joining
each pair of original neighbors. -/
def reverse : ContinuantPath K → ContinuantPath K
  | .last c => .last c
  | .cons c d tail => tail.reverse.snoc d c

/-- Reversal preserves the full polynomial and the two-end deletion, while
exchanging the inherited one-end deletions. -/
theorem reverse_minors (p : ContinuantPath K) :
    p.reverse.minors = (p.minors.1, p.rightMinors.1) ∧
    p.reverse.rightMinors = (p.minors.2, p.rightMinors.2) := by
  induction p with
  | last c => exact ⟨rfl, rfl⟩
  | cons c d p ih =>
    obtain ⟨hm, hr⟩ := ih
    obtain ⟨h₁, h₂⟩ := minors_snoc p.reverse d c
    refine ⟨Prod.ext ?_ ?_, ?_⟩
    · simpa only [reverse, minors, hm, hr] using h₁
    · simpa only [reverse, rightMinors, hm, hr] using h₂
    · exact (rightMinors_snoc p.reverse d c).trans hm

omit [Field K] in
private theorem reverse_snoc (p : ContinuantPath K) (d c : K) :
    (p.snoc d c).reverse = .cons c d p.reverse := by
  induction p with
  | last x => rfl
  | cons x e t ih => simp only [snoc, reverse, ih]

private theorem mapShift_snoc {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (s : L) (p : ContinuantPath F) (d c : F) :
    mapShift f s (p.snoc d c) = (mapShift f s p).snoc (f d) (f c + s) := by
  induction p with
  | last x => rfl
  | cons x e t ih => simp only [mapShift, snoc, ih]

private theorem reverse_mapShift {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (s : L) (p : ContinuantPath F) :
    (mapShift f s p).reverse = mapShift f s p.reverse := by
  induction p with
  | last x => rfl
  | cons x e t ih => simp only [mapShift, reverse, mapShift_snoc, ih]

/-- At one fixed cap coordinate, turning the whole path swaps both endpoints
and reverses the actual interior with its inherited edges. -/
theorem reverse_atCommonCap {F L : Type*} [Field F] [Field L]
    (f : F →+* L) (a : L) (u v l r : F) (p : ContinuantPath F) :
    (atCommonCap f a u v l r p).reverse = atCommonCap f a v u r l p.reverse := by
  rw [atCommonCap, reverse, reverse_snoc, reverse_mapShift]
  rfl

end SkewAreaInduction.ContinuantPath

namespace SkewAreaInduction.PathRun

open CornerGluing SkewCofactorIndependence SkewCoframeRigidity
open SkewCoframeRigidity.Coframe SkewCornerDescent.Matrix

private theorem eq_of_run_board {N : ℕ+} {u v : PathRun N}
    (h : u.rank = v.rank) (hb : HEq u.board v.board) : u = v := by
  rcases u with ⟨n, U, hn, hc, ht⟩
  rcases v with ⟨m, V, hm, hd, hs⟩
  change n = m at h
  subst m
  cases eq_of_heq hb
  rfl

/-- Turning the entire native run twice preserves its literal normalized board. -/
@[simp] theorem rotate_rotate {N : ℕ+} (u : PathRun N) : u.rotate.rotate = u :=
  eq_of_run_board rfl (heq_of_eq u.board.rotation_rotation)

/-- Rotation preserves the selected own-whole class, in the same residue alphabet. -/
def rotateOwn {Y : Diagram} {hY : IsConnectedSkew Y} {c : SelectedCoordinate Y hY}
    (u : OwnRun c) : OwnRun c :=
  ⟨u.val.rotate, u.val.board.schur_rotation.trans u.property⟩

/-- Rotation is involutive also on the selected own-whole class. -/
@[simp] theorem rotateOwn_rotateOwn {Y : Diagram} {hY : IsConnectedSkew Y}
    {c : SelectedCoordinate Y hY} (u : OwnRun c) : rotateOwn (rotateOwn u) = u :=
  Subtype.ext (rotate_rotate u.val)

private def seamRow (d : ℕ+) : BetaDiagram 1 where
  row _ := (d : ℤ)
  col _ := 0
  row_strictAnti := fun i j h => (h.ne (Subsingleton.elim i j)).elim
  col_strictAnti := fun i j h => (h.ne (Subsingleton.elim i j)).elim
  row_nonempty _ := by exact_mod_cast d.pos

private theorem beta_eq_of_lists {n : ℕ} {U V : BetaDiagram n}
    (hr : ∀ i, U.row i = V.row i) (hc : ∀ i, U.col i = V.col i) : U = V := by
  cases U with
  | mk ur uc hur huc hu =>
    cases V with
    | mk vr vc hvr hvc hv =>
      change ∀ i, ur i = vr i at hr
      change ∀ i, uc i = vc i at hc
      cases funext hr
      cases funext hc
      rfl

-- Extending only the first row turns into the opposite complete row splice.
private theorem extension_turn {n : ℕ} (U E : BetaDiagram (n + 1))
    (hU : IsNorm U) (d : ℕ+)
    (hr : ∀ i, E.row i = if i = 0 then U.row i + (d : ℤ) else U.row i)
    (hc : ∀ i, E.col i = U.col i) :
    E.rotation = splice U.rotation (seamRow d) (U.rotation_col_last hU) rfl := by
  have hs : E.largestLabel = U.largestLabel + (d : ℤ) := by
    simp only [BetaDiagram.largestLabel, hc, hr, ite_true]
    ring
  apply beta_eq_of_lists
  · intro i
    change E.rotation.row i = spliceRow U.rotation (seamRow d) i
    rw [BetaDiagram.rotation_row, hs, hc, spliceRow_top _ _ _ i.isLt]
    change U.largestLabel + (d : ℤ) - U.col i.rev = (d : ℤ) + U.rotation.row i
    rw [BetaDiagram.rotation_row]
    ring
  · intro i
    change E.rotation.col i = spliceCol U.rotation (seamRow d) i
    rw [BetaDiagram.rotation_col, hs, hr]
    by_cases hi : i.val < n
    · have hne : i.rev ≠ 0 := by
        intro h
        have e := congrArg Fin.val h
        simp only [Fin.val_rev, Fin.val_zero] at e
        omega
      rw [ite_eq_right hne, spliceCol_top _ _ _ hi]
      change U.largestLabel + (d : ℤ) - U.row i.rev = (d : ℤ) + U.rotation.col i
      rw [BetaDiagram.rotation_col]
      ring
    · have he : i = Fin.last n := by
        apply Fin.ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      rw [spliceCol_bot _ _ _ hi]
      change _ = (0 : ℤ)
      rw [he, Fin.rev_last, ite_eq_left rfl]
      have htop : U.largestLabel = U.row 0 := by
        change U.row 0 - U.col (Fin.last n) = U.row 0
        rw [hU, sub_zero]
      rw [htop, sub_self]

-- Associating the bridge across its literal scalar row preserves both beta lists.
private theorem splice_row_assoc {m n : ℕ} (V : BetaDiagram (m + 1))
    (U E : BetaDiagram (n + 1)) (hV : IsNorm V) (hU : IsNorm U) (hE : IsNorm E)
    (d : ℕ+) (hr : ∀ i, E.row i = if i = 0 then U.row i + (d : ℤ) else U.row i)
    (hc : ∀ i, E.col i = U.col i) :
    splice (splice V (seamRow d) hV rfl) U (splice_norm V (seamRow d) hV rfl) hU =
      splice V E hV hE := by
  let W := splice V (seamRow d) hV rfl
  apply beta_eq_of_lists
  · intro i
    change spliceRow W U i = spliceRow V E i
    by_cases hi : i.val < m + 1
    · rw [spliceRow_top _ _ _ hi, spliceRow_top _ _ _ hi, hr, ite_eq_left rfl]
      change U.row 0 + spliceRow V (seamRow d) ⟨i.val, hi⟩ =
        (U.row 0 + (d : ℤ)) + V.row ⟨i.val, hi⟩
      rw [spliceRow_top V (seamRow d) ⟨i.val, hi⟩ hi]
      exact (add_assoc _ _ _).symm
    · rw [spliceRow_bot _ _ _ hi, spliceRow_bot _ _ _ hi, hr]
      have hne : (⟨i.val - (m + 0), by have := i.isLt; omega⟩ : Fin (n + 1)) ≠ 0 := by
        intro h
        have e := congrArg Fin.val h
        change i.val - (m + 0) = 0 at e
        omega
      rw [ite_eq_right hne]
  · intro i
    change spliceCol W U i = spliceCol V E i
    by_cases hi : i.val < m
    · rw [spliceCol_top _ _ _ hi, spliceCol_top _ _ _ hi, hr, ite_eq_left rfl]
      change U.row 0 + spliceCol V (seamRow d) ⟨i.val, by omega⟩ =
        (U.row 0 + (d : ℤ)) + V.col ⟨i.val, by omega⟩
      rw [spliceCol_top V (seamRow d) ⟨i.val, by omega⟩ hi]
      exact (add_assoc _ _ _).symm
    · rw [spliceCol_bot _ _ _ hi, spliceCol_bot _ _ _ hi, hc]

private theorem schurOf_complete {n : ℕ} (U : BetaDiagram n) :
    schurOf (fun j : ℕ => complete (j : ℤ)) U = U.schur := by
  have h : fullMatrixOf (fun j : ℕ => complete (j : ℤ)) U = U.matrix := by
    ext i j : 1
    change letterOf (fun k : ℕ => complete (k : ℤ)) (U.row i - U.col j) =
      complete (U.row i - U.col j)
    generalize U.row i - U.col j = k
    change (if k < 0 then 0 else complete (k.toNat : ℤ)) = complete k
    split
    · exact (complete_of_neg ‹k < 0›).symm
    · rw [Int.toNat_of_nonneg (le_of_not_gt ‹¬ k < 0›)]
  rw [schurOf, h, BetaDiagram.schur]

private theorem splice_congr_left {m n : ℕ} {U U' : BetaDiagram (m + 1)}
    {hU : IsNorm U} {hU' : IsNorm U'} (V : BetaDiagram (n + 1)) (hV : IsNorm V)
    (h : U = U') : splice U V hU hV = splice U' V hU' hV := by
  subst U'
  rfl

private theorem bridge_turn {m n : ℕ} (U E : BetaDiagram (n + 1))
    (V F : BetaDiagram (m + 1)) (hU : IsNorm U) (hE : IsNorm E) (hV : IsNorm V)
    (hF : IsNorm F) (d : ℕ+)
    (er : ∀ i, E.row i = if i = 0 then U.row i + (d : ℤ) else U.row i)
    (ec : ∀ i, E.col i = U.col i)
    (fr : ∀ i, F.row i = if i = 0 then V.rotation.row i + (d : ℤ) else V.rotation.row i)
    (fc : ∀ i, F.col i = V.rotation.col i) :
    (splice V E hV hE).schur = (splice U.rotation F (U.rotation_col_last hU) hF).schur := by
  have h := (splice_reversed_whole_and_corner (fun j : ℕ => complete (j : ℤ)) V E hV hE).1
  rw [schurOf_complete, schurOf_complete] at h
  refine h.trans (congrArg BetaDiagram.schur ?_)
  exact (splice_congr_left V.rotation (V.rotation_col_last hV) (extension_turn U E hU d er ec)).trans
    (splice_row_assoc U.rotation V.rotation F (U.rotation_col_last hU)
      (V.rotation_col_last hV) hF d fr fc)

variable {Y : Diagram} {hY : IsConnectedSkew Y}

/-- The incoming cap of the turned run is the complete outgoing cap of the original. -/
@[simp] theorem leftCap_rotate (c : SelectedCoordinate Y hY) (d : ℕ+) (u : PathRun c.top) :
    leftCap c d u.rotate = rightCap c d u := by
  unfold leftCap rightCap
  apply congrArg c.residueMap
  refine (congrArg BetaDiagram.schur ?_).symm.trans (BetaDiagram.schur_rotation _)
  exact extension_turn u.board _ u.norm d (fun _ => rfl) (fun _ => rfl)

/-- The outgoing cap of the turned run is the complete incoming cap of the original. -/
@[simp] theorem rightCap_rotate (c : SelectedCoordinate Y hY) (d : ℕ+) (u : PathRun c.top) :
    rightCap c d u.rotate = leftCap c d u := by
  simpa only [rotate_rotate] using (leftCap_rotate c d u.rotate).symm

/-- Whole reversal preserves the physical interaction, including the sign of the
incident-cap subtraction. Neither run is independently turned. -/
theorem physicalEdge_rotate_reverse (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u v : PathRun c.top) : physicalEdge c d v.rotate u.rotate = physicalEdge c d u v := by
  unfold physicalEdge
  simp only [map_sub, map_mul]
  change c.residueMap (MvPolynomial.X d) * _ - rightCap c d v.rotate * leftCap c d u.rotate =
    c.residueMap (MvPolynomial.X d) * _ - rightCap c d u * leftCap c d v
  rw [rightCap_rotate, leftCap_rotate, mul_comm (leftCap c d v) (rightCap c d u)]
  apply congrArg (fun w => c.residueMap (MvPolynomial.X d) * w - rightCap c d u * leftCap c d v)
  apply congrArg c.residueMap
  symm
  refine bridge_turn u.board _ v.board _ u.norm ?_ v.norm ?_ d ?_ ?_ ?_ ?_
  all_goals
    intro i
    rfl

/-- The physical edge type recorded by the two directed incidences is symmetric. -/
theorem physicalEdge_comm_rotate (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u v : PathRun c.top) : physicalEdge c d u v.rotate = physicalEdge c d v u.rotate := by
  simpa only [rotate_rotate] using (physicalEdge_rotate_reverse c d u v.rotate).symm

private theorem ofRuns_snoc_of_last {K V : Type*} [Field K] (edge : V → V → K)
    (u v w : V) (a b e : K) (xs : List (V × K)) :
    ContinuantPath.ofRuns edge u a ((xs ++ [(v, b)]) ++ [(w, e)]) =
      (ContinuantPath.ofRuns edge u a (xs ++ [(v, b)])).snoc (edge v w) e := by
  induction xs generalizing u a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, ContinuantPath.ofRuns, ContinuantPath.snoc, ih]

private theorem ofRuns_reverse_of_last {K V : Type*} [Field K]
    (edge : V → V → K) (turn : V → V) (h : ∀ u v, edge (turn v) (turn u) = edge u v)
    (u v : V) (a b : K) (xs : List (V × K)) :
    (ContinuantPath.ofRuns edge u a (xs ++ [(v, b)])).reverse =
      ContinuantPath.ofRuns edge (turn v) b
        (xs.reverse.map (fun x => (turn x.1, x.2)) ++ [(turn u, a)]) := by
  induction xs generalizing u a with
  | nil =>
    change ContinuantPath.cons b (edge u v) (.last a) =
      ContinuantPath.cons b (edge (turn v) (turn u)) (.last a)
    rw [h]
  | cons x xs ih =>
    rw [List.cons_append, ContinuantPath.ofRuns, ContinuantPath.reverse, ih]
    rw [← h u x.1, ← ofRuns_snoc_of_last]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc]

private noncomputable def interiorLabel (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u : OwnRun c) : OwnRun c × OtherField c.top :=
  (u, rightCap c d u.val + leftCap c d u.val)

-- The labels are the actual suffix-label function inside `OriginalPath.minors`.
private theorem labels_append_last (c : SelectedCoordinate Y hY) (d : ℕ+)
    (labels : OwnRun c → List (OwnRun c) → List (OwnRun c × OtherField c.top))
    (h₀ : ∀ u, labels u [] = [(u, leftCap c d u.val)])
    (h₁ : ∀ u v vs, labels u (v :: vs) = interiorLabel c d u :: labels v vs)
    (u v : OwnRun c) (vs : List (OwnRun c)) :
    labels u (vs ++ [v]) =
      (u :: vs).map (interiorLabel c d) ++ [(v, leftCap c d v.val)] := by
  induction vs generalizing u with
  | nil => simp only [List.nil_append, h₁, h₀, List.map_cons, List.map_nil, List.cons_append]
  | cons w vs ih => simp only [List.cons_append, h₁, ih, List.map_cons]

/-- The original physical continuant, with the terminal cap specified by an
exact decomposition of the full original word. -/
private theorem path_of_word (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) {u v : OwnRun c} {vs : List (OwnRun c)}
    (h : P.first :: P.second :: P.later = u :: (vs ++ [v])) :
    P.physicalPath c d =
      ContinuantPath.ofRuns (fun w z : OwnRun c => physicalEdge c d w.val z.val)
        u (rightCap c d u.val) (vs.map (interiorLabel c d) ++ [(v, leftCap c d v.val)]) := by
  obtain ⟨hu, htail⟩ := List.cons.inj h
  unfold OriginalPath.physicalPath
  cases vs with
  | nil =>
    change P.second :: P.later = [v] at htail
    have hv := List.cons.inj htail
    rw [hu, hv.1, hv.2]
    all_goals rfl
  | cons w ws =>
    change P.second :: P.later = w :: (ws ++ [v]) at htail
    have hw := List.cons.inj htail
    rw [hu, hw.1, hw.2]
    apply congrArg (ContinuantPath.ofRuns _ u (rightCap c d u.val))
    refine labels_append_last c d _ ?_ ?_ w v ws
    · intro z
      rfl
    · intro z j js
      rfl

/-- The physical path behind the two original observations. Both endpoint
deletions can now be evaluated on the same inherited weights. -/
noncomputable def OriginalPath.continuant (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) : ContinuantPath (OtherField c.top) :=
  let tail := P.second :: P.later
  ContinuantPath.ofRuns (fun w z : OwnRun c => physicalEdge c d w.val z.val)
    P.first (rightCap c d P.first.val)
    (tail.dropLast.map (interiorLabel c d) ++
      [(tail.getLast (List.cons_ne_nil _ _),
        leftCap c d (tail.getLast (List.cons_ne_nil _ _)).val)])

/-- The two presentations of the physical path retain the same edges and caps. -/
theorem OriginalPath.physicalPath_eq_continuant (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) : P.physicalPath c d = P.continuant c d :=
  path_of_word c d P
    (congrArg (P.first :: ·) (List.dropLast_append_getLast (List.cons_ne_nil P.second P.later)).symm)

/-- The complete and first-deleted observations are those of the actual path. -/
theorem OriginalPath.minors_eq_continuant (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) : P.minors c d = (P.continuant c d).minors :=
  congrArg ContinuantPath.minors (P.physicalPath_eq_continuant c d)

private theorem interiorLabel_rotate (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u : OwnRun c) :
    interiorLabel c d (rotateOwn u) = (rotateOwn u, (interiorLabel c d u).2) := by
  change (rotateOwn u, rightCap c d u.val.rotate + leftCap c d u.val.rotate) =
    (rotateOwn u, rightCap c d u.val + leftCap c d u.val)
  rw [rightCap_rotate, leftCap_rotate, add_comm]

/-- The actual continuants in the reversed, half-turned word have the same
whole and the opposite inherited one-end minor. `Q` is a record on the
whole rotated original, not an independently rotated interval. -/
theorem OriginalPath.minors_rotate_word (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) (Q : OriginalPath c d (SkewGluing.rotate F))
    (h : Q.first :: Q.second :: Q.later =
      (P.first :: P.second :: P.later).reverse.map rotateOwn) :
    Q.minors c d = ((P.continuant c d).minors.1, (P.continuant c d).rightMinors.1) := by
  let tail := P.second :: P.later
  have hne : tail ≠ [] := List.cons_ne_nil _ _
  let v := tail.getLast hne
  let vs := tail.dropLast
  have hs : P.first :: P.second :: P.later = P.first :: (vs ++ [v]) :=
    congrArg (P.first :: ·) (List.dropLast_append_getLast hne).symm
  have hQ : Q.first :: Q.second :: Q.later =
      rotateOwn v :: (vs.reverse.map rotateOwn ++ [rotateOwn P.first]) := by
    rw [h, hs, List.reverse_cons, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.cons_append, List.nil_append,
      List.map_append, List.map_cons, List.map_nil]
  let edge := fun w z : OwnRun c => physicalEdge c d w.val z.val
  let p := ContinuantPath.ofRuns edge P.first (rightCap c d P.first.val)
    (vs.map (interiorLabel c d) ++ [(v, leftCap c d v.val)])
  change Q.minors c d = (p.minors.1, p.rightMinors.1)
  refine (congrArg ContinuantPath.minors (path_of_word c d Q hQ)).trans
    (Eq.trans ?_ (ContinuantPath.reverse_minors p).1)
  apply congrArg ContinuantPath.minors
  change ContinuantPath.ofRuns edge (rotateOwn v) (rightCap c d v.val.rotate)
      ((vs.reverse.map rotateOwn).map (interiorLabel c d) ++
        [(rotateOwn P.first, leftCap c d P.first.val.rotate)]) = p.reverse
  have hrev := ofRuns_reverse_of_last edge rotateOwn (fun w z =>
    physicalEdge_rotate_reverse c d w.val z.val) P.first v
    (rightCap c d P.first.val) (leftCap c d v.val) (vs.map (interiorLabel c d))
  change p.reverse = _ at hrev
  have hlabels :
      (vs.reverse.map (rotateOwn (c := c))).map (interiorLabel c d) =
        (vs.reverse.map (interiorLabel c d)).map (fun x => (rotateOwn x.1, x.2)) := by
    rw [List.map_map, List.map_map]
    apply congrArg (fun f => List.map f vs.reverse)
    funext w
    exact interiorLabel_rotate c d w
  rw [hrev, rightCap_rotate, leftCap_rotate, ← List.map_reverse, hlabels]

section OriginalFlags

open SkewRibbonPeriod (betaX betaY)

private abbrev Flags := Finset ℤ × Finset ℤ

private noncomputable def runFlags {N : ℕ+} (u : PathRun N) : Flags :=
  (Finset.univ.image u.board.row, Finset.univ.image u.board.col)

private noncomputable def joinFlags (d s : ℤ) (A B : Flags) : Flags :=
  (insert (s + d) (A.1 ∪ B.1.image (s + d + ·)),
   insert s (A.2 ∪ B.2.image (s + d + ·)))

private noncomputable def turnFlags (s : ℤ) (A : Flags) : Flags :=
  (A.2.image (s - ·), A.1.image (s - ·))

private theorem joinFlags_assoc (d s t : ℤ) (A B C : Flags) :
    joinFlags d (s + d + t) (joinFlags d s A B) C = joinFlags d s A (joinFlags d t B C) := by
  have he : s + d + (t + d) = s + d + t + d := by ring
  have hfun : (fun x : ℤ => s + d + (t + d + x)) = (fun x => s + d + t + d + x) := by
    funext x
    ring
  apply Prod.ext <;> ext x <;>
    simp only [joinFlags, Finset.image_insert, Finset.image_union, Finset.image_image,
      Function.comp_def, he, hfun, Finset.mem_insert, Finset.mem_union] <;> tauto

private theorem turnFlags_join (d s t : ℤ) (A B : Flags) :
    turnFlags (s + d + t) (joinFlags d s A B) =
      joinFlags d t (turnFlags t B) (turnFlags s A) := by
  have hrow : s + d + t - s = t + d := by ring
  have hcol : s + d + t - (s + d) = t := by ring
  have hA : (fun x : ℤ => t + d + (s - x)) = (fun x => s + d + t - x) := by
    funext x
    ring
  have hB : (fun x : ℤ => s + d + t - (s + d + x)) = (fun x => t - x) := by
    funext x
    ring
  apply Prod.ext <;> ext x <;>
    simp only [turnFlags, joinFlags, Finset.image_insert, Finset.image_union, Finset.image_image,
      Function.comp_def, hrow, hcol, hA, hB, Finset.mem_insert, Finset.mem_union] <;> tauto

private theorem image_rev {n : ℕ} (f : Fin n → ℤ) :
    Finset.univ.image (fun i : Fin n => f i.rev) = Finset.univ.image f := by
  apply Finset.ext
  intro x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨i.rev, hi⟩,
    fun ⟨i, hi⟩ => ⟨i.rev, by simpa only [Fin.rev_rev] using hi⟩⟩

private theorem runFlags_rotate {N : ℕ+} (u : PathRun N) :
    runFlags u.rotate = turnFlags (N : ℤ) (runFlags u) := by
  change (Finset.univ.image u.board.rotation.row, Finset.univ.image u.board.rotation.col) = _
  have hr : u.board.rotation.row = fun i : Fin (u.rank + 1) => (N : ℤ) - u.board.col i.rev := by
    funext i
    rw [BetaDiagram.rotation_row, u.top]
  have hc : u.board.rotation.col = fun i : Fin (u.rank + 1) => (N : ℤ) - u.board.row i.rev := by
    funext i
    rw [BetaDiagram.rotation_col, u.top]
  have h (f : Fin (u.rank + 1) → ℤ) :
      Finset.univ.image (fun i : Fin (u.rank + 1) => (N : ℤ) - f i.rev) =
      (Finset.univ.image f).image ((N : ℤ) - ·) := by
    rw [← image_rev f, Finset.image_image]
    all_goals rfl
  simp only [hr, hc, h, turnFlags, runFlags]

private def wordSpan {V : Type*} (N d : ℕ+) (xs : List V) : ℤ :=
  (N : ℤ) + (xs.length : ℤ) * ((N : ℤ) + (d : ℤ))

private theorem wordSpan_cons {V : Type*} (N d : ℕ+) (u : V) (us : List V) :
    wordSpan N d (u :: us) = (N : ℤ) + (d : ℤ) + wordSpan N d us := by
  simp only [wordSpan, List.length_cons, Nat.cast_succ]
  ring

private theorem scalarFlags_snoc {N : ℕ+} (d : ℕ+) (u v : PathRun N) (us : List (PathRun N)) :
    scalarFlags N d u (us ++ [v]) =
      joinFlags (d : ℤ) (wordSpan N d us) (scalarFlags N d u us) (runFlags v) := by
  induction us generalizing u with
  | nil => simp only [List.nil_append, wordSpan, List.length_nil, Nat.cast_zero, zero_mul,
      add_zero, scalarFlags, joinFlags, runFlags]
  | cons w ws ih =>
    change joinFlags (d : ℤ) (N : ℤ) (runFlags u) (scalarFlags N d w (ws ++ [v])) =
      joinFlags (d : ℤ) (wordSpan N d (w :: ws))
        (joinFlags (d : ℤ) (N : ℤ) (runFlags u) (scalarFlags N d w ws)) (runFlags v)
    rw [ih, wordSpan_cons, joinFlags_assoc]

private theorem scalarFlags_top {N : ℕ+} (d : ℕ+) (u : PathRun N) (us : List (PathRun N)) :
    wordSpan N d us ∈ (scalarFlags N d u us).1 ∧
    ∀ z ∈ (scalarFlags N d u us).1, z ≤ wordSpan N d us := by
  have hN : 0 < (N : ℤ) := by exact_mod_cast N.pos
  have hd : 0 < (d : ℤ) := by exact_mod_cast d.pos
  have ht (w : PathRun N) : w.board.row 0 = (N : ℤ) := by
    simpa only [BetaDiagram.largestLabel, w.norm, sub_zero] using w.top
  have bound (w : PathRun N) (i : Fin (w.rank + 1)) : w.board.row i ≤ (N : ℤ) :=
    (w.board.row_strictAnti.antitone (Fin.zero_le i)).trans_eq (ht w)
  induction us generalizing u with
  | nil =>
    constructor
    · simp only [wordSpan, List.length_nil, Nat.cast_zero, zero_mul, add_zero, scalarFlags]
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, ht u⟩
    · intro z hz
      change z ∈ Finset.univ.image u.board.row at hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      simpa only [wordSpan, List.length_nil, Nat.cast_zero, zero_mul, add_zero] using bound u i
  | cons w ws ih =>
    obtain ⟨hm, hb⟩ := ih w
    rw [wordSpan_cons]
    have hs : 0 ≤ wordSpan N d ws := by
      unfold wordSpan
      exact add_nonneg hN.le (mul_nonneg (by positivity) (add_nonneg hN.le hd.le))
    constructor
    · change _ ∈ (joinFlags (d : ℤ) (N : ℤ) (runFlags u) (scalarFlags N d w ws)).1
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hm, rfl⟩))
    · intro z hz
      change z ∈ (joinFlags (d : ℤ) (N : ℤ) (runFlags u) (scalarFlags N d w ws)).1 at hz
      simp only [joinFlags, runFlags, Finset.mem_insert, Finset.mem_union,
        Finset.mem_image, Finset.mem_univ, true_and] at hz
      rcases hz with rfl | ⟨i, rfl⟩ | ⟨x, hx, rfl⟩
      · omega
      · have hi := bound u i
        omega
      · have hi := hb x hx
        omega

private noncomputable def flagsOf {N : ℕ+} (d : ℕ+) : List (PathRun N) → Flags
  | [] => (∅, ∅)
  | u :: us => scalarFlags N d u us

private theorem flagsOf_reverse {N : ℕ+} (d : ℕ+) (u : PathRun N) (us : List (PathRun N)) :
    flagsOf d ((u :: us).reverse.map rotate) =
      turnFlags (wordSpan N d us) (scalarFlags N d u us) := by
  induction us generalizing u with
  | nil =>
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      flagsOf, wordSpan, List.length_nil, Nat.cast_zero, zero_mul, add_zero, runFlags, scalarFlags]
      using runFlags_rotate u
  | cons v vs ih =>
    let R := (v :: vs).reverse.map rotate
    have hlen : R.length = (v :: vs).length := by simp [R]
    have hR : flagsOf d R = turnFlags (wordSpan N d vs) (scalarFlags N d v vs) := ih v
    have he : (u :: v :: vs).reverse.map rotate = R ++ [u.rotate] := by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, R]
    have hn : R ≠ [] := by
      intro hn
      rw [hn] at hlen
      simp at hlen
    obtain ⟨w, ws, eqR⟩ := List.exists_cons_of_ne_nil hn
    rw [he, eqR, wordSpan_cons]
    rw [eqR] at hlen hR
    have hsz : ws.length = vs.length := by
      simp only [List.length_cons] at hlen
      omega
    have hspan : wordSpan N d ws = wordSpan N d vs := by simp only [wordSpan, hsz]
    change scalarFlags N d w (ws ++ [u.rotate]) =
      turnFlags ((N : ℤ) + (d : ℤ) + wordSpan N d vs)
        (joinFlags (d : ℤ) (N : ℤ) (runFlags u) (scalarFlags N d v vs))
    rw [scalarFlags_snoc, hspan, runFlags_rotate, turnFlags_join]
    exact congrArg (fun S => joinFlags (d : ℤ) (wordSpan N d vs) S
      (turnFlags (N : ℤ) (runFlags u))) hR

private theorem mem_turn_image (s x : ℤ) (B : Finset ℤ) :
    x ∈ B.image (s - ·) ↔ s - x ∈ B := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [show s - x = y by omega]
  · intro hx
    exact ⟨s - x, hx, by omega⟩

/-- The actual whole half-turn has a path record on precisely the reversed
and individually turned run list, with both copies of each scalar seam. -/
theorem OriginalPath.exists_rotate (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (hF : IsConnectedSkew F) (P : OriginalPath c d F) :
    ∃ Q : OriginalPath c d (SkewGluing.rotate F),
      Q.first :: Q.second :: Q.later = (P.first :: P.second :: P.later).reverse.map rotateOwn := by
  let us := (P.second :: P.later).map Subtype.val
  let R : List (OwnRun c) := (P.first :: P.second :: P.later).reverse.map rotateOwn
  let s := wordSpan c.top d us
  have hspan : (SkewGluing.span F : ℤ) = s := by
    have hm : (SkewGluing.span F : ℤ) ∈ betaX F := by
      rw [← SkewRibbonPeriod.xi_zero_eq_span hF]
      change (SkewGluing.cellProfile F).2.xi 0 ∈ Finset.univ.image (SkewGluing.cellProfile F).2.xi
      exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    obtain ⟨ht, hb⟩ := scalarFlags_top d P.first.val us
    rw [P.rows] at hm
    have hs : s ∈ betaX F := by
      rw [P.rows]
      exact ht
    exact le_antisymm (hb _ hm) (SkewRibbonPeriod.betaX_bounds hF hs).2
  have hflags : flagsOf d (R.map Subtype.val) =
      turnFlags s (scalarFlags c.top d P.first.val us) := by
    change flagsOf d
        (((P.first :: P.second :: P.later).reverse.map rotateOwn).map Subtype.val) = _
    simp only [List.map_map]
    have hb := flagsOf_reverse d P.first.val us
    change flagsOf d (((P.first :: P.second :: P.later).map Subtype.val).reverse.map rotate) = _ at hb
    have hmap :
        (Subtype.val ∘ rotateOwn (c := c)) = (rotate ∘ Subtype.val : OwnRun c → PathRun c.top) := by
      funext w
      rfl
    rw [← List.map_reverse, List.map_map, ← hmap] at hb
    exact hb
  have hlen : 2 ≤ R.length := by
    simp only [R, List.length_map, List.length_reverse, List.length_cons]
    omega
  have hn : R ≠ [] := by
    intro he
    rw [he] at hlen
    simp at hlen
  obtain ⟨u, tail, he⟩ := List.exists_cons_of_ne_nil hn
  have htail : tail ≠ [] := by
    intro ht
    rw [he, ht] at hlen
    simp at hlen
  obtain ⟨v, vs, ht⟩ := List.exists_cons_of_ne_nil htail
  rw [he, ht] at hflags
  refine ⟨⟨u, v, vs, ?_, ?_⟩, ?_⟩
  · ext x
    rw [SkewRibbonPeriod.mem_betaX_rotate hF, hspan, P.cols]
    have hx := congrArg Prod.fst hflags
    change (scalarFlags c.top d u.val ((v :: vs).map Subtype.val)).1 =
      ((scalarFlags c.top d P.first.val us).2).image (s - ·) at hx
    rw [hx, mem_turn_image]
  · ext x
    rw [SkewRibbonPeriod.mem_betaY_rotate hF, hspan, P.rows]
    have hx := congrArg Prod.snd hflags
    change (scalarFlags c.top d u.val ((v :: vs).map Subtype.val)).2 =
      ((scalarFlags c.top d P.first.val us).1).image (s - ·) at hx
    rw [hx, mem_turn_image]
  · exact (he.trans (congrArg (u :: ·) ht)).symm

end OriginalFlags

/-- The rotated original supplies the same full observation and the opposite
inherited endpoint minor, without separately admitting a rotated suffix. -/
theorem OriginalPath.exists_rotate_minors (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (hF : IsConnectedSkew F) (P : OriginalPath c d F) :
    ∃ Q : OriginalPath c d (SkewGluing.rotate F),
      Q.minors c d = ((P.continuant c d).minors.1, (P.continuant c d).rightMinors.1) := by
  obtain ⟨Q, hQ⟩ := P.exists_rotate c d hF
  exact ⟨Q, P.minors_rotate_word c d Q hQ⟩

open Polynomial ContinuantPath in
/-- A common free cap returns the original or its whole half-turn at
distinct endpoints, and at equal endpoints with nonconstant boundary difference. -/
theorem original_eq_or_rotate_of_free_cap_nonresonant
    (c : SelectedCoordinate Y hY) (d : ℕ+) (hd : d < c.top)
    {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (P : OriginalPath c d F) (Q : OriginalPath c d H)
    (S : Subfield (OtherField c.top)) {a : OtherField c.top} (ha : Transcendental S a)
    {u v u' v' l r l' r' : S} {p q : ContinuantPath S}
    (hP : P.physicalPath c d = atCommonCap (algebraMap S (OtherField c.top)) a u v l r p)
    (hQ : Q.physicalPath c d = atCommonCap (algebraMap S (OtherField c.top)) a u' v' l' r' q)
    (h : (P.minors c d).1 = (Q.minors c d).1)
    (hn : u ≠ v ∨ (C r * p.rightMinors.1 - C l * p.minors.2).natDegree ≠ 0) :
    (∃ w, H = SkewGluing.translate w F) ∨ (∃ w, H = SkewGluing.translate w (SkewGluing.rotate F)) := by
  let f := algebraMap S (OtherField c.top)
  have hwhole : (atCommonCap f a u v l r p).minors.1 =
      (atCommonCap f a u' v' l' r' q).minors.1 :=
    (congrArg (fun x : ContinuantPath (OtherField c.top) => x.minors.1) hP).symm.trans
      (h.trans (congrArg (fun x : ContinuantPath (OtherField c.top) => x.minors.1) hQ))
  have forward : (atCommonCap f a u v l r p).minors = (atCommonCap f a u' v' l' r' q).minors →
      ∃ w, H = SkewGluing.translate w F := by
    intro h'
    apply original_eq_of_minors_eq c d hd hF hH P Q
    exact (congrArg ContinuantPath.minors hP).trans (h'.trans (congrArg ContinuantPath.minors hQ).symm)
  have backward :
      (atCommonCap f a u v l r p).minors = (atCommonCap f a v' u' r' l' q.reverse).minors →
      ∃ w, H = SkewGluing.translate w (SkewGluing.rotate F) := by
    intro h'
    obtain ⟨Q', he⟩ := Q.exists_rotate_minors c d hH
    rw [← Q.physicalPath_eq_continuant c d, hQ,
      ← (reverse_minors (atCommonCap f a u' v' l' r' q)).1,
      reverse_atCommonCap] at he
    have hm : P.minors c d = Q'.minors c d :=
      (congrArg ContinuantPath.minors hP).trans (h'.trans he.symm)
    obtain ⟨w, hw⟩ := original_eq_of_minors_eq c d hd hF (isConnectedSkew_rotate hH) P Q' hm
    refine ⟨-w, ?_⟩
    have hh : SkewGluing.rotate H = SkewGluing.translate w F := hw
    simpa only [SkewGluing.rotate_rotate, SkewGluing.rotate_translate_eq] using congrArg SkewGluing.rotate hh
  have hr := (reverse_minors (atCommonCap f a u' v' l' r' q)).1
  rw [reverse_atCommonCap] at hr
  have hrev : (atCommonCap f a u v l r p).minors.1 =
      (atCommonCap f a v' u' r' l' q.reverse).minors.1 :=
    hwhole.trans (congrArg Prod.fst hr).symm
  obtain ⟨_, halign, _⟩ := boundary_of_free_cap ha hwhole
  by_cases huv : u = v
  · subst v
    obtain ⟨hu, hv⟩ : u = u' ∧ u = v' := halign.elim id fun h => ⟨h.2, h.1⟩
    subst u'
    subst v'
    obtain ⟨hinterior, _, _, cases⟩ := equal_end_boundary_of_free_cap ha hwhole
    rcases cases with hal | hswap | hconst
    · exact Or.inl (forward (Prod.ext hwhole (first_deleted_of_common_cap hinterior hal.2)))
    · have hq := reverse_minors q
      have hq₁ := congrArg (Prod.fst : S[X] × S[X] → S[X]) hq.1
      have hq₂ := congrArg (Prod.fst : S[X] × S[X] → S[X]) hq.2
      exact Or.inr (backward (Prod.ext hrev (first_deleted_of_common_cap
        (hinterior.trans hq₁.symm) (by rw [hq₂]; exact hswap.2))))
    · exact (hn.resolve_left (not_not_intro rfl) hconst.1).elim
  · rcases halign with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst u'
      subst v'
      exact Or.inl (forward (minors_of_free_cap_distinct ha huv hwhole))
    · subst u'
      subst v'
      exact Or.inr (backward (minors_of_free_cap_distinct ha huv hrev))

end SkewAreaInduction.PathRun
