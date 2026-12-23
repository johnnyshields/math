/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewAreaInduction.PathEdge
import SkewAreaInduction.PathBoundary

/-!
# Original return from an oriented homogeneous path

The original record retains the complete shifted row and column flags, including
both copies of each scalar coordinate. Equality of the full continuant and of the
correctly oriented endpoint minor returns those flags, without treating an
inherited suffix as a separate equal-whole pair.
-/

namespace SkewAreaInduction.PathRun

open CornerGluing (hh)
open SkewGluing SkewCofactorIndependence SkewCoframeRigidity.Coframe
open SkewCornerDescent.Matrix
open SkewRibbonPeriod (betaX betaY)

variable {Y : CornerGluing.Diagram} {hY : CornerGluing.IsConnectedSkew Y}

/-- Complete native flags of the run word, including the one-row separators.
The first run is at low content; the last run has no outgoing separator. -/
noncomputable def scalarFlags (N d : ℕ+) (u : PathRun N) :
    List (PathRun N) → Finset ℤ × Finset ℤ
  | [] => (Finset.univ.image u.board.row, Finset.univ.image u.board.col)
  | v :: vs =>
      let T := scalarFlags N d v vs
      let g := (N : ℤ) + (d : ℤ)
      (insert g ((Finset.univ.image u.board.row) ∪ T.1.image (g + ·)),
        insert (N : ℤ) ((Finset.univ.image u.board.col) ∪ T.2.image (g + ·)))

/-- A supplied complete actual homogeneous path. No FULL claim is made about a
prefix or suffix: the exact scalar concatenation is on the original flag lists. -/
structure OriginalPath (c : SelectedCoordinate Y hY) (d : ℕ+) (F : Diagram) where
  first : OwnRun c
  second : OwnRun c
  later : List (OwnRun c)
  rows : betaX F = (scalarFlags c.top d first.val ((second :: later).map Subtype.val)).1
  cols : betaY F = (scalarFlags c.top d first.val ((second :: later).map Subtype.val)).2

private noncomputable def suffixLabels (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u : OwnRun c) : List (OwnRun c) → List (OwnRun c × OtherField c.top)
  | [] => [(u, leftCap c d u.val)]
  | v :: vs => (u, rightCap c d u.val + leftCap c d u.val) :: suffixLabels c d v vs

private theorem suffixLabels_runs (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u : OwnRun c) (vs : List (OwnRun c)) :
    (suffixLabels c d u vs).map Prod.fst = u :: vs := by
  induction vs generalizing u with
  | nil => rfl
  | cons v vs ih => simp only [suffixLabels, List.map_cons, ih]

private noncomputable def nativeEdge (c : SelectedCoordinate Y hY) (d : ℕ+)
    (u v : OwnRun c) : OtherField c.top := physicalEdge c d u.val v.val

/-- The complete physical run path; an interior diagonal retains both caps. -/
noncomputable def OriginalPath.physicalPath (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) : ContinuantPath (OtherField c.top) :=
  ContinuantPath.ofRuns (nativeEdge c d) P.first (rightCap c d P.first.val)
    (suffixLabels c d P.second P.later)

/-- The complete physical matching polynomial and its first-deleted minor. -/
noncomputable def OriginalPath.minors (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F) : Polynomial (OtherField c.top) ×
      Polynomial (OtherField c.top) :=
  (P.physicalPath c d).minors

private theorem path_edges_ne {K V : Type*} [Field K] (edge : V → V → K)
    (hn : ∀ u v, edge u v ≠ 0) (u : V) (a : K) (xs : List (V × K)) :
    (ContinuantPath.ofRuns edge u a xs).EdgesNonzero := by
  induction xs generalizing u a with
  | nil => trivial
  | cons v vs ih => exact ⟨hn u v.1, ih v.1 v.2⟩

private theorem profile_eq_of_flags {F H : Diagram} (hX : betaX F = betaX H)
    (hY : betaY F = betaY H) : cellProfile F = cellProfile H := by
  unfold betaX at hX
  unfold betaY at hY
  generalize cellProfile F = P at hX hY ⊢
  generalize cellProfile H = Q at hX hY ⊢
  rcases P with ⟨n, P⟩
  rcases Q with ⟨m, Q⟩
  have hx : Finset.univ.image P.xi = Finset.univ.image Q.xi := hX
  have hy : Finset.univ.image P.zeta = Finset.univ.image Q.zeta := hY
  have hc := congrArg Finset.card hx
  rw [Finset.card_image_of_injective _ P.xi_strictAnti.injective,
    Finset.card_image_of_injective _ Q.xi_strictAnti.injective] at hc
  have hnm : n = m := by simpa using hc
  subst m
  have H (f g : Fin (n + 1) → ℤ) (hf : StrictAnti f) (hg : StrictAnti g)
      (he : Finset.univ.image f = Finset.univ.image g) : f = g := by
    apply strictAnti_eq_of_range_eq hf hg
    ext z
    simpa only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_range] using
      (show z ∈ Finset.univ.image f ↔ z ∈ Finset.univ.image g by rw [he])
  have hx' := H _ _ P.xi_strictAnti Q.xi_strictAnti hx
  have hy' := H _ _ P.zeta_strictAnti Q.zeta_strictAnti hy
  have hp : P = Q := by
    apply SkewGluing.Profile.ext
    · funext i
      apply Int.ofNat_inj.mp
      rw [← P.xi_sub_zeta i, hx', hy', Q.xi_sub_zeta]
    · funext i
      apply Int.ofNat_inj.mp
      rw [← P.xi_succ_sub_zeta_castSucc i, hx', hy', Q.xi_succ_sub_zeta_castSucc]
  subst Q
  rfl

private def firstDiagonal {K : Type*} : ContinuantPath K → K
  | .last c => c
  | .cons c _ _ => c

private theorem firstDiagonal_ofRuns {K V : Type*} (edge : V → V → K) (v : V) (c : K)
    (xs : List (V × K)) : firstDiagonal (ContinuantPath.ofRuns edge v c xs) = c := by
  cases xs <;> rfl

/-- A supplied complete matching polynomial and oriented endpoint minor recover
all actual runs and scalar joins of the same two original diagrams. -/
theorem original_eq_of_minors_eq (c : SelectedCoordinate Y hY) (d : ℕ+)
    (hd : d < c.top) {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (P : OriginalPath c d F) (Q : OriginalPath c d H) (h : P.minors c d = Q.minors c d) :
    ∃ v : ℤ × ℤ, H = translate v F := by
  obtain ⟨hi, hz⟩ := own_edge_faithful c d hd P.first
  let E := nativeEdge c d
  let xs := suffixLabels c d P.second P.later
  let ys := suffixLabels c d Q.second Q.later
  let A := ContinuantPath.ofRuns E P.first (rightCap c d P.first.val) xs
  let B := ContinuantPath.ofRuns E Q.first (rightCap c d Q.first.val) ys
  have hab : A = B := ContinuantPath.eq_of_minors_eq (path_edges_ne E hz _ _ xs)
    (path_edges_ne E hz _ _ ys) h
  have hfirstCap : rightCap c d P.first.val = rightCap c d Q.first.val := by
    have hd := congrArg firstDiagonal hab
    change firstDiagonal (ContinuantPath.ofRuns E P.first _ xs) =
      firstDiagonal (ContinuantPath.ofRuns E Q.first _ ys) at hd
    simpa only [firstDiagonal_ofRuns] using hd
  have hfirst : P.first = Q.first := Subtype.ext
    (eq_of_rightCap_eq c d P.first.property Q.first.property hfirstCap)
  have hp : xs = ys := by
    change ContinuantPath.ofRuns E P.first _ xs = ContinuantPath.ofRuns E Q.first _ ys at hab
    rw [← hfirst] at hab
    exact (ContinuantPath.runs_eq_of_path_eq E hi P.first hab).2
  have hlist := congrArg (List.map Prod.fst) hp
  change (suffixLabels c d P.second P.later).map Prod.fst =
    (suffixLabels c d Q.second Q.later).map Prod.fst at hlist
  rw [suffixLabels_runs, suffixLabels_runs] at hlist
  refine exists_translate_of_cellProfile_eq hF hH (profile_eq_of_flags ?_ ?_)
  · rw [P.rows, Q.rows, hfirst, hlist]
  · rw [P.cols, Q.cols, hfirst, hlist]

/-- If the same observations are available after one whole half-turn, return
the same original in that orientation; no interval may be independently turned. -/
theorem original_eq_or_rotate_of_minors_eq (c : SelectedCoordinate Y hY) (d : ℕ+)
    (hd : d < c.top) {F H G : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (hg : G = F ∨ G = SkewGluing.rotate F) (P : OriginalPath c d G) (Q : OriginalPath c d H)
    (h : P.minors c d = Q.minors c d) :
    (∃ v, H = translate v F) ∨ ∃ v, H = translate v (SkewGluing.rotate F) := by
  rcases hg with rfl | rfl
  · exact Or.inl (original_eq_of_minors_eq c d hd hF hH P Q h)
  · exact Or.inr (original_eq_of_minors_eq c d hd (isConnectedSkew_rotate hF) hH P Q h)

/-- Once the original weights are presented in a common free-cap coordinate
with distinct aligned endpoints, the full continuant suffices to return the
actual original. Equality of the endpoint minor is derived, not assumed. -/
theorem original_eq_of_free_cap_distinct (c : SelectedCoordinate Y hY) (d : ℕ+)
    (hd : d < c.top) {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (P : OriginalPath c d F) (Q : OriginalPath c d H)
    (S : Subfield (OtherField c.top)) {a : OtherField c.top} (ha : Transcendental S a)
    {u v l r l' r' : S} (huv : u ≠ v) {p q : ContinuantPath S}
    (hP : P.minors c d = (ContinuantPath.atCommonCap (algebraMap S (OtherField c.top))
      a u v l r p).minors)
    (hQ : Q.minors c d = (ContinuantPath.atCommonCap (algebraMap S (OtherField c.top))
      a u v l' r' q).minors)
    (h : (P.minors c d).1 = (Q.minors c d).1) :
    ∃ w, H = translate w F := by
  apply original_eq_of_minors_eq c d hd hF hH P Q
  rw [hP, hQ] at h ⊢
  exact ContinuantPath.minors_of_free_cap_distinct ha huv h

private theorem suffix_at_common_cap (c : SelectedCoordinate Y hY) (d : ℕ+)
    (S : Subfield (OtherField c.top)) (a : OtherField c.top)
    (u v : OwnRun c) (vs : List (OwnRun c))
    (hR : ∀ w ∈ u :: vs ++ [v], rightCap c d w.val - a ∈ S)
    (hL : ∀ w ∈ u :: vs ++ [v], leftCap c d w.val - a ∈ S)
    (hE : ∀ w ∈ u :: vs ++ [v], ∀ z ∈ u :: vs ++ [v], nativeEdge c d w z ∈ S) :
    ∃ (p : ContinuantPath S) (r t : S),
      (t : OtherField c.top) = leftCap c d v.val - a ∧
      ContinuantPath.ofRuns (nativeEdge c d) u (rightCap c d u.val + leftCap c d u.val)
        (suffixLabels c d u (vs ++ [v])).tail =
      (ContinuantPath.mapShift (algebraMap S (OtherField c.top)) (2 * a) p).snoc
        (r : OtherField c.top) ((t : OtherField c.top) + a) := by
  induction vs generalizing u with
  | nil =>
    let diag : S := ⟨(rightCap c d u.val - a) + (leftCap c d u.val - a),
      S.add_mem (hR u (by simp)) (hL u (by simp))⟩
    let t : S := ⟨leftCap c d v.val - a, hL v (by simp)⟩
    let r : S := ⟨nativeEdge c d u v, hE u (by simp) v (by simp)⟩
    refine ⟨.last diag, r, t, rfl, ?_⟩
    have hdiag : ((diag : S) : OtherField c.top) + 2 * a =
        rightCap c d u.val + leftCap c d u.val := by
      change (rightCap c d u.val - a) + (leftCap c d u.val - a) + 2 * a = _
      ring
    have hend : (t : OtherField c.top) + a = leftCap c d v.val := sub_add_cancel _ _
    simp only [List.nil_append, suffixLabels, List.tail_cons, ContinuantPath.ofRuns,
      ContinuantPath.mapShift, ContinuantPath.snoc, hend]
    change ContinuantPath.cons _ _ _ = ContinuantPath.cons
      ((diag : OtherField c.top) + 2 * a) (nativeEdge c d u v) _
    rw [hdiag]
  | cons w ws ih =>
    have hin {z : OwnRun c} (hz : z ∈ w :: ws ++ [v]) : z ∈ u :: (w :: ws) ++ [v] := by
      simpa only [List.cons_append] using List.mem_cons_of_mem u hz
    obtain ⟨p, r, t, ht, hp⟩ := ih w
      (fun z hz => hR z (hin hz)) (fun z hz => hL z (hin hz))
      (fun z hz w hw => hE z (hin hz) w (hin hw))
    let diag : S := ⟨(rightCap c d u.val - a) + (leftCap c d u.val - a),
      S.add_mem (hR u (by simp)) (hL u (by simp))⟩
    let e : S := ⟨nativeEdge c d u w, hE u (by simp) w (by simp)⟩
    refine ⟨.cons diag e p, r, t, ht, ?_⟩
    have hdiag : ((diag : S) : OtherField c.top) + 2 * a =
        rightCap c d u.val + leftCap c d u.val := by
      change (rightCap c d u.val - a) + (leftCap c d u.val - a) + 2 * a = _
      ring
    have hh : suffixLabels c d w (ws ++ [v]) =
        (w, rightCap c d w.val + leftCap c d w.val) ::
          (suffixLabels c d w (ws ++ [v])).tail := by
      cases ws <;> rfl
    rw [show (suffixLabels c d u ((w :: ws) ++ [v])).tail =
      suffixLabels c d w (ws ++ [v]) from rfl, hh, ContinuantPath.ofRuns]
    change ContinuantPath.cons _ _ _ =
      ContinuantPath.cons ((diag : OtherField c.top) + 2 * a) _ _
    rw [hdiag]
    congr 1

/-- Relative cap residues and the actual edges lie in the supplied field.
The normalized interior presentation is constructed from the original
ordered run list; no inherited minor is assumed. -/
theorem OriginalPath.common_cap_presentation (c : SelectedCoordinate Y hY) (d : ℕ+)
    {F : Diagram} (P : OriginalPath c d F)
    (S : Subfield (OtherField c.top)) (a : OtherField c.top) (hn : P.later ≠ [])
    (hR : ∀ w ∈ P.first :: P.second :: P.later, rightCap c d w.val - a ∈ S)
    (hL : ∀ w ∈ P.first :: P.second :: P.later, leftCap c d w.val - a ∈ S)
    (hE : ∀ w ∈ P.first :: P.second :: P.later,
      ∀ z ∈ P.first :: P.second :: P.later, physicalEdge c d w.val z.val ∈ S) :
    ∃ (p : ContinuantPath S) (u v l r : S),
      (u : OtherField c.top) = rightCap c d P.first.val - a ∧
      (v : OtherField c.top) = leftCap c d (P.later.getLast hn).val - a ∧
      P.physicalPath c d = ContinuantPath.atCommonCap (algebraMap S (OtherField c.top)) a u v l r p := by
  let last := P.later.getLast hn
  let ws := P.later.dropLast
  have hsplit : ws ++ [last] = P.later := List.dropLast_append_getLast hn
  have hmem {z : OwnRun c} (hz : z ∈ P.second :: ws ++ [last]) :
      z ∈ P.first :: P.second :: P.later := by
    change z ∈ P.second :: (ws ++ [last]) at hz
    rw [hsplit] at hz
    exact List.mem_cons_of_mem _ hz
  obtain ⟨p, r, v, hv, hp⟩ := suffix_at_common_cap c d S a P.second last ws
    (fun z hz => hR z (hmem hz)) (fun z hz => hL z (hmem hz))
    (fun z hz w hw => hE z (hmem hz) w (hmem hw))
  let u : S := ⟨rightCap c d P.first.val - a, hR _ (by simp)⟩
  let l : S := ⟨nativeEdge c d P.first P.second, hE _ (by simp) _ (by simp)⟩
  refine ⟨p, u, v, l, r, rfl, hv, ?_⟩
  have hu : (u : OtherField c.top) + a = rightCap c d P.first.val := sub_add_cancel _ _
  have hlabels : suffixLabels c d P.second (ws ++ [last]) =
      (P.second, rightCap c d P.second.val + leftCap c d P.second.val) ::
        (suffixLabels c d P.second (ws ++ [last])).tail := by
    cases ws <;> rfl
  unfold OriginalPath.physicalPath ContinuantPath.atCommonCap
  change ContinuantPath.ofRuns (nativeEdge c d) P.first _ _ =
    ContinuantPath.cons ((u : OtherField c.top) + a) (nativeEdge c d P.first P.second) _
  rw [hu, ← hsplit, hlabels, ContinuantPath.ofRuns, hp]
  rfl

/-- The full continuant returns the actual original at aligned distinct
endpoints, with the coefficient field tested on the actual caps and edges. -/
theorem original_eq_of_free_cap_aligned (c : SelectedCoordinate Y hY) (d : ℕ+)
    (hd : d < c.top) {F H : Diagram} (hF : IsConnectedSkew F) (hH : IsConnectedSkew H)
    (P : OriginalPath c d F) (Q : OriginalPath c d H)
    (hp : P.later ≠ []) (hq : Q.later ≠ [])
    (S : Subfield (OtherField c.top)) {a : OtherField c.top} (ha : Transcendental S a)
    (hR : ∀ w ∈ P.first :: P.second :: P.later ++ (Q.first :: Q.second :: Q.later),
      rightCap c d w.val - a ∈ S)
    (hL : ∀ w ∈ P.first :: P.second :: P.later ++ (Q.first :: Q.second :: Q.later),
      leftCap c d w.val - a ∈ S)
    (hE : ∀ w ∈ P.first :: P.second :: P.later ++ (Q.first :: Q.second :: Q.later),
      ∀ z ∈ P.first :: P.second :: P.later ++ (Q.first :: Q.second :: Q.later),
        physicalEdge c d w.val z.val ∈ S)
    (hfirst : rightCap c d P.first.val = rightCap c d Q.first.val)
    (hlast : leftCap c d (P.later.getLast hp).val = leftCap c d (Q.later.getLast hq).val)
    (hneq : rightCap c d P.first.val ≠ leftCap c d (P.later.getLast hp).val)
    (h : (P.minors c d).1 = (Q.minors c d).1) :
    ∃ w, H = translate w F := by
  let ps := P.first :: P.second :: P.later
  let qs := Q.first :: Q.second :: Q.later
  have hmem₁ {w} (hw : w ∈ ps) : w ∈ ps ++ qs := List.mem_append_left _ hw
  have hmem₂ {w} (hw : w ∈ qs) : w ∈ ps ++ qs := List.mem_append_right _ hw
  obtain ⟨p, u, v, l, r, hu, hv, hP⟩ := P.common_cap_presentation c d S a hp
    (fun w hw => hR w (hmem₁ hw)) (fun w hw => hL w (hmem₁ hw))
    (fun w hw z hz => hE w (hmem₁ hw) z (hmem₁ hz))
  obtain ⟨q, u', v', l', r', hu', hv', hQ⟩ := Q.common_cap_presentation c d S a hq
    (fun w hw => hR w (hmem₂ hw)) (fun w hw => hL w (hmem₂ hw))
    (fun w hw z hz => hE w (hmem₂ hw) z (hmem₂ hz))
  have he₁ : u = u' := Subtype.ext (hu.trans ((congrArg (· - a) hfirst).trans hu'.symm))
  have he₂ : v = v' := Subtype.ext (hv.trans ((congrArg (· - a) hlast).trans hv'.symm))
  have hne : u ≠ v := by
    intro e
    have hh := congrArg (fun x : S => (x : OtherField c.top)) e
    rw [hu, hv] at hh
    exact hneq (sub_left_inj.mp hh)
  subst u'
  subst v'
  exact original_eq_of_free_cap_distinct c d hd hF hH P Q S ha hne
    (congrArg ContinuantPath.minors hP) (congrArg ContinuantPath.minors hQ) h

end SkewAreaInduction.PathRun
