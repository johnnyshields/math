/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.PaddedStrideEdge

/-!
# The path windows of the padded wholes in the form of the two-cap energy consumer

The paths of the two-cap energy are the windows of the normalized padded wholes at the stride
positions `j * p`: `H j`, `H' j` for the mate and its half-turn, `F j`, `F' j` for the source and
its half-turn.  The adjacent edge and the same-index traces of the original chart are the
hypotheses `hEdge` and `hSelf` of the consumer, with the moving multiplier of the first window.
-/

-- TODO-COPIED: the proof of `padded_ordinary_window_self_trace` in `PaddedStrideEdge.lean`, with
-- the tangent `Shift q - ρ • Shift w` in place of `Shift q`.

open scoped Matrix BigOperators

namespace SkewRestorationBash

open Polynomial SkewGluing SkewRibbonPeriod.Response
open SkewCoframeRigidity.Coframe (CohField letterOf)

section Paths

variable {n : ℕ}
local notation "Top" => ((n + 1 : ℕ) : ℤ)
local notation "Idx₊" => Fin (n + 1 + 1)
local notation "Mat₊" => Matrix Idx₊ Idx₊ CohField

/-- The window of a matrix at the stride position `j * p` of width `d`, zero past the end. -/
noncomputable def padPath {N : ℕ} (Q : Matrix (Fin N) (Fin N) CohField) (p d : ℕ) (j : ℕ) :
    Matrix (Fin d) (Fin d) CohField :=
  if h : j * p + d ≤ N then Q.submatrix (strideWindow h) (strideWindow h) else 0

theorem padPath_of_le {N : ℕ} (Q : Matrix (Fin N) (Fin N) CohField) (p d j : ℕ)
    (h : j * p + d ≤ N) : padPath Q p d j = Q.submatrix (strideWindow h) (strideWindow h) := by
  unfold padPath
  rw [dif_pos h]

theorem window_cast {N a a' d : ℕ} (Q : Matrix (Fin N) (Fin N) CohField) (e : a = a')
    (h : a + d ≤ N) (h' : a' + d ≤ N) :
    Q.submatrix (strideWindow h) (strideWindow h) = Q.submatrix (strideWindow h') (strideWindow h') := by
  subst e
  rfl

/-- The moving multiplier of the first window is the Toeplitz matrix of the column of the whole at
the driver raw. -/
theorem marked_multiplier_window {w : ℕ} {N p : ℕ} (Q : Matrix (Fin N) (Fin N) CohField)
    (h : p + (w + 1) ≤ N) (q : Fin (w + 1)) (u : Fin N) (hu : u.val = p + q.val) :
    balancedMarkedMultiplier (w := w)
        ((Q.submatrix (strideWindow h) (strideWindow h)) *ᵥ Pi.single q 1) =
      Shields.toeplitzLower (fun k => columnCoefficients (Q *ᵥ Pi.single u 1) (p + k)) (w + 1) := by
  apply Matrix.ext
  intro i j
  unfold balancedMarkedMultiplier
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, Shields.toeplitzLower_apply]
  by_cases hji : (j : ℕ) ≤ i
  · rw [if_pos hji, if_pos hji]
    have hk : (i : ℕ) - j < w + 1 := lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    have hk' : p + ((i : ℕ) - j) < N := lt_of_lt_of_le (Nat.add_lt_add_left hk p) h
    rw [columnCoefficients, dif_pos hk, columnCoefficients, dif_pos hk']
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Pi.single_apply, mul_ite,
      mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have e1 : strideWindow h q = u := Fin.ext (by simp only [strideWindow]; omega)
    rw [e1]
    rfl
  · rw [if_neg hji, if_neg hji]


/-- **The adjacent edge of the four paths, in the form of the consumer.**  For the mate `H` with its
half-turn and the source `F` with its half-turn, the paths are the windows of the normalized
padded wholes at the stride positions `j * p`; the adjacent edges with the moving multiplier of the
first window agree between the pair and the source. -/
theorem live_site_hEdge {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hFTop : (cellProfile (ω.compose D)).2.xi 0 = Top)
    (hHTop : (cellProfile H).2.xi 0 = Top)
    (j : ℕ) (hj : j < span D) (q : Fin (ω.width + 1)) :
    let F := (cellProfile (ω.compose D)).2
    let G := (cellProfile H).2
    let P (Q : Mat₊) := padPath Q ω.period.toNat (ω.width + 1)
    let edge (Q : Mat₊) :=
      pathEdge (ordinaryStrideShift CohField (ω.width + 1) q.val)
        (balancedMarkedMultiplier (w := ω.width) (P Q 1 *ᵥ Pi.single q 1)) (P Q j) (P Q (j + 1))
    edge (paddedWholeCoframeCap G hHTop).normalized +
      edge (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized =
    edge (paddedWholeCoframeCap F hFTop).normalized +
      edge (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized := by
  intro F G P edge
  let p := ω.period.toNat
  let w := ω.width
  have hFc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  obtain ⟨hSpan, -, -⟩ := ordinary_ribbon_source_grid_cuts hω hp hD hI
  have htop : n + 1 = span D * p + w := by
    have h := (SkewRibbonPeriod.span_eq_xi_zero hFc).trans hFTop
    have h' : span (ω.compose D) = n + 1 := by exact_mod_cast h
    exact h'.symm.trans hSpan
  have hmul : (j + 1) * p ≤ span D * p := Nat.mul_le_mul_right p hj
  have hsm : (j + 1) * p = j * p + 1 * p := by ring
  have ha : j * p + (w + 1) ≤ n + 1 + 1 := by
    have : j * p ≤ (j + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ j)
    omega
  have hb : j * p + 1 * p + (w + 1) ≤ n + 1 + 1 := by omega
  have hqle : q.val < w + 1 := q.isLt
  have hu : p + q.val < n + 1 + 1 := by omega
  have key := padded_balanced_adjacent_of_ordinary_chart_stride hω hp hD hI hH hWhole hFTop hHTop
    j 1 le_rfl (by omega) ⟨p + q.val, hu⟩ q.val (by change p + q.val = 1 * p + q.val; omega) ha hb
  have h1 : 1 * p + (w + 1) ≤ n + 1 + 1 := by omega
  have hP1 : ∀ Q : Mat₊, balancedMarkedMultiplier (w := w) (P Q 1 *ᵥ Pi.single q 1) =
      Shields.toeplitzLower
        (fun k => columnCoefficients (Q *ᵥ Pi.single (⟨p + q.val, hu⟩ : Idx₊) 1) (1 * p + k))
        (w + 1) := by
    intro Q
    have e : P Q 1 = Q.submatrix (strideWindow (show p + (w + 1) ≤ n + 1 + 1 by omega))
        (strideWindow (show p + (w + 1) ≤ n + 1 + 1 by omega)) := by
      show padPath Q p (w + 1) 1 = _
      rw [padPath_of_le Q p (w + 1) 1 h1]
      exact window_cast Q (Nat.one_mul p) h1 _
    rw [e, marked_multiplier_window Q _ q ⟨p + q.val, hu⟩ rfl, Nat.one_mul]
  have hedge : ∀ Q : Mat₊, edge Q =
      pathEdge (ordinaryStrideShift CohField (w + 1) q.val)
        (Shields.toeplitzLower
          (fun k => columnCoefficients (Q *ᵥ Pi.single (⟨p + q.val, hu⟩ : Idx₊) 1) (1 * p + k))
          (w + 1))
        (Q.submatrix (strideWindow ha) (strideWindow ha))
        (Q.submatrix (strideWindow hb) (strideWindow hb)) := by
    intro Q
    show pathEdge _ (balancedMarkedMultiplier (w := w) (P Q 1 *ᵥ Pi.single q 1))
      (padPath Q p (w + 1) j) (padPath Q p (w + 1) (j + 1)) = _
    rw [hP1 Q, padPath_of_le Q p (w + 1) j ha,
      padPath_of_le Q p (w + 1) (j + 1) (by omega)]
    congr 1
    exact window_cast Q hsm _ _
  rw [hedge, hedge, hedge, hedge]
  exact key


set_option maxHeartbeats 800000 in
/-- **The same-index traces of the four paths, in the form of the consumer.**  At every stride
position `j ≤ span D`, the terminal padded window included, and the tangent
`T = Shift v - ρ • Shift w`, the paired self traces of the mate and its half-turn equal those of
the source and its half-turn. -/
theorem live_site_hSelf {ω : MarkedInner} {D H : Diagram}
    (hω : ω.IsLegal) (hp : 2 ≤ ω.period) (hD : IsConnectedSkew D)
    (hI : SkewRibbonPeriod.interior D = ∅) (hH : IsConnectedSkew H)
    (hWhole : cellSchur (ω.compose D) = cellSchur H)
    (hFTop : (cellProfile (ω.compose D)).2.xi 0 = Top)
    (hHTop : (cellProfile H).2.xi 0 = Top)
    (j : ℕ) (hj : j ≤ span D) (v : ℕ) (hv : v ≤ ω.width) (ρ : CohField) :
    let F := (cellProfile (ω.compose D)).2
    let G := (cellProfile H).2
    let T := ordinaryStrideShift CohField (ω.width + 1) v -
      ρ • ordinaryStrideShift CohField (ω.width + 1) ω.width
    tracePair T T (padPath (paddedWholeCoframeCap G hHTop).normalized ω.period.toNat (ω.width + 1) j)
        (padPath (paddedWholeCoframeCap G hHTop).normalized ω.period.toNat (ω.width + 1) j) +
      tracePair T T
        (padPath (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized ω.period.toNat (ω.width + 1) j)
        (padPath (paddedWholeCoframeCap G.rotate ((profile_rotate_top G).trans hHTop)).normalized ω.period.toNat (ω.width + 1) j) =
    tracePair T T (padPath (paddedWholeCoframeCap F hFTop).normalized ω.period.toNat (ω.width + 1) j)
        (padPath (paddedWholeCoframeCap F hFTop).normalized ω.period.toNat (ω.width + 1) j) +
      tracePair T T
        (padPath (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized ω.period.toNat (ω.width + 1) j)
        (padPath (paddedWholeCoframeCap F.rotate ((profile_rotate_top F).trans hFTop)).normalized ω.period.toNat (ω.width + 1) j) := by
  intro F G T
  let p := ω.period.toNat
  let w := ω.width
  have hFc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hD
  obtain ⟨hSpan, cF, cFr⟩ := ordinary_ribbon_source_grid_cuts hω hp hD hI
  have hpZ : (p : ℤ) = ω.period := hω.period_toNat_cast
  have hw : w < p := by
    have h := hω.2.2.1.2
    change (w : ℤ) < ω.period at h
    rw [← hpZ] at h
    exact_mod_cast h
  obtain ⟨cH, cHr⟩ := ordinary_ribbon_mate_grid_cuts hFc hH hWhole hSpan hw cF cFr
  have htop : n + 1 = span D * p + w := by
    have h := (SkewRibbonPeriod.span_eq_xi_zero hFc).trans hFTop
    have h' : span (ω.compose D) = n + 1 := by exact_mod_cast h
    exact h'.symm.trans hSpan
  have ha : j * p + (w + 1) ≤ n + 1 + 1 := by
    have : j * p ≤ span D * p := Nat.mul_le_mul_right p hj
    omega
  have hSchur : (cellProfile (ω.compose D)).2.schur = (cellProfile H).2.schur :=
    (cellSchur_of_isConnectedSkew hFc).symm.trans (hWhole.trans (cellSchur_of_isConnectedSkew hH))
  obtain ⟨⟨fl, fr'⟩, ⟨rl, rr⟩⟩ := padded_actual_grid_window_cuts hFc htop hj hFTop cF cFr
  obtain ⟨⟨hl, hr'⟩, ⟨hrl, hrr⟩⟩ := padded_actual_grid_window_cuts hH htop hj hHTop cH cHr
  have hs := padded_whole_normalized_pair (cellProfile (ω.compose D)).2 (cellProfile H).2 hFTop
    hHTop hSchur
  have hc : ∀ X ∈ ({paddedWholeCoframeCap (cellProfile H).2 hHTop,
      paddedWholeCoframeCap (cellProfile H).2.rotate
        ((profile_rotate_top (cellProfile H).2).trans hHTop),
      paddedWholeCoframeCap (cellProfile (ω.compose D)).2 hFTop,
      paddedWholeCoframeCap (cellProfile (ω.compose D)).2.rotate
        ((profile_rotate_top (cellProfile (ω.compose D)).2).trans hFTop)} :
        Set (PhysicalCoframeCap (n + 1))),
      ordinarySeatCut X.normalized (j * p) ∧ ordinarySeatCut X.normalized (j * p + (w + 1)) := by
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl
    · exact ⟨padded_whole_cut _ _ _ hl, padded_whole_cut _ _ _ hr'⟩
    · exact ⟨padded_whole_cut _ _ _ hrl, padded_whole_cut _ _ _ hrr⟩
    · exact ⟨padded_whole_cut _ _ _ fl, padded_whole_cut _ _ _ fr'⟩
    · exact ⟨padded_whole_cut _ _ _ rl, padded_whole_cut _ _ _ rr⟩
  have h := balanced_physical_window_self_trace (w := ω.width)
    (paddedWholeCoframeCap (cellProfile H).2 hHTop)
    (paddedWholeCoframeCap (cellProfile H).2.rotate
      ((profile_rotate_top (cellProfile H).2).trans hHTop))
    (paddedWholeCoframeCap (cellProfile (ω.compose D)).2 hFTop)
    (paddedWholeCoframeCap (cellProfile (ω.compose D)).2.rotate
      ((profile_rotate_top (cellProfile (ω.compose D)).2).trans hFTop)) hs ha hc v hv ρ
  have e : ∀ Q : Mat₊, padPath Q ω.period.toNat (ω.width + 1) j =
      Q.submatrix (strideWindow ha) (strideWindow ha) :=
    fun Q => padPath_of_le Q p (w + 1) j ha
  simp only [e]
  exact h

end Paths

end SkewRestorationBash
