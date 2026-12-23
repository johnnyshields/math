-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/CaseBArrayO.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/CaseBArrayO.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/CaseBArrayO.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.CaseBFiniteO
import SkewRibbonRecognition.Completion.LineDeckOrient
import SkewRibbonRecognition.Completion.LineDeckK

/-!
# The difference array of the opposite coarse pair and its unfurled weights

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:gradient` and `ph:all-J`, for the
opposite field: the coarse pair of the source `μ ∘ V` of a finer of case `(b)` is `(V†, V'†)`
(`caseB_coarse_rows`), so the difference array, the cutoff sums `K_a`, the unfurled weights `W_n` and
the current `J_a` are those of `(V†, V'†)`.  Source: `landingArray`, `LineTail.landingK`, `unfW`,
`orientationSum_der`, `unfJ_eq_sum`, `J_sum_eq` (`Completion/LineDeckOrient.lean`) and
`LineTail.genMap_allJ` (`Completion/LineDeckAllJ.lean`), with `(cellProfile L.V).2` read as
`oppP_caseB L`.  They take the argument `s` of `landingEv L s`, so the case-(b) uses pass the numerator
phase `t`.  The phase `v - t` is not used.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open PowerSeries SkewGluing Endpoints SkewCoframeRigidity.Coframe

/-- The first coarse profile of the opposite field. -/
noncomputable def oppP_caseB (L : LandingData) := (cellProfile (antitranspose L.V)).2

/-- The second coarse profile of the opposite field. -/
noncomputable def oppP_caseB' (L : LandingData) := (cellProfile (antitranspose L.V')).2

/-- The difference array of the opposite coarse pair at the returned coordinates. -/
noncomputable def landingArrayO (L : LandingData) (s : ℕ) (j k : ℕ) : CoordField (LandingCoords L) :=
  evalOne (landingEv L s) (absAdj (oppP_caseB L) (j : ℤ) (k : ℤ) - absAdj (oppP_caseB' L) (j : ℤ) (k : ℤ))

/-- **The cutoff sum `K_a = -∑_{j-k=1-a} ΔA(j,k)`** of the opposite difference array. -/
noncomputable def landingKO (L : LandingData) (s a : ℕ) : CoordField (LandingCoords L) :=
  -∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    (if (j : ℤ) - k = 1 - (a : ℤ) then landingArrayO L s j k else 0)

section ArrO

variable {L : LandingData}

/-- **The opposite difference array is outside constant.** -/
theorem partialField_landingArrayO (s : ℕ) (o : OutIn L) (j k : ℕ) :
    partialField (inCoord L o) (landingArrayO L s j k) = 0 :=
  partialField_evalOne s _ (inCoord_ne_landingEvCoord s o) _

/-- The unfurled weight `W_n = ∑_{j-k+a=n, k≥a} ΔA(j,k)`. -/
noncomputable def unfWO (L : LandingData) (s a n : ℕ) : CoordField (LandingCoords L) :=
  ∑ j ∈ Finset.Icc 1 L.M, ∑ k ∈ Finset.range L.M,
    if a ≤ k ∧ (j : ℤ) + a - k = (n : ℤ) then landingArrayO L s j k else 0

theorem unfWO_const (s a n : ℕ) (o : OutIn L) :
    partialField (inCoord L o) (unfWO L s a n) = 0 := by
  classical
  unfold unfWO
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  split_ifs
  · exact partialField_landingArrayO s o j k
  · exact map_zero _

/-- `W_1 = -K_a`. -/
theorem unfWO_one (s a : ℕ) : unfWO L s a 1 = -landingKO L s a := by
  unfold unfWO landingKO
  rw [neg_neg]
  refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => ?_
  have hj' := Finset.mem_Icc.mp hj
  by_cases h : (j : ℤ) - k = 1 - (a : ℤ)
  · rw [if_pos h, if_pos ⟨by omega, by push_cast; omega⟩]
  · rw [if_neg h, if_neg (fun h' => h (by push_cast at h'; omega))]

/-- The baseline form is a linear form in the record with outside-constant coefficients. -/
theorem orientationSum_derO (s : ℕ) (o : OutIn L) (T : ℕ → CoordField (LandingCoords L))
    (M τ : ℕ) :
    partialField (inCoord L o) (orientationSum (landingArrayO L s) (landingR L) T M τ false) =
      orientationSum (landingArrayO L s) (landingR L)
        (fun n => partialField (inCoord L o) (T n)) M τ false := by
  classical
  letI : Algebra ℚ (CoordField (LandingCoords L)) := OreLocalization.instAlgebra
  have h1 : ∀ x y : CoordField (LandingCoords L), partialField (inCoord L o) x = 0 →
      partialField (inCoord L o) (x * y) = x * partialField (inCoord L o) y := by
    intro x y hx
    rw [Derivation.leibniz, hx]; simp [smul_eq_mul]
  unfold orientationSum
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1 _ _ (partialField_landingArrayO s o j k), map_sum]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [h1 _ _ (partialField_landingR o ℓ)]
  congr 1
  split_ifs <;> simp

/-- **The unfurled current as a sum over the orders.** -/
theorem unfJ_eq_sumO (s a : ℕ) :
    unfJ (landingArrayO L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
      = -∑ n ∈ Finset.range (L.M + 1), unfWO L s a n *
          (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) (n : ℤ) := by
  have h := respPart_eq_sum (landingArrayO L s)
    (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0)
    (fun n hn => by simp; omega) L.M a
  have e : unfJ (landingArrayO L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
      = -respPart (landingArrayO L s)
          (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) L.M a := by
    unfold unfJ respPart
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    by_cases hak : a ≤ k
    · simp only [hak, if_true]
      have : (j : ℤ) - k + a - 1 = (j : ℤ) + a - k - 1 := by ring
      rw [this]
    · simp [hak]
  rw [e, h]
  rfl

/-- **The `J`-sum of the grouped equation is `J_a` of `ph:all-J`** at the returned coordinates:
`∑_{n ≥ 1} (-W_n) R_{n-1} = unfJ + K_a R_0`. -/
theorem J_sum_eqO (s a : ℕ) :
    ∑ n ∈ (Finset.range (L.M + 1)).filter (1 ≤ ·),
        (-unfWO L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s)
      = unfJ (landingArrayO L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
        + landingKO L s a * LineTail.landingR0 L s := by
  rw [unfJ_eq_sumO, Finset.sum_filter,
    sum_split_range (Finset.range (L.M + 1)) (fun n => if 1 ≤ n then
      (-unfWO L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s) else 0),
    sum_split_range (Finset.range (L.M + 1)) (fun n => unfWO L s a n *
      (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) (n : ℤ))]
  have hM : 1 ≤ L.M := by have := L.span_ge; unfold LandingData.M; omega
  have h1 : (1 : ℕ) ∈ Finset.range (L.M + 1) := Finset.mem_range.mpr (by omega)
  have h0 : (0 : ℕ) ∈ Finset.range (L.M + 1) := Finset.mem_range.mpr (by omega)
  rw [if_pos h1, if_pos h0, if_pos h1, if_pos h0]
  have e2 : ∑ n ∈ (Finset.range (L.M + 1)).filter (2 ≤ ·), (if 1 ≤ n then
      (-unfWO L s a n) * PowerSeries.coeff (n - 1) (clockSeries L s) else 0)
      = -∑ n ∈ (Finset.range (L.M + 1)).filter (2 ≤ ·), unfWO L s a n *
        (fun m : ℤ => if 1 ≤ m - 1 then landingR L (m - 1).toNat else 0) (n : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_filter, Finset.mem_range] at hn
    rw [if_pos (by omega), coeff_clockSeries_pos s (n - 1) (by omega) (by omega)]
    simp only
    rw [if_pos (by omega), neg_mul]
    congr 3; omega
  rw [e2, unfWO_one]
  simp [LineTail.landingR0, coeff_zero_clockSeries]

/-- **`J_a` of `ph:all-J` at the opposite coarse pair** is the unfurled current in the positive
letters plus the `D + a = 1` term `K_a R_0`. -/
theorem genMap_allJO (L : LandingData) (s a : ℕ) :
    LineTail.genMap L s (allJ (oppP_caseB L) (oppP_caseB' L) (a : ℤ)) =
      unfJ (landingArrayO L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0) L.M a
        + landingKO L s a * LineTail.landingR0 L s := by
  obtain ⟨-, -, hM0, hM0', -, -⟩ := oppPair_data L
  have hM : (oppP_caseB L).xi 0 = (L.M : ℤ) := hM0
  have hM' : (oppP_caseB' L).xi 0 = (L.M : ℤ) := hM0'
  unfold allJ
  rw [hM]
  rw [map_neg]
  simp only [map_sum, map_mul]
  have hD : ∀ j k : ℤ, LineTail.genMap L s (adjDiff (oppP_caseB L) (oppP_caseB' L) j k) =
      evalOne (landingEv L s) (absAdj (oppP_caseB L) j k - absAdj (oppP_caseB' L) j k) := fun j k => genMap_adjDiffZO L (oppP_caseB L) (oppP_caseB' L) s j k
  simp only [hD, LineTail.genMap_letterOf]
  have hLL : ∀ l, evalOne (landingEv L s) (coherentLetter l) = landingLetter L s l := fun l => rfl
  simp only [hLL]
  have hg0 : ∀ j : ℤ, evalOne (landingEv L s) (absAdj (oppP_caseB L) j (L.M : ℤ) - absAdj (oppP_caseB' L) j (L.M : ℤ)) = 0 := by
    intro j
    have e1 := LineTail.absAdj_top_col (oppP_caseB L) j
    have e2 := LineTail.absAdj_top_col (oppP_caseB' L) j
    rw [hM] at e1; rw [hM'] at e2
    rw [e1, e2]; simp
  rw [LineTail.sum_Icc_int (fun k : ℤ => ∑ j ∈ Finset.Icc (0 : ℤ) L.M,
      evalOne (landingEv L s) (absAdj (oppP_caseB L) j k - absAdj (oppP_caseB' L) j k) *
        landingLetter L s (j - k + a - 1)) a L.M (by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hg0, zero_mul])]
  have hj : ∀ k : ℤ, ∑ j ∈ Finset.Icc (0 : ℤ) L.M,
      evalOne (landingEv L s) (absAdj (oppP_caseB L) j k - absAdj (oppP_caseB' L) j k) *
        landingLetter L s (j - k + a - 1) =
      ∑ j ∈ Finset.Icc 1 L.M, evalOne (landingEv L s) (absAdj (oppP_caseB L) j k - absAdj (oppP_caseB' L) j k) *
        landingLetter L s (j - k + a - 1) := fun k => by
    rw [LineTail.sum_Icc_zero (fun j : ℤ => evalOne (landingEv L s) (absAdj (oppP_caseB L) j k - absAdj (oppP_caseB' L) j k) *
      landingLetter L s (j - k + a - 1)) L.M (by simp [LineTail.absAdj_zero_row])]
  simp only [hj]
  simp only [LineTail.landingLetter_split]
  have h := LineTail.allJ_core (landingArrayO L s) (fun l : ℤ => if 1 ≤ l then landingR L l.toNat else 0)
    (LineTail.landingR0 L s) L.M a
  unfold landingKO
  refine Eq.trans ?_ h
  refine congrArg Neg.neg (Finset.sum_congr rfl fun k _ => ?_)
  split_ifs
  · refine Finset.sum_congr rfl fun j _ => ?_
    rfl
  · rfl

end ArrO

end SkewRibbonRecognition.Comparison
