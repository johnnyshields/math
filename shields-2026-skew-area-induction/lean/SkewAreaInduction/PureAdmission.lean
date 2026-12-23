import SkewAreaInduction.PhysicalObservations
import SkewAreaInduction.JointInduction
import SkewCoframeRigidity.Unshifted.Components
import SkewCoframeRigidity.Coframe.CoequalData
import SkewCoframeRigidity.FixedCap.BlockId
import SkewCoframeRigidity.Stationary.ComponentRemainder
import SkewCoframeRigidity.Stationary.UnitCase.Scale
import SkewCoframeRigidity.UnitRestoration.StrictBlock.HeadField
import SkewCoframeRigidity.UnitRestoration.Bordered
import SkewRibbonPeriod.Aligned.FullImageRatio
import SkewRibbonPeriod.Aligned.CornerBridge
import CornerGluing.SchurAssociates
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-!
# Least-layer admission on the physical Jacobi–Trudi board

The top coefficient at a positive physical index no larger than the diagonal minimum is the
complete matching minor, including all untouched zero-index units. The minor is nonzero:
a selected row lies weakly below its selected column, so deleting the pair leaves a board
whose diagonal indices are still at least the selected index. This is the least-layer
calculation in `c85:own` used by `ce88:pure-admission`.
-/

namespace SkewAreaInduction

open SkewGluing MvPolynomial
open scoped BigOperators Classical

noncomputable section

/-- Replace just `h_d` by an indeterminate, keeping every other generator as its original value. -/
def markComplete (d : ℕ+) : Lambda →ₐ[ℚ] Polynomial Lambda :=
  aeval fun j => if j = d then Polynomial.X else Polynomial.C (X j)

/-- Columns with a physical occurrence of the indicated raw index. -/
def leastColumns {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+) : Finset (Fin k) :=
  Finset.univ.filter fun j => ∃ i, ξ i - ζ j = (d : ℤ)

/-- In a matching column retain just the indicator of its selected position. In every other
column retain all native Jacobi–Trudi entries, including units. -/
def leastLayerBoard {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+) : Matrix (Fin k) (Fin k) Lambda :=
  fun i j => if j ∈ leastColumns ξ ζ d then
    (if ξ i - ζ j = (d : ℤ) then 1 else 0) else hh (ξ i - ζ j)

private theorem markComplete_hh (d : ℕ+) (x : ℤ) :
    markComplete d (hh x) =
      Polynomial.monomial (if x = (d : ℤ) then 1 else 0)
        (if x = (d : ℤ) then 1 else hh x) := by
  by_cases hp : 0 < x
  · let j : ℕ+ := ⟨x.toNat, by omega⟩
    have hj : (j : ℤ) = x := Int.toNat_of_nonneg hp.le
    have hjd : j = d ↔ x = (d : ℤ) := by
      constructor
      · intro e
        rw [← hj, e]
      · intro e
        apply PNat.eq
        exact_mod_cast hj.trans e
    rw [← hj, hh_pnat]
    change (aeval _ (X j) : Polynomial Lambda) = _
    rw [aeval_X]
    by_cases he : j = d
    · subst d
      simp [Polynomial.monomial_one_one_eq_X]
    · have he' : (j : ℤ) ≠ (d : ℤ) := fun e => he (hjd.mpr (hj.symm.trans e))
      simp [he, he', Polynomial.monomial_zero_left]
  · have hne : x ≠ (d : ℤ) := by
      have hd : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
      omega
    by_cases hn : x < 0
    · simp [hh_of_neg hn, hne]
    · have hx : x = 0 := by omega
      have hd₀ : (0 : ℤ) ≠ (d : ℤ) := hx ▸ hne
      simp [hx, hd₀, Polynomial.monomial_zero_left]

private theorem prod_polynomial_monomials {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (f : ι → Lambda) :
    (∏ i ∈ s, Polynomial.monomial (e i) (f i)) =
      Polynomial.monomial (∑ i ∈ s, e i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, ih, Finset.sum_insert hi, Finset.prod_insert hi,
      Polynomial.monomial_mul_monomial]

private def hitColumns {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+) (σ : Equiv.Perm (Fin k)) :
    Finset (Fin k) :=
  Finset.univ.filter fun j => ξ (σ j) - ζ j = (d : ℤ)

private theorem hitColumns_subset {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+)
    (σ : Equiv.Perm (Fin k)) : hitColumns ξ ζ d σ ⊆ leastColumns ξ ζ d := by
  intro j hj
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ j, (Finset.mem_filter.mp hj).2⟩

private theorem markComplete_betaDet_coeff {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+) (m : ℕ) :
    (markComplete d (betaDet ξ ζ)).coeff m =
      ∑ σ : Equiv.Perm (Fin k), (Equiv.Perm.sign σ : ℤ) •
        (if (hitColumns ξ ζ d σ).card = m then
          ∏ j, if ξ (σ j) - ζ j = (d : ℤ) then 1 else hh (ξ (σ j) - ζ j)
        else 0) := by
  rw [betaDet_eq_sum, map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_zsmul, Polynomial.coeff_smul, map_prod]
  simp_rw [markComplete_hh]
  rw [prod_polynomial_monomials, Polynomial.coeff_monomial]
  rw [Finset.sum_boole]
  simp only [hitColumns, Nat.cast_id]
  congr 1

/-- There is no higher coefficient than the total number of matching columns. -/
theorem markComplete_betaDet_coeff_eq_zero {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+) {m : ℕ}
    (hm : (leastColumns ξ ζ d).card < m) : (markComplete d (betaDet ξ ζ)).coeff m = 0 := by
  rw [markComplete_betaDet_coeff]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hs := (Finset.card_le_card (hitColumns_subset ξ ζ d σ)).trans_lt hm
  simp [ne_of_lt hs]

/-- The coefficient at the total matching size is the signed determinant obtained by selecting
all the physical occurrences simultaneously. Its sign is already included in the determinant. -/
theorem markComplete_betaDet_top_coeff {k : ℕ} (ξ ζ : Fin k → ℤ) (d : ℕ+) :
    (markComplete d (betaDet ξ ζ)).coeff (leastColumns ξ ζ d).card =
      (leastLayerBoard ξ ζ d).det := by
  rw [markComplete_betaDet_coeff, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Units.smul_def]
  congr 1
  have hs := hitColumns_subset ξ ζ d σ
  by_cases he : (hitColumns ξ ζ d σ).card = (leastColumns ξ ζ d).card
  · rw [ite_eq_left he]
    have hset := Finset.eq_of_subset_of_card_le hs he.ge
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hhit : ξ (σ j) - ζ j = (d : ℤ)
    · have hj : j ∈ leastColumns ξ ζ d :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, σ j, hhit⟩
      simp [leastLayerBoard, hhit, hj]
    · have hj : j ∉ leastColumns ξ ζ d := by
        rw [← hset]
        intro h
        exact hhit (Finset.mem_filter.mp h).2
      simp [leastLayerBoard, hhit, hj]
  · rw [ite_eq_right he]
    have hreverse : ¬ leastColumns ξ ζ d ⊆ hitColumns ξ ζ d σ :=
      fun h => he (congrArg Finset.card (Finset.Subset.antisymm hs h))
    have hex : ∃ j ∈ leastColumns ξ ζ d, j ∉ hitColumns ξ ζ d σ := by
      by_contra! hn
      exact hreverse hn
    obtain ⟨j, hj, hj'⟩ := hex
    have hhit : ξ (σ j) - ζ j ≠ (d : ℤ) :=
      fun h => hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [leastLayerBoard, hj, hhit])).symm

private theorem succAbove_le_of_pivot_le {k : ℕ} {i j : Fin (k + 1)} (hji : j ≤ i) (a : Fin k) :
    i.succAbove a ≤ j.succAbove a := by
  by_cases h : a.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]
    by_cases h' : a.castSucc < j
    · rw [Fin.succAbove_of_castSucc_lt _ _ h']
    · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h')]
      exact Fin.le_def.mpr (Nat.le_succ _)
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),
      Fin.succAbove_of_le_castSucc _ _ (hji.trans (le_of_not_gt h))]

/-- Removing a matching pair cannot cancel the top layer. The proof never contracts an
unselected unit, and does not require a gap condition beyond the diagonal lower bound. -/
theorem leastLayerBoard_det_ne_zero {k : ℕ} {ξ ζ : Fin k → ℤ} (d : ℕ+)
    (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hdiag : ∀ i, (d : ℤ) ≤ ξ i - ζ i) :
    (leastLayerBoard ξ ζ d).det ≠ 0 := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let A := leastLayerBoard ξ ζ d
    change A.det ≠ 0
    by_cases h : (leastColumns ξ ζ d).Nonempty
    · obtain ⟨j, hj⟩ := h
      obtain ⟨i, hij⟩ := (Finset.mem_filter.mp hj).2
      have hji : j ≤ i := by
        by_contra! hlt
        have := hζ hlt
        have := hdiag i
        omega
      have hrow : ∀ u, ξ u - ζ j = (d : ℤ) → u = i := by
        intro u hu
        apply hξ.injective
        omega
      have hcol : ∀ v, ξ i - ζ v = (d : ℤ) → v = j := by
        intro v hv
        apply hζ.injective
        omega
      have hminor : A.submatrix i.succAbove j.succAbove =
          leastLayerBoard (ξ ∘ i.succAbove) (ζ ∘ j.succAbove) d := by
        apply Matrix.ext
        intro u v
        have hmem : j.succAbove v ∈ leastColumns ξ ζ d ↔
            v ∈ leastColumns (ξ ∘ i.succAbove) (ζ ∘ j.succAbove) d := by
          simp only [leastColumns, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
          constructor
          · rintro ⟨w, hw⟩
            have hwi : w ≠ i := by
              rintro rfl
              exact Fin.succAbove_ne j v (hcol _ hw)
            obtain ⟨u', rfl⟩ := Fin.exists_succAbove_eq hwi
            exact ⟨u', hw⟩
          · rintro ⟨u', hu'⟩
            exact ⟨i.succAbove u', hu'⟩
        change (if j.succAbove v ∈ leastColumns ξ ζ d then
          (if ξ (i.succAbove u) - ζ (j.succAbove v) = (d : ℤ) then 1 else 0)
          else hh (ξ (i.succAbove u) - ζ (j.succAbove v))) = _
        unfold leastLayerBoard
        by_cases hv : j.succAbove v ∈ leastColumns ξ ζ d
        · simp only [hv, hmem.mp hv, ite_true, Function.comp_apply]
        · have hv' := hmem.not.mp hv
          simp only [hv, hv', ite_false, Function.comp_apply]
      have hminor₀ : (A.submatrix i.succAbove j.succAbove).det ≠ 0 := by
        rw [hminor]
        refine ih (hξ.comp_strictMono (Fin.strictMono_succAbove i))
          (hζ.comp_strictMono (Fin.strictMono_succAbove j)) fun u => ?_
        have hle := hξ.antitone (succAbove_le_of_pivot_le hji u)
        have hdu := hdiag (j.succAbove u)
        change (d : ℤ) ≤ ξ (i.succAbove u) - ζ (j.succAbove u)
        omega
      rw [Matrix.det_succ_column A j, Finset.sum_eq_single i]
      · have hi : A i j = 1 := by simp [A, leastLayerBoard, hj, hij]
        rw [hi, mul_one]
        exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hminor₀
      · intro u _ hu
        have hh : ξ u - ζ j ≠ (d : ℤ) := fun h => hu (hrow _ h)
        simp [A, leastLayerBoard, hj, hh]
      · simp
    · have hA : A = Matrix.of (fun i j => hh (ξ i - ζ j)) := by
        apply Matrix.ext
        intro i j
        have hj : j ∉ leastColumns ξ ζ d := fun e => h ⟨j, e⟩
        simp [A, leastLayerBoard, hj]
      rw [hA]
      change betaDet ξ ζ ≠ 0
      intro hz
      have hd : (0 : ℤ) < (d : ℤ) := by exact_mod_cast d.pos
      have hle (i : Fin (k + 1)) : ζ i ≤ ξ i := by have := hdiag i; omega
      have hcoef := (betaDet_extremal hξ hζ hle).1
      rw [hz] at hcoef
      simp at hcoef

/-- Exact degree in a physical generator at or below the diagonal minimum. This applies to
mixed boards as well as pure boards, including indices absent from the board. -/
theorem markComplete_betaDet_natDegree {k : ℕ} {ξ ζ : Fin k → ℤ} (d : ℕ+)
    (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hdiag : ∀ i, (d : ℤ) ≤ ξ i - ζ i) :
    (markComplete d (betaDet ξ ζ)).natDegree = (leastColumns ξ ζ d).card := by
  apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
  · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
      (fun _ hm => markComplete_betaDet_coeff_eq_zero ξ ζ d hm)
  · rw [markComplete_betaDet_top_coeff]
    exact leastLayerBoard_det_ne_zero d hξ hζ hdiag

/-- The physical count of rows of length `d`, expressed on the profile board. -/
def minimumRowSites {n : ℕ} (P : Profile n) (d : ℕ+) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => rawIndex P i i = (d : ℤ)

private theorem minimumRowSites_card {n : ℕ} (P : Profile n) (d : ℕ+) :
    (minimumRowSites P d).card = P.rowMultiset.count (d : ℕ) := by
  rw [← Profile.betaMon_apply_rows, betaMon]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, hExp_apply, Finset.sum_boole, Nat.cast_id]
  congr 1
  ext i
  simp [minimumRowSites, rawIndex, P.xi_sub_zeta]

private theorem minimumRowSites_subset_leastColumns {n : ℕ} (P : Profile n) (d : ℕ+) :
    minimumRowSites P d ⊆ leastColumns P.xi P.zeta d := by
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, (Finset.mem_filter.mp hi).2⟩

/-- For a pure board the complete matching columns are precisely its minimum rows, with each
row counted once. -/
theorem leastColumns_eq_minimumRowSites {n : ℕ} {P : Profile n} {d : ℕ+}
    (hpure : ∀ i j, rawIndex P i j = (d : ℤ) → i = j) :
    leastColumns P.xi P.zeta d = minimumRowSites P d := by
  apply Finset.Subset.antisymm _ (minimumRowSites_subset_leastColumns P d)
  intro j hj
  obtain ⟨i, hij⟩ := (Finset.mem_filter.mp hj).2
  have he := hpure i j hij
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ hij⟩

private theorem minDiagonalIndex_eq_of_schur_eq {m n : ℕ} {P : Profile m} {Q : Profile n}
    (hs : P.schur = Q.schur) : minDiagonalIndex P = minDiagonalIndex Q := by
  have key {m n : ℕ} {P : Profile m} {Q : Profile n}
      (hr : P.rowMultiset = Q.rowMultiset) : minDiagonalIndex Q ≤ minDiagonalIndex P := by
    obtain ⟨i, hi⟩ := (min_diagonal_index_spec P).1
    have hm : P.r i ∈ Q.rowMultiset := hr ▸ Profile.mem_rowMultiset.mpr ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := Profile.mem_rowMultiset.mp hm
    rw [← hi]
    calc
      minDiagonalIndex Q ≤ rawIndex Q j j := (min_diagonal_index_spec Q).2 j
      _ = rawIndex P i i := by
        rw [rawIndex, rawIndex, Q.xi_sub_zeta, P.xi_sub_zeta, hj]
  have hr := (Profile.rows_eq_of_schur_eq hs).2
  exact le_antisymm (key hr.symm) (key hr)

private theorem markComplete_schur_natDegree {n : ℕ} (P : Profile n) (d : ℕ+)
    (hd : (d : ℤ) ≤ minDiagonalIndex P) :
    (markComplete d P.schur).natDegree = (leastColumns P.xi P.zeta d).card := by
  rw [Profile.schur_eq_betaDet]
  exact markComplete_betaDet_natDegree d P.xi_strictAnti P.zeta_strictAnti
    (fun i => hd.trans ((min_diagonal_index_spec P).2 i))

/-- At an actual pure source, the mate has the same least positive index, the same number of
minimum rows, and no strict least occurrence. The entire top coefficients agree in the original
physical alphabet. No lower package or restriction on internal units is used. -/
theorem pure_mate_least_layer {F H : Diagram} (hF : OwnerPureDiagonal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) :
    let P := (cellProfile F).2
    let Q := (cellProfile H).2
    ∃ d : ℕ+, minPositiveRawIndex P = (d : ℤ) ∧ minPositiveRawIndex Q = (d : ℤ) ∧
      OwnerPureDiagonal H ∧ (minimumRowSites P d).card = (minimumRowSites Q d).card ∧
      (leastLayerBoard P.xi P.zeta d).det = (leastLayerBoard Q.xi Q.zeta d).det := by
  dsimp only
  let P := (cellProfile F).2
  let Q := (cellProfile H).2
  obtain ⟨hFc, hFmin, hFpure⟩ := hF
  have hs' : P.schur = Q.schur :=
    (cellSchur_of_isConnectedSkew hFc).symm.trans (hs.trans (cellSchur_of_isConnectedSkew hH))
  have hpos := (min_positive_raw_index_spec P).1
  let d : ℕ+ := ⟨(minPositiveRawIndex P).toNat, by omega⟩
  have hd : (d : ℤ) = minPositiveRawIndex P := Int.toNat_of_nonneg hpos.le
  have hPdiag : (d : ℤ) = minDiagonalIndex P := hd.trans hFmin
  have hQdiag : (d : ℤ) = minDiagonalIndex Q := hPdiag.trans (minDiagonalIndex_eq_of_schur_eq hs')
  have hcounts (e : ℕ+) (he : (e : ℤ) ≤ (d : ℤ)) :
      (leastColumns P.xi P.zeta e).card = (leastColumns Q.xi Q.zeta e).card := by
    rw [← markComplete_schur_natDegree P e (he.trans_eq hPdiag),
      ← markComplete_schur_natDegree Q e (he.trans_eq hQdiag), hs']
  have hQbound (i j : Fin ((cellProfile H).1 + 1)) (hij : 0 < rawIndex Q i j) :
      (d : ℤ) ≤ rawIndex Q i j := by
    by_contra! hlt
    let e : ℕ+ := ⟨(rawIndex Q i j).toNat, by omega⟩
    have he : (e : ℤ) = rawIndex Q i j := Int.toNat_of_nonneg hij.le
    have hlt' : (e : ℤ) < (d : ℤ) := he.trans_lt hlt
    have hn : (leastColumns P.xi P.zeta e) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro v hv
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp hv).2
      have hh : (0 : ℤ) < (e : ℤ) := by exact_mod_cast e.pos
      have huraw : rawIndex P u v = (e : ℤ) := hu
      have hbd := (min_positive_raw_index_spec P).2.2 u v (by rw [huraw]; exact hh)
      rw [huraw, ← hd] at hbd
      exact (not_le_of_gt hlt') hbd
    have hj : j ∈ leastColumns Q.xi Q.zeta e :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, he.symm⟩
    have hh := hcounts e hlt'.le
    rw [hn, Finset.card_empty] at hh
    exact (Nat.ne_of_gt (Finset.card_pos.mpr ⟨j, hj⟩)) hh.symm
  obtain ⟨u, v, hu⟩ := (min_positive_raw_index_spec Q).2.1
  have hq := (min_positive_raw_index_spec Q).1
  have hQmin : minPositiveRawIndex Q = (d : ℤ) := by
    have hle := hQbound u v (by rw [hu]; exact hq)
    have hge := min_positive_raw_index_le_min_diagonal_index Q
    omega
  have heP : leastColumns P.xi P.zeta d = minimumRowSites P d :=
    leastColumns_eq_minimumRowSites (fun i j hij => hFpure i j (hij.trans hd))
  have ha : (minimumRowSites P d).card = (minimumRowSites Q d).card := by
    rw [minimumRowSites_card, minimumRowSites_card, (Profile.rows_eq_of_schur_eq hs').2]
  have hm := hcounts d le_rfl
  rw [heP, ha] at hm
  have heQ := Finset.eq_of_subset_of_card_le (minimumRowSites_subset_leastColumns Q d) hm.ge
  have hQpure (i j : Fin ((cellProfile H).1 + 1)) (hij : rawIndex Q i j = minPositiveRawIndex Q) :
      i = j := by
    have hj : j ∈ leastColumns Q.xi Q.zeta d :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hij.trans hQmin⟩
    rw [← heQ] at hj
    have hj' : rawIndex Q j j = (d : ℤ) := (Finset.mem_filter.mp hj).2
    apply Q.xi_strictAnti.injective
    unfold rawIndex at hij hj'
    omega
  refine ⟨d, hd.symm, hQmin, ⟨hH, hQmin.trans hQdiag, hQpure⟩, ha, ?_⟩
  rw [← markComplete_betaDet_top_coeff, ← markComplete_betaDet_top_coeff, ← Profile.schur_eq_betaDet,
    ← Profile.schur_eq_betaDet, hs', heP, ← heQ, ha]

/-- A minimum row touches each adjacent row in exactly one column. -/
theorem zero_gap_next_to_minimum_row {n : ℕ} (P : Profile n) {d : ℤ}
    (hd : ∀ i j, 0 < rawIndex P i j → d ≤ rawIndex P i j) (j : Fin n)
    (hrow : rawIndex P j.castSucc j.castSucc = d ∨ rawIndex P j.succ j.succ = d) :
    P.g j = 0 := by
  by_contra hn
  have hraw : rawIndex P j.succ j.castSucc = (P.g j : ℤ) := P.xi_succ_sub_zeta_castSucc j
  have hle := hd j.succ j.castSucc (by rw [hraw]; omega)
  rw [hraw] at hle
  rcases hrow with h | h
  · rw [rawIndex, P.xi_sub_zeta] at h
    have := P.g_lt_castSucc j
    omega
  · rw [rawIndex, P.xi_sub_zeta] at h
    have := P.g_lt_succ j
    omega

private def rowSegmentIndex {n : ℕ} (a m : ℕ) (h : a + m ≤ n) (i : Fin (m + 1)) :
    Fin (n + 1) :=
  ⟨a + i.val, by have := i.isLt; omega⟩

private theorem rowSegmentIndex_strictMono {n a m : ℕ} (h : a + m ≤ n) :
    StrictMono (rowSegmentIndex a m h) := by
  intro i j hij
  exact Fin.lt_def.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hij) _)

private def rowSegmentBeta {n : ℕ} (P : Profile n) (a m : ℕ) (h : a + m ≤ n) :
    Profile.BetaPair m where
  xi i := P.xi (rowSegmentIndex a m h i) - P.zeta (rowSegmentIndex a m h (Fin.last m))
  zeta i := P.zeta (rowSegmentIndex a m h i) - P.zeta (rowSegmentIndex a m h (Fin.last m))
  xi_strictAnti := by
    intro i j hij
    have := P.xi_strictAnti (rowSegmentIndex_strictMono h hij)
    dsimp only
    omega
  zeta_strictAnti := by
    intro i j hij
    have := P.zeta_strictAnti (rowSegmentIndex_strictMono h hij)
    dsimp only
    omega
  zeta_last := sub_self _
  zeta_le_xi_succ := by
    intro j
    let k : Fin n := ⟨a + j.val, by have := j.isLt; omega⟩
    exact sub_le_sub_right (P.zeta_le_xi_succ k) _
  xi_last_pos := raw_index_diagonal_pos P _

/-- The normalized profile of a contiguous nonempty row slice. All its raw entries are those
of the parent submatrix, without any contraction of the slice. -/
def rowSegmentProfile {n : ℕ} (P : Profile n) (a m : ℕ) (h : a + m ≤ n) : Profile m :=
  Profile.ofBetaPair (rowSegmentBeta P a m h)

private theorem rowSegmentProfile_xi {n : ℕ} (P : Profile n) (a m : ℕ) (h : a + m ≤ n)
    (i : Fin (m + 1)) :
    (rowSegmentProfile P a m h).xi i =
      P.xi (rowSegmentIndex a m h i) - P.zeta (rowSegmentIndex a m h (Fin.last m)) :=
  congrArg (fun b : Profile.BetaPair m => b.xi i)
    (Profile.equivBetaPair.right_inv (rowSegmentBeta P a m h))

private theorem rowSegmentProfile_zeta {n : ℕ} (P : Profile n) (a m : ℕ) (h : a + m ≤ n)
    (i : Fin (m + 1)) :
    (rowSegmentProfile P a m h).zeta i =
      P.zeta (rowSegmentIndex a m h i) - P.zeta (rowSegmentIndex a m h (Fin.last m)) :=
  congrArg (fun b : Profile.BetaPair m => b.zeta i)
    (Profile.equivBetaPair.right_inv (rowSegmentBeta P a m h))

theorem rawIndex_rowSegmentProfile {n : ℕ} (P : Profile n) (a m : ℕ) (h : a + m ≤ n)
    (i j : Fin (m + 1)) :
    rawIndex (rowSegmentProfile P a m h) i j =
      rawIndex P (rowSegmentIndex a m h i) (rowSegmentIndex a m h j) := by
  rw [rawIndex, rawIndex, rowSegmentProfile_xi, rowSegmentProfile_zeta]
  ring

/-- The literal slice of `m+1` rows beginning at row `a` of the given original. -/
def actualRowSegment (F : Diagram) (a m : ℕ) : Diagram :=
  F.filter fun x => topRow F + (a : ℤ) ≤ x.1 ∧ x.1 ≤ topRow F + ((a + m : ℕ) : ℤ)

/-- The normalized slice realizes exactly the embedded rows, with the native translation. -/
theorem actualRowSegment_eq_translate {F : Diagram} (hF : IsConnectedSkew F)
    (a m : ℕ) (h : a + m ≤ (cellProfile F).1) :
    ∃ v, actualRowSegment F a m = translate v (rowSegmentProfile (cellProfile F).2 a m h).cells := by
  let P := (cellProfile F).2
  let Q := rowSegmentProfile P a m h
  let b := P.zeta (rowSegmentIndex a m h (Fin.last m))
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  have htop : topRow F = v.1 := (congrArg topRow hv).trans (topRow_translate_cells P v)
  refine ⟨v + ((a : ℤ), (a : ℤ) + b), ?_⟩
  ext x
  obtain ⟨r, c⟩ := x
  have hl : (r, c) ∈ F ↔ ∃ i : Fin ((cellProfile F).1 + 1),
      (i : ℤ) = r - v.1 ∧ P.zeta i + i ≤ c - v.2 ∧ c - v.2 < P.xi i + i := by
    have hm : (r, c) ∈ F ↔ (r, c) ∈ translate v P.cells := by rw [← hv]
    rw [hm, mem_translate]
    exact Profile.mem_cells
  have hr : (r, c) ∈ translate (v + ((a : ℤ), (a : ℤ) + b)) Q.cells ↔
      ∃ j : Fin (m + 1), (j : ℤ) = r - (v.1 + (a : ℤ)) ∧
        Q.zeta j + j ≤ c - (v.2 + ((a : ℤ) + b)) ∧
        c - (v.2 + ((a : ℤ) + b)) < Q.xi j + j := by
    rw [mem_translate]
    exact Profile.mem_cells
  change (r, c) ∈ actualRowSegment F a m ↔ (r, c) ∈ translate (v + ((a : ℤ), (a : ℤ) + b)) Q.cells
  rw [actualRowSegment, Finset.mem_filter, htop, hl, hr]
  simp only
  constructor
  · rintro ⟨⟨i, hi, hlo, hhi⟩, hrowlo, hrowhi⟩
    let j : Fin (m + 1) := ⟨i.val - a, by omega⟩
    have hj : rowSegmentIndex a m h j = i := Fin.ext (by dsimp [rowSegmentIndex, j]; omega)
    refine ⟨j, ?_, ?_, ?_⟩
    · dsimp [j]; omega
    · rw [show Q.zeta j = P.zeta i - b by rw [rowSegmentProfile_zeta, hj]]
      dsimp [j]
      omega
    · rw [show Q.xi j = P.xi i - b by rw [rowSegmentProfile_xi, hj]]
      dsimp [j]
      omega
  · rintro ⟨j, hj, hlo, hhi⟩
    let i := rowSegmentIndex a m h j
    have hxi : Q.xi j = P.xi i - b := rowSegmentProfile_xi P a m h j
    have hzi : Q.zeta j = P.zeta i - b := rowSegmentProfile_zeta P a m h j
    rw [hzi] at hlo
    rw [hxi] at hhi
    have hi : i.val = a + j.val := rfl
    have := j.isLt
    exact ⟨⟨i, by omega, by omega, by omega⟩, by omega, by omega⟩

theorem actualRowSegment_connected {F : Diagram} (hF : IsConnectedSkew F)
    (a m : ℕ) (h : a + m ≤ (cellProfile F).1) :
    IsConnectedSkew (actualRowSegment F a m) := by
  obtain ⟨v, hv⟩ := actualRowSegment_eq_translate hF a m h
  rw [hv]
  exact isConnectedSkew_translate _ (rowSegmentProfile (cellProfile F).2 a m h).isConnectedSkew_cells

theorem cellSchur_actualRowSegment {F : Diagram} (hF : IsConnectedSkew F)
    (a m : ℕ) (h : a + m ≤ (cellProfile F).1) :
    cellSchur (actualRowSegment F a m) = (rowSegmentProfile (cellProfile F).2 a m h).schur := by
  obtain ⟨v, hv⟩ := actualRowSegment_eq_translate hF a m h
  rw [hv, cellSchur_translate, cellSchur_cells]

private def minimaBefore {n : ℕ} (P : Profile n) (d : ℕ+) (i : Fin (n + 1)) : ℕ :=
  ((minimumRowSites P d).filter fun j => j < i).card

private theorem minimaBefore_mono {n : ℕ} (P : Profile n) (d : ℕ+) :
    Monotone (minimaBefore P d) := by
  intro i j hij
  apply Finset.card_le_card
  intro a ha
  obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨hm, hlt.trans_le hij⟩

private theorem minimaBefore_lt {n : ℕ} {P : Profile n} {d : ℕ+} {i j : Fin (n + 1)}
    (hi : i ∈ minimumRowSites P d) (hij : i < j) :
    minimaBefore P d i < minimaBefore P d j := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro a ha
    obtain ⟨hm, hlt⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm, hlt.trans hij⟩
  · intro h
    have hm : i ∈ (minimumRowSites P d).filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
    rw [← h] at hm
    exact (lt_irrefl i) (Finset.mem_filter.mp hm).2

/-- The physical row block: each minimum row is isolated, and a thicker run has one label. -/
def runLabel {n : ℕ} (P : Profile n) (d : ℕ+) (i : Fin (n + 1)) : ℕ :=
  2 * minimaBefore P d i + if i ∈ minimumRowSites P d then 1 else 0

private theorem runLabel_thin_iff {n : ℕ} {P : Profile n} {d : ℕ+} {i j : Fin (n + 1)}
    (hij : runLabel P d i = runLabel P d j) :
    i ∈ minimumRowSites P d ↔ j ∈ minimumRowSites P d := by
  by_cases hi : i ∈ minimumRowSites P d <;> by_cases hj : j ∈ minimumRowSites P d <;>
    simp [runLabel, hi, hj] at hij ⊢ <;> omega

/-- A block containing a minimum row is a singleton. -/
theorem runLabel_thin_inj {n : ℕ} {P : Profile n} {d : ℕ+} {i j : Fin (n + 1)}
    (hi : i ∈ minimumRowSites P d) (hij : runLabel P d i = runLabel P d j) : i = j := by
  have hj := (runLabel_thin_iff hij).mp hi
  simp only [runLabel, hi, hj, ite_true] at hij
  rcases lt_trichotomy i j with h | h | h
  · have := minimaBefore_lt hi h
    omega
  · exact h
  · have := minimaBefore_lt hj h
    omega

/-- Two thicker rows are in the same maximal run exactly when no minimum row separates them. -/
theorem runLabel_eq_iff_no_minimum_between {n : ℕ} {P : Profile n} {d : ℕ+}
    {i j : Fin (n + 1)} (hi : i ∉ minimumRowSites P d) (hj : j ∉ minimumRowSites P d)
    (hij : i ≤ j) :
    runLabel P d i = runLabel P d j ↔
      ¬ ∃ k ∈ minimumRowSites P d, i < k ∧ k < j := by
  simp only [runLabel, hi, hj, ite_false, add_zero]
  constructor
  · rintro h ⟨k, hk, hik, hkj⟩
    have h₁ := minimaBefore_mono P d hik.le
    have h₂ := minimaBefore_lt hk hkj
    omega
  · intro hn
    have he : (minimumRowSites P d).filter (· < i) =
        (minimumRowSites P d).filter (· < j) := by
      ext k
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨hk, hki⟩ => ⟨hk, hki.trans_le hij⟩, fun ⟨hk, hkj⟩ => ⟨hk, ?_⟩⟩
      by_contra! h
      have hne : i ≠ k := fun e => hi (e.symm ▸ hk)
      exact hn ⟨k, hk, lt_of_le_of_ne h hne, hkj⟩
    exact congrArg (fun s : Finset (Fin (n + 1)) => 2 * s.card) he

/-- The physical blocks are ordered from the first row to the last. -/
theorem runLabel_mono {n : ℕ} (P : Profile n) (d : ℕ+) : Monotone (runLabel P d) := by
  intro i j hij
  have hm := minimaBefore_mono P d hij
  by_cases hi : i ∈ minimumRowSites P d <;> by_cases hj : j ∈ minimumRowSites P d
  · simp only [runLabel, hi, hj, ite_true]
    omega
  · have hlt : i < j := lt_of_le_of_ne hij (fun e => hj (e ▸ hi))
    have h := minimaBefore_lt hi hlt
    simp only [runLabel, hi, hj, ite_true, ite_false]
    omega
  · simp only [runLabel, hi, hj, ite_true, ite_false]
    omega
  · simp only [runLabel, hi, hj, ite_false]
    omega

/-- Unequal blocks on two adjacent rows force the physical subdiagonal entry to be the unit. -/
theorem rawIndex_adjacent_eq_zero_of_runLabel_ne {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j) (j : Fin n)
    (hne : runLabel P d j.castSucc ≠ runLabel P d j.succ) :
    rawIndex P j.succ j.castSucc = 0 := by
  have hz : P.g j = 0 := by
    apply zero_gap_next_to_minimum_row P hmin
    by_cases h₁ : j.castSucc ∈ minimumRowSites P d
    · exact Or.inl (Finset.mem_filter.mp h₁).2
    by_cases h₂ : j.succ ∈ minimumRowSites P d
    · exact Or.inr (Finset.mem_filter.mp h₂).2
    exfalso
    apply hne ((runLabel_eq_iff_no_minimum_between h₁ h₂ (Fin.castSucc_le_succ j)).mpr ?_)
    rintro ⟨k, _, h₁', h₂'⟩
    have ha := Fin.lt_def.mp h₁'
    have hb := Fin.lt_def.mp h₂'
    change j.val < k.val at ha
    change k.val < j.val + 1 at hb
    omega
  change P.xi j.succ - P.zeta j.castSucc = 0
  rw [P.xi_succ_sub_zeta_castSucc, hz]
  rfl

/-- A raw below the diagonal between different physical blocks is nonpositive. The only
possible unit there is a nearest-neighbor unit seam; no other crossing entry is retained. -/
theorem rawIndex_of_runLabel_lt {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j)
    {i j : Fin (n + 1)} (h : runLabel P d j < runLabel P d i) :
    rawIndex P i j ≤ 0 ∧ (rawIndex P i j = 0 → i.val = j.val + 1) := by
  have hji : j < i := lt_of_not_ge (fun hle => (not_le_of_gt h) (runLabel_mono P d hle))
  have hex : ∃ k ∈ minimumRowSites P d, j ≤ k ∧ k ≤ i := by
    by_cases hj : j ∈ minimumRowSites P d
    · exact ⟨j, hj, le_rfl, hji.le⟩
    by_cases hi : i ∈ minimumRowSites P d
    · exact ⟨i, hi, hji.le, le_rfl⟩
    by_contra hn
    apply (ne_of_lt h) ((runLabel_eq_iff_no_minimum_between hj hi hji.le).mpr ?_)
    rintro ⟨k, hk, hjk, hki⟩
    exact hn ⟨k, hk, hjk.le, hki.le⟩
  obtain ⟨k, hk, hjk, hki⟩ := hex
  have hdiag : rawIndex P k k = (d : ℤ) := (Finset.mem_filter.mp hk).2
  have hji' := Fin.lt_def.mp hji
  rcases hki.lt_or_eq with hki | hki
  · let a : Fin n := ⟨k.val, by have := Fin.lt_def.mp hki; have := i.isLt; omega⟩
    have ha : a.castSucc = k := rfl
    have hgap := zero_gap_next_to_minimum_row P hmin a (Or.inl (ha.symm ▸ hdiag))
    have hseam := P.xi_succ_sub_zeta_castSucc a
    rw [hgap, ha] at hseam
    have hai : a.succ ≤ i := by
      apply Fin.le_def.mpr
      change k.val + 1 ≤ i.val
      exact Nat.succ_le_of_lt (Fin.lt_def.mp hki)
    have hx := P.xi_strictAnti.antitone hai
    have hz := P.zeta_strictAnti.antitone hjk
    unfold rawIndex
    refine ⟨by omega, fun he => ?_⟩
    have hxi : P.xi i = P.xi a.succ := by omega
    have hzj : P.zeta j = P.zeta k := by omega
    have e₁ := congrArg Fin.val (P.xi_strictAnti.injective hxi)
    have e₂ := congrArg Fin.val (P.zeta_strictAnti.injective hzj)
    change i.val = k.val + 1 at e₁
    omega
  · have hdiag' : rawIndex P i i = (d : ℤ) := hki ▸ hdiag
    let a : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have ha : a.succ = i := Fin.ext (by dsimp [a]; omega)
    have hgap := zero_gap_next_to_minimum_row P hmin a (Or.inr (ha.symm ▸ hdiag'))
    have hseam := P.xi_succ_sub_zeta_castSucc a
    rw [hgap, ha] at hseam
    have hja : j ≤ a.castSucc := by
      apply Fin.le_def.mpr
      change j.val ≤ i.val - 1
      omega
    have hz := P.zeta_strictAnti.antitone hja
    unfold rawIndex
    refine ⟨by omega, fun he => ?_⟩
    have hzeq : P.zeta j = P.zeta a.castSucc := by omega
    have e := congrArg Fin.val (P.zeta_strictAnti.injective hzeq)
    change j.val = i.val - 1 at e
    omega

/-- Labels of precisely the maximal nonempty consecutive runs of thicker rows. The labels
remember their positions within this diagram, not a placement of a mate's inventory. -/
def thickerRunLabels {n : ℕ} (P : Profile n) (d : ℕ+) : Finset ℕ :=
  (Finset.univ \ minimumRowSites P d).image (runLabel P d)

/-- The original row indices in a given block. -/
def runFiber {n : ℕ} (P : Profile n) (d : ℕ+) (l : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun i => runLabel P d i = l

theorem mem_runFiber {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ} {i : Fin (n + 1)} :
    i ∈ runFiber P d l ↔ runLabel P d i = l := by simp [runFiber]

private theorem runFiber_nonempty {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : (runFiber P d l).Nonempty := by
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hl
  exact ⟨i, mem_runFiber.mpr hi⟩

/-- No row in a thicker run is a minimum row. -/
theorem runFiber_thick {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) {i : Fin (n + 1)} (hi : i ∈ runFiber P d l) :
    i ∉ minimumRowSites P d := by
  obtain ⟨j, hj, hjl⟩ := Finset.mem_image.mp hl
  exact fun h => (Finset.mem_sdiff.mp hj).2
    ((runLabel_thin_iff ((mem_runFiber.mp hi).trans hjl.symm)).mp h)

private theorem runFiber_between {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) {i j k : Fin (n + 1)} (hi : i ∈ runFiber P d l)
    (hk : k ∈ runFiber P d l) (hij : i ≤ j) (hjk : j ≤ k) : j ∈ runFiber P d l := by
  have h' := (mem_runFiber.mp hi).trans (mem_runFiber.mp hk).symm
  have hti := runFiber_thick hl hi
  have htk := runFiber_thick hl hk
  simp only [runLabel, hti, htk, ite_false, add_zero] at h'
  have hm := minimaBefore_mono P d hij
  have hn := minimaBefore_mono P d hjk
  have htj : j ∉ minimumRowSites P d := by
    intro hj
    have hjk' := lt_of_le_of_ne hjk (fun e => htk (e ▸ hj))
    have := minimaBefore_lt hj hjk'
    omega
  apply mem_runFiber.mpr
  rw [← mem_runFiber.mp hi]
  simp only [runLabel, hti, htj, ite_false, add_zero]
  omega

private def firstRunRow {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : Fin (n + 1) :=
  (runFiber P d l).min' (runFiber_nonempty hl)

private def lastRunRow {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : Fin (n + 1) :=
  (runFiber P d l).max' (runFiber_nonempty hl)

private theorem firstRunRow_mem {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : firstRunRow hl ∈ runFiber P d l :=
  Finset.min'_mem _ _

private theorem lastRunRow_mem {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : lastRunRow hl ∈ runFiber P d l :=
  Finset.max'_mem _ _

private theorem mem_runFiber_iff_interval {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) (i : Fin (n + 1)) :
    i ∈ runFiber P d l ↔ firstRunRow hl ≤ i ∧ i ≤ lastRunRow hl := by
  constructor
  · intro hi
    exact ⟨Finset.min'_le _ _ hi, Finset.le_max' _ _ hi⟩
  · rintro ⟨hlo, hhi⟩
    exact runFiber_between hl (firstRunRow_mem hl) (lastRunRow_mem hl) hlo hhi

/-- One less than the number of rows in the actual thicker run. -/
def runRowsPred {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : ℕ :=
  (lastRunRow hl).val - (firstRunRow hl).val

private theorem runRowsPred_bound {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) : (firstRunRow hl).val + runRowsPred hl ≤ n := by
  have hle := ((mem_runFiber_iff_interval hl _).mp (lastRunRow_mem hl)).1
  have hlt := (lastRunRow hl).isLt
  have hle' := Fin.le_def.mp hle
  unfold runRowsPred
  omega

/-- Consecutive normalized indices enumerate exactly the actual rows of a thicker run. -/
def runIndexEquiv {n : ℕ} {P : Profile n} {d : ℕ+} {l : ℕ}
    (hl : l ∈ thickerRunLabels P d) :
    Fin (runRowsPred hl + 1) ≃ {i : Fin (n + 1) // runLabel P d i = l} where
  toFun j := ⟨rowSegmentIndex _ _ (runRowsPred_bound hl) j, by
    apply mem_runFiber.mp
    apply (mem_runFiber_iff_interval hl _).mpr
    have hle := Fin.le_def.mp ((mem_runFiber_iff_interval hl _).mp (lastRunRow_mem hl)).1
    have hj := j.isLt
    constructor <;> apply Fin.le_def.mpr <;> simp only [rowSegmentIndex, runRowsPred] at * <;> omega⟩
  invFun j := ⟨j.val.val - (firstRunRow hl).val, by
    have hhi := ((mem_runFiber_iff_interval hl _).mp (mem_runFiber.mpr j.property)).2
    have hp := Fin.le_def.mp hhi
    unfold runRowsPred
    omega⟩
  left_inv j := by
    apply Fin.ext
    simp [rowSegmentIndex]
  right_inv j := by
    apply Subtype.ext
    apply Fin.ext
    have hle := ((mem_runFiber_iff_interval hl _).mp (mem_runFiber.mpr j.property)).1
    have hp := Fin.le_def.mp hle
    simp only [rowSegmentIndex]
    omega

/-- A thicker run is the actual positioned slice of the original, not a contracted minor. -/
def actualThickerRun (F : Diagram) (d : ℕ+)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) : Diagram :=
  actualRowSegment F (firstRunRow l.property).val (runRowsPred l.property)

theorem actualThickerRun_connected {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) :
    IsConnectedSkew (actualThickerRun F d l) :=
  actualRowSegment_connected hF _ _ (runRowsPred_bound l.property)

/-- The complete normalized profile of the actual run, with the translation and entrywise
identification with the original square block. No least-site deletion is performed here. -/
theorem actualThickerRun_normalized {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) :
    ∃ Q : Profile (runRowsPred l.property),
      (∃ v, actualThickerRun F d l = translate v Q.cells) ∧
      ∀ i j, rawIndex Q i j = rawIndex (cellProfile F).2
        (runIndexEquiv l.property i).val (runIndexEquiv l.property j).val := by
  refine ⟨rowSegmentProfile (cellProfile F).2 _ _ (runRowsPred_bound l.property), ?_, ?_⟩
  · exact actualRowSegment_eq_translate hF _ _ (runRowsPred_bound l.property)
  · exact rawIndex_rowSegmentProfile _ _ _ (runRowsPred_bound l.property)

/-- The positioned run contains precisely the cells in its native row block. -/
theorem mem_actualThickerRun_of_row {F : Diagram} (d : ℕ+)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) {x : ℤ × ℤ}
    {i : Fin ((cellProfile F).1 + 1)} (hrow : x.1 = topRow F + (i : ℤ)) :
    x ∈ actualThickerRun F d l ↔ x ∈ F ∧ runLabel (cellProfile F).2 d i = l.val := by
  simp only [actualThickerRun, actualRowSegment, Finset.mem_filter, hrow]
  rw [← mem_runFiber, mem_runFiber_iff_interval l.property]
  have hle := Fin.le_def.mp ((mem_runFiber_iff_interval l.property _).mp
    (lastRunRow_mem l.property)).1
  have hsum : (firstRunRow l.property).val + runRowsPred l.property = (lastRunRow l.property).val :=
    Nat.add_sub_of_le hle
  have hsumZ : ((firstRunRow l.property).val : ℤ) + (runRowsPred l.property : ℤ) =
      ((lastRunRow l.property).val : ℤ) := by exact_mod_cast hsum
  simp only [Fin.le_def, Nat.cast_add, hsumZ]
  constructor <;> rintro ⟨hx, hlo, hhi⟩ <;> exact ⟨hx, by omega, by omega⟩

/-- A thicker run is strictly smaller than the original when at least one minimum row exists. -/
theorem actualThickerRun_card_lt {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (hmin : (minimumRowSites (cellProfile F).2 d).Nonempty)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) :
    (actualThickerRun F d l).card < F.card := by
  obtain ⟨i, hi⟩ := hmin
  let P := (cellProfile F).2
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  let x := v + ((i : ℤ), P.zeta i + (i : ℤ))
  have hxP : ((i : ℤ), P.zeta i + (i : ℤ)) ∈ P.cells := by
    apply (Profile.mem_cells_fin P i _).mpr
    have h := raw_index_diagonal_pos P i
    unfold rawIndex at h
    exact ⟨le_rfl, by omega⟩
  have hxF : x ∈ F := by
    rw [hv, mem_translate]
    simpa only [x, add_sub_cancel_left] using hxP
  have htop : topRow F = v.1 := (congrArg topRow hv).trans (topRow_translate_cells P v)
  have hrow : x.1 = topRow F + (i : ℤ) := (congrArg (· + (i : ℤ)) htop).symm
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun h => ?_⟩
  have hx := (mem_actualThickerRun_of_row d l hrow).mp (h.symm ▸ hxF)
  exact runFiber_thick l.property (mem_runFiber.mpr hx.2) hi

private def pureLayerBoard {n : ℕ} (P : Profile n) (d : ℕ+) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  fun i j => if i ∈ minimumRowSites P d then (if i = j then 1 else 0)
    else leastLayerBoard P.xi P.zeta d i j

private theorem pureLayerBoard_det {n : ℕ} (P : Profile n) (d : ℕ+)
    (hpure : ∀ i j, rawIndex P i j = (d : ℤ) → i = j) :
    (pureLayerBoard P d).det = (leastLayerBoard P.xi P.zeta d).det := by
  have he := leastColumns_eq_minimumRowSites hpure
  rw [Matrix.det_apply, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  by_cases hf : ∀ i ∈ minimumRowSites P d, σ i = i
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ minimumRowSites P d
    · rw [hf j hj]
      have hraw : P.xi j - P.zeta j = (d : ℤ) := (Finset.mem_filter.mp hj).2
      simp [pureLayerBoard, leastLayerBoard, he, hj, hraw]
    · have hs : σ j ∉ minimumRowSites P d := by
        intro hs
        have h := σ.injective (hf (σ j) hs)
        exact hj (h ▸ hs)
      simp [pureLayerBoard, hs]
  · push Not at hf
    obtain ⟨j, hj, hj'⟩ := hf
    have hraw : P.xi (σ j) - P.zeta j ≠ (d : ℤ) := fun h => hj' (hpure _ _ h)
    rw [Finset.prod_eq_zero (f := fun i => pureLayerBoard P d (σ i) i)
      (Finset.mem_univ j) (show pureLayerBoard P d (σ j) j = 0 by
      by_cases h : σ j ∈ minimumRowSites P d
      · simp [pureLayerBoard, h, hj']
      · simp [pureLayerBoard, h, leastLayerBoard, he, hj, hraw]),
      Finset.prod_eq_zero (f := fun i => leastLayerBoard P.xi P.zeta d (σ i) i)
        (Finset.mem_univ j) (show leastLayerBoard P.xi P.zeta d (σ j) j = 0 by
        simp [leastLayerBoard, he, hj, hraw])]

private theorem pureLayerBoard_blockTriangular {n : ℕ} (P : Profile n) (d : ℕ+)
    (hmin : ∀ i j, 0 < rawIndex P i j → (d : ℤ) ≤ rawIndex P i j)
    (hpure : ∀ i j, rawIndex P i j = (d : ℤ) → i = j) :
    (pureLayerBoard P d).BlockTriangular (runLabel P d) := by
  intro i j hij
  have hne : i ≠ j := fun h => (ne_of_lt hij) (h ▸ rfl)
  have he := leastColumns_eq_minimumRowSites hpure
  by_cases hi : i ∈ minimumRowSites P d
  · simp [pureLayerBoard, hi, hne]
  by_cases hj : j ∈ minimumRowSites P d
  · have hraw : P.xi i - P.zeta j ≠ (d : ℤ) := fun h => hne (hpure i j h)
    simp [pureLayerBoard, hi, leastLayerBoard, he, hj, hraw]
  have hlt : minimaBefore P d j < minimaBefore P d i := by
    simp only [runLabel, hi, hj, ite_false, add_zero] at hij
    omega
  have hji : j < i := by
    by_contra! h
    exact (not_le_of_gt hlt) (minimaBefore_mono P d h)
  have hex : ∃ k ∈ minimumRowSites P d, j < k ∧ k < i := by
    by_contra hn
    exact (ne_of_lt hij) ((runLabel_eq_iff_no_minimum_between hj hi hji.le).mpr hn)
  obtain ⟨k, hk, hjk, hki⟩ := hex
  let u : Fin n := ⟨k.val, by have := Fin.lt_def.mp hki; have := i.isLt; omega⟩
  have hu : u.castSucc = k := rfl
  have hgap := zero_gap_next_to_minimum_row P hmin u
    (Or.inl (hu.symm ▸ (Finset.mem_filter.mp hk).2))
  have hx := P.xi_succ_sub_zeta_castSucc u
  have hx' := P.xi_strictAnti.antitone (show u.succ ≤ i by
    apply Fin.le_def.mpr
    have := Fin.lt_def.mp hki
    change k.val + 1 ≤ i.val
    omega)
  have hz := P.zeta_strictAnti hjk
  rw [hgap, hu] at hx
  have hneg : P.xi i - P.zeta j < 0 := by omega
  simp [pureLayerBoard, hi, leastLayerBoard, he, hj, hh_of_neg hneg]

set_option maxHeartbeats 800000 in
private theorem pureLayerBoard_thick_det {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (hpure : ∀ i j, rawIndex (cellProfile F).2 i j = (d : ℤ) → i = j)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) :
    ((pureLayerBoard (cellProfile F).2 d).toSquareBlock (runLabel (cellProfile F).2 d) l.val).det =
      cellSchur (actualThickerRun F d l) := by
  obtain ⟨Q, ⟨v, hv⟩, hraw⟩ := actualThickerRun_normalized hF d l
  rw [hv, cellSchur_translate, cellSchur_cells, Profile.schur,
    ← Matrix.det_submatrix_equiv_self (runIndexEquiv l.property)]
  let P := (cellProfile F).2
  have he := leastColumns_eq_minimumRowSites hpure
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  let x := (runIndexEquiv l.property i).val
  let y := (runIndexEquiv l.property j).val
  have hx : x ∉ minimumRowSites P d :=
    runFiber_thick l.property (mem_runFiber.mpr (runIndexEquiv l.property i).property)
  have hy : y ∉ minimumRowSites P d :=
    runFiber_thick l.property (mem_runFiber.mpr (runIndexEquiv l.property j).property)
  change pureLayerBoard P d x y = hh (rawIndex Q i j)
  rw [hraw i j]
  change pureLayerBoard P d x y = hh (rawIndex P x y)
  have he' : leastColumns P.xi P.zeta d = minimumRowSites P d := he
  simp only [pureLayerBoard, leastLayerBoard, he', hx, hy, ite_false, rawIndex]

private theorem pureLayerBoard_thin_det {n : ℕ} (P : Profile n) (d : ℕ+) {i : Fin (n + 1)}
    (hi : i ∈ minimumRowSites P d) :
    ((pureLayerBoard P d).toSquareBlock (runLabel P d) (runLabel P d i)).det = 1 := by
  let : Unique {j : Fin (n + 1) // runLabel P d j = runLabel P d i} :=
    ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext (runLabel_thin_inj hi j.property.symm).symm⟩
  rw [Matrix.det_unique]
  change pureLayerBoard P d i i = 1
  simp [pureLayerBoard, hi]

/-- Complete own wholes indexed by actual runs. Mapping a multiset of occurrences, rather than
taking an image of functions, preserves repeated Schur classes. -/
def thickerRunWholes (F : Diagram) (d : ℕ+) : Multiset Lambda :=
  (thickerRunLabels (cellProfile F).2 d).attach.val.map fun l => cellSchur (actualThickerRun F d l)

/-- The pure top layer factors into the actual uncontracted run wholes. All entries internal
to a thicker run, including every native unit, are kept. -/
theorem pure_least_layer_eq_run_product {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (hmin : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (hpure : ∀ i j, rawIndex (cellProfile F).2 i j = (d : ℤ) → i = j) :
    (leastLayerBoard (cellProfile F).2.xi (cellProfile F).2.zeta d).det =
      (thickerRunWholes F d).prod := by
  let P := (cellProfile F).2
  let A := pureLayerBoard P d
  have hbound (i j : Fin ((cellProfile F).1 + 1)) (hij : 0 < rawIndex P i j) :
      (d : ℤ) ≤ rawIndex P i j :=
    hmin ▸ (min_positive_raw_index_spec P).2.2 i j hij
  rw [← pureLayerBoard_det P d hpure, (pureLayerBoard_blockTriangular P d hbound hpure).det]
  have hsub : thickerRunLabels P d ⊆ Finset.univ.image (runLabel P d) := by
    intro l hl
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hl
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
  have hone (l : ℕ) (hl : l ∈ Finset.univ.image (runLabel P d))
      (hnot : l ∉ thickerRunLabels P d) : (A.toSquareBlock (runLabel P d) l).det = 1 := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hl
    have hi : i ∈ minimumRowSites P d := by
      by_contra hi
      exact hnot (Finset.mem_image.mpr ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    exact pureLayerBoard_thin_det P d hi
  rw [← Finset.prod_subset hsub hone, ← Finset.prod_attach (thickerRunLabels P d)]
  change (∏ l ∈ (thickerRunLabels P d).attach, (A.toSquareBlock (runLabel P d) l.val).det) =
    ∏ l ∈ (thickerRunLabels P d).attach, cellSchur (actualThickerRun F d l)
  exact Finset.prod_congr rfl fun l _ => pureLayerBoard_thick_det hF d hpure l

private theorem thickerRunWholes_realized {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    {f : Lambda} (hf : f ∈ thickerRunWholes F d) :
    ∃ X : Diagram, IsConnectedSkew X ∧ cellSchur X = f := by
  obtain ⟨l, _, rfl⟩ := Multiset.mem_map.mp hf
  exact ⟨_, actualThickerRun_connected hF d l, rfl⟩

private theorem actual_run_schur_eq_of_associated {X Y : Diagram} (hX : IsConnectedSkew X)
    (hY : IsConnectedSkew Y) (h : Associated (cellSchur X) (cellSchur Y)) :
    cellSchur X = cellSchur Y := by
  rw [SkewRibbonPeriod.cellSchur_eq_corner hX, SkewRibbonPeriod.cellSchur_eq_corner hY] at h ⊢
  exact CornerGluing.cellSchur_eq_of_associated hX.1 hY.1 h

/-- An actual run of a pure diagram has no positive raw at or below the parent minimum. -/
theorem actualThickerRun_strict_clean {F : Diagram} (hF : OwnerPureDiagonal F) (d : ℕ+)
    (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) :
    let Q := (cellProfile (actualThickerRun F d l)).2
    ∀ i j, 0 < rawIndex Q i j → (d : ℤ) < rawIndex Q i j := by
  let P := (cellProfile F).2
  obtain ⟨Q, ⟨v, hv⟩, hraw⟩ := actualThickerRun_normalized hF.1 d l
  rw [cellProfile_of_eq_translate hv]
  change ∀ i j, 0 < rawIndex Q i j → (d : ℤ) < rawIndex Q i j
  intro i j hij
  rw [hraw i j] at hij ⊢
  let u := (runIndexEquiv l.property i).val
  let w := (runIndexEquiv l.property j).val
  have hle := (min_positive_raw_index_spec P).2.2 u w hij
  rw [hd] at hle
  apply lt_of_le_of_ne hle
  intro h
  have huw := hF.2.2 u w (h.symm.trans hd.symm)
  have hu : u ∉ minimumRowSites P d :=
    runFiber_thick l.property (mem_runFiber.mpr (runIndexEquiv l.property i).property)
  have hdiag : rawIndex P u u = (d : ℤ) := by simpa only [← huw] using h.symm
  exact hu (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiag⟩)

/-- Pure minimum-row admission with arbitrary internal units (`ce88:pure-admission`).
The mate is pure at the same least index, has the same minimum-row and thicker-run counts,
and has exactly the same own-whole multiset of actual uncontracted runs. -/
theorem pure_mate_run_inventory {F H : Diagram} (hF : OwnerPureDiagonal F)
    (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H) (d : ℕ+)
    (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ)) :
    OwnerPureDiagonal H ∧ minPositiveRawIndex (cellProfile H).2 = (d : ℤ) ∧
      (minimumRowSites (cellProfile F).2 d).card = (minimumRowSites (cellProfile H).2 d).card ∧
      (thickerRunLabels (cellProfile F).2 d).card = (thickerRunLabels (cellProfile H).2 d).card ∧
      thickerRunWholes F d = thickerRunWholes H d := by
  obtain ⟨e, h₁, h₂, hHpure, ha, hdet⟩ := pure_mate_least_layer hF hH hs
  have hed : e = d := by
    apply PNat.eq
    exact_mod_cast h₁.symm.trans hd
  subst e
  have hpF (i j) (hij : rawIndex (cellProfile F).2 i j = (d : ℤ)) :=
    hF.2.2 i j (hij.trans hd.symm)
  have hpH (i j) (hij : rawIndex (cellProfile H).2 i j = (d : ℤ)) :=
    hHpure.2.2 i j (hij.trans h₂.symm)
  have hprod : (thickerRunWholes F d).prod = (thickerRunWholes H d).prod :=
    (pure_least_layer_eq_run_product hF.1 d hd hpF).symm.trans
      (hdet.trans (pure_least_layer_eq_run_product hH d h₂ hpH))
  have hp {G : Diagram} (hG : IsConnectedSkew G) :
      ∀ f ∈ thickerRunWholes G d, Prime f := by
    intro f hf
    obtain ⟨X, hX, rfl⟩ := thickerRunWholes_realized hG d hf
    exact (SkewRibbonPeriod.irreducible_cellSchur_connected hX).prime
  have hass : Associated (thickerRunWholes F d).prod (thickerRunWholes H d).prod := by
    rw [hprod]
  have hr := prime_factors_unique (hp hF.1) (hp hH) hass
  have hwhole : thickerRunWholes F d = thickerRunWholes H d := Multiset.rel_eq.mp (hr.mono
    fun x hx y hy hass => by
      obtain ⟨X, hX, rfl⟩ := thickerRunWholes_realized hF.1 d hx
      obtain ⟨Y, hY, rfl⟩ := thickerRunWholes_realized hH d hy
      exact actual_run_schur_eq_of_associated hX hY hass)
  have hcard := congrArg Multiset.card hwhole
  simp only [thickerRunWholes, Multiset.card_map] at hcard
  change (thickerRunLabels (cellProfile F).2 d).attach.card =
    (thickerRunLabels (cellProfile H).2 d).attach.card at hcard
  rw [Finset.card_attach, Finset.card_attach] at hcard
  exact ⟨hHpure, h₂, ha, hcard, hwhole⟩

private theorem runLabel_single {n : ℕ} {P : Profile n} {d : ℕ+} {i : Fin (n + 1)}
    (h : minimumRowSites P d = {i}) (j : Fin (n + 1)) :
    runLabel P d j = if j < i then 0 else if j = i then 1 else 2 := by
  rcases lt_trichotomy j i with hji | rfl | hij
  · simp [runLabel, minimaBefore, h, hji, hji.le, ne_of_lt hji, Finset.filter_singleton]
  · simp [runLabel, minimaBefore, h]
  · simp [runLabel, minimaBefore, h, hij, hij.le, ne_of_gt hij, Finset.filter_singleton]

private theorem two_thickerRunLabels {n : ℕ} {P : Profile n} {d : ℕ+} {i : Fin (n + 1)}
    (h : minimumRowSites P d = {i}) (hk : (thickerRunLabels P d).card = 2) :
    thickerRunLabels P d = {0, 2} := by
  apply Finset.eq_of_subset_of_card_le _ (by rw [hk]; decide)
  intro l hl
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hl
  have hne : j ≠ i := by
    have hh := (Finset.mem_sdiff.mp hj).2
    rw [h, Finset.mem_singleton] at hh
    exact hh
  rw [runLabel_single h]
  by_cases hji : j < i <;> simp [hji, hne]

private theorem actual_row_index {F : Diagram} (hF : IsConnectedSkew F) {x : ℤ × ℤ}
    (hx : x ∈ F) : ∃ i : Fin ((cellProfile F).1 + 1), x.1 = topRow F + (i : ℤ) := by
  obtain ⟨v, hv⟩ := hF.exists_translate_cells
  have htop : topRow F = v.1 := (congrArg topRow hv).trans (topRow_translate_cells _ _)
  rw [hv, mem_translate] at hx
  obtain ⟨i, hi, _⟩ := Profile.mem_cells.mp (show
    ((x - v).1, (x - v).2) ∈ (cellProfile F).2.cells from hx)
  exact ⟨i, by rw [htop]; simp only [Prod.fst_sub] at hi; omega⟩

private theorem actualThickerRun_eq_filter {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+)
    (l : {l // l ∈ thickerRunLabels (cellProfile F).2 d}) (p : ℤ → Prop)
    [DecidablePred (fun x : ℤ × ℤ => p x.1)]
    (hlabel : ∀ i : Fin ((cellProfile F).1 + 1),
      runLabel (cellProfile F).2 d i = l.val ↔ p (topRow F + (i : ℤ))) :
    actualThickerRun F d l = F.filter fun x => p x.1 := by
  ext x
  by_cases hx : x ∈ F
  · obtain ⟨i, hi⟩ := actual_row_index hF hx
    simp only [actualThickerRun, actualRowSegment, Finset.mem_filter, hx, true_and, hi]
    rw [← hlabel i, ← mem_runFiber, mem_runFiber_iff_interval l.property]
    have hle := Fin.le_def.mp ((mem_runFiber_iff_interval l.property _).mp
      (lastRunRow_mem l.property)).1
    simp only [Fin.le_def, runRowsPred]
    omega
  · simp [actualThickerRun, actualRowSegment, hx]

/-- One side of a bare repeated-own-class entrance. The three diagrams are literal row subsets
of `F`; the two seams of the actual diagram are not replaced by disjoint Schur products. -/
structure BareMinimumSide (F : Diagram) (d : ℕ+) (f : Lambda) where
  row : ℤ
  left : Diagram
  middle : Diagram
  right : Diagram
  left_position : left = F.filter fun x => x.1 < row
  middle_position : middle = F.filter fun x => x.1 = row
  right_position : right = F.filter fun x => row < x.1
  word_eq : F = (left ∪ middle) ∪ right
  middle_conn : IsConnectedSkew middle
  middle_area : middle.card = (d : ℕ)
  upper_seam : rowOverlap F (row - 1) = 1
  lower_seam : rowOverlap F row = 1
  left_conn : IsConnectedSkew left
  right_conn : IsConnectedSkew right
  left_whole : cellSchur left = f
  right_whole : cellSchur right = f
  left_clean : ∀ i j, 0 < rawIndex (cellProfile left).2 i j →
    (d : ℤ) < rawIndex (cellProfile left).2 i j
  right_clean : ∀ i j, 0 < rawIndex (cellProfile right).2 i j →
    (d : ℤ) < rawIndex (cellProfile right).2 i j
  area : F.card = left.card + right.card + (d : ℕ)

set_option maxHeartbeats 800000 in
private theorem exists_bare_minimum_side {F : Diagram} {f : Lambda} (d : ℕ+)
    (hF : OwnerPureDiagonal F) (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (ha : (minimumRowSites (cellProfile F).2 d).card = 1)
    (hk : (thickerRunLabels (cellProfile F).2 d).card = 2)
    (hrep : thickerRunWholes F d = f ::ₘ f ::ₘ 0) : Nonempty (BareMinimumSide F d f) := by
  let P := (cellProfile F).2
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp ha
  have hls := two_thickerRunLabels hi hk
  let ul : {l // l ∈ thickerRunLabels P d} := ⟨0, by rw [hls]; simp⟩
  let ur : {l // l ∈ thickerRunLabels P d} := ⟨2, by rw [hls]; simp⟩
  let a := actualThickerRun F d ul
  let b := actualThickerRun F d ur
  let z := actualRowSegment F i.val 0
  let row := topRow F + (i : ℤ)
  have ha' : a = F.filter (fun x => x.1 < row) := by
    change actualThickerRun F d ul = F.filter (fun x => x.1 < row)
    refine (actualThickerRun_eq_filter hF.1 d ul (· < row) ?_).trans ?_
    · intro j
      change runLabel P d j = 0 ↔ topRow F + (j : ℤ) < topRow F + (i : ℤ)
      rw [runLabel_single hi]
      by_cases h : j < i
      · simp [h]
      · by_cases he : j = i <;> simp [h, he]
    · ext x
      simp only [Finset.mem_filter]
  have hb' : b = F.filter (fun x => row < x.1) := by
    change actualThickerRun F d ur = F.filter (fun x => row < x.1)
    refine (actualThickerRun_eq_filter hF.1 d ur (row < ·) ?_).trans ?_
    · intro j
      change runLabel P d j = 2 ↔ topRow F + (i : ℤ) < topRow F + (j : ℤ)
      rw [runLabel_single hi]
      rcases lt_trichotomy j i with h | rfl | h
      · have h' := Fin.lt_def.mp h
        simp [h]
        omega
      · simp
      · have h' := Fin.lt_def.mp h
        simp [not_lt_of_gt h, ne_of_gt h]
        omega
    · ext x
      simp only [Finset.mem_filter]
  have hz' : z = F.filter (fun x => x.1 = row) := by
    ext x
    simp only [z, actualRowSegment, Finset.mem_filter, row, Nat.add_zero]
    constructor
    · rintro ⟨hx, hle, hge⟩
      exact ⟨hx, le_antisymm hge hle⟩
    · rintro ⟨hx, he⟩
      exact ⟨hx, he.ge, he.le⟩
  have hword : F = (a ∪ z) ∪ b := by
    rw [ha', hb', hz']
    ext x
    by_cases hx : x ∈ F
    · simp only [Finset.mem_union, Finset.mem_filter, hx, true_and, true_iff]
      omega
    · simp [hx]
  have hzbound : i.val + 0 ≤ (cellProfile F).1 := by have := i.isLt; omega
  have hzconn : IsConnectedSkew z := actualRowSegment_connected hF.1 _ _ hzbound
  have him : i ∈ minimumRowSites P d := by rw [hi]; exact Finset.mem_singleton_self i
  have hdiag : rawIndex P i i = (d : ℤ) := (Finset.mem_filter.mp him).2
  have hbound (j k : Fin ((cellProfile F).1 + 1)) (hjk : 0 < rawIndex P j k) :
      (d : ℤ) ≤ rawIndex P j k :=
    hd ▸ (min_positive_raw_index_spec P).2.2 j k hjk
  have hi_pos : 0 < i.val := by
    obtain ⟨x, hx⟩ := (actualThickerRun_connected hF.1 d ul).2.1
    change x ∈ a at hx
    rw [ha'] at hx
    obtain ⟨hxF, hxlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, hj⟩ := actual_row_index hF.1 hxF
    dsimp only [row] at hxlt
    omega
  have hi_lt : i.val < (cellProfile F).1 := by
    obtain ⟨x, hx⟩ := (actualThickerRun_connected hF.1 d ur).2.1
    change x ∈ b at hx
    rw [hb'] at hx
    obtain ⟨hxF, hxlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨j, hj⟩ := actual_row_index hF.1 hxF
    dsimp only [row] at hxlt
    have := j.isLt
    omega
  let j₁ : Fin ((cellProfile F).1) := ⟨i.val - 1, by omega⟩
  let j₂ : Fin ((cellProfile F).1) := ⟨i.val, hi_lt⟩
  have hj₁ : j₁.succ = i := Fin.ext (by dsimp [j₁]; omega)
  have hj₂ : j₂.castSucc = i := rfl
  have hg₁ := zero_gap_next_to_minimum_row P hbound j₁ (Or.inr (hj₁.symm ▸ hdiag))
  have hg₂ := zero_gap_next_to_minimum_row P hbound j₂ (Or.inl (hj₂.symm ▸ hdiag))
  have hseam₁ : rowOverlap F (row - 1) = 1 := by
    have hh := (cellProfile_spec hF.1).2.2 j₁
    rw [hg₁, zero_add] at hh
    have hrow : topRow F + (j₁.val : ℤ) = row - 1 := by dsimp [j₁, row]; omega
    rw [hrow] at hh
    exact hh.symm
  have hseam₂ : rowOverlap F row = 1 := by
    have hh := (cellProfile_spec hF.1).2.2 j₂
    rw [hg₂, zero_add] at hh
    exact hh.symm
  have hzarea : z.card = (d : ℕ) := by
    obtain ⟨v, hv⟩ := actualRowSegment_eq_translate hF.1 i.val 0 hzbound
    have hindex : rowSegmentIndex i.val 0 hzbound 0 = i := Fin.ext (by simp [rowSegmentIndex])
    have hraw := rawIndex_rowSegmentProfile P i.val 0 hzbound 0 0
    rw [hindex, hdiag, rawIndex, Profile.xi_sub_zeta] at hraw
    change (actualRowSegment F i.val 0).card = (d : ℕ)
    rw [hv, card_translate, Profile.card_cells]
    rw [Fin.sum_univ_one]
    exact_mod_cast (show ((rowSegmentProfile P i.val 0 hzbound).r 0 : ℤ) = (d : ℤ) from hraw)
  have hown (l : {l // l ∈ thickerRunLabels P d}) : cellSchur (actualThickerRun F d l) = f := by
    have hm : cellSchur (actualThickerRun F d l) ∈ thickerRunWholes F d :=
      Multiset.mem_map.mpr ⟨l, Finset.mem_def.mp (Finset.mem_attach (thickerRunLabels P d) l), rfl⟩
    simpa [hrep] using hm
  have haz : Disjoint a z := by
    rw [ha', hz', Finset.disjoint_left]
    intro x hx hx'
    exact (ne_of_lt (Finset.mem_filter.mp hx).2) (Finset.mem_filter.mp hx').2
  have hab : Disjoint (a ∪ z) b := by
    rw [ha', hz', hb', Finset.disjoint_left]
    intro x hx hx'
    rcases Finset.mem_union.mp hx with hx | hx <;>
      have h₁ := (Finset.mem_filter.mp hx).2 <;> have h₂ := (Finset.mem_filter.mp hx').2 <;> omega
  have harea : F.card = a.card + b.card + (d : ℕ) := by
    calc
      F.card = ((a ∪ z) ∪ b).card := congrArg Finset.card hword
      _ = a.card + b.card + (d : ℕ) := by
        rw [Finset.card_union_of_disjoint hab, Finset.card_union_of_disjoint haz, hzarea]
        omega
  exact ⟨⟨row, a, z, b, ha', hz', hb', hword, hzconn, hzarea, hseam₁, hseam₂,
    actualThickerRun_connected hF.1 d ul, actualThickerRun_connected hF.1 d ur,
    hown ul, hown ur, actualThickerRun_strict_clean hF d hd ul,
    actualThickerRun_strict_clean hF d hd ur, harea⟩⟩

/-- The complete compensation left after suppressing the sole physical `h_d` occurrence. -/
def bareMinimumCompensation (F : Diagram) (d : ℕ+) : Lambda :=
  (markComplete d (cellSchur F)).coeff 0

/-- The entire compensation is the native Jacobi–Trudi determinant with `h_d` set to zero.
Thus all constant-layer cancellations, cap contributions, and bridge contributions remain. -/
theorem bareMinimumCompensation_eq_det {F : Diagram} (hF : IsConnectedSkew F) (d : ℕ+) :
    let P := (cellProfile F).2
    bareMinimumCompensation F d =
      (Matrix.of fun i j => if rawIndex P i j = (d : ℤ) then 0 else hh (rawIndex P i j)).det := by
  let e : Lambda →+* Lambda := Polynomial.constantCoeff.comp (markComplete d).toRingHom
  change e (cellSchur F) = _
  rw [cellSchur_of_isConnectedSkew hF, Profile.schur, RingHom.map_det]
  apply congrArg Matrix.det
  apply Matrix.ext
  intro i j
  change (markComplete d (hh (rawIndex (cellProfile F).2 i j))).coeff 0 = _
  rw [markComplete_hh]
  by_cases h : rawIndex (cellProfile F).2 i j = (d : ℤ) <;>
    simp [Matrix.of_apply, h, Polynomial.coeff_monomial]

/-- On the pure single-minimum board, the full compensation is the sum of all other Laplace
terms at the physical minimum column. Each minor is taken in the unchanged real board,
since the unique selected occurrence is outside every such minor. -/
theorem bareMinimumCompensation_eq_native_minor_sum {F : Diagram} (hF : OwnerPureDiagonal F)
    (d : ℕ+) (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (i : Fin ((cellProfile F).1 + 1))
    (hi : minimumRowSites (cellProfile F).2 d = {i}) :
    let P := (cellProfile F).2
    let A : Matrix (Fin ((cellProfile F).1 + 1)) (Fin ((cellProfile F).1 + 1)) Lambda :=
      Matrix.of fun u v => hh (rawIndex P u v)
    bareMinimumCompensation F d = ∑ u : Fin ((cellProfile F).1 + 1),
      if u = i then 0 else (-1) ^ (u + i : ℕ) * A u i *
        (A.submatrix u.succAbove i.succAbove).det := by
  dsimp only
  let P := (cellProfile F).2
  let A : Matrix (Fin ((cellProfile F).1 + 1)) (Fin ((cellProfile F).1 + 1)) Lambda :=
    Matrix.of fun u v => hh (rawIndex P u v)
  let C : Matrix (Fin ((cellProfile F).1 + 1)) (Fin ((cellProfile F).1 + 1)) Lambda :=
    Matrix.of fun u v => if rawIndex P u v = (d : ℤ) then 0 else A u v
  have hhC : bareMinimumCompensation F d = C.det := bareMinimumCompensation_eq_det hF.1 d
  have hsite (u v) (h : rawIndex P u v = (d : ℤ)) : v = i := by
    have e := hF.2.2 u v (h.trans hd.symm)
    have hv : v ∈ minimumRowSites P d := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e ▸ h⟩
    rwa [hi, Finset.mem_singleton] at hv
  have hii : rawIndex P i i = (d : ℤ) := by
    have him : i ∈ minimumRowSites P d := by rw [hi]; exact Finset.mem_singleton_self _
    exact (Finset.mem_filter.mp him).2
  rw [hhC, Matrix.det_succ_column C i]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hui : u = i
  · subst u
    simp [C, hii]
  · have hu : rawIndex P u i ≠ (d : ℤ) := fun h => hui (hF.2.2 u i (h.trans hd.symm))
    have hminor : C.submatrix u.succAbove i.succAbove = A.submatrix u.succAbove i.succAbove := by
      apply Matrix.ext
      intro x y
      have hn : rawIndex P (u.succAbove x) (i.succAbove y) ≠ (d : ℤ) :=
        fun h => Fin.succAbove_ne i y (hsite _ _ h)
      simp [Matrix.submatrix_apply, C, hn]
    have huC : C u i = A u i := by simp [C, hu]
    rw [ite_eq_right hui, hminor, huC]

private theorem eval_markComplete (d : ℕ+) (f : Lambda) :
    Polynomial.eval (X d) (markComplete d f) = f := by
  let e : Polynomial Lambda →ₐ[ℚ] Lambda :=
    (Polynomial.aeval (X d) : Polynomial Lambda →ₐ[Lambda] Lambda).restrictScalars ℚ
  have h : e.comp (markComplete d) = AlgHom.id ℚ Lambda := by
    apply MvPolynomial.algHom_ext
    intro j
    by_cases hj : j = d
    · subst j
      simp [e, markComplete]
    · simp [e, markComplete, hj]
  exact DFunLike.congr_fun h f

private theorem bareMinimum_compensated {F : Diagram} {f : Lambda} (d : ℕ+)
    (hF : OwnerPureDiagonal F) (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (ha : (minimumRowSites (cellProfile F).2 d).card = 1)
    (hrep : thickerRunWholes F d = f ::ₘ f ::ₘ 0) :
    cellSchur F = f ^ 2 * X d + bareMinimumCompensation F d := by
  let P := (cellProfile F).2
  have hp (i j) (hij : rawIndex P i j = (d : ℤ)) := hF.2.2 i j (hij.trans hd.symm)
  have hc : (leastColumns P.xi P.zeta d).card = 1 := by
    rw [leastColumns_eq_minimumRowSites hp]
    exact ha
  have hdiag : (d : ℤ) ≤ minDiagonalIndex P := (hd.symm.trans hF.2.1).le
  have hdegree : (markComplete d (cellSchur F)).natDegree ≤ 1 := by
    rw [cellSchur_of_isConnectedSkew hF.1, markComplete_schur_natDegree P d hdiag, hc]
  have htop : (markComplete d (cellSchur F)).coeff 1 = f ^ 2 := by
    have htop₀ := markComplete_betaDet_top_coeff P.xi P.zeta d
    rw [hc] at htop₀
    rw [cellSchur_of_isConnectedSkew hF.1, Profile.schur_eq_betaDet]
    change ((markComplete d) (betaDet P.xi P.zeta)).coeff 1 = f ^ 2
    rw [htop₀, pure_least_layer_eq_run_product hF.1 d hd hp, hrep]
    simp [pow_two]
  have hpoly := Polynomial.eq_X_add_C_of_natDegree_le_one hdegree
  rw [htop] at hpoly
  have he := congrArg (Polynomial.eval (X d)) hpoly
  simpa only [eval_markComplete, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, bareMinimumCompensation] using he

/-- The narrow ONE entrance with two actual ends on each original, all of the same whole
`f`, area `w`, and span `N`. Compensations are the full physical constant coefficients, not
truncated bands. The record supplies an entrance, not a return of either original. -/
structure BareOneEntrance (F H : Diagram) (d : ℕ+) (f : Lambda) where
  source : BareMinimumSide F d f
  mate : BareMinimumSide H d f
  w : ℕ
  N : ℕ
  area_source_left : source.left.card = w
  area_source_right : source.right.card = w
  area_mate_left : mate.left.card = w
  area_mate_right : mate.right.card = w
  span_source_left : span source.left = N
  span_source_right : span source.right = N
  span_mate_left : span mate.left = N
  span_mate_right : span mate.right = N
  original_area : F.card = 2 * w + (d : ℕ)
  mate_area : H.card = 2 * w + (d : ℕ)
  source_compensated : cellSchur F = f ^ 2 * X d + bareMinimumCompensation F d
  mate_compensated : cellSchur H = f ^ 2 * X d + bareMinimumCompensation H d
  compensation_eq : bareMinimumCompensation F d = bareMinimumCompensation H d

/-- The sole minimum row earns the actual bare four-own source (`ce88:pure-bare`), with no
restriction on units and without lower classification. The repeated source class is an input;
both mate ends and both empty exteriors are conclusions. -/
theorem pure_repeated_two_run_one_entrance {F H : Diagram} {f : Lambda} (d : ℕ+)
    (hF : OwnerPureDiagonal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (ha : (minimumRowSites (cellProfile F).2 d).card = 1)
    (hk : (thickerRunLabels (cellProfile F).2 d).card = 2)
    (hrep : thickerRunWholes F d = f ::ₘ f ::ₘ 0) :
    Nonempty (BareOneEntrance F H d f) := by
  obtain ⟨hHpure, hdH, haH, hkH, hbag⟩ := pure_mate_run_inventory hF hH hs d hd
  have ha' : (minimumRowSites (cellProfile H).2 d).card = 1 := haH.symm.trans ha
  have hk' : (thickerRunLabels (cellProfile H).2 d).card = 2 := hkH.symm.trans hk
  have hrep' : thickerRunWholes H d = f ::ₘ f ::ₘ 0 := hbag.symm.trans hrep
  obtain ⟨sf⟩ := exists_bare_minimum_side d hF hd ha hk hrep
  obtain ⟨sh⟩ := exists_bare_minimum_side d hHpure hdH ha' hk' hrep'
  have hright := sf.right_whole.trans sf.left_whole.symm
  have hmleft := sh.left_whole.trans sf.left_whole.symm
  have hmright := sh.right_whole.trans sf.left_whole.symm
  have hr := card_eq_of_cellSchur_eq sf.right_conn sf.left_conn hright
  have hl' := card_eq_of_cellSchur_eq sh.left_conn sf.left_conn hmleft
  have hr' := card_eq_of_cellSchur_eq sh.right_conn sf.left_conn hmright
  refine ⟨⟨sf, sh, sf.left.card, span sf.left, rfl, hr, hl', hr', rfl,
    span_eq_of_cellSchur_eq sf.right_conn sf.left_conn hright,
    span_eq_of_cellSchur_eq sh.left_conn sf.left_conn hmleft,
    span_eq_of_cellSchur_eq sh.right_conn sf.left_conn hmright, ?_, ?_,
    bareMinimum_compensated d hF hd ha hrep, bareMinimum_compensated d hHpure hdH ha' hrep', ?_⟩⟩
  · have hh := sf.area
    omega
  · have hh := sh.area
    omega
  · exact congrArg (fun p => (markComplete d p).coeff 0) hs

section OneResponse

open SkewCofactorIndependence SkewCoframeRigidity.Coframe
  SkewCoframeRigidity.FixedCap SkewCoframeRigidity.UnitRestoration

/-- The entire physical convolution at height `m`; every term through height `m` is kept. -/
def oneLetterResponse (h : ℕ → CohField) (m : ℕ) (Q : Polynomial CohField) : CohField :=
  ∑ j ∈ Finset.range (m + 1), Q.coeff j * h (m - j)

private theorem dRaw_lowerField {N k : ℕ} (hk : N ≤ k) {x : CohField}
    (hx : x ∈ lowerField N) : dRaw k x = 0 := by
  apply dRaw_eq_zero_of_mem_letterField
  rw [letterField_eq_lowerField]
  exact lowerField_mono hk hx

private theorem dRaw_oneLetterResponse {N k m : ℕ} (hk : N ≤ k) (Q : Polynomial CohField)
    (hQ : ∀ j, Q.coeff j ∈ lowerField N) :
    dRaw k (oneLetterResponse cohLetters m Q) = if k ≤ m then Q.coeff (m - k) else 0 := by
  rw [oneLetterResponse, dRaw_sum]
  have hcoeff (j : ℕ) : dRaw k (Q.coeff j) = 0 := dRaw_lowerField hk (hQ j)
  simp_rw [dRaw_mul, hcoeff, zero_mul, zero_add, dRaw_letter, mul_ite, mul_one, mul_zero]
  by_cases hkm : k ≤ m
  · rw [ite_eq_left hkm]
    have hm : m - k ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single_of_mem (m - k) hm]
    · simp [show m - (m - k) = k by omega]
    · intro j hj hne
      have hjm := Finset.mem_range.mp hj
      exact ite_eq_right (fun he => hne (by omega))
  · rw [ite_eq_right hkm]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjm := Finset.mem_range.mp hj
    exact ite_eq_right (show m - j ≠ k by omega)

private theorem one_top_derivative {N k : ℕ} {p : CohField}
    (hp : p - cohLetters N ∈ lowerField N) (hk : N ≤ k) :
    dRaw k p = if N = k then 1 else 0 := by
  calc
    dRaw k p = dRaw k (cohLetters N + (p - cohLetters N)) := congrArg (dRaw k) (by ring)
    _ = _ := by rw [dRaw_add, dRaw_lowerField hk hp, add_zero, dRaw_letter]

/-- Exact high-letter readout of the one-row equation. The only support premises are that
both coframe expressions and the remainder of the monic top quotient lie below their common
span. The factor `θ` is the native scalar seam (`1` in the physical alphabet). -/
theorem one_response_band_tail_of_full_eq {N d : ℕ} {p θ : CohField} {S B : Polynomial CohField}
    (hθ : θ ∈ lowerField N) (hθ₀ : θ ≠ 0) (hp : p - cohLetters N ∈ lowerField N)
    (hS : ∀ j, S.coeff j ∈ lowerField N) (hB : ∀ j, B.coeff j ∈ lowerField N)
    (hfull : p * oneLetterResponse cohLetters (N + d) S =
      θ * oneLetterResponse cohLetters (2 * N + d) B) :
    (∀ j < N + d, B.coeff j = 0) ∧
      oneLetterResponse cohLetters (N + d) S = θ * B.coeff (N + d) ∧ S.coeff d = 0 := by
  have hd (k : ℕ) (hk : N ≤ k) :
      (if N = k then 1 else 0) * oneLetterResponse cohLetters (N + d) S +
        p * (if k ≤ N + d then S.coeff (N + d - k) else 0) =
      θ * (if k ≤ 2 * N + d then B.coeff (2 * N + d - k) else 0) := by
    have h := congrArg (dRaw k) hfull
    rw [dRaw_mul, dRaw_mul, one_top_derivative hp hk, dRaw_lowerField hk hθ, zero_mul, zero_add,
      dRaw_oneLetterResponse hk S hS, dRaw_oneLetterResponse hk B hB] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro j hj
    let k := 2 * N + d - j
    have hk₁ : N < k := by dsimp [k]; omega
    have hk₂ : k ≤ 2 * N + d := by dsimp [k]; omega
    have hjk : 2 * N + d - k = j := by dsimp [k]; omega
    have h := hd k hk₁.le
    rw [ite_eq_right hk₁.ne, zero_mul, zero_add, ite_eq_left hk₂, hjk] at h
    apply (mul_eq_zero.mp ?_).resolve_left hθ₀
    rw [← h]
    by_cases hk : k ≤ N + d
    · rw [ite_eq_left hk] at h ⊢
      have h' := congrArg (dRaw N) h
      simp only [dRaw_mul, one_top_derivative hp le_rfl, ite_true, one_mul,
        dRaw_lowerField le_rfl (hS _), dRaw_lowerField le_rfl (hB _),
        dRaw_lowerField le_rfl hθ, mul_zero, zero_mul, add_zero] at h'
      rw [h', mul_zero]
    · rw [ite_eq_right hk, mul_zero]
  · have h := hd N le_rfl
    have hn₁ : N ≤ N + d := by omega
    have hn₂ : N ≤ 2 * N + d := by omega
    have hn₃ : 2 * N + d - N = N + d := by omega
    have hn₄ : N + d - N = d := by omega
    rw [ite_eq_left rfl, one_mul, ite_eq_left hn₁, ite_eq_left hn₂, hn₄, hn₃] at h
    have h' := congrArg (dRaw N) h
    rw [dRaw_add, dRaw_oneLetterResponse le_rfl S hS, ite_eq_left hn₁, hn₄] at h'
    simp only [dRaw_mul, one_top_derivative hp le_rfl, ite_true, one_mul,
      dRaw_lowerField le_rfl (hS _), dRaw_lowerField le_rfl (hB _),
      dRaw_lowerField le_rfl hθ, mul_zero, zero_mul, add_zero] at h'
    have hm : (2 : CohField) * S.coeff d = 0 := by linear_combination h'
    have hz := (mul_eq_zero.mp hm).resolve_left (by norm_num : (2 : CohField) ≠ 0)
    exact ⟨by simpa only [hz, mul_zero, add_zero] using h, hz⟩

private theorem oneLetterResponse_norm (m : ℕ) (Q : Polynomial CohField) :
    oneLetterResponse SkewCoframeRigidity.UnitCase.normLetters m Q =
      oneLetterResponse cohLetters m Q / cohLetters 0 := by
  unfold oneLetterResponse SkewCoframeRigidity.UnitCase.normLetters
  simp_rw [← mul_div_assoc]
  rw [Finset.sum_div]

/-- The normalized four-end coframe readout of `ef85:q1full`/`ef85:q1tail`.
The coefficients' lower-field conditions are proved from the four actual native end spans.
The input is the entire scalar-seam equation, not a pre-paid product band. -/
theorem normalized_one_coframe_band_tail_of_full_eq {a b c e N d : ℕ}
    (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (A' : BetaDiagram (c + 1)) (B' : BetaDiagram (e + 1))
    (hA : SkewCoframeRigidity.Coframe.span A = N) (hB : SkewCoframeRigidity.Coframe.span B = N)
    (hA' : SkewCoframeRigidity.Coframe.span A' = N) (hB' : SkewCoframeRigidity.Coframe.span B' = N)
    (hN : 0 < N)
    (hfull : let S := coframe A + coframe B - coframe A' - coframe B'
     let P := coframe A * coframe B - coframe A' * coframe B'
     let h := SkewCoframeRigidity.UnitCase.normLetters
     (topQuotient A / cohLetters 0) * oneLetterResponse h (N + d) S =
       oneLetterResponse h (2 * N + d) P) :
    let S := coframe A + coframe B - coframe A' - coframe B'
    let P := coframe A * coframe B - coframe A' * coframe B'
    (∀ j < N + d, P.coeff j = 0) ∧
      oneLetterResponse SkewCoframeRigidity.UnitCase.normLetters (N + d) S =
        P.coeff (N + d) ∧ S.coeff d = 0 := by
  dsimp only at hfull ⊢
  let θ := cohLetters 0
  have hnz : θ ≠ 0 := SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero
  have hm {r : ℕ} (D : BetaDiagram (r + 1))
      (hD : SkewCoframeRigidity.Coframe.span D = N) (j : ℕ) :
      (coframe D).coeff j ∈ lowerField N :=
    coframe_coeff_mem D _ (fun k hk => letter_mem_lowerField (hD ▸ hk)) j
  have hs (j : ℕ) : (coframe A + coframe B - coframe A' - coframe B').coeff j ∈ lowerField N := by
    simp only [Polynomial.coeff_sub, Polynomial.coeff_add]
    exact (lowerField N).sub_mem ((lowerField N).sub_mem
      ((lowerField N).add_mem (hm A hA j) (hm B hB j)) (hm A' hA' j)) (hm B' hB' j)
  have hm₁ (j : ℕ) : (coframe A * coframe B).coeff j ∈ lowerField N := by
    rw [Polynomial.coeff_mul]
    exact (lowerField N).sum_mem fun ij _ =>
      (lowerField N).mul_mem (hm A hA ij.1) (hm B hB ij.2)
  have hm₂ (j : ℕ) : (coframe A' * coframe B').coeff j ∈ lowerField N := by
    rw [Polynomial.coeff_mul]
    exact (lowerField N).sum_mem fun ij _ =>
      (lowerField N).mul_mem (hm A' hA' ij.1) (hm B' hB' ij.2)
  have hp (j : ℕ) : (coframe A * coframe B - coframe A' * coframe B').coeff j ∈ lowerField N := by
    rw [Polynomial.coeff_sub]
    exact (lowerField N).sub_mem (hm₁ j) (hm₂ j)
  have ht : topQuotient A - cohLetters N ∈ lowerField N := by
    simpa only [hA] using topQuotient_sub_mem A
  rw [oneLetterResponse_norm, oneLetterResponse_norm, div_mul_div_comm] at hfull
  have huv := (div_eq_div_iff (mul_ne_zero hnz hnz) hnz).mp hfull
  have hv : topQuotient A * oneLetterResponse cohLetters (N + d)
      (coframe A + coframe B - coframe A' - coframe B') =
      θ * oneLetterResponse cohLetters (2 * N + d) (coframe A * coframe B - coframe A' * coframe B') := by
    apply mul_right_cancel₀ hnz
    simpa only [mul_assoc, mul_left_comm, mul_comm] using huv
  obtain ⟨hband, htail, hd⟩ :=
    one_response_band_tail_of_full_eq (letter_mem_lowerField hN) hnz ht hs hp hv
  refine ⟨hband, ?_, hd⟩
  rw [oneLetterResponse_norm, htail]
  exact (div_eq_iff hnz).mpr (mul_comm _ _)

section OneBorder

open Matrix SkewCoframeRigidity.UnitRestoration
open scoped Matrix

/-- The entire one-row board with the middle row and its matching column moved to the end.
`C` is the complete crossing block, not a truncated response. -/
def oneBorderedBoard {R a b : Type*} [CommRing R] (A : Matrix a a R) (B : Matrix b b R)
    (C : Matrix a b R) (u eA : a → R) (v eB : b → R) (θ x : R) :
    Matrix ((a ⊕ b) ⊕ Unit) ((a ⊕ b) ⊕ Unit) R :=
  bordered (Matrix.fromBlocks A C 0 B) (Sum.elim u (θ • eB)) (Sum.elim (θ • eA) v) x

/-- Full scalar-row determinant identity with the two directed normalized solves.
The double crossing is retained with its positive sign. The same lemma applies to coherent
letters (`θ = h₀`) and physical letters (`θ = 1`). -/
theorem det_oneBorderedBoard {R a b : Type*} [Field R] [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] (A : Matrix a a R) (B : Matrix b b R) (C : Matrix a b R)
    (u eA ℓ : a → R) (v eB r : b → R) (θ x p : R)
    (hA : IsUnit A.det) (hp : p ≠ 0)
    (hleft : ℓ ᵥ* A = p • eA) (hright : B *ᵥ r = p • eB) :
    (oneBorderedBoard A B C u eA v eB θ x).det =
      A.det * B.det * (x - (θ / p) * (ℓ ⬝ᵥ u + v ⬝ᵥ r) +
        (θ / p)^2 * (ℓ ⬝ᵥ (C *ᵥ r))) := by
  let M := Matrix.fromBlocks A C 0 B
  let scale := θ / p
  let tB := scale • r
  let tA := A⁻¹ *ᵥ (u - C *ᵥ tB)
  have hscale : scale * p = θ := div_mul_cancel₀ _ hp
  have htA : A *ᵥ tA = u - C *ᵥ tB := by
    dsimp only [tA]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  have htB : B *ᵥ tB = θ • eB := by
    dsimp only [tB]
    rw [Matrix.mulVec_smul, hright, smul_smul, hscale]
  have hsolve : M *ᵥ Sum.elim tA tB = Sum.elim u (θ • eB) := by
    dsimp only [M]
    rw [Matrix.fromBlocks_mulVec]
    have h₁ : Sum.elim tA tB ∘ Sum.inl = tA := rfl
    have h₂ : Sum.elim tA tB ∘ Sum.inr = tB := rfl
    rw [h₁, h₂, htA, htB, Matrix.zero_mulVec, zero_add, sub_add_cancel]
  have hadj : M.adjugate *ᵥ Sum.elim u (θ • eB) = M.det • Sum.elim tA tB := by
    rw [← hsolve, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hleft₀ : (ℓ ⬝ᵥ (A *ᵥ tA)) = p * (eA ⬝ᵥ tA) := by
    rw [dotProduct_mulVec, hleft, smul_dotProduct, smul_eq_mul]
  have hleft₁ : (θ • eA) ⬝ᵥ tA = scale * (ℓ ⬝ᵥ u) - scale^2 * (ℓ ⬝ᵥ (C *ᵥ r)) := by
    calc
      _ = scale * (ℓ ⬝ᵥ (A *ᵥ tA)) := by
        rw [hleft₀, smul_dotProduct, smul_eq_mul, ← mul_assoc, hscale]
      _ = _ := by
        rw [htA]
        dsimp only [tB]
        rw [Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
  have hright₀ : v ⬝ᵥ tB = scale * (v ⬝ᵥ r) := by
    dsimp only [tB]
    rw [dotProduct_smul, smul_eq_mul]
  have hdet : M.det = A.det * B.det := Matrix.det_fromBlocks_zero₂₁ A C B
  change (bordered M (Sum.elim u (θ • eB)) (Sum.elim (θ • eA) v) x).det = _
  rw [det_bordered, hadj, dotProduct_smul, smul_eq_mul, sumElim_dotProduct_sumElim, hleft₁,
    hright₀, hdet]
  ring


private def oneRightPos {r : ℕ} (D : BetaDiagram (r + 1)) (j : Fin (r + 1)) : ℕ :=
  (D.col j - D.col (Fin.last r)).toNat

private def oneRightWeight {r : ℕ} (D : BetaDiagram (r + 1)) : Fin (r + 1) → CohField :=
  Fin.snoc (coframeVec D) 1

private theorem oneRightPos_le {r : ℕ} (D : BetaDiagram (r + 1)) (j : Fin (r + 1)) :
    oneRightPos D j ≤ SkewCoframeRigidity.Coframe.span D := by
  have hcol := D.col_strictAnti.antitone (Fin.zero_le j)
  have hdiag := D.row_nonempty 0
  unfold oneRightPos SkewCoframeRigidity.Coframe.span BetaDiagram.largestLabel
  omega

private theorem one_coframe_eq_monomial_sum {r : ℕ} (D : BetaDiagram (r + 1)) :
    coframe D =
      ∑ j : Fin (r + 1), Polynomial.monomial (oneRightPos D j) (oneRightWeight D j) := by
  rw [Fin.sum_univ_castSucc]
  simp only [oneRightWeight, Fin.snoc_castSucc, Fin.snoc_last, oneRightPos, sub_self,
    Int.toNat_zero, ← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_1, pow_zero, mul_one]
  rw [add_comm]
  rfl

private def zeroBasis {n : Type*} [DecidableEq n] (i : n) : n → CohField :=
  fun j => if j = i then 1 else 0

private theorem one_right_solve {r : ℕ} (D : BetaDiagram (r + 1)) (hD : D.Connected) :
    fullMatrixOf cohLetters D *ᵥ oneRightWeight D = topQuotient D • zeroBasis 0 := by
  funext i
  change (∑ j : Fin (r + 1), fullMatrixOf cohLetters D i j * oneRightWeight D j) = _
  rw [Fin.sum_univ_castSucc]
  simp only [oneRightWeight, Fin.snoc_castSucc, Fin.snoc_last, mul_one]
  cases i using Fin.cases with
  | zero =>
    change (∑ j : Fin r, letterOf cohLetters (D.row 0 - D.col j.castSucc) * coframeVec D j) +
      letterOf cohLetters D.largestLabel = topQuotient D * (if (0 : Fin (r + 1)) = 0 then 1 else 0)
    simp only [ite_true, mul_one]
    rw [show topQuotient D = PowerSeries.coeff (SkewCoframeRigidity.Coframe.span D)
        (PowerSeries.mk cohLetters * (uniPoly (coframeVec D) (colPos D) : PowerSeries CohField))
        from rfl, coeff_span, add_comm]
    exact congrArg (letterOf cohLetters D.largestLabel + ·)
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  | succ i =>
    have h := congrFun
      (properMatrix_mulVec_coframeVecOf cohLetters D (properDet_cohLetters_ne_zero hD)) i
    simp only [Matrix.mulVec, dotProduct, properMatrixOf, Matrix.of_apply, Pi.neg_apply,
      topVecOf] at h
    change (∑ j : Fin r, letterOf cohLetters (D.row i.succ - D.col j.castSucc) *
      coframeVec D j) + letterOf cohLetters (D.row i.succ - D.col (Fin.last r)) =
      topQuotient D * (if i.succ = 0 then 1 else 0)
    rw [coframeVec, h, neg_add_cancel]
    simp

private theorem one_left_solve {r : ℕ} (D : BetaDiagram (r + 1)) (hD : D.Connected) :
    (fun i => oneRightWeight D.rotation i.rev) ᵥ* fullMatrixOf cohLetters D =
      topQuotient D.rotation • zeroBasis (Fin.last r) := by
  funext j
  have h := congrFun (one_right_solve D.rotation hD.rotation) j.rev
  rw [fullMatrixOf_rotation] at h
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Matrix.transpose_apply,
    Fin.rev_rev] at h
  change (∑ i, oneRightWeight D.rotation i.rev * fullMatrixOf cohLetters D i j) = _
  rw [← Equiv.sum_comp Fin.revPerm (fun i => oneRightWeight D.rotation i.rev *
    fullMatrixOf cohLetters D i j)]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  have hrev : j.rev = 0 ↔ j = Fin.last r := by rw [← Fin.rev_last, Fin.rev_inj]
  simpa only [mul_comm, zeroBasis, Pi.smul_apply, smul_eq_mul, hrev] using h

private theorem oneLetterResponse_sum {ι : Type*} [Fintype ι] (h : ℕ → CohField) (m : ℕ)
    (f : ι → Polynomial CohField) :
    oneLetterResponse h m (∑ i, f i) = ∑ i, oneLetterResponse h m (f i) := by
  simp only [oneLetterResponse, Polynomial.finsetSum_coeff, Finset.sum_mul]
  rw [Finset.sum_comm]

private theorem oneLetterResponse_monomial (h : ℕ → CohField) {m i : ℕ} (a : CohField)
    (hi : i ≤ m) :
    oneLetterResponse h m (Polynomial.monomial i a) = a * h (m - i) := by
  unfold oneLetterResponse
  simp_rw [Polynomial.coeff_monomial, ite_mul, zero_mul]
  have hm : i ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single_of_mem i hm]
  · simp
  · intro j _ hne
    simp [hne.symm]

private theorem oneLetterResponse_coframe {r : ℕ} (D : BetaDiagram (r + 1))
    {m : ℕ} (hm : SkewCoframeRigidity.Coframe.span D ≤ m) :
    oneLetterResponse cohLetters m (coframe D) =
      ∑ i, oneRightWeight D i * cohLetters (m - oneRightPos D i) := by
  rw [one_coframe_eq_monomial_sum, oneLetterResponse_sum]
  exact Finset.sum_congr rfl fun i _ =>
    oneLetterResponse_monomial _ _ ((oneRightPos_le D i).trans hm)

private theorem oneLetterResponse_coframe_prod {a b : ℕ} (A : BetaDiagram (a + 1))
    (B : BetaDiagram (b + 1)) {m : ℕ}
    (hm : SkewCoframeRigidity.Coframe.span A + SkewCoframeRigidity.Coframe.span B ≤ m) :
    oneLetterResponse cohLetters m (coframe A * coframe B) =
      ∑ i, ∑ j, oneRightWeight A i * oneRightWeight B j *
        cohLetters (m - (oneRightPos A i + oneRightPos B j)) := by
  rw [one_coframe_eq_monomial_sum A, one_coframe_eq_monomial_sum B, Finset.sum_mul,
    oneLetterResponse_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, oneLetterResponse_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.monomial_mul_monomial]
  exact oneLetterResponse_monomial _ _
    ((Nat.add_le_add (oneRightPos_le A i) (oneRightPos_le B j)).trans hm)

private theorem oneLetterResponse_add (h : ℕ → CohField) (m : ℕ) (U V : Polynomial CohField) :
    oneLetterResponse h m (U + V) = oneLetterResponse h m U + oneLetterResponse h m V := by
  simp only [oneLetterResponse, Polynomial.coeff_add, add_mul, Finset.sum_add_distrib]

private theorem oneLetterResponse_sub (h : ℕ → CohField) (m : ℕ) (U V : Polynomial CohField) :
    oneLetterResponse h m (U - V) = oneLetterResponse h m U - oneLetterResponse h m V := by
  simp only [oneLetterResponse, Polynomial.coeff_sub, sub_mul, Finset.sum_sub_distrib]

/-- The native scalar-row board in reordered indices. End rows are not deflated; all
crossing positions are measured from the full terminal spans. The upper end is read in its
left orientation and the lower end in its right orientation. -/
def oneCoframeBoard {a b : ℕ} (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (N d : ℕ) : Matrix ((Fin (a + 1) ⊕ Fin (b + 1)) ⊕ Unit)
      ((Fin (a + 1) ⊕ Fin (b + 1)) ⊕ Unit) CohField :=
  let u := fun i : Fin (a + 1) => cohLetters (N + d - oneRightPos A.rotation i.rev)
  let v := fun j : Fin (b + 1) => cohLetters (N + d - oneRightPos B j)
  let C : Matrix (Fin (a + 1)) (Fin (b + 1)) CohField :=
    fun i j => cohLetters (2 * N + d - (oneRightPos A.rotation i.rev + oneRightPos B j))
  oneBorderedBoard (fullMatrixOf cohLetters A) (fullMatrixOf cohLetters B) C u (zeroBasis (Fin.last a))
    v (zeroBasis 0) (cohLetters 0) (cohLetters d)

private theorem det_oneCoframeBoard {a b N d : ℕ} (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (hA : A.Connected) (hB : B.Connected)
    (hAN : SkewCoframeRigidity.Coframe.span A.rotation = N)
    (hBN : SkewCoframeRigidity.Coframe.span B = N)
    {p : CohField} (hp : p ≠ 0) (hAp : topQuotient A.rotation = p) (hBp : topQuotient B = p) :
    (oneCoframeBoard A B N d).det = schurOf cohLetters A * schurOf cohLetters B *
      (cohLetters d - (cohLetters 0 / p) *
        (oneLetterResponse cohLetters (N + d) (coframe A.rotation) +
          oneLetterResponse cohLetters (N + d) (coframe B)) +
        (cohLetters 0 / p)^2 *
          oneLetterResponse cohLetters (2 * N + d) (coframe A.rotation * coframe B)) := by
  let u := fun i : Fin (a + 1) => cohLetters (N + d - oneRightPos A.rotation i.rev)
  let v := fun j : Fin (b + 1) => cohLetters (N + d - oneRightPos B j)
  let C : Matrix (Fin (a + 1)) (Fin (b + 1)) CohField :=
    fun i j => cohLetters (2 * N + d - (oneRightPos A.rotation i.rev + oneRightPos B j))
  let ℓ := fun i : Fin (a + 1) => oneRightWeight A.rotation i.rev
  let r := oneRightWeight B
  have hA₀ : IsUnit (fullMatrixOf cohLetters A).det :=
    isUnit_iff_ne_zero.mpr (schurOf_cohLetters_ne_zero A)
  have hℓ : ℓ ᵥ* fullMatrixOf cohLetters A = p • zeroBasis (Fin.last a) := by
    rw [← hAp]
    exact one_left_solve A hA
  have hr : fullMatrixOf cohLetters B *ᵥ r = p • zeroBasis (0 : Fin (b + 1)) := by
    rw [← hBp]
    exact one_right_solve B hB
  have hrev (f : Fin (a + 1) → CohField) : (∑ i : Fin (a + 1), f i.rev) = ∑ i, f i :=
    Equiv.sum_comp Fin.revPerm f
  have hu : ℓ ⬝ᵥ u = oneLetterResponse cohLetters (N + d) (coframe A.rotation) := by
    rw [oneLetterResponse_coframe A.rotation (by rw [hAN]; omega)]
    change (∑ i : Fin (a + 1), oneRightWeight A.rotation i.rev *
      cohLetters (N + d - oneRightPos A.rotation i.rev)) = _
    exact hrev (fun i => oneRightWeight A.rotation i * cohLetters (N + d - oneRightPos A.rotation i))
  have hv : v ⬝ᵥ r = oneLetterResponse cohLetters (N + d) (coframe B) := by
    rw [oneLetterResponse_coframe B (by rw [hBN]; omega)]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hC : ℓ ⬝ᵥ (C *ᵥ r) =
      oneLetterResponse cohLetters (2 * N + d) (coframe A.rotation * coframe B) := by
    rw [oneLetterResponse_coframe_prod A.rotation B (by rw [hAN, hBN]; omega)]
    calc
      _ = ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), oneRightWeight A.rotation i.rev *
          oneRightWeight B j * cohLetters (2 * N + d - (oneRightPos A.rotation i.rev + oneRightPos B j)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change ℓ i * (C i j * r j) = ℓ i * r j * C i j
        ring
      _ = _ := hrev (fun i => ∑ j : Fin (b + 1), oneRightWeight A.rotation i *
        oneRightWeight B j * cohLetters (2 * N + d - (oneRightPos A.rotation i + oneRightPos B j)))
  change (oneBorderedBoard (fullMatrixOf cohLetters A) (fullMatrixOf cohLetters B) C u
    (zeroBasis (Fin.last a)) v (zeroBasis 0) (cohLetters 0) (cohLetters d)).det = _
  rw [det_oneBorderedBoard _ _ _ _ _ ℓ _ _ r _ _ p hA₀ hp hℓ hr, hu, hv, hC]
  rfl

/-- The complete normalized one-row equation follows from the two reindexed native boards.
Only full determinants are compared. Neither an observed product band nor a tail
vanishing is used in this transcription. -/
theorem normalized_one_coframe_full_of_native_boards {a b c e N d : ℕ}
    (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (A' : BetaDiagram (c + 1)) (B' : BetaDiagram (e + 1))
    (hA : A.Connected) (hB : B.Connected) (hA' : A'.Connected) (hB' : B'.Connected)
    (hAN : SkewCoframeRigidity.Coframe.span A.rotation = N)
    (hBN : SkewCoframeRigidity.Coframe.span B = N)
    (hA'N : SkewCoframeRigidity.Coframe.span A'.rotation = N)
    (hB'N : SkewCoframeRigidity.Coframe.span B' = N)
    (hpB : topQuotient B = topQuotient A.rotation)
    (hpA' : topQuotient A'.rotation = topQuotient A.rotation)
    (hpB' : topQuotient B' = topQuotient A.rotation)
    (hproduct : schurOf cohLetters A * schurOf cohLetters B =
      schurOf cohLetters A' * schurOf cohLetters B')
    (hboards : (oneCoframeBoard A B N d).det = (oneCoframeBoard A' B' N d).det) :
    let S := coframe A.rotation + coframe B - coframe A'.rotation - coframe B'
    let P := coframe A.rotation * coframe B - coframe A'.rotation * coframe B'
    let h := SkewCoframeRigidity.UnitCase.normLetters
    (topQuotient A.rotation / cohLetters 0) * oneLetterResponse h (N + d) S =
      oneLetterResponse h (2 * N + d) P := by
  dsimp only
  let p := topQuotient A.rotation
  let θ := cohLetters 0
  have hp : p ≠ 0 := by
    intro he
    have hf := schurOf_eq_cornerOf_mul_topQuotientOf cohLetters A.rotation
      (properDet_cohLetters_ne_zero hA.rotation)
    change p = 0 at he
    rw [show topQuotientOf cohLetters A.rotation = p from rfl, he, mul_zero] at hf
    exact schurOf_cohLetters_ne_zero _ hf
  have hθ : θ ≠ 0 := SkewCoframeRigidity.UnitCase.cohLetters_zero_ne_zero
  have hdet := hboards
  rw [det_oneCoframeBoard A B hA hB hAN hBN hp rfl hpB,
    det_oneCoframeBoard A' B' hA' hB' hA'N hB'N hp hpA' hpB', ← hproduct] at hdet
  have hc := mul_left_cancel₀ (mul_ne_zero (schurOf_cohLetters_ne_zero A)
    (schurOf_cohLetters_ne_zero B)) hdet
  have he : p * oneLetterResponse cohLetters (N + d)
      (coframe A.rotation + coframe B - coframe A'.rotation - coframe B') =
      θ * oneLetterResponse cohLetters (2 * N + d)
        (coframe A.rotation * coframe B - coframe A'.rotation * coframe B') := by
    have hratio : θ / p ≠ 0 := div_ne_zero hθ hp
    have he₁ : θ / p * oneLetterResponse cohLetters (N + d)
        (coframe A.rotation + coframe B - coframe A'.rotation - coframe B') =
        θ / p * (θ / p * oneLetterResponse cohLetters (2 * N + d)
          (coframe A.rotation * coframe B - coframe A'.rotation * coframe B')) := by
      simp only [oneLetterResponse_add, oneLetterResponse_sub]
      linear_combination -hc
    rw [mul_left_cancel₀ hratio he₁]
    field_simp [hp]
  rw [oneLetterResponse_norm, oneLetterResponse_norm, div_mul_div_comm]
  apply (div_eq_div_iff (mul_ne_zero hθ hθ) hθ).mpr
  change (p * _) * θ = _ * (θ * θ)
  rw [he]
  ring

private theorem oneRightPos_cast {r : ℕ} (D : BetaDiagram (r + 1)) (j : Fin (r + 1)) :
    (oneRightPos D j : ℤ) = D.col j - D.col (Fin.last r) :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (D.col_strictAnti.antitone (Fin.le_last j)))

private theorem oneLeftPos_cast {r : ℕ} (D : BetaDiagram (r + 1)) (j : Fin (r + 1)) :
    (oneRightPos D.rotation j.rev : ℤ) = D.row 0 - D.row j := by
  rw [oneRightPos_cast]
  simp only [BetaDiagram.rotation_col, Fin.rev_rev, Fin.rev_last]
  ring

/-- Index the native left and right runs first, and the sole middle row last. -/
def bareIndex {a b k : ℕ} (L : Fin (a + 1) → Fin k)
    (R : Fin (b + 1) → Fin k) (z : Fin k) : ((Fin (a + 1) ⊕ Fin (b + 1)) ⊕ Unit) → Fin k :=
  Sum.elim (Sum.elim L R) fun _ => z

/-- Entrywise transcription of an actual positioned bare board. The seams express the literal
adjacent overlap of one cell. The two end equalities range over their full native square boards. -/
theorem oneCoframeBoard_eq_positioned_native {a b k N d : ℕ}
    (D : BetaDiagram k) (A : BetaDiagram (a + 1)) (B : BetaDiagram (b + 1))
    (L : Fin (a + 1) → Fin k) (R : Fin (b + 1) → Fin k) (z : Fin k)
    (hAN : SkewCoframeRigidity.Coframe.span A = N) (hBN : SkewCoframeRigidity.Coframe.span B = N)
    (hLm : StrictMono L) (hRm : StrictMono R) (hLz : ∀ i, L i < z) (_hzR : ∀ j, z < R j)
    (hseamL : D.row z = D.col (L (Fin.last a))) (hseamR : D.row (R 0) = D.col z)
    (hmid : D.row z - D.col z = (d : ℤ))
    (hL : ∀ i j, D.row (L i) - D.col (L j) = A.row i - A.col j)
    (hR : ∀ i j, D.row (R i) - D.col (R j) = B.row i - B.col j) :
    (fullMatrixOf cohLetters D).submatrix (bareIndex L R z) (bareIndex L R z) =
      oneCoframeBoard A B N d := by
  have hsL : D.row (L 0) - D.col (L (Fin.last a)) = (N : ℤ) := by
    rw [hL]
    change A.largestLabel = (N : ℤ)
    rw [← span_cast, hAN]
  have hsR : D.row (R 0) - D.col (R (Fin.last b)) = (N : ℤ) := by
    rw [hR]
    change B.largestLabel = (N : ℤ)
    rw [← span_cast, hBN]
  have heL (i : Fin (a + 1)) :
      (oneRightPos A.rotation i.rev : ℤ) = D.row (L 0) - D.row (L i) := by
    rw [oneLeftPos_cast]
    have h₁ := hL 0 (Fin.last a)
    have h₂ := hL i (Fin.last a)
    omega
  have heR (j : Fin (b + 1)) :
      (oneRightPos B j : ℤ) = D.col (R j) - D.col (R (Fin.last b)) := by
    rw [oneRightPos_cast]
    have h₁ := hR 0 j
    have h₂ := hR 0 (Fin.last b)
    omega
  have hbL (i : Fin (a + 1)) : oneRightPos A.rotation i.rev ≤ N := by
    have hb := oneRightPos_le A.rotation i.rev
    rw [span_rotation, hAN] at hb
    exact hb
  have hbR (j : Fin (b + 1)) : oneRightPos B j ≤ N := by
    have hb := oneRightPos_le B j
    rwa [hBN] at hb
  have hU (i : Fin (a + 1)) : D.row (L i) - D.col z =
      ((N + d - oneRightPos A.rotation i.rev : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (by have := hbL i; omega), heL]
    omega
  have hV (j : Fin (b + 1)) : D.row z - D.col (R j) =
      ((N + d - oneRightPos B j : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (by have := hbR j; omega), heR]
    omega
  have hC (i : Fin (a + 1)) (j : Fin (b + 1)) : D.row (L i) - D.col (R j) =
      ((2 * N + d - (oneRightPos A.rotation i.rev + oneRightPos B j) : ℕ) : ℤ) := by
    rw [Int.ofNat_sub (by have := hbL i; have := hbR j; omega)]
    push_cast
    rw [heL, heR]
    omega
  have hlower (i : Fin (b + 1)) (j : Fin (a + 1)) :
      D.row (R i) - D.col (L j) < 0 := by
    have hs := D.row_strictAnti.antitone (hRm.monotone (Fin.zero_le i))
    have ht := D.col_strictAnti (hLz j)
    omega
  have hE₁ (j : Fin (a + 1)) :
      letterOf cohLetters (D.row z - D.col (L j)) = cohLetters 0 * zeroBasis (Fin.last a) j := by
    by_cases he : j = Fin.last a
    · subst j
      simp [hseamL, zeroBasis, letterOf]
    · have hj := lt_of_le_of_ne (Fin.le_last j) he
      have hneg : D.row z - D.col (L j) < 0 := by
        have := D.col_strictAnti (hLm hj)
        omega
      simp [letterOf, hneg, zeroBasis, he]
  have hE₂ (i : Fin (b + 1)) :
      letterOf cohLetters (D.row (R i) - D.col z) = cohLetters 0 * zeroBasis (0 : Fin (b + 1)) i := by
    by_cases he : i = 0
    · subst i
      simp [hseamR, zeroBasis, letterOf]
    · have hi := lt_of_le_of_ne (Fin.zero_le i) (Ne.symm he)
      have hneg : D.row (R i) - D.col z < 0 := by
        have := D.row_strictAnti (hRm hi)
        omega
      simp [letterOf, hneg, zeroBasis, he]
  apply Matrix.ext
  intro i j
  rcases i with (i | i) | ⟨⟩ <;> rcases j with (j | j) | ⟨⟩
  · change letterOf cohLetters (D.row (L i) - D.col (L j)) = letterOf cohLetters (A.row i - A.col j)
    rw [hL]
  · change letterOf cohLetters (D.row (L i) - D.col (R j)) = _
    rw [hC, letterOf_natCast]
    rfl
  · change letterOf cohLetters (D.row (L i) - D.col z) = _
    rw [hU, letterOf_natCast]
    rfl
  · change letterOf cohLetters (D.row (R i) - D.col (L j)) = 0
    simp [letterOf, hlower i j]
  · change letterOf cohLetters (D.row (R i) - D.col (R j)) = letterOf cohLetters (B.row i - B.col j)
    rw [hR]
  · exact hE₂ i
  · exact hE₁ j
  · change letterOf cohLetters (D.row z - D.col (R j)) = _
    rw [hV, letterOf_natCast]
    rfl
  · change letterOf cohLetters (D.row z - D.col z) = cohLetters d
    rw [hmid, letterOf_natCast]

private theorem bareIndex_bijective {a b k : ℕ} (L : Fin (a + 1) → Fin k)
    (R : Fin (b + 1) → Fin k) (z : Fin k) (hL : StrictMono L) (hR : StrictMono R)
    (hLl : ∀ i, L i < z) (hRr : ∀ j, z < R j)
    (hLs : ∀ j < z, ∃ i, L i = j) (hRs : ∀ j, z < j → ∃ i, R i = j) :
    Function.Bijective (bareIndex L R z) := by
  constructor
  · intro i j he
    rcases i with (i | i) | ⟨⟩ <;> rcases j with (j | j) | ⟨⟩ <;>
      simp only [bareIndex, Sum.elim_inl, Sum.elim_inr] at he
    · rw [hL.injective he]
    · exact ((ne_of_lt ((hLl i).trans (hRr j))) he).elim
    · exact ((hLl i).ne he).elim
    · exact ((ne_of_lt ((hLl j).trans (hRr i))) he.symm).elim
    · rw [hR.injective he]
    · exact ((hRr i).ne he.symm).elim
    · exact ((hLl j).ne he.symm).elim
    · exact ((hRr j).ne he).elim
    · rfl
  · intro j
    rcases lt_trichotomy j z with hh | rfl | hh
    · obtain ⟨i, hi⟩ := hLs j hh
      exact ⟨.inl (.inl i), hi⟩
    · exact ⟨.inr (), rfl⟩
    · obtain ⟨i, hi⟩ := hRs j hh
      exact ⟨.inl (.inr i), hi⟩

/-- Read an actual profile in the existing native beta interface. -/
abbrev oneBeta {n : ℕ} (P : Profile n) : BetaDiagram (n + 1) where
  row := P.xi
  col := P.zeta
  row_strictAnti := P.xi_strictAnti
  col_strictAnti := P.zeta_strictAnti
  row_nonempty i := sub_pos.mp (raw_index_diagonal_pos P i)

private theorem oneBeta_complete_eq_hh (k : ℤ) : complete k = hh k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [complete_of_neg hk, hh_of_neg hk]
  · rw [complete_zero, hh_zero]
  · rw [complete_of_pos hk, hh, ite_eq_right (not_lt_of_ge hk.le), hPos]
    rw [dite_eq_left (by omega)]

private theorem oneBeta_schur {n : ℕ} (P : Profile n) : (oneBeta P).schur = P.schur := by
  simp only [BetaDiagram.schur, BetaDiagram.matrix, Profile.schur, oneBeta_complete_eq_hh]

private theorem oneBeta_connected {n : ℕ} (P : Profile n) : (oneBeta P).Connected := by
  refine ⟨Nat.succ_pos _, fun i hi => ?_⟩
  let j : Fin n := ⟨i.val, by omega⟩
  change P.zeta i ≤ P.xi ⟨i.val + 1, hi⟩
  exact P.zeta_le_xi_succ j

private theorem oneBeta_coequal {n m : ℕ} (D : BetaDiagram (n + 1)) (E : BetaDiagram (m + 1))
    (hD : D.Connected) (h : D.schur = E.schur) :
    schurOf cohLetters D = schurOf cohLetters E ∧
      SkewCoframeRigidity.Coframe.span D = SkewCoframeRigidity.Coframe.span E ∧
      topQuotient D = topQuotient E := by
  have hn := congrArg MvPolynomial.totalDegree h
  rw [BetaDiagram.schur_totalDegree, BetaDiagram.schur_totalDegree] at hn
  have hnm : n = m := by omega
  subst m
  obtain ⟨hs, _, hsp, ht, _, _⟩ := coequal_data hD h
  exact ⟨by rw [← algebraMap_cohSchur, ← algebraMap_cohSchur, hs], hsp, ht⟩

/-- The two oriented beta ends of a bare source, retaining their actual positioned runs and
complete own wholes. -/
structure ActualOneCoframeEnds (F : Diagram) (d : ℕ+) (f : Lambda) where
  leftLabel : {l // l ∈ thickerRunLabels (cellProfile F).2 d}
  rightLabel : {l // l ∈ thickerRunLabels (cellProfile F).2 d}
  left_label : leftLabel.val = 0
  right_label : rightLabel.val = 2
  leftRank : ℕ
  rightRank : ℕ
  leftProfile : Profile leftRank
  rightProfile : Profile rightRank
  left_realizes : ∃ v, actualThickerRun F d leftLabel = translate v leftProfile.cells
  right_realizes : ∃ v, actualThickerRun F d rightLabel = translate v rightProfile.cells
  left_whole : leftProfile.schur = f
  right_whole : rightProfile.schur = f

/-- The entire reindexed board, compared with the actual original determinant. -/
def ActualOneBoard {a b : ℕ} (F : Diagram) (d : ℕ+) (A : Profile a) (B : Profile b) : Prop :=
  (oneCoframeBoard (oneBeta A) (oneBeta B)
    (SkewCoframeRigidity.Coframe.span (oneBeta A)) (d : ℕ)).det =
    schurOf cohLetters (oneBeta (cellProfile F).2)

set_option maxHeartbeats 1000000 in
private theorem actual_oneCoframeEnds {F : Diagram} {f : Lambda} (d : ℕ+)
    (hF : OwnerPureDiagonal F) (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (ha : (minimumRowSites (cellProfile F).2 d).card = 1)
    (hk : (thickerRunLabels (cellProfile F).2 d).card = 2)
    (hrep : thickerRunWholes F d = f ::ₘ f ::ₘ 0) :
    ∃ U : ActualOneCoframeEnds F d f, ActualOneBoard F d U.leftProfile U.rightProfile := by
  let n := (cellProfile F).1
  let P := (cellProfile F).2
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp ha
  have hlabels := two_thickerRunLabels hz hk
  let l : {l // l ∈ thickerRunLabels P d} := ⟨0, by rw [hlabels]; simp⟩
  let r : {l // l ∈ thickerRunLabels P d} := ⟨2, by rw [hlabels]; simp⟩
  obtain ⟨A, hAv, hAr⟩ := actualThickerRun_normalized hF.1 d l
  obtain ⟨B, hBv, hBr⟩ := actualThickerRun_normalized hF.1 d r
  let L := fun i => (runIndexEquiv l.property i).val
  let R := fun i => (runIndexEquiv r.property i).val
  have hLm : StrictMono L := rowSegmentIndex_strictMono (runRowsPred_bound l.property)
  have hRm : StrictMono R := rowSegmentIndex_strictMono (runRowsPred_bound r.property)
  have hLtest (j : Fin (n + 1)) : runLabel P d j = 0 ↔ j < z := by
    rw [runLabel_single hz]
    rcases lt_trichotomy j z with h | rfl | h
    · simp [h]
    · simp
    · simp [not_lt_of_gt h, ne_of_gt h]
  have hRtest (j : Fin (n + 1)) : runLabel P d j = 2 ↔ z < j := by
    rw [runLabel_single hz]
    rcases lt_trichotomy j z with h | rfl | h
    · simp [h, not_lt_of_gt h]
    · simp
    · simp [not_lt_of_gt h, ne_of_gt h, h]
  have hLl (i) : L i < z := (hLtest _).mp (runIndexEquiv l.property i).property
  have hRr (i) : z < R i := (hRtest _).mp (runIndexEquiv r.property i).property
  have hLs (j) (hj : j < z) : ∃ i, L i = j := by
    obtain ⟨i, hi⟩ := (runIndexEquiv l.property).surjective ⟨j, (hLtest j).mpr hj⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hRs (j) (hj : z < j) : ∃ i, R i = j := by
    obtain ⟨i, hi⟩ := (runIndexEquiv r.property).surjective ⟨j, (hRtest j).mpr hj⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  have hmin (i j : Fin (n + 1)) (hij : 0 < rawIndex P i j) : (d : ℤ) ≤ rawIndex P i j :=
    hd ▸ (min_positive_raw_index_spec P).2.2 i j hij
  have hzmem : z ∈ minimumRowSites P d := by rw [hz]; exact Finset.mem_singleton_self _
  have hzd : rawIndex P z z = (d : ℤ) := (Finset.mem_filter.mp hzmem).2
  have hleft : P.xi z = P.zeta (L (Fin.last _)) := by
    have hpos : 0 < z.val := by have hh := Fin.lt_def.mp (hLl 0); omega
    let g : Fin n := ⟨z.val - 1, by have := z.isLt; omega⟩
    have hgz : g.succ = z := Fin.ext (by dsimp [g]; omega)
    have hg : g.castSucc < z := by rw [← hgz]; exact Fin.castSucc_lt_succ
    obtain ⟨i, hi⟩ := hLs g.castSucc hg
    have hlast : L (Fin.last _) = g.castSucc := by
      apply le_antisymm
      · apply Fin.le_def.mpr
        have hh := Fin.lt_def.mp (hLl (Fin.last _))
        change (L (Fin.last _)).val ≤ z.val - 1
        omega
      · rw [← hi]
        exact hLm.monotone (Fin.le_last i)
    have hgap := zero_gap_next_to_minimum_row P hmin g (Or.inr (hgz.symm ▸ hzd))
    have hb := P.xi_succ_sub_zeta_castSucc g
    rw [hgap, hgz, ← hlast] at hb
    omega
  have hright : P.xi (R 0) = P.zeta z := by
    have hlt : z.val < n := by have hh := Fin.lt_def.mp (hRr 0); have hh' := (R 0).isLt; omega
    let g : Fin n := ⟨z.val, hlt⟩
    have hgz : g.castSucc = z := rfl
    have hg : z < g.succ := by rw [← hgz]; exact Fin.castSucc_lt_succ
    obtain ⟨i, hi⟩ := hRs g.succ hg
    have hfirst : R 0 = g.succ := by
      apply le_antisymm
      · rw [← hi]
        exact hRm.monotone (Fin.zero_le i)
      · apply Fin.le_def.mpr
        have hh := Fin.lt_def.mp (hRr 0)
        exact Nat.succ_le_of_lt hh
    have hgap := zero_gap_next_to_minimum_row P hmin g (Or.inl (hgz.symm ▸ hzd))
    have hb := P.xi_succ_sub_zeta_castSucc g
    rw [hgap, hgz, ← hfirst] at hb
    omega
  have hown (l : {l // l ∈ thickerRunLabels P d}) : cellSchur (actualThickerRun F d l) = f := by
    have hm : cellSchur (actualThickerRun F d l) ∈ thickerRunWholes F d :=
      Multiset.mem_map.mpr ⟨l, Finset.mem_def.mp (Finset.mem_attach (thickerRunLabels P d) l), rfl⟩
    simpa [hrep] using hm
  have hAw : A.schur = f := by
    obtain ⟨v, hv⟩ := hAv
    simpa only [hv, cellSchur_translate, cellSchur_cells] using hown l
  have hBw : B.schur = f := by
    obtain ⟨v, hv⟩ := hBv
    simpa only [hv, cellSchur_translate, cellSchur_cells] using hown r
  have hsp := (oneBeta_coequal (oneBeta B) (oneBeta A) (oneBeta_connected B)
    ((oneBeta_schur B).trans (hBw.trans (hAw.symm.trans (oneBeta_schur A).symm)))).2.1
  have hmat := oneCoframeBoard_eq_positioned_native (oneBeta P) (oneBeta A) (oneBeta B)
    L R z rfl hsp hLm hRm hLl hRr hleft hright hzd
    (fun i j => (hAr i j).symm) (fun i j => (hBr i j).symm)
  let e := Equiv.ofBijective (bareIndex L R z) (bareIndex_bijective L R z hLm hRm hLl hRr hLs hRs)
  have hmat' : (fullMatrixOf cohLetters (oneBeta P)).submatrix e e =
      oneCoframeBoard (oneBeta A) (oneBeta B) (SkewCoframeRigidity.Coframe.span (oneBeta A)) d :=
    hmat
  refine ⟨⟨l, r, rfl, rfl, _, _, A, B, hAv, hBv, hAw, hBw⟩, ?_⟩
  unfold ActualOneBoard
  rw [← hmat', Matrix.det_submatrix_equiv_self]
  rfl

set_option maxHeartbeats 1000000 in
/-- Exact normalized ONE observations at the actual repeated two-run entrance. The four
coframes come from the four produced uncontracted ends, the entire compensated equation
comes from the original positioned boards, and the product band is a consequence of that
equation and the low-letter support of the actual coframes (`ef85:q1full`, `ef85:q1tail`). -/
theorem pure_repeated_two_run_exact_normalized {F H : Diagram} {f : Lambda} (d : ℕ+)
    (hF : OwnerPureDiagonal F) (hH : IsConnectedSkew H) (hs : cellSchur F = cellSchur H)
    (hd : minPositiveRawIndex (cellProfile F).2 = (d : ℤ))
    (ha : (minimumRowSites (cellProfile F).2 d).card = 1)
    (hk : (thickerRunLabels (cellProfile F).2 d).card = 2)
    (hrep : thickerRunWholes F d = f ::ₘ f ::ₘ 0) :
    ∃ U : ActualOneCoframeEnds F d f, ∃ V : ActualOneCoframeEnds H d f,
      ActualOneBoard F d U.leftProfile U.rightProfile ∧
      ActualOneBoard H d V.leftProfile V.rightProfile ∧
      let A := oneBeta U.leftProfile
      let B := oneBeta U.rightProfile
      let A' := oneBeta V.leftProfile
      let B' := oneBeta V.rightProfile
      let N := SkewCoframeRigidity.Coframe.span A
      let S := coframe A.rotation + coframe B - coframe A'.rotation - coframe B'
      let P := coframe A.rotation * coframe B - coframe A'.rotation * coframe B'
      let h := SkewCoframeRigidity.UnitCase.normLetters
      (topQuotient A.rotation / cohLetters 0) * oneLetterResponse h (N + d) S =
        oneLetterResponse h (2 * N + d) P ∧
        (∀ j < N + (d : ℕ), P.coeff j = 0) ∧
        oneLetterResponse h (N + d) S = P.coeff (N + d) ∧ S.coeff d = 0 := by
  obtain ⟨hHpure, hdH, haH, hkH, hbag⟩ := pure_mate_run_inventory hF hH hs d hd
  obtain ⟨U, hUboard⟩ := actual_oneCoframeEnds d hF hd ha hk hrep
  obtain ⟨V, hVboard⟩ := actual_oneCoframeEnds d hHpure hdH (haH.symm.trans ha) (hkH.symm.trans hk)
    (hbag.symm.trans hrep)
  let A := oneBeta U.leftProfile
  let B := oneBeta U.rightProfile
  let A' := oneBeta V.leftProfile
  let B' := oneBeta V.rightProfile
  let N := SkewCoframeRigidity.Coframe.span A
  have hAc : A.Connected := oneBeta_connected _
  have hBc : B.Connected := oneBeta_connected _
  have hAc' : A'.Connected := oneBeta_connected _
  have hBc' : B'.Connected := oneBeta_connected _
  have hAf : A.schur = f := (oneBeta_schur _).trans U.left_whole
  have hBf : B.schur = f := (oneBeta_schur _).trans U.right_whole
  have hAf' : A'.schur = f := (oneBeta_schur _).trans V.left_whole
  have hBf' : B'.schur = f := (oneBeta_schur _).trans V.right_whole
  have hArot : A.rotation.schur = f := A.schur_rotation.trans hAf
  have hArot' : A'.rotation.schur = f := A'.schur_rotation.trans hAf'
  obtain ⟨hAcoh, hAAsp, _⟩ := oneBeta_coequal A A' hAc (hAf.trans hAf'.symm)
  obtain ⟨hBcoh, _, _⟩ := oneBeta_coequal B B' hBc (hBf.trans hBf'.symm)
  obtain ⟨_, hBsp, hBp⟩ := oneBeta_coequal B A.rotation hBc (hBf.trans hArot.symm)
  obtain ⟨_, hAsp', hAp'⟩ := oneBeta_coequal A'.rotation A.rotation hAc'.rotation
    (hArot'.trans hArot.symm)
  obtain ⟨_, hBsp', hBp'⟩ := oneBeta_coequal B' A.rotation hBc' (hBf'.trans hArot.symm)
  have hAN : SkewCoframeRigidity.Coframe.span A.rotation = N := span_rotation A
  have hBN : SkewCoframeRigidity.Coframe.span B = N := hBsp.trans hAN
  have hAN' : SkewCoframeRigidity.Coframe.span A'.rotation = N := hAsp'.trans hAN
  have hBN' : SkewCoframeRigidity.Coframe.span B' = N := hBsp'.trans hAN
  have hparent : (oneBeta (cellProfile F).2).schur = (oneBeta (cellProfile H).2).schur := by
    rw [oneBeta_schur, oneBeta_schur, ← cellSchur_of_isConnectedSkew hF.1,
      ← cellSchur_of_isConnectedSkew hH]
    exact hs
  have hparent' := (oneBeta_coequal (oneBeta (cellProfile F).2) (oneBeta (cellProfile H).2)
    (oneBeta_connected _) hparent).1
  have hVdet : (oneCoframeBoard A' B' (SkewCoframeRigidity.Coframe.span A') d).det =
      schurOf cohLetters (oneBeta (cellProfile H).2) := hVboard
  rw [← hAAsp] at hVdet
  have hUdet : (oneCoframeBoard A B N d).det =
      schurOf cohLetters (oneBeta (cellProfile F).2) := hUboard
  have hboards : (oneCoframeBoard A B N d).det = (oneCoframeBoard A' B' N d).det :=
    hUdet.trans (hparent'.trans hVdet.symm)
  have hprod : schurOf cohLetters A * schurOf cohLetters B =
      schurOf cohLetters A' * schurOf cohLetters B' := by rw [hAcoh, hBcoh]
  have hfull := normalized_one_coframe_full_of_native_boards A B A' B' hAc hBc hAc' hBc'
    hAN hBN hAN' hBN' hBp hAp' hBp' hprod hboards
  have hN : 0 < N := SkewCoframeRigidity.Coframe.span_pos A
  exact ⟨U, V, hUboard, hVboard, hfull,
    normalized_one_coframe_band_tail_of_full_eq A.rotation B A'.rotation B'
    hAN hBN hAN' hBN' hN hfull⟩

end OneBorder

end OneResponse

end

end SkewAreaInduction
