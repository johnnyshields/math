/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.RowCap.Basic

/-!
# Finite lifting of row-cap residues

The ordinary symmetric grading bounds the squared-index order of a polynomial.
The low-cost coefficient matrix therefore recovers a homogeneous quotient from
its truncated product. For a genuine residue, the resulting lift is the physical
row cap (`sc:row-cap-lift`).
-/

namespace SkewCoframeRigidity.RowCap

open SkewCofactorIndependence MvPolynomial
open scoped BigOperators

/-- The ordinary symmetric weight of the generator `h_j`. -/
def indexWeight (i : ℕ+) : ℤ := i.val

/-- The integer grading permits the zero and negative complete-entry conventions. -/
theorem complete_index_homogeneous (k : ℤ) :
    IsWeightedHomogeneous indexWeight (complete k) k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [complete_of_neg hk]
    exact isWeightedHomogeneous_zero ℚ indexWeight k
  · rw [complete_zero]
    exact isWeightedHomogeneous_one ℚ indexWeight
  · rw [complete_of_pos hk]
    have h := isWeightedHomogeneous_X ℚ indexWeight (⟨k.toNat, by omega⟩ : ℕ+)
    change IsWeightedHomogeneous indexWeight _ (k.toNat : ℤ) at h
    simpa only [Int.toNat_of_nonneg hk.le] using h

/-- The determinant's weight is independent of the permutation in its expansion. -/
theorem board_index_homogeneous {n : ℕ} (x y : Fin n → ℤ) :
    IsWeightedHomogeneous indexWeight (board x y).det ((∑ i, x i) - ∑ i, y i) := by
  classical
  rw [Matrix.det_apply]
  apply IsWeightedHomogeneous.sum
  intro σ _
  have h := IsWeightedHomogeneous.prod Finset.univ
    (fun i => complete (x (σ i) - y i)) (fun i => x (σ i) - y i)
    (fun i _ => complete_index_homogeneous _)
  rw [Finset.sum_sub_distrib, Equiv.sum_comp σ x] at h
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
  · simpa only [board, Matrix.of_apply, hs, one_smul] using h
  · simpa [board, hs] using h.neg

private theorem indexWeight_cast_nat (d : ℕ+ →₀ ℕ) :
    Finsupp.weight indexWeight d = (Finsupp.weight (fun i : ℕ+ => i.val) d : ℤ) := by
  simp only [Finsupp.weight_apply, Finsupp.sum, indexWeight, nsmul_eq_mul]
  push_cast
  rfl

/-- Every monomial's squared cost is at most the square of its ordinary weight. -/
theorem square_cost_le_indexWeight_sq (d : ℕ+ →₀ ℕ) :
    Finsupp.weight sqWeight d ≤ ((Finsupp.weight indexWeight d : ℤ) : ℝ) ^ 2 := by
  let W : ℝ := (Finsupp.weight indexWeight d : ℤ)
  have hW : W = ∑ i ∈ d.support, (d i : ℝ) * (i.val : ℝ) := by
    simp only [W, Finsupp.weight_apply, Finsupp.sum, indexWeight, nsmul_eq_mul]
    push_cast
    rfl
  have hi (i : ℕ+) (hd : i ∈ d.support) : (i.val : ℝ) ≤ W := by
    have h := Finsupp.le_weight_of_ne_zero (w := indexWeight)
      (fun j => show (0 : ℤ) ≤ (j.val : ℤ) by exact_mod_cast Nat.zero_le j.val)
      (Finsupp.mem_support_iff.mp hd)
    change (i.val : ℤ) ≤ Finsupp.weight indexWeight d at h
    change (i.val : ℝ) ≤ ((Finsupp.weight indexWeight d : ℤ) : ℝ)
    exact_mod_cast h
  change Finsupp.weight sqWeight d ≤ W ^ 2
  calc
    Finsupp.weight sqWeight d = ∑ i ∈ d.support, (d i : ℝ) * (i.val : ℝ) ^ 2 := by
      simp only [Finsupp.weight_apply, Finsupp.sum, sqWeight, Base.ConvexWeight.generatorWeight,
        Base.squareWeight, nsmul_eq_mul]
    _ ≤ ∑ i ∈ d.support, ((d i : ℝ) * (i.val : ℝ)) * W := by
      apply Finset.sum_le_sum
      intro i hd
      simpa only [pow_two, mul_assoc] using
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hi i hd) (Nat.cast_nonneg i.val))
          (Nat.cast_nonneg (d i)))
    _ = W ^ 2 := by rw [← Finset.sum_mul, ← hW, pow_two]

/-- A nonzero polynomial of ordinary symmetric weight `c` has order at most `c²`. -/
theorem leastWeight_le_indexWeight_sq {p : CompleteRing} {c : ℤ} (hp : p ≠ 0)
    (h : IsWeightedHomogeneous indexWeight p c) :
    Base.leastWeight sqWeight p ≤ (c : ℝ) ^ 2 := by
  obtain ⟨d, hd, hw⟩ := Base.exists_leastWeight_monomial (w := sqWeight) hp
  simpa only [hw, h hd] using square_cost_le_indexWeight_sq d

theorem monomialValuation_le_indexWeight_sq {p : CompleteRing} {c : ℤ} (hp : p ≠ 0)
    (h : IsWeightedHomogeneous indexWeight p c) :
    Base.monomialValuation sqWeight p ≤ (((c : ℝ) ^ 2 : ℝ) : WithTop ℝ) := by
  rw [Base.monomialValuation_eq_coe hp, WithTop.coe_le_coe]
  exact leastWeight_le_indexWeight_sq hp h

/-- A homogeneous factor shifts the grading when multiplying a polynomial. -/
theorem component_mul_of_homogeneous_left {g p : CompleteRing} {a : ℤ}
    (hg : IsWeightedHomogeneous indexWeight g a) (c : ℤ) :
    weightedHomogeneousComponent indexWeight (a + c) (g * p) =
      g * weightedHomogeneousComponent indexWeight c p := by
  classical
  ext d
  simp only [coeff_weightedHomogeneousComponent, coeff_mul]
  have weight_iff (uv : (ℕ+ →₀ ℕ) × (ℕ+ →₀ ℕ)) (huv : uv.1 + uv.2 = d)
      (hg' : g.coeff uv.1 ≠ 0) :
      Finsupp.weight indexWeight uv.2 = c ↔ Finsupp.weight indexWeight d = a + c := by
    rw [← huv, map_add, hg hg', add_left_cancel_iff]
  by_cases hd : Finsupp.weight indexWeight d = a + c
  · rw [ite_eq_left hd]
    apply Finset.sum_congr rfl
    intro uv huv
    by_cases hg' : g.coeff uv.1 = 0
    · simp [hg']
    · rw [ite_eq_left ((weight_iff uv (Finset.HasAntidiagonal.mem_antidiagonal.mp huv) hg').mpr hd)]
  · rw [ite_eq_right hd]
    symm
    apply Finset.sum_eq_zero
    intro uv huv
    by_cases hg' : g.coeff uv.1 = 0
    · simp [hg']
    · have he := weight_iff uv (Finset.HasAntidiagonal.mem_antidiagonal.mp huv) hg'
      rw [ite_eq_right (hd ∘ he.mp), mul_zero]

/-- The quotient of homogeneous polynomials, when polynomial, has the difference weight. -/
theorem homogeneous_quotient {g p r : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a)
    (hr : IsWeightedHomogeneous indexWeight r (a + c)) (h : r = g * p) :
    IsWeightedHomogeneous indexWeight p c := by
  have he : r = g * weightedHomogeneousComponent indexWeight c p := by
    rw [← hr.weightedHomogeneousComponent_same, h, component_mul_of_homogeneous_left hg]
  have hp : p = weightedHomogeneousComponent indexWeight c p :=
    mul_left_cancel₀ hg₀ (h.symm.trans he)
  rw [hp]
  exact weightedHomogeneousComponent_isWeightedHomogeneous _ _

/-- The order exceeds `T` exactly when every coefficient through cost `T` vanishes. -/
theorem valuation_above_iff_coeff_zero {p : CompleteRing} (T : ℝ) :
    (T : WithTop ℝ) < Base.monomialValuation sqWeight p ↔
      ∀ d, Finsupp.weight sqWeight d ≤ T → p.coeff d = 0 := by
  constructor
  · intro hv d hd
    by_contra h
    have hw : Base.monomialValuation sqWeight p ≤ (Finsupp.weight sqWeight d : WithTop ℝ) :=
      Finset.inf_le (mem_support_iff.mpr h)
    exact (not_lt_of_ge (hw.trans (WithTop.coe_le_coe.mpr hd))) hv
  · intro h
    by_cases hp : p = 0
    · simp [hp]
    obtain ⟨d, hd, hw⟩ := Base.exists_leastWeight_monomial (w := sqWeight) hp
    rw [Base.monomialValuation_eq_coe hp, WithTop.coe_lt_coe, ← hw]
    exact lt_of_not_ge fun hh => hd (h d hh)

/-- A monomial of one fixed ordinary symmetric weight. -/
abbrev WeightExponent (a : ℤ) := {d : ℕ+ →₀ ℕ // Finsupp.weight indexWeight d = a}

instance (a : ℤ) : Finite (WeightExponent a) := by
  let b := a.toNat
  have hb (d : WeightExponent a) : Finsupp.weight (fun i : ℕ+ => i.val) d.val ≤ b := by
    have he := congrArg Int.toNat ((indexWeight_cast_nat d.val).symm.trans d.property)
    change Finsupp.weight (fun i : ℕ+ => i.val) d.val = b at he
    exact he.le
  let index (i : Fin b) : ℕ+ := ⟨i.val + 1, Nat.succ_pos _⟩
  let encode (d : WeightExponent a) (i : Fin b) : Fin (b + 1) :=
    ⟨d.val (index i), Nat.lt_succ_of_le ((Finsupp.le_weight (fun j : ℕ+ => j.val)
      (Nat.ne_of_gt (index i).pos) d.val).trans (hb d))⟩
  apply Finite.of_injective encode
  intro d e h
  apply Subtype.ext
  ext i
  by_cases hi : i.val ≤ b
  · let j : Fin b := ⟨i.val - 1, by have := i.pos; omega⟩
    have hj : index j = i := Subtype.ext (by change i.val - 1 + 1 = i.val; have := i.pos; omega)
    have hej := congrArg Fin.val (congrFun h j)
    change d.val (index j) = e.val (index j) at hej
    simpa only [hj] using hej
  · have hz (f : WeightExponent a) : f.val i = 0 := by
      by_contra hne
      exact hi ((Finsupp.le_weight_of_ne_zero' (fun j : ℕ+ => j.val) hne).trans (hb f))
    rw [hz d, hz e]

noncomputable instance (a : ℤ) : Fintype (WeightExponent a) := Fintype.ofFinite _

/-- A row of the truncated system: a monomial at the specified weight and at cost at most `T`. -/
abbrev LowExponent (a : ℤ) (T : ℝ) :=
  {d : ℕ+ →₀ ℕ // Finsupp.weight indexWeight d = a ∧ Finsupp.weight sqWeight d ≤ T}

instance (a : ℤ) (T : ℝ) : Finite (LowExponent a T) :=
  Finite.of_injective (fun d : LowExponent a T => (⟨d.val, d.property.1⟩ : WeightExponent a))
    (fun _ _ h => Subtype.ext (congrArg (fun d : WeightExponent a => d.val) h))

noncomputable instance (a : ℤ) (T : ℝ) : Fintype (LowExponent a T) := Fintype.ofFinite _

/-- The low-cost coefficient projection, restricted to coordinates of the given weight. -/
noncomputable def lowCoordinates (a : ℤ) (T : ℝ) : CompleteRing →ₗ[ℚ] (LowExponent a T → ℚ) :=
  LinearMap.pi fun d => MvPolynomial.lcoeff ℚ d.val

theorem lowCoordinates_eq_zero_iff {a : ℤ} {T : ℝ} {p : CompleteRing}
    (hp : IsWeightedHomogeneous indexWeight p a) :
    lowCoordinates a T p = 0 ↔ (T : WithTop ℝ) < Base.monomialValuation sqWeight p := by
  rw [valuation_above_iff_coeff_zero]
  constructor
  · intro h d hd
    by_cases hw : Finsupp.weight indexWeight d = a
    · exact congrFun h (⟨d, hw, hd⟩ : LowExponent a T)
    · exact hp.coeff_eq_zero d hw
  · intro h
    funext d
    exact h d.val d.property.2

/-- Equal low-cost coordinates mean that the difference starts strictly above the cutoff. -/
theorem lowCoordinates_eq_iff {a : ℤ} {T : ℝ} {p q : CompleteRing}
    (hp : IsWeightedHomogeneous indexWeight p a) (hq : IsWeightedHomogeneous indexWeight q a) :
    lowCoordinates a T p = lowCoordinates a T q ↔
      (T : WithTop ℝ) < Base.monomialValuation sqWeight (p - q) := by
  rw [← lowCoordinates_eq_zero_iff (hp.sub hq), map_sub, sub_eq_zero]

/-- The cutoff through which multiplication by the own whole is still injectively visible. -/
noncomputable def liftThreshold (g : CompleteRing) (c : ℤ) : ℝ :=
  Base.leastWeight sqWeight g + (c : ℝ) ^ 2

private theorem eq_zero_of_mul_above_threshold {g p : CompleteRing} {c : ℤ} (hg : g ≠ 0)
    (hp : IsWeightedHomogeneous indexWeight p c)
    (h : (liftThreshold g c : WithTop ℝ) < Base.monomialValuation sqWeight (g * p)) : p = 0 := by
  by_contra hne
  rw [Base.monomialValuation_eq_coe (mul_ne_zero hg hne), Base.leastWeight_mul hg hne,
    WithTop.coe_lt_coe, liftThreshold] at h
  exact (not_lt_of_ge (add_le_add_right (leastWeight_le_indexWeight_sq hne hp) _)) h

/-- Two high representatives of one homogeneous residue class coincide. -/
theorem eq_of_high_representatives {g p q : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a) (hp : IsWeightedHomogeneous indexWeight p (a + c))
    (hq : IsWeightedHomogeneous indexWeight q (a + c)) (hdiv : g ∣ p - q)
    (hpν : (liftThreshold g c : WithTop ℝ) < Base.monomialValuation sqWeight p)
    (hqν : (liftThreshold g c : WithTop ℝ) < Base.monomialValuation sqWeight q) : p = q := by
  obtain ⟨s, hs⟩ := hdiv
  have hsν := (lt_min hpν hqν).trans_le (Base.monomialValuation_sub_ge sqWeight p q)
  rw [hs] at hsν
  have hz := eq_zero_of_mul_above_threshold hg₀ (homogeneous_quotient hg₀ hg (hp.sub hq) hs) hsν
  exact sub_eq_zero.mp (by rw [hs, hz, mul_zero])

/-- The polynomial with the given coefficients on the weight-`a` monomials. -/
noncomputable def weightPolynomial (a : ℤ) (v : WeightExponent a → ℚ) : CompleteRing :=
  ∑ d, monomial d.val (v d)

theorem weightPolynomial_homogeneous {a : ℤ} (v : WeightExponent a → ℚ) :
    IsWeightedHomogeneous indexWeight (weightPolynomial a v) a :=
  IsWeightedHomogeneous.sum _ _ _ (fun d _ => isWeightedHomogeneous_monomial _ _ _ d.property)

@[simp] theorem weightPolynomial_coeff {a : ℤ} (v : WeightExponent a → ℚ) (d : WeightExponent a) :
    (weightPolynomial a v).coeff d.val = v d := by
  classical
  rw [weightPolynomial, coeff_sum, Finset.sum_eq_single d]
  · simp
  · intro e _ he
    rw [coeff_monomial, ite_eq_right (fun h => he (Subtype.ext h))]
  · simp

theorem weightPolynomial_of_coeff {a : ℤ} {p : CompleteRing}
    (hp : IsWeightedHomogeneous indexWeight p a) :
    weightPolynomial a (fun d => p.coeff d.val) = p := by
  classical
  ext d
  by_cases hd : Finsupp.weight indexWeight d = a
  · exact weightPolynomial_coeff _ (⟨d, hd⟩ : WeightExponent a)
  · rw [hp.coeff_eq_zero d hd]
    exact (weightPolynomial_homogeneous _).coeff_eq_zero d hd

/-- The row indexed by `d` reads the coefficient `d` of the product with the own whole. -/
noncomputable def liftMatrix (g : CompleteRing) (a c : ℤ) :
    Matrix (LowExponent (a + c) (liftThreshold g c)) (WeightExponent c) ℚ :=
  fun d e => (g * monomial e.val 1).coeff d.val

theorem liftMatrix_mulVec (g : CompleteRing) (a c : ℤ) (v : WeightExponent c → ℚ) :
    (liftMatrix g a c).mulVec v =
      lowCoordinates (a + c) (liftThreshold g c) (g * weightPolynomial c v) := by
  classical
  funext d
  change (∑ e, (g * monomial e.val 1).coeff d.val * v e) =
    (g * ∑ e, monomial e.val (v e)).coeff d.val
  rw [Finset.mul_sum, coeff_sum]
  apply Finset.sum_congr rfl
  intro e _
  have hm : (monomial e.val (v e) : CompleteRing) = v e • monomial e.val (1 : ℚ) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, mul_smul_comm, coeff_smul, smul_eq_mul, mul_comm]

/-- The columns of the finite truncated product matrix are independent. -/
theorem liftMatrix_injective {g : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a) :
    Function.Injective (liftMatrix g a c).mulVec := by
  intro v w h
  simp only [liftMatrix_mulVec] at h
  have hz : lowCoordinates (a + c) (liftThreshold g c)
      (g * (weightPolynomial c v - weightPolynomial c w)) = 0 := by
    rw [mul_sub, map_sub, h, sub_self]
  have hp := (weightPolynomial_homogeneous v).sub (weightPolynomial_homogeneous w)
  have hν := (lowCoordinates_eq_zero_iff (hg.mul hp)).mp hz
  have he := sub_eq_zero.mp (eq_zero_of_mul_above_threshold hg₀ hp hν)
  funext d
  simpa only [weightPolynomial_coeff] using congrArg (fun p : CompleteRing => p.coeff d.val) he

/-- A solution cancels exactly the coefficients through the cutoff. -/
theorem liftMatrix_eq_iff {g r : CompleteRing} {a c : ℤ}
    (hg : IsWeightedHomogeneous indexWeight g a) (hr : IsWeightedHomogeneous indexWeight r (a + c))
    (v : WeightExponent c → ℚ) :
    (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r ↔
      (liftThreshold g c : WithTop ℝ) <
        Base.monomialValuation sqWeight (r - g * weightPolynomial c v) := by
  rw [liftMatrix_mulVec, eq_comm]
  exact lowCoordinates_eq_iff hr (hg.mul (weightPolynomial_homogeneous v))

/-- A high homogeneous representative supplies the unique solution to the residue system. -/
theorem liftMatrix_existsUnique_of_high {g r s : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a) (hr : IsWeightedHomogeneous indexWeight r (a + c))
    (hs : IsWeightedHomogeneous indexWeight s (a + c)) (hdiv : g ∣ r - s)
    (hν : (liftThreshold g c : WithTop ℝ) < Base.monomialValuation sqWeight s) :
    ∃! v : WeightExponent c → ℚ,
      (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r := by
  obtain ⟨f, hf⟩ := hdiv
  let v : WeightExponent c → ℚ := fun d => f.coeff d.val
  have hv : (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r := by
    apply (liftMatrix_eq_iff hg hr v).2
    have he : weightPolynomial c v = f :=
      weightPolynomial_of_coeff (homogeneous_quotient hg₀ hg (hr.sub hs) hf)
    rw [he, ← hf, sub_sub_cancel]
    exact hν
  exact ⟨v, hv, fun w hw => liftMatrix_injective hg₀ hg (hw.trans hv.symm)⟩

/-- Recover a high representative from a consistent finite system, without access to the cap. -/
noncomputable def residueLift (g r : CompleteRing) (a c : ℤ)
    (h : ∃ v : WeightExponent c → ℚ,
      (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r) : CompleteRing :=
  r - g * weightPolynomial c h.choose

/-- A consistent finite system gives a high homogeneous representative of the input residue. -/
theorem residueLift_spec {g r : CompleteRing} {a c : ℤ}
    (hg : IsWeightedHomogeneous indexWeight g a) (hr : IsWeightedHomogeneous indexWeight r (a + c))
    (h : ∃ v : WeightExponent c → ℚ,
      (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r) :
    IsWeightedHomogeneous indexWeight (residueLift g r a c h) (a + c) ∧
      g ∣ r - residueLift g r a c h ∧
      (liftThreshold g c : WithTop ℝ) <
        Base.monomialValuation sqWeight (residueLift g r a c h) := by
  unfold residueLift
  refine ⟨hr.sub (hg.mul (weightPolynomial_homogeneous _)), ?_,
    (liftMatrix_eq_iff hg hr _).mp h.choose_spec⟩
  exact ⟨weightPolynomial c h.choose, sub_sub_cancel _ _⟩

/-- The lift agrees with any high representative of the supplied homogeneous residue. -/
theorem residueLift_eq_of_high {g r s : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a) (hr : IsWeightedHomogeneous indexWeight r (a + c))
    (hs : IsWeightedHomogeneous indexWeight s (a + c)) (hdiv : g ∣ r - s)
    (hν : (liftThreshold g c : WithTop ℝ) < Base.monomialValuation sqWeight s)
    (h : ∃ v : WeightExponent c → ℚ,
      (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r) :
    residueLift g r a c h = s := by
  obtain ⟨hp, hpdiv, hpν⟩ := residueLift_spec hg hr h
  apply eq_of_high_representatives hg₀ hg hp hs _ hpν hν
  rw [show residueLift g r a c h - s = (r - s) - (r - residueLift g r a c h) by abel]
  exact dvd_sub hdiv hpdiv

/-- On a consistent homogeneous residue class the lift is independent of the representative. -/
theorem residueLift_congr {g r s : CompleteRing} {a c : ℤ} (hg₀ : g ≠ 0)
    (hg : IsWeightedHomogeneous indexWeight g a) (hr : IsWeightedHomogeneous indexWeight r (a + c))
    (hs : IsWeightedHomogeneous indexWeight s (a + c)) (hdiv : g ∣ r - s)
    (h : ∃ v : WeightExponent c → ℚ,
      (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) r)
    (h' : ∃ v : WeightExponent c → ℚ,
      (liftMatrix g a c).mulVec v = lowCoordinates (a + c) (liftThreshold g c) s) :
    residueLift g r a c h = residueLift g s a c h' := by
  obtain ⟨hp, hpdiv, hpν⟩ := residueLift_spec hg hs h'
  apply residueLift_eq_of_high hg₀ hg hr hp _ hpν h
  rw [show r - residueLift g s a c h' = (r - s) + (s - residueLift g s a c h') by abel]
  exact dvd_add hdiv hpdiv

namespace Flags

variable {n : ℕ} (J : Flags n)

/-- The ordinary symmetric weight of the native determinant. -/
def area : ℤ := (∑ i, J.x i) - ∑ i, J.y i

theorem whole_index_homogeneous : IsWeightedHomogeneous indexWeight J.whole J.area :=
  board_index_homogeneous J.x J.y

theorem cap_index_homogeneous (c : ℤ) :
    IsWeightedHomogeneous indexWeight (J.cap c) (J.area + c) := by
  have hy : (∑ i, capCols J.y c i) = (∑ i, J.y i) - c := by
    rw [Fin.sum_univ_succ (capCols J.y c), Fin.sum_univ_succ J.y]
    simp only [capCols, Fin.succ_ne_zero, ite_false, ite_true]
    ring
  have h := board_index_homogeneous J.x (capCols J.y c)
  rw [show (∑ i, J.x i) - ∑ i, capCols J.y c i = J.area + c by rw [hy, area]; ring] at h
  exact h

/-- A positive cap lies strictly above the cutoff in the residue-lifting system. -/
theorem cap_above_liftThreshold {c : ℤ} (hc : 0 < c) :
    (liftThreshold J.whole c : WithTop ℝ) < Base.monomialValuation sqWeight (J.cap c) := by
  rw [Base.monomialValuation_eq_coe (J.cap_ne_zero hc), WithTop.coe_lt_coe, liftThreshold,
    J.cap_cost hc, J.whole_cost, Fin.sum_univ_succ]
  simp only [J.y_zero, Int.cast_zero, sub_zero]
  nlinarith [mul_pos (Int.cast_pos.mpr hc : (0 : ℝ) < c)
    (Int.cast_pos.mpr J.x_zero_pos : (0 : ℝ) < J.x 0)]

/-- A genuine cap is the unique high representative of its homogeneous residue. -/
theorem cap_unique_high_representative {c : ℤ} (hc : 0 < c) {r : CompleteRing}
    (hdiv : J.whole ∣ r - J.cap c) :
    ∃! p : CompleteRing, IsWeightedHomogeneous indexWeight p (J.area + c) ∧
      J.whole ∣ r - p ∧
      (liftThreshold J.whole c : WithTop ℝ) < Base.monomialValuation sqWeight p := by
  have hcdeg := J.cap_index_homogeneous c
  have hcν := J.cap_above_liftThreshold hc
  refine ⟨J.cap c, ⟨hcdeg, hdiv, hcν⟩, ?_⟩
  rintro p ⟨hp, hpdiv, hpν⟩
  apply eq_of_high_representatives J.whole_ne_zero J.whole_index_homogeneous hp hcdeg _ hpν hcν
  rw [show p - J.cap c = (r - J.cap c) - (r - p) by abel]
  exact dvd_sub hdiv hpdiv

/-- Every homogeneous representative of a genuine cap residue gives a consistent system. -/
theorem cap_lift_existsUnique {c : ℤ} (hc : 0 < c) {r : CompleteRing}
    (hr : IsWeightedHomogeneous indexWeight r (J.area + c)) (hdiv : J.whole ∣ r - J.cap c) :
    ∃! v : WeightExponent c → ℚ,
      (liftMatrix J.whole J.area c).mulVec v =
        lowCoordinates (J.area + c) (liftThreshold J.whole c) r :=
  liftMatrix_existsUnique_of_high J.whole_ne_zero J.whole_index_homogeneous hr
    (J.cap_index_homogeneous c)
    hdiv (J.cap_above_liftThreshold hc)

/-- The lift computed from the own whole and the residue is the physical cap. -/
theorem residueLift_eq_cap {c : ℤ} (hc : 0 < c) {r : CompleteRing}
    (hr : IsWeightedHomogeneous indexWeight r (J.area + c)) (hdiv : J.whole ∣ r - J.cap c)
    (h : ∃ v : WeightExponent c → ℚ,
      (liftMatrix J.whole J.area c).mulVec v =
        lowCoordinates (J.area + c) (liftThreshold J.whole c) r) :
    residueLift J.whole r J.area c h = J.cap c :=
  residueLift_eq_of_high J.whole_ne_zero J.whole_index_homogeneous hr (J.cap_index_homogeneous c)
    hdiv (J.cap_above_liftThreshold hc) h

end Flags

end SkewCoframeRigidity.RowCap
