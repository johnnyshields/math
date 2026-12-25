/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Grids.Populations
import SkewExistenceAyb.Induction.Maximal

/-!
# The exact support divisor of a comparison

The setting of the appendix on exact support divisors: the ratio `R = U_B / U_A` of an arrow, its
divisor, the statements `prop:exact-grid` and `lem:smaller-grid`, the extension of a grid to the
terminal, and the reduction of `lem:smaller-grid` to two cases.

`prop:exact-grid` and `lem:smaller-grid` are **not** proved here.  They are stated as
`ExactGridStatement` and `SmallerGridStatement`.
-/

namespace SkewExistenceAyb.Grids

open SkewGluing SkewRestorationClock.Words SkewExistenceAyb.Classification
open SkewExistenceAyb.Induction PowerSeries Finset

variable {A B T : Diagram}

/-- The ratio `R = U_B / U_A` of the arrow `A → B`. -/
noncomputable def ratio (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) : PowerSeries HField :=
  mk (uA hB) * (mk (uA hA))⁻¹

/-- The divisor of the arrow `A → B`: the gcd of the support of `R - 1` through the true
terminal. -/
noncomputable def gridDivisor (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) : ℕ := by
  classical
  exact ((Icc 1 (span A)).filter fun i => coeff i (ratio hA hB) ≠ 0).gcd id

/-- **`prop:exact-grid`**, as a statement. -/
def ExactGridStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (hA : IsConnectedSkew A) (hB : IsConnectedSkew B),
    cellSchur A = cellSchur B → ¬IsTranslate A B → 1 < gridDivisor hA hB →
    2 * (span A / gridDivisor hA hB) ≤ N → CommonTemplate (gridDivisor hA hB) A B

/-- **`lem:smaller-grid`**, as a statement. -/
def SmallerGridStatement (N : ℕ) : Prop :=
  OrientedBelow N → ∀ (A B : Diagram) (h : IsNonrotationPair A B), span A < N →
    1 < gridDivisor h.left h.right → CommonTemplate (gridDivisor h.left h.right) A B

/-- `lem:smaller-grid` is the case of `prop:exact-grid` at spans below `N`. -/
theorem ExactGridStatement.smallerGrid {N : ℕ} (h : ExactGridStatement N) :
    SmallerGridStatement N := by
  intro hN A B hAB hsp hp
  refine h hN A B hAB.left hAB.right hAB.coequal hAB.not_same hp ?_
  calc 2 * (span A / gridDivisor hAB.left hAB.right) ≤ 2 * (span A / 2) := by
        exact Nat.mul_le_mul_left _ (Nat.div_le_div_left hp (by norm_num))
    _ ≤ span A := Nat.mul_div_le _ _
    _ ≤ N := hsp.le

theorem ratio_mul (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) :
    ratio hA hB * mk (uA hA) = mk (uA hB) := by
  rw [ratio, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  rw [constantCoeff_mk, uA_zero]
  exact one_ne_zero

theorem constantCoeff_ratio (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) :
    coeff 0 (ratio hA hB) = 1 := by
  rw [ratio, coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_inv, constantCoeff_mk,
    constantCoeff_mk, uA_zero, uA_zero, inv_one, mul_one]

/-- **A grid on the entire proper ratio extends to the terminal.** -/
theorem coeff_ratio_span_eq_zero (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) {p : ℕ} (hp : 0 < p) (hn : ¬p ∣ span A)
    (hgrid : ∀ i < span A, ¬p ∣ i → coeff i (ratio hA hB) = 0) :
    coeff (span A) (ratio hA hB) = 0 := by
  have hspan : span A = span B := (coequal_invariants hA hB h).1
  have hA' := isConnectedSkew_rotate hA
  have hB' := isConnectedSkew_rotate hB
  have heatmk : ∀ {D : Diagram} (hD : IsConnectedSkew D),
      mk (vA hD) = mk hK * mk (uA hD) := by
    intro D hD
    ext n
    rw [coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]
    change ∑ j ∈ range (n + 1), hK (n - j) * uA hD j = _
    rw [← sum_range_reflect (fun k => hK k * uA hD (n - k)) (n + 1)]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [show n + 1 - 1 - j = n - j by omega, show n - (n - j) = j by omega]
  -- the output convolution, from `eq:paired`
  set R' : PowerSeries HField := mk (uA hA') * (mk (uA hB'))⁻¹ with hR'
  have hout : mk (vA hA') = R' * mk (vA hB') := by
    have h1 : (mk (uA hB'))⁻¹ * mk (uA hB') = 1 := PowerSeries.inv_mul_cancel _ (by
      rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
    rw [heatmk, heatmk, hR']
    linear_combination (-(mk hK * mk (uA hA'))) * h1
  have hRR' : ∀ i ≤ span A, coeff i (ratio hA hB) = coeff i R' := fun i hi =>
    paired_ratio hA hB h hi
  refine coeff_ratio_terminal_eq_zero hp hn (ratio hA hB) (mk (uA hA)) (mk (uA hB))
    (mk (vA hA')) (mk (vA hB')) hgrid (by rw [coeff_mk, uA_zero]) (ratio_mul hA hB).symm
    (fun d hd => ?_) (by rw [coeff_mk, vA_zero]) (fun k hk => ?_) (fun l hl => ?_)
  · rw [hout, coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    rw [hRR' x.1 (by omega)]
  -- complementary supports
  all_goals rw [coeff_mk, coeff_mk]
  · have hne : k * p ≠ span A := fun c => hn (c ▸ dvd_mul_left _ _)
    by_cases h0 : uA hB (span A - k * p) = 0
    · rw [h0, zero_mul]
    have hm := uA_ne_zero_iff hB |>.1 h0
    rw [vA_test hB' ((mem_boundaryX_rotate hB).2 ⟨by omega, by
      rwa [← hspan]⟩) (by rw [span_rotate]; omega), mul_zero]
  · have hne : l * p ≠ span A := fun c => hn (c ▸ dvd_mul_left _ _)
    by_cases h0 : uA hA (span A - l * p) = 0
    · rw [h0, zero_mul]
    have hm := uA_ne_zero_iff hA |>.1 h0
    rw [vA_test hA' ((mem_boundaryX_rotate hA).2 ⟨hl, hm⟩) (by rw [span_rotate]; omega),
      mul_zero]

/-- A nonliteral arrow has its first nonzero ratio coefficient at its lag, below the span. -/
theorem exists_first_coeff_ratio (hA : IsConnectedSkew A) (hB : IsConnectedSkew B)
    (h : cellSchur A = cellSchur B) (hne : ¬IsTranslate A B) :
    ∃ D, 0 < D ∧ D < span A ∧ coeff D (ratio hA hB) ≠ 0 ∧ uA hB D ≠ uA hA D ∧
      ∀ i < D, uA hB i = uA hA i := by
  obtain ⟨D, D0, DN, hD, hlt⟩ := exists_lag hA hB h hne
  refine ⟨D, D0, DN, fun c => hD ?_, hD, hlt⟩
  have key : ∀ i, 0 < i → (∀ j, 0 < j → j < i → coeff j (ratio hA hB) = 0) →
      uA hB i = coeff i (ratio hA hB) + uA hA i := by
    intro i i0 hz
    have e := congrArg (coeff i) (ratio_mul hA hB)
    rw [coeff_mul, coeff_mk, sum_eq_add (i, 0) (0, i)] at e
    · rw [← e, coeff_mk, coeff_mk, uA_zero, mul_one, constantCoeff_ratio, one_mul]
    · simp [i0.ne']
    · rintro ⟨x, y⟩ hx ⟨h1, h2⟩
      rw [HasAntidiagonal.mem_antidiagonal] at hx
      have hx0 : x ≠ 0 := fun c => h2 (by simp [c, show y = i by omega])
      have hxi : x ≠ i := fun c => h1 (by simp [c, show y = 0 by omega])
      rw [hz x (by omega) (by omega), zero_mul]
    · simp
    · simp
  have hlow : ∀ i, 0 < i → i < D → coeff i (ratio hA hB) = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro i0 iD
      have e := key i i0 fun j j0 ji => ih j ji j0 (by omega)
      rw [hlt i iD] at e
      exact right_eq_add.1 e
  have e := key D D0 hlow
  rw [c, zero_add] at e
  exact e

/-- The divisor of a nonliteral arrow divides its lag, hence is positive and at most the lag. -/
theorem gridDivisor_dvd {hA : IsConnectedSkew A} {hB : IsConnectedSkew B} {i : ℕ} (i0 : 0 < i)
    (iN : i ≤ span A) (hi : coeff i (ratio hA hB) ≠ 0) : gridDivisor hA hB ∣ i := by
  classical
  exact Finset.gcd_dvd (f := id) (mem_filter.2 ⟨mem_Icc.2 ⟨i0, iN⟩, hi⟩)

theorem dvd_gridDivisor {hA : IsConnectedSkew A} {hB : IsConnectedSkew B} {f : ℕ}
    (h : ∀ i ≤ span A, coeff i (ratio hA hB) ≠ 0 → f ∣ i) : f ∣ gridDivisor hA hB := by
  classical
  refine Finset.dvd_gcd fun i hi => ?_
  obtain ⟨hi, h0⟩ := mem_filter.1 hi
  exact h i (mem_Icc.1 hi).2 h0

/-- **A common template divides the divisor** (`lem:port-quotient` through the terminal).
Conditional on three statements of the companion paper. -/
theorem dvd_gridDivisor_of_commonTemplate (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) (hA : IsConnectedSkew A) (hT : IsConnectedSkew T)
    (h : cellSchur A = cellSchur T) {f : ℕ} (hf : 2 ≤ f) (hfA : f ≤ span A / 2)
    (ht : CommonTemplate f A T) : f ∣ gridDivisor hA hT := by
  obtain ⟨χ, hχ, hch, hper⟩ := ht.exists_chart hA hf hfA
  obtain ⟨E, -, -, hco, hχ', hch'⟩ := exists_outer hP hfix hfaith hA hT h hχ hch hper ht
  have f0 : f ≠ 0 := by omega
  obtain ⟨-, S, -, hS, -⟩ := portQuotient_of_charts (χ' := ⟨E, χ.ω⟩) hP hfaith hA hT hχ hχ'
    rfl hch hch' h hper f0
  -- below the span the ratio is `S (z ^ f)`
  have hR : ∀ i < span A, coeff i (ratio hA hT) = coeff i (expand f f0 S) := by
    have hdvd : (X : PowerSeries HField) ^ span A ∣ ratio hA hT - expand f f0 S := by
      have h1 : (X : PowerSeries HField) ^ span A ∣
          (ratio hA hT - expand f f0 S) * mk (uA hA) := by
        rw [X_pow_dvd_iff]
        intro k hk
        rw [sub_mul, ratio_mul, map_sub, coeff_mk, hS k hk, sub_self]
      have h2 : mk (uA hA) * (mk (uA hA))⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by
        rw [constantCoeff_mk, uA_zero]; exact one_ne_zero)
      have := h1.mul_right (mk (uA hA))⁻¹
      rwa [mul_assoc, h2, mul_one] at this
    intro i hi
    have := X_pow_dvd_iff.1 hdvd i hi
    rwa [map_sub, sub_eq_zero] at this
  have hgrid : ∀ i < span A, ¬f ∣ i → coeff i (ratio hA hT) = 0 := fun i hi hfi => by
    rw [hR i hi, coeff_expand_of_not_dvd f f0 S hfi]
  refine dvd_gridDivisor fun i hi h0 => ?_
  by_contra hfi
  rcases hi.lt_or_eq with hi | rfl
  · exact h0 (hgrid i hi hfi)
  · exact h0 (coeff_ratio_span_eq_zero hA hT h (by omega) hfi hgrid)

/-- **The end of the earlier case of `lem:smaller-grid`**: a common template at any multiple of
the divisor is a common template at the divisor. -/
theorem commonTemplate_gridDivisor_of_multiple (hP : PitchStatement)
    (hfix : FixedInnerMarkStatement) (hfaith : FaithfulCompositionStatement)
    (hA : IsConnectedSkew A) (hB : IsConnectedSkew B) (h : cellSchur A = cellSchur B)
    (hp : 1 < gridDivisor hA hB) {d : ℕ} (hd : gridDivisor hA hB ∣ d) (d0 : 0 < d)
    (hdA : d ≤ span A / 2) (ht : CommonTemplate d A B) :
    CommonTemplate (gridDivisor hA hB) A B := by
  have h2 : 2 ≤ d := le_trans hp (Nat.le_of_dvd d0 hd)
  rwa [Nat.dvd_antisymm hd (dvd_gridDivisor_of_commonTemplate hP hfix hfaith hA hB h h2 hdA ht)]

/-- **`lem:smaller-grid` reduced to two cases.**  Under `E_{<N}` and the three cited statements, a
nonrotation arrow of span below `N` has a common template at its divisor `p`, unless the oriented
witness has a pitch `f` of one of two kinds: aligned with `f` a proper divisor of `p` (the later
case, where the outers have to be doubled), or turned with `p < f` (the earlier case). -/
theorem smallerGrid_cases (hP : PitchStatement) (hfix : FixedInnerMarkStatement)
    (hfaith : FaithfulCompositionStatement) {N : ℕ} (hN : OrientedBelow N)
    (h : IsNonrotationPair A B) (hsp : span A < N) :
    CommonTemplate (gridDivisor h.left h.right) A B ∨
      (∃ f, 2 ≤ f ∧ f < gridDivisor h.left h.right ∧ f ∣ gridDivisor h.left h.right ∧
        f ≤ span A / 2 ∧ CommonTemplate f A B ∧ LagLt h.left (isConnectedSkew_rotate h.right) f) ∨
      ∃ f, gridDivisor h.left h.right < f ∧ f ≤ span A / 2 ∧ CommonTemplate f A (rotate B) ∧
        LagLt h.left h.right f := by
  obtain ⟨T, hT, f, hTB, hf, hfA, ht, hlag⟩ := hN (span A) hsp A B h rfl
  rcases hTB with rfl | rfl
  · have hdvd := dvd_gridDivisor_of_commonTemplate hP hfix hfaith h.left h.right h.coequal hf
      hfA ht
    obtain ⟨D, D0, DN, hD, -⟩ := exists_first_coeff_ratio h.left h.right h.coequal h.not_same
    have p0 : 0 < gridDivisor h.left h.right :=
      Nat.pos_of_dvd_of_pos (gridDivisor_dvd D0 DN.le hD) D0
    rcases (Nat.le_of_dvd p0 hdvd).lt_or_eq with lt | eq
    · exact Or.inr (Or.inl ⟨f, hf, lt, hdvd, hfA, ht, hlag⟩)
    · exact Or.inl (eq ▸ ht)
  · refine Or.inr (Or.inr ?_)
    have hlag' : LagLt h.left h.right f := by
      obtain ⟨i, hi, hne⟩ := hlag
      have e : uA (isConnectedSkew_rotate hT) = uA h.right :=
        (by
          have key : ∀ (C : Diagram) (hC : IsConnectedSkew C), C = B → uA hC = uA h.right := by
            rintro C hC rfl
            rfl
          exact key _ _ SkewGluing.rotate_rotate)
      exact ⟨i, hi, e ▸ hne⟩
    refine ⟨f, ?_, hfA, ht, hlag'⟩
    obtain ⟨D, D0, DN, hD, -, hlt⟩ :=
      exists_first_coeff_ratio h.left h.right h.coequal h.not_same
    obtain ⟨i, hi, hne⟩ := hlag'
    have hDi : D ≤ i := le_of_not_gt fun c => hne (hlt i c)
    exact (Nat.le_of_dvd D0 (gridDivisor_dvd D0 DN.le hD)).trans_lt (hDi.trans_lt hi)

end SkewExistenceAyb.Grids
