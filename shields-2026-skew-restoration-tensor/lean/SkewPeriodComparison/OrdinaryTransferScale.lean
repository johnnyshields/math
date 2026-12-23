-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/OrdinaryTransferScale.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/OrdinaryTransferScale.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/OrdinaryTransferScale.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryTransfer

/-!
# The normalization scale of ordinary row transfer

For `lem:ordinary-transfer`, compare the fresh top coefficient in the first two
row powers. In the finite board that entry is unique; its increment sees both
cap cofactors and the middle determinant. The ratio gives the row-power scale,
which is the modified-map covariance scale divided by the row normalizer.
-/

namespace SkewPeriodComparison.OrdinaryTransfer

open SkewGluing SkewGluing.MarkedInner SkewMarkedFactor SkewRibbonPeriod Matrix MvPolynomial
open scoped BigOperators Matrix

noncomputable section

private abbrev F := FractionRing Lambda
private abbrev emb : Lambda →+* F := algebraMap Lambda F

private theorem hallGen_eq_hh (b : ℤ) : hallGen (R := ℚ) b = hh b := by
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · rw [hallGen_of_neg hb, hh_of_neg hb]
  · simp [hallGen]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hallGen_coe, hh_pnat]

private def pivotShift (a : ℕ+) : Lambda →ₐ[ℚ] Lambda :=
  aeval fun i => X i + if i = a then 1 else 0

private theorem pivotShift_below {a : ℕ+} {P : Lambda} (hP : IsBelow (a : ℕ) P) :
    pivotShift a P = P := by
  have he : aeval (X (R := ℚ) (σ := ℕ+)) = AlgHom.id ℚ Lambda := by
    apply MvPolynomial.algHom_ext
    intro i
    simp
  calc
    pivotShift a P = aeval (X (R := ℚ) (σ := ℕ+)) P := by
      apply aeval_congr_supported _ hP
      intro i hi
      have hne : i ≠ a := by
        intro e
        change (i : ℕ) < (a : ℕ) at hi
        exact (lt_irrefl _ (e ▸ hi)).elim
      simp [hne]
    _ = P := DFunLike.congr_fun he P

private theorem pivotShift_hh (a : ℕ+) (b : ℤ) :
    pivotShift a (hh b) = hh b + if b = ((a : ℕ) : ℤ) then 1 else 0 := by
  have ha : (0 : ℤ) < (a : ℕ) := by exact_mod_cast a.pos
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · simp [hh_of_neg hb, show b ≠ ((a : ℕ) : ℤ) by omega]
  · simp [show (0 : ℤ) ≠ ((a : ℕ) : ℤ) by omega]
  · let j : ℕ+ := ⟨b.toNat, by omega⟩
    have hj : ((j : ℕ) : ℤ) = b := Int.toNat_of_nonneg hb.le
    rw [← hj, hh_pnat, pivotShift, aeval_X]
    by_cases h : j = a
    · simp [h]
    · have hh : ((j : ℕ) : ℤ) ≠ ((a : ℕ) : ℤ) := by
        intro eq
        exact h (PNat.eq (Int.natCast_inj.mp eq))
      simp [h, hh]

private def rowPivot {ω : MarkedInner} (hω : ω.IsLegal) (n : ℕ) : ℕ+ :=
  pv (periodPNat ω hω) ω.width ⟨n + 1, Nat.succ_pos n⟩

private theorem rowPivot_val {ω : MarkedInner} (hω : ω.IsLegal) (n : ℕ) :
    (rowPivot hω n : ℕ) = (n + 1) * ω.period.toNat + ω.width := by
  let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  change ((pv (periodPNat ω hω) ω.width j : ℕ+) : ℕ) = _
  exact (pv_coe (periodPNat ω hω) ω.width j).trans
    (congrArg (fun q : ℕ => (n + 1) * q + ω.width) (periodPNat_coe hω))

private theorem rowPivot_span {ω : MarkedInner} (hω : ω.IsLegalNonempty) (n : ℕ) :
    span (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))) = (rowPivot hω.1 n : ℕ) := by
  have hD : IsConnectedSkew (rowCells 0 ((n + 1 : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by omega)
  have hs : span (rowCells 0 ((n + 1 : ℕ) : ℤ)) = n + 1 := by simp [span_rowCells]
  apply Int.natCast_inj.mp
  rw [span_compose hD hω.1, hs, rowPivot_val]
  push_cast
  rw [hω.1.period_toNat_cast]

private theorem pivotShift_row_coeff {ω : MarkedInner} (hω : ω.IsLegalNonempty) (n : ℕ) :
    let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
    let A := normalizerRow ω
    let b := (ordinaryRowPowerSeries ω).coeff (n + 1)
    A ^ n * (pivotShift (rowPivot hω.1 n) b - b) = ooGamma ω hω.1 j := by
  let j : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
  let A := normalizerRow ω
  let b := (ordinaryRowPowerSeries ω).coeff (n + 1)
  let a := rowPivot hω.1 n
  change A ^ n * (pivotShift a b - b) = ooGamma ω hω.1 j
  have hp : ω.width < ω.period.toNat := by
    have h : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  have hpa : ω.period.toNat ≤ (a : ℕ) := by
    rw [rowPivot_val]
    have h := Nat.mul_le_mul_right ω.period.toNat (show 1 ≤ n + 1 by omega)
    simpa only [one_mul] using h.trans (Nat.le_add_right _ _)
  have hA : IsBelow (a : ℕ) A := by
    apply supported_mono _ (cellSchur_mem_smallGens hω.1.isSkew_W)
    intro k hk
    exact (show (k : ℕ) ≤ ω.width from hk).trans_lt (hp.trans_le hpa)
  have hcomp : compositionMap ω (X j) = A ^ n * b := by
    rw [compositionMap_X, modifiedGen, rowComposite_eq]
    change A ^ (n + 1 - 1) * cellSchur (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))) = _
    rw [Nat.add_sub_cancel]
    have hb : b = cellSchur (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ))) := by
      change (ordinaryRowPowerSeries ω).coeff (n + 1) = _
      simp only [ordinaryRowPowerSeries, PowerSeries.coeff_mk, ite_eq_right (Nat.succ_ne_zero n)]
    rw [hb]
  obtain ⟨d, hd, he, -, hg⟩ := ooGamma_spec hω.1 j
  change IsBelow (a : ℕ) d at hd
  change compositionMap ω (X j) = ooGamma ω hω.1 j * X a + d at he
  have hg' : IsBelow (a : ℕ) (ooGamma ω hω.1 j) :=
    supported_mono (fun _ hk => lt_of_lt_of_le hk hpa) hg
  have hs := congrArg (pivotShift a) he
  rw [hcomp, map_mul, map_pow, pivotShift_below hA, map_add, map_mul,
    pivotShift_below hg', pivotShift_below hd] at hs
  have hX : pivotShift a (X a) = X a + 1 := by simp [pivotShift]
  rw [hX] at hs
  rw [hcomp] at he
  linear_combination hs - he

private theorem betaRow_le {p w v r d n : ℕ} (B : FinalBetaCut p w v r (Fin d))
    (x : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) :
    B.betaRow n x ≤ ((n : ℤ) + 1) * p + w := by
  rcases x with (⟨i, j⟩ | (i | i))
  · have hi : (i.val : ℤ) + 1 ≤ n := by have := i.isLt; omega
    have hM := mul_le_mul_of_nonneg_right hi (show (0 : ℤ) ≤ p by positivity)
    have hj := (B.leftBulk.bulkRows j).isLt
    change ((i.val : ℤ) + 1) * p + (B.leftBulk.bulkRows j).val ≤ _
    linarith
  · have hi := (B.rightRows i).isLt
    change ((n : ℤ) + 1) * p + (B.rightRows i).val ≤ _
    omega
  · have hi := (B.leftBulk.leftRows i).isLt
    have hn := mul_nonneg (show (0 : ℤ) ≤ n by positivity) (show (0 : ℤ) ≤ p by positivity)
    change ((B.leftBulk.leftRows i).val : ℤ) ≤ _
    linarith

private theorem betaRow_top {p w v r d n : ℕ} (B : FinalBetaCut p w v r (Fin d))
    (hRr : StrictAnti B.rightRows) {i₀ : Fin (r + 1)} (hi₀ : (B.rightRows i₀).val = w)
    (x : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) :
    B.betaRow n x = ((n : ℤ) + 1) * p + w ↔ x = .inr (.inl i₀) := by
  rcases x with (⟨i, j⟩ | (i | i))
  · have hi : (i.val : ℤ) + 1 ≤ n := by have := i.isLt; omega
    have hM := mul_le_mul_of_nonneg_right hi (show (0 : ℤ) ≤ p by positivity)
    have hj := (B.leftBulk.bulkRows j).isLt
    have hh : B.betaRow n (.inl (i, j)) < ((n : ℤ) + 1) * p + w := by
      change ((i.val : ℤ) + 1) * p + (B.leftBulk.bulkRows j).val < _
      linarith
    simp [hh.ne]
  · change ((n : ℤ) + 1) * p + (B.rightRows i).val = _ ↔ _
    simp only [Sum.inr.injEq, Sum.inl.injEq]
    constructor
    · intro e
      apply hRr.injective
      apply Fin.ext
      omega
    · rintro rfl
      omega
  · have hi := (B.leftBulk.leftRows i).isLt
    have hn := mul_nonneg (show (0 : ℤ) ≤ n by positivity) (show (0 : ℤ) ≤ p by positivity)
    have hh : B.betaRow n (.inr (.inr i)) < ((n : ℤ) + 1) * p + w := by
      change ((B.leftBulk.leftRows i).val : ℤ) < _
      linarith
    simp [hh.ne]

private def leftCol {n d v r : ℕ} (j : Fin (v + 1)) :
    (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v) :=
  .inr (Fin.cases (.inl 0) Sum.inr j)

private theorem betaCol_nonneg {p w v r d n : ℕ} (B : FinalBetaCut p w v r (Fin d))
    (x : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) : 0 ≤ B.betaCol n x := by
  rcases x with (⟨i, j⟩ | (i | i))
  · change 0 ≤ ((i.val : ℤ) + 1) * p + (B.leftBulk.bulkCols j).val
    positivity
  · refine Fin.cases ?_ (fun j => ?_) i
    · change 0 ≤ ((B.leftBulk.leftCols 0).val : ℤ)
      positivity
    · change 0 ≤ ((n : ℤ) + 1) * p + (B.rightCols j).val
      positivity
  · change 0 ≤ ((B.leftBulk.leftCols i.succ).val : ℤ)
    positivity

private theorem leftCol_of_betaCol_zero {p w v r d n : ℕ} (B : FinalBetaCut p w v r (Fin d))
    (hp : 0 < p) {x : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)}
    (hx : B.betaCol n x = 0) :
    ∃ j : Fin (v + 1), x = leftCol j ∧ (B.leftBulk.leftCols j).val = 0 := by
  rcases x with (⟨i, j⟩ | (i | i))
  · have he : 0 < B.betaCol n (.inl (i, j)) := by
      change 0 < ((i.val : ℤ) + 1) * p + (B.leftBulk.bulkCols j).val
      positivity
    exact (he.ne' hx).elim
  · refine Fin.cases (fun hx => ?_) (fun j hx => ?_) i hx
    · exact ⟨0, rfl, Int.natCast_eq_zero.mp hx⟩
    · have he : 0 < B.betaCol n (.inr (.inl j.succ)) := by
        change 0 < ((n : ℤ) + 1) * p + (B.rightCols j).val
        positivity
      exact (he.ne' hx).elim
  · exact ⟨i.succ, rfl, Int.natCast_eq_zero.mp hx⟩

private theorem betaCol_zero_iff {p w v r d n : ℕ} (B : FinalBetaCut p w v r (Fin d))
    (hp : 0 < p) (hLc : StrictAnti B.leftBulk.leftCols)
    {j₀ : Fin (v + 1)} (hj₀ : (B.leftBulk.leftCols j₀).val = 0)
    (x : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) :
    B.betaCol n x = 0 ↔ x = leftCol j₀ := by
  constructor
  · intro hx
    obtain ⟨j, rfl, hj⟩ := leftCol_of_betaCol_zero B hp hx
    have e := hLc.injective (Fin.ext (hj.trans hj₀.symm))
    rw [e]
  · rintro rfl
    revert hj₀
    refine Fin.cases (fun h => ?_) (fun j h => ?_) j₀
    · change ((B.leftBulk.leftCols 0).val : ℤ) = 0
      exact_mod_cast h
    · change ((B.leftBulk.leftCols j.succ).val : ℤ) = 0
      exact_mod_cast h

private theorem pivot_in_cut {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hrow : Set.range (B.betaRow 0) = Set.range (cellProfile (ω.compose (rowCells 0 1))).2.xi)
    (hcol : Set.range (B.betaCol 0) = Set.range (cellProfile (ω.compose (rowCells 0 1))).2.zeta) :
    (∃ i : Fin (r + 1), (B.rightRows i).val = ω.width) ∧
    ∃ j : Fin (v + 1), (B.leftBulk.leftCols j).val = 0 := by
  let D := ω.compose (rowCells 0 1)
  have hD : IsConnectedSkew D := hω.1.isConnectedSkew_compose (isConnectedSkew_rowCells (by decide))
  have hsp : (span D : ℤ) = (ω.period.toNat : ℤ) + ω.width := by
    change (span (ω.compose (rowCells 0 ((0 + 1 : ℕ) : ℤ))) : ℤ) = _
    rw [rowPivot_span hω, rowPivot_val]
    simp
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  constructor
  · have hm : (span D : ℤ) ∈ Set.range (B.betaRow 0) := by
      rw [hrow, span_eq_xi_zero hD]
      exact ⟨0, rfl⟩
    obtain ⟨i, hi⟩ := hm
    rcases i with (⟨i, _⟩ | (i | i))
    · exact Fin.elim0 i
    · refine ⟨i, ?_⟩
      change ((0 : ℤ) + 1) * (ω.period.toNat : ℤ) + (B.rightRows i).val = _ at hi
      omega
    · have hlt := (B.leftBulk.leftRows i).isLt
      change ((B.leftBulk.leftRows i).val : ℤ) = _ at hi
      omega
  · have hm : (0 : ℤ) ∈ Set.range (B.betaCol 0) := by
      rw [hcol]
      exact ⟨_, (cellProfile D).2.zeta_last⟩
    obtain ⟨x, hx⟩ := hm
    obtain ⟨j, _, hj⟩ := leftCol_of_betaCol_zero B hp hx
    exact ⟨j, hj⟩

private def crossBump {v r : ℕ} (i₀ : Fin (r + 1)) (j₀ : Fin (v + 1))
    (n : ℕ) : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries F) :=
  fun i j => PowerSeries.monomial n (if i = i₀ ∧ j = j₀ then 1 else 0)

set_option maxHeartbeats 1200000 in
private theorem board_shift {p w v r d n : ℕ} (B : FinalBetaCut p w v r (Fin d)) (hp : 0 < p)
    (hRr : StrictAnti B.rightRows) (hLc : StrictAnti B.leftBulk.leftCols)
    {i₀ : Fin (r + 1)} (hi₀ : (B.rightRows i₀).val = w)
    {j₀ : Fin (v + 1)} (hj₀ : (B.leftBulk.leftCols j₀).val = 0)
    (a : ℕ+) (ha : ((a : ℕ) : ℤ) = ((n : ℤ) + 1) * p + w) :
    let h := fun b => emb (hh b)
    Matrix.of (fun i j => emb (pivotShift a (hh (B.betaRow n i - B.betaCol n j)))) =
      twoCapBoard (B.leftBulk.left h) (B.right h) (B.leftBulk.bulk h)
        (B.leftBulk.incoming h) (B.outgoingSymbol h) (B.crossSymbol h + crossBump i₀ j₀ n) n := by
  let h := fun b => emb (hh b)
  have hz (b : ℤ) (hb : b < 0) : h b = 0 := by simp [h, hh_of_neg hb]
  let T (C : Matrix (Fin (r + 1)) (Fin (v + 1)) (PowerSeries F)) :=
    twoCapBoard (B.leftBulk.left h) (B.right h) (B.leftBulk.bulk h)
      (B.leftBulk.incoming h) (B.outgoingSymbol h) C n
  let C := B.crossSymbol h
  change _ = T (C + crossBump i₀ j₀ n)
  have diff (x y : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) :
      B.betaRow n x - B.betaCol n y = ((a : ℕ) : ℤ) ↔
      x = .inr (.inl i₀) ∧ y = leftCol j₀ := by
    rw [ha, ← betaRow_top B hRr hi₀, ← betaCol_zero_iff B hp hLc hj₀]
    have hr := betaRow_le B x
    have hc := betaCol_nonneg B y
    omega
  have hchange (x y : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) :
      T (C + crossBump i₀ j₀ n) x y = T C x y +
        (if x = .inr (.inl i₀) ∧ y = leftCol j₀ then 1 else 0) := by
    rcases x with (x | (i | i)) <;> rcases y with (y | (j | j))
    · simp [T, twoCapBoard]
    · simp [T, twoCapBoard]
    · simp [T, twoCapBoard]
    · simp [T, twoCapBoard, leftCol]
    · simp only [Sum.inr.injEq, Sum.inl.injEq]
      refine Fin.cases ?_ (fun k => ?_) j
      · change (C i 0 + crossBump i₀ j₀ n i 0).coeff n =
          (C i 0).coeff n + (if i = i₀ ∧
            (Sum.inr (.inl (0 : Fin (r + 1))) : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) =
              leftCol j₀ then 1 else 0)
        rw [map_add, crossBump, PowerSeries.coeff_monomial_same]
        cases j₀ using Fin.cases with
        | zero => simp [leftCol]
        | succ j' =>
            have hne : (0 : Fin (v + 1)) ≠ j'.succ := by
              intro e
              have hval : 0 = j'.val + 1 := congrArg Fin.val e
              omega
            simp [leftCol, hne]
      · change B.right h i k = B.right h i k +
          (if i = i₀ ∧
            (Sum.inr (.inl k.succ) : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) =
              leftCol j₀ then 1 else 0)
        cases j₀ using Fin.cases <;> simp [leftCol]
    · simp only [Sum.inr.injEq, Sum.inl.injEq]
      change (C i j.succ + crossBump i₀ j₀ n i j.succ).coeff n =
        (C i j.succ).coeff n + (if i = i₀ ∧
          (Sum.inr (.inr j) : (Fin n × Fin d) ⊕ (Fin (r + 1) ⊕ Fin v)) =
            leftCol j₀ then 1 else 0)
      rw [map_add, crossBump, PowerSeries.coeff_monomial_same]
      cases j₀ using Fin.cases <;> simp [leftCol]
    · simp [T, twoCapBoard]
    · simp only [Sum.inr.injEq, Sum.inr_ne_inl, false_and, ite_false, add_zero]
      cases j using Fin.cases <;> rfl
    · simp only [Sum.inr.injEq, Sum.inr_ne_inl, false_and, ite_false, add_zero]
      rfl
  apply Matrix.ext
  intro x y
  have hbase : T C = Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j)) :=
    (B.betaBoard_eq h hz n).symm
  rw [hchange, hbase]
  change emb (pivotShift a (hh (B.betaRow n x - B.betaCol n y))) = _
  rw [pivotShift_hh, map_add]
  simp only [Matrix.of_apply, h]
  split_ifs with he he' he'
  · rw [map_one]
  · exact (he' ((diff x y).mp he)).elim
  · exact (he ((diff x y).mpr he')).elim
  · rw [map_zero]

set_option maxHeartbeats 1200000 in
private theorem board_bump_det {p w v r d : ℕ} (B : FinalBetaCut p w v r (Fin d))
    (h : ℤ → F) (hM₀ : ((B.leftBulk.bulk h).map PowerSeries.constantCoeff).det ≠ 0)
    (i : Fin (r + 1)) (j : Fin (v + 1)) (n : ℕ) :
    let L := B.leftBulk.left h
    let R := B.right h
    let M := B.leftBulk.bulk h
    let P := B.leftBulk.incoming h
    let Q := B.outgoingSymbol h
    let C := B.crossSymbol h
    (twoCapBoard L R M P Q (C + crossBump i j n) n).det - (twoCapBoard L R M P Q C n).det =
      ((M.map PowerSeries.constantCoeff).det) ^ n * (leftCofactor Rᵀ i * leftCofactor L j) := by
  dsimp only
  let M := B.leftBulk.bulk h
  let P := B.leftBulk.incoming h
  let Q := B.outgoingSymbol h
  let C := B.crossSymbol h
  let U := M⁻¹ * P
  let ρ := leftCofactor (B.right h)ᵀ
  let lam := leftCofactor (B.leftBulk.left h)
  have hM : IsUnit M.det := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hM₀
  have hU : M * U = P := Matrix.mul_nonsing_inv_cancel_left M P hM
  rw [det_twoCapBoard _ _ M P U Q _ hU (B.outgoingSymbol_coeff_zero h) (isUnit_iff_ne_zero.mpr hM₀),
    det_twoCapBoard _ _ M P U Q _ hU (B.outgoingSymbol_coeff_zero h) (isUnit_iff_ne_zero.mpr hM₀),
    ← mul_sub]
  congr 1
  have he : twoCapTransfer U Q (C + crossBump i j n) ρ lam = twoCapTransfer U Q C ρ lam +
      PowerSeries.C (ρ i) * PowerSeries.monomial n 1 * PowerSeries.C (lam j) := by
    classical
    unfold twoCapTransfer
    simp only [Matrix.add_apply, add_sub_right_comm _ (crossBump i j n _ _) _, mul_add, add_mul,
      Finset.sum_add_distrib]
    congr 1
    have hh (x : Fin (r + 1)) (y : Fin (v + 1)) :
        PowerSeries.C (ρ x) * crossBump i j n x y * PowerSeries.C (lam y) =
          if x = i ∧ y = j then
            PowerSeries.C (ρ i) * PowerSeries.monomial n 1 * PowerSeries.C (lam j) else 0 := by
      by_cases hxy : x = i ∧ y = j
      · obtain ⟨rfl, rfl⟩ := hxy
        simp [crossBump]
      · simp [crossBump, hxy]
    simp_rw [hh, ite_and]
    simp
  rw [he, map_add, add_sub_cancel_left, PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_monomial_same, mul_one]

set_option maxHeartbeats 1200000 in
private theorem signed_middle_scale_fraction {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : ∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) :
    (-1 : F) ^ d * ((B.leftBulk.bulk (fun b => emb (hh b))).map PowerSeries.constantCoeff).det =
      emb (ooChi ω) / emb (normalizerRow ω) := by
  let h := fun b => emb (hh b)
  let M₀ := (B.leftBulk.bulk h).map PowerSeries.constantCoeff
  let A := emb (normalizerRow ω)
  let χ := emb (ooChi ω)
  let θ : F := (-1 : F) ^ d * M₀.det
  have hA : A ≠ 0 := (map_ne_zero_iff emb (IsFractionRing.injective Lambda F)).mpr
    (SkewGluing.Plan.MarkFacts.cellSchur_ne_zero hω.1.isSkew_W)
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hz (b : ℤ) (hb : b < 0) : h b = 0 := by simp [h, hh_of_neg hb]
  have hM₀ : M₀.det ≠ 0 := by
    simpa only [M₀, h, hallGen_eq_hh] using
      B.symbol_constant_ne_zero (R := ℚ) emb (IsFractionRing.injective Lambda F) hBr hBc
        (B.admissible_of_ranges hω hBr hBc (hrow 1) (hcol 1))

  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := pivot_in_cut hω B (hrow 0) (hcol 0)
  let c := (-1 : F) ^ r * (leftCofactor (B.right h)ᵀ i * leftCofactor (B.leftBulk.left h) j)
  have hγ (n : ℕ) : emb (ooGamma ω hω.1 ⟨n + 1, Nat.succ_pos n⟩) = A ^ n * (θ ^ n * c) := by
    let a := rowPivot hω.1 n
    let g := emb.comp (pivotShift a).toRingHom
    let b := (ordinaryRowPowerSeries ω).coeff (n + 1)
    have ha : ((a : ℕ) : ℤ) = ((n : ℤ) + 1) * ω.period.toNat + ω.width := by
      rw [rowPivot_val]
      push_cast
      rfl
    have hg := B.signed_actual_coeff hω.1 g n hBr hBc hLr hLc hRr hRc (hrow n) (hcol n)
    have hb := B.signed_actual_coeff hω.1 emb n hBr hBc hLr hLc hRr hRc (hrow n) (hcol n)
    rw [PowerSeries.coeff_map] at hg hb
    change g b = (-1 : F) ^ r * ((-1 : F) ^ d) ^ n *
      (Matrix.of (fun i j => emb (pivotShift a (hh (B.betaRow n i - B.betaCol n j))))).det at hg
    change emb b = (-1 : F) ^ r * ((-1 : F) ^ d) ^ n *
      (Matrix.of (fun i j => h (B.betaRow n i - B.betaCol n j))).det at hb
    rw [board_shift B hp hRr hLc hi hj a ha] at hg
    rw [B.betaBoard_eq h hz n] at hb
    have hd := board_bump_det B h hM₀ i j n
    have hh : g b - emb b = θ ^ n * c := by
      rw [hg, hb, ← mul_sub, hd]
      simp only [θ, c, mul_pow]
      ring
    have ht := congrArg emb (pivotShift_row_coeff hω n)
    change emb (normalizerRow ω ^ n * (pivotShift a b - b)) = _ at ht
    rw [map_mul, map_pow, map_sub] at ht
    exact ht.symm.trans (congrArg (A ^ n * ·) hh)
  have h1 : emb (ooGamma ω hω.1 1) = c := by simpa using hγ 0
  have h2 : emb (ooGamma ω hω.1 2) = A * (θ * c) := by simpa using hγ 1
  have hc : c ≠ 0 := by
    rw [← h1]
    exact (map_ne_zero_iff emb (IsFractionRing.injective Lambda F)).mpr
      (ooGamma_spec hω.1 1).choose_spec.2.2.1
  have hh := congrArg emb (ooGamma_recurrence hω.1 ho 2)
  have hχ : emb (ooGamma ω hω.1 2) = c * χ := by simpa [χ, h1] using hh
  change θ = χ / A
  apply (eq_div_iff hA).mpr
  apply (mul_left_inj' hc).mp
  calc
    θ * A * c = A * (θ * c) := by ring
    _ = c * χ := h2.symm.trans hχ
    _ = χ * c := mul_comm _ _

/-- The signed period block gives the raw row-series scale. This polynomial
identity is stated before localizing the normalizing row factor. -/
theorem FinalBetaCut.signed_middle_scale_mul {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {v r d : ℕ} (B : FinalBetaCut ω.period.toNat ω.width v r (Fin d))
    (hBr : StrictAnti B.leftBulk.bulkRows) (hBc : StrictAnti B.leftBulk.bulkCols)
    (hLr : StrictAnti B.leftBulk.leftRows) (hLc : StrictAnti B.leftBulk.leftCols)
    (hRr : StrictAnti B.rightRows) (hRc : StrictAnti B.rightCols)
    (hrow : ∀ n, Set.range (B.betaRow n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi)
    (hcol : ∀ n, Set.range (B.betaCol n) =
      Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) :
    (-1 : Lambda) ^ d * ((B.leftBulk.bulk hh).map PowerSeries.constantCoeff).det *
      normalizerRow ω = ooChi ω := by
  have hscale := signed_middle_scale_fraction hω ho B hBr hBc hLr hLc hRr hRc hrow hcol
  have hA : emb (normalizerRow ω) ≠ 0 :=
    (map_ne_zero_iff emb (IsFractionRing.injective Lambda F)).mpr
      (SkewGluing.Plan.MarkFacts.cellSchur_ne_zero hω.1.isSkew_W)
  apply IsFractionRing.injective Lambda F
  simp only [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  have hM : ((B.leftBulk.bulk hh).map PowerSeries.constantCoeff).map emb =
      (B.leftBulk.bulk (fun b => emb (hh b))).map PowerSeries.constantCoeff := by
    apply Matrix.ext
    intro i j
    change emb (PowerSeries.constantCoeff (B.leftBulk.bulk hh i j)) =
      PowerSeries.constantCoeff (B.leftBulk.bulk (fun b => emb (hh b)) i j)
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, offset,
      PowerSeries.coeff_mk]
  change (-1 : F) ^ d * (((B.leftBulk.bulk hh).map PowerSeries.constantCoeff).map emb).det *
    emb (normalizerRow ω) = emb (ooChi ω)
  rw [hM, hscale, div_mul_cancel₀ _ hA]

private theorem field_det_mem {A ι : Type*} [Field A] [Fintype ι] [DecidableEq ι]
    (S : Subfield A) (M : Matrix ι ι A) (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply']
  exact S.sum_mem fun σ _ => S.mul_mem (S.intCast_mem _) (S.prod_mem fun j _ => hM (σ j) j)

private theorem field_normalizer_mem {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (S : Subfield F) (hS : ∀ b ≤ (ω.width : ℤ), emb (hh b) ∈ S) :
    emb (normalizerRow ω) ∈ S := by
  let T : Subalgebra ℚ F :=
    { S.toSubring with
      algebraMap_mem' := fun a => by
        change algebraMap ℚ F a ∈ S
        have e : algebraMap ℚ F a = (a : F) := by simp
        rw [e]
        exact SubfieldClass.ratCast_mem S a }
  let f : Lambda →ₐ[ℚ] F := IsScalarTower.toAlgHom ℚ Lambda F
  have hs : smallGens ω.width ≤ T.comap f := by
    rw [smallGens, supported_eq_adjoin_X]
    apply Algebra.adjoin_le
    rintro _ ⟨i, hi, rfl⟩
    change emb (MvPolynomial.X i) ∈ S
    rw [← hh_pnat]
    exact hS _ (by exact_mod_cast (show (i : ℕ) ≤ ω.width from hi))
  exact hs (cellSchur_mem_smallGens hω.1.isSkew_W)

private theorem mixed_ooChi_killed {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (hm : η.IsReadoutLegal) (hd : η.case = .d)
    {D : Diagram} (hD : IsConnectedSkew D) (u : ℤ × ℤ)
    (hinner : ω.E = translate u (η.compose D)) {k : ℕ} (hk : 0 < k) :
    SkewGluing.Plan.pDeriv (k * η.period.toNat) (ooChi ω) = 0 := by
  open SkewGluing.Plan in
  have hmix : η.case.IsMixed := Or.inr hd
  have hl := mixed_readout_legal hm hmix
  have hq : 0 < η.period.toNat := by have := hl.period_pos; omega
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hE : pDeriv (k * η.period.toNat) (cellSchur ω.E) = 0 := by
    rw [hinner, cellSchur_translate]
    exact mixed_period_derivative_zero hm hmix hD hk
  have hξ : pDeriv (k * η.period.toNat) (xi ω) = 0 := by
    rw [xi, pDeriv_commute (Nat.mul_pos hk hq) hp, hE, map_zero]
  have hσ : pDeriv (k * η.period.toNat) (ooSigma ω) = 0 := by
    unfold ooSigma
    split <;> simp
  simp only [ooChi, Derivation.leibniz, hσ, hξ, smul_zero, add_zero]

set_option maxHeartbeats 1200000 in
/-- Positive-width transfer over the common fixed field of the mixed Hall
shifts and the fresh partials. The parameter is the actual raw-row covariance
scale, and the denominator has the nonzero middle determinant as constant
term. The width bound is supplied separately. -/
theorem ordinary_positive_mixed_rational_transfer {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    (hm : η.IsReadoutLegal) (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D))
    (hwq : (ω.width : ℤ) < η.period)
    {K σ : Type*} [CommRing K] [Algebra K F] (Δ : σ → Derivation K F F)
    (hΔ : ∀ i, (∀ b < (ω.period.toNat : ℤ), Δ i (emb (hh b)) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ P : Lambda, Δ i (emb P) =
        emb (SkewGluing.Plan.pDeriv (k * η.period.toNat) P)) :
    let S := fixedField Δ
    let h := fun b : ℤ => emb (hh b)
    let θ := emb (ooChi ω) / emb (normalizerRow ω)
    θ ∈ S ∧ θ ≠ 0 ∧
    ∃ (num den : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : PowerSeries F),
      PowerSeries.map emb (ordinaryRowPowerSeries ω) = PowerSeries.rescale θ G ∧
      PowerSeries.constantCoeff (residueEval S h den) ≠ 0 ∧
      laurentEval S h den ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ F G = laurentEval S h num / laurentEval S h den := by
  let S := fixedField Δ
  let h := fun b : ℤ => emb (hh b)
  let θ := emb (ooChi ω) / emb (normalizerRow ω)
  let H := PowerSeries.map emb (ordinaryRowPowerSeries ω)
  obtain ⟨v, r, d, B, hBr, hBc, hLr, hLc, hRr, hRc, hrow, hcol⟩ :=
    exists_final_beta_cut hω ho
  let M₀ := (B.leftBulk.bulk h).map PowerSeries.constantCoeff
  have hscale : (-1 : F) ^ d * M₀.det = θ :=
    signed_middle_scale_fraction hω ho B hBr hBc hLr hLc hRr hRc hrow hcol
  have hl := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hq : 0 < η.period.toNat := by have := hl.period_pos; omega
  have hq' := hl.period_toNat_cast
  have hw : ω.width < ω.period.toNat := by
    have he : (ω.width : ℤ) < ω.period := hω.width_lt_period
    rw [← hω.1.period_toNat_cast] at he
    exact_mod_cast he
  have hz (b : ℤ) (hb : b < 0) : h b = 0 := by simp [h, hh_of_neg hb]
  have hshift (i : σ) : (∀ b < (ω.period.toNat : ℤ), Δ i (h b) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ b, Δ i (h b) = h (b - (k : ℤ) * η.period) := by
    rcases hΔ i with hsmall | ⟨k, hk, hd'⟩
    · exact Or.inl hsmall
    · refine Or.inr ⟨k, hk, fun b => ?_⟩
      change Δ i (emb (hh b)) = emb (hh (b - (k : ℤ) * η.period))
      rw [hd', SkewGluing.Plan.pDeriv_hh (Nat.mul_pos hk hq), Nat.cast_mul, hq']
  obtain ⟨hlam, hrho, hlow⟩ :=
    B.mixed_caps_mem_fixedField hω hm hd hD u hinner hwq (hrow 0) h hz Δ hshift
  have hA : emb (normalizerRow ω) ∈ S := field_normalizer_mem hω S hlow
  have hθ : θ ∈ S := by
    intro i
    let T := fixedField (fun _ : Unit => Δ i)
    rcases hΔ i with hsmall | ⟨k, hk, hd'⟩
    · rw [← hscale]
      have hM : M₀.det ∈ T := by
        apply field_det_mem
        intro x y t
        change Δ i (PowerSeries.constantCoeff (B.leftBulk.bulk h x y)) = 0
        simp only [← PowerSeries.coeff_zero_eq_constantCoeff_apply, EmptyBetaCut.bulk, offset,
          PowerSeries.coeff_mk, Nat.cast_zero, zero_mul, zero_add]
        apply hsmall
        have := (B.leftBulk.bulkRows x).isLt
        omega
      exact (T.mul_mem (T.pow_mem (T.neg_mem T.one_mem) _) hM) ()
    · have hχ : emb (ooChi ω) ∈ T := by
        intro t
        change Δ i (emb (ooChi ω)) = 0
        rw [hd', mixed_ooChi_killed hω hm hd hD u hinner hk, map_zero]
      exact (T.div_mem hχ (fun _ => hA i)) ()
  have hM : M₀.det ≠ 0 := by
    simpa only [M₀, h, hallGen_eq_hh] using
      B.symbol_constant_ne_zero (R := ℚ) emb (IsFractionRing.injective Lambda F) hBr hBc
        (B.admissible_of_ranges hω hBr hBc (hrow 1) (hcol 1))
  let A₀ : S := ⟨emb (normalizerRow ω), hA⟩
  let scale : S := ⟨θ, hθ⟩
  have hH₀ : H.coeff 0 = A₀ := by
    simp [H, A₀, PowerSeries.coeff_map, ordinaryRowPowerSeries]
  have horient : (((-1 : S) ^ r : S) : F) = (-1 : F) ^ r := by
    change S.subtype ((-1 : S) ^ r) = _
    rw [map_pow, map_neg, map_one]
  obtain ⟨num, den, G, hH, hden, hden₀⟩ :=
    B.rational_of_signed_labels S h hw hz hlam hrho hlow
      (B.retain_high_rows_of_ranges hω ho hrow) hM ((-1 : S) ^ r) A₀ scale
      (by simpa only [Fintype.card_fin] using hscale.symm) H hH₀ (fun n => by
        simpa only [horient, Fintype.card_fin] using
          B.signed_actual_coeff hω.1 emb n hBr hBc hLr hLc hRr hRc (hrow n) (hcol n))
  refine ⟨hθ, ?_, num, den, G, hH, hden₀.trans_ne hM, ?_⟩
  · change θ ≠ 0
    rw [← hscale]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) hM
  · exact laurent_fraction S h num den G hden (hden₀.trans_ne hM)

end
end SkewPeriodComparison.OrdinaryTransfer
