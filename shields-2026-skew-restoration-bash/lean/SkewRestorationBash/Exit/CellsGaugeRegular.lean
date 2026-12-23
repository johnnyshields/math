/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsReceiptOmit
import SkewRestorationBash.Exit.CellsPredWindow
import SkewRestorationBash.CentralActualEntrance

/-!
# Valuation bounds for the whole gauge of a cell at `χ = ∞`

The low coefficients of a unit power series and of its inverse lie in any subfield containing the
low coefficients of the series, and the high band `[p, S]` of the whole coframe is affine in the
pole `χ`.  Together with the omission of the selected raw by the border series these give the bound
`|χ⁻¹ [z^{p+i}](g⁻¹ R)| ≤ 1` that regularity of the terminal block needs.
-/

open scoped Matrix

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (CohField topQuotientOf)

/-- The coefficients of the inverse of a unit series below `m` lie in a subfield containing the
coefficients of the series below `m`. -/
theorem unit_inv_coeff_mem (K : Subfield CohField) (g : (PowerSeries CohField)ˣ) (m : ℕ)
    (hg : ∀ k < m, PowerSeries.coeff k (g : PowerSeries CohField) ∈ K) :
    ∀ a < m, PowerSeries.coeff a (↑g⁻¹ : PowerSeries CohField) ∈ K := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    have hg0 : PowerSeries.coeff 0 (g : PowerSeries CohField) ≠ 0 := by
      intro h0
      have := congrArg (PowerSeries.constantCoeff) (g.mul_inv)
      rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    have hmul := congrArg (PowerSeries.coeff a) (g.inv_mul)
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hmul
    rw [Finset.sum_range_succ] at hmul
    have hcancel : PowerSeries.coeff a (↑g⁻¹ : PowerSeries CohField) *
        PowerSeries.coeff 0 (g : PowerSeries CohField) =
        PowerSeries.coeff a (1 : PowerSeries CohField) -
          ∑ x ∈ Finset.range a, PowerSeries.coeff x (↑g⁻¹ : PowerSeries CohField) *
            PowerSeries.coeff (a - x) (g : PowerSeries CohField) := by
      simp only [Nat.sub_self] at hmul
      linear_combination hmul
    have : PowerSeries.coeff a (↑g⁻¹ : PowerSeries CohField) =
        (PowerSeries.coeff a (1 : PowerSeries CohField) -
          ∑ x ∈ Finset.range a, PowerSeries.coeff x (↑g⁻¹ : PowerSeries CohField) *
            PowerSeries.coeff (a - x) (g : PowerSeries CohField)) *
          (PowerSeries.coeff 0 (g : PowerSeries CohField))⁻¹ := by
      rw [← hcancel]; field_simp
    rw [this]
    refine K.mul_mem (K.sub_mem ?_ (K.sum_mem fun x hx => ?_)) (K.inv_mem (hg 0 (by omega)))
    swap
    · have hx' := Finset.mem_range.mp hx
      exact K.mul_mem (ih x hx' (by omega)) (hg (a - x) (by omega))
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact K.one_mem
    · exact K.zero_mem

theorem letterField_le_other {p S : ℕ} (hpS : p ≤ S) {x : CohField}
    (hx : x ∈ SkewCoframeRigidity.FixedCap.letterField p) : x ∈ centralOtherRaws S := by
  apply Subfield.closure_mono _ hx
  rintro _ ⟨j, hj, rfl⟩
  exact ⟨j, ne_of_lt (lt_of_lt_of_le hj hpS), rfl⟩

/-- The pole times the high band of the quotient `g⁻¹ R` is regular at `χ = ∞`. -/
theorem pole_coeff_bound {S p : ℕ} (hpS : p ≤ S) (hS : S < 2 * p) (χ : CohField)
    (hvχ : centralInfinity S χ = WithZero.exp 1) (hχ0 : χ ≠ 0)
    (g : (PowerSeries CohField)ˣ) (R : PowerSeries CohField)
    (hglow : ∀ k < p, PowerSeries.coeff k (g : PowerSeries CohField) ∈
      SkewCoframeRigidity.FixedCap.letterField p)
    (haff : ∀ k, p ≤ k → k < 2 * p → ∃ a b e : CohField,
      a ∈ centralOtherRaws S ∧ b ∈ SkewCoframeRigidity.FixedCap.letterField p ∧
        e ∈ centralOtherRaws S ∧
        PowerSeries.coeff k (g : PowerSeries CohField) = a + χ * b + χ⁻¹ * e)
    (hR : ∀ k, PowerSeries.coeff k R ∈ centralOtherRaws S)
    (hown : ∀ k < p, PowerSeries.coeff k (g : PowerSeries CohField) = PowerSeries.coeff k R)
    (i : ℕ) (hi : p + i ≤ S) :
    centralInfinity S (χ⁻¹ * PowerSeries.coeff (p + i) ((↑g⁻¹ : PowerSeries CohField) * R)) ≤ 1 := by
  set v := centralInfinity S with hv
  have hχinv : v χ⁻¹ ≤ 1 := by
    rw [map_inv₀, hvχ, ← WithZero.exp_neg]
    rw [← WithZero.exp_zero, WithZero.exp_le_exp]
    decide
  have hF : ∀ x ∈ centralOtherRaws S, v x ≤ 1 := fun x hx => central_infinity_other hx
  have hid : (↑g⁻¹ : PowerSeries CohField) * R = 1 + (↑g⁻¹ : PowerSeries CohField) * (R - g) := by
    have := g.inv_mul
    calc (↑g⁻¹ : PowerSeries CohField) * R
        = (↑g⁻¹ * g) + ↑g⁻¹ * (R - g) := by ring
      _ = 1 + ↑g⁻¹ * (R - g) := by rw [this]
  rw [hid, map_add, PowerSeries.coeff_mul, mul_add]
  have h1 : PowerSeries.coeff (p + i) (1 : PowerSeries CohField) = 0 := by
    rw [PowerSeries.coeff_one, if_neg]
    have hp : 0 < p := by
      rcases Nat.eq_zero_or_pos p with h | h
      · subst h; omega
      · exact h
    omega
  rw [h1, mul_zero, zero_add, Finset.mul_sum]
  refine (v.map_sum_le fun x hx => ?_)
  obtain ⟨x1, x2⟩ := x
  have hxe := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  simp only at hxe ⊢
  by_cases hb : x2 < p
  · rw [map_sub, ← hown x2 hb, sub_self]
    simp
  · have hb' : p ≤ x2 := not_lt.mp hb
    have ha : x1 < p := by omega
    have hg1 : v (PowerSeries.coeff x1 (↑g⁻¹ : PowerSeries CohField)) ≤ 1 := by
      apply hF
      exact unit_inv_coeff_mem (centralOtherRaws S) g p
        (fun k hk => letterField_le_other hpS (hglow k hk)) x1 ha
    have hg2 : v (χ⁻¹ * PowerSeries.coeff x2 (R - (g : PowerSeries CohField))) ≤ 1 := by
      rw [map_sub, mul_sub]
      refine (v.map_sub _ _).trans (max_le ?_ ?_)
      · rw [map_mul]
        calc v χ⁻¹ * v (PowerSeries.coeff x2 R) ≤ 1 * 1 := mul_le_mul' hχinv (hF _ (hR x2))
          _ = 1 := by simp
      · obtain ⟨a, b, e, ha', hb'', he, heq⟩ := haff x2 hb' (by omega)
        rw [heq, mul_add, mul_add]
        refine (v.map_add _ _).trans (max_le ((v.map_add _ _).trans (max_le ?_ ?_)) ?_)
        · rw [map_mul]
          calc v χ⁻¹ * v a ≤ 1 * 1 := mul_le_mul' hχinv (hF _ ha')
            _ = 1 := by simp
        · rw [← mul_assoc, inv_mul_cancel₀ hχ0, one_mul]
          exact hF _ (letterField_le_other hpS hb'')
        · rw [map_mul, map_mul]
          calc v χ⁻¹ * (v χ⁻¹ * v e) ≤ 1 * (1 * 1) :=
              mul_le_mul' hχinv (mul_le_mul' hχinv (hF _ he))
            _ = 1 := by simp
    calc v (χ⁻¹ * (PowerSeries.coeff x1 (↑g⁻¹ : PowerSeries CohField) *
          PowerSeries.coeff x2 (R - (g : PowerSeries CohField))))
        = v (PowerSeries.coeff x1 (↑g⁻¹ : PowerSeries CohField)) *
          v (χ⁻¹ * PowerSeries.coeff x2 (R - (g : PowerSeries CohField))) := by
          rw [← map_mul]; congr 1; ring
      _ ≤ 1 * 1 := mul_le_mul' hg1 hg2
      _ = 1 := by simp

open SkewGluing SkewAreaInduction

/-- **Regularity of the head window at a grid where a cell ends.**  With the low prefix and the affine
first band of the whole coframe and the pole `χ = h_S + γ` of the cell, every entry of the head
window of the read at the grid `t` (where `c + p = t p`) has `centralInfinity (p + w) ≤ 1`. -/
theorem receipt_head_regular {η : MarkedInner} {D : Diagram} {n c t : ℕ}
    {hTop : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ)}
    {hw : c + ((η.period.toNat + η.width) + 1) ≤ n + 1}
    (A : CentralOccupiedGridReceipt η (c := c) (l := η.period.toNat) hTop hw)
    (hct : c + η.period.toNat = t * η.period.toNat)
    (hk : t * η.period.toNat + 0 + (η.width + 1) ≤ n + 1)
    (hpw : η.width < η.period.toNat)
    (hvχ : centralInfinity (η.period.toNat + η.width)
      (topQuotientOf physicalLetters (chartBeta η.E)) = WithZero.exp 1)
    (hχ0 : topQuotientOf physicalLetters (chartBeta η.E) ≠ 0)
    (hglow : ∀ k < η.period.toNat, (wholePhysicalCoframeCap (cellProfile D).2 hTop).coefficients k ∈
      SkewCoframeRigidity.FixedCap.letterField η.period.toNat)
    (haff : CentralFirstBandAffine (wholePhysicalCoframeCap (cellProfile D).2 hTop) η.period.toNat
      (η.period.toNat + η.width) (topQuotientOf physicalLetters (chartBeta η.E)))
    (i j : Fin (η.width + 1)) :
    centralInfinity (η.period.toNat + η.width) (headWin hTop η.period.toNat η.width t i j) ≤ 1 := by
  set S := η.period.toNat + η.width with hS
  set p := η.period.toNat with hp
  set W := wholePhysicalCoframeCap (cellProfile D).2 hTop with hW
  set g := gridCoframeUnit W with hg
  set χ := topQuotientOf physicalLetters (chartBeta η.E) with hχ
  have hpS : p ≤ S := Nat.le_add_right _ _
  have hS2 : S < 2 * p := by omega
  have hGl : (W.gauge : Matrix (Fin (n + 1)) (Fin (n + 1)) CohField).IsLowerTriangular := by
    intro a b hab
    change Shields.toeplitzLower W.coefficients (n + 1) a b = 0
    rw [Shields.toeplitzLower_apply, ite_eq_right (not_le.mpr (show a.val < b.val from hab))]
  have hgc : ∀ k, PowerSeries.coeff k (g : PowerSeries CohField) = W.coefficients k := by
    intro k
    change PowerSeries.coeff k (PowerSeries.mk W.coefficients) = _
    rw [PowerSeries.coeff_mk]
  have hown : ∀ k < p, PowerSeries.coeff k (g : PowerSeries CohField) =
      PowerSeries.coeff k A.cell.forward := by
    intro k hk
    rw [hgc]; exact A.cell.own_prefix k hk
  have hin : ∀ j < p, PowerSeries.coeff j (A.cell.backward * (g : PowerSeries CohField)) =
      PowerSeries.coeff j (centralNativeCellProduct η) := by
    intro j hj
    have h1 : PowerSeries.coeff j (A.cell.backward * (g : PowerSeries CohField)) =
        PowerSeries.coeff j (A.cell.backward * A.cell.forward) := by
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
      apply Finset.sum_congr rfl
      intro ij hij
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      rw [hown _ (by omega)]
    rw [h1, mul_comm]
    exact A.cell.paired_product j hj
  have hF : ∀ x ∈ centralOtherRaws S, centralInfinity S x ≤ 1 := fun x hx => central_infinity_other hx
  -- the window
  have e1 : headWin hTop p η.width t i j =
      normalizedInverse W.gauge W.negativeInverse ⟨c + p + i.val, by omega⟩
        ⟨c + p + j.val, by omega⟩ := by
    unfold headWin
    rw [cellsWin_pos hTop hk]
    simp only [Matrix.submatrix_apply]
    change normalizedInverse W.gauge W.negativeInverse _ _ = _
    congr 1 <;> exact Fin.ext (by simp only [strideWindow]; omega)
  rw [e1, end_block_entry hw A.cell.window W.gauge g hGl (grid_window_gauge hw W) i j]
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
  · -- the proper part
    have hU : ((Units.map (powerSeriesToeplitz (p + η.width)).toMonoidHom g :
        (Matrix (Fin (p + η.width + 1)) (Fin (p + η.width + 1)) CohField)ˣ) :
        Matrix (Fin (p + η.width + 1)) (Fin (p + η.width + 1)) CohField).IsLowerTriangular :=
      lower_of_toeplitz_ps (S := p + η.width) (g : PowerSeries CohField)
    have hnr := normalized_regular_window (start := p) (len := η.width + 1)
      (by omega : p + (η.width + 1) ≤ p + η.width + 1)
      (Units.map (powerSeriesToeplitz (p + η.width)).toMonoidHom g)
      A.cell.window.proper hU A.cell.window.private_cut
      (fun a b ha hb => absurd hb (by have := b.isLt; omega))
    have hUK : regularWindowGauge (by omega : p + (η.width + 1) ≤ p + η.width + 1)
        (Units.map (powerSeriesToeplitz (p + η.width)).toMonoidHom g) hU =
        Units.map (powerSeriesToeplitz η.width).toMonoidHom g := by
      apply Units.ext
      exact toeplitz_window_eq rfl (g : PowerSeries CohField) hU
    rw [hUK] at hnr
    have := congrArg (fun A : Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField => A i j) hnr
    have hglowF : ∀ k < p, PowerSeries.coeff k (g : PowerSeries CohField) ∈ centralOtherRaws S :=
      fun k hk => letterField_le_other hpS (by rw [hgc]; exact hglow k hk)
    have hUKent : ∀ a b : Fin (η.width + 1),
        ((Units.map (powerSeriesToeplitz η.width).toMonoidHom g :
          (Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)ˣ) :
          Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField) a b ∈ centralOtherRaws S := by
      intro a b
      change Shields.toeplitzLower (fun k => PowerSeries.coeff k (g : PowerSeries CohField))
        (η.width + 1) a b ∈ _
      rw [Shields.toeplitzLower_apply]
      split_ifs with h
      · exact hglowF _ (by have := a.isLt; omega)
      · exact (centralOtherRaws S).zero_mem
    have hUKinv : ∀ a b : Fin (η.width + 1),
        ((↑((Units.map (powerSeriesToeplitz η.width).toMonoidHom g)⁻¹) :
          Matrix (Fin (η.width + 1)) (Fin (η.width + 1)) CohField)) a b ∈ centralOtherRaws S := by
      intro a b
      rw [Matrix.coe_units_inv]
      exact subfield_inverse_entries (centralOtherRaws S) _ hUKent a b
    have hent : centralInfinity S (normalizedInverse
        (Units.map (powerSeriesToeplitz η.width).toMonoidHom g)
        (A.cell.window.proper.submatrix
          (strideWindow (a := p) (by omega : p + (η.width + 1) ≤ p + η.width + 1))
          (strideWindow (a := p) (by omega : p + (η.width + 1) ≤ p + η.width + 1))) i j) ≤ 1 := by
      apply hF
      unfold normalizedInverse
      rw [Matrix.mul_apply]
      refine (centralOtherRaws S).sum_mem fun a _ => ?_
      refine (centralOtherRaws S).mul_mem ?_ (hUKent a j)
      rw [Matrix.mul_apply]
      exact (centralOtherRaws S).sum_mem fun b _ =>
        (centralOtherRaws S).mul_mem (hUKinv i b) (receipt_proper_omits A _ _)
    exact (congrArg (centralInfinity S) this).trans_le hent
  · -- the pole part
    have hglowF : ∀ k < p, PowerSeries.coeff k (g : PowerSeries CohField) ∈
        SkewCoframeRigidity.FixedCap.letterField p := by
      intro k hk; rw [hgc]; exact hglow k hk
    have hpole := pole_coeff_bound hpS hS2 χ hvχ hχ0 g A.cell.forward hglowF
      (fun k h1 h2 => by
        obtain ⟨a, b, e, ha, hb, he, heq⟩ := haff k h1 h2
        exact ⟨a, b, e, ha, hb, he, by rw [hgc]; exact heq⟩)
      (receipt_forward_omits A) hown i.val (by have := i.isLt; omega)
    have hY : PowerSeries.coeff (η.width - j.val) (A.cell.backward * (g : PowerSeries CohField)) ∈
        centralOtherRaws S := by
      rw [PowerSeries.coeff_mul]
      refine (centralOtherRaws S).sum_mem fun x hx => ?_
      have he := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      refine (centralOtherRaws S).mul_mem (receipt_backward_omits A _) ?_
      exact letterField_le_other hpS (by rw [hgc]; exact hglow _ (by omega))
    have : χ⁻¹ * (PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * A.cell.forward) *
        PowerSeries.coeff (η.width - j.val) (A.cell.backward * (g : PowerSeries CohField))) =
        (χ⁻¹ * PowerSeries.coeff (p + i.val) ((↑g⁻¹ : PowerSeries CohField) * A.cell.forward)) *
          PowerSeries.coeff (η.width - j.val) (A.cell.backward * (g : PowerSeries CohField)) := by ring
    rw [this, map_mul]
    calc _ ≤ 1 * 1 := mul_le_mul' hpole (hF _ hY)
      _ = 1 := by simp

end SkewRestorationBash
