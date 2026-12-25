/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Forces.Lines
import SkewExistenceAyb.Forces.Rows
import SkewExistenceAyb.Algebra.HeadRank

/-!
# `lem:whole-force`: the bottom pair on two balanced weak masks

For two balanced masks the hypotheses of `postRow_eq_of_data` on `lem:visible` are discharged by
`lem:head-rank`, and the products of `eq:suffix` reduce to the vanishing of the common suffix.

* `rank_le_of_visible`: the difference of two balanced weak inverses has minimal rank among the
  matrices with its entries `i ≤ j`.
* `psi_initial`: with the earlier compensated rows zero, `ψ_l = ψ_0 U[l]` for `l < δ`.
* `inverse_eq_zero_of_stop`: the weak inverse is block lower triangular at a stop.
* `row_zero_eq_of_common_stop`: identical first items give equal rows zero.
* `postRow_eq_of_balanced`: the bottom step with the remaining hypotheses.
-/

namespace SkewExistenceAyb.Forces

open Finset Matrix SkewGluing SkewExistenceAyb.LastColumn SkewExistenceAyb.LastColumn.WeakMask
open PowerSeries (coeff)

variable {n : ℕ}

private theorem rectRank_univ (M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) :
    rectRank M ∅ᶜ ∅ᶜ = M.rank := by
  have e : ∀ x : Fin (n + 1), x ∈ (∅ : Finset (Fin (n + 1)))ᶜ := fun x => by simp
  exact rank_submatrix M (Equiv.subtypeUnivEquiv e) (Equiv.subtypeUnivEquiv e)

/-- **Minimal completion rank of a balanced comparison** (`lem:head-rank`, the case `I → I`). -/
theorem rank_le_of_visible {L₁ L₂ D : Matrix (Fin (n + 1)) (Fin (n + 1)) HField}
    {S₁ P₁ S₂ P₂ : Finset (Fin (n + 1))}
    (h₁ : IsPaddedInverse (heatSquare n) S₁ P₁ L₁)
    (h₂ : IsPaddedInverse (heatSquare n) S₂ P₂ L₂)
    (bal₁ : S₁.card = P₁.card)
    (hD : ∀ i j, i < j → D i j = 0) (hD' : ∀ i, D i i ≠ 0)
    (W : Matrix (Fin (n + 1)) (Fin (n + 1)) HField)
    (agree : ∀ i j, i ≤ j → W i j = (D * (L₂ - L₁)) i j) : (D * (L₂ - L₁)).rank ≤ W.rank := by
  have data : HeadRankData (heatSquare n) D 1 L₁ L₂ S₁ P₁ S₂ P₂ ∅ ∅ 0 :=
    { hT := heatSquare_lower
      hD := hD
      hD' := hD'
      hE := fun i j h => one_apply_ne h.ne
      hE' := fun i => by rw [one_apply_eq]; exact one_ne_zero
      squareA := by rw [sdiff_empty]; exact h₁
      squareB := by rw [sdiff_empty]; exact h₂
      head := fun z hz => absurd hz (notMem_empty z)
      balA := by rw [card_empty, add_zero]; exact bal₁
      term := fun z hz => absurd hz (notMem_empty z)
      balB := fun h => absurd h.symm (singleton_ne_empty _)
      input := fun h => absurd h Finset.not_nonempty_empty
      unit := fun h => absurd h.symm (singleton_ne_empty _) }
  have e : D * L₂ * 1 - D * L₁ * 1 = D * (L₂ - L₁) := by
    rw [Matrix.mul_one, Matrix.mul_one, Matrix.mul_sub]
  obtain ⟨actual, least⟩ := data.head_rank
  have l := least W fun i j h _ _ => by rw [e]; exact agree i j h
  rw [← actual, e, rectRank_univ, rectRank_univ] at l
  exact l

/-- **The inputs through offset `δ - 1`.**  If rows `1, …, δ - 1` of `M_{1/u}(L₂ - L₁)` vanish,
then `ψ_l = ψ_0 U[l]` for `l < δ`. -/
theorem psi_initial (u : PowerSeries HField) (u0 : coeff 0 u = 1)
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) HField) {δ : ℕ}
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ → (toep n u⁻¹ * M) i = 0)
    (f : Fin (n + 1) → HField) (l : Fin (n + 1)) (hl : l.val < δ) :
    (M *ᵥ f) l = (M *ᵥ f) 0 * coeff l.val u := by
  set g : PowerSeries HField :=
    PowerSeries.mk fun t => if h : t < n + 1 then (M *ᵥ f) ⟨t, h⟩ else 0 with hg
  have gv : vec n g = M *ᵥ f := by
    funext i
    rw [vec, hg, PowerSeries.coeff_mk, dite_eq_left i.isLt]
  have uc : PowerSeries.constantCoeff u ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0]
    exact one_ne_zero
  have gq : g = u * (u⁻¹ * g) := by
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ uc, one_mul]
  have q : ∀ i : Fin (n + 1), coeff i.val (u⁻¹ * g) = ((toep n u⁻¹ * M) *ᵥ f) i := by
    intro i
    rw [← mulVec_mulVec, ← gv, toep_mulVec_vec]
    rfl
  have q0 : coeff 0 (u⁻¹ * g) = (M *ᵥ f) 0 := by
    have i0 : coeff 0 u⁻¹ = (1 : HField) := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    have c0 : coeff 0 g = (M *ᵥ f) 0 := congrFun gv 0
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, i0, one_mul, c0]
  have e : (M *ᵥ f) l = coeff l.val (u⁻¹ * g * u) := by
    rw [mul_comm, ← gq, ← gv]
    rfl
  rw [e, PowerSeries.coeff_mul, sum_eq_single (0, l.val)]
  · rw [q0]
  · intro p hp hne
    rw [HasAntidiagonal.mem_antidiagonal] at hp
    have p1 : p.1 ≠ 0 := fun c => hne (Prod.ext c (by simp only; omega))
    have lt : p.1 < n + 1 := by omega
    have row := rows ⟨p.1, lt⟩ (fun c => p1 (congrArg Fin.val c)) (by simp only; omega)
    have := q ⟨p.1, lt⟩
    rw [show coeff p.1 (u⁻¹ * g) = 0 from this.trans (by
      change (toep n u⁻¹ * M) ⟨p.1, lt⟩ ⬝ᵥ f = 0
      rw [row, zero_dotProduct]), zero_mul]
  · exact fun h => absurd (HasAntidiagonal.mem_antidiagonal.2 (zero_add _)) h

/-- **Block lower triangularity at a stop.** -/
theorem inverse_eq_zero_of_stop (W : WeakMask n) (k : Fin (n + 1)) (hk : W.IsStop k)
    (x y : Fin (n + 1)) (hx : x ≤ k) (hy : k < y) : W.inverse x y = 0 := by
  have hW := W.isPaddedInverse
  by_cases hyP : y ∈ W.P
  swap
  · exact by_contra fun c => hyP (hW.support _ _ c).2
  set v : Fin (n + 1) → HField := fun s => if s ≤ k then W.inverse s y else 0 with hv
  have zero : v = 0 := by
    refine eq_zero_of_paddedInverse (W.cut k hk).isPaddedInverse v (fun s hs => ?_)
      (fun p hp => ?_)
    · simp only [hv]
      split_ifs with h
      · exact by_contra fun c => hs (mem_filter.2 ⟨(hW.support _ _ c).1, h⟩)
      · rfl
    · obtain ⟨hpP, hpk⟩ := mem_filter.1 hp
      have r := hW.right p hpP y hyP
      rw [ite_eq_right (ne_of_lt (lt_of_le_of_lt hpk hy)), mul_apply] at r
      rw [← r]
      change ∑ s, heatSquare n p s * v s = ∑ s, heatSquare n p s * W.inverse s y
      refine sum_congr rfl fun s _ => ?_
      rcases le_or_gt s k with h | h
      · simp only [hv, ite_eq_left h]
      · rw [heatSquare_lower p s (lt_of_le_of_lt hpk h), zero_mul, zero_mul]
  have := congrFun zero x
  simpa only [hv, ite_eq_left hx, Pi.zero_apply] using this

/-- **Identical first items** give equal rows zero of the weak inverses. -/
theorem row_zero_eq_of_common_stop (W₁ W₂ : WeakMask n) (k : Fin (n + 1))
    (h₁ : W₁.IsStop k) (h₂ : W₂.IsStop k)
    (hS : W₁.S.filter (· ≤ k) = W₂.S.filter (· ≤ k))
    (hP : W₁.P.filter (· ≤ k) = W₂.P.filter (· ≤ k)) : W₁.inverse 0 = W₂.inverse 0 := by
  funext y
  rcases le_or_gt y k with h | h
  · have e : (W₁.cut k h₁).inverse = (W₂.cut k h₂).inverse := by
      refine (W₂.cut k h₂).eq_inverse ?_
      change IsPaddedInverse (heatSquare n) (W₂.S.filter (· ≤ k)) (W₂.P.filter (· ≤ k))
        (W₁.cut k h₁).inverse
      rw [← hS, ← hP]
      exact (W₁.cut k h₁).isPaddedInverse
    rw [← W₁.inverse_cut k h₁ 0 y (Fin.zero_le _) h,
      ← W₂.inverse_cut k h₂ 0 y (Fin.zero_le _) h, e]
  · rw [inverse_eq_zero_of_stop W₁ k h₁ 0 y (Fin.zero_le _) h,
      inverse_eq_zero_of_stop W₂ k h₂ 0 y (Fin.zero_le _) h]

/-- **The bottom step of `lem:whole-force` on two balanced masks.**  The hypotheses left from the
openings and stops are: both rows end before column `2z`; the scalar equation; the earlier
compensated rows vanish; the common suffix `H_1(z + q)` vanishes for `q ≥ 2δ`, and for `q ≥ δ`
when `ψ_0 ≠ 0`; and row zero of `L₂ - L₁` vanishes when `ψ_0` does. -/
theorem postRow_eq_of_balanced (W₁ W₂ : WeakMask n) {z δ : ℕ} (z0 : 0 < z) (hδ : δ < z)
    (u : PowerSeries HField) (u0 : coeff 0 u = 1) (hu : ∀ k < z, coeff k u ∈ lettersBefore z)
    (w : Fin (n + 1)) (η : HField)
    (hinv : ∀ k ≤ w.val, coeff k u⁻¹ ∈ lettersBefore z) (hη : η ∈ lettersBefore (z + δ))
    (end₁ : ∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u W₁.inverse w η l = 0)
    (end₂ : ∀ l : Fin (n + 1), 2 * z ≤ l.val → postRow u W₂.inverse w η l = 0)
    (scalar : ∑ l, (postRow u W₂.inverse w η l - postRow u W₁.inverse w η l)
      * postForce u z l = 0)
    (rows : ∀ i : Fin (n + 1), i ≠ 0 → i.val < δ →
      (toep n u⁻¹ * (W₂.inverse - W₁.inverse)) i = 0)
    (suffix : ∀ (l : Fin (n + 1)) (q : ℕ), l.val = z + q →
      2 * δ ≤ q ∨ δ ≤ q ∧ ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce u z l) 0 ≠ 0 →
      postRow u W₁.inverse w η l = 0)
    (zeroth : ((W₂.inverse - W₁.inverse) *ᵥ fun l => postForce u z l) 0 = 0 →
      W₁.inverse 0 = W₂.inverse 0) :
    postRow u W₁.inverse w η = postRow u W₂.inverse w η := by
  set f : Fin (n + 1) → HField := fun l => postForce u z l with hf
  have D0 : ∀ i j : Fin (n + 1), i < j → toep n u⁻¹ i j = 0 := fun i j h => by
    rw [toep, of_apply, ite_eq_right (not_le.2 h)]
  have D1 : ∀ i : Fin (n + 1), toep n u⁻¹ i i ≠ 0 := fun i => by
    rw [toep, of_apply, ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply, u0, _root_.inv_one]
    exact one_ne_zero
  refine postRow_eq_of_data W₁.isPaddedInverse W₂.isPaddedInverse z0 u u0 hu w η hinv hη hδ
    end₁ end₂ scalar (fun t ht _ p q hp => ?_) (fun i j => i ≤ j)
    (fun W agree => rank_le_of_visible W₁.isPaddedInverse W₂.isPaddedInverse W₁.card_eq
      D0 D1 W agree)
    rows (fun i j hi hij => le_trans hi hij) ?_
  · by_cases hq : q.val < δ
    · rw [psi_initial u u0 _ rows f q hq]
      by_cases h0 : ((W₂.inverse - W₁.inverse) *ᵥ f) 0 = 0
      · rw [h0, zero_mul, mul_zero]
      · rw [suffix p (q.val + t) (by omega) (Or.inr ⟨by omega, h0⟩), zero_mul]
    · rw [suffix p (q.val + t) (by omega) (Or.inl (by omega)), zero_mul]
  · by_cases h0 : ((W₂.inverse - W₁.inverse) *ᵥ f) 0 = 0
    · refine Or.inr (funext fun j => ?_)
      have e := zeroth h0
      rw [mul_apply]
      refine sum_eq_zero fun x _ => ?_
      rcases eq_or_ne x 0 with rfl | hx
      · rw [Matrix.sub_apply, e, sub_self, mul_zero]
      · rw [D0 0 x (Fin.pos_of_ne_zero hx), zero_mul]
    · exact Or.inl h0

end SkewExistenceAyb.Forces
