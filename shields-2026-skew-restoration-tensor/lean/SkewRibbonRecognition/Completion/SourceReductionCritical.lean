-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionCritical.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionCritical.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionCritical.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionSelectors

/-!
# The critical placements of the tag at the extreme weight

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The normalized mask
budget"): "A critical marked/marked placement is therefore exactly row `r j + v`, column
`r (j + d)`; every such actual position is summed."  When the three bounds of a term of
`ztop_dh_bilinear` add up to zero, each of them is zero, so only the pairs of vertices with
`ρ' a = β` and `ρ' b = β'` contribute (`ztop_dh_bilinear_zero`).  At the potential of a marked
block the labels are `r X + a'` with `0 ≤ a' ≤ v` (`pot_even_decomp`), and a difference of labels
equal to `r (X - Y) + v` forces `a' = v` and `b' = 0` (`critical_labels`): a unique row `r X + v`
and a unique column `r Y`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open MvPolynomial Finsupp Finset Matrix SkewGluing SkewRibbonRecognition.Comparison

theorem ztop_of_neg {σ K : Type*} [CommRing K] {w : σ → ℕ} {k : ℤ} (hk : k < 0)
    (p : MvPolynomial σ K) : ztop w k p = 0 := by
  unfold ztop
  rw [if_neg (not_le.2 hk)]

section critical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {r v : ℤ} {tg : ℕ+} {lam c0 : ℤ} {N : Matrix ι ι Lambda} {P : Matrix κ ι Lambda}
  {Q0 : Matrix ι κ Lambda} {Kr : Matrix (ι ⊕ κ) (ι ⊕ κ) Lambda} {ρ : ι → ℤ} {πr πc : κ → ℤ}

/-- **At zero extreme weight only the tight pairs contribute.**  If
`c₀ + β - β' - λ = 0`, the part of weight zero of `∂_{t_*}(r K c)` is the sum over the pairs with
`ρ' a = β` and `ρ' b = β'` of `r_a · ∂ K_{ab} · c_b`. -/
theorem ztop_dh_bilinear_zero (G : GradedKernel r v tg lam c0 N P Q0 Kr ρ πr πc)
    {rv cv : ι ⊕ κ → Lambda} {β β' : ℤ} (hr : RowVec G rv β) (hc : ColVec G cv β')
    (h0 : c0 + β - β' - lam = 0) :
    ztop (pivW r v) 0 (dh tg (∑ a, ∑ b, rv a * Kr a b * cv b)) =
      ∑ a, ∑ b, if Sum.elim ρ πr a = β ∧ Sum.elim ρ πc b = β' then
        rv a * dh tg (Kr a b) * cv b else 0 := by
  have := ztop_dh_bilinear G hr hc
  rw [h0] at this
  rw [this]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  by_cases hab : Sum.elim ρ πr a = β ∧ Sum.elim ρ πc b = β'
  · rw [if_pos hab]
    obtain ⟨h1, h2⟩ := hab
    have e1 : β - Sum.elim ρ πr a = 0 := by omega
    have e2 : Sum.elim ρ πc b - β' = 0 := by omega
    have e3 : c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam = 0 := by omega
    rw [e1, e2, e3]
    rw [ztop_zero_self (hr.bound a |>.mono (by omega)), ztop_zero_self (hc.bound b |>.mono (by omega)),
      ztop_zero_self (G.dK a b |>.mono (by omega))]
  · rw [if_neg hab]
    have hneg : Sum.elim ρ πr a |> fun x => β - x < 0 ∨
        c0 + Sum.elim ρ πr a - Sum.elim ρ πc b - lam < 0 ∨ Sum.elim ρ πc b - β' < 0 := by
      by_contra hcon
      push Not at hcon
      apply hab
      omega
    rcases hneg with h | h | h
    · rw [ztop_of_neg h]; simp
    · rw [ztop_of_neg h]; simp
    · rw [ztop_of_neg h]; simp

end critical

/-- A label of even potential `2 X` is `r X + z'` with `0 ≤ z' ≤ v`. -/
theorem pot_even_decomp {r v : ℤ} (hr : 0 < r) (hv : v < r) {z X : ℤ} (h : pot r v z = 2 * X) :
    ∃ z' : ℤ, z = r * X + z' ∧ 0 ≤ z' ∧ z' ≤ v := by
  have h1 := Int.emod_add_mul_ediv z r
  have h2 := Int.emod_nonneg z hr.ne'
  have h3 := Int.emod_lt_of_pos z hr
  unfold pot at h
  generalize z / r = q at *
  generalize z % r = u at *
  have hu : u ≤ v := by
    by_contra hu
    rw [if_neg hu] at h
    omega
  rw [if_pos hu] at h
  have hq : q = X := by omega
  refine ⟨u, ?_, h2, hu⟩
  rw [← hq, ← h1]; ring

/-- **The critical labels.**  Two labels of even potentials `2 X`, `2 Y` whose difference is
`r (X - Y) + v` are the row `r X + v` and the column `r Y`. -/
theorem critical_labels {r v : ℤ} (hr : 0 < r) (hv : v < r) {x y X Y : ℤ}
    (hx : pot r v x = 2 * X) (hy : pot r v y = 2 * Y) (hd : x - y = r * (X - Y) + v) :
    x = r * X + v ∧ y = r * Y := by
  obtain ⟨x', hx', hx0, hx1⟩ := pot_even_decomp hr hv hx
  obtain ⟨y', hy', hy0, hy1⟩ := pot_even_decomp hr hv hy
  constructor <;> nlinarith

end SkewRibbonRecognition
