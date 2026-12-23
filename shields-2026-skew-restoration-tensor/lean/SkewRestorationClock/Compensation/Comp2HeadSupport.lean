/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/Comp2HeadSupport.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2HeadSeries
import SkewRestorationClock.Compensation.Comp2GaugeSupport

/-!
# The coefficients of the two series of a spanning head

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
(`lem:native-pair`, proof): "The evaluated coframe puts the spanning head inside the initial support
of \(K\) in that read."

The creation column `headCreation` and the reversed terminal row `headTerminal` of
`Comp2HeadSeries` are supported on the column seats and (reversed) row seats of the head.  Their
coefficients are named:

* `creationCoeff a rows B i = -(B b)_i`, `b_i = a_{rows i}`: the coefficient of the creation column
  at the seat `cols (inl i)`;
* `terminalCoeff a cols B j = -(v B)_j`, `v_i = a_{w - cols i}`: the coefficient of the terminal
  row at the seat `rows (inl j)`.

`eval_coeff_headCreation_inl`, `eval_coeff_headCreation_not_mem`, `eval_coeff_headTerminal_inl`,
`eval_coeff_headTerminal_not_mem`: the coefficient of `headCreation` at the seat `cols (inl i)`
evaluates at the pole to `creationCoeff i` and is zero at a seat outside `cols`; the coefficient of
`headTerminal` at the reversed seat of `rows (inl j)` evaluates to `terminalCoeff j` and is zero at
the reversed seat of a seat outside `rows`.  `trunc_eq_of_inv_mul` and `coframeTensor_ne_zero` are
the series and tensor facts the evaluated-coframe step uses.

Sorry-free.
-/

open scoped Matrix BigOperators

namespace SkewRestorationClock.Compensation

open Polynomial PowerSeries SkewRestorationClock.Operators SkewAreaInduction

section Placed

variable {ι I R : Type*} [Fintype I] [Fintype ι] [DecidableEq ι] [CommRing R]

theorem placedAnchorOutput_apply (cols : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (b : I → R) (k : ι) :
    placedAnchorOutput cols B b k = ∑ j, if cols j = k then anchorOutput B b j else 0 := by
  unfold placedAnchorOutput
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (if cols j = k then (1 : R) else 0) * _ = _
  split_ifs <;> simp

theorem placedAnchorOutput_of_not_mem (cols : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (b : I → R)
    {k : ι} (hk : k ∉ Set.range cols) : placedAnchorOutput cols B b k = 0 := by
  rw [placedAnchorOutput_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg]
  rintro rfl
  exact hk ⟨j, rfl⟩

theorem placedAnchorOutput_inl (cols : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (b : I → R) (i : I) :
    placedAnchorOutput cols B b (cols (Sum.inl i)) = -(B *ᵥ b) i := by
  rw [placedAnchorOutput_apply, Finset.sum_eq_single (Sum.inl i)]
  · simp [anchorOutput]
  · intro j _ hj
    rw [if_neg]
    intro h
    exact hj (cols.injective h)
  · simp

theorem placedAnchorInput_apply (rows : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (v : I → R) (k : ι) :
    placedAnchorInput rows B v k = ∑ j, anchorInput B v j * (if rows j = k then 1 else 0) := by
  unfold placedAnchorInput
  simp only [Matrix.vecMul, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * (1 : Matrix ι ι R) (rows j) k = _
  simp [Matrix.one_apply]

theorem placedAnchorInput_of_not_mem (rows : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (v : I → R)
    {k : ι} (hk : k ∉ Set.range rows) : placedAnchorInput rows B v k = 0 := by
  rw [placedAnchorInput_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [if_neg (by rintro rfl; exact hk ⟨j, rfl⟩), mul_zero]

theorem placedAnchorInput_inl (rows : (I ⊕ Unit) ↪ ι) (B : Matrix I I R) (v : I → R) (i : I) :
    placedAnchorInput rows B v (rows (Sum.inl i)) = -(v ᵥ* B) i := by
  rw [placedAnchorInput_apply, Finset.sum_eq_single (Sum.inl i)]
  · simp [anchorInput]
  · intro j _ hj
    rw [if_neg (fun h => hj (rows.injective h)), mul_zero]
  · simp

end Placed

section Residue

variable {R : Type*} [CommRing R]

/-- A unit ratio through degree `n` gives equality through degree `n`: if `Ginv * G = 1` and
`Ginv * c ≡ 1`, then `G ≡ c`. -/
theorem trunc_eq_of_inv_mul (n : ℕ) {G Ginv c : PowerSeries R} (hGG : Ginv * G = 1)
    (h : PowerSeries.trunc n (Ginv * c) = PowerSeries.trunc n 1) :
    PowerSeries.trunc n G = PowerSeries.trunc n c := by
  have hh := congrArg (fun p : Polynomial R => PowerSeries.trunc n (G * (p : PowerSeries R))) h
  simp only [PowerSeries.trunc_mul_trunc, ← mul_assoc] at hh
  have e : G * Ginv = 1 := by rw [mul_comm]; exact hGG
  simpa only [e, one_mul, mul_one] using hh.symm

end Residue

section Tensor

variable {R : Type*} [CommRing R] [Nontrivial R] {w : ℕ}

theorem coframeTensor_corner (u v : PowerSeries R) :
    coframeTensor w u v 0 (Fin.last w) =
      PowerSeries.constantCoeff u * PowerSeries.constantCoeff v := by
  simp [coframeTensor, Matrix.vecMulVec_apply, coframeRow, coframeColumn, Fin.rev_last,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem coframeTensor_ne_zero {u v : PowerSeries R} (hu : PowerSeries.constantCoeff u = 1)
    (hv : PowerSeries.constantCoeff v = 1) : coframeTensor w u v ≠ 0 := by
  intro h
  have := congrArg (fun A : Matrix (Fin (w + 1)) (Fin (w + 1)) R => A 0 (Fin.last w)) h
  simp only [coframeTensor_corner, hu, hv, mul_one, Matrix.zero_apply] at this
  exact one_ne_zero this

end Tensor

section Coefficients

variable {L : Type*} [Field L] {w : ℕ} {I : Type*} [Fintype I] [DecidableEq I]

/-- **The creation coefficient at the column seat `cols (inl i)`**: `-(B b)_i` with `b_i` the
letter `a_{rows i}`. -/
noncomputable def creationCoeff (a : ℕ → L) (rows : (I ⊕ Unit) ↪ Fin (w + 1))
    (B : Matrix I I L) (i : I) : L :=
  -(B *ᵥ fun j => a (rows (Sum.inl j) : ℕ)) i

/-- **The terminal coefficient at the row seat `rows (inl j)`**: `-(v B)_j` with `v_i` the letter
`a_{w - cols i}`. -/
noncomputable def terminalCoeff (a : ℕ → L) (cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (B : Matrix I I L) (j : I) : L :=
  -((fun i => a (w - (cols (Sum.inl i) : ℕ))) ᵥ* B) j

theorem affineHeadRaw_col_zero (a : ℕ → L) {r : Fin (w + 1)} (hr : (r : ℕ) ≠ w) :
    (affineHeadRaw w a) r 0 = Polynomial.C (a r) := by
  simp [affineHeadRaw, Shields.toeplitzLower_apply, hr]

theorem affineHeadRaw_row_last (a : ℕ → L) {c : Fin (w + 1)} (hc : (c : ℕ) ≠ 0) :
    (affineHeadRaw w a) (Fin.last w) c = Polynomial.C (a (w - c)) := by
  have hcw : (c : ℕ) ≤ w := Nat.lt_succ_iff.mp c.isLt
  have : w - (c : ℕ) ≠ w := by omega
  simp [affineHeadRaw, Shields.toeplitzLower_apply, hcw, this]

theorem eval_coeff_headCreation_inl (α : L) (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (i : I) :
    evalRingHom α (PowerSeries.coeff (cols (Sum.inl i) : ℕ) (headCreation a rows cols B)) =
      creationCoeff a rows B i := by
  have hb : ∀ j, (affineHeadRaw w a) (rows (Sum.inl j)) (cols (Sum.inr ())) =
      Polynomial.C (a (rows (Sum.inl j) : ℕ)) := by
    intro j
    rw [hc]
    apply affineHeadRaw_col_zero
    intro h
    have : rows (Sum.inl j) = rows (Sum.inr ()) := by rw [hr]; exact Fin.ext (by simpa using h)
    exact Sum.inl_ne_inr (rows.injective this)
  have h1 : PowerSeries.coeff (cols (Sum.inl i) : ℕ) (headCreation a rows cols B) =
      placedAnchorOutput cols (B.map (Polynomial.C : L →+* L[X]))
        (fun j => (affineHeadRaw w a) (rows (Sum.inl j)) (cols (Sum.inr ())))
        (cols (Sum.inl i)) := by
    unfold headCreation
    change coframeColumn w _ (cols (Sum.inl i)) = _
    rw [coframe_column_window_series]
  rw [h1, placedAnchorOutput_inl]
  simp [creationCoeff, hb, Matrix.mulVec, dotProduct, Matrix.map_apply, Polynomial.eval_finset_sum]

theorem eval_coeff_headCreation_not_mem (α : L) (a : ℕ → L)
    (rows cols : (I ⊕ Unit) ↪ Fin (w + 1)) (B : Matrix I I L) {k : Fin (w + 1)}
    (hk : k ∉ Set.range cols) :
    PowerSeries.coeff (k : ℕ) (headCreation a rows cols B) = 0 := by
  unfold headCreation
  change coframeColumn w _ k = _
  rw [coframe_column_window_series]
  exact placedAnchorOutput_of_not_mem cols _ _ hk

theorem eval_coeff_headTerminal_inl (α : L) (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (hr : rows (Sum.inr ()) = Fin.last w) (hc : cols (Sum.inr ()) = 0) (B : Matrix I I L)
    (j : I) :
    evalRingHom α (PowerSeries.coeff ((rows (Sum.inl j)).rev : ℕ) (headTerminal a rows cols B)) =
      terminalCoeff a cols B j := by
  have hv : ∀ i, (affineHeadRaw w a) (rows (Sum.inr ())) (cols (Sum.inl i)) =
      Polynomial.C (a (w - (cols (Sum.inl i) : ℕ))) := by
    intro i
    rw [hr]
    apply affineHeadRaw_row_last
    intro h
    have : cols (Sum.inl i) = cols (Sum.inr ()) := by rw [hc]; exact Fin.ext h
    exact Sum.inl_ne_inr (cols.injective this)
  have h1 : PowerSeries.coeff ((rows (Sum.inl j)).rev : ℕ) (headTerminal a rows cols B) =
      placedAnchorInput rows (B.map (Polynomial.C : L →+* L[X]))
        (fun i => (affineHeadRaw w a) (rows (Sum.inr ())) (cols (Sum.inl i)))
        (rows (Sum.inl j)) := by
    unfold headTerminal
    change coframeColumn w _ (rows (Sum.inl j)).rev = _
    rw [coframe_column_window_series, Fin.rev_rev]
  rw [h1, placedAnchorInput_inl]
  simp [terminalCoeff, hv, Matrix.vecMul, dotProduct, Matrix.map_apply, Polynomial.eval_finset_sum]

theorem eval_coeff_headTerminal_not_mem (a : ℕ → L) (rows cols : (I ⊕ Unit) ↪ Fin (w + 1))
    (B : Matrix I I L) {s : Fin (w + 1)} (hs : s ∉ Set.range rows) :
    PowerSeries.coeff (s.rev : ℕ) (headTerminal a rows cols B) = 0 := by
  unfold headTerminal
  change coframeColumn w _ s.rev = _
  rw [coframe_column_window_series, Fin.rev_rev]
  exact placedAnchorInput_of_not_mem rows _ _ hs

end Coefficients

end SkewRestorationClock.Compensation
