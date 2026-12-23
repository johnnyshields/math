/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.NativeExtCuts
import SkewRestorationBash.Exit.NativeGridCoeffCases

/-!
# The forward coframe of an actual parent is a weak coframe of its labeled exterior

For a connected parent `H` whose first `k` bands have the blocks of the labeled exterior
`ExtOK p I C lab k` (`HasBlocks`), the coefficients of `profileForwardCoframe (cellProfile H).2`
form a weak coframe of the exterior below `k p`: the coefficient at `0` is `1`, it vanishes off the
proper columns, and the row equation holds at every proper row.  Hence they agree below `k p` with
the forward coframe of the exterior profile.

Sorry-free.
-/

namespace SkewRestorationBash

namespace Recurrence

open SkewGluing SkewRibbonPeriod SkewRibbonPeriod.Response BandUnion PeriodBand Matrix HeadCoeff

/-- **The row equation of the forward coframe of any profile**, at each proper row. -/
theorem forward_row_eq {n : ℕ} (P : Profile n) (i : Fin n) :
    ∑ c ∈ Finset.range ((P.xi i.succ).toNat + 1), iotaLetters ((P.xi i.succ).toNat - c) *
      (profileForwardCoframe P).coeff c = 0 := by
  classical
  have hCpos : ∀ i : Fin n, 0 < wholeProperColFlags P i := by
    intro i
    change 0 < P.zeta i.castSucc
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  have hcoef : ∀ c, (profileForwardCoframe P).coeff c =
      (if c = 0 then 1 else 0) - ∑ j, if (wholeProperColFlags P j).toNat = c then
        srcU (wholeProperRowFlags P) (wholeProperColFlags P) j else 0 :=
    fun c => coeff_srcR _ _ c
  have hdet : (jtMatrix (wholeProperRowFlags P) (wholeProperColFlags P)).det ≠ 0 :=
    kappa_ne_zero_profile P
  have hMu : srcMat (wholeProperRowFlags P) (wholeProperColFlags P) *ᵥ
      srcU (wholeProperRowFlags P) (wholeProperColFlags P) =
      srcB (wholeProperRowFlags P) := by
    unfold srcU
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (srcMat_unit _ _ hdet),
      Matrix.one_mulVec]
  have hrowi := congrFun hMu i
  simp only [Matrix.mulVec, dotProduct, srcMat, Matrix.map_apply, jtMatrix, Matrix.of_apply,
    srcB] at hrowi
  have hpos : 0 < P.xi i.succ := P.xi_pos _
  have hI' : wholeProperRowFlags P i = (((P.xi i.succ).toNat : ℕ) : ℤ) := by
    change P.xi i.succ = _
    omega
  simp only [hcoef]
  rw [conv_srcR_aux _ hCpos _ ((P.xi i.succ).toNat)]
  rw [sub_eq_zero]
  rw [hI'] at hrowi
  rw [hrowi, iotaLetters_eq _ (Nat.cast_nonneg _), Int.toNat_natCast]

/-- The coefficient of the forward coframe of a profile at `0` is `1`. -/
theorem forward_coeff_zero {n : ℕ} (P : Profile n) : (profileForwardCoframe P).coeff 0 = 1 := by
  classical
  have hCpos : ∀ i : Fin n, 0 < wholeProperColFlags P i := by
    intro i
    change 0 < P.zeta i.castSucc
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  rw [show (profileForwardCoframe P).coeff 0 = _ from coeff_srcR _ _ 0]
  simp only [if_true]
  rw [Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [if_neg]
  have := hCpos j
  omega

/-- The coefficient of the forward coframe of a profile vanishes off the proper columns. -/
theorem forward_coeff_supp {n : ℕ} (P : Profile n) {c : ℕ} (hc : c ≠ 0)
    (hcol : ¬ ∃ i : Fin n, P.zeta i.castSucc = (c : ℤ)) :
    (profileForwardCoframe P).coeff c = 0 := by
  classical
  have hCpos : ∀ i : Fin n, 0 < wholeProperColFlags P i := by
    intro i
    change 0 < P.zeta i.castSucc
    have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    have := P.zeta_last
    omega
  rw [show (profileForwardCoframe P).coeff c = _ from coeff_srcR _ _ c]
  rw [if_neg hc, zero_sub, neg_eq_zero]
  apply Finset.sum_eq_zero
  intro j _
  rw [if_neg]
  intro hj
  apply hcol
  refine ⟨j, ?_⟩
  change wholeProperColFlags P j = (c : ℤ)
  have := hCpos j
  omega

variable {p k : ℕ} {I C : Finset ℕ} {lab : ℕ → Band}

/-- **The first `k` bands of the parent `H` have the blocks of the labeled exterior.** -/
def HasBlocks (p : ℕ) (H : Diagram) (k : ℕ) (I C : Finset ℕ) (lab : ℕ → Band) : Prop :=
  ∀ m, m < k → rowsBlock p H k m = rowsB I lab k m ∧ colsBlock p H k m = colsB C lab k m

theorem HasBlocks.rows_union {H : Diagram} (hb : HasBlocks p H k I C lab) :
    unionAt p k (rowsBlock p H k) = unionAt p k (rowsB I lab k) := by
  ext x
  rw [mem_unionAt_iff, mem_unionAt_iff]
  constructor
  · rintro ⟨m, hm, z, hz, rfl⟩
    exact ⟨m, hm, z, by rw [← (hb m hm).1]; exact hz, rfl⟩
  · rintro ⟨m, hm, z, hz, rfl⟩
    exact ⟨m, hm, z, by rw [(hb m hm).1]; exact hz, rfl⟩

theorem HasBlocks.cols_union {H : Diagram} (hb : HasBlocks p H k I C lab) :
    unionAt p k (colsBlock p H k) = unionAt p k (colsB C lab k) := by
  ext x
  rw [mem_unionAt_iff, mem_unionAt_iff]
  constructor
  · rintro ⟨m, hm, z, hz, rfl⟩
    exact ⟨m, hm, z, by rw [← (hb m hm).2]; exact hz, rfl⟩
  · rintro ⟨m, hm, z, hz, rfl⟩
    exact ⟨m, hm, z, by rw [(hb m hm).2]; exact hz, rfl⟩

theorem mem_extRows_iff_union {r : ℕ} :
    r ∈ extRows p I lab k ↔ r ∈ unionAt p k (rowsB I lab k) := by
  rw [mem_extRows, mem_unionAt_iff]
  constructor
  · rintro ⟨a, ha, y, hy, rfl⟩
    refine ⟨a, ha, y, ?_, by ring⟩
    unfold rowsB; rw [if_pos ha]; exact hy
  · rintro ⟨a, ha, y, hy, rfl⟩
    refine ⟨a, ha, y, ?_, by ring⟩
    unfold rowsB at hy; rw [if_pos ha] at hy; exact hy

theorem mem_extCols_iff_union {c : ℕ} (hc : c ≠ 0) :
    c ∈ extCols p C lab k ↔ c ∈ unionAt p k (colsB C lab k) := by
  rw [mem_extCols, mem_unionAt_iff]
  constructor
  · rintro (h0 | ⟨a, ha, y, hy, rfl⟩)
    · exact absurd h0 hc
    · refine ⟨a, ha, y, ?_, by ring⟩
      unfold colsB; rw [if_pos ha]; exact hy
  · rintro ⟨a, ha, y, hy, rfl⟩
    refine Or.inr ⟨a, ha, y, ?_, by ring⟩
    unfold colsB at hy; rw [if_pos ha] at hy; exact hy

/-- **The forward coframe of the actual parent is a weak coframe of its labeled exterior.** -/
theorem actual_isWeakCoframe {H : Diagram} (hD : IsConnectedSkew H) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1) (hp : 0 < p)
    (hb : HasBlocks p H k I C lab) :
    IsWeakCoframe iotaLetters (extRows p I lab k) (extCols p C lab k) (k * p)
      (fun c => (profileForwardCoframe (cellProfile H).2).coeff c) := by
  classical
  refine ⟨forward_coeff_zero _, ?_, ?_⟩
  · intro c hc hcn
    have hc0 : c ≠ 0 := fun h0 => hcn (mem_extCols.mpr (Or.inl h0))
    refine forward_coeff_supp _ hc0 fun ⟨i, hi⟩ => hcn ?_
    have hY : Yw H (c : ℤ) = 1 :=
      (proper_col_value_iff H hD hN (Nat.pos_of_ne_zero hc0) (by omega)).mp ⟨i, hi⟩
    have hmem := (mem_unionAt_cols hp H k c).mpr ⟨Nat.pos_of_ne_zero hc0, hc, hY⟩
    rw [hb.cols_union] at hmem
    exact (mem_extCols_iff_union hc0).mpr hmem
  · intro r hr hrN
    have hmem := mem_extRows_iff_union.mp hr
    rw [← hb.rows_union, mem_unionAt_rows hp H k r] at hmem
    obtain ⟨hr1, _, hX⟩ := hmem
    obtain ⟨i, hi⟩ := (proper_row_value_iff H hD hN hr1 (by omega)).mpr hX
    have := forward_row_eq (cellProfile H).2 i
    rw [hi, Int.toNat_natCast] at this
    exact this

/-- **Below `k p` the forward coframe of the actual parent is the forward coframe of the exterior
profile.** -/
theorem actual_coeff_eq_ext {H : Diagram} (hD : IsConnectedSkew H) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1)
    (h : ExtOK p I C lab k) (hk : 0 < k) (hb : HasBlocks p H k I C lab) {c : ℕ} (hc : c < k * p) :
    (profileForwardCoframe (cellProfile H).2).coeff c =
      (profileForwardCoframe (extProfile h hk)).coeff c :=
  extProfile_unique h hk _ (actual_isWeakCoframe hD hN hkN h.hp hb) c hc

/-- **The forward coframe of the actual parent at the grid `j p` is the series of its labels.** -/
theorem actual_grid_coeff {H : Diagram} (hD : IsConnectedSkew H) {N0 : ℕ}
    (hN : (cellProfile H).2.xi 0 = ((N0 + 1 : ℕ) : ℤ)) (hkN : k * p ≤ N0 + 1)
    (h : ExtOK p I C lab k) (hk : 0 < k) (hb : HasBlocks p H k I C lab)
    (hnv : Nonvanishing p I C (baseCoframe h hk)) {j : ℕ} (hj : j < k) :
    (profileForwardCoframe (cellProfile H).2).coeff (j * p) =
      gridU p iotaLetters (baseCoframe h hk) lab j := by
  rw [actual_coeff_eq_ext hD hN hkN h hk hb (Nat.mul_lt_mul_of_pos_right hj h.hp)]
  exact extCoframe_grid_coeff h hk hnv hj

end Recurrence

end SkewRestorationBash
