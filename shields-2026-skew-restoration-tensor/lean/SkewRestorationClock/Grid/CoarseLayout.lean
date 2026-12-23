/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/CoarseLayout.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.TrialCoarseLow
import SkewRestorationClock.Grid.PrivateReturn

/-!
# The coarse layout before the least defect, and the head columns of a private interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:calibration`, proof): "By `lem:extension` no large interval contains `m` in either read.  In
particular every maximum starts after `m`", with `m < t p < S`.

* `children_end_by`: if `m` lies in no large interval `[a p, (a + l) p + w]`, every large interval
  starting at or before the band `m / p` ends at or before it (`a + l ≤ m / p`).  So the coarse
  system through `Q = m / p` consists of whole coarse children, and for `m < t p ≤ S` it satisfies
  `(Q + 1) p ≤ S`.
* `coarseNonsingular_of_blocks`, `CoarseNonsingular.shift`: the coarse square is block lower
  triangular, so it is nonsingular when the square of each block is, and a child placed at an offset
  has the square of the child; with `coarseNonsingular_of_injective` this gives the nonsingularity
  of the truncated square from the whole children and the neutral `1 × 1` blocks;
* `trial_lowCoeffs_of_layout`: `trial_lowCoeffs_of_coarse` at `Q = m / p` for such an `m`.
* `PrivateColumnsHeadZero`: the head rows of a private interval, in the form consumed by the
  compensated edge block: the columns `i p + r` (`w < r < p`) of `𝒦` vanish on the rows
  `k < i p + w + 1`.  With the rows `k < i p` of `PrivateRowsColumnsZero` it is the whole
  statement; the head rows are a named input (no restriction of `lem:strip` on the trial gives
  them).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino SkewRestorationClock.Strip PowerSeries

/-- **A position outside every large interval is not strictly inside a coarse child.** -/
theorem children_end_by {large : ℕ → ℕ → Prop} {p w m : ℕ} (hp : 0 < p)
    (hfree : ∀ a l, large a l → ¬ (a * p ≤ m ∧ m ≤ (a + l) * p + w)) {a l : ℕ} (hl : large a l)
    (ha : a ≤ m / p) : a + l ≤ m / p := by
  by_contra h
  refine hfree a l hl ⟨?_, ?_⟩
  · calc a * p ≤ (m / p) * p := Nat.mul_le_mul_right p ha
      _ ≤ m := Nat.div_mul_le_self m p
  · have h1 : m < (m / p + 1) * p := by
      have := Nat.div_add_mod m p
      have := Nat.mod_lt m hp
      rw [Nat.add_mul, one_mul]
      nlinarith
    have h2 : (m / p + 1) * p ≤ (a + l) * p := Nat.mul_le_mul_right p (by omega)
    omega

section Blocks

variable {K : Type*} [Field K]

theorem coarseSquare_mulVec_eq (c : K⟦X⟧) (Y X : Finset ℕ) (e : X) (u : Y → K) :
    (coarseSquare c Y X).mulVec u e = ∑ y ∈ Y, (if y ≤ (e : ℕ) then coeff ((e : ℕ) - y) c else 0) *
      (if h : y ∈ Y then u ⟨y, h⟩ else 0) := by
  classical
  simp only [Matrix.mulVec, dotProduct, coarseSquare, Matrix.of_apply]
  rw [← Finset.sum_coe_sort Y]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [y.2]

/-- **The coarse square is nonsingular when its diagonal blocks are.**  Let `bk` be a monotone block
index on positions (the coarse child or neutral site containing a position).  If the square of every
block (rows and columns of the same block) has trivial kernel, so has the whole square: it is block
lower triangular, since `c_{e-y} = 0` for `y > e`. -/
theorem coarseNonsingular_of_blocks {c : K⟦X⟧} {Y X : Finset ℕ} {bk : ℕ → ℕ} (hbk : Monotone bk)
    (hblock : ∀ j, CoarseNonsingular c (Y.filter fun y => bk y = j) (X.filter fun e => bk e = j)) :
    CoarseNonsingular c Y X := by
  classical
  intro v w hvw
  set u : Y → K := v - w with hu
  have hu0 : (coarseSquare c Y X).mulVec u = 0 := by
    rw [hu, Matrix.mulVec_sub, hvw, sub_self]
  have key : ∀ j, ∀ y : Y, bk y = j → u y = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      let Yj := Y.filter fun y => bk y = j
      let Xj := X.filter fun e => bk e = j
      let uj : Yj → K := fun y => u ⟨y.1, (Finset.mem_filter.1 y.2).1⟩
      have hj : (coarseSquare c Yj Xj).mulVec uj = (coarseSquare c Yj Xj).mulVec 0 := by
        rw [Matrix.mulVec_zero]
        funext e
        have hX : (e : ℕ) ∈ X ∧ bk e = j := Finset.mem_filter.1 e.2
        have h1 := congrFun hu0 ⟨e.1, hX.1⟩
        rw [coarseSquare_mulVec_eq] at h1
        rw [coarseSquare_mulVec_eq]
        rw [Pi.zero_apply] at h1 ⊢
        refine Eq.trans ?_ h1
        have e1 : ∑ y ∈ Yj, (if y ≤ (e : ℕ) then coeff ((e : ℕ) - y) c else 0) *
              (if h : y ∈ Yj then uj ⟨y, h⟩ else 0) =
            ∑ y ∈ Yj, (if y ≤ (e : ℕ) then coeff ((e : ℕ) - y) c else 0) *
              (if h : y ∈ Y then u ⟨y, h⟩ else 0) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy' : y ∈ Y := (Finset.mem_filter.1 hy).1
          simp [hy, hy', uj]
        rw [e1]
        refine Finset.sum_subset (Finset.filter_subset _ _) fun y hyY hyj => ?_
        have hbky : bk y ≠ j := fun h => hyj (Finset.mem_filter.2 ⟨hyY, h⟩)
        rcases lt_or_gt_of_ne hbky with hlt | hgt
        · have := ih _ hlt ⟨y, hyY⟩ rfl
          simp [hyY, this]
        · have hye : ¬ y ≤ (e : ℕ) := fun hle => by
            have := hbk hle
            omega
          simp [hye]
      have := hblock j hj
      intro y hy
      have := congrFun this ⟨y.1, Finset.mem_filter.2 ⟨y.2, hy⟩⟩
      simpa [uj] using this
  funext y
  have := key _ y rfl
  simpa [hu, sub_eq_zero] using this

/-- **The coarse square is invariant under a shift of the flags.**  The entry `c_{e-y}` depends only
on the difference, so a child placed at offset `a` has the square of the child. -/
theorem CoarseNonsingular.shift {c : K⟦X⟧} {Y X : Finset ℕ} (h : CoarseNonsingular c Y X) (a : ℕ) :
    CoarseNonsingular c (Y.image (· + a)) (X.image (· + a)) := by
  classical
  intro v w hvw
  set u : Y.image (· + a) → K := v - w with hu
  have hu0 : (coarseSquare c (Y.image (· + a)) (X.image (· + a))).mulVec u = 0 := by
    rw [hu, Matrix.mulVec_sub, hvw, sub_self]
  let u' : Y → K := fun y => u ⟨y.1 + a, Finset.mem_image_of_mem _ y.2⟩
  have hu' : (coarseSquare c Y X).mulVec u' = (coarseSquare c Y X).mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext e
    have h1 := congrFun hu0 ⟨e.1 + a, Finset.mem_image_of_mem _ e.2⟩
    rw [coarseSquare_mulVec_eq] at h1
    rw [coarseSquare_mulVec_eq, Pi.zero_apply]
    rw [Finset.sum_image (fun x _ y _ hxy => by simpa using hxy)] at h1
    rw [Pi.zero_apply] at h1
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl fun y hy => ?_
    have hy' : y + a ∈ Y.image (· + a) := Finset.mem_image_of_mem _ hy
    simp [hy, hy', u', Nat.add_sub_add_right]
  have := h hu'
  funext z
  obtain ⟨y, hy, hyz⟩ := Finset.mem_image.1 z.2
  have hz : z = ⟨y + a, Finset.mem_image_of_mem _ hy⟩ := Subtype.ext hyz.symm
  rw [hz]
  have := congrFun this ⟨y, hy⟩
  have h3 : u ⟨y + a, Finset.mem_image_of_mem _ hy⟩ = 0 := by simpa [u'] using this
  simpa [hu, sub_eq_zero] using h3

end Blocks

variable {ω : MarkedInner} {p : ℕ}

/-- **The trial's low coefficients at a position outside every large interval.**  With
`m < t p ≤ S`, the coarse system through `Q = m / p` has `(Q + 1) p ≤ S`.  The flags `Y`, `X` are
those of the coarse word through `Q`; by `children_end_by` they consist of whole coarse children
and neutral sites, so the nonsingularity of the truncated square is the block triangular assembly
of the child squares (`coarseNonsingular_of_injective`) and of the `1 × 1` neutral blocks with
`c_0 = 1`. -/
theorem trial_lowCoeffs_of_layout (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {m t : ℕ} (hmt : m < t * p) (htN : t ≤ N)
    {S : ℕ+} (htS : t * p ≤ (S : ℕ)) {s : ℕ} (hs : s < p) {Hc l : LambdaField⟦X⟧}
    (hHc : ∀ i, coeff i Hc = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    {Y X : Finset ℕ} (hY : ∀ y ∈ Y, 1 ≤ y ∧ y ≤ m / p) (hX : ∀ e ∈ X, e ≤ m / p)
    (hl0 : coeff 0 l = 1) (hlY : ∀ j, 1 ≤ j → j ≤ m / p → j ∉ Y → coeff j l = 0)
    (hlX : ∀ e ∈ X, coeff e (Hc * l) = 0) (hns : CoarseNonsingular Hc Y X) :
    LowCoeffs S m (diagU (ω.compose R) * gridExpand p l) := by
  have hp0 : 0 < p := by omega
  have hq : m / p < t := by
    rw [Nat.div_lt_iff_lt_mul hp0]; exact hmt
  refine trial_lowCoeffs_of_coarse hω hp hf hR hspR hRrow (Q := m / p) le_rfl (by omega)
    (le_trans (Nat.mul_le_mul_right p (by omega)) htS) hs hHc hY hX hl0 hlY hlX hns

section Head

variable {K : Type*} [Field K] {m : ℕ}

/-- **The head rows of a private interval.**  For every private interval `I_i` (`i < M`), the columns
`i p + r` (`w < r < p`) of `𝒦` vanish on every row before the window, the own head
`J_i = [i p, i p + w]` included.  Named input: the rows `k < i p` are `PrivateRowsColumnsZero`; the
head rows `i p ≤ k ≤ i p + w` follow from no restriction of `lem:strip` on the trial. -/
def PrivateColumnsHeadZero (Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w M : ℕ) : Prop :=
  ∀ i < M, ∀ r, w < r → r < p → ∀ k, k < i * p + w + 1 →
    Operators.ext Kmat k (i * p + r) = 0

/-- The earlier-band rows of `PrivateRowsColumnsZero` and the head rows give
`PrivateColumnsHeadZero`. -/
theorem PrivateColumnsHeadZero.of_rows_head {P Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {p w M : ℕ} (h : PrivateRowsColumnsZero P Kmat p w M)
    (hhead : ∀ i < M, ∀ r, w < r → r < p → ∀ k, i * p ≤ k → k < i * p + w + 1 →
      Operators.ext Kmat k (i * p + r) = 0) : PrivateColumnsHeadZero Kmat p w M := by
  intro i hi r hr1 hr2 k hk
  by_cases hk' : k < i * p
  · exact (h i hi r hr1 hr2).2 k hk'
  · exact hhead i hi r hr1 hr2 k (by omega) hk

end Head

end SkewRestorationClock.Grid
