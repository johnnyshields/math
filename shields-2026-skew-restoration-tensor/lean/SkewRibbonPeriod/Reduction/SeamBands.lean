-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Reduction/SeamBands.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Reduction/SeamBands.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Reduction/SeamBands.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.BandBorder
import SkewRibbonPeriod.Coincident.Chart.SeamRecursion

/-!
# The weighted seam polynomial with one port ratio per band

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"): "Across different bands the
only remaining port has row residue `u` and column residue `0`.  Its actual signed inverse ratio is
`q_i = (M(B_i)^{-1})_{0,u}`.  All other low rows and columns are eliminated by their complete
inverses ... Expansion of the ordered block inverse gives the entire polynomial"
`eq:weighted-seam-ribbon`.

`bandMatV L M j0 k0 x` is the `(L+1)`-band matrix whose diagonal band `a` carries its own square
block `M a`, with the single port entry `x_{a-b}` at row `(a, j0)` and column `(b, k0)` for `b < a`;
`borderMatV` adds the end column `c` in band `0` and the end row `r` in band `L`.  For invertible
blocks, with the band ratios `q_a = (M_a^{-1})_{k0, j0}` (`portQ`),
`det borderMatV = ∏_a det M_a · (M_0^{-1} c)_{k0} · (r M_L^{-1})_{j0} · W_L(x; q)`
(`det_borderMatV`), where `W_L(x; q) = seamSum x q 0 L` is the weighted seam polynomial with the
port ratio `q_i` of band `i` at the cut `i`.  With all blocks equal this is `det_borderMat`.

The row solution of the band system is written in closed form through the seam sums
`seamSum x q b L` of the successive left ends, and the first-cut recursion `seamSum_first_cut` is
exactly the statement that it solves the system (`ySol_vecMul`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix Finset

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- The band matrix with block `M a` on band `a` and ports `x_{a-b}` at row `(a, j0)`,
column `(b, k0)`. -/
def bandMatV (L : ℕ) (M : ℕ → Matrix n n K) (j0 k0 : n) (x : ℕ → K) :
    Matrix (Fin (L + 1) × n) (Fin (L + 1) × n) K :=
  Matrix.of fun p q => (if p.1 = q.1 then M p.1 p.2 q.2 else 0) +
    (if q.1 < p.1 ∧ p.2 = j0 ∧ q.2 = k0 then x ((p.1 : ℕ) - q.1) else 0)

/-- The bordered band matrix with one block per band. -/
def borderMatV (L : ℕ) (M : ℕ → Matrix n n K) (j0 k0 : n) (x : ℕ → K) (c r : n → K) :
    Matrix ((Fin (L + 1) × n) ⊕ Unit) ((Fin (L + 1) × n) ⊕ Unit) K :=
  fromBlocks (bandMatV L M j0 k0 x) (endCol L c) (endRow L r) 0

/-- The port ratio `q_a = (M_a^{-1})_{k0, j0}` of band `a`. -/
noncomputable def portQ (M : ℕ → Matrix n n K) (j0 k0 : n) (a : ℕ) : K := (M a)⁻¹ k0 j0

theorem det_bandMatV (L : ℕ) (M : ℕ → Matrix n n K) (j0 k0 : n) (x : ℕ → K) :
    (bandMatV L M j0 k0 x).det = ∏ a : Fin (L + 1), (M a).det := by
  have h : (bandMatV L M j0 k0 x)ᵀ.BlockTriangular (fun p => p.1) := by
    intro i j hij
    simp only at hij
    have h1 : i.1 ≠ j.1 := hij.ne'
    have h2 : ¬ (i.1 < j.1) := not_lt.mpr hij.le
    simp [bandMatV, transpose_apply, h2, Ne.symm h1]
  rw [← det_transpose, BlockTriangular.det_fintype h]
  refine Finset.prod_congr rfl fun k _ => ?_
  let e : n ≃ {i : Fin (L + 1) × n // i.1 = k} :=
    { toFun := fun a => ⟨(k, a), rfl⟩
      invFun := fun i => i.1.2
      left_inv := fun a => rfl
      right_inv := by rintro ⟨⟨a, b⟩, h⟩; simp only at h; subst h; rfl }
  rw [← det_submatrix_equiv_self e, ← det_transpose (M k)]
  congr 1
  ext a b
  simp [toSquareBlock, toSquareBlockProp, e, bandMatV, transpose_apply]

section Solve

variable (L : ℕ) (M : ℕ → Matrix n n K) (j0 k0 : n) (x : ℕ → K) (c r : n → K)

/-- The end factor `(r M_L^{-1})_{j0}`. -/
noncomputable def endRho : K := (r ᵥ* (M L)⁻¹) j0

/-- The port weight `∑_{a > b} x_{a-b} y_{a, j0}` read by band `b`, in closed form. -/
noncomputable def portS (b : ℕ) : K :=
  if b = L then 0 else endRho L M j0 r * seamSum x (portQ M j0 k0) b L

/-- The row solution of `y · bandMatV = endRow r`, band by band. -/
noncomputable def ySol : Fin (L + 1) × n → K := fun p =>
  (if (p.1 : ℕ) = L then (r ᵥ* (M L)⁻¹) p.2 else 0) - portS L M j0 k0 x r p.1 * (M p.1)⁻¹ k0 p.2

theorem sum_fin_gt (f : ℕ → K) (b : Fin (L + 1)) :
    ∑ a : Fin (L + 1), (if b < a then f a else 0) = ∑ a ∈ Ioc (b : ℕ) L, f a := by
  have := Fin.sum_univ_eq_sum_range (fun a => if (b : ℕ) < a then f a else 0) (L + 1)
  simp only [Fin.lt_def]
  rw [this, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext a
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  omega

/-- The port weights of the closed-form solution are the seam sums: the first-cut recursion. -/
theorem ySol_port_sum (b : Fin (L + 1)) :
    ∑ a ∈ Ioc (b : ℕ) L, x (a - b) * ((if a = L then endRho L M j0 r else 0) -
      portS L M j0 k0 x r a * portQ M j0 k0 a) = portS L M j0 k0 x r b := by
  have hb := b.2
  by_cases hbL : (b : ℕ) = L
  · rw [hbL]; simp [portS]
  · have hsplit : Ioc (b : ℕ) L = insert L (Ioo (b : ℕ) L) := by
      ext a; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]; omega
    have hnot : L ∉ Ioo (b : ℕ) L := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hin : ∀ a ∈ Ioo (b : ℕ) L, x (a - b) * ((if a = L then endRho L M j0 r else 0) -
        portS L M j0 k0 x r a * portQ M j0 k0 a) =
        - (endRho L M j0 r * (portQ M j0 k0 a * x (a - b) * seamSum x (portQ M j0 k0) a L)) := by
      intro a ha
      have haL : a ≠ L := (Finset.mem_Ioo.mp ha).2.ne
      simp only [haL, ↓reduceIte, portS]
      ring
    rw [Finset.sum_congr rfl hin, Finset.sum_neg_distrib, ← Finset.mul_sum]
    simp only [↓reduceIte, portS, hbL]
    rw [seamSum_first_cut x (portQ M j0 k0) b L]
    ring

theorem ySol_vecMul (hM : ∀ a ≤ L, (M a).det ≠ 0) :
    ySol L M j0 k0 x r ᵥ* bandMatV L M j0 k0 x = fun p => if p.1 = Fin.last L then r p.2 else 0 := by
  funext ⟨b, k⟩
  have hMb : (M b)⁻¹ * M b = 1 :=
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hM b (Nat.lt_succ_iff.mp b.2)))
  simp only [vecMul, dotProduct, Fintype.sum_prod_type, bandMatV, of_apply, mul_add,
    Finset.sum_add_distrib, mul_ite, mul_zero]
  have p1 : ∑ a : Fin (L + 1), ∑ j, (if a = b then ySol L M j0 k0 x r (a, j) * M a j k else 0) =
      (if (b : ℕ) = L then r k else 0) - (if k = k0 then portS L M j0 k0 x r b else 0) := by
    have e1 : ∀ a : Fin (L + 1), ∑ j, (if a = b then ySol L M j0 k0 x r (a, j) * M a j k else 0) =
        if a = b then ∑ j, ySol L M j0 k0 x r (a, j) * M a j k else 0 := by
      intro a; split_ifs <;> simp
    simp only [e1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    unfold ySol
    simp only [sub_mul, Finset.sum_sub_distrib]
    have hA : ∑ j, (if (b : ℕ) = L then (r ᵥ* (M L)⁻¹) j else 0) * M b j k =
        if (b : ℕ) = L then r k else 0 := by
      split_ifs with h
      · have hML : (M L)⁻¹ * M L = 1 := by rw [← h]; exact hMb
        have := congrFun (Matrix.vecMul_vecMul r (M L)⁻¹ (M L)) k
        rw [hML, Matrix.vecMul_one] at this
        rw [← this, h]; rfl
      · simp
    have hB : ∑ j, portS L M j0 k0 x r b * (M b)⁻¹ k0 j * M b j k =
        if k = k0 then portS L M j0 k0 x r b else 0 := by
      have : ∑ j, portS L M j0 k0 x r b * (M b)⁻¹ k0 j * M b j k =
          portS L M j0 k0 x r b * ((M b)⁻¹ * M b) k0 k := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [this, hMb, Matrix.one_apply]
      by_cases hk : k = k0
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rw [hA, hB]
  have p2 : ∑ a : Fin (L + 1), ∑ j, (if b < a ∧ j = j0 ∧ k = k0 then
      ySol L M j0 k0 x r (a, j) * x ((a : ℕ) - b) else 0) =
      if k = k0 then portS L M j0 k0 x r b else 0 := by
    have e1 : ∀ a : Fin (L + 1), ∑ j, (if b < a ∧ j = j0 ∧ k = k0 then
        ySol L M j0 k0 x r (a, j) * x ((a : ℕ) - b) else 0) =
        if k = k0 then (if b < a then x ((a : ℕ) - b) * ((if (a : ℕ) = L then endRho L M j0 r
          else 0) - portS L M j0 k0 x r a * portQ M j0 k0 a) else 0) else 0 := by
      intro a
      by_cases hk : k = k0
      · by_cases hb : b < a
        · simp only [hk, hb, true_and, and_true, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
          simp only [ySol, endRho, portQ]
          ring
        · simp [hk, hb]
      · simp [hk]
    simp only [e1]
    by_cases hk : k = k0
    · simp only [hk, ↓reduceIte]
      rw [sum_fin_gt L (fun a => x (a - b) * ((if a = L then endRho L M j0 r else 0) -
        portS L M j0 k0 x r a * portQ M j0 k0 a)) b]
      exact ySol_port_sum L M j0 k0 x r b
    · simp [hk]
  rw [p1, p2]
  have hb : (b = Fin.last L) ↔ ((b : ℕ) = L) := by rw [Fin.ext_iff, Fin.val_last]
  by_cases h : (b : ℕ) = L
  · simp only [hb.mpr h, Fin.val_last, ↓reduceIte]; ring
  · simp only [h, mt hb.mp h, ↓reduceIte]; ring

theorem det_borderMatV (hM : ∀ a ≤ L, (M a).det ≠ 0) (hL : 0 < L) :
    (borderMatV L M j0 k0 x c r).det =
      (∏ a : Fin (L + 1), (M a).det) * ((M 0)⁻¹ *ᵥ c) k0 * endRho L M j0 r *
        seamSum x (portQ M j0 k0) 0 L := by
  have hA : IsUnit (bandMatV L M j0 k0 x).det := by
    rw [det_bandMatV]
    exact isUnit_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun a _ =>
      hM a (Nat.lt_succ_iff.mp a.2))
  let _ : Invertible (bandMatV L M j0 k0 x) := Matrix.invertibleOfIsUnitDet _ hA
  have hy : (fun p : Fin (L + 1) × n => if p.1 = Fin.last L then r p.2 else 0) ᵥ*
      ⅟(bandMatV L M j0 k0 x) = ySol L M j0 k0 x r := by
    rw [← ySol_vecMul L M j0 k0 x r hM, Matrix.vecMul_vecMul, mul_invOf_self, Matrix.vecMul_one]
  unfold borderMatV
  rw [det_fromBlocks₁₁, det_bandMatV, Matrix.det_unique (n := Unit)]
  have hent : ((0 : Matrix Unit Unit K) - endRow L r * ⅟(bandMatV L M j0 k0 x) * endCol L c)
      default default = endRho L M j0 r * seamSum x (portQ M j0 k0) 0 L * ((M 0)⁻¹ *ᵥ c) k0 := by
    have e1 : (endRow L r * ⅟(bandMatV L M j0 k0 x) * endCol L c) default default =
        ∑ p : Fin (L + 1) × n, ySol L M j0 k0 x r p * (if p.1 = 0 then c p.2 else 0) := by
      have hmul : ∀ (u : Unit) (p : Fin (L + 1) × n),
          (endRow L r * ⅟(bandMatV L M j0 k0 x)) u p =
          ((fun p : Fin (L + 1) × n => if p.1 = Fin.last L then r p.2 else 0) ᵥ*
            ⅟(bandMatV L M j0 k0 x)) p := by
        intro u p
        simp [Matrix.mul_apply, vecMul, dotProduct, endRow]
      rw [Matrix.mul_apply]
      simp only [hmul, hy, endCol, of_apply]
    have e2 : ∀ k, ySol L M j0 k0 x r ((0 : Fin (L + 1)), k) =
        (if (0 : ℕ) = L then (r ᵥ* (M L)⁻¹) k else 0) - portS L M j0 k0 x r 0 * (M 0)⁻¹ k0 k := by
      intro k; rfl
    have e3 : (0 : Matrix Unit Unit K) default default = 0 := rfl
    simp only [Matrix.sub_apply, e3, e1, zero_sub]
    rw [Fintype.sum_prod_type]
    simp only [mul_ite, mul_zero]
    have e4 : ∀ b : Fin (L + 1), ∑ k, (if b = 0 then ySol L M j0 k0 x r (b, k) * c k else 0) =
        if b = 0 then ∑ k, ySol L M j0 k0 x r (b, k) * c k else 0 := by
      intro b; split_ifs <;> simp
    simp only [e4, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, e2]
    have hL0 : (0 : ℕ) ≠ L := hL.ne
    have hp : portS L M j0 k0 x r 0 = endRho L M j0 r * seamSum x (portQ M j0 k0) 0 L := by
      rw [portS]; simp only [hL0, ↓reduceIte]
    simp only [hL0, ↓reduceIte, zero_sub, hp, neg_mul, Finset.sum_neg_distrib, neg_neg]
    rw [mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hent]
  ring

end Solve

end SkewRibbonPeriod
