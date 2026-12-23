/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/CellDot.lean (spanning ribbon head inclusions (prop:spanning chain))
import SkewRestorationClock.Cell.CopyDot
import SkewRestorationClock.Cell.CopyPair
import SkewRestorationClock.Cell.Statements
import SkewRestorationClock.Ribbon.HeadCuts

/-!
# The derivative of the cell vector `d`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:two-starts`, `eq:cell-dot`): "In the quotient defining `d_σ` the two log
derivatives on the first shifted head are the negatives of the intrinsic terminal and parent start
actions; there is no earlier change."

* `coeff_dlog`: for `Q = 1 + O(z^p)` the coefficients of `(D Q) / Q` below `2 p` are `0` below `p`
  and `D Q_k` from `p` on.
* `properP_head_eq`: when the intrinsic action `P_A ψ` vanishes on the rows `g + c`, `c < p`
  ("no earlier change"), on the head `g + p + [0, w]` it equals the action of the proper block
  `blk (properP ..) (g + p)`;
* `cell_dot_d`: `D d_i` is the board block at `p` minus the proper block at `g + p`, acting on `u`
  (the vanishing below `p` follows from `dot_quotient` and a cut of the board at `p`);
* `dot_b_of_read`, `dot_b_pair`: `eq:cell-dot` for the vectors `b_σ` of `cell_blocks_pair`, for a
  cell that starts at the first internal head in the read (`g = p`; `y.rev = p` in the turned read).

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewRestorationClock.Operators SkewRestorationClock.Domino SkewRestorationClock.Ribbon Matrix
  Finset PowerSeries

variable {K : Type*} [Field K]

/-- The inverse of `1 + O(z^p)` is `1 + O(z^p)`. -/
theorem coeff_inv_low (Q : K⟦X⟧) {p : ℕ} (h0 : constantCoeff Q = 1)
    (hmid : ∀ k, 1 ≤ k → k < p → coeff k Q = 0) {b : ℕ} (hb : b < p) :
    coeff b Q⁻¹ = if b = 0 then 1 else 0 := by
  have hQ : Q * Q⁻¹ = 1 := PowerSeries.mul_inv_cancel Q (by rw [h0]; exact one_ne_zero)
  rcases Nat.eq_zero_or_pos b with rfl | hb0
  · rw [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0]; simp
  · have h := congrArg (coeff b) hQ
    rw [coeff_mul, coeff_one] at h
    simp only [hb0.ne', if_false] at h ⊢
    rw [Finset.sum_eq_single (0, b)] at h
    · simpa [coeff_zero_eq_constantCoeff_apply, h0] using h
    · rintro ⟨a, c⟩ hac hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
      have ha : a ≠ 0 := fun h' => hne (by
        simp only [Prod.mk.injEq]
        exact ⟨h', by simp only at hs; omega⟩)
      rw [hmid a (by omega) (by omega), zero_mul]
    · intro h'
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h'

/-- **The coefficients of `(D Q) / Q` below `2 p`** for `Q = 1 + O(z^p)`. -/
theorem coeff_dlog (D : Derivation ℤ K K) (Q : K⟦X⟧) {p : ℕ} (h0 : constantCoeff Q = 1)
    (hmid : ∀ k, 1 ≤ k → k < p → coeff k Q = 0) {k : ℕ} (hk : k < 2 * p) :
    coeff k (serD D Q * Q⁻¹) = if p ≤ k then D (coeff k Q) else 0 := by
  have hDQ : ∀ a, a < p → D (coeff a Q) = 0 := by
    intro a ha
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · rw [coeff_zero_eq_constantCoeff_apply, h0]; exact D.map_one_eq_zero
    · rw [hmid a ha0 ha, map_zero]
  rw [coeff_mul]
  by_cases hkp : p ≤ k
  · simp only [hkp, if_true]
    rw [Finset.sum_eq_single (k, 0)]
    · simp [coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv, h0]
    · rintro ⟨a, c⟩ hac hne
      have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
      simp only at hs
      by_cases hap : a < p
      · rw [coeff_serD, hDQ a hap, zero_mul]
      · have hc : c ≠ 0 := fun h' => hne (by simp only [Prod.mk.injEq]; exact ⟨by omega, h'⟩)
        rw [coeff_inv_low Q h0 hmid (by omega)]
        simp [hc]
    · intro h'
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h'
  · simp only [hkp, if_false]
    refine Finset.sum_eq_zero fun ⟨a, c⟩ hac => ?_
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
    simp only at hs
    rw [coeff_serD, hDQ a (by omega), zero_mul]

/-- Coefficients of a product with `1 + O(z^p)` below `p`. -/
theorem coeff_mul_low (F E : K⟦X⟧) {p : ℕ}
    (hE : ∀ c, c < p → coeff c E = if c = 0 then 1 else 0) {k : ℕ} (hk : k < p) :
    coeff k (F * E) = coeff k F := by
  rw [coeff_mul, Finset.sum_eq_single (k, 0)]
  · simp [hE 0 (by omega)]
  · rintro ⟨a, c⟩ hac hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
    have hc : c ≠ 0 := fun h' => hne (by
      simp only [Prod.mk.injEq]; exact ⟨by simp only at hs; omega, h'⟩)
    rw [hE c (by simp only at hs; omega)]
    simp [hc]
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h'

section Read

variable {m : ℕ} {H : K⟦X⟧} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}
  {g y : Fin (m + 1)} {p w : ℕ} {W : K⟦X⟧}

/-- The driver `z^p u` read from `g`: zero below `g + p` and `u` on the head `g + p + [0, w]`. -/
theorem phiVec_apply (u : Fin (w + 1) → K) (z : Fin (m + 1)) :
    phiVec (X ^ p * ofVec w u) g z =
      if hz : (g : ℕ) + p ≤ z ∧ (z : ℕ) - (g + p) < w + 1 then
        u ⟨(z : ℕ) - (g + p), hz.2⟩ else 0 := by
  unfold phiVec
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases h1 : (g : ℕ) ≤ z
  · by_cases h2 : p ≤ (z : ℕ) - g
    · by_cases h3 : (z : ℕ) - g - p < w + 1
      · have hz : (g : ℕ) + p ≤ z ∧ (z : ℕ) - (g + p) < w + 1 := ⟨by omega, by omega⟩
        rw [dif_pos hz, if_pos h1, if_pos h2, coeff_ofVec_of_lt _ h3]
        congr 1
        exact Fin.ext (by simp only; omega)
      · have hz : ¬ ((g : ℕ) + p ≤ z ∧ (z : ℕ) - (g + p) < w + 1) := fun h => h3 (by omega)
        rw [dif_neg hz, if_pos h1, if_pos h2, coeff_ofVec_of_not_lt _ h3]
    · have hz : ¬ ((g : ℕ) + p ≤ z ∧ (z : ℕ) - (g + p) < w + 1) := fun h => h2 (by omega)
      rw [dif_neg hz, if_pos h1, if_neg h2]
  · have hz : ¬ ((g : ℕ) + p ≤ z ∧ (z : ℕ) - (g + p) < w + 1) := fun h => h1 (by omega)
    rw [dif_neg hz, if_neg h1]

/-- **A matrix acting on a window vector** reads off its principal block on the window. -/
theorem mulVec_window {s : ℕ} (hs : s + w < m + 1) (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (ψ : Fin (m + 1) → K) (u : Fin (w + 1) → K)
    (hψ : ∀ z : Fin (m + 1), ψ z = if hz : s ≤ (z : ℕ) ∧ (z : ℕ) - s < w + 1 then
      u ⟨(z : ℕ) - s, hz.2⟩ else 0) (i : Fin (w + 1)) :
    (M *ᵥ ψ) ⟨s + i, by have := i.2; omega⟩ = (blk M s hs *ᵥ u) i := by
  simp only [Matrix.mulVec, dotProduct, blk, Matrix.of_apply]
  set e : Fin (w + 1) → Fin (m + 1) := fun j => ⟨s + j, by have := j.2; omega⟩ with he
  have hinj : Function.Injective e := fun a b h => Fin.ext (by
    have := congrArg Fin.val h; simp only [he] at this; omega)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (fun z _ hz => ?_),
    Finset.sum_image (fun a _ b _ h => hinj h)]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [hψ, dif_pos ⟨by simp only [he]; omega, by simp only [he]; omega⟩]
    congr 2
    exact Fin.ext (by simp only [he]; omega)
  · rw [hψ, dif_neg, mul_zero]
    intro hh
    apply hz
    exact Finset.mem_image.mpr ⟨⟨(z : ℕ) - s, hh.2⟩, Finset.mem_univ _, Fin.ext (by
      simp only [he]; omega)⟩

variable [NeZero (m + 1)]

omit [NeZero (m + 1)] in
theorem toep_mulVec_series {n : ℕ} (F : K⟦X⟧) (v : Fin n → K) (g : Fin n)
    (hv : ∀ x, x < g → v x = 0) {i : Fin n} (hi : g ≤ i) :
    (toep n F *ᵥ v) i = coeff ((i : ℕ) - g) (F * vecSeries v g) := by
  rw [← sum_toep_vec F v g hv hi]
  rfl

/-- **The proper block and the intrinsic action agree on the head after the cell start**, when
there is no earlier change: for `ψ = z^p u` read from `g`, `Q = U_A / U = 1 + O(z^p)` and the
intrinsic action vanishing on the rows `g + c`, `c < p`, the intrinsic action `P_A ψ` and the proper
action `properP ψ` agree on the rows `g + p + i`, `i ≤ w`. -/
theorem properP_head_eq (R : CellRead H L C I g y p w W) (u : Fin (w + 1) → K)
    (hearly : ∀ c (hc : (g : ℕ) + c < m + 1), c < p →
      ((toep (m + 1) (compU H L g y)⁻¹ * compInv L g y * toep (m + 1) (H * compU H L g y)) *ᵥ
        phiVec (X ^ p * ofVec w u) g) ⟨g + c, hc⟩ = 0)
    (i : Fin (w + 1)) (hi : (g : ℕ) + (p + i) < m + 1) :
    ((toep (m + 1) (compU H L g y)⁻¹ * compInv L g y * toep (m + 1) (H * compU H L g y)) *ᵥ
        phiVec (X ^ p * ofVec w u) g) ⟨g + (p + i), hi⟩ =
      (properP H L g y *ᵥ phiVec (X ^ p * ofVec w u) g) ⟨g + (p + i), hi⟩ := by
  set ψ := phiVec (X ^ p * ofVec w u) g with hψ
  set UA := compU H L g y with hUA
  set U := uSer H L with hU
  set Q := UA * U⁻¹ with hQdef
  have hU1 : constantCoeff U = 1 := R.U1
  have hUA1 : constantCoeff UA = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_compU_zero R.comp
  have hUne : constantCoeff U ≠ 0 := by rw [hU1]; exact one_ne_zero
  have hUAne : constantCoeff UA ≠ 0 := by rw [hUA1]; exact one_ne_zero
  have hQ1 : constantCoeff Q = 1 := by
    rw [hQdef, map_mul, hUA1, PowerSeries.constantCoeff_inv, hU1]; simp
  have hQmid : ∀ k, 1 ≤ k → k < p → coeff k Q = 0 := fun k hk1 hkp => by
    have := R.coeffQ hkp
    rwa [if_neg (by omega)] at this
  have hQne : Q ≠ 0 := fun h => by rw [h] at hQ1; simp at hQ1
  have hUinv : U⁻¹ = Q * UA⁻¹ := by
    have h1 : UA * UA⁻¹ = 1 := PowerSeries.mul_inv_cancel UA hUAne
    rw [hQdef]; linear_combination (-U⁻¹) * h1
  have hHU : ∀ k, k < p → coeff k (H * U) = coeff k (H * UA) := by
    intro k hk
    have e : H * U = (H * UA) * Q⁻¹ := by
      apply mul_right_cancel₀ hQne
      have h1 : U * U⁻¹ = 1 := PowerSeries.mul_inv_cancel U hUne
      have h2 : Q⁻¹ * Q = 1 := PowerSeries.inv_mul_cancel Q (by rw [hQ1]; exact one_ne_zero)
      calc H * U * Q = H * UA * (U * U⁻¹) := by rw [hQdef]; ring
        _ = H * UA := by rw [h1, mul_one]
        _ = H * UA * (Q⁻¹ * Q) := by rw [h2, mul_one]
        _ = H * UA * Q⁻¹ * Q := by ring
    rw [e]
    exact coeff_mul_low _ _ (fun c hc => coeff_inv_low Q hQ1 hQmid hc) hk
  -- the first factor acting on the driver
  have hψsupp : ∀ x : Fin (m + 1), (x : ℕ) < g + p → ψ x = 0 := by
    intro x hx
    rw [hψ, phiVec_apply, dif_neg]
    intro hh; omega
  have hψsupp' : ∀ x : Fin (m + 1), (g : ℕ) + p + w < x → ψ x = 0 := by
    intro x hx
    rw [hψ, phiVec_apply, dif_neg]
    intro hh; omega
  have hB : ∀ c : Fin (m + 1), c ∈ Icc g y →
      (toep (m + 1) (H * U) *ᵥ ψ) c = (toep (m + 1) (H * UA) *ᵥ ψ) c := by
    intro c hc
    have hcy := Fin.le_def.mp (Finset.mem_Icc.mp hc).2
    have hy := R.hy
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (x : ℕ) < g + p
    · rw [hψsupp x hx, mul_zero, mul_zero]
    · by_cases hx2 : (x : ℕ) ≤ c
      · rw [toep_apply, toep_apply, if_pos hx2, if_pos hx2]
        rw [hHU _ (by have := R.hwp; omega)]
      · rw [toep_apply, toep_apply, if_neg hx2, if_neg hx2]
  have hAeq : compInv L g y *ᵥ (toep (m + 1) (H * U) *ᵥ ψ) =
      compInv L g y *ᵥ (toep (m + 1) (H * UA) *ᵥ ψ) := by
    funext x
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ Icc g y
    · have := hB c hc
      simp only [Matrix.mulVec, dotProduct] at this
      rw [this]
    · rw [compInv_apply_of_not_mem_right hc, zero_mul, zero_mul]
  set v := compInv L g y *ᵥ (toep (m + 1) (H * UA) *ᵥ ψ) with hv
  have hvsupp : ∀ x, x < g → v x = 0 := by
    intro x hx
    rw [hv]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [compInv_apply_of_not_mem_left (fun h => by
      have := Fin.le_def.mp (Finset.mem_Icc.mp h).1; have := Fin.lt_def.mp hx; omega), zero_mul]
  have hPA : ∀ j (hj : (g : ℕ) + j < m + 1),
      ((toep (m + 1) UA⁻¹ * compInv L g y * toep (m + 1) (H * UA)) *ᵥ ψ) ⟨g + j, hj⟩ =
        coeff j (UA⁻¹ * vecSeries v g) := by
    intro j hj
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have := toep_mulVec_series UA⁻¹ v g hvsupp (i := ⟨g + j, hj⟩) (Fin.le_def.mpr (by simp))
    rw [hv] at this ⊢
    rw [this]
    simp
  have hPr : ∀ j (hj : (g : ℕ) + j < m + 1),
      (properP H L g y *ᵥ ψ) ⟨g + j, hj⟩ = coeff j (Q * (UA⁻¹ * vecSeries v g)) := by
    intro j hj
    unfold properP
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAeq]
    have := toep_mulVec_series U⁻¹ v g hvsupp (i := ⟨g + j, hj⟩) (Fin.le_def.mpr (by simp))
    rw [hv] at this ⊢
    rw [this, hUinv, mul_assoc]
    simp
  -- the coefficient of `Q * S` at `p + i`
  have hy := R.hy
  have hwp := R.hwp
  have hgi : (g : ℕ) + (p + i) < m + 1 := hi
  rw [hPA (p + i) hgi, hPr (p + i) hgi, PowerSeries.coeff_mul (p + i) Q]
  symm
  rw [Finset.sum_eq_single (0, p + i)]
  · simp [coeff_zero_eq_constantCoeff_apply, hQ1]
  · rintro ⟨a, c⟩ hac hne
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.mp hac
    simp only at hs
    by_cases ha : a < p
    · have ha0 : a ≠ 0 := fun h' => hne (by simp only [Prod.mk.injEq]; exact ⟨h', by omega⟩)
      rw [hQmid a (by omega) ha, zero_mul]
    · have hcp : c < p := by have := i.2; omega
      have hz := hearly c (by have := i.2; omega) hcp
      have hz' := (hPA c (by have := i.2; omega)).symm.trans hz
      rw [hz', mul_zero]
  · intro h'
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h'

/-- **A cell with a cut at `g + p` has no earlier change.**  If the proper cell inverse has the cut
`IsCut` at `g + p` (the paper's `H_K(p - 1) = 1`), the intrinsic action on the rows `g + c`,
`c < p`, of a driver supported from `g + p` on vanishes. -/
theorem intrinsic_early_of_cut (R : CellRead H L C I g y p w W) (u : Fin (w + 1) → K)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0) :
    ∀ c (hc : (g : ℕ) + c < m + 1), c < p →
      ((toep (m + 1) (compU H L g y)⁻¹ * compInv L g y * toep (m + 1) (H * compU H L g y)) *ᵥ
        phiVec (X ^ p * ofVec w u) g) ⟨g + c, hc⟩ = 0 := by
  intro c hc hcp
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : (z : ℕ) < g + p
  · rw [phiVec_apply, dif_neg (by omega), mul_zero]
  · by_contra hne
    have hne' : (toep (m + 1) (compU H L g y)⁻¹ * compInv L g y *
        toep (m + 1) (H * compU H L g y)) ⟨g + c, hc⟩ z ≠ 0 := fun h => hne (by rw [h, zero_mul])
    obtain ⟨x, y', hx, hy', hL⟩ := Ribbon.proj_entry_exists _ _ _
      (fun a x h => by
        have := isLower_toep' (n := m + 1) (compU H L g y)⁻¹ a x h
        exact this)
      (fun a x h => isLower_toep' (n := m + 1) (H * compU H L g y) a x h) _ _ hne'
    apply hL
    exact hcut x y' (by have := Fin.le_def.mp hx; simp only at this; omega)
      (by have := Fin.le_def.mp hy'; omega)

/-- **The terminal block of the proper projection is the intrinsic terminal action** when the proper
cell inverse has the cut at `g + p`: `blk (properP ..) (g + p) u` is `P_A ψ` on the head
`g + p + [0, w]`, so the board gauge and the child gauge give the same terminal block. -/
theorem properP_block_eq_intrinsic (R : CellRead H L C I g y p w W) (u : Fin (w + 1) → K)
    (hcut : ∀ x z : Fin (m + 1), (x : ℕ) < g + p → g + p ≤ (z : ℕ) → compInv L g y x z = 0)
    (hs : (g : ℕ) + p + w < m + 1) (i : Fin (w + 1)) :
    ((toep (m + 1) (compU H L g y)⁻¹ * compInv L g y * toep (m + 1) (H * compU H L g y)) *ᵥ
        phiVec (X ^ p * ofVec w u) g) ⟨g + (p + i), by have := i.2; omega⟩ =
      (blk (properP H L g y) (g + p) hs *ᵥ u) i := by
  rw [properP_head_eq R u (intrinsic_early_of_cut R u hcut) i (by have := i.2; omega)]
  have := mulVec_window (s := g + p) hs (properP H L g y) (phiVec (X ^ p * ofVec w u) g) u
    (fun z => by rw [phiVec_apply]) i
  rw [← this]
  congr 1
  exact Fin.ext (by simp only; omega)

omit [NeZero (m + 1)] in
/-- The projection series of a driver supported at `p` and beyond vanishes below `p` when the
board has a cut at `p`. -/
theorem coeff_projSeries_low (hcut : IsCut L p) (H : K⟦X⟧) (φ : K⟦X⟧)
    (hφ : ∀ z, z < p → coeff z φ = 0) {c : ℕ} (hc : c < p) (hcm : c < m + 1) :
    coeff c (projSeries m L H φ) = 0 := by
  rw [projSeries, coeff_ofVec_of_lt _ hcm]
  simp only [Matrix.mulVec, dotProduct, coeffVec]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : (z : ℕ) < p
  · rw [hφ _ hz, mul_zero]
  · rw [cutAt_projOp_of_isCut L H hcut ⟨c, hcm⟩ z hc (by omega), zero_mul]

/-- **`eq:cell-dot` before the block identification.**  For a variation `D H = H z^p u`, a cell read
with a cut of the board at `p`, `D d_i` is the board action on the head at `p` minus the proper
terminal action `blk (properP ..) (g + p)`: the intrinsic terminal action and the board action at
the head `p`; there is no earlier change since both actions vanish on the rows below the head. -/
theorem cell_dot_d (R : CellRead H L C I g y p w W) (D : Derivation ℤ K K)
    (u : Fin (w + 1) → K) (hvar : IsVariation D (m + 1) H (X ^ p * ofVec w u))
    (hcut : IsCut L p) (hs : (g : ℕ) + p + w < m + 1) (hs0 : p + w < m + 1) (i : Fin (w + 1)) :
    D (dSer H L g y p i) = (blk (bigP H L) p hs0 *ᵥ u) i -
      (blk (properP H L g y) (g + p) hs *ᵥ u) i := by
  have hwp := R.hwp
  have hL : IsPaddedInverse (mulMat m H) L C I := by
    have := R.inv; rwa [toep_eq_mulMat_gen] at this
  have hlast : Fin.last m ∉ I := by
    have := R.last_not_row; rwa [Fin.rev_zero] at this
  have hU1 : constantCoeff (uSer H L) = 1 := R.U1
  have hUA1 : constantCoeff (compU H L g y) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_compU_zero R.comp
  have hQ1 : constantCoeff (compU H L g y * (uSer H L)⁻¹) = 1 := by
    rw [map_mul, hUA1, PowerSeries.constantCoeff_inv, hU1]; simp
  have hQmid : ∀ k, 1 ≤ k → k < p →
      coeff k (compU H L g y * (uSer H L)⁻¹) = 0 := fun k hk1 hkp => by
    have := R.coeffQ hkp
    rwa [if_neg (by omega)] at this
  have hφlow : ∀ z, z < p → coeff z (X ^ p * ofVec w u) = 0 := fun z hz => by
    rw [PowerSeries.coeff_X_pow_mul', if_neg (by omega)]
  have hg1 : ∀ c, c < p → (g : ℕ) + c < m + 1 := fun c hc => by have := R.hy; have := y.2; omega
  -- no earlier change
  have hearly : ∀ c (hc : (g : ℕ) + c < m + 1), c < p →
      ((toep (m + 1) (compU H L g y)⁻¹ * compInv L g y * toep (m + 1) (H * compU H L g y)) *ᵥ
        phiVec (X ^ p * ofVec w u) g) ⟨g + c, hc⟩ = 0 := by
    intro c hc hcp
    have h := dot_quotient hL R.zero_not_col hlast R.comp D hvar hc
    rw [coeff_dlog D _ hQ1 hQmid (by omega), if_neg (by omega),
      coeff_projSeries_low hcut H _ hφlow hcp (by omega), zero_sub] at h
    exact (neg_eq_zero.mp h.symm)
  have hk : (g : ℕ) + (p + i) < m + 1 := by have := i.2; omega
  have h := dot_quotient hL R.zero_not_col hlast R.comp D hvar hk
  rw [coeff_dlog D _ hQ1 hQmid (by have := i.2; omega), if_pos (by omega),
    properP_head_eq R u hearly i hk] at h
  have e1 : D (dSer H L g y p i) = D (coeff (p + i) (compU H L g y * (uSer H L)⁻¹)) := rfl
  rw [e1, h, coeff_projSeries_head L H (by omega) u i, ← bigP_eq_projOp]
  congr 1
  have := mulVec_window (s := g + p) hs (properP H L g y) (phiVec (X ^ p * ofVec w u) g) u
    (fun z => by rw [phiVec_apply]) i
  rw [← this]
  congr 1
  exact Fin.ext (by simp only; omega)

/-- **`eq:cell-dot`** for one read of a cell that starts at the first internal head
(`g = p`).  With `B_a = A + e r` (`CellBlocksEq`), `B_a` the board block at `g`, `T` the proper
block at `g + p` and `D (L g y) = 0` (the monic `χ = (L g y)⁻¹` is fixed), `D b = (Δ u + e r(u))/χ`
for the vector `b = d / χ`. -/
theorem dot_b_of_read [CharZero K] {E : EndHeads K w W}
    {Ba Ba1 : ℤˣ → Matrix (Fin (w + 1)) (Fin (w + 1)) K} {ℓ : Fin (w + 1) → K}
    {b : ℤˣ → Fin (w + 1) → K} (hcell : CellBlocksEq E Ba Ba1 ℓ b) (σ : ℤˣ)
    (R : CellRead H L C I g y p w W) (hg : (g : ℕ) = p) (D : Derivation ℤ K K)
    (u : Fin (w + 1) → K) (hvar : IsVariation D (m + 1) H (X ^ p * ofVec w u))
    (hcut : IsCut L p) (hs1 : (g : ℕ) + w < m + 1) (hs2 : (g : ℕ) + p + w < m + 1)
    (hBa : Ba σ = blk (bigP H L) g hs1) (hb : b σ = bVec H L g y p w)
    (hT : E.T σ = blk (properP H L g y) (g + p) hs2) (hDχ : D (L g y) = 0) {χ : K}
    (hχ : χ⁻¹ = L g y) :
    dv D (b σ) = χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) ℓ b σ ⬝ᵥ u) • e0 w) := by
  subst hg
  funext i
  have hd := cell_dot_d R D u hvar hcut hs2 (by omega) i
  have hBu : Ba σ *ᵥ u = E.A σ *ᵥ u + (readRow (gram w W) ℓ b σ ⬝ᵥ u) • e0 w := by
    rw [(hcell σ).1, Matrix.add_mulVec, Matrix.vecMulVec_mulVec]
    simp
  have h1 : (blk (bigP H L) (g : ℕ) (by omega) *ᵥ u) =
      (Ba σ *ᵥ u) := by rw [hBa]
  simp only [dv, hb, bVec, Pi.smul_apply, smul_eq_mul]
  rw [Derivation.leibniz, hDχ, hd, h1, hBu, hχ, ← hT]
  simp only [EndHeads.Δ, Matrix.sub_mulVec, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- **`eq:cell-dot` for both readings of a cell that starts at the first internal head in each
read** (`g = p` and `y.rev = p`), for the vectors `b_σ` of `cell_blocks_pair`. -/
theorem dot_b_pair [CharZero K] (R : CellRead H L C I g y p w W) (E : EndHeads K w W)
    (hs1 : (g : ℕ) + w < m + 1) (hs2 : (g : ℕ) + p + w < m + 1)
    (hs1' : (y.rev : ℕ) + w < m + 1) (hs2' : (y.rev : ℕ) + p + w < m + 1)
    (hA : E.A 1 = blk (properP H L g y) g hs1)
    (hT : E.T 1 = blk (properP H L g y) (g + p) hs2)
    (hA' : E.A (-1) = blk (properP H (antiT L) y.rev g.rev) y.rev hs1')
    (hT' : E.T (-1) = blk (properP H (antiT L) y.rev g.rev) (y.rev + p) hs2')
    (hg : (g : ℕ) = p) (hg' : (y.rev : ℕ) = p) (D : Derivation ℤ K K) (u : Fin (w + 1) → K)
    (hvar : IsVariation D (m + 1) H (X ^ p * ofVec w u))
    (hcut : IsCut L p) (hcut' : IsCut (antiT L) p) (hDχ : D (L g y) = 0) {χ : K}
    (hχ : χ⁻¹ = L g y) :
    ∀ σ, dv D ((fun σ : ℤˣ => if σ = 1 then bVec H L g y p w
        else bVec H (antiT L) y.rev g.rev p w) σ) =
      χ⁻¹ • (E.Δ σ *ᵥ u + (readRow (gram w W) (lVec L g y W p w)
        (fun σ : ℤˣ => if σ = 1 then bVec H L g y p w
          else bVec H (antiT L) y.rev g.rev p w) σ ⬝ᵥ u) • e0 w) := by
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  obtain ⟨Ba, Ba1, hcell, h1, h2, -, -⟩ := cell_blocks_pair R E hs1 hs2 hs1' hs2' hA hT hA' hT'
  intro σ
  rcases Int.units_eq_one_or σ with rfl | rfl
  · exact dot_b_of_read hcell 1 R hg D u hvar hcut hs1 hs2 h1 (by simp) hT hDχ hχ
  · refine dot_b_of_read hcell (-1) R.turn hg' D u hvar hcut' hs1' hs2' h2 (by simp [hne]) hT'
      ?_ (χ := χ) ?_
    · simpa [antiT_apply] using hDχ
    · simpa [antiT_apply] using hχ

end Read

end SkewRestorationClock.Cell
