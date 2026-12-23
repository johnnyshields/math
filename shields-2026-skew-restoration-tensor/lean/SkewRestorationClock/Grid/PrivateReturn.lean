/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/PrivateReturn.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.HeadBorder
import SkewRestorationClock.Operators.WindowProfile
import SkewRestorationClock.Words.Basic

/-!
# `lem:private-return`: the mate against the trial on a whole large interval

Formalizes `shields-2026-skew-restoration-clock.tex`, «Calibration on the pitch grid»
(`lem:private-return`): "Every free head has both cuts and every private interval has its
prescribed bits from `K`.  On each whole large interval of span `s`, with subscripts denoting
principal blocks on the mate and the trial, respectively,
`P_H^σ = M_{1/R_σ} P_{T_K}^σ M_{R_σ}`, `𝒦_H^σ = M_{1/R_σ} 𝒦_{T_K}^σ M_{1/R_{-σ}}`,
using relative degrees through `s`."

Proved here, from the principal-block formulas of `Operators/HeadBlocks` and the uniqueness of the
padded inverse of a window square:

* `bare_inverse_eq_of_winSel`: "On a whole large interval the bare inverse is that of `T_K`": two
  padded inverses with cuts at both ends of a window and the same window selection have the same
  principal block;
* `private_return_projection`: the first formula, with `R` any series with `U_H = R U_T`;
* `private_return_kernel`: the second formula.

Named inputs (not formalized): `FreeHeadCuts` and `PrivateRowsColumnsZero` (the bounded crossing
assertion of `lem:paired` with `d = p`, with the strip restrictions of `lem:strip`),
`PrivateBitsFromK` (the differentiated projection `eq:motion` on the private columns, the
telescoping trace of `lem:stationary`), and `LocalRowsAgree` (a late right shift cannot reach a
positive local output row).  `PrivateReturnInputs` bundles them and
`lem_private_return` states what the lemma delivers from them.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewRestorationClock.Operators PowerSeries Matrix SkewGluing SkewRestorationClock.Words

variable {K : Type*} [Field K] {m : ℕ}

/-! ### The two formulas on a whole large interval -/

/-- **On a whole large interval the bare inverse is that of the trial.**  If two padded inverses of
the same heat series have cuts at both ends of a window and the same selection inside it, their
principal blocks on the window agree. -/
theorem bare_inverse_eq_of_winSel {H : K⟦X⟧} {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CH IH CT IT : Finset (Fin (m + 1))} (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (hT : IsPaddedInverse (mulMat m H) LT CT IT) {a s : ℕ} (hw : a + (s + 1) ≤ m + 1)
    (hcH₁ : IsCut LH a) (hcH₂ : IsCut LH (a + (s + 1))) (hcT₁ : IsCut LT a)
    (hcT₂ : IsCut LT (a + (s + 1))) (hC : winSel a s hw CH = winSel a s hw CT)
    (hI : winSel a s hw IH = winSel a s hw IT) :
    blk LH a a (s + 1) = blk LT a a (s + 1) := by
  have h1 := isPaddedInverse_blk hH hw hcH₁ hcH₂
  have h2 := isPaddedInverse_blk hT hw hcT₁ hcT₂
  have h2' : IsPaddedInverse (mulMat s H) (blk LT a a (s + 1)) (winSel a s hw CH)
      (winSel a s hw IH) := by
    rw [hC, hI]; exact h2
  exact h1.unique h2'

/-- **`lem:private-return`, first formula.**  On a whole large interval (window `[a, a + s]`) with
cuts at both ends for the mate and the trial, the same window selection, and `U_H = R U_T`,
`P_H = M_{1/R} P_T M_R` through relative degree `s`. -/
theorem private_return_projection {H UH UT R : K⟦X⟧}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m H) LH CH IH) (hT : IsPaddedInverse (mulMat m H) LT CT IT)
    {a s : ℕ} (hw : a + (s + 1) ≤ m + 1) (hcH₁ : IsCut LH a) (hcH₂ : IsCut LH (a + (s + 1)))
    (hcT₁ : IsCut LT a) (hcT₂ : IsCut LT (a + (s + 1)))
    (hC : winSel a s hw CH = winSel a s hw CT) (hI : winSel a s hw IH = winSel a s hw IT)
    (hR : UH = R * UT) :
    blk (projOpOf LH H UH) a a (s + 1) =
      mulMat s R⁻¹ * blk (projOpOf LT H UT) a a (s + 1) * mulMat s R := by
  rw [blk_projOpOf LH H UH hw hcH₁ hcH₂, blk_projOpOf LT H UT hw hcT₁ hcT₂,
    bare_inverse_eq_of_winSel hH hT hw hcH₁ hcH₂ hcT₁ hcT₂ hC hI, hR,
    PowerSeries.mul_inv_rev, show H * (R * UT) = H * UT * R by ring]
  have e1 : mulMat s (UT⁻¹ * R⁻¹) = mulMat s R⁻¹ * mulMat s UT⁻¹ := by
    rw [mulMat_mul, mulMat_comm]
  have e2 : mulMat s (H * UT * R) = mulMat s (H * UT) * mulMat s R := mulMat_mul _ _
  rw [e1, e2]
  simp only [Matrix.mul_assoc]

/-- **`lem:private-return`, second formula.**  With `U_H = R U_T` and `U_H' = R' U_T'` for the two
readings, `𝒦_H^σ = M_{1/R_σ} 𝒦_T^σ M_{1/R_{-σ}}` through relative degree `s`. -/
theorem private_return_kernel {H UH UT R UH' UT' R' : K⟦X⟧}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m H) LH CH IH) (hT : IsPaddedInverse (mulMat m H) LT CT IT)
    {a s : ℕ} (hw : a + (s + 1) ≤ m + 1) (hcH₁ : IsCut LH a) (hcH₂ : IsCut LH (a + (s + 1)))
    (hcT₁ : IsCut LT a) (hcT₂ : IsCut LT (a + (s + 1)))
    (hC : winSel a s hw CH = winSel a s hw CT) (hI : winSel a s hw IH = winSel a s hw IT)
    (hUH : constantCoeff UH ≠ 0) (hUT : constantCoeff UT ≠ 0) (hR : UH = R * UT)
    (hR' : UH' = R' * UT') :
    blk (kOp LH UH UH') a a (s + 1) =
      mulMat s R⁻¹ * blk (kOp LT UT UT') a a (s + 1) * mulMat s R'⁻¹ := by
  rw [blk_kOp LH UH UH' hUH hw hcH₁ hcH₂, blk_kOp LT UT UT' hUT hw hcT₁ hcT₂,
    bare_inverse_eq_of_winSel hH hT hw hcH₁ hcH₂ hcT₁ hcT₂ hC hI, hR, hR']
  unfold kOp
  rw [PowerSeries.mul_inv_rev, PowerSeries.mul_inv_rev]
  have e1 : mulMat s (UT⁻¹ * R⁻¹) = mulMat s R⁻¹ * mulMat s UT⁻¹ := by
    rw [mulMat_mul, mulMat_comm]
  have e2 : mulMat s (UT'⁻¹ * R'⁻¹) = mulMat s UT'⁻¹ * mulMat s R'⁻¹ := mulMat_mul _ _
  rw [e1, e2]
  simp only [Matrix.mul_assoc]

/-! ### The statement and its named inputs -/

/-- **Every free head has both cuts.**  The heads `J_i = [i p, i p + w]` not covered by a large
interval (`covered i` false) are cut at both ends (bounded crossing assertion of `lem:paired` with
`d = p`). -/
def FreeHeadCuts (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w M : ℕ) (covered : ℕ → Prop) :
    Prop :=
  ∀ i ≤ M, ¬ covered i → IsCut L (i * p) ∧ IsCut L (i * p + (w + 1))

/-- **Every private interval has its prescribed bits from `K`.**  The boundary words of the board
`B` on the private interval `I_i = i p + [w + 1, p - 1]`, `i < M`, are those of the inner `K` at
the offset. -/
def PrivateBitsFromK (p w M : ℕ) (B K : Diagram) : Prop :=
  ∀ i < M, ∀ r, w < r → r < p →
    wordX B (i * p + r) = wordX K r ∧ wordY B (i * p + r) = wordY K r

/-- **Private rows and columns.**  On every private interval `I_i` (`i < M`) the rows of `P` vanish
on all later bands (inputs at positions `≥ (i + 1) p`) and the columns of `𝒦` vanish on all earlier
bands (outputs at positions `< i p`), also inside a large interval. -/
def PrivateRowsColumnsZero (P Kmat : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w M : ℕ) : Prop :=
  ∀ i < M, ∀ r, w < r → r < p →
    (∀ l, (i + 1) * p ≤ l → ext P (i * p + r) l = 0) ∧
      ∀ k, k < i * p → ext Kmat k (i * p + r) = 0

/-- **Local rows of the first principal head block** (the last sentence of `lem:private-return`).
At the start `a p` of a maximum interval, the positive local rows `1, …, w` of the first principal
head block of `P` and of `𝒦` on the mate agree with the trial's, whatever is known of the ratios
beyond `t p`: a late right shift cannot affect a positive local output row since that native row
sees no later input. -/
def LocalRowsAgree (PH PT KH KT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (a w : ℕ) : Prop :=
  ∀ i j : Fin (w + 1), 1 ≤ (i : ℕ) →
    blk PH a a (w + 1) i j = blk PT a a (w + 1) i j ∧
      blk KH a a (w + 1) i j = blk KT a a (w + 1) i j

/-- **The conclusion of `lem:private-return`** for one read, on the whole large intervals
`large a l` (window `[a p, a p + l p + w]`): the two formulas (`R`, `R'` the ratios of the two
reads) and the agreement of the first head rows; the cuts, private bits and private rows and
columns are `FreeHeadCuts`, `PrivateBitsFromK`, `PrivateRowsColumnsZero`. -/
structure PrivateReturn (H UH UT UH' UT' R R' : K⟦X⟧)
    (LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (p w : ℕ) (large : ℕ → ℕ → Prop) : Prop where
  projection : ∀ a l, large a l → a * p + (l * p + w + 1) ≤ m + 1 →
    blk (projOpOf LH H UH) (a * p) (a * p) (l * p + w + 1) =
      mulMat (l * p + w) R⁻¹ * blk (projOpOf LT H UT) (a * p) (a * p) (l * p + w + 1) *
        mulMat (l * p + w) R
  kernel : ∀ a l, large a l → a * p + (l * p + w + 1) ≤ m + 1 →
    blk (kOp LH UH UH') (a * p) (a * p) (l * p + w + 1) =
      mulMat (l * p + w) R⁻¹ * blk (kOp LT UT UT') (a * p) (a * p) (l * p + w + 1) *
        mulMat (l * p + w) R'⁻¹
  firstRows : ∀ a l, large a l →
    LocalRowsAgree (projOpOf LH H UH) (projOpOf LT H UT) (kOp LH UH UH') (kOp LT UT UT')
      (a * p) w

/-- **`lem:private-return`** for one read: the formulas on every whole large interval follow from
the cuts at its ends on the mate and the trial, the equality of the window selections, and
`U_H = R U_T`, `U_H' = R' U_T'`; the agreement of the first head rows is the named input
`LocalRowsAgree`. -/
theorem lem_private_return {H UH UT UH' UT' R R' : K⟦X⟧}
    {LH LT : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CH IH CT IT : Finset (Fin (m + 1))}
    (hH : IsPaddedInverse (mulMat m H) LH CH IH) (hT : IsPaddedInverse (mulMat m H) LT CT IT)
    {p w : ℕ} {large : ℕ → ℕ → Prop}
    (hcutH : ∀ a l, large a l →
      IsCut LH (a * p) ∧ IsCut LH (a * p + (l * p + w + 1)))
    (hcutT : ∀ a l, large a l →
      IsCut LT (a * p) ∧ IsCut LT (a * p + (l * p + w + 1)))
    (hsel : ∀ a l, large a l → ∀ hw : a * p + (l * p + w + 1) ≤ m + 1,
      winSel (a * p) (l * p + w) hw CH = winSel (a * p) (l * p + w) hw CT ∧
        winSel (a * p) (l * p + w) hw IH = winSel (a * p) (l * p + w) hw IT)
    (hUH : constantCoeff UH ≠ 0) (hUT : constantCoeff UT ≠ 0) (hR : UH = R * UT)
    (hR' : UH' = R' * UT')
    (hrows : ∀ a l, large a l →
      LocalRowsAgree (projOpOf LH H UH) (projOpOf LT H UT) (kOp LH UH UH') (kOp LT UT UT')
        (a * p) w) :
    PrivateReturn H UH UT UH' UT' R R' LH LT p w large where
  projection a l hl hw :=
    private_return_projection hH hT hw (hcutH a l hl).1 (hcutH a l hl).2 (hcutT a l hl).1
      (hcutT a l hl).2 (hsel a l hl hw).1 (hsel a l hl hw).2 hR
  kernel a l hl hw :=
    private_return_kernel hH hT hw (hcutH a l hl).1 (hcutH a l hl).2 (hcutT a l hl).1
      (hcutT a l hl).2 (hsel a l hl hw).1 (hsel a l hl hw).2 hUH hUT hR hR'
  firstRows := hrows

end SkewRestorationClock.Grid
