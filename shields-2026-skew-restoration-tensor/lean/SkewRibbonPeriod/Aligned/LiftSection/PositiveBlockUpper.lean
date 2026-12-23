-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockUpper.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockUpper.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/LiftSection/PositiveBlockUpper.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockNonzero
import SkewRibbonPeriod.Aligned.LiftSection.PositiveBlockData
import SkewRibbonPeriod.Aligned.LiftSection.SectionSeries

/-!
# The upper block of the row probes at the positive section

Formalizes `shields-2026-skew-ribbon-period.tex`, "A returned section realizes the whole
polynomial" (`prop:noncell-realization`, `eq:positive-section`, `eq:gradient-product`).

Let `P₁` be the profile of `Row_1 ∘_η E` and `c` the number of its lower-list entries at least `q`.
For every `j ≥ 1` the top `c + 1` rows and `c` columns of the Jacobi-Trudi matrix of `Row_j ∘_η E`
carry the labels of `P₁` shifted by `(j - 1) q`; they all lie below `q`, so at every series whose
coefficients below `q` are the raw labels of `φ₀` the block is the raw block `blockMat φ₀ P₁ c`,
independent of `j`, of the section data and of the free series `Y`, `S`.  Its first-row-deleted
minor is the image of the nonzero polynomial `blockDet`, so outside a nonzero polynomial of the
low labels the left kernel of the probe matrix is proportional on the block rows to the signed
minors of `blockMat`.  In particular the contact ratio is `b_{i*} / b_0`, a function of the raw
labels alone (`positiveUpperBlock`).

Sorry-free.
-/

namespace SkewRibbonPeriod

open PowerSeries SkewGluing SkewGluing.MarkedInner SkewMarkedFactor MvPolynomial

/-- **The upper block of the row probes** (`eq:gradient-product`).  For a legal nonempty
ordinary-(a) mark with coincident phases `(τ, τ)` and the profile `P₁` of `Row_1 ∘_η E`, there are
`c` (the number of lower-list entries of `P₁` at least the period `q`) and an index `i*` of the
top block with `ξ_{i*} = q + τ`, and a nonzero `D`, such that at every `φ₀` with `φ₀(D) ≠ 0` the
raw block `blockMat φ₀ P₁ c` has nonzero first-row-deleted minor, and for every series `H` with
constant term one and coefficients below `q` equal to the raw labels, every `j ≥ 1` and every row
`i₀` of `Row_j ∘_η E` with `ξ_{i₀} = j q + τ`, the signed minors of the probe matrix without its
last column satisfy `b_0 w_{i₀} = b_{i*} w_0`, `b` the signed minors of the raw block. -/
def PositiveUpperBlock : Prop :=
  ∀ (η : MarkedInner), η.IsLegalNonempty → η.case = .a → ∀ τ : ℕ, η.IsPhases τ τ →
    ∃ (c : ℕ) (hc : c ≤ (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).1)
      (istar : Fin (c + 1)),
      ((betaY (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter (fun y => η.period ≤ y)).card = c ∧
      (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2.xi
        ⟨istar, by have := istar.2; omega⟩ = η.period + τ ∧
      ∃ D : Lambda, D ≠ 0 ∧ ∀ (K : Type) (_ : Field K) (_ : CharZero K) (φ₀ : Lambda →+* K),
        φ₀ D ≠ 0 →
        signedMinor (blockMat φ₀ (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 c hc)
          0 ≠ 0 ∧
        ∀ (H : K⟦X⟧), constantCoeff H = 1 →
          (∀ m : ℕ, (m : ℤ) < η.period → coeff m H = coeff m (rawSeries φ₀)) →
          ∀ (j : ℕ), 1 ≤ j →
          ∀ i₀ : Fin ((cellProfile (η.compose (rowCells 0 (j : ℤ)))).1 + 1),
            (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi i₀ = j * η.period + τ →
            signedMinor (blockMat φ₀ (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 c hc)
                0 *
              (((-1 : K) ^ (i₀ : ℕ)) *
                (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                    (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                  (evalSeries H)).submatrix i₀.succAbove (Fin.last _).succAbove).det) =
            signedMinor (blockMat φ₀ (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 c hc)
                istar *
              (((jtMatrix (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.xi
                  (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2.zeta).map
                (evalSeries H)).submatrix (0 : Fin _).succAbove (Fin.last _).succAbove).det

set_option maxHeartbeats 1000000 in
/-- **`PositiveUpperBlock`.** -/
theorem positiveUpperBlock : PositiveUpperBlock := by
  intro η h hca τ hph
  have hw := h.width_pos
  have hwq := h.width_lt_period
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have hq0 : 0 < η.period := by omega
  set q : ℕ := η.period.toNat with hqdef
  have hq : (q : ℤ) = η.period := by omega
  set c : ℕ := ((betaY (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).filter
    (fun y => η.period ≤ y)).card with hcdef
  have hb1 := positive_block_data h hca hph (c := c) rfl (j := 1) le_rfl
  obtain ⟨hc1, bX1, bY1, -, -⟩ := hb1
  set P₁ := (cellProfile (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))).2 with hP₁
  have sh1 := positive_listShape_rowProbe h hca hph (j := 1) le_rfl
  -- the row `q + τ`
  have hmem := (mem_top_X sh1 hq0 (by omega) le_rfl (η.period + τ)).2
    (Or.inl (by simp))
  obtain ⟨i1, hi1⟩ : ∃ i, P₁.xi i = η.period + τ := by
    have := hmem.1
    unfold betaX at this
    obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
    exact ⟨i, hi⟩
  have hi1c : i1.val < c + 1 := (bX1 i1).2 (by simp only [Nat.cast_one, one_mul]; omega)
  refine ⟨c, hc1, ⟨i1, hi1c⟩, rfl, hi1, blockDet P₁ c hc1, blockDet_ne_zero P₁ c hc1,
    fun K _ _ φ₀ hφ => ⟨?_, ?_⟩⟩
  · rw [signedMinor_blockMat_zero]; exact hφ
  intro H hH hlow j hj i₀ hxi
  obtain ⟨hcj, bX, bY, vX, vY⟩ := positive_block_data h hca hph (c := c) rfl hj
  set Pj := (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2 with hPj
  have hj1 : (1 : ℤ) ≤ j := by exact_mod_cast hj
  have hjq : η.period ≤ (j : ℤ) * η.period := by nlinarith
  have hi₀ : i₀.val < c + 1 := (bX i₀).2 (by rw [hxi]; omega)
  have hxi' := vX i₀ ⟨i₀, by omega⟩ rfl hi₀
  have hxq : P₁.xi ⟨i₀, by omega⟩ = η.period + τ := by
    rw [hxi] at hxi'; linarith
  have hidx : i1 = ⟨i₀, by omega⟩ := P₁.xi_strictAnti.injective (hi1.trans hxq.symm)
  have hb0 : signedMinor (blockMat φ₀ P₁ c hc1) 0 ≠ 0 := by
    rw [signedMinor_blockMat_zero]; exact hφ
  -- labels of the block lie below the period
  have hlab : ∀ i' k' : Fin (_ + 1), i'.val < c + 1 → k'.val < c →
      P₁.xi i' - P₁.zeta k' < q := by
    intro i' k' hi' hk'
    have hxm : P₁.xi i' ∈ (betaX (η.compose (rowCells 0 ((1 : ℕ) : ℤ)))) := by
      unfold betaX; exact Finset.mem_image.2 ⟨i', Finset.mem_univ _, rfl⟩
    have hxge : η.period ≤ P₁.xi i' := by
      have := (bX1 i').1 hi'
      simpa using this
    have hzge : η.period ≤ P₁.zeta k' := by
      have := (bY1 k').1 hk'
      simpa using this
    have hr := (mem_top_X sh1 hq0 (by omega) le_rfl _).1 ⟨hxm, by simpa using hxge⟩
    have hle : P₁.xi i' ≤ η.period + (η.period - 1) := by
      rcases hr with hr | ⟨y, hy, -, -, hy2⟩
      · simp at hr; omega
      · have := (sh1.XE y hy).2
        simp at hy2; omega
    omega
  have hlow' : ∀ m, m < q → coeff m H = coeff m (rawSeries φ₀) := fun m hm =>
    hlow m (by omega)
  have := upper_ratio_probe P₁ Pj hc1 hcj (q := q) (A := (j : ℤ) * η.period)
    (t := ((j : ℤ) - 1) * η.period) bX bY vX vY hlab φ₀ hH hlow' hb0 i₀ hi₀ ⟨i₀, hi₀⟩
    (by
      rw [hxi]
      show _ = P₁.xi ⟨i₀, _⟩ + _
      rw [hxq]; ring)
  have e : (⟨i1, hi1c⟩ : Fin (c + 1)) = ⟨i₀, hi₀⟩ := Fin.ext (by have := congrArg Fin.val hidx; simpa using this)
  rw [e]
  exact this

end SkewRibbonPeriod
