-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Faithful/Faithful.lean (faithfulness of the modified composition (fixed-mark faithfulness))
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Faithful.TopVariable
import SkewRibbonPeriod.Faithful.PivotSubstitution
import SkewMarkedFactor.AllTypeNormalization
import SkewGluing.AntitransposeMixed
import SkewMarkedFactor.SchurPrimitive

/-!
# Faithfulness of the modified composition

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Marked charts, boundary words, and
Jacobi-Trudi data" (`sec:charts`, `lem:faithful`).

Two connected outers composed through the same legal marked inner have the same Schur function
whenever the two parents do.  The generators `Φ_ω(h_j) = A^{j-1} s_{Row_j ∘_ω E}` are affine in the
fresh pivots `h_{jp+w}` with nonzero coefficient and involve no larger generator
(`cellSchur_top_decomp`); the pivot substitution is therefore injective
(`pivotSub_injective`), the normalizing factors `A`, `B`, `C` lie in the subring of generators below
the period, and `Φ_ω(s_D) = 𝓝 s_{D ∘_ω E}` makes `s_D` a nonzero rational multiple of `s_{D'}`
(`scalar_of_normalizers`).  Primitivity of actual skew Schur polynomials makes the multiple one.

**Differs from the paper's route.**  The scalar is fixed by `primitive`, which normalizes the
sign by the coefficient of the least-square-weight monomial, so the separate positivity step on an
ordinary alphabet is not needed.  The carried involution of the empty vertical reading is not
included: the statement is for legal marks.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewGluing.Plan SkewMarkedFactor MvPolynomial

/-- The period of a legal mark as a positive natural number. -/
def periodPNat (ω : MarkedInner) (h : ω.IsLegal) : ℕ+ :=
  ⟨ω.period.toNat, by have := h.period_pos; omega⟩

theorem periodPNat_coe {ω : MarkedInner} (h : ω.IsLegal) :
    ((periodPNat ω h : ℕ+) : ℕ) = ω.period.toNat := rfl

/-- The one-row outer of `j` cells is the row interval `[0, j)`. -/
theorem rowComposite_eq_rowCells (ω : MarkedInner) (j : ℕ) :
    rowComposite ω j = ω.compose (rowCells 0 (j : ℤ)) := by
  unfold rowComposite
  congr 1
  ext ⟨a, b⟩
  simp [skewOf, rowCells, Finset.mem_Ico]

/-- The three normalizers of a legal mark lie in the subring of generators below the period. -/
theorem normalizers_mem_supported {ω : MarkedInner} (hω : ω.IsLegal) :
    normalizerRow ω ∈ supported ℚ {k : ℕ+ | (k : ℕ) < ω.period.toNat} ∧
    normalizerColumn ω ∈ supported ℚ {k : ℕ+ | (k : ℕ) < ω.period.toNat} ∧
    normalizerDiagonal ω ∈ supported ℚ {k : ℕ+ | (k : ℕ) < ω.period.toNat} := by
  have key : ∀ {Z : Diagram}, IsSkew Z → span Z < ω.period.toNat →
      cellSchur Z ∈ supported ℚ {k : ℕ+ | (k : ℕ) < ω.period.toNat} := fun hZ hs =>
    supported_mono (fun k hk => Nat.lt_of_le_of_lt hk hs) (cellSchur_mem_smallGens hZ)
  exact ⟨key hω.isSkew_W hω.span_W_lt, key hω.isSkew_hatMarkFin hω.span_hatMarkFin_lt,
    key hω.isSkew_hatMiddleFin hω.span_hatMiddleFin_lt⟩

theorem fullNormalizer_mem_supported {ω : MarkedInner} (hω : ω.IsLegal) (D : Diagram) :
    fullNormalizer ω D ∈ supported ℚ {k : ℕ+ | (k : ℕ) < ω.period.toNat} := by
  obtain ⟨h1, h2, h3⟩ := normalizers_mem_supported hω
  unfold fullNormalizer normalizationFactor
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _))
    _) (Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ h1 _)
    (Subalgebra.pow_mem _ h2 _)) (Subalgebra.pow_mem _ h3 _))

theorem fullNormalizer_ne_zero {ω : MarkedInner} (hω : ω.IsLegal) (D : Diagram) :
    fullNormalizer ω D ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (normalization_ne_zero (Or.inl hω) D)

/-- The row probe of `j` cells composed through a legal mark is connected skew, of span
`jp + w`. -/
theorem rowComposite_connected {ω : MarkedInner} (hω : ω.IsLegal) (j : ℕ+) :
    IsConnectedSkew (rowComposite ω j) ∧
      (span (rowComposite ω j) : ℕ) = (j : ℕ) * ω.period.toNat + ω.width := by
  have hr : IsConnectedSkew (rowCells 0 ((j : ℕ) : ℤ)) :=
    isConnectedSkew_rowCells (by have := j.pos; omega)
  rw [rowComposite_eq_rowCells]
  refine ⟨hω.isConnectedSkew_compose hr, ?_⟩
  have h := MarkedInner.span_compose hr hω
  rw [span_rowCells] at h
  have hp := hω.period_pos
  have hpt : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hp.le
  simp only [sub_zero, Int.toNat_natCast] at h
  have h' : ((span (ω.compose (rowCells 0 ((j : ℕ) : ℤ))) : ℕ) : ℤ) =
      (((j : ℕ) * ω.period.toNat + ω.width : ℕ) : ℤ) := by
    push_cast
    rw [hpt]
    exact h
  exact_mod_cast h'

/-- The generators `Φ_ω(h_j)` are affine in the pivot `h_{jp+w}` and involve no larger
generator. -/
theorem modifiedGen_triangular {ω : MarkedInner} (hω : ω.IsLegal) :
    (∀ j : ℕ+, degreeOf (pv (periodPNat ω hω) ω.width j) (modifiedGen ω j) = 1) ∧
    (∀ j k : ℕ+, pv (periodPNat ω hω) ω.width j < k → degreeOf k (modifiedGen ω j) = 0) := by
  have hA0 : normalizerRow ω ≠ 0 := SkewGluing.Plan.MarkFacts.cellSchur_ne_zero hω.isSkew_W
  have hAs : normalizerRow ω ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ ω.width} :=
    cellSchur_mem_smallGens hω.isSkew_W
  have hwp := hω.span_W_lt
  have hw : span ω.W = ω.width := rfl
  have key : ∀ j : ℕ+, ∀ L : ℕ+, (L : ℕ) = (j : ℕ) * ω.period.toNat + ω.width →
      ∃ c r : Lambda, c ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧ r ∈ supported ℚ {k : ℕ+ | k ≠ L} ∧
        c ≠ 0 ∧ modifiedGen ω j = c * X L + r ∧
        modifiedGen ω j ∈ supported ℚ {k : ℕ+ | (k : ℕ) ≤ L} := by
    intro j L hL
    obtain ⟨hc, hs⟩ := rowComposite_connected hω j
    obtain ⟨c, r, hcs, hrs, hc0, hdec⟩ := cellSchur_top_decomp hc L (by rw [hs, hL])
    have hjp : ω.period.toNat ≤ (j : ℕ) * ω.period.toNat :=
      Nat.le_mul_of_pos_left _ j.pos
    have hLw : ω.width < (L : ℕ) := by
      have := hω.period_pos
      omega
    have hApow : normalizerRow ω ^ ((j : ℕ) - 1) ∈ supported ℚ {k : ℕ+ | k ≠ L} :=
      supported_mono (fun k hk => by
        intro hkL; subst hkL; exact absurd (lt_of_le_of_lt hk hLw) (lt_irrefl _))
        (Subalgebra.pow_mem _ hAs _)
    refine ⟨normalizerRow ω ^ ((j : ℕ) - 1) * c, normalizerRow ω ^ ((j : ℕ) - 1) * r,
      Subalgebra.mul_mem _ hApow hcs, Subalgebra.mul_mem _ hApow hrs,
      mul_ne_zero (pow_ne_zero _ hA0) hc0, ?_, ?_⟩
    · unfold modifiedGen
      rw [hdec]; ring
    · unfold modifiedGen
      refine Subalgebra.mul_mem _ (supported_mono (fun k hk => ?_)
        (Subalgebra.pow_mem _ hAs _)) ?_
      · exact le_trans hk hLw.le
      · have hm := cellSchur_mem_smallGens (hc.1)
        refine supported_mono (fun k hk => ?_) hm
        have : (k : ℕ) ≤ span (rowComposite ω j) := hk
        simp only [Set.mem_ofPred_eq]
        omega
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · obtain ⟨c, r, hcs, hrs, hc0, hdec, -⟩ :=
      key j (pv (periodPNat ω hω) ω.width j) (by simp [pv_coe, periodPNat_coe])
    rw [hdec]
    exact degreeOf_affine_top hcs hrs hc0
  · obtain ⟨c, r, hcs, hrs, hc0, hdec, hsup⟩ :=
      key j (pv (periodPNat ω hω) ω.width j) (by simp [pv_coe, periodPNat_coe])
    exact degreeOf_eq_zero_of_notMem_supported hsup (by
      intro h
      have : (k : ℕ) ≤ ((pv (periodPNat ω hω) ω.width j : ℕ+) : ℕ) := h
      exact absurd (PNat.coe_lt_coe _ _ |>.mpr hjk) (not_lt.mpr this))

/-- **`lem:faithful`.**  Two connected outers composed through the same legal marked inner have
equal Schur functions whenever the two composites do. -/
theorem faithful {ω : MarkedInner} (hω : ω.IsLegal) {D D' : Diagram} (hD : IsConnectedSkew D)
    (hD' : IsConnectedSkew D') (h : cellSchur (ω.compose D) = cellSchur (ω.compose D')) :
    cellSchur D = cellSchur D' := by
  obtain ⟨hdiag, hoff⟩ := modifiedGen_triangular hω
  have e1 := compositionMap_cellSchur hω hD
  have e2 := compositionMap_cellSchur hω hD'
  have hmain : fullNormalizer ω D' * aeval (modifiedGen ω) (cellSchur D) =
      fullNormalizer ω D * aeval (modifiedGen ω) (cellSchur D') := by
    have a1 : aeval (modifiedGen ω) (cellSchur D) = fullNormalizer ω D * cellSchur (ω.compose D) :=
      e1
    have a2 : aeval (modifiedGen ω) (cellSchur D') =
        fullNormalizer ω D' * cellSchur (ω.compose D') := e2
    rw [a1, a2, ← h]; ring
  obtain ⟨q, hq0, hq⟩ := scalar_of_normalizers (p := periodPNat ω hω) (w := ω.width)
    (y := modifiedGen ω) hdiag hoff (fullNormalizer_mem_supported hω D)
    (fullNormalizer_mem_supported hω D') (fullNormalizer_ne_zero hω D)
    (fullNormalizer_ne_zero hω D') hmain
  have hsm : cellSchur D = q • cellSchur D' := by rw [hq, smul_eq_C_mul]
  have p1 := primitive_cellSchur_scalar hD.1 1 one_ne_zero
  have p2 := primitive_cellSchur_scalar hD'.1 q hq0
  rw [one_smul] at p1
  rw [← hsm] at p2
  rw [← p1, p2]

/-- **`lem:faithful`, carried involution, outer side.**  If the outers are carried through a
fixed antitransposition, equality of the parents gives equality of the outer functions. -/
theorem faithful_carried_outer {ω : MarkedInner} (hω : ω.IsLegal) {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (h : cellSchur (ω.compose (antitranspose D)) = cellSchur (ω.compose (antitranspose D'))) :
    cellSchur D = cellSchur D' := by
  have h1 := faithful hω (isConnectedSkew_antitranspose hD) (isConnectedSkew_antitranspose hD') h
  rw [cellSchur_antitranspose, cellSchur_antitranspose] at h1
  exact schurInvolution_involutive.injective h1

/-- **`lem:faithful`, carried involution, mark side.**  For the antitransposed mark `ω^{AT}` of a
legal mark (the ordinary gauge, in particular the vertical empty reading), equality of the parents
composed through `ω^{AT}` gives equality of the outer functions. -/
theorem faithful_carried_mark {ω : MarkedInner} (hω : ω.IsLegal) {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D')
    (h : cellSchur (ω.anti.compose D) = cellSchur (ω.anti.compose D')) :
    cellSchur D = cellSchur D' := by
  have key : ∀ {E : Diagram}, IsConnectedSkew E →
      antitranspose (ω.compose E) = ω.anti.compose E := fun hE =>
    MarkedInner.antitranspose_compose_all hE.2.1 fun hm => by
      obtain ⟨hW, hU⟩ := hω.1.subset_of_mixed hm
      exact ⟨hW, hU, hE.1⟩
  rw [← key hD, ← key hD', cellSchur_antitranspose, cellSchur_antitranspose] at h
  exact faithful hω hD hD' (schurInvolution_involutive.injective h)

end SkewRibbonPeriod
