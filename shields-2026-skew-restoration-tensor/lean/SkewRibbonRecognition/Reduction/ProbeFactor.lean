-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Reduction/ProbeFactor.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Reduction/ProbeFactor.lean
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Reduction/ProbeFactor.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Reduction.ProbeAgree
import SkewRibbonPeriod.Aligned.FullImageRatio
import SkewRibbonPeriod.Faithful.Faithful

/-!
# The prime factor of large span

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Factor readout and the two-copy
reduction", subsection "Why the remaining original outer has two cells" (`sec:reduction`,
`rt:domino-probe`): "Each expression has a unique connected prime factor of span greater than
\(p\), namely the actual domino probe."

If two products `a · s_X` and `a' · s_{X'}` of a low-span normalizer and the function of a connected
diagram of span at least `n` are equal, and `a`, `a'` involve only generators below `n`, then
`s_X = s_{X'}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod MvPolynomial

theorem span_le_genSpan_cellSchur {X : Diagram} (hX : IsConnectedSkew X) (hpos : 0 < span X) :
    span X ≤ genSpan (cellSchur X) := by
  set L : ℕ+ := ⟨span X, hpos⟩
  have hdeg : degreeOf L (cellSchur X) = 1 := degreeOf_cellSchur_span hX L rfl
  have hmem : L ∈ (cellSchur X).vars := by
    rw [mem_vars_iff_degreeOf_ne_zero, hdeg]; exact one_ne_zero
  exact le_genSpan hmem

theorem genSpan_lt_of_supported {a : Lambda} {n : ℕ} (hn : 0 < n)
    (h : a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < n}) : genSpan a < n := by
  refine lt_of_le_of_lt (genSpan_le fun k hk => ?_) (Nat.pred_lt hn.ne')
  have := mem_supported.1 h (Finset.mem_coe.2 hk)
  simp only [Set.mem_ofPred_eq] at this
  exact Nat.le_pred_of_lt this

/-- **Equal products with a low-span normalizer have equal connected factors.** -/
theorem connected_factor_eq {X X' : Diagram} (hX : IsConnectedSkew X) (hX' : IsConnectedSkew X')
    {n : ℕ} (hn : 0 < n) (hnX : n ≤ span X) (hnX' : n ≤ span X') {a a' : Lambda}
    (ha : a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < n}) (ha' : a' ∈ supported ℚ {k : ℕ+ | (k : ℕ) < n})
    (ha0' : a' ≠ 0) (h : a * cellSchur X = a' * cellSchur X') : cellSchur X = cellSchur X' := by
  have iX := irreducible_cellSchur_connected hX
  have iX' := irreducible_cellSchur_connected hX'
  have hpr := iX.prime
  have hd : cellSchur X ∣ a' * cellSchur X' := ⟨a, by rw [← h]; ring⟩
  have hnd : ¬ cellSchur X ∣ a' := by
    refine not_dvd_of_genSpan_lt ha0' ?_
    have h1 := genSpan_lt_of_supported hn ha'
    have h2 := span_le_genSpan_cellSchur hX (by omega)
    omega
  have hd2 : cellSchur X ∣ cellSchur X' := (hpr.dvd_or_dvd hd).resolve_left hnd
  obtain ⟨u, hu⟩ := iX.associated_of_dvd iX' hd2
  obtain ⟨r, hr, hrr⟩ := (MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp u.isUnit)
  have hr0 : r ≠ 0 := hr.ne_zero
  refine eq_of_scaled_cellSchur hX.1 hX'.1 hr0 one_ne_zero ?_
  rw [one_smul, ← hu, MvPolynomial.smul_eq_C_mul, ← hrr]
  simp [mul_comm]

end SkewRibbonRecognition
