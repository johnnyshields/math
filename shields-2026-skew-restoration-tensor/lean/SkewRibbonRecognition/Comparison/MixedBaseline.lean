-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedBaseline.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedBaseline.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedBaseline.lean (dependency closure of the cell admission)
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Order.Fin.Basic

/-!
# The determinant of the mixed square baseline

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:mixed-baseline-det`).

For a mixed finer of period `r` and width `v`, the source rows are `j r + X_W` (`0 ≤ j ≤ M`) and
`j r + B₋` (`0 ≤ j < M`), and the square baseline columns are `j r + Ŷ` (`0 ≤ j ≤ M`), with
`Ŷ = (Y_W \ {t}) ∪ {s}`, and `j r + C₋` (`0 ≤ j < M`).  Here `X_W`, `Ŷ` lie in `[0, v]` and `B₋`,
`C₋` in `(v, r)`.  Every row value minus every column value of a later period, or of the private
block of the same period against a mark row, is negative, so the Jacobi--Trudi matrix is block
triangular, ordered by period with the mark block before the private block, and its diagonal
blocks are `Â = JT(X_W, Ŷ)` (`M + 1` times) and `C_priv = JT(B₋, C₋)` (`M` times).

`mixed_baseline_det`: the determinant is `Â^{M+1} C_priv^M`, over any indexing of the rows and
columns by the blocks.  `MixedBlocks.lean` identifies the rows and the baseline columns of the
actual source with these block lists and transports the determinant to the sorted lists
(`mixed_baseline_det_actual`); `scripts/check_mixed_baseline_det.py` confirms the value on small
diagrams.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Matrix

variable {R : Type*} [CommRing R] {a b : ℕ}

/-- The baseline index set: mark rows `(j, p)`, `0 ≤ j ≤ M`, and private rows `(j, q)`,
`0 ≤ j < M`. -/
abbrev BaseIdx (M a b : ℕ) := (Fin (M + 1) × Fin a) ⊕ (Fin M × Fin b)

/-- The value of a baseline index: `j r + x_p` or `j r + b_q`. -/
def baseVal (M : ℕ) (r : ℤ) (x : Fin a → ℤ) (y : Fin b → ℤ) : BaseIdx M a b → ℤ
  | .inl (j, p) => j * r + x p
  | .inr (j, q) => j * r + y q

/-- The block key: periods in reverse order, the mark block above the private block. -/
def baseKey (M : ℕ) : BaseIdx M a b → Lex (Fin (M + 1) × Bool)
  | .inl (j, _) => toLex (j.rev, true)
  | .inr (j, _) => toLex ((Fin.castSucc j).rev, false)

/-- The Jacobi--Trudi matrix of the baseline. -/
def baseMatrix (h : ℤ → R) (M : ℕ) (r : ℤ) (xw : Fin a → ℤ) (bm : Fin b → ℤ) (yh : Fin a → ℤ)
    (cm : Fin b → ℤ) : Matrix (BaseIdx M a b) (BaseIdx M a b) R :=
  Matrix.of fun i i' => h (baseVal M r xw bm i - baseVal M r yh cm i')

variable (h : ℤ → R) (M : ℕ) (r v : ℤ) (xw : Fin a → ℤ) (bm : Fin b → ℤ) (yh : Fin a → ℤ)
  (cm : Fin b → ℤ)

theorem baseMatrix_blockTriangular (hneg : ∀ m, m < 0 → h m = 0)
    (hx : ∀ p, xw p ≤ v) (hy : ∀ p, 0 ≤ yh p) (hb : ∀ q, bm q < r) (hc : ∀ q, v < cm q)
    (hv : 0 ≤ v) (hvr : v < r) :
    (baseMatrix h M r xw bm yh cm).BlockTriangular (baseKey M) := by
  intro i i' hlt
  apply hneg
  have hr : 0 < r := by omega
  have key : ∀ j k : ℤ, j + 1 ≤ k → j * r + r ≤ k * r := fun j k hjk => by nlinarith
  rcases i with ⟨j, p⟩ | ⟨j, q⟩ <;> rcases i' with ⟨k, p'⟩ | ⟨k, q'⟩ <;>
    simp only [baseKey, Prod.Lex.toLex_lt_toLex, Fin.lt_def, Fin.val_rev, Fin.coe_castSucc,
      Fin.ext_iff] at hlt <;>
    simp only [baseVal] <;> have hj := j.isLt <;> have hk := k.isLt
  · -- mark row, mark column: a later period
    have hp := hx p; have hq := hy p'
    rcases hlt with h1 | ⟨h1, h2⟩
    · have := key j k (by omega)
      omega
    · exact absurd h2 (by decide)
  · -- mark row, private column
    have hp := hx p; have hq := hc q'
    rcases hlt with h1 | ⟨h1, h2⟩
    · have := key j k (by omega)
      omega
    · have : (j : ℤ) = k := by omega
      rw [this]; omega
  · -- private row, mark column
    have hp := hb q; have hq := hy p'
    rcases hlt with h1 | ⟨h1, h2⟩
    · have := key j k (by omega)
      omega
    · exact absurd h2 (by decide)
  · -- private row, private column
    have hp := hb q; have hq := hc q'
    rcases hlt with h1 | ⟨h1, h2⟩
    · have := key j k (by omega)
      omega
    · exact absurd h2 (by decide)

/-- The mark block of period `c.rev`. -/
noncomputable def markEquiv (c : Fin (M + 1)) :
    Fin a ≃ {i : BaseIdx M a b // baseKey M i = toLex (c, true)} :=
  Equiv.ofBijective (fun p => ⟨.inl (c.rev, p), by simp [baseKey]⟩) (by
    constructor
    · intro p q hpq
      simpa using hpq
    · rintro ⟨⟨j, p⟩ | ⟨j, q⟩, hk⟩
      · simp only [baseKey, toLex_inj, Prod.mk.injEq, and_true] at hk
        exact ⟨p, by subst hk; simp⟩
      · simp [baseKey] at hk)

/-- The private block of period `k`. -/
noncomputable def privEquiv (k : Fin M) :
    Fin b ≃ {i : BaseIdx M a b // baseKey M i = toLex ((Fin.castSucc k).rev, false)} :=
  Equiv.ofBijective (fun q => ⟨.inr (k, q), rfl⟩) (by
    constructor
    · intro p q hpq
      have := congrArg Subtype.val hpq
      simpa using this
    · rintro ⟨⟨j, p⟩ | ⟨j, q⟩, hk⟩
      · simp [baseKey] at hk
      · simp only [baseKey, toLex_inj, Prod.mk.injEq, and_true, Fin.rev_inj] at hk
        have : j = k := Fin.castSucc_injective _ hk
        exact ⟨q, by subst this; rfl⟩)

theorem privKey_empty (c : Fin (M + 1)) (hc : ¬ ∃ k : Fin M, (Fin.castSucc k).rev = c) :
    IsEmpty {i : BaseIdx M a b // baseKey M i = toLex (c, false)} := by
  refine ⟨fun ⟨i, hi⟩ => ?_⟩
  rcases i with ⟨j, p⟩ | ⟨j, q⟩
  · simp [baseKey] at hi
  · simp only [baseKey, toLex_inj, Prod.mk.injEq, and_true] at hi
    exact hc ⟨j, hi⟩

/-- **`ph:mixed-baseline-det`.**  The determinant of the mixed square baseline is
`Â^{M+1} C_priv^M`, with `Â = det JT(X_W, Ŷ)` and `C_priv = det JT(B₋, C₋)`. -/
theorem mixed_baseline_det (hneg : ∀ m, m < 0 → h m = 0)
    (hx : ∀ p, xw p ≤ v) (hy : ∀ p, 0 ≤ yh p) (hb : ∀ q, bm q < r) (hc : ∀ q, v < cm q)
    (hv : 0 ≤ v) (hvr : v < r) :
    (baseMatrix h M r xw bm yh cm).det
      = (Matrix.of fun p p' => h (xw p - yh p')).det ^ (M + 1)
        * (Matrix.of fun q q' => h (bm q - cm q')).det ^ M := by
  rw [(baseMatrix_blockTriangular h M r v xw bm yh cm hneg hx hy hb hc hv hvr).det_fintype]
  rw [← (toLex : Fin (M + 1) × Bool ≃ Lex (Fin (M + 1) × Bool)).prod_comp, Fintype.prod_prod_type]
  simp only [Fintype.prod_bool]
  have hT : ∀ c : Fin (M + 1),
      ((baseMatrix h M r xw bm yh cm).toSquareBlock (baseKey M) (toLex (c, true))).det
        = (Matrix.of fun p p' => h (xw p - yh p')).det := by
    intro c
    rw [← det_submatrix_equiv_self (markEquiv M c)]
    congr 1
    ext p p'
    change h (baseVal M r xw bm (.inl (c.rev, p)) - baseVal M r yh cm (.inl (c.rev, p'))) = _
    simp only [baseVal, of_apply]
    congr 1; ring
  have hF : ∀ k : Fin M,
      ((baseMatrix h M r xw bm yh cm).toSquareBlock (baseKey M)
        (toLex ((Fin.castSucc k).rev, false))).det
        = (Matrix.of fun q q' => h (bm q - cm q')).det := by
    intro k
    rw [← det_submatrix_equiv_self (privEquiv M k)]
    congr 1
    ext q q'
    change h (baseVal M r xw bm (.inr (k, q)) - baseVal M r yh cm (.inr (k, q'))) = _
    simp only [baseVal, of_apply]
    congr 1; ring
  simp only [hT]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  -- the private block of key `c` is present for `c = (castSucc k).rev` and empty at `c = 0`
  rw [← Equiv.prod_comp (Fin.revPerm : Equiv.Perm (Fin (M + 1)))]
  rw [Fin.prod_univ_castSucc]
  have hlast : ((baseMatrix h M r xw bm yh cm).toSquareBlock (baseKey M)
      (toLex ((Fin.last M).rev, false))).det = 1 := by
    haveI := privKey_empty (a := a) (b := b) M (Fin.last M).rev (by
      rintro ⟨k, hk⟩
      rw [Fin.rev_inj] at hk
      exact absurd hk (Fin.castSucc_ne_last k))
    exact det_isEmpty
  rw [show Fin.revPerm (Fin.last M) = (Fin.last M).rev from rfl, hlast, mul_one]
  rw [Finset.prod_congr rfl fun k _ => (show Fin.revPerm k.castSucc = k.castSucc.rev from rfl) ▸ hF k]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end SkewRibbonRecognition.Comparison
