-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSrc.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSrc.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsElimSrc.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimSorted
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimCols
import SkewRibbonRecognition.BoundaryApp.EndpointDvd

/-!
# The fixed-block elimination on the actual source of a mixed finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the formulas `rt:mixed-source-normalization` and
`rt:mixed-terminal-reader` for the actual composition `E = V ∘_μ J` of a legal mixed (d) mark.

The fixed phases, returned columns and missing copies enter as enumerations `bph`, `cph`, `xlow`,
`ycol`, `σ` whose ranges are the label sets of `mixed_rows_iff`, `mixed_cols_iff` and of the outer
`V`; their existence is the remaining bookkeeping.

* `rows_iff_src`, `cols_iff_src`: the rows and columns of `E` are the label sets of the virtual
  source with the fixed rows and columns above `v` removed at the last copy.
* `mixed_elim_actual`: the Jacobi--Trudi determinant of `E` in the increasing order, with its top
  row replaced by the row of a readable replacement `r (M - d) + β`, is `ε K_J G_0^M τ^n` times the
  Jacobi--Trudi determinant of `V` in `T` with its top row replaced by the residual row, for every
  set of letters `h` with `h_m = 0` for `m < 0` at which `det D_0`, `G_0`, `A_0` are nonzero.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

section Card

theorem card_eq_src {μ : MarkedInner} (hl : μ.IsLegal) {V : Diagram} (hV : IsConnectedSkew V) :
    (betaY (μ.compose V)).card = (betaX (μ.compose V)).card := by
  have hF := hl.isConnectedSkew_compose hV
  rw [card_betaY_eq_numRows hF, card_betaX_eq_numRows hF]

end Card

section Src

variable {M n q : ℕ} {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t) {V : Diagram} (hV : IsConnectedSkew V)
include hl hc hph hV

open scoped Classical in
/-- **The rows of the actual source are the label set of `srcRowLab`.** -/
theorem rows_iff_src (hMV : span V = M) (bph : Fin q → ℤ)
    (hbph : ∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ))
    (hv : (μ.width : ℤ) ∈ markRows μ) (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      ∃ i : {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow (μ.width : ℤ) bph i},
        srcRowLab (M := M) μ.period bph μ.width i = k := by
  have hrows := mixed_rows_iff hl hc hph hV k
  subst hMV
  rw [hrows]
  constructor
  · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩)
    · by_cases hxv : x = μ.width
      · subst hxv
        rcases hj.lt_or_eq with hj | hj
        · exact ⟨⟨Sum.inr (Sum.inl ⟨j, hj⟩), fun b _ => by simp⟩, by simp [srcRowLab, rowLab, mul_comm]⟩
        · refine ⟨⟨Sum.inr (Sum.inr ()), fun b _ => by simp⟩, ?_⟩
          simp [srcRowLab, rowLab, hj, mul_comm]
      · obtain ⟨b, hb⟩ := (hbph x).mpr (Or.inl ⟨hx, hxv⟩)
        have hxb := (markRows_bounds (μ := μ) x hx).2
        refine ⟨⟨Sum.inl (b, ⟨j, by omega⟩), fun b' hb' h => ?_⟩, by simp [srcRowLab, rowLab, hb, mul_comm]⟩
        simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq] at h
        have : b = b' := h.1
        subst this
        omega
    · obtain ⟨b, hb⟩ := (hbph x).mpr (Or.inr hx)
      refine ⟨⟨Sum.inl (b, ⟨j, by omega⟩), fun b' hb' h => ?_⟩, by simp [srcRowLab, rowLab, hb, mul_comm]⟩
      simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq] at h
      have h2 := congrArg Fin.val h.2
      simp at h2
      omega
  · rintro ⟨⟨i, hi⟩, rfl⟩
    rcases i with ⟨b, j⟩ | k | _
    · have hb := (hbph (bph b)).mp ⟨b, rfl⟩
      rcases hb with ⟨hb, -⟩ | hb
      · exact Or.inl ⟨j, by have := j.isLt; omega, bph b, hb, by simp [srcRowLab, rowLab, mul_comm]⟩
      · have hjM : (j : ℕ) < span V := by
          by_contra hj
          have hjl : j = Fin.last (span V) := Fin.ext (by have := j.isLt; simp; omega)
          exact hi b (privRows_bounds (μ := μ) _ hb).1 (by rw [hjl])
        exact Or.inr ⟨j, hjM, bph b, hb, by simp [srcRowLab, rowLab, mul_comm]⟩
    · exact Or.inl ⟨k, by have := k.isLt; omega, μ.width, hv, by simp [srcRowLab, rowLab, mul_comm]⟩
    · exact Or.inl ⟨span V, le_rfl, μ.width, hv, by simp [srcRowLab, rowLab, mul_comm]⟩

open scoped Classical in
/-- **The columns of the actual source are the label set of `colLab` on the kept columns.** -/
theorem cols_iff_src {n : ℕ} (hMV : span V = M) (cph : Fin q → ℤ)
    (hcph : ∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ))
    (xlow : Fin n → Fin M) (hxlow : ∀ x : ℤ, (∃ i, (xlow i : ℤ) = x) ↔ (x ∈ betaX V ∧ x ≠ M))
    (ycol : Fin (n + 1) → Fin M) (hycol : ∀ y : ℤ, (∃ i, (ycol i : ℤ) = y) ↔ y ∈ betaY V)
    (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow)) (k : ℤ) :
    k ∈ betaY (μ.compose V) ↔
      ∃ j : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit), KeptRow (μ.width : ℤ) cph j ∧
        colLab μ.period cph t s xlow ycol (Sum.map id σ j) = k := by
  have hcols := mixed_cols_iff hl hc hph hV k
  subst hMV
  rw [hcols]
  constructor
  · rintro (⟨j, hj, y, hy, hys, rfl⟩ | ⟨j, hj, y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨j, hj, hXj, rfl⟩)
    · obtain ⟨c, hcy⟩ := (hcph y).mpr (Or.inl ⟨hy, hys⟩)
      have hyv := (markCols_bounds (μ := μ) (t := t) y hy).2
      refine ⟨Sum.inl (c, ⟨j, by omega⟩), fun b' hb' h => ?_, by simp [colLab, hcy, mul_comm]⟩
      simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq] at h
      have : c = b' := h.1
      subst this
      omega
    · obtain ⟨c, hcy⟩ := (hcph y).mpr (Or.inr hy)
      refine ⟨Sum.inl (c, ⟨j, by omega⟩), fun b' hb' h => ?_, by simp [colLab, hcy, mul_comm]⟩
      simp only [ne_eq, Sum.inl.injEq, Prod.mk.injEq] at h
      have h2 := congrArg Fin.val h.2
      simp at h2
      omega
    · obtain ⟨i, hi⟩ := (hycol y).mpr hy
      refine ⟨Sum.inr (σ.symm (Sum.inl i)), fun b _ => by simp, ?_⟩
      simp [colLab, hi, mul_comm]
    · have hjM : j < span V := by
        rcases hj.lt_or_eq with h | h
        · exact h
        · exfalso
          rw [h, Xw_span (span_pos hV)] at hXj; omega
      have hl' : (⟨j, hjM⟩ : Fin (span V)) ∉ Set.range xlow := by
        rintro ⟨i, hi⟩
        have := (hxlow j).mp ⟨i, by rw [hi]⟩
        have h1 := ((mem_betaX_iff_Xw hV j).mp this.1).2.2
        omega
      refine ⟨Sum.inr (σ.symm (Sum.inr ⟨⟨j, hjM⟩, hl'⟩)), fun b _ => by simp, ?_⟩
      simp [colLab, mul_comm]
  · rintro ⟨j, hj, rfl⟩
    rcases j with ⟨c, a⟩ | o
    · have hc' := (hcph (cph c)).mp ⟨c, rfl⟩
      rcases hc' with ⟨hy, hys⟩ | hy
      · exact Or.inl ⟨a, by have := a.isLt; omega, cph c, hy, hys, by simp [colLab, mul_comm]⟩
      · have hjM : (a : ℕ) < span V := by
          by_contra hj'
          have hal : a = Fin.last (span V) := Fin.ext (by have := a.isLt; simp; omega)
          exact hj c (privCols_bounds (μ := μ) _ hy).1 (by rw [hal])
        exact Or.inr (Or.inl ⟨a, hjM, cph c, hy, by simp [colLab, mul_comm]⟩)
    · rcases hσ : σ o with i | l
      · have hi := (hycol (ycol i)).mp ⟨i, rfl⟩
        exact Or.inr (Or.inr (Or.inl ⟨ycol i, hi, by simp [colLab, hσ, mul_comm]⟩))
      · have hXl : Xw V ((l.1 : ℕ) : ℤ) = 0 := by
          by_contra hne
          have hb := Xw_bit hV (k := ((l.1 : ℕ) : ℤ)) (by omega) (by have := l.1.isLt; omega)
          have h1 : Xw V ((l.1 : ℕ) : ℤ) = 1 := by omega
          have hpos : 1 ≤ ((l.1 : ℕ) : ℤ) := by
            by_contra h0
            have : ((l.1 : ℕ) : ℤ) = 0 := by omega
            rw [this, Xw_zero] at h1; omega
          have hmem : ((l.1 : ℕ) : ℤ) ∈ betaX V :=
            (mem_betaX_iff_Xw hV _).mpr ⟨hpos, by have := l.1.isLt; omega, h1⟩
          obtain ⟨i, hi⟩ := (hxlow _).mpr ⟨hmem, by have := l.1.isLt; omega⟩
          exact l.2 ⟨i, Fin.ext (by exact_mod_cast hi)⟩
        exact Or.inr (Or.inr (Or.inr ⟨l.1, by have := l.1.isLt; omega, hXl,
          by simp [colLab, hσ, mul_comm]⟩))

open scoped Classical in
/-- **`rt:mixed-source-normalization` and `rt:mixed-terminal-reader` on the actual source.**  With
`E = V ∘_μ J` of a mixed (d) finer and the fixed phases, returned columns and missing copies given
by `ElimData`-style enumerations, the determinant of the Jacobi--Trudi matrix of `E` in the
increasing order, with its top row replaced by the row of the readable replacement
`r (M - d) + β`, is `ε K_J G_0^M τ^n` times the Jacobi--Trudi determinant of `V` in `T` with its top
row replaced by the residual row.  The sign `ε` does not depend on the letters `h`. -/
theorem mixed_elim_actual {n : ℕ} (hMV : span V = M) (bph cph : Fin q → ℤ)
    (hbi : Function.Injective bph) (hci : Function.Injective cph)
    (hbph : ∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ))
    (hcph : ∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ))
    (hv : (μ.width : ℤ) ∈ markRows μ)
    (xlow : Fin n → Fin M) (hx : Function.Injective xlow)
    (hxlow : ∀ x : ℤ, (∃ i, (xlow i : ℤ) = x) ↔ (x ∈ betaX V ∧ x ≠ M))
    (ycol : Fin (n + 1) → Fin M) (hyi : Function.Injective ycol)
    (hycol : ∀ y : ℤ, (∃ i, (ycol i : ℤ) = y) ↔ y ∈ betaY V)
    (σ : (Fin M ⊕ Unit) ≃ (Fin (n + 1) ⊕ LSet xlow))
    (αkD : {i // bph i ≤ (μ.width : ℤ)} ≃ {j // cph j ≤ (μ.width : ℤ)})
    (αrD : {i // ¬ bph i ≤ (μ.width : ℤ)} ≃ {j // ¬ cph j ≤ (μ.width : ℤ)}) {K : Type*}
    [Field K] :
    ∃ ε : ℤˣ, ∃ top : Fin (betaX (μ.compose V)).card,
      (betaX (μ.compose V)).orderEmbOfFin rfl top = μ.period * (M : ℤ) + μ.width ∧
      ∀ (h : ℤ → K) (hneg : ∀ m, m < 0 → h m = 0) (β : ℤ) (d : ℕ) (hβ : β < μ.period)
        (hdβ : d = 0 → β ≤ μ.width) (hD : (constBlock h bph cph).det ≠ 0)
        (hG : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1) ≠ 0)
        (hA : coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 0) ≠ 0),
      (Matrix.updateRow
          (Matrix.of fun p p' : Fin (betaX (μ.compose V)).card =>
            h ((betaX (μ.compose V)).orderEmbOfFin rfl p -
              (betaY (μ.compose V)).orderEmbOfFin
                (card_eq_src hl hV) p')) top
          (fun p' => h (μ.period * ((M : ℤ) - d) + β -
            (betaY (μ.compose V)).orderEmbOfFin
              (card_eq_src hl hV) p'))).det =
      (ε : K) * ((constBlock h bph cph).det ^ M * (capBlock h μ.width bph cph αkD).det) *
        (coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 0 1)) ^ M *
        (tauOf (elimSchur h μ.period bph cph μ.width t s β d)) ^ n *
        (Matrix.updateRow (jmat (tOf (elimSchur h μ.period bph cph μ.width t s β d)) (xiV M xlow)
            (fun j => (ycol j : ℤ))) 0
          (fun i => coeff (M - (ycol i : ℕ))
            (elimSchur h μ.period bph cph μ.width t s β d 1 0 -
              C (tauOf (elimSchur h μ.period bph cph μ.width t s β d)) *
                (elimSchur h μ.period bph cph μ.width t s β d 1 1 *
                  tOf (elimSchur h μ.period bph cph μ.width t s β d)) +
              C (tauOf (elimSchur h μ.period bph cph μ.width t s β d) *
                coeff 0 (elimSchur h μ.period bph cph μ.width t s β d 1 1)) *
                tOf (elimSchur h μ.period bph cph μ.width t s β d)))).det := by
  classical
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hr : 0 < μ.period := by have := mixed_period_two hl hc hph; omega
  have hvr : (μ.width : ℤ) < μ.period := hnar.2
  have hbX : ∀ i, (bph i ∈ markRows μ ∧ bph i ≠ μ.width) ∨ bph i ∈ privRows μ :=
    fun i => (hbph _).mp ⟨i, rfl⟩
  have hbb : ∀ i, 0 ≤ bph i ∧ bph i < μ.period := fun i => by
    rcases hbX i with ⟨h1, -⟩ | h1
    · have := markRows_bounds (μ := μ) _ h1; omega
    · have := privRows_bounds (μ := μ) _ h1; omega
  have hbv : ∀ i, bph i ≠ μ.width := fun i => by
    rcases hbX i with ⟨-, h2⟩ | h1
    · exact h2
    · have := privRows_bounds (μ := μ) _ h1; omega
  have hcX : ∀ i, (cph i ∈ markCols μ t ∧ cph i ≠ s) ∨ cph i ∈ privCols μ :=
    fun i => (hcph _).mp ⟨i, rfl⟩
  have hcb : ∀ i, 0 ≤ cph i ∧ cph i < μ.period := fun i => by
    rcases hcX i with ⟨h1, -⟩ | h1
    · have := markCols_bounds (μ := μ) (t := t) _ h1; omega
    · have := privCols_bounds (μ := μ) _ h1; omega
  have hct : ∀ i, cph i ≠ t := fun i => by
    rcases hcX i with ⟨h1, -⟩ | h1
    · have := markCols_bounds (μ := μ) (t := t) _ h1
      simp only [markCols, Finset.mem_erase] at h1
      exact h1.1
    · have := privCols_bounds (μ := μ) _ h1; omega
  have hcs : ∀ i, cph i ≠ s := fun i => by
    rcases hcX i with ⟨-, h2⟩ | h1
    · exact h2
    · have := privCols_bounds (μ := μ) _ h1; omega
  have hX := rows_iff_src hl hc hph hV hMV bph hbph hv
  have hY : ∀ k, k ∈ betaY (μ.compose V) ↔
      ∃ j : {i : (Fin q × Fin (M + 1)) ⊕ (Fin M ⊕ Unit) // KeptRow (μ.width : ℤ) bph i},
        srcColLab μ.period bph cph μ.width t s xlow ycol σ αrD j = k := by
    intro k
    rw [cols_iff_src hl hc hph hV hMV cph hcph xlow hxlow ycol hycol σ k]
    constructor
    · rintro ⟨j, hj, hk⟩
      obtain ⟨j0, hj0⟩ := (keptHat (M := M) μ.width bph cph αrD).surjective ⟨j, hj⟩
      exact ⟨j0, by simp only [srcColLab, hj0]; exact hk⟩
    · rintro ⟨j0, hk⟩
      exact ⟨(keptHat (M := M) μ.width bph cph αrD j0).1, (keptHat μ.width bph cph αrD j0).2, hk⟩
  exact mixed_elim_sorted xlow hx ycol hyi σ μ.width bph cph αkD αrD hr t s hbi
    (fun i => (hbb i).1) (fun i => (hbb i).2) (by omega) hvr hbv hci (fun i => (hcb i).1)
    (fun i => (hcb i).2) ht0 (by omega) (by omega) (by omega) (by omega) hct hcs
    (betaX (μ.compose V)) (betaY (μ.compose V)) (betaX (μ.compose V)).card hX hY rfl
    (card_eq_src hl hV)

end Src
end SkewRibbonRecognition
