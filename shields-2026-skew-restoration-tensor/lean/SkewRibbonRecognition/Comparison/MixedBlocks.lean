-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/MixedBlocks.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/MixedBlocks.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/MixedBlocks.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Sort
import SkewRibbonRecognition.Comparison.MixedBaseline
import SkewRibbonRecognition.Comparison.MixedFlags

/-!
# The mixed square baseline of the actual source

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:mixed-baseline-det`): the rows and
the square baseline columns of the actual source `E = V ∘_μ J` of a mixed (d) finer are the block
lists of `mixed_baseline_det`, so its Jacobi--Trudi determinant is `Â^{M+1} C_priv^M`.

* `det_jt_of_blocks`: two finite sets of integers whose members are exactly `j r + X_W`
  (`0 ≤ j ≤ M`) and `j r + B₋` (`0 ≤ j < M`), and `j r + Ŷ`, `j r + C₋`, with `X_W, Ŷ ⊆ [0, v]`
  and `B₋, C₋ ⊆ (v, r)`, have Jacobi--Trudi determinant `Â^{M+1} C_priv^M` in increasing order.
  The increasing orders of the two sets match block by block, so the blocks are a common
  reindexing of rows and columns.
* `mixed_rows_iff`, `mixed_baseline_iff`: the rows `X_E` and the square baseline (the fixed
  columns of `E`, those off the slots `j r + s`, `j r + t`, together with every `j r + s`) of the
  actual source are these block lists, read off the native and port tables of the composite and
  `ph:mixed-flags`.
* `mixed_baseline_det_actual`: `ph:mixed-baseline-det` on the actual source.

The paper lists flags in decreasing order; reversing both lists is again a common reindexing.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing Matrix

/-! ### Block lists in increasing order -/

theorem lt_block {r j k u u' : ℤ} (hr : 0 < r) (hu0 : 0 ≤ u) (hur : u < r) (hu0' : 0 ≤ u')
    (hur' : u' < r) : j * r + u < k * r + u' ↔ j < k ∨ (j = k ∧ u < u') := by
  constructor
  · intro h
    rcases lt_trichotomy j k with hjk | rfl | hjk
    · exact Or.inl hjk
    · exact Or.inr ⟨rfl, by linarith⟩
    · exfalso
      have : (k + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) hr.le
      nlinarith
  · rintro (hjk | ⟨rfl, h⟩)
    · have : (j + 1) * r ≤ k * r := mul_le_mul_of_nonneg_right (by omega) hr.le
      nlinarith
    · linarith

theorem eq_block {r j k u u' : ℤ} (hr : 0 < r) (hu0 : 0 ≤ u) (hur : u < r) (hu0' : 0 ≤ u')
    (hur' : u' < r) (h : j * r + u = k * r + u') : j = k ∧ u = u' := by
  have h1 := (lt_block (j := j) (k := k) hr hu0 hur hu0' hur').not.mp (by omega)
  have h2 := (lt_block (j := k) (k := j) hr hu0' hur' hu0 hur).not.mp (by omega)
  simp only [not_or, not_and, not_lt] at h1 h2
  have hjk : j = k := by
    rcases lt_trichotomy j k with h3 | h3 | h3
    · exact absurd h3 (by have := h1.1; omega)
    · exact h3
    · exact absurd h3 (by have := h2.1; omega)
  subst hjk
  exact ⟨rfl, by linarith⟩

variable {R : Type*} [CommRing R]

/-- **The block determinant over the increasing lists.** -/
theorem det_jt_of_blocks (h : ℤ → R) (hneg : ∀ m, m < 0 → h m = 0) (M : ℕ) {r v : ℤ}
    (hv : 0 ≤ v) (hvr : v < r) {XW Bm Yh Cm Rows Cols : Finset ℤ} {a b n : ℕ}
    (ha : XW.card = a) (ha' : Yh.card = a) (hb : Bm.card = b) (hb' : Cm.card = b)
    (hn : Rows.card = n) (hn' : Cols.card = n)
    (hXW : ∀ x ∈ XW, 0 ≤ x ∧ x ≤ v) (hYh : ∀ y ∈ Yh, 0 ≤ y ∧ y ≤ v)
    (hBm : ∀ x ∈ Bm, v < x ∧ x < r) (hCm : ∀ y ∈ Cm, v < y ∧ y < r)
    (hRows : ∀ k, k ∈ Rows ↔ (∃ j : ℕ, j ≤ M ∧ ∃ x ∈ XW, k = j * r + x) ∨
      (∃ j : ℕ, j < M ∧ ∃ x ∈ Bm, k = j * r + x))
    (hCols : ∀ k, k ∈ Cols ↔ (∃ j : ℕ, j ≤ M ∧ ∃ y ∈ Yh, k = j * r + y) ∨
      (∃ j : ℕ, j < M ∧ ∃ y ∈ Cm, k = j * r + y)) :
    (Matrix.of fun i i' : Fin n => h (Rows.orderEmbOfFin hn i - Cols.orderEmbOfFin hn' i')).det
      = (Matrix.of fun p p' : Fin a => h (XW.orderEmbOfFin ha p - Yh.orderEmbOfFin ha' p')).det
          ^ (M + 1)
        * (Matrix.of fun q q' : Fin b => h (Bm.orderEmbOfFin hb q - Cm.orderEmbOfFin hb' q')).det
          ^ M := by
  have hr : 0 < r := by omega
  set xw := XW.orderEmbOfFin ha
  set yh := Yh.orderEmbOfFin ha'
  set bm := Bm.orderEmbOfFin hb
  set cm := Cm.orderEmbOfFin hb'
  have mx : ∀ p, 0 ≤ xw p ∧ xw p ≤ v := fun p => hXW _ (XW.orderEmbOfFin_mem ha p)
  have my : ∀ p, 0 ≤ yh p ∧ yh p ≤ v := fun p => hYh _ (Yh.orderEmbOfFin_mem ha' p)
  have mb : ∀ q, v < bm q ∧ bm q < r := fun q => hBm _ (Bm.orderEmbOfFin_mem hb q)
  have mc : ∀ q, v < cm q ∧ cm q < r := fun q => hCm _ (Cm.orderEmbOfFin_mem hb' q)
  set f := baseVal M r (fun p => xw p) (fun q => bm q)
  set g := baseVal M r (fun p => yh p) (fun q => cm q)
  -- the two value maps induce the same order
  have hlt : ∀ i i', f i < f i' ↔ g i < g i' := by
    intro i i'
    rcases i with ⟨j, p⟩ | ⟨j, q⟩ <;> rcases i' with ⟨k, p'⟩ | ⟨k, q'⟩ <;>
      simp only [f, g, baseVal]
    · rw [lt_block hr (mx p).1 (by linarith [(mx p).2]) (mx p').1 (by linarith [(mx p').2]),
        lt_block hr (my p).1 (by linarith [(my p).2]) (my p').1 (by linarith [(my p').2]),
        xw.lt_iff_lt, yh.lt_iff_lt]
    · rw [lt_block hr (mx p).1 (by linarith [(mx p).2]) (by linarith [(mb q').1]) (mb q').2,
        lt_block hr (my p).1 (by linarith [(my p).2]) (by linarith [(mc q').1]) (mc q').2]
      have := (mx p).2; have := (mb q').1; have := (my p).2; have := (mc q').1
      constructor <;> rintro (h1 | ⟨h1, h2⟩) <;>
        first | exact Or.inl h1 | exact Or.inr ⟨h1, by linarith⟩
    · rw [lt_block hr (by linarith [(mb q).1]) (mb q).2 (mx p').1 (by linarith [(mx p').2]),
        lt_block hr (by linarith [(mc q).1]) (mc q).2 (my p').1 (by linarith [(my p').2])]
      have := (mx p').2; have := (mb q).1; have := (my p').2; have := (mc q).1
      constructor <;> rintro (h1 | ⟨h1, h2⟩) <;>
        first | exact Or.inl h1 | (exfalso; linarith)
    · rw [lt_block hr (by linarith [(mb q).1]) (mb q).2 (by linarith [(mb q').1]) (mb q').2,
        lt_block hr (by linarith [(mc q).1]) (mc q).2 (by linarith [(mc q').1]) (mc q').2,
        bm.lt_iff_lt, cm.lt_iff_lt]
  -- injectivity
  have hf_inj : Function.Injective f := by
    intro i i' he
    rcases i with ⟨j, p⟩ | ⟨j, q⟩ <;> rcases i' with ⟨k, p'⟩ | ⟨k, q'⟩ <;>
      simp only [f, baseVal] at he
    · obtain ⟨hjk, hu⟩ := eq_block hr (mx p).1 (by linarith [(mx p).2]) (mx p').1
        (by linarith [(mx p').2]) he
      rw [Fin.ext (by exact_mod_cast hjk : (j : ℕ) = k), xw.injective hu]
    · obtain ⟨-, hu⟩ := eq_block hr (mx p).1 (by linarith [(mx p).2])
        (by linarith [(mb q').1]) (mb q').2 he
      have := (mx p).2; have := (mb q').1; exfalso; linarith
    · obtain ⟨-, hu⟩ := eq_block hr (by linarith [(mb q).1]) (mb q).2 (mx p').1
        (by linarith [(mx p').2]) he
      have := (mx p').2; have := (mb q).1; exfalso; linarith
    · obtain ⟨hjk, hu⟩ := eq_block hr (by linarith [(mb q).1]) (mb q).2
        (by linarith [(mb q').1]) (mb q').2 he
      rw [Fin.ext (by exact_mod_cast hjk : (j : ℕ) = k), bm.injective hu]
  -- the values land in the two sets, and the rows are exhausted
  have hfR : ∀ i, f i ∈ Rows := by
    rintro (⟨j, p⟩ | ⟨j, q⟩) <;> rw [hRows]
    · exact Or.inl ⟨j, by omega, xw p, XW.orderEmbOfFin_mem ha p, rfl⟩
    · exact Or.inr ⟨j, j.isLt, bm q, Bm.orderEmbOfFin_mem hb q, rfl⟩
  have hgC : ∀ i, g i ∈ Cols := by
    rintro (⟨j, p⟩ | ⟨j, q⟩) <;> rw [hCols]
    · exact Or.inl ⟨j, by omega, yh p, Yh.orderEmbOfFin_mem ha' p, rfl⟩
    · exact Or.inr ⟨j, j.isLt, cm q, Cm.orderEmbOfFin_mem hb' q, rfl⟩
  have hRf : ∀ k ∈ Rows, ∃ i, f i = k := by
    intro k hk
    rcases (hRows k).mp hk with ⟨j, hj, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩
    · obtain ⟨p, hp⟩ : ∃ p, xw p = x := by
        have := XW.range_orderEmbOfFin ha
        have hx' : x ∈ Set.range xw := by rw [this]; exact hx
        exact hx'
      exact ⟨.inl (⟨j, by omega⟩, p), by simp [f, baseVal, hp]⟩
    · obtain ⟨q, hq⟩ : ∃ q, bm q = x := by
        have := Bm.range_orderEmbOfFin hb
        have hx' : x ∈ Set.range bm := by rw [this]; exact hx
        exact hx'
      exact ⟨.inr (⟨j, hj⟩, q), by simp [f, baseVal, hq]⟩
  have hcard : Fintype.card (BaseIdx M a b) = n := by
    rw [← hn, ← Finset.card_univ, ← Finset.card_image_of_injective _ hf_inj]
    congr 1
    ext k
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ => hi ▸ hfR i, hRf k⟩
  -- the common reindexing
  let e : BaseIdx M a b ≃ Fin n := Equiv.ofBijective
    (fun i => (Rows.orderIsoOfFin hn).symm ⟨f i, hfR i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i i' he => hf_inj (by
      have := congrArg (fun x => ((Rows.orderIsoOfFin hn x : Rows) : ℤ)) he
      simpa using this), by rw [hcard, Fintype.card_fin]⟩)
  have heR : ∀ i, Rows.orderEmbOfFin hn (e i) = f i := by
    intro i
    rw [← Finset.coe_orderIsoOfFin_apply]
    simp [e]
  have heC : ∀ i, Cols.orderEmbOfFin hn' (e i) = g i := by
    have hG := Finset.orderEmbOfFin_unique hn' (f := fun k => g (e.symm k))
      (fun k => hgC _) (fun k k' hkk => by
        have h1 := (Rows.orderEmbOfFin hn).strictMono hkk
        rw [← e.apply_symm_apply k, ← e.apply_symm_apply k', heR, heR] at h1
        exact (hlt _ _).mp h1)
    intro i
    rw [← hG]
    simp
  rw [← det_submatrix_equiv_self e]
  have : Matrix.submatrix
      (Matrix.of fun i i' : Fin n => h (Rows.orderEmbOfFin hn i - Cols.orderEmbOfFin hn' i'))
      e e = baseMatrix h M r (fun p => xw p) (fun q => bm q) (fun p => yh p)
        (fun q => cm q) := by
    refine Matrix.ext fun i i' => ?_
    simp only [submatrix_apply, of_apply, baseMatrix, heR, heC]
    rfl
  rw [this]
  exact mixed_baseline_det h M r v _ _ _ _ hneg (fun p => (mx p).2) (fun p => (my p).1)
    (fun q => (mb q).2) (fun q => (mc q).1) hv hvr

/-- The cardinality of a block list. -/
theorem card_of_blocks (M : ℕ) {r v : ℤ} (hv : 0 ≤ v) (hvr : v < r) {XW Bm Rows : Finset ℤ}
    (hXW : ∀ x ∈ XW, 0 ≤ x ∧ x ≤ v) (hBm : ∀ x ∈ Bm, v < x ∧ x < r)
    (hRows : ∀ k, k ∈ Rows ↔ (∃ j : ℕ, j ≤ M ∧ ∃ x ∈ XW, k = j * r + x) ∨
      (∃ j : ℕ, j < M ∧ ∃ x ∈ Bm, k = j * r + x)) :
    Rows.card = (M + 1) * XW.card + M * Bm.card := by
  have hr : 0 < r := by omega
  let φ : ℕ × ℤ → ℤ := fun p => p.1 * r + p.2
  have hR : Rows = ((Finset.range (M + 1)) ×ˢ XW).image φ ∪ ((Finset.range M) ×ˢ Bm).image φ := by
    ext k
    simp only [hRows, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
      Prod.exists, φ]
    constructor
    · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩)
      · exact Or.inl ⟨j, x, ⟨by omega, hx⟩, rfl⟩
      · exact Or.inr ⟨j, x, ⟨hj, hx⟩, rfl⟩
    · rintro (⟨j, x, ⟨hj, hx⟩, rfl⟩ | ⟨j, x, ⟨hj, hx⟩, rfl⟩)
      · exact Or.inl ⟨j, by omega, x, hx, rfl⟩
      · exact Or.inr ⟨j, hj, x, hx, rfl⟩
  have inj : ∀ {A : Finset ℤ}, (∀ x ∈ A, 0 ≤ x ∧ x < r) → ∀ {m : ℕ},
      Set.InjOn φ ((Finset.range m ×ˢ A : Finset (ℕ × ℤ)) : Set (ℕ × ℤ)) := by
    intro A hA m p hp p' hp' he
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp hp'
    obtain ⟨h1, h2⟩ := eq_block hr (hA _ hp.2).1 (hA _ hp.2).2 (hA _ hp'.2).1 (hA _ hp'.2).2 he
    exact Prod.ext (by exact_mod_cast h1) h2
  rw [hR, Finset.card_union_of_disjoint, Finset.card_image_of_injOn
    (inj fun x hx => ⟨(hXW x hx).1, by linarith [(hXW x hx).2]⟩),
    Finset.card_image_of_injOn (inj fun x hx => ⟨by linarith [(hBm x hx).1], (hBm x hx).2⟩),
    Finset.card_product, Finset.card_product, Finset.card_range, Finset.card_range]
  rw [Finset.disjoint_left]
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists, not_exists,
    not_and, φ]
  rintro k ⟨j, x, ⟨-, hx⟩, rfl⟩ j' x' ⟨-, hx'⟩ he
  obtain ⟨-, h2⟩ := eq_block hr (by linarith [(hBm x' hx').1]) (hBm x' hx').2 (hXW x hx).1
    (by linarith [(hXW x hx).2]) he
  linarith [(hBm x' hx').1, (hXW x hx).2]

/-! ### The actual source -/

/-- The native position of `j f + x`, `1 ≤ x ≤ f`. -/
theorem natPos_block {f m j x : ℤ} (hf : 0 < f) (hj : 0 ≤ j) (hx1 : 1 ≤ x) (hxf : x ≤ f) :
    natPos f m (j * f + x) = j * f + x - f * min j (m - 1) := by
  unfold natPos
  rw [ite_eq_right (by nlinarith), ediv_eq_of_bounds hf (q := j) (by linarith) (by nlinarith)]

/-- Every positive position is `j f + x` with `j ≥ 0` and `1 ≤ x ≤ f`. -/
theorem exists_block {f k : ℤ} (hf : 0 < f) (hk : 1 ≤ k) :
    ∃ j x, 0 ≤ j ∧ 1 ≤ x ∧ x ≤ f ∧ k = j * f + x :=
  ⟨(k - 1) / f, k - (k - 1) / f * f, Int.ediv_nonneg (by omega) hf.le,
    by have := Int.emod_add_ediv_mul (k - 1) f; have := Int.emod_lt_of_pos (k - 1) hf
       have := Int.emod_nonneg (k - 1) hf.ne'; omega,
    by have := Int.emod_add_ediv_mul (k - 1) f; have := Int.emod_lt_of_pos (k - 1) hf
       have := Int.emod_nonneg (k - 1) hf.ne'; omega, by ring⟩

section Source

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
  {V : Diagram} (hV : IsConnectedSkew V)

/-- The mark rows `X_W = X_J ∩ [0, v]` of the finer. -/
noncomputable def markRows (μ : MarkedInner) : Finset ℤ :=
  (Finset.Icc 0 (μ.width : ℤ)).filter fun x => Xw μ.E x = 1

/-- The private rows `B₋ = X_J ∩ (v, r)` of the finer. -/
noncomputable def privRows (μ : MarkedInner) : Finset ℤ :=
  (Finset.Ioo (μ.width : ℤ) μ.period).filter fun x => Xw μ.E x = 1

/-- The square mark columns `Ŷ = (Y_W \ {t}) ∪ {s} = (Y_J ∩ [0, v]) \ {t}` of the finer. -/
noncomputable def markCols (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  ((Finset.Icc 0 (μ.width : ℤ)).filter fun y => Yw μ.E y = 1).erase t

/-- The private columns `C₋ = Y_J ∩ (v, r)` of the finer. -/
noncomputable def privCols (μ : MarkedInner) : Finset ℤ :=
  (Finset.Ioo (μ.width : ℤ) μ.period).filter fun y => Yw μ.E y = 1

/-- The square baseline of a source: its columns off the slots `j r + s`, `j r + t`, and every
`j r + s`, `0 ≤ j ≤ M`. -/
noncomputable def mixedBaseline (E : Diagram) (r s t : ℤ) (M : ℕ) : Finset ℤ :=
  ((betaY E).filter fun k => k % r ≠ s ∧ k % r ≠ t) ∪
    (Finset.range (M + 1)).image fun j : ℕ => (j : ℤ) * r + s

include hl hc hph

theorem mixed_period_two : 2 ≤ μ.period := by
  obtain ⟨-, -, -, hv⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  omega

include hV

/-- **`ph:source-chart`, the rows.**  The rows of the actual source `E = V ∘_μ J` of a mixed (d)
finer are `j r + X_W` (`0 ≤ j ≤ M`) and `j r + B₋` (`0 ≤ j < M`). -/
theorem mixed_rows_iff (k : ℤ) :
    k ∈ betaX (μ.compose V) ↔
      (∃ j : ℕ, j ≤ span V ∧ ∃ x ∈ markRows μ, k = j * μ.period + x) ∨
        (∃ j : ℕ, j < span V ∧ ∃ x ∈ privRows μ, k = j * μ.period + x) := by
  have hf := mixed_period_two hl hc hph
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  have hM := span_pos hV
  have hspJ := (period_span hl).2
  have hnat := fun k h0 h1 =>
    (hl.compose_native hph hf hV k h0 h1).1 (by rw [hc]; simp [holesB])
  have hXr : Xw μ.E μ.period = 0 := by
    have := mixed_Xw_high hl hc hph (x := 0) le_rfl (by omega)
    rwa [add_zero, Xw_zero] at this
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  set v : ℤ := (μ.width : ℤ)
  rw [mem_betaX_iff_Xw hF, hS]
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨j, x, hj, hx1, hxr, rfl⟩ := exists_block (by omega : 0 < r) h1
    rw [hnat _ (by omega) (by rw [hS]; exact h2), natPos_block (by omega) hj hx1 hxr] at h3
    have hjM : j ≤ M := by
      by_contra h
      have : (M + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
      nlinarith
    rcases (show j ≤ M - 1 ∨ j = M by omega) with hj' | rfl
    · rw [min_eq_left hj', show j * r + x - r * j = x by ring] at h3
      have hxr' : x ≠ r := by rintro rfl; omega
      rcases (show x ≤ v ∨ v < x by omega) with hxv | hxv
      · refine Or.inl ⟨j.toNat, by omega, x, ?_, by rw [Int.toNat_of_nonneg hj]⟩
        simp only [markRows, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, hxv⟩, h3⟩
      · refine Or.inr ⟨j.toNat, by omega, x, ?_, by rw [Int.toNat_of_nonneg hj]⟩
        simp only [privRows, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨⟨hxv, by omega⟩, h3⟩
    · rw [min_eq_right (by omega), show M * r + x - r * (M - 1) = r + x by ring] at h3
      have hxv : x ≤ v := by nlinarith
      rw [mixed_Xw_high hl hc hph (by omega) hxv] at h3
      refine Or.inl ⟨(span V), le_rfl, x, ?_, rfl⟩
      simp only [markRows, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, hxv⟩, h3⟩
  · rintro (⟨j, hj, x, hx, rfl⟩ | ⟨j, hj, x, hx, rfl⟩)
    · simp only [markRows, Finset.mem_filter, Finset.mem_Icc] at hx
      have hx1 : 1 ≤ x := by
        rcases hx.1.1.lt_or_eq with h | rfl
        · exact h
        · rw [Xw_zero] at hx; omega
      have hjM : (j : ℤ) ≤ M := by simp only [M]; exact_mod_cast hj
      have hle : (j : ℤ) * r + x ≤ M * r + v := by nlinarith
      refine ⟨by nlinarith, hle, ?_⟩
      rw [hnat _ (by nlinarith) (by rw [hS]; exact hle),
        natPos_block (by omega) (by positivity) hx1 (by omega)]
      rcases (show (j : ℤ) ≤ M - 1 ∨ (j : ℤ) = M by omega) with hj' | hj'
      · rw [min_eq_left hj', show (j : ℤ) * r + x - r * j = x by ring]
        exact hx.2
      · rw [min_eq_right (by omega), hj', show M * r + x - r * (M - 1) = r + x by ring,
          mixed_Xw_high hl hc hph (by omega) hx.1.2]
        exact hx.2
    · simp only [privRows, Finset.mem_filter, Finset.mem_Ioo] at hx
      have hjM' : (j : ℤ) < M := by simp only [M]; exact_mod_cast hj
      have hjM : (j : ℤ) ≤ M - 1 := by omega
      have hle : (j : ℤ) * r + x ≤ M * r + v := by nlinarith
      refine ⟨by nlinarith, hle, ?_⟩
      rw [hnat _ (by nlinarith) (by rw [hS]; exact hle),
        natPos_block (by omega) (by positivity) (by omega) (by omega), min_eq_left hjM,
        show (j : ℤ) * r + x - r * j = x by ring]
      exact hx.2

/-- **`ph:source-chart`, the square baseline.**  The square baseline of the actual source of a
mixed (d) finer is `j r + Ŷ` (`0 ≤ j ≤ M`) and `j r + C₋` (`0 ≤ j < M`). -/
theorem mixed_baseline_iff (k : ℤ) :
    k ∈ mixedBaseline (μ.compose V) μ.period s t (span V) ↔
      (∃ j : ℕ, j ≤ span V ∧ ∃ y ∈ markCols μ t, k = j * μ.period + y) ∨
        (∃ j : ℕ, j < span V ∧ ∃ y ∈ privCols μ, k = j * μ.period + y) := by
  have hf := mixed_period_two hl hc hph
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hYs, hYt, -, -⟩ := mixed_slots hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hE := hl.1.1
  have hF := hl.isConnectedSkew_compose hV
  have hS := MarkedInner.span_compose hV hl
  have hM := span_pos hV
  have hspJ := (period_span hl).2
  have hnat := fun k h0 h1 (hk : k % μ.period ≠ t ∧ k % μ.period ≠ s) =>
    (hl.compose_native hph hf hV k h0 h1).2 (by rw [hc]; simp [holesA, hk.1, hk.2])
  have hhigh := fun x h0 h1 => mixed_Yw_high hl hc hph (x := x) h0 h1
  set r := μ.period
  set M : ℤ := (span V : ℤ)
  set v : ℤ := (μ.width : ℤ)
  have hYrv : ∀ y, y ≠ s → y ≠ t → 0 ≤ y → y ≤ v → Yw μ.E (r + y) = Yw μ.E y :=
      fun y h1 h2 h3 h4 => by
    rw [hhigh y h3 h4, ite_eq_right (by tauto)]
  have hmod : ∀ (j : ℤ) y, 0 ≤ y → y < r → (j * r + y) % r = y := fun j y h1 h2 => by
    rw [add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h1 h2]
  have hmc : ∀ y, y ∈ markCols μ t ↔ y ≠ t ∧ (0 ≤ y ∧ y ≤ v) ∧ Yw μ.E y = 1 := fun y => by
    simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]; rfl
  have hpc : ∀ y, y ∈ privCols μ ↔ (v < y ∧ y < r) ∧ Yw μ.E y = 1 := fun y => by
    simp only [privCols, Finset.mem_filter, Finset.mem_Ioo]; rfl
  simp only [mixedBaseline, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
    Finset.mem_range]
  rw [mem_betaY_iff_Yw hF, hS]
  constructor
  · rintro (⟨⟨h0, h1, h2⟩, hks, hkt⟩ | ⟨j, hj, rfl⟩)
    · rcases h0.lt_or_eq with h0 | rfl
      · obtain ⟨j, x, hj, hx1, hxr, rfl⟩ := exists_block (by omega : 0 < r) h0
        rw [hnat _ (by omega) (by rw [hS]; omega) ⟨hkt, hks⟩,
          natPos_block (by omega) hj hx1 hxr] at h2
        have hjM : j ≤ M := by
          by_contra h
          have : (M + 1) * r ≤ j * r := mul_le_mul_of_nonneg_right (by omega) (by omega)
          nlinarith
        rcases (show j ≤ M - 1 ∨ j = M by omega) with hj' | rfl
        · rw [min_eq_left hj', show j * r + x - r * j = x by ring] at h2
          rcases (show x = r ∨ x ≤ v ∨ (v < x ∧ x < r) by omega) with rfl | hxv | hxv
          · have ht : t ≠ 0 := fun h => hkt (by rw [h, show j * r + r = (j + 1) * r + 0 by ring,
              hmod _ _ le_rfl (by omega)])
            refine Or.inl ⟨(j + 1).toNat, by omega, 0, (hmc 0).mpr ⟨fun h => ht h.symm,
              ⟨le_rfl, by omega⟩, by rw [← h2, ← add_zero r, hYrv 0 (by omega) (by omega) le_rfl
                (by omega)]⟩, by rw [Int.toNat_of_nonneg (by omega)]; ring⟩
          · have hxm := hmod j x (by omega) (by omega)
            refine Or.inl ⟨j.toNat, by omega, x, (hmc x).mpr ⟨fun h => hkt (by rw [hxm, h]),
              ⟨by omega, hxv⟩, h2⟩, by rw [Int.toNat_of_nonneg hj]⟩
          · exact Or.inr ⟨j.toNat, by omega, x, (hpc x).mpr ⟨hxv, h2⟩,
              by rw [Int.toNat_of_nonneg hj]⟩
        · rw [min_eq_right (by omega), show M * r + x - r * (M - 1) = r + x by ring] at h2
          have hxv : x < v := by nlinarith
          have hxm := hmod M x (by omega) (by omega)
          rw [hYrv x (fun h => hks (by rw [hxm, h])) (fun h => hkt (by rw [hxm, h])) (by omega)
            hxv.le] at h2
          exact Or.inl ⟨span V, le_rfl, x, (hmc x).mpr ⟨fun h => hkt (by rw [hxm, h]),
            ⟨by omega, hxv.le⟩, h2⟩, rfl⟩
      · have ht : t ≠ 0 := fun h => hkt (by rw [h]; simp)
        exact Or.inl ⟨0, by omega, 0, (hmc 0).mpr ⟨fun h => ht h.symm, ⟨le_rfl, by omega⟩,
          Yw_zero _⟩, by simp⟩
    · exact Or.inl ⟨j, by omega, s, (hmc s).mpr ⟨by omega, ⟨by omega, hsv⟩, hYs⟩, rfl⟩
  · rintro (⟨j, hj, y, hy, rfl⟩ | ⟨j, hj, y, hy, rfl⟩)
    · obtain ⟨hyt, ⟨hy0, hyv⟩, hYy⟩ := (hmc y).mp hy
      by_cases hys : y = s
      · exact Or.inr ⟨j, by omega, by rw [hys]⟩
      left
      have hjM : (j : ℤ) ≤ M := by simp only [M]; exact_mod_cast hj
      have hym := hmod j y hy0 (by omega)
      have hyv' : (j : ℤ) = M → y < v := by
        intro hjm
        by_contra hvy
        have : y = v := by omega
        have h := hhigh v (by omega) le_rfl
        rw [ite_eq_right (by rw [← this]; tauto), show r + v = (span μ.E : ℤ) by omega,
          Yw_span (span_pos hE)] at h
        rw [this] at hYy; omega
      have hlt : (j : ℤ) * r + y < M * r + v := by
        rcases (show (j : ℤ) ≤ M - 1 ∨ (j : ℤ) = M by omega) with h | h
        · nlinarith
        · rw [h]; have := hyv' h; omega
      refine ⟨⟨by positivity, hlt, ?_⟩, by rw [hym]; exact hys, by rw [hym]; exact hyt⟩
      rcases hy0.lt_or_eq with hy1 | rfl
      · rw [hnat _ (by positivity) (by rw [hS]; omega) ⟨by rw [hym]; exact hyt,
          by rw [hym]; exact hys⟩, natPos_block (by omega) (by positivity) hy1 (by omega)]
        rcases (show (j : ℤ) ≤ M - 1 ∨ (j : ℤ) = M by omega) with h | h
        · rw [min_eq_left h, show (j : ℤ) * r + y - r * j = y by ring]; exact hYy
        · rw [min_eq_right (by omega), h, show M * r + y - r * (M - 1) = r + y by ring,
            hYrv y hys hyt hy1.le hyv]
          exact hYy
      · rcases Nat.eq_zero_or_pos j with rfl | hj0
        · simp [Yw_zero]
        · have e : (j : ℤ) * r + 0 = ((j : ℤ) - 1) * r + r := by ring
          rw [hnat _ (by positivity) (by rw [hS]; omega) ⟨by rw [hym]; exact hyt,
            by rw [hym]; exact hys⟩, e, natPos_block (by omega) (by omega) (by omega) le_rfl,
            min_eq_left (by omega), show ((j : ℤ) - 1) * r + r - r * ((j : ℤ) - 1) = r + 0 by ring,
            hYrv 0 hys hyt le_rfl (by omega)]
          exact hYy
    · obtain ⟨⟨hy1, hy2⟩, hYy⟩ := (hpc y).mp hy
      have hjM' : (j : ℤ) < M := by simp only [M]; exact_mod_cast hj
      have hym := hmod j y (by omega) hy2
      have hjr : 0 ≤ (j : ℤ) * r := mul_nonneg (by positivity) (by omega)
      have hk0 : 0 ≤ (j : ℤ) * r + y := by omega
      left
      refine ⟨⟨hk0, by nlinarith, ?_⟩, by rw [hym]; omega, by rw [hym]; omega⟩
      rw [hnat _ hk0 (by rw [hS]; nlinarith) ⟨by rw [hym]; omega, by rw [hym]; omega⟩,
        natPos_block (by omega) (by positivity) (by omega) hy2.le, min_eq_left (by omega),
        show (j : ℤ) * r + y - r * j = y by ring]
      exact hYy

omit hl hc hph hV in
theorem markRows_bounds : ∀ x ∈ markRows μ, 0 ≤ x ∧ x ≤ μ.width := fun x hx => by
  simp only [markRows, Finset.mem_filter, Finset.mem_Icc] at hx; exact hx.1

omit hl hc hph hV in
theorem markCols_bounds : ∀ y ∈ markCols μ t, 0 ≤ y ∧ y ≤ μ.width := fun y hy => by
  simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc] at hy; exact hy.2.1

omit hl hc hph hV in
theorem privRows_bounds : ∀ x ∈ privRows μ, (μ.width : ℤ) < x ∧ x < μ.period := fun x hx => by
  simp only [privRows, Finset.mem_filter, Finset.mem_Ioo] at hx; exact hx.1

omit hl hc hph hV in
theorem privCols_bounds : ∀ y ∈ privCols μ, (μ.width : ℤ) < y ∧ y < μ.period := fun y hy => by
  simp only [privCols, Finset.mem_filter, Finset.mem_Ioo] at hy; exact hy.1

omit hV in
theorem markCols_card : (markCols μ t).card = (markRows μ).card := by
  have h := legal_low_card hl
  have ht : t ∈ (Finset.Icc 0 (μ.width : ℤ)).filter fun y => Yw μ.E y = 1 := by
    obtain ⟨ht0, hts, hsv, -⟩ := mixed_phases hl hc hph
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨ht0, by omega⟩, (mixed_slots hl hc hph).2.1⟩
  unfold markCols markRows
  rw [Finset.card_erase_of_mem ht]
  omega

omit hc hph hV in
theorem privCols_card : (privCols μ).card = (privRows μ).card := by
  have h := legal_mid_card hl
  unfold privCols privRows
  omega

theorem mixedBaseline_card :
    (mixedBaseline (μ.compose V) μ.period s t (span V)).card = (betaX (μ.compose V)).card := by
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  rw [card_of_blocks (span V) hnar.1 hnar.2 markCols_bounds privCols_bounds
      (mixed_baseline_iff hl hc hph hV),
    card_of_blocks (span V) hnar.1 hnar.2 markRows_bounds privRows_bounds
      (mixed_rows_iff hl hc hph hV),
    markCols_card hl hc hph, privCols_card hl]

/-- **`ph:mixed-baseline-det`.**  The Jacobi--Trudi determinant of the rows and the square
baseline of the actual source `E = V ∘_μ J` of a mixed (d) finer is `Â^{M+1} C_priv^M`, with
`Â = det JT(X_W, (Y_W \ {t}) ∪ {s})` and `C_priv = det JT(B₋, C₋)`, all lists increasing. -/
theorem mixed_baseline_det_actual {R : Type*} [CommRing R] (h : ℤ → R)
    (hneg : ∀ m, m < 0 → h m = 0) :
    (Matrix.of fun i i' : Fin (betaX (μ.compose V)).card =>
        h ((betaX (μ.compose V)).orderEmbOfFin rfl i
          - (mixedBaseline (μ.compose V) μ.period s t (span V)).orderEmbOfFin
              (mixedBaseline_card hl hc hph hV) i')).det
      = (Matrix.of fun p p' : Fin (markRows μ).card =>
          h ((markRows μ).orderEmbOfFin rfl p
            - (markCols μ t).orderEmbOfFin (markCols_card hl hc hph) p')).det ^ (span V + 1)
        * (Matrix.of fun q q' : Fin (privRows μ).card =>
          h ((privRows μ).orderEmbOfFin rfl q
            - (privCols μ).orderEmbOfFin (privCols_card hl) q')).det ^ span V := by
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  exact det_jt_of_blocks h hneg (span V) hnar.1 hnar.2 rfl _ rfl _ rfl _
    (markRows_bounds) (markCols_bounds)
    (privRows_bounds) (privCols_bounds)
    (mixed_rows_iff hl hc hph hV) (mixed_baseline_iff hl hc hph hV)

end Source

end SkewRibbonRecognition.Comparison
