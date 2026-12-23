-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepConst.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepConst.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/MixedEmptyProofsStepConst.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.MixedEmptyProofsElimData
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Comparison.MixedBlocks

/-!
# The three constants of the fixed-block elimination are nonzero

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "An empty upper over a mixed
inner" (`app:mixed-empty`, `rt:mixed-empty`), the hypotheses of `rt:mixed-source-normalization`
and `rt:mixed-terminal-reader`: over the fraction field of `Λ` at the letters `h = hh`, the
constant block `D_0`, and the constants `G_0`, `A_0` of the Schur complement, are nonzero, by
weak sorted feasibility of the prefix heights of `J`.

* `det_labeled_ne_zero`: a square Jacobi--Trudi matrix with injective labels, whose row and
  column sets satisfy the threshold counts `#(C ∩ [θ, ∞)) ≤ #(R ∩ [θ, ∞))`, has nonzero
  determinant, whatever the order of the labels.
* `mixedRow_mem`: `v ∈ X_W`, from the heights `h_J(v) = 1`, `h_J ≥ 2` on `[s, v)`.
* `det_D0_ne_zero`, `coeff_G0_ne_zero`, `coeff_A0_ne_zero`: the three constants, for every
  enumeration of the fixed phases, in the fraction field of `Λ`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open PowerSeries Matrix Finset SkewGluing Comparison

section Labeled

/-- **Weak sorted feasibility.**  A Jacobi--Trudi determinant with injective row and column
labels, whose threshold counts interlace, is nonzero. -/
theorem det_labeled_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ κ : ι → ℤ)
    (hρ : Function.Injective ρ) (hκ : Function.Injective κ) (R C : Finset ℤ)
    (hR : ∀ y, y ∈ R ↔ ∃ i, ρ i = y) (hC : ∀ y, y ∈ C ↔ ∃ i, κ i = y)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) :
    (Matrix.of fun i j => algebraMap Lambda (FractionRing Lambda) (hh (ρ i - κ j))).det ≠ 0 := by
  classical
  have hRk : R.card = Fintype.card ι := by
    have : R = Finset.univ.image ρ := by ext y; rw [hR]; simp
    rw [this, Finset.card_image_of_injective _ hρ, Finset.card_univ]
  have hCk : C.card = Fintype.card ι := by
    have : C = Finset.univ.image κ := by ext y; rw [hC]; simp
    rw [this, Finset.card_image_of_injective _ hκ, Finset.card_univ]
  have hle := decEnum_le_of_count hRk hCk hcount
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ (decEnum R hRk) hρ
    (decEnum_strictAnti R hRk).injective fun y => by
    rw [← hR]
    exact ⟨fun hy => exists_decEnum _ hRk hy, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ hRk i⟩
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ (decEnum C hCk) hκ
    (decEnum_strictAnti C hCk).injective fun y => by
    rw [← hC]
    exact ⟨fun hy => exists_decEnum _ hCk hy, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ hCk i⟩
  obtain ⟨ε, hε⟩ := det_submatrix_two_equiv (K := FractionRing Lambda) e f
  have hmat : (Matrix.of fun i j => algebraMap Lambda (FractionRing Lambda) (hh (ρ i - κ j))) =
      (jtF (decEnum R hRk) (decEnum C hCk)).submatrix e f := by
    ext i j
    simp [jtF, SkewGluing.jtMatrix, he, hf]
  rw [hmat, hε]
  exact mul_ne_zero (by simp) (det_jtF_ne_zero (decEnum_strictAnti R hRk)
    (decEnum_strictAnti C hCk) hle)

end Labeled

section Coefficient

variable {K : Type*} [Field K] {q : ℕ}

/-- The constant block of the border, with the row `v` and the column label `c`: the Schur
complement entry at row `v` and column `c` times `det D_0` is the bordered determinant. -/
theorem coeff0_elimSchur_mul (h : ℤ → K) (r : ℤ) (bph cph : Fin q → ℤ) (v t0 s0 β : ℤ) (d : ℕ)
    (hD : (constBlock h bph cph).det ≠ 0) (j : Fin 2) :
    coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 j) * (constBlock h bph cph).det =
      (Matrix.of fun (i i' : Fin q ⊕ Unit) =>
        h (Sum.elim bph (fun _ => v) i -
          Sum.elim cph (fun _ => (![t0, s0] : Fin 2 → ℤ) j) i')).det := by
  classical
  have hu : IsUnit (constMat (elimBlocks h r bph cph v t0 s0 β d).1).det := by
    rw [constMat_elim]; exact IsUnit.mk0 _ hD
  set Dm := (elimBlocks h r bph cph v t0 s0 β d).1 with hDm
  have hinv : constMat Dm⁻¹ = (constMat Dm)⁻¹ := by
    symm
    refine Matrix.inv_eq_left_inv ?_
    have h3 := Matrix.nonsing_inv_mul Dm (isUnit_det_of_constMat Dm hu)
    have h4 := congrArg (fun A => constMat A) h3
    simp only [constMat, Matrix.map_mul] at h4 ⊢
    rw [h4]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  have hsch : constMat (elimSchur h r bph cph v t0 s0 β d) =
      constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.2 -
        constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.1 * (constMat Dm)⁻¹ *
          constMat (elimBlocks h r bph cph v t0 s0 β d).2.1 := by
    rw [← hinv]
    simp only [elimSchur, schurOf, constMat]
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul]
  have hentry : coeff 0 (elimSchur h r bph cph v t0 s0 β d 0 j) =
      (constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.2 -
        constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.1 * (constMat Dm)⁻¹ *
          constMat (elimBlocks h r bph cph v t0 s0 β d).2.1) 0 j := by
    rw [← hsch, coeff_zero_eq_constantCoeff]
    rfl
  letI : Invertible (constMat Dm) := Matrix.invertibleOfIsUnitDet _ hu
  have hbord : (Matrix.of fun (i i' : Fin q ⊕ Unit) =>
        h (Sum.elim bph (fun _ => v) i -
          Sum.elim cph (fun _ => (![t0, s0] : Fin 2 → ℤ) j) i')) =
      Matrix.fromBlocks (constMat Dm)
        (Matrix.of fun (i : Fin q) (_ : Unit) =>
          constMat (elimBlocks h r bph cph v t0 s0 β d).2.1 i j)
        (Matrix.of fun (_ : Unit) (i : Fin q) =>
          constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.1 0 i)
        (Matrix.of fun (_ _ : Unit) =>
          constMat (elimBlocks h r bph cph v t0 s0 β d).2.2.2 0 j) := by
    ext a b
    rcases a with i | _ <;> rcases b with i' | _
    · simp [hDm, constMat_elim, constBlock]
    · simp [constMat, elimBlocks, Lmat, Lser]
    · simp [constMat, elimBlocks, Lmat, Lser]
    · simp [constMat, elimBlocks, Lmat, Lser]
  rw [hbord, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, hentry, mul_comm, constMat_elim]
  congr 1
  rw [Matrix.det_unique]
  simp [Matrix.mul_apply, Matrix.sub_apply, Finset.sum_mul]

end Coefficient

section Counts

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hc hph

/-- **The counts with the row `v` and the column `s` deleted.**  The same interlacing as
`native_minor_counts`, at the row `b = v`. -/
theorem native_minor_counts_le {b : ℤ} (hb : b ∈ nativeRows μ) (hbv : b ≤ μ.width) (θ : ℤ) :
    (((nativeCols μ t).erase s).filter (fun x => θ ≤ x)).card ≤
      (((nativeRows μ).erase b).filter (fun x => θ ≤ x)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, hpos2⟩ := native_heights hl hc hph
  obtain ⟨hYs, hYt, -, -⟩ := mixed_slots hl hc hph
  obtain ⟨-, hcount⟩ := native_counts hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hsC : s ∈ nativeCols μ t := by
    unfold nativeCols
    rw [Finset.mem_erase, Finset.mem_filter, mem_betaY_iff_Yw hJ]
    exact ⟨by omega, ⟨by omega, by omega, hYs⟩, by omega⟩
  have htY : t ∈ (betaY μ.E).filter (· < μ.period) := by
    rw [Finset.mem_filter, mem_betaY_iff_Yw hJ]; exact ⟨⟨ht0, by omega, hYt⟩, by omega⟩
  have hb1 : 1 ≤ b := by
    unfold nativeRows at hb; rw [Finset.mem_filter, mem_betaX_iff_Xw hJ] at hb; exact hb.1.1
  have er : ∀ (S : Finset ℤ) (y : ℤ), y ∈ S →
      (((S.erase y).filter (fun x => θ ≤ x)).card : ℤ) =
        (S.filter (fun x => θ ≤ x)).card - if θ ≤ y then 1 else 0 :=
    fun S y hy => card_filter_erase S hy θ
  have e1 := er _ s hsC
  have e2 := er _ b hb
  have h0 := hcount θ
  by_cases hθb : b < θ
  · rw [ite_eq_right (by omega)] at e2
    split_ifs at e1 <;> omega
  by_cases hθ0 : θ ≤ 0
  · have hc := (native_counts hl hc hph).1
    have f1 : (nativeCols μ t).filter (fun x => θ ≤ x) = nativeCols μ t :=
      Finset.filter_true_of_mem fun x hx => by
        unfold nativeCols at hx
        have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [mem_betaY_iff_Yw hJ] at this; omega
    have f2 : (nativeRows μ).filter (fun x => θ ≤ x) = nativeRows μ :=
      Finset.filter_true_of_mem fun x hx => by
        unfold nativeRows at hx
        have := (Finset.mem_filter.mp hx).1
        rw [mem_betaX_iff_Xw hJ] at this; omega
    rw [f1] at e1; rw [f2] at e2
    rw [ite_eq_left (by omega)] at e1 e2
    omega
  have hk := tail_count hJ (r := μ.period) (θ := θ) (by omega) (by omega) (by omega)
  rw [hr] at hk
  have hcY : (((nativeCols μ t).filter (fun x => θ ≤ x)).card : ℤ) =
      (((betaY μ.E).filter (· < μ.period)).filter (fun x => θ ≤ x)).card -
        if θ ≤ t then 1 else 0 := by
    unfold nativeCols
    exact er _ t htY
  change (((nativeRows μ).filter (fun x => θ ≤ x)).card : ℤ) - _ = _ at hk
  rw [ite_eq_left (by omega)] at e2
  by_cases hθs : θ ≤ s
  · rw [ite_eq_left hθs] at e1
    have := hpos (θ - 1) (by omega) (by omega)
    split_ifs at hcY <;> omega
  · rw [ite_eq_right hθs] at e1
    have := hpos2 (θ - 1) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hcY
    omega

/-- The columns of the `A`-border: `nativeCols` with the contact `s` replaced by the phase `t`
have no more entries above any threshold than `nativeCols`. -/
theorem border_cols_counts (θ : ℤ) :
    ((insert t ((nativeCols μ t).erase s)).filter (fun x => θ ≤ x)).card ≤
      ((nativeCols μ t).filter (fun x => θ ≤ x)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hYs, hYt, -, -⟩ := mixed_slots hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hsC : s ∈ nativeCols μ t := by
    unfold nativeCols
    rw [Finset.mem_erase, Finset.mem_filter, mem_betaY_iff_Yw hJ]
    exact ⟨by omega, ⟨by omega, by omega, hYs⟩, by omega⟩
  have htC : t ∉ (nativeCols μ t).erase s := fun h => by
    unfold nativeCols at h
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have e1 := card_filter_erase (nativeCols μ t) hsC θ
  rw [Finset.filter_insert]
  by_cases hθt : θ ≤ t
  · rw [if_pos hθt, Finset.card_insert_of_notMem (fun h => htC (Finset.mem_filter.mp h).1)]
    rw [if_pos (by omega)] at e1
    have : 1 ≤ ((nativeCols μ t).filter (fun x => θ ≤ x)).card :=
      Finset.card_pos.mpr ⟨s, Finset.mem_filter.mpr ⟨hsC, by omega⟩⟩
    omega
  · rw [ite_eq_right hθt]
    split_ifs at e1 <;> omega

end Counts

section Sets

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hc hph

/-- **`v ∈ X_W`.**  The private singleton diagonal at `v` puts the row `v` in `X_J`. -/
theorem width_mem_markRows : (μ.width : ℤ) ∈ markRows μ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨hpos, -, hpos2⟩ := native_heights hl hc hph
  obtain ⟨hvh, -, -⟩ := mixed_heights hl
  have hsucc := hwd_succ μ.E (k := (μ.width : ℤ) - 1) (by omega)
  rw [show (μ.width : ℤ) - 1 + 1 = μ.width by ring, hvh] at hsucc
  have bx := Xw_bit hJ (k := (μ.width : ℤ)) (by omega) (by omega)
  have by' := Yw_bit hJ (k := (μ.width : ℤ)) (by omega) (by omega)
  have hX : Xw μ.E μ.width = 1 := by
    rcases hsv.lt_or_eq with hlt | heq
    · have := hpos2 ((μ.width : ℤ) - 1) (by omega) (by omega)
      omega
    · have hY : Yw μ.E μ.width = 1 := by rw [← heq]; exact (mixed_slots hl hc hph).1
      have := hpos ((μ.width : ℤ) - 1) (by omega) (by omega)
      omega
  simp only [markRows, Finset.mem_filter, Finset.mem_Icc]
  exact ⟨⟨by omega, le_rfl⟩, hX⟩

theorem nativeRows_iff (y : ℤ) : y ∈ nativeRows μ ↔ y ∈ markRows μ ∨ y ∈ privRows μ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  simp only [nativeRows, markRows, privRows, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioo,
    mem_betaX_iff_Xw hJ]
  constructor
  · rintro ⟨⟨h1, h2, h3⟩, h4⟩
    by_cases hyv : y ≤ μ.width
    · exact Or.inl ⟨⟨by omega, hyv⟩, h3⟩
    · exact Or.inr ⟨⟨by omega, h4⟩, h3⟩
  · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · refine ⟨⟨?_, by omega, h3⟩, by omega⟩
      rcases h1.lt_or_eq with h | rfl
      · omega
      · rw [Xw_zero] at h3; omega
    · exact ⟨⟨by omega, by omega, h3⟩, h2⟩

theorem nativeCols_iff (y : ℤ) : y ∈ nativeCols μ t ↔ y ∈ markCols μ t ∨ y ∈ privCols μ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  simp only [nativeCols, markCols, privCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc,
    Finset.mem_Ioo, mem_betaY_iff_Yw hJ]
  constructor
  · rintro ⟨h0, ⟨h1, h2, h3⟩, h4⟩
    by_cases hyv : y ≤ μ.width
    · exact Or.inl ⟨h0, ⟨h1, hyv⟩, h3⟩
    · exact Or.inr ⟨⟨by omega, h4⟩, h3⟩
  · rintro (⟨h0, ⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
    · exact ⟨h0, ⟨h1, by omega, h3⟩, by omega⟩
    · refine ⟨by omega, ⟨by omega, by omega, h3⟩, h2⟩

end Sets

section Constants

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ}
  (hph : μ.HasPhases s t)
include hl hc hph

/-- A bordered determinant with injective labels. -/
theorem det_bordered_ne_zero {q : ℕ} (bph cph : Fin q → ℤ) (a b : ℤ)
    (hbi : Function.Injective bph) (hci : Function.Injective cph) (ha : ∀ i, bph i ≠ a)
    (hb : ∀ i, cph i ≠ b) (R C : Finset ℤ) (hR : ∀ y, y ∈ R ↔ (∃ i, bph i = y) ∨ y = a)
    (hC : ∀ y, y ∈ C ↔ (∃ i, cph i = y) ∨ y = b)
    (hcount : ∀ θ, (C.filter (θ ≤ ·)).card ≤ (R.filter (θ ≤ ·)).card) :
    (Matrix.of fun (i i' : Fin q ⊕ Unit) => algebraMap Lambda (FractionRing Lambda)
        (hh (Sum.elim bph (fun _ => a) i - Sum.elim cph (fun _ => b) i'))).det ≠ 0 := by
  refine det_labeled_ne_zero (Sum.elim bph (fun _ => a)) (Sum.elim cph (fun _ => b)) ?_ ?_ R C
    ?_ ?_ hcount
  · rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hbi hij)
    · exact absurd hij (ha i)
    · exact absurd hij.symm (ha j)
    · rfl
  · rintro (i | i) (j | j) hij
    · exact congrArg Sum.inl (hci hij)
    · exact absurd hij (hb i)
    · exact absurd hij.symm (hb j)
    · rfl
  · intro y
    rw [hR]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr (), rfl⟩
    · rintro ⟨(i | i), hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr hi.symm
  · intro y
    rw [hC]
    constructor
    · rintro (⟨i, hi⟩ | rfl)
      · exact ⟨Sum.inl i, hi⟩
      · exact ⟨Sum.inr (), rfl⟩
    · rintro ⟨(i | i), hi⟩
      · exact Or.inl ⟨i, hi⟩
      · exact Or.inr hi.symm

/-- **The three constants are nonzero.**  Over the fraction field of `Λ`, at the letters `h = hh`,
and for every enumeration of the fixed phases, `det D_0`, `G_0` and `A_0` are nonzero. -/
theorem mixed_consts_ne_zero {q : ℕ} (bph cph : Fin q → ℤ) (hbi : Function.Injective bph)
    (hci : Function.Injective cph)
    (hbph : ∀ x, (∃ i, bph i = x) ↔ ((x ∈ markRows μ ∧ x ≠ μ.width) ∨ x ∈ privRows μ))
    (hcph : ∀ x, (∃ i, cph i = x) ↔ ((x ∈ markCols μ t ∧ x ≠ s) ∨ x ∈ privCols μ))
    (β : ℤ) (d : ℕ) :
    (constBlock (fun m => algebraMap Lambda (FractionRing Lambda) (hh m)) bph cph).det ≠ 0 ∧
    coeff 0 (elimSchur (fun m => algebraMap Lambda (FractionRing Lambda) (hh m)) μ.period bph cph
      μ.width t s β d 0 1) ≠ 0 ∧
    coeff 0 (elimSchur (fun m => algebraMap Lambda (FractionRing Lambda) (hh m)) μ.period bph cph
      μ.width t s β d 0 0) ≠ 0 := by
  classical
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hv := width_mem_markRows hl hc hph
  have hsC : s ∈ markCols μ t := by
    have := (mixed_slots hl hc hph).1
    simp only [markCols, Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨by omega, hsv⟩, this⟩
  have htC : t ∉ markCols μ t := by simp [markCols]
  have hvnot : ∀ i, bph i ≠ μ.width := fun i h => by
    have := (hbph (bph i)).mp ⟨i, rfl⟩
    rcases this with ⟨-, h2⟩ | h2
    · exact h2 h
    · have := (privRows_bounds (μ := μ) _ h2).1; omega
  have hsnot : ∀ i, cph i ≠ s := fun i h => by
    have := (hcph (cph i)).mp ⟨i, rfl⟩
    rcases this with ⟨-, h2⟩ | h2
    · exact h2 h
    · have := (privCols_bounds (μ := μ) _ h2).1; omega
  have htnot : ∀ i, cph i ≠ t := fun i h => by
    have := (hcph (cph i)).mp ⟨i, rfl⟩
    rcases this with ⟨h2, -⟩ | h2
    · exact htC (h ▸ h2)
    · have := (privCols_bounds (μ := μ) _ h2).1; omega
  obtain ⟨hcardC, hcountN⟩ := native_counts hl hc hph
  have hRfull : ∀ y, y ∈ nativeRows μ ↔ (∃ i, bph i = y) ∨ y = μ.width := by
    intro y
    rw [nativeRows_iff hl hc hph, hbph]
    constructor
    · rintro (h | h)
      · by_cases hy : y = μ.width
        · exact Or.inr hy
        · exact Or.inl (Or.inl ⟨h, hy⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨h, -⟩ | h) | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl hv
  have hCG : ∀ y, y ∈ nativeCols μ t ↔ (∃ i, cph i = y) ∨ y = s := by
    intro y
    rw [nativeCols_iff hl hc hph, hcph]
    constructor
    · rintro (h | h)
      · by_cases hy : y = s
        · exact Or.inr hy
        · exact Or.inl (Or.inl ⟨h, hy⟩)
      · exact Or.inl (Or.inr h)
    · rintro ((⟨h, -⟩ | h) | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl hsC
  have hCA : ∀ y, y ∈ insert t ((nativeCols μ t).erase s) ↔ (∃ i, cph i = y) ∨ y = t := by
    intro y
    rw [Finset.mem_insert, Finset.mem_erase, hCG]
    constructor
    · rintro (rfl | ⟨h1, (h | h)⟩)
      · exact Or.inr rfl
      · exact Or.inl h
      · exact absurd h h1
    · rintro (⟨i, hi⟩ | rfl)
      · exact Or.inr ⟨fun h => hsnot i (hi.trans h), Or.inl ⟨i, hi⟩⟩
      · exact Or.inl rfl
  have hD : (constBlock (fun m => algebraMap Lambda (FractionRing Lambda) (hh m)) bph cph).det
      ≠ 0 := by
    refine det_labeled_ne_zero bph cph hbi hci ((nativeRows μ).erase μ.width)
      ((nativeCols μ t).erase s) ?_ ?_ ?_
    · intro y
      rw [Finset.mem_erase, hRfull]
      constructor
      · rintro ⟨h1, (h | h)⟩
        · exact h
        · exact absurd h h1
      · rintro ⟨i, rfl⟩
        exact ⟨hvnot i, Or.inl ⟨i, rfl⟩⟩
    · intro y
      rw [Finset.mem_erase, hCG]
      constructor
      · rintro ⟨h1, (h | h)⟩
        · exact h
        · exact absurd h h1
      · rintro ⟨i, rfl⟩
        exact ⟨hsnot i, Or.inl ⟨i, rfl⟩⟩
    · intro θ
      have := native_minor_counts_le hl hc hph (b := μ.width) ((nativeRows_iff hl hc hph _).mpr
        (Or.inl hv)) le_rfl θ
      exact this
  refine ⟨hD, ?_, ?_⟩
  · intro h0
    have := coeff0_elimSchur_mul (fun m => algebraMap Lambda (FractionRing Lambda) (hh m))
      μ.period bph cph μ.width t s β d hD 1
    rw [h0, zero_mul] at this
    refine det_bordered_ne_zero hl hc hph bph cph μ.width s hbi hci hvnot hsnot (nativeRows μ)
      (nativeCols μ t) hRfull hCG hcountN ?_
    exact this.symm
  · intro h0
    have := coeff0_elimSchur_mul (fun m => algebraMap Lambda (FractionRing Lambda) (hh m))
      μ.period bph cph μ.width t s β d hD 0
    rw [h0, zero_mul] at this
    refine det_bordered_ne_zero hl hc hph bph cph μ.width t hbi hci hvnot htnot (nativeRows μ)
      (insert t ((nativeCols μ t).erase s)) hRfull hCA
      (fun θ => (border_cols_counts hl hc hph θ).trans (hcountN θ)) ?_
    exact this.symm

end Constants

end SkewRibbonRecognition
