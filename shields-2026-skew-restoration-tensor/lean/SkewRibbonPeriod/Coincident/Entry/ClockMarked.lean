-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/ClockMarked.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/ClockMarked.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/ClockMarked.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Entry.ClockTop
import SkewRibbonPeriod.Coincident.Chart.SplitGeneral
import SkewRibbonPeriod.Coincident.Entry.FlagCount

/-!
# The clock trace lives on the marked block

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): "Apply the appropriate equation to the complete
normalized marked-band quotient in `eq:marked-floor` ... The operator lowers floor degree by `B`
and fixes the whole low proper product."

The specialized top matrix `M = (topE (ρ i) (κ j))` of `ClockEquation.top_trace` is block
triangular for the band function `splitBand` once its columns are paired with its rows band by
band (`det_split_general`).  The clock trace `tr (M⁻¹ E)` of the specialized shifted matrix `E`
(`shiftE`) is then the clock trace of the marked block alone (`clock_trace_marked`):

* a marked row against a private column: the shifted entry vanishes, since a marked residue is
  below every private residue;
* a private row against a marked column: the inverse entry vanishes, since the inverse is block
  triangular and the marked band is the last;
* two private indices: a nonzero shifted entry `h_{β - γ - Bg}` needs `⌊β / g⌋ ≥ ⌊γ / g⌋ + B`, so
  the row lies in a strictly later private band than the column, where the inverse vanishes.

The paper states the last point (the clock fixes the private product) without argument.

`ClockEquation.marked_trace` applies this to a reader source: one of the three clock traces of
the marked block vanishes, for every specialization of the low and port variables at which the
top matrix is nonsingular.

`trace_submatrix` is the invariance of the trace under independent reindexings of the rows and
the columns, and `inv_toSquareBlockProp` the inverse of a corner block of a matrix with a zero
off-diagonal block.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K]

section General

variable {ι κι : Type*} [Fintype ι] [DecidableEq ι] [Fintype κι] [DecidableEq κι]

/-- **The trace `tr (M⁻¹ E)` is invariant under reindexing the rows and the columns.** -/
theorem trace_submatrix (M E : Matrix ι ι K) (eR eC : κι ≃ ι) :
    ∑ p, ∑ q, E.submatrix eR eC p q * (M.submatrix eR eC)⁻¹ q p =
      ∑ i, ∑ j, E i j * M⁻¹ j i := by
  rw [Matrix.inv_submatrix_equiv]
  simp only [Matrix.submatrix_apply]
  rw [← Equiv.sum_comp eR (fun i => ∑ j, E i j * M⁻¹ j i)]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact Equiv.sum_comp eC (fun j => E (eR p) j * M⁻¹ j (eR p))

/-- If `M` vanishes from the rows in `p` to the columns outside `p`, the block of `M` on `p`
times the block of `M⁻¹` on `p` is the identity. -/
theorem toSquareBlockProp_mul_inv (M : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (h0 : ∀ i j, p i → ¬ p j → M i j = 0) (hM : IsUnit M.det) :
    M.toSquareBlockProp p * M⁻¹.toSquareBlockProp p = 1 := by
  ext i j
  simp only [Matrix.mul_apply, toSquareBlockProp_def, Matrix.of_apply, Matrix.one_apply]
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv M hM) i.1) j.1
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  rw [← Fintype.sum_subtype_add_sum_subtype p] at h
  have hz : ∑ k : {x // ¬ p x}, M i.1 k.1 * M⁻¹ k.1 j.1 = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [h0 _ _ i.2 k.2, zero_mul]
  rw [hz, add_zero] at h
  rw [h]
  simp only [Subtype.ext_iff]

/-- **The corner block of the inverse.**  If `M` vanishes from the rows in `p` to the columns
outside `p`, the block of `M⁻¹` on `p` is the inverse of the block of `M` on `p`. -/
theorem inv_toSquareBlockProp (M : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (h0 : ∀ i j, p i → ¬ p j → M i j = 0) (hM : IsUnit M.det) :
    (M.toSquareBlockProp p)⁻¹ = M⁻¹.toSquareBlockProp p :=
  Matrix.inv_eq_right_inv (toSquareBlockProp_mul_inv M p h0 hM)

theorem isUnit_det_toSquareBlockProp (M : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (h0 : ∀ i j, p i → ¬ p j → M i j = 0) (hM : IsUnit M.det) :
    IsUnit (M.toSquareBlockProp p).det :=
  Matrix.isUnit_det_of_right_inverse (toSquareBlockProp_mul_inv M p h0 hM)

/-- **The trace on a block.**  If `M` vanishes from `p` to the complement of `p`, and every pair
of indices not both in `p` has a vanishing shifted entry or a vanishing inverse entry, the trace
`tr (M⁻¹ E)` is the trace on the block of `p`. -/
theorem trace_toSquareBlockProp (M E : Matrix ι ι K) (p : ι → Prop) [DecidablePred p]
    (h0 : ∀ i j, p i → ¬ p j → M i j = 0) (hM : IsUnit M.det)
    (hE : ∀ i j, ¬ (p i ∧ p j) → E i j * M⁻¹ j i = 0) :
    ∑ i, ∑ j, E i j * M⁻¹ j i =
      ∑ i, ∑ j, E.toSquareBlockProp p i j * (M.toSquareBlockProp p)⁻¹ j i := by
  rw [inv_toSquareBlockProp M p h0 hM]
  simp only [toSquareBlockProp_def, Matrix.of_apply]
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have hz : ∑ i : {x // ¬ p x}, ∑ j, E i.1 j * M⁻¹ j i.1 = 0 :=
    Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => hE _ _ fun h => i.2 h.1
  rw [hz, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype p]
  have hz' : ∑ j : {x // ¬ p x}, E i.1 j.1 * M⁻¹ j.1 i.1 = 0 :=
    Finset.sum_eq_zero fun j _ => hE _ _ fun h => j.2 h.2
  rw [hz', add_zero]

end General

section Clock

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Algebra ℚ K]

theorem shiftE_zero_of_residue (B g u : ℕ) (lo x : ℕ → K) (lam : Option ℚ) {β γ : ℕ}
    (h : β % g < γ % g) : shiftE B g u lo x lam β γ = 0 := by
  simp [shiftE, h]

/-- A nonzero shifted entry lowers the band by at least `B`. -/
theorem shiftE_zero_of_band (B g u : ℕ) (lo x : ℕ → K) (lam : Option ℚ) {β γ : ℕ} (hg : 0 < g)
    (hB : 1 ≤ B) (h : β / g < γ / g + 1) : shiftE B g u lo x lam β γ = 0 := by
  unfold shiftE
  by_cases h1 : β % g < γ % g
  · simp [h1]
  · have hβ := Nat.div_add_mod β g
    have hγ := Nat.div_add_mod γ g
    have : β < γ + B * g := by
      have hlt : β / g ≤ γ / g := by omega
      have hm : β % g < g := Nat.mod_lt β hg
      have hBg : g ≤ B * g := Nat.le_mul_of_pos_left g hB
      calc β = g * (β / g) + β % g := hβ.symm
        _ < g * (β / g) + g := Nat.add_lt_add_left hm _
        _ ≤ g * (γ / g) + g := Nat.add_le_add_right (Nat.mul_le_mul_left g hlt) g
        _ ≤ γ + g := Nat.add_le_add_right (Nat.mul_div_le γ g) g
        _ ≤ γ + B * g := Nat.add_le_add_left hBg γ
    simp [this]

/-- **The clock trace on the marked block.**  For beta lists with as many marked rows as marked
columns and square private bands below `L`, there is a band-preserving pairing `e` of the rows
with the columns such that, with `M` the specialized top matrix in that pairing and `E` the
specialized shifted matrix, `tr (M⁻¹ E)` is the trace of the marked blocks, and the marked block
has nonzero determinant whenever `M` does. -/
theorem clock_trace_marked {g u L B : ℕ} (hg : 0 < g) (hB : 1 ≤ B) (lo x : ℕ → K)
    (lam : Option ℚ) (ρ κ : ι → ℕ)
    (hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L) (hbdκ : ∀ j, ¬ κ j % g ≤ u → κ j / g < L)
    (hmk : (Finset.univ.filter fun i => ρ i % g ≤ u).card =
      (Finset.univ.filter fun j => κ j % g ≤ u).card)
    (hpr : ∀ a < L, (Finset.univ.filter fun i => ¬ ρ i % g ≤ u ∧ ρ i / g = a).card =
      (Finset.univ.filter fun j => ¬ κ j % g ≤ u ∧ κ j / g = a).card) :
    ∃ e : ι ≃ ι, (∀ i, κ (e i) % g ≤ u ↔ ρ i % g ≤ u) ∧
      (∀ i, ¬ ρ i % g ≤ u → κ (e i) / g = ρ i / g) ∧
      (IsUnit (Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).det →
        IsUnit ((Matrix.of fun i j => topE g u lo x (ρ i) (κ (e j))).toSquareBlockProp
            fun i => ρ i % g ≤ u).det ∧
        ∑ i, ∑ j, shiftE B g u lo x lam (ρ i) (κ j) *
            (Matrix.of fun i j => topE g u lo x (ρ i) (κ j))⁻¹ j i =
          ∑ i, ∑ j, shiftE B g u lo x lam (ρ i.1) (κ (e j.1)) *
            ((Matrix.of fun i j => topE g u lo x (ρ i) (κ (e j))).toSquareBlockProp
              fun i => ρ i % g ≤ u)⁻¹ j i) := by
  classical
  obtain ⟨e, he⟩ : ∃ e : ι ≃ ι, ∀ i, splitBand g u L κ (e i) = splitBand g u L ρ i :=
    ⟨Equiv.ofFiberEquiv (f := splitBand g u L ρ) (g := splitBand g u L κ)
      fun k => Fintype.equivOfCardEq (band_card_eq g u L ρ κ hmk hpr hbdρ hbdκ k),
      fun i => Equiv.ofFiberEquiv_map _ i⟩
  have hmark : ∀ i, κ (e i) % g ≤ u ↔ ρ i % g ≤ u := fun i => by
    rw [← splitBand_eq_last κ (e i) (hbdκ _), ← splitBand_eq_last ρ i (hbdρ _), he]
  have hpriv : ∀ i, ¬ ρ i % g ≤ u → κ (e i) / g = ρ i / g := fun i hi => by
    have hb := hbdρ i hi
    have hlt : ((splitBand g u L ρ i : Fin (L + 1)) : ℕ) < L := by
      have h2 : splitBand g u L ρ i =
          ⟨L - 1 - ρ i / g, Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (Nat.sub_le _ _))⟩ := by
        simp [splitBand, hi]
      rw [h2]; change L - 1 - ρ i / g < L
      generalize ρ i / g = q at hb ⊢; omega
    have h1 := ((splitBand_eq_of_lt ρ i _ hlt (hbdρ i)).mp rfl).2
    have h2 := ((splitBand_eq_of_lt κ (e i) _ hlt (hbdκ _)).mp (he i)).2
    generalize ((splitBand g u L ρ i : Fin (L + 1)) : ℕ) = k at h1 h2 hlt
    generalize ρ i / g = q at hb h1 h2 ⊢
    generalize κ (e i) / g = q' at h2 ⊢
    omega
  refine ⟨e, hmark, hpriv, fun hdet => ?_⟩
  set M := Matrix.of fun i j => topE g u lo x (ρ i) (κ j) with hMdef
  set M' := Matrix.of fun i j => topE g u lo x (ρ i) (κ (e j)) with hM'def
  set E := Matrix.of fun i j => shiftE B g u lo x lam (ρ i) (κ j) with hEdef
  set P : ι → Prop := fun i => ρ i % g ≤ u
  have hMM : M' = M.submatrix id e := by ext i j; rfl
  have hdet' : IsUnit M'.det := by
    rw [hMM, Matrix.det_permute']
    exact (isUnit_iff_ne_zero.mpr (by
      rcases Int.units_eq_one_or (Equiv.Perm.sign e) with h | h <;> simp [h])).mul hdet
  have h0 : ∀ i j, P i → ¬ P j → M' i j = 0 := fun i j hi hj => by
    have := (not_congr (hmark j)).mpr hj
    exact topE_zero_of_residue g u lo x (by simp only [P] at hi; omega)
  have hbt : BlockTriangular M' (splitBand g u L ρ) := fun i j hlt => by
    rw [← he j] at hlt
    exact topE_split_zero g u L hg lo x ρ κ hbdκ hbdρ i (e j) hlt
  have := M'.invertibleOfIsUnitDet hdet'
  have hbti : BlockTriangular M'⁻¹ (splitBand g u L ρ) :=
    Matrix.blockTriangular_inv_of_blockTriangular hbt
  have hband : ∀ i, ¬ P i → (splitBand g u L ρ i : ℕ) = L - 1 - ρ i / g := fun i hi => by
    have hi' : ¬ ρ i % g ≤ u := hi
    unfold splitBand; rw [if_neg hi']
  have hlast : ∀ i, P i → (splitBand g u L ρ i : ℕ) = L := fun i hi => by
    have hi' : ρ i % g ≤ u := hi
    unfold splitBand; rw [if_pos hi']; rfl
  refine ⟨isUnit_det_toSquareBlockProp M' P h0 hdet', ?_⟩
  have hE : ∀ i j, ¬ (P i ∧ P j) →
      E.submatrix (Equiv.refl ι) e i j * M'⁻¹ j i = 0 := fun i j hij => by
    simp only [Matrix.submatrix_apply, Equiv.refl_apply, hEdef, Matrix.of_apply]
    by_cases hi : P i
    · have hj : ¬ P j := fun hj => hij ⟨hi, hj⟩
      have := (not_congr (hmark j)).mpr hj
      rw [shiftE_zero_of_residue B g u lo x lam (by simp only [P] at hi; omega), zero_mul]
    · have hbi := hband i hi
      have hρi := hbdρ i hi
      by_cases hj : P j
      · rw [hbti (show splitBand g u L ρ i < splitBand g u L ρ j by
          rw [Fin.lt_def, hbi, hlast j hj]
          generalize ρ i / g = qi at hρi ⊢
          omega), mul_zero]
      · have hbj := hband j hj
        have hρj := hbdρ j hj
        have hκ := hpriv j hj
        by_cases hc : ρ i / g < κ (e j) / g + 1
        · rw [shiftE_zero_of_band B g u lo x lam hg hB hc, zero_mul]
        · have hq : ρ j / g + 1 ≤ ρ i / g := by rw [← hκ]; omega
          rw [hbti (show splitBand g u L ρ i < splitBand g u L ρ j by
            rw [Fin.lt_def, hbi, hbj]
            generalize ρ i / g = qi at hq hρi ⊢
            generalize ρ j / g = qj at hq hρj ⊢
            omega), mul_zero]
  have hMM' : M.submatrix (Equiv.refl ι) e = M' := by ext i j; rfl
  have key : ∑ i, ∑ j, E i j * M⁻¹ j i =
      ∑ i, ∑ j, (E.submatrix (Equiv.refl ι) e).toSquareBlockProp P i j *
        (M'.toSquareBlockProp P)⁻¹ j i := by
    rw [← trace_submatrix M E (Equiv.refl ι) e, hMM']
    exact trace_toSquareBlockProp M' _ P h0 hdet' hE
  exact key

end Clock


section Reader

open SkewGluing

variable [Algebra ℚ K] {S : Diagram} {χ : Chart} {A B g u m j k L r : ℕ}

/-- **The clock on the marked block of a reader source.**  Under the reader data, a clock
equation makes one of the three clock traces of the marked block vanish: there are the beta lists
of the profile of `S`, a band-preserving pairing `e` of rows with columns and a clock `λ` such
that for every specialization `lo`, `x` with nonsingular top matrix, the marked block is
nonsingular and its trace against the specialized shifted matrix is zero. -/
theorem ClockEquation.marked_trace (hR : ReaderData S χ A B g u m j k L r)
    (hc : ClockEquation S B g r) (lo x : ℕ → K) :
    ∃ (n : ℕ) (P : Profile n) (v : ℤ × ℤ) (ρ κ : Fin (n + 1) → ℕ),
      S = translate v P.cells ∧ (∀ i, P.xi i = ρ i) ∧ (∀ j, P.zeta j = κ j) ∧
      ∃ e : Fin (n + 1) ≃ Fin (n + 1), (∀ i, κ (e i) % g ≤ u ↔ ρ i % g ≤ u) ∧
        (∀ i, ¬ ρ i % g ≤ u → κ (e i) / g = ρ i / g) ∧
        ∃ lam ∈ ({some ((r * g : ℕ) : ℚ), some (-((r * g : ℕ) : ℚ)), none} : Finset (Option ℚ)),
          IsUnit (Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).det →
            IsUnit ((Matrix.of fun i j => topE g u lo x (ρ i) (κ (e j))).toSquareBlockProp
                fun i => ρ i % g ≤ u).det ∧
            ∑ i, ∑ j, shiftE B g u lo x lam (ρ i.1) (κ (e j.1)) *
              ((Matrix.of fun i j => topE g u lo x (ρ i) (κ (e j))).toSquareBlockProp
                fun i => ρ i % g ≤ u)⁻¹ j i = 0 := by
  have hu := hR.width_lt
  have hg : 0 < g := by omega
  have hB : 1 ≤ B := by have := hR.B_two; omega
  obtain ⟨hS, -, -, -, hsing⟩ := hR.heights
  obtain ⟨n, P, v, ρ, κ, hSv, hρ, hκ, lam, hlam, h0⟩ :=
    hc.top_trace hS hg (by omega) u lo x
  have hsp : P.xi 0 = ((L * g + u : ℕ) : ℤ) := by
    have h1 : (span S : ℤ) = P.xi 0 := by rw [hSv, span_translate, Profile.span_cells]
    rw [← h1, hR.span_eq]
  have hρle : ∀ i, ρ i ≤ L * g + u := fun i => by
    have := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h2 : (ρ i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by rw [← hρ i, ← hsp]; exact this
    exact_mod_cast h2
  have hκle : ∀ i, κ i ≤ L * g + u := fun i => by
    have h1 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have h3 := P.xi_sub_zeta i
    have h4 := P.r_pos i
    have h2 : (κ i : ℤ) ≤ ((L * g + u : ℕ) : ℤ) := by
      rw [← hκ i, ← hsp]; omega
    exact_mod_cast h2
  have hbdρ : ∀ i, ¬ ρ i % g ≤ u → ρ i / g < L := fun i h => private_band_lt hu (hρle i) h
  have hbdκ : ∀ i, ¬ κ i % g ≤ u → κ i / g < L := fun i h => private_band_lt hu (hκle i) h
  have hsing' : ∀ b < L, IsSingletonAt (translate v P.cells) ((u + b * g : ℕ) : ℤ) ∧
      IsSingletonAt (translate v P.cells) ((((b + 1) * g - 1 : ℕ)) : ℤ) := fun b hb => by
    rw [← hSv]; exact hsing b (by rw [hR.span_div]; exact hb)
  have hpr := private_count_profile P v g u L hu hsp hsing' ρ κ hρ hκ
  have hmk := marked_card_eq g u L ρ κ hbdρ hbdκ hpr
  obtain ⟨e, hmark, hpriv, htr⟩ := clock_trace_marked (B := B) hg hB lo x lam ρ κ hbdρ hbdκ hmk hpr
  refine ⟨n, P, v, ρ, κ, hSv, hρ, hκ, e, hmark, hpriv, lam, hlam, fun hdet => ?_⟩
  obtain ⟨hu', htr'⟩ := htr hdet
  refine ⟨hu', ?_⟩
  rw [← htr']
  have hd : (Matrix.of fun i j => topE g u lo x (ρ i) (κ j)).det ≠ 0 := hdet.ne_zero
  exact (mul_eq_zero.mp h0).resolve_left hd

end Reader

end SkewRibbonPeriod
