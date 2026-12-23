/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonRecognition.Cofaces.OrdinaryMarkSolve
import SkewRibbonRecognition.Cofaces.OrdinaryMarkStarZ
import SkewRibbonRecognition.Cofaces.MarkedCofaceProducts
import SkewRibbonRecognition.Cofaces.MarkChildEquality
import SkewRibbonRecognition.Cofaces.JtCutDet

/-!
# The ordinary retained mark factors

Formalizes the mark-factor split and its cancellation in `ph:coface-data`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Matrix

/-- The signed mark minor is the exact unsigned product of the low proper block, with its
actual sorting sign. The block rank includes all unit components. -/
theorem ordinary_mark_product_lists {N nW : ℕ} (PJ : Profile N) (PW : Profile nW) {v s : ℤ}
    (hX : ∀ y, (∃ i, PW.xi i = y) ↔ y = s ∨ ((∃ i, properRows PJ i = y) ∧ y ≤ v))
    (hY : ∀ y, (∃ j, PW.zeta j = y) ↔ y = 0 ∨ ((∃ j, properCols PJ j = y) ∧ y ≤ v))
    (hs : ∀ i, properRows PJ i ≠ s) :
    ∃ b e : ℕ, N = b + nW ∧
      (∀ i : Fin N, properRows PJ i ≤ v ↔ b ≤ i.val) ∧
      (∀ j : Fin N, properCols PJ j ≤ v ↔ b ≤ j.val) ∧
      keyedAdj PW s 0 = MvPolynomial.C ((-1 : ℚ) ^ e) * cellSchur (lowerCells PJ b) := by
  classical
  obtain ⟨c, rfl, hrow, hcol⟩ := exists_mark_cut PJ PW hX hY hs
  have hnat : ∀ i : Fin (c + nW), c ≤ i.val → ∃ j : Fin nW, Fin.natAdd c j = i :=
    fun i hi => ⟨⟨i.val - c, by omega⟩, Fin.ext (by simp; omega)⟩
  have hcut : ∀ (i : Fin nW) (j : Fin c),
      properRows PJ (Fin.natAdd c i) < properCols PJ (Fin.castAdd nW j) := by
    intro i j
    have h1 := (hrow (Fin.natAdd c i)).mpr (by simp)
    have h2 : ¬ properCols PJ (Fin.castAdd nW j) ≤ v := by
      rw [hcol]; simp
    omega
  have hlowR : ∀ y, ((∃ i, properRows PJ i = y) ∧ y ≤ v) ↔ ∃ i, lowRows PJ i = y := by
    intro y
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      obtain ⟨j, rfl⟩ := hnat i ((hrow i).mp hle)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, (hrow _).mpr (by simp)⟩
  have hlowC : ∀ y, ((∃ j, properCols PJ j = y) ∧ y ≤ v) ↔ ∃ j, lowCols PJ j = y := by
    intro y
    constructor
    · rintro ⟨⟨i, rfl⟩, hle⟩
      obtain ⟨j, rfl⟩ := hnat i ((hcol i).mp hle)
      exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨⟨_, rfl⟩, (hcol _).mpr (by simp)⟩
  obtain ⟨p, hp⟩ := (hX s).mpr (Or.inl rfl)
  have hρ : (fun i : Fin nW => PW.xi (p.succAbove i)) = lowRows PJ := by
    refine strictAnti_eq_of_range (S := Finset.univ.image fun i : Fin nW => PW.xi (p.succAbove i))
      (PW.xi_strictAnti.comp_strictMono (Fin.strictMono_succAbove p)) (lowRows_strictAnti PJ)
      (fun y => by simp) (fun y => ?_)
    rw [← hlowR]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rw [succAbove_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rcases (hX _).mp ⟨x, rfl⟩ with h | h
      · exact absurd (PW.xi_strictAnti.injective (h.trans hp.symm)) hx
      · exact h
    · intro h
      obtain ⟨x, hx⟩ := (hX y).mpr (Or.inr h)
      refine ⟨x, fun hxp => ?_, hx⟩
      obtain ⟨i, hi⟩ := h.1
      rw [hxp, hp] at hx
      exact hs i (hi.trans hx.symm)
  have hκ : (fun j : Fin nW => PW.zeta j.castSucc) = lowCols PJ := by
    refine strictAnti_eq_of_range (S := Finset.univ.image fun j : Fin nW => PW.zeta j.castSucc)
      (PW.zeta_strictAnti.comp_strictMono Fin.strictMono_castSucc) (lowCols_strictAnti PJ)
      (fun y => by simp) (fun y => ?_)
    rw [← hlowC]
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl⟩
      rcases (hY _).mp ⟨x.castSucc, rfl⟩ with h | h
      · exact absurd (PW.zeta_strictAnti.injective (h.trans PW.zeta_last.symm))
          (Fin.castSucc_lt_last x).ne
      · exact h
    · intro h
      obtain ⟨x, hx⟩ := (hY y).mpr (Or.inr h)
      have hxl : x ≠ Fin.last nW := by
        rintro rfl
        obtain ⟨j, hj⟩ := h.1
        have := properCols_pos PJ j
        rw [PW.zeta_last] at hx
        omega
      obtain ⟨x', rfl⟩ := Fin.exists_castSucc_eq.mpr hxl
      exact ⟨x', hx⟩
  have hD : (jtF (lowRows PJ) (lowCols PJ)).det ≠ 0 :=
    det_jtF_ne_zero (lowRows_strictAnti PJ) (lowCols_strictAnti PJ)
      fun _ => properCols_le_rows PJ _
  have hA0 : algebraMap Lambda (FractionRing Lambda) (keyedAdj PW s 0) =
      adjugate (jtF PW.xi PW.zeta) (Fin.last nW) p :=
    algebraMap_keyedAdj PW p (Fin.last nW) hp PW.zeta_last
  have hlastE : adjugate (jtF PW.xi PW.zeta) (Fin.last nW) p =
      (-1) ^ (p.val + nW) * (jtF (lowRows PJ) (lowCols PJ)).det := by
    rw [adjugate_jtF_entry, Fin.val_last]
    have : (fun j : Fin nW => PW.zeta ((Fin.last nW).succAbove j)) = lowCols PJ := by
      rw [← hκ]; funext j; simp [Fin.succAbove_last]
    rw [this, hρ]
  have hlt (i j : Fin nW) (hij : i < j) : Fin.natAdd c i < Fin.natAdd c j := by
    have e := Fin.lt_def.mp hij
    exact Fin.lt_def.mpr (by simp; omega)
  have hdet : (jtF (lowRows PJ) (lowCols PJ)).det =
      algebraMap Lambda (FractionRing Lambda) (cellSchur (lowerCells PJ c)) := by
    rw [lowerCells_eq, ← det_lowerBlock_eq_cellSchurG
      (fun i j hij => properRows_strictAnti _ (hlt i j hij))
      (fun i j hij => properCols_strictAnti _ (hlt i j hij))
      (fun j => properCols_pos _ _) (fun j => properCols_le_rows _ _)]
    exact det_jtF _ _
  refine ⟨c, p.val + nW, rfl, hrow, hcol, ?_⟩
  apply IsFractionRing.injective Lambda (FractionRing Lambda)
  rw [hA0, hlastE, hdet, map_mul]
  congr 1
  have hC : ∀ q : ℚ, algebraMap Lambda (FractionRing Lambda) (MvPolynomial.C q) =
      (q : FractionRing Lambda) := fun q =>
    eq_ratCast ((algebraMap Lambda (FractionRing Lambda)).comp (algebraMap ℚ Lambda)) q
  rw [hC]
  push_cast
  rfl

/-- The complete retained denominator factors at the mark threshold; the high interval
contains exactly the private rows and columns before the low marked corner. -/
theorem ordinary_retained_den_factor {m c d : ℕ} (P : Profile (c + (d + m)))
    (hcut : IsCut (properRows P) (properCols P) (c + d)) :
    cellSchur (lowerCells P c) =
      cellSchur (betaCellsG (fun i : Fin d => properRows P (Fin.natAdd c (Fin.castAdd m i)))
        (fun j : Fin d => properCols P (Fin.natAdd c (Fin.castAdd m j)))) *
        cellSchur (lowerCells P (c + d)) := by
  let X : Fin (d + m) → ℤ := fun i => properRows P (Fin.natAdd c i)
  let Y : Fin (d + m) → ℤ := fun j => properCols P (Fin.natAdd c j)
  let X₁ : Fin d → ℤ := fun i => X (Fin.castAdd m i)
  let Y₁ : Fin d → ℤ := fun j => Y (Fin.castAdd m j)
  let X₂ : Fin m → ℤ := fun i => X (Fin.natAdd d i)
  let Y₂ : Fin m → ℤ := fun j => Y (Fin.natAdd d j)
  have hcut' : ∀ (i : Fin m) (j : Fin d), X₂ i < Y₁ j := by
    intro i j
    apply hcut
    · simp
    · simp
  have hlt (i j : Fin (d + m)) (hij : i < j) : Fin.natAdd c i < Fin.natAdd c j := by
    have e := Fin.lt_def.mp hij
    exact Fin.lt_def.mpr (by simp; omega)
  have hlt₁ (i j : Fin d) (hij : i < j) : (Fin.castAdd m i) < Fin.castAdd m j := hij
  have hlt₂ (i j : Fin m) (hij : i < j) : (Fin.natAdd d i) < Fin.natAdd d j := by
    have e := Fin.lt_def.mp hij
    exact Fin.lt_def.mpr (by simp; omega)
  have eq0 := det_lowerBlock_eq_cellSchurG (ξC := X) (ζC := Y)
    (fun i j hij => properRows_strictAnti _ (hlt i j hij))
    (fun i j hij => properCols_strictAnti _ (hlt i j hij))
    (fun j => properCols_pos _ _) (fun j => properCols_le_rows _ _)
  have eq1 := det_lowerBlock_eq_cellSchurG (ξC := X₁) (ζC := Y₁)
    (fun i j hij => properRows_strictAnti _ (hlt _ _ (hlt₁ i j hij)))
    (fun i j hij => properCols_strictAnti _ (hlt _ _ (hlt₁ i j hij)))
    (fun j => properCols_pos _ _) (fun j => properCols_le_rows _ _)
  have eq2 := det_lowerBlock_eq_cellSchurG (ξC := X₂) (ζC := Y₂)
    (fun i j hij => properRows_strictAnti _ (hlt _ _ (hlt₂ i j hij)))
    (fun i j hij => properCols_strictAnti _ (hlt _ _ (hlt₂ i j hij)))
    (fun j => properCols_pos _ _) (fun j => properCols_le_rows _ _)
  have hb2 : betaCellsG X₂ Y₂ = lowerCells P (c + d) := by
    ext ⟨x, y⟩
    simp only [betaCellsG, lowerCells, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
    constructor
    · rintro ⟨i, y, ⟨hy₁, hy₂⟩, rfl, rfl⟩
      refine ⟨Fin.natAdd c (Fin.natAdd d i), by simp, y, ⟨?_, ?_⟩, ?_, rfl⟩
      · change Y₂ i + (((Fin.natAdd c (Fin.natAdd d i)).val : ℤ) - ↑(c + d)) ≤ y
        simp only [Fin.val_natAdd, Nat.cast_add]; linarith
      · change y < X₂ i + (((Fin.natAdd c (Fin.natAdd d i)).val : ℤ) - ↑(c + d))
        simp only [Fin.val_natAdd, Nat.cast_add]; linarith
      · simp only [Fin.val_natAdd, Nat.cast_add]; ring
    · rintro ⟨i, hci, y, ⟨hy₁, hy₂⟩, rfl, rfl⟩
      let j : Fin m := ⟨i.val - (c + d), by have := i.isLt; omega⟩
      have hj : Fin.natAdd c (Fin.natAdd d j) = i := Fin.ext (by simp [j]; omega)
      have hj' : (j.val : ℤ) = i.val - (c + d : ℕ) := Nat.cast_sub hci
      refine ⟨j, y, ⟨?_, ?_⟩, hj', rfl⟩
      · change properCols P (Fin.natAdd c (Fin.natAdd d j)) + (j.val : ℤ) ≤ y
        rwa [hj, hj']
      · change y < properRows P (Fin.natAdd c (Fin.natAdd d j)) + (j.val : ℤ)
        rwa [hj, hj']
  rw [lowerCells_eq, ← eq0, ← eq1, ← hb2, ← eq2]
  apply IsFractionRing.injective Lambda (FractionRing Lambda)
  rw [map_mul, ← det_jtF, ← det_jtF, ← det_jtF]
  simp only [← jtK_hΛ_eq_jtF]
  exact det_jtG_cut hΛ (fun m hm => hΛ_of_neg hm) hcut'

/-- Cancel both actual marked blocks from a signed full-product equality. Equality of the
remaining ranks retains the unit blocks. -/
theorem ordinary_cancel_marked_products {A B A₀ B₀ A₁ B₁ : Diagram}
    (hA : IsSkew A) (hB : IsSkew B) (hA₀ : IsSkew A₀) (hB₀ : IsSkew B₀)
    (ha : cellSchur A = cellSchur A₁ * cellSchur A₀)
    (hb : cellSchur B = cellSchur B₁ * cellSchur B₀)
    {c : ℚ} (h : cellSchur A * cellSchur B₀ = MvPolynomial.C c * (cellSchur A₀ * cellSchur B)) :
    cellSchur A₁ = cellSchur B₁ ∧ c = 1 := by
  have hc := cellSchur_mul_eq_of_scaling hA₀ hB₀ hA hB h
  refine ⟨?_, hc⟩
  rw [hc, MvPolynomial.C_1, one_mul, ha, hb] at h
  apply mul_right_cancel₀ (mul_ne_zero (Plan.MarkFacts.cellSchur_ne_zero hA₀)
    (Plan.MarkFacts.cellSchur_ne_zero hB₀))
  calc
    cellSchur A₁ * (cellSchur A₀ * cellSchur B₀) = (cellSchur A₁ * cellSchur A₀) * cellSchur B₀ := by ring
    _ = cellSchur A₀ * (cellSchur B₁ * cellSchur B₀) := h
    _ = cellSchur B₁ * (cellSchur A₀ * cellSchur B₀) := by ring

end SkewRibbonRecognition
