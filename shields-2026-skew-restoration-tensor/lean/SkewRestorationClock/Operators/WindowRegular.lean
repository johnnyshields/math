/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/WindowRegular.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Operators.TiedFirst
import SkewRestorationClock.Operators.GaugeRegular
import SkewRestorationClock.Operators.WindowProfile
import SkewRestorationClock.Operators.SourceResidue

/-!
# A window block with corner zero is regular at the pole of the top letter

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:span-head`): "The exterior gauges are regular and invertible" and the other
reading of the mate at the pole of a spanning head.

A padded inverse `L` of `M_𝓗` on a window `[0, w]` has the inverse of a selected square over `Λ` as
its nonzero entries.  The top letter `h_w` occurs in at most one entry of the square, in row `w` and
column `0`; expanding the determinant along column `0` shows that it is free of `h_w` as soon as the
cofactor of that entry vanishes.  That cofactor is the corner entry `L 0 w` times the determinant,
so a block with corner `0` has a determinant free of `h_w` and every entry is a power series at the
pole of `h_w` (`paddedInv_regular_of_corner_zero`).  This covers a block whose selection omits
column `0` (`paddedInv_regular_window`) and a block with several components, none of span `w`.

`window_sel_of_full`: a window block that is `fullPaddedInverse P` has the window selection of `P`.

`iota_inv_of_chi`: the inverse of a series with a simple zero.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock.Ribbon PowerSeries Matrix HahnSeries MvPolynomial

/-- **A window block with corner `0` is regular at the pole of the top letter.** -/
theorem paddedInv_regular_of_corner_zero {w : ℕ} (hw : 0 < w)
    (ι : LambdaField →+* LaurentSeries KK) (c : KK)
    (hι : ∀ p : Lambda, ι (algebraMap Lambda LambdaField p) = expandHom ⟨w, hw⟩ c p)
    {L : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField} {C I : Finset (Fin (w + 1))}
    (hL : IsPaddedInverse (mulMat w jtSeries) L C I) (hz : L 0 (Fin.last w) = 0)
    (c' i : Fin (w + 1)) : Regular (ι (L c' i)) := by
  classical
  have hcard : Fintype.card C = Fintype.card I := by
    simpa using Ribbon.padded_card_eq hL
  let e : C ≃ I := Fintype.equivOfCardEq hcard
  have hdet := det_square_ne_zero hL e
  have hLe : L = paddedInv (mulMat w jtSeries) e := hL.eq_paddedInv _ e hdet
  let A : Matrix C C Lambda := Matrix.of fun c₁ c₂ =>
    hh (((e c₁ : Fin (w + 1)) : ℕ) - (c₂ : Fin (w + 1)) : ℤ)
  have hA : squareOf (mulMat w jtSeries) e = A.map (algebraMap Lambda LambdaField) := by
    ext c₁ c₂
    simp only [squareOf, Matrix.of_apply, Matrix.map_apply, A]
    exact mulMat_jtSeries_apply _ _
  have hAdet : A.det ≠ 0 := by
    intro h0'
    apply hdet
    rw [hA]
    have := RingHom.map_det (algebraMap Lambda LambdaField) A
    rw [RingHom.mapMatrix_apply] at this
    rw [← this, h0', map_zero]
  have hfree : (⟨w, hw⟩ : ℕ+) ∉ A.det.vars := by
    by_cases h0 : (0 : Fin (w + 1)) ∈ C
    · set S : Subalgebra ℚ Lambda := MvPolynomial.supported ℚ {k : ℕ+ | k ≠ ⟨w, hw⟩} with hS
      set z : C := ⟨0, h0⟩ with hzdef
      have hfreeCol : ∀ k l : C, l ≠ z → A k l ∈ S := by
        intro k l hl
        refine hh_mem_supported _ _ ?_
        have h1 : 1 ≤ ((l : Fin (w + 1)) : ℕ) := by
          rcases Nat.eq_zero_or_pos ((l : Fin (w + 1)) : ℕ) with h | h
          · exact absurd (Subtype.ext (Fin.ext h)) hl
          · exact h
        have h2 : ((e k : Fin (w + 1)) : ℕ) ≤ w := Nat.lt_succ_iff.mp (e k : Fin (w + 1)).2
        simp only [PNat.mk_coe]
        omega
      have hadj : ∀ j, A.adjugate z j ∈ S := fun j => adjugate_col_mem S A z hfreeCol j
      refine (mem_supp_ne_iff ⟨w, hw⟩ A.det).mp ?_
      rw [Matrix.det_eq_sum_mul_adjugate_col A z]
      refine Subalgebra.sum_mem _ fun r _ => ?_
      by_cases hr : ((e r : Fin (w + 1)) : ℕ) = w
      · have hl : Fin.last w ∈ I := by
          have h' : (e r : Fin (w + 1)) = Fin.last w := Fin.ext (by simpa using hr)
          rw [← h']; exact (e r).2
        have hre : r = e.symm ⟨Fin.last w, hl⟩ := by
          apply e.injective
          rw [Equiv.apply_symm_apply]
          exact Subtype.ext (Fin.ext (by simpa using hr))
        have h1 : (A.map (algebraMap Lambda LambdaField))⁻¹ z r = 0 := by
          have := hz
          rw [hLe] at this
          unfold paddedInv at this
          simp only [Matrix.of_apply] at this
          rw [dif_pos h0, dif_pos hl, hA] at this
          rw [hre]
          exact this
        rw [inv_map_entry, div_eq_zero_iff] at h1
        have h2 : A.adjugate z r = 0 := by
          rcases h1 with h1 | h1
          · exact (map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp h1
          · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective Lambda LambdaField)).mp h1)
              hAdet
        rw [h2, mul_zero]
        exact S.zero_mem
      · refine Subalgebra.mul_mem _ ?_ (hadj r)
        show hh (((e r : Fin (w + 1)) : ℕ) - ((z : Fin (w + 1)) : ℕ) : ℤ) ∈ S
        refine hh_mem_supported _ _ ?_
        have h2 : ((e r : Fin (w + 1)) : ℕ) ≤ w := Nat.lt_succ_iff.mp (e r : Fin (w + 1)).2
        simp only [PNat.mk_coe, hzdef]
        omega
    · have hfreeAll : ∀ c₁ c₂, (⟨w, hw⟩ : ℕ+) ∉ (A c₁ c₂).vars := by
        intro c₁ c₂
        refine notMem_vars_of_mem_supported (hh_mem_supported _ _ ?_)
        have h1 : 1 ≤ ((c₂ : Fin (w + 1)) : ℕ) := by
          rcases Nat.eq_zero_or_pos ((c₂ : Fin (w + 1)) : ℕ) with h | h
          · exact absurd (by have : (c₂ : Fin (w + 1)) = 0 := Fin.ext h; rw [← this]; exact c₂.2) h0
          · exact h
        have h2 : ((e c₁ : Fin (w + 1)) : ℕ) ≤ w := Nat.lt_succ_iff.mp (e c₁ : Fin (w + 1)).2
        simp only [A, PNat.mk_coe]
        omega
      exact det_vars_free _ A hfreeAll
  rw [hLe]
  unfold paddedInv
  simp only [Matrix.of_apply]
  by_cases hc : c' ∈ C
  · by_cases hi : i ∈ I
    · rw [dif_pos hc, dif_pos hi, hA]
      obtain ⟨φ, hφ⟩ := inverse_entry_regular (F := LambdaField) ι ⟨w, hw⟩ c hι A hAdet hfree
        ⟨c', hc⟩ (e.symm ⟨i, hi⟩)
      exact ⟨φ, hφ.symm⟩
    · rw [dif_pos hc, dif_neg hi, map_zero]; exact zero_mem _
  · rw [dif_neg hc, map_zero]; exact zero_mem _

/-- **A window block that is `fullPaddedInverse P` has the window selection of `P`.** -/
theorem window_sel_of_full {m a w n : ℕ} (P : Profile n) (hs : Prof.span P = w)
    (hw : a + (w + 1) ≤ m + 1)
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {C I : Finset (Fin (m + 1))}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (c1 : IsCut L a)
    (c2 : IsCut L (a + (w + 1))) (hhead : blk L a a (w + 1) = hs ▸ Prof.fullPaddedInverse P) :
    (Finset.univ.filter fun j => winEmb a w hw j ∈ C) = insert 0 (Prof.selC P w) ∧
      (Finset.univ.filter fun j => winEmb a w hw j ∈ I) =
        insert (Fin.last w) (Prof.selI P w) := by
  subst hs
  have h1 := isPaddedInverse_blk hL hw c1 c2
  rw [hhead] at h1
  obtain ⟨e1, e2⟩ := padded_sel_unique h1 (Prof.isPaddedInverse_fullPaddedInverse P)
  exact ⟨by rw [e1, Prof.selC_self], by rw [e2, Prof.selI_self]⟩

/-- The inverse of a series that is `T` times the constant `1` is `T⁻¹`. -/
theorem iota_inv_of_chi {x : LambdaField} (ι : LambdaField →+* LaurentSeries KK)
    (hx : ι x = HahnSeries.single (1 : ℤ) (1 : KK) * ofPowerSeries ℤ KK (1 : PowerSeries KK)) :
    ι x⁻¹ = HahnSeries.single (-1 : ℤ) (1 : KK) *
      ofPowerSeries ℤ KK (PowerSeries.C (1 : KK)) := by
  have h1 : ofPowerSeries ℤ KK (1 : PowerSeries KK) = 1 := map_one _
  have h2 : (HahnSeries.single (1 : ℤ) (1 : KK))⁻¹ = HahnSeries.single (-1 : ℤ) (1 : KK) := by
    symm
    apply eq_inv_of_mul_eq_one_left
    rw [HahnSeries.single_mul_single]
    simp
  rw [map_inv₀, hx, h1, mul_one, h2]
  simp

end SkewRestorationClock.Operators
