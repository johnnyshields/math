/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2SigCorner.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.Tied2SigRev

/-!
# The corner of an initial signature depends only on its color

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`): "At a positive component's extreme upper entry `(a, b)` the value is `1 / χ_C` for the whole
`C`".

`extreme_entry_eq`: the extreme entry `L[c_0, r_n]` of a positive block of a padded inverse of `M_H` is
`∂_{h_ℓ} s / s` for the determinant `s` of the block and `ℓ = r_n - c_0` (the cofactor formula
`inv_entry_extreme` and `pderiv_det_jtInc`).  `readSig_corner_eq`: the corner of an initial signature
`ReadSig L a d` whose block is a start of the color `s` (`a ∈ startsColor e s`, `ColorSpan s d`) is
`∂_{h_d} s / s`; so two initial signatures of the same color have equal corners.

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open Matrix HahnSeries PowerSeries SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Words

/-- **The extreme entry of a positive block is `∂_{h_ℓ} s / s`.** -/
theorem extreme_entry_eq {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {C I : Finset (Fin (m + 1))} (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (e : C ≃ I)
    (b : C → ℕ) (hcut : ∀ c c', b c < b c' → ((e c : Fin (m + 1)) : ℕ) < (c' : Fin (m + 1)))
    (k n : ℕ) (φ : Fin (n + 1) ≃ {c : C // b c = k})
    (hr : StrictMono fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
    (hc : StrictMono fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))
    (ℓ : ℕ+) (hℓ : (ℓ : ℤ) = (((e (φ (Fin.last n)).1 : Fin (m + 1)) : ℕ) : ℤ) -
      ((((φ 0).1 : C) : Fin (m + 1)).val : ℤ)) :
    L (φ 0).1 (e (φ (Fin.last n)).1) =
      algebraMap Lambda LambdaField (MvPolynomial.pderiv ℓ
        (jtInc (fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
          (fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))).det) /
      algebraMap Lambda LambdaField (jtInc (fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
          (fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ))).det := by
  set r : Fin (n + 1) → ℤ := fun i => (((e (φ i).1 : Fin (m + 1)) : ℕ) : ℤ) with hrdef
  set c : Fin (n + 1) → ℤ := fun i => ((((φ i).1 : C) : Fin (m + 1)).val : ℤ) with hcdef
  have hmul := fiber_inv_mul hL e b hcut k (n + 1) φ
  have hv := inv_entry_extreme _ _ hmul
  have hS : (Matrix.of fun i j : Fin (n + 1) => mulMat m jtSeries (e (φ i).1) (φ j).1) =
      (jtInc r c).map (algebraMap Lambda LambdaField) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.map_apply, jtInc, mulMat_jt_apply]
    rfl
  rw [hS] at hv
  simp only [Matrix.of_apply] at hv
  rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
    ← RingHom.mapMatrix_apply, ← RingHom.map_det] at hv
  rw [hv, pderiv_det_jtInc r c hr hc ℓ hℓ]
  simp only [map_mul, map_pow, map_neg, map_one]

/-- The block of a start has the opening column `q`. -/
theorem posBlock_openC_eq {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I} {q : ℕ} (c0 : C)
    (hq : ((c0 : Fin (m + 1)) : ℕ) = q)
    (hb1 : ∀ c : C, ((c : Fin (m + 1)) : ℕ) < q → ((e c : Fin (m + 1)) : ℕ) < q)
    (P : PosBlock e (compIdx e c0)) : ((P.openC : Fin (m + 1)) : ℕ) = q := by
  have h1 : ((P.openC : Fin (m + 1)) : ℕ) ≤ q := by
    obtain ⟨i, hi'⟩ := P.φ.surjective ⟨c0, rfl⟩
    have := P.φ.monotone (Fin.zero_le i)
    rw [hi'] at this
    have h2 : ((P.openC : Fin (m + 1)) : ℕ) ≤ ((c0 : Fin (m + 1)) : ℕ) := this
    omega
  by_contra hna
  have h2 : ((P.openC : Fin (m + 1)) : ℕ) < q := by omega
  have := compIdx_lt_of_cut (e := e) hb1 h2 (c₀ := c0) (by omega)
  have h3 : compIdx e P.openC = compIdx e c0 := (P.φ 0).2
  omega

/-- **The corner of an initial signature is `∂_{h_d} s / s` for the color `s` of its block.** -/
theorem readSig_corner_eq {m : ℕ} {C I : Finset (Fin (m + 1))} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) {s : Lambda} (hs : Prime s) {q d : ℕ}
    (hd0 : 0 < d) (hca : IsCut L q) (hq : q ∈ startsColor e s) (hCS : ColorSpan s d) :
    blk L q q (d + 1) 0 (Fin.last d) =
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨d, hd0⟩ : ℕ+) s) /
        algebraMap Lambda LambdaField s := by
  classical
  obtain ⟨c0, ⟨hst, hass⟩, hc0⟩ := (mem_startsColor e s q).mp hq
  obtain ⟨P⟩ := exists_posBlock_of_color he hweak hs hass
  have hb1 := balanced_of_isCut he hweak hL hca
  have hopen := posBlock_openC_eq (e := e) c0 hc0 hb1 P
  have hspan := hCS m C I e he hweak _ P hass
  have hoc : ((P.openC : Fin (m + 1)) : ℕ) ≤ ((P.closeC : Fin (m + 1)) : ℕ) :=
    P.φ.monotone (Fin.zero_le (Fin.last P.n))
  have hwc := hweak P.closeC
  have hclose : ((e P.closeC : Fin (m + 1)) : ℕ) = q + d := by omega
  have hent := extreme_entry_eq hL e (compIdx e) sorted_cut _ P.n P.φ.toEquiv
    (P.rows_strictMono he) P.cols_strictMono ⟨d, hd0⟩ (by
      have := P.span_eq he
      have h2 : ((P.span he : ℕ+) : ℕ) = d := by
        rw [posBlock_span_eq he P]; omega
      simp only [PNat.mk_coe]
      have h3 : (((P.span he : ℕ+) : ℕ) : ℤ) = (d : ℤ) := by exact_mod_cast h2
      rw [← h3, this]
      rfl)
  have hbd : (jtInc (fun i => (((e (P.φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
      (fun i => ((((P.φ i).1 : C) : Fin (m + 1)).val : ℤ))).det = bdet e (compIdx e c0) :=
    P.bdet_eq.symm
  have hcorner : blk L q q (d + 1) 0 (Fin.last d) = L (P.φ 0).1 (e (P.φ (Fin.last P.n)).1) := by
    have h1 : blk L q q (d + 1) 0 (Fin.last d) = ext L q (q + d) := by simp [blk, Fin.last]
    rw [h1]
    have := ext_fin L (P.φ 0).1.1 (e (P.φ (Fin.last P.n)).1).1
    rw [← this]
    congr 1
    · exact hopen.symm
    · exact hclose.symm
  have hent' : L (P.φ 0).1 (e (P.φ (Fin.last P.n)).1) =
      algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨d, hd0⟩ : ℕ+)
        (jtInc (fun i => (((e (P.φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
          (fun i => ((((P.φ i).1 : C) : Fin (m + 1)).val : ℤ))).det) /
      algebraMap Lambda LambdaField (jtInc (fun i => (((e (P.φ i).1 : Fin (m + 1)) : ℕ) : ℤ))
          (fun i => ((((P.φ i).1 : C) : Fin (m + 1)).val : ℤ))).det := hent
  rw [hcorner, hent', hbd]
  have hr := schur_div_pderiv_of_associated (⟨d, hd0⟩ : ℕ+) hass.symm
  calc algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨d, hd0⟩ : ℕ+) (bdet e (compIdx e c0))) /
        algebraMap Lambda LambdaField (bdet e (compIdx e c0))
      = (algebraMap Lambda LambdaField (bdet e (compIdx e c0)) /
          algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨d, hd0⟩ : ℕ+)
            (bdet e (compIdx e c0))))⁻¹ := (inv_div _ _).symm
    _ = (algebraMap Lambda LambdaField s /
          algebraMap Lambda LambdaField (MvPolynomial.pderiv (⟨d, hd0⟩ : ℕ+) s))⁻¹ :=
      congrArg (fun x => x⁻¹) hr
    _ = _ := inv_div _ _

end SkewRestorationClock.Operators
