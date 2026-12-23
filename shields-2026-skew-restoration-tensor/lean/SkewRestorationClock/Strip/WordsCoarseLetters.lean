/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsCoarseLetters.lean (spanning ribbon head inclusions)
import SkewRestorationClock.Strip.WordsRowSignal

/-!
# Independent coarse letters from a row strip, and the padded inverses of the coarse squares

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`lem:strip`):
"The `c_j`, `j > 0`, are independent by the coframe coordinates on a sufficiently long strip".

For `q ≥ 1` and `s ≥ 1` the ring homomorphism `coarsePhi q s : Λ → Frac Λ` with
`h_k ↦ h_{q k + s} / h_s` is injective (`coarsePhi_injective`): it has a left inverse on the
localization `Λ[1/h_s]`, the homomorphism `h_{q k + s} ↦ h_k`, `h_s ↦ 1`.  The coarse series
is `coarseSeries φ = ∑ φ(h_k) z^k`; for an injective `φ` the proper square of any profile at the
letters `coarseSeries φ` has nonzero determinant
(`det_properSquare_coarse_ne_zero`), so it has a padded
inverse (`exists_coarse_paddedInverse`).

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators PowerSeries Matrix
  MvPolynomial

/-- The index `q k + s` as a positive natural. -/
def coarseIdx (q s : ℕ) (hq : 0 < q) (hs : 0 < s) (k : ℕ+) : ℕ+ := ⟨q * k + s, by positivity⟩

/-- The left-inverse substitution `h_{q k + s} ↦ h_k`, `h_s ↦ 1`, other letters `↦ 0`. -/
noncomputable def coarseBack (q s : ℕ) (hq : 0 < q) (_hs : 0 < s) : ℕ+ → Lambda :=
  fun j => if (j : ℕ) = s then 1 else
    if h : s < j ∧ q ∣ (j - s) then X ⟨(j - s) / q, Nat.div_pos (Nat.le_of_dvd (by omega) h.2) hq⟩
    else 0

theorem coarseBack_idx (q s : ℕ) (hq : 0 < q) (hs : 0 < s) (k : ℕ+) :
    coarseBack q s hq hs (coarseIdx q s hq hs k) = X k := by
  have h1 : ¬ ((q * k + s : ℕ) = s) := by
    have : 0 < q * (k : ℕ) := Nat.mul_pos hq k.pos
    omega
  have h2 : s < q * (k : ℕ) + s ∧ q ∣ (q * (k : ℕ) + s - s) := by
    refine ⟨by have : 0 < q * (k : ℕ) := Nat.mul_pos hq k.pos; omega, ?_⟩
    rw [Nat.add_sub_cancel]; exact dvd_mul_right _ _
  unfold coarseBack coarseIdx
  split_ifs with ha hb
  · exact absurd ha h1
  · congr 1
    apply PNat.eq
    simp [Nat.mul_div_cancel_left _ hq]
  · exact absurd h2 hb

theorem coarseBack_self (q s : ℕ) (hq : 0 < q) (hs : 0 < s) :
    coarseBack q s hq hs ⟨s, hs⟩ = 1 := by
  unfold coarseBack; simp

section Phi

variable (q s : ℕ) (hq : 0 < q) (hs : 0 < s)

/-- The denominator letter `h_s`. -/
noncomputable def coarseT : Lambda := X ⟨s, hs⟩

/-- `Λ → Λ[1/h_s]`, `h_k ↦ h_{q k + s} / h_s`. -/
noncomputable def coarsePhiA : Lambda →+* Localization.Away (coarseT s hs) :=
  MvPolynomial.eval₂Hom ((algebraMap Lambda (Localization.Away (coarseT s hs))).comp
      (algebraMap ℚ Lambda))
    (fun k : ℕ+ =>
      algebraMap Lambda (Localization.Away (coarseT s hs)) (X (coarseIdx q s hq hs k)) *
      IsLocalization.Away.invSelf (coarseT s hs))

/-- The substitution `h_{q k + s} ↦ h_k`, `h_s ↦ 1`. -/
noncomputable def coarseBackHom : Lambda →+* Lambda :=
  MvPolynomial.eval₂Hom (algebraMap ℚ Lambda) (coarseBack q s hq hs)

theorem coarseBackHom_T : coarseBackHom q s hq hs (coarseT s hs) = 1 := by
  unfold coarseBackHom coarseT
  exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (coarseBack_self q s hq hs)

/-- The left inverse on the localization. -/
noncomputable def coarseBackA : Localization.Away (coarseT s hs) →+* Lambda :=
  IsLocalization.Away.lift (coarseT s hs) (g := coarseBackHom q s hq hs)
    (by rw [coarseBackHom_T]; exact isUnit_one)

theorem coarseBackA_invSelf :
    coarseBackA q s hq hs (IsLocalization.Away.invSelf (coarseT s hs)) = 1 := by
  have h1 : coarseBackA q s hq hs (algebraMap Lambda _ (coarseT s hs) *
      IsLocalization.Away.invSelf (coarseT s hs)) = 1 := by
    rw [IsLocalization.Away.mul_invSelf, map_one]
  rw [map_mul] at h1
  have h2 : coarseBackA q s hq hs (algebraMap Lambda (Localization.Away (coarseT s hs))
      (coarseT s hs)) = 1 := by
    unfold coarseBackA
    rw [IsLocalization.Away.lift_eq]
    exact coarseBackHom_T q s hq hs
  rwa [h2, one_mul] at h1

theorem coarseBackA_comp_phiA :
    (coarseBackA q s hq hs).comp (coarsePhiA q s hq hs) = RingHom.id Lambda := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · simp only [RingHom.comp_apply, coarsePhiA, MvPolynomial.eval₂Hom_C, RingHom.id_apply]
    unfold coarseBackA
    rw [IsLocalization.Away.lift_eq]
    unfold coarseBackHom
    rw [show algebraMap ℚ Lambda r = MvPolynomial.C r from rfl, MvPolynomial.eval₂Hom_C]
    rfl
  · simp only [RingHom.comp_apply, coarsePhiA, MvPolynomial.eval₂Hom_X', RingHom.id_apply]
    rw [map_mul, coarseBackA_invSelf, mul_one]
    unfold coarseBackA
    rw [IsLocalization.Away.lift_eq]
    unfold coarseBackHom
    exact (MvPolynomial.eval₂Hom_X' _ _ _).trans (coarseBack_idx q s hq hs k)

theorem coarsePhiA_injective : Function.Injective (coarsePhiA q s hq hs) :=
  Function.LeftInverse.injective (g := coarseBackA q s hq hs) fun x => by
    have := congrArg (fun f => f x) (coarseBackA_comp_phiA q s hq hs)
    simpa using this

theorem coarseT_ne_zero : coarseT s hs ≠ 0 := MvPolynomial.X_ne_zero _

theorem coarse_unit (y : Submonoid.powers (coarseT s hs)) :
    IsUnit (algebraMap Lambda LambdaField y) := by
  obtain ⟨n, hn⟩ := y.2
  rw [isUnit_iff_ne_zero]
  intro h
  have := (IsFractionRing.injective Lambda LambdaField) (h.trans (map_zero _).symm)
  rw [← hn] at this
  exact pow_ne_zero n (coarseT_ne_zero s hs) this

/-- **The coarse letters** `φ : Λ → Frac Λ`, `h_k ↦ h_{q k + s} / h_s`. -/
noncomputable def coarsePhi : Lambda →+* LambdaField :=
  (IsLocalization.lift (M := Submonoid.powers (coarseT s hs))
    (S := Localization.Away (coarseT s hs)) (g := algebraMap Lambda LambdaField)
    (coarse_unit s hs)).comp (coarsePhiA q s hq hs)

theorem coarsePhi_injective : Function.Injective (coarsePhi q s hq hs) := by
  have hle : Submonoid.powers (coarseT s hs) ≤ nonZeroDivisors Lambda :=
    powers_le_nonZeroDivisors_of_noZeroDivisors (coarseT_ne_zero s hs)
  have hinj : Function.Injective (IsLocalization.lift (M := Submonoid.powers (coarseT s hs))
      (S := Localization.Away (coarseT s hs)) (g := algebraMap Lambda LambdaField)
      (coarse_unit s hs)) := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    rw [(IsLocalization.injective (Localization.Away (coarseT s hs)) hle).eq_iff,
      (IsFractionRing.injective Lambda LambdaField).eq_iff]
  exact hinj.comp (coarsePhiA_injective q s hq hs)

theorem coarsePhi_X (k : ℕ+) : coarsePhi q s hq hs (X k) =
    algebraMap Lambda LambdaField (X (coarseIdx q s hq hs k)) /
      algebraMap Lambda LambdaField (coarseT s hs) := by
  unfold coarsePhi coarsePhiA
  simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_mul]
  have h1 : IsLocalization.lift (M := Submonoid.powers (coarseT s hs))
      (S := Localization.Away (coarseT s hs)) (g := algebraMap Lambda LambdaField)
      (coarse_unit s hs) (algebraMap Lambda _ (X (coarseIdx q s hq hs k))) =
      algebraMap Lambda LambdaField (X (coarseIdx q s hq hs k)) := IsLocalization.lift_eq _ _
  rw [h1, div_eq_mul_inv]
  congr 1
  have h2 : algebraMap Lambda LambdaField (coarseT s hs) *
      (IsLocalization.lift (M := Submonoid.powers (coarseT s hs))
        (S := Localization.Away (coarseT s hs)) (g := algebraMap Lambda LambdaField)
        (coarse_unit s hs)) (IsLocalization.Away.invSelf (coarseT s hs)) = 1 := by
    rw [← IsLocalization.lift_eq (M := Submonoid.powers (coarseT s hs))
      (S := Localization.Away (coarseT s hs)) (coarse_unit s hs), ← map_mul,
      IsLocalization.Away.mul_invSelf, map_one]
  exact eq_inv_of_mul_eq_one_right h2

end Phi

/-- The series `∑ φ(h_k) z^k` of coarse letters. -/
noncomputable def coarseSeries (φ : Lambda →+* LambdaField) : LambdaField⟦X⟧ :=
  PowerSeries.mk fun k => φ (hPos k)

theorem coeff_coarseSeries (φ : Lambda →+* LambdaField) (k : ℕ) :
    coeff k (coarseSeries φ) = φ (hPos k) := by
  unfold coarseSeries; rw [coeff_mk]

/-- The entries of `M_{c}` at the selected rows and columns are the images of the
Jacobi--Trudi entries. -/
theorem mulMat_coarse_rowIdx_colIdx {n : ℕ} (P : Profile n) (φ : Lambda →+* LambdaField)
    (i j : Fin (n + 1)) :
    mulMat (Prof.span P) (coarseSeries φ) (Prof.rowIdx P i) (Prof.colIdx P j) =
      φ (hh (P.xi i - P.zeta j)) := by
  have hx := P.xi_pos i
  have hz := P.zeta_nonneg j
  simp only [mulMat_apply, Prof.rowIdx, Prof.colIdx, coarseSeries, coeff_mk]
  by_cases h : P.zeta j ≤ P.xi i
  · simp only [show (P.zeta j).toNat ≤ (P.xi i).toNat by omega, ↓reduceIte]
    unfold hh
    simp only [show ¬ (P.xi i - P.zeta j < 0) by omega, ↓reduceIte]
    congr 2
    omega
  · simp only [show ¬ (P.zeta j).toNat ≤ (P.xi i).toNat by omega, ↓reduceIte]
    rw [hh_of_neg (by omega), map_zero]

/-- **The determinant of the proper square at the coarse letters of an injective `φ`.** -/
theorem det_properSquare_coarse_ne_zero {n : ℕ} (P : Profile n) {φ : Lambda →+* LambdaField}
    (hφ : Function.Injective φ) :
    (squareOf (mulMat (Prof.span P) (coarseSeries φ)) (Prof.properPairing P)).det ≠ 0 := by
  have : (squareOf (mulMat (Prof.span P) (coarseSeries φ)) (Prof.properPairing P)).det =
      φ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
    rw [Prof.properPairing, det_squareOf_selectEquiv, RingHom.map_det]
    congr 1
    ext i j
    simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, jtMatrix,
      Function.comp_apply]
    exact mulMat_coarse_rowIdx_colIdx P φ i.succ j.castSucc
  rw [this]
  intro h
  have := hφ (h.trans (map_zero φ).symm)
  exact det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
    (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
    (fun i => P.zeta_le_xi_succ i) this

/-- **The padded inverse of the coarse square of a profile** at the coarse letters of an injective
`φ`. -/
theorem exists_coarse_paddedInverse {n : ℕ} (P : Profile n) {φ : Lambda →+* LambdaField}
    (hφ : Function.Injective φ) :
    ∃ L : Matrix (Fin (Prof.span P + 1)) (Fin (Prof.span P + 1)) LambdaField,
      IsPaddedInverse (mulMat (Prof.span P) (coarseSeries φ)) L
        (Finset.univ.image (Prof.properCol P)) (Finset.univ.image (Prof.properRow P)) :=
  ⟨_, isPaddedInverse_paddedInv _ _ (det_properSquare_coarse_ne_zero P hφ)⟩

end SkewRestorationClock.Strip
