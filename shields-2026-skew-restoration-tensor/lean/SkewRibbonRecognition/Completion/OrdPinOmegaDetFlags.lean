-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinOmegaDetFlags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinOmegaDetFlags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinOmegaDetFlags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.OrdPinOmegaDet
import SkewRibbonRecognition.Completion.OrdPinCofTransport
import SkewRibbonRecognition.Cofaces.Transpose
import SkewRibbonRecognition.Endpoints.BitsBetas
import SkewRibbonRecognition.Cofaces.FlagsDetermine
import SkewRibbonRecognition.Comparison.ActualSupport

/-!
# The proper blocks of a profile and of its antitranspose are dual

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:transpose`: the proper rows and columns
of the rotation of the antitranspose profile partition `{1, …, N-1}` against those of the rotation
of `J`, so Jacobi-Trudi duality gives `ι (det T_Q) = ± det T_R`.

* `pr_bounds`, `exists_rows_iff`, `exists_cols_iff`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison Endpoints

section Flags

variable {n : ℕ}

/-- The proper rows and columns of a profile lie strictly between `0` and the top row. -/
theorem pr_bounds (P : Profile n) (a : Fin n) :
    1 ≤ P.zeta a.castSucc ∧ P.zeta a.castSucc < P.xi 0 ∧ 1 ≤ P.xi a.succ ∧ P.xi a.succ < P.xi 0 := by
  have hz : ∀ b : Fin (n + 1), b ≠ Fin.last n → 1 ≤ P.zeta b := fun b hb => by
    have := P.zeta_strictAnti (lt_of_le_of_ne (Fin.le_last b) hb)
    rw [P.zeta_last] at this; omega
  have h0 : P.xi a.succ < P.xi 0 := P.xi_strictAnti (Fin.succ_pos a)
  have h1 : P.zeta a.castSucc ≤ P.xi a.succ := P.zeta_le_xi_succ a
  have h2 : P.zeta a.succ ≤ P.xi a.succ := by
    have := P.xi_sub_zeta a.succ; have := P.r_pos a.succ; omega
  refine ⟨hz _ (Fin.castSucc_lt_last a).ne, by omega, ?_, h0⟩
  have h3 : P.zeta a.succ ≥ 0 := by
    have := P.zeta_strictAnti.antitone (Fin.le_last a.succ)
    rw [P.zeta_last] at this; omega
  have := P.xi_sub_zeta a.succ; have := P.r_pos a.succ; omega

theorem exists_rows_iff (P : Profile n) {k : ℤ} (h2 : k < P.xi 0) :
    (∃ a : Fin n, P.xi a.succ = k) ↔ ∃ i : Fin (n + 1), P.xi i = k := by
  constructor
  · rintro ⟨a, h⟩; exact ⟨a.succ, h⟩
  · rintro ⟨i, h⟩
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · omega
    · exact ⟨a, h⟩

theorem exists_cols_iff (P : Profile n) {k : ℤ} (h1 : 1 ≤ k) :
    (∃ a : Fin n, P.zeta a.castSucc = k) ↔ ∃ i : Fin (n + 1), P.zeta i = k := by
  constructor
  · rintro ⟨a, h⟩; exact ⟨a.castSucc, h⟩
  · rintro ⟨i, h⟩
    rcases Fin.eq_castSucc_or_eq_last i with ⟨a, rfl⟩ | rfl
    · exact ⟨a, h⟩
    · rw [P.zeta_last] at h; omega

end Flags

/-- **The proper blocks of `rotate J` and of the rotation of `antitranspose J` are dual.** -/
theorem omegaDetDual {J : Diagram} (hJ : IsConnectedSkew J) : OmegaDetDual J := by
  classical
  have hA := isConnectedSkew_antitranspose hJ
  have hRc := isConnectedSkew_rotate hJ
  set N : ℤ := (span J : ℤ) with hN
  have hN1 : 1 ≤ N := span_pos hJ
  set Q := (cellProfile (antitranspose J)).2 with hQ
  set R := (cellProfile (SkewGluing.rotate J)).2 with hR
  have hNQ : Q.xi 0 = N := by
    rw [← span_eq_xi_zero hA, span_antitranspose]
  have hNR : R.xi 0 = N := by
    rw [← span_eq_xi_zero hRc, span_rotate]
  have hNQ' : Q.rotate.xi 0 = N := by
    rw [Profile.xi_rotate, hNQ]
    have : (0 : Fin ((cellProfile (antitranspose J)).1 + 1)).rev = Fin.last _ := Fin.rev_zero _
    rw [this, Q.zeta_last]; ring
  -- membership characterizations for `1 ≤ k ≤ N - 1`
  have mR1 : ∀ k : ℤ, 1 ≤ k → k < N →
      ((∃ a, properRows R a = k) ↔ N - k ∈ betaY J) := by
    intro k h1 h2
    have : (∃ a, properRows R a = k) ↔ k ∈ betaX (SkewGluing.rotate J) := by
      rw [mem_betaX_iff]; exact exists_rows_iff R (by omega)
    rw [this, betaX_rotate hJ]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have e : N - ((span J : ℤ) - y) = y := by omega
      rw [e]; exact hy
    · intro h; exact ⟨N - k, h, by omega⟩
  have mR2 : ∀ k : ℤ, 1 ≤ k → k < N →
      ((∃ a, properCols R a = k) ↔ N - k ∈ betaX J) := by
    intro k h1 h2
    have : (∃ a, properCols R a = k) ↔ k ∈ betaY (SkewGluing.rotate J) := by
      rw [mem_betaY_iff]; exact exists_cols_iff R h1
    rw [this, betaY_rotate hJ]
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      have e : N - ((span J : ℤ) - y) = y := by omega
      rw [e]; exact hy
    · intro h; exact ⟨N - k, h, by omega⟩
  have mQ1 : ∀ k : ℤ, 1 ≤ k → k < N →
      ((∃ a, properRows Q.rotate a = k) ↔ N - k ∉ betaX J) := by
    intro k h1 h2
    have e : (∃ a, properRows Q.rotate a = k) ↔ ∃ a : Fin (cellProfile (antitranspose J)).1, Q.zeta a.castSucc = N - k := by
      constructor
      · rintro ⟨a, h⟩
        refine ⟨a.rev, ?_⟩
        simp only [properRows, Profile.xi_rotate, hNQ, Fin.rev_succ] at h
        omega
      · rintro ⟨a, h⟩
        refine ⟨a.rev, ?_⟩
        simp only [properRows, Profile.xi_rotate, hNQ, Fin.rev_succ, Fin.rev_rev]
        omega
    rw [e, exists_cols_iff Q (by omega), ← mem_betaY_iff,
      betaY_antitranspose_iff hJ (by omega) (by omega)]
  have mQ2 : ∀ k : ℤ, 1 ≤ k → k < N →
      ((∃ a, properCols Q.rotate a = k) ↔ N - k ∉ betaY J) := by
    intro k h1 h2
    have e : (∃ a, properCols Q.rotate a = k) ↔ ∃ a : Fin (cellProfile (antitranspose J)).1, Q.xi a.succ = N - k := by
      constructor
      · rintro ⟨a, h⟩
        refine ⟨a.rev, ?_⟩
        simp only [properCols, Profile.zeta_rotate, hNQ, Fin.rev_castSucc] at h
        omega
      · rintro ⟨a, h⟩
        refine ⟨a.rev, ?_⟩
        simp only [properCols, Profile.zeta_rotate, hNQ, Fin.rev_castSucc, Fin.rev_rev]
        omega
    rw [e, exists_rows_iff Q (by omega), ← mem_betaX_iff,
      betaX_antitranspose_iff hJ (by omega) (by omega)]
  have bQ1 : ∀ i, 1 ≤ properRows Q.rotate i ∧ properRows Q.rotate i < N := fun i => by
    have := pr_bounds Q.rotate i; rw [hNQ'] at this; simp only [properRows]; omega
  have bQ2 : ∀ i, 1 ≤ properCols Q.rotate i ∧ properCols Q.rotate i < N := fun i => by
    have := pr_bounds Q.rotate i; rw [hNQ'] at this; simp only [properCols]; omega
  have bR1 : ∀ i, 1 ≤ properRows R i ∧ properRows R i < N := fun i => by
    have := pr_bounds R i; rw [hNR] at this; simp only [properRows]; omega
  have bR2 : ∀ i, 1 ≤ properCols R i ∧ properCols R i < N := fun i => by
    have := pr_bounds R i; rw [hNR] at this; simp only [properCols]; omega
  have hMc : (((N - 1).toNat : ℕ) : ℤ) = N - 1 := Int.toNat_of_nonneg (by omega)
  obtain ⟨ε, hε, h⟩ := omega_jt_dual (M := (N - 1).toNat)
    (properRows Q.rotate) (properCols Q.rotate) (properRows R) (properCols R)
    (fun i => by have := bQ1 i; omega) (fun i => by have := bQ2 i; omega)
    (fun i => by have := bR1 i; omega) (fun i => by have := bR2 i; omega)
    (properRows_strictAnti _).injective (properCols_strictAnti _).injective
    (properRows_strictAnti _).injective (properCols_strictAnti _).injective
    (fun i j hij => by
      have b1 := bQ1 i
      have b2 := bR2 j
      have a1 := (mQ1 _ b1.1 b1.2).1 ⟨i, rfl⟩
      have a2 := (mR2 (properCols R j) b2.1 b2.2).1 ⟨j, rfl⟩
      rw [← hij] at a2
      exact a1 a2)
    (fun i j hij => by
      have b1 := bQ2 i
      have b2 := bR1 j
      have a1 := (mQ2 _ b1.1 b1.2).1 ⟨i, rfl⟩
      have a2 := (mR1 (properRows R j) b2.1 b2.2).1 ⟨j, rfl⟩
      rw [← hij] at a2
      exact a1 a2)
    (fun v hv1 hv2 => by
      have hv2' : v < N := by omega
      by_cases hm : N - v ∈ betaX J
      · exact Or.inr ((mR2 v hv1 hv2').2 hm)
      · exact Or.inl ((mQ1 v hv1 hv2').2 hm))
    (fun v hv1 hv2 => by
      have hv2' : v < N := by omega
      by_cases hm : N - v ∈ betaY J
      · exact Or.inr ((mR1 v hv1 hv2').2 hm)
      · exact Or.inl ((mQ2 v hv1 hv2').2 hm))
  exact ⟨ε, hε, h⟩

end SkewRibbonRecognition
