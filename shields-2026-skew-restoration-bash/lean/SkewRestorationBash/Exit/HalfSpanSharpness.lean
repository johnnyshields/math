/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.HalfSpanModF
import SkewRestorationBash.OrdinaryNoTailsGauge

/-!
# The half-span bound is sharp at `S = 2m + 1`

For `m ≥ 1` the two profiles with rows `(m+1, m)` and `(m, m+1)` and overlap one cell are
distinct connected boards of span `2m + 1` with common whole `h_m h_{m+1} - h_{2m+1}`.  Their
lower coframes are `1 - h_m z^m` and `1 - h_{m+1} z^{m+1}`, equal modulo `z^m` and different at
`z^m` (`a22half:recognition`, the example after the theorem).
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewRibbonPeriod SkewRibbonPeriod.Response MvPolynomial

/-- The profile with rows `(m+1, m)`. -/
def sharpA (m : ℕ) (hm : 1 ≤ m) : Profile 1 where
  r := ![m + 1, m]
  g := ![0]
  r_pos := fun i => by fin_cases i <;> simp <;> omega
  g_lt_castSucc := fun j => by fin_cases j; simp
  g_lt_succ := fun j => by fin_cases j; simp; omega

/-- The profile with rows `(m, m+1)`. -/
def sharpB (m : ℕ) (hm : 1 ≤ m) : Profile 1 where
  r := ![m, m + 1]
  g := ![0]
  r_pos := fun i => by fin_cases i <;> simp <;> omega
  g_lt_castSucc := fun j => by fin_cases j; simp; omega
  g_lt_succ := fun j => by fin_cases j; simp

theorem sharpA_labels (m : ℕ) (hm : 1 ≤ m) :
    (sharpA m hm).xi 0 = 2 * m + 1 ∧ (sharpA m hm).xi 1 = m ∧
      (sharpA m hm).zeta 0 = m ∧ (sharpA m hm).zeta 1 = 0 := by
  simp [Profile.xi, Profile.zeta, sharpA]
  omega

theorem sharpB_labels (m : ℕ) (hm : 1 ≤ m) :
    (sharpB m hm).xi 0 = 2 * m + 1 ∧ (sharpB m hm).xi 1 = m + 1 ∧
      (sharpB m hm).zeta 0 = m + 1 ∧ (sharpB m hm).zeta 1 = 0 := by
  simp [Profile.xi, Profile.zeta, sharpB]
  omega

/-- The two profiles have the same whole. -/
theorem sharp_schur_eq (m : ℕ) (hm : 1 ≤ m) : (sharpA m hm).schur = (sharpB m hm).schur := by
  obtain ⟨a0, a1, a2, a3⟩ := sharpA_labels m hm
  obtain ⟨b0, b1, b2, b3⟩ := sharpB_labels m hm
  unfold Profile.schur
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.of_apply, a0, a1, a2, a3, b0, b1, b2, b3]
  have e1 : (2 * (m : ℤ) + 1 - m) = (m : ℤ) + 1 := by ring
  have e2 : (m : ℤ) - m = 0 := by ring
  have e3 : (m : ℤ) + 1 - (m + 1) = 0 := by ring
  have e4 : (2 * (m : ℤ) + 1 - 0) = 2 * m + 1 := by ring
  simp only [e1, e2, e3, e4, sub_zero, hh_zero, mul_one]
  ring_nf

/-- The two profiles are distinct. -/
theorem sharp_ne (m : ℕ) (hm : 1 ≤ m) : sharpA m hm ≠ sharpB m hm := by
  intro h
  have := congrArg (fun P : Profile 1 => P.r 0) h
  simp [sharpA, sharpB] at this

/-- The lower coframe of a two-row profile with zero overlap shift is a single term. -/
theorem profileForwardCoframe_two_rows (P : Profile 1) (hg : P.g 0 = 0) :
    profileForwardCoframe P = 1 - Polynomial.C (iota (hh (P.r 1 : ℤ))) * Polynomial.X ^ (P.r 1) := by
  have hz0 : P.zeta 0 = P.r 1 := by
    have := P.zeta_castSucc 0
    have h1 : P.zeta (Fin.last 1) = 0 := P.zeta_last
    simp only [Fin.castSucc_zero, Fin.succ_zero_eq_one] at this
    have h2 : (Fin.last 1) = 1 := rfl
    rw [h2] at h1
    rw [this, h1, hg]
    simp
  have hx1 : P.xi 1 = P.r 1 := by
    have := P.xi_sub_zeta 1
    have h1 : P.zeta (Fin.last 1) = 0 := P.zeta_last
    have h2 : (Fin.last 1) = 1 := rfl
    rw [h2] at h1
    rw [h1] at this
    omega
  have hI : wholeProperRowFlags P = fun _ => (P.r 1 : ℤ) := by
    funext i; fin_cases i; simp [wholeProperRowFlags, hx1]
  have hC : wholeProperColFlags P = fun _ => (P.r 1 : ℤ) := by
    funext i; fin_cases i; simp [wholeProperColFlags, hz0]
  have hM : srcMat (wholeProperRowFlags P) (wholeProperColFlags P) = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [srcMat, jtMatrix, hI, hC]
  have hu : ∀ j, srcU (wholeProperRowFlags P) (wholeProperColFlags P) j =
      srcB (wholeProperRowFlags P) j := by
    intro j
    unfold srcU
    rw [hM, inv_one, Matrix.one_mulVec]
  unfold profileForwardCoframe srcR
  simp only [Finset.univ_unique, Finset.sum_singleton, hu]
  simp [srcB, hI, hC]

/-- The coframes agree below `z^m` and differ at `z^m`. -/
theorem sharp_coframe_prefix (m : ℕ) (hm : 1 ≤ m) :
    (∀ t < m, (profileForwardCoframe (sharpA m hm)).coeff t =
      (profileForwardCoframe (sharpB m hm)).coeff t) ∧
    (profileForwardCoframe (sharpA m hm)).coeff m ≠
      (profileForwardCoframe (sharpB m hm)).coeff m := by
  have hA := profileForwardCoframe_two_rows (sharpA m hm) rfl
  have hB := profileForwardCoframe_two_rows (sharpB m hm) rfl
  have hrA : (sharpA m hm).r 1 = m := rfl
  have hrB : (sharpB m hm).r 1 = m + 1 := rfl
  rw [hrA] at hA
  rw [hrB] at hB
  have hne : iota (hh (m : ℤ)) ≠ 0 := by
    have : hh (m : ℤ) = X ⟨m, by omega⟩ := hh_pnat ⟨m, by omega⟩
    rw [this]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr (X_ne_zero _)
  constructor
  · intro t ht
    rw [hA, hB]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simp [show t ≠ m by omega, show t ≠ m + 1 by omega]
  · rw [hA, hB]
    simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    simpa [show m ≠ m + 1 by omega, show m ≠ 0 by omega] using hne

/-- **Sharpness of `a22half:recognition`.**  At `S = 2m + 1` there are two distinct connected
diagrams with the same whole whose lower coframes agree modulo `z^m` but not at `z^m`. -/
theorem half_span_sharpness (m : ℕ) (hm : 1 ≤ m) :
    ∃ A B : Diagram, IsConnectedSkew A ∧ IsConnectedSkew B ∧ span A = 2 * m + 1 ∧
      span B = 2 * m + 1 ∧ cellSchur A = cellSchur B ∧ (¬ ∃ v, A = translate v B) ∧
      (∀ t < m, (cellPhysicalCoframe A).coeff t = (cellPhysicalCoframe B).coeff t) ∧
      (cellPhysicalCoframe A).coeff m ≠ (cellPhysicalCoframe B).coeff m := by
  refine ⟨(sharpA m hm).cells, (sharpB m hm).cells, Profile.isConnectedSkew_cells _,
    Profile.isConnectedSkew_cells _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := Profile.span_cells (sharpA m hm)
    rw [(sharpA_labels m hm).1] at h
    omega
  · have h := Profile.span_cells (sharpB m hm)
    rw [(sharpB_labels m hm).1] at h
    omega
  · rw [cellSchur_cells, cellSchur_cells]
    exact sharp_schur_eq m hm
  · rintro ⟨v, hv⟩
    have h := congrArg cellProfile hv
    rw [cellProfile_translate (Profile.isConnectedSkew_cells _), cellProfile_cells,
      cellProfile_cells] at h
    exact sharp_ne m hm (eq_of_heq (Sigma.mk.inj h).2)
  · intro t ht
    have h1 := (no_tail_intrinsic_coframe_pair (sharpA m hm).cells
      (Profile.isConnectedSkew_cells _)).1
    have h2 := (no_tail_intrinsic_coframe_pair (sharpB m hm).cells
      (Profile.isConnectedSkew_cells _)).1
    rw [cellProfile_cells] at h1 h2
    rw [← h1, ← h2]
    exact (sharp_coframe_prefix m hm).1 t ht
  · have h1 := (no_tail_intrinsic_coframe_pair (sharpA m hm).cells
      (Profile.isConnectedSkew_cells _)).1
    have h2 := (no_tail_intrinsic_coframe_pair (sharpB m hm).cells
      (Profile.isConnectedSkew_cells _)).1
    rw [cellProfile_cells] at h1 h2
    rw [← h1, ← h2]
    exact (sharp_coframe_prefix m hm).2

/-- The two profiles are half-turns of one another. -/
theorem sharpA_rotate (m : ℕ) (hm : 1 ≤ m) : (sharpA m hm).rotate = sharpB m hm := by
  apply Profile.ext
  · funext i
    fin_cases i <;> simp [Profile.rotate, sharpA, sharpB]
  · funext j
    fin_cases j
    simp [Profile.rotate, sharpA, sharpB]

/-- The two sharpness diagrams are half-turns of one another, up to translation. -/
theorem half_span_sharpness_rotate (m : ℕ) (hm : 1 ≤ m) :
    ∃ v, rotate (sharpA m hm).cells = translate v (sharpB m hm).cells := by
  have h := Profile.cells_rotate (sharpA m hm)
  rw [sharpA_rotate] at h
  refine ⟨-(((1 : ℕ) : ℤ), (sharpA m hm).xi 0 + ((1 : ℕ) : ℤ) - 1), ?_⟩
  rw [h, translate_translate, neg_add_cancel, translate_zero]

end SkewRestorationBash
