-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/Currents.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/Currents.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/Currents.lean (dependency closure of the cell admission)
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.PNat.Interval
import SkewGluing.SchurFunction
import SkewRibbonRecognition.Comparison.DetDerivation
import SkewRibbonRecognition.Comparison.JacobiCurrent

/-!
# The raised current of a profile

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, subsection "A complete raised current",
`ph:jacobi-current`).

For a profile `P` with beta lists `ξ`, `ζ` the full Jacobi--Trudi matrix is `A = (h_{ξ_i - ζ_j})`
and the raised matrix is `K_Q = (h_{Q + ξ_i - ζ_j})`.  The raised trace is
`T_Q = tr (adj A * K_Q)` and the global scalar is `𝒢_Q = (adj A * K_Q * adj A)_{ζ = 0, ξ = S}`.
The derivation `∂_{h_S}` moves exactly the corner entry of `A`, so `jacobi_current_profile` is
`ph:jacobi-current` in the form `𝒢_Q = κ T_Q - e ∂T_Q + e · tr (adj A * ∂K_Q)`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open SkewGluing MvPolynomial Matrix

variable {n : ℕ}

/-- The raised Jacobi--Trudi matrix `K_Q = (h_{Q + ξ_i - ζ_j})`; `Q = 0` is the Jacobi--Trudi
matrix `A` of the profile. -/
noncomputable def jtMatrix (P : Profile n) (Q : ℤ) : Matrix (Fin (n + 1)) (Fin (n + 1)) Lambda :=
  Matrix.of fun i j => hh (Q + P.xi i - P.zeta j)

theorem det_jtMatrix_zero (P : Profile n) : (jtMatrix P 0).det = P.schur := by
  unfold jtMatrix Profile.schur
  simp only [zero_add]

/-- The raised trace `T_Q(A) = tr (adj A * K_Q)`. -/
noncomputable def raisedTrace (P : Profile n) (Q : ℤ) : Lambda :=
  trace (adjugate (jtMatrix P 0) * jtMatrix P Q)

/-- The global scalar `𝒢_Q = (adj A * K_Q * adj A)` at the column of `ζ = 0` and the row of
`ξ = S`. -/
noncomputable def globalScalar (P : Profile n) (Q : ℤ) : Lambda :=
  (adjugate (jtMatrix P 0) * jtMatrix P Q * adjugate (jtMatrix P 0)) (Fin.last n) 0

/-- The coordinate derivation `∂_{h_k}`. -/
noncomputable def dh (k : ℕ+) : Derivation ℚ Lambda Lambda := MvPolynomial.pderiv k

theorem dh_hh (k : ℕ+) (m : ℤ) : dh k (hh m) = if m = (k : ℤ) then 1 else 0 := by
  unfold hh
  by_cases hm : m < 0
  · simp [hm, show m ≠ (k : ℤ) by have := k.pos; omega]
  · simp only [hm, ite_false]
    by_cases h0 : m.toNat = 0
    · have : m = 0 := by omega
      simp [hPos, this, dh, show (0 : ℤ) ≠ (k : ℤ) by have := k.pos; omega]
    · obtain ⟨k', hk'⟩ : ∃ k' : ℕ+, (k' : ℤ) = m :=
        ⟨Nat.toPNat' m.toNat, by
          have := Nat.toPNat'_coe m.toNat
          have hp := Nat.pos_of_ne_zero h0
          simp only [hp, ite_true] at this
          have h3 : (((Nat.toPNat' m.toNat : ℕ+) : ℕ) : ℤ) = ((m.toNat : ℕ) : ℤ) := by
            exact_mod_cast this
          omega⟩
      have e1 : hPos m.toNat = hh m := by
        rw [← hk', hh_pnat, ← hPos_pnat]
        simp
      rw [e1, ← hk', hh_pnat, dh, MvPolynomial.pderiv_X, Pi.single_apply]
      have hkk : k' = k ↔ (k' : ℤ) = (k : ℤ) := by
        constructor
        · intro h; rw [h]
        · intro h; apply PNat.eq; exact_mod_cast h
      by_cases h : (k' : ℤ) = (k : ℤ)
      · simp [hkk.mpr h]
      · have hne : k' ≠ k := fun h' => h (hkk.mp h')
        simp [h, hne]

/-- The index `S = ξ_0` of the corner variable `h_S`. -/
def cornerIdx (P : Profile n) : ℕ+ := ⟨(P.xi 0).toNat, by have := P.xi_pos 0; omega⟩

theorem cornerIdx_coe (P : Profile n) : ((cornerIdx P : ℕ+) : ℤ) = P.xi 0 := by
  have := P.xi_pos 0
  simp only [cornerIdx, PNat.mk_coe]
  omega

/-- The corner of the Jacobi--Trudi matrix is the only entry equal to `h_S`, `S = ξ_0`. -/
theorem jtMatrix_map_dh (P : Profile n) :
    (jtMatrix P 0).map (dh (cornerIdx P))
      = single 0 (Fin.last n) 1 := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, jtMatrix, of_apply, dh_hh, single_apply, zero_add]
  have hxi : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
  have hz : 0 ≤ P.zeta j := by
    rw [← P.zeta_last]; exact P.zeta_strictAnti.antitone (Fin.le_last j)
  rw [cornerIdx_coe]
  by_cases h : P.xi i - P.zeta j = P.xi 0
  · have hi : P.xi i = P.xi 0 := by omega
    have hj : P.zeta j = 0 := by omega
    have hi' : i = 0 := P.xi_strictAnti.injective hi
    have hj' : j = Fin.last n := P.zeta_strictAnti.injective (hj.trans P.zeta_last.symm)
    simp [hi', hj', P.zeta_last]
  · have : ¬ (0 = i ∧ Fin.last n = j) := by
      rintro ⟨rfl, rfl⟩
      exact h (by rw [P.zeta_last]; ring)
    simp [h, this]

/-- `ph:jacobi-current`: with `S = ξ_0`, `κ = ∂_{h_S} e`, `e = det A`, `T = T_Q` and
`K = K_Q`, the global scalar is `κ T - e ∂_{h_S} T + e tr (adj A * ∂_{h_S} K_Q)`. -/
theorem jacobi_current_profile (P : Profile n) (Q : ℤ) :
    globalScalar P Q
      = dh (cornerIdx P) P.schur * raisedTrace P Q - P.schur * dh (cornerIdx P) (raisedTrace P Q)
        + P.schur * trace (adjugate (jtMatrix P 0) * (jtMatrix P Q).map (dh (cornerIdx P))) := by
  have h := jacobi_current (dh (cornerIdx P)) (jtMatrix P 0) (jtMatrix P Q) 0 (Fin.last n)
    (jtMatrix_map_dh P)
  rw [det_jtMatrix_zero] at h
  exact h

theorem cof_eq_adjugate {S : Type*} [CommRing S] {m : Type*} [DecidableEq m] [Fintype m]
    (A : Matrix m m S) (i j : m) : cof A i j = adjugate A j i := by
  rw [cof_eq_updateRow, Matrix.adjugate_apply]

/-- Jacobi's formula for a derivation: `D (det A) = tr (adj A * D A)`. -/
theorem derivation_det_eq_trace {R S m : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [DecidableEq m] [Fintype m] (D : Derivation R S S) (A : Matrix m m S) :
    D A.det = trace (adjugate A * A.map D) := by
  rw [derivation_det]
  simp only [trace, diag_apply, mul_apply, Matrix.map_apply, cof_eq_adjugate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Moving `h_S` in the raised matrix at `Q = S - w` is moving `h_w` in `A`. -/
theorem jtMatrix_map_dh_raised (P : Profile n) (w : ℕ+) (Q : ℤ)
    (hQ : Q = P.xi 0 - (w : ℤ)) :
    (jtMatrix P Q).map (dh (cornerIdx P)) = (jtMatrix P 0).map (dh w) := by
  refine Matrix.ext fun i j => ?_
  simp only [Matrix.map_apply, jtMatrix, of_apply, dh_hh, cornerIdx_coe, zero_add]
  have : (Q + P.xi i - P.zeta j = P.xi 0) ↔ (P.xi i - P.zeta j = (w : ℤ)) := by omega
  simp only [this]

/-- `ph:jacobi-current`, positive width: at `Q = S - w` with `w > 0`,
`𝒢_Q = κ T_Q - e ∂_{h_S} T_Q + e ∂_{h_w} e`. -/
theorem jacobi_current_pos (P : Profile n) (w : ℕ+) (Q : ℤ) (hQ : Q = P.xi 0 - (w : ℤ)) :
    globalScalar P Q
      = dh (cornerIdx P) P.schur * raisedTrace P Q
        - P.schur * dh (cornerIdx P) (raisedTrace P Q) + P.schur * dh w P.schur := by
  rw [jacobi_current_profile, jtMatrix_map_dh_raised P w Q hQ, ← det_jtMatrix_zero,
    derivation_det_eq_trace (dh w) (jtMatrix P 0)]

theorem trace_adjugate_mul_eq_sum {S m : Type*} [CommRing S] [DecidableEq m] [Fintype m]
    (A M : Matrix m m S) : trace (adjugate A * M) = ∑ i, ∑ j, M i j * cof A i j := by
  simp only [trace, diag_apply, mul_apply, cof_eq_adjugate]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Expansion along every row: the entries times their cofactors total `rank * det`. -/
theorem sum_entry_mul_cof {S m : Type*} [CommRing S] [DecidableEq m] [Fintype m]
    (A : Matrix m m S) : ∑ i, ∑ j, A i j * cof A i j = (Fintype.card m : S) * A.det := by
  have h : ∀ i, ∑ j, A i j * cof A i j = A.det := fun i => by
    have := congrFun (congrFun (Matrix.mul_adjugate A) i) i
    simp only [mul_apply, Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at this
    simpa [cof_eq_adjugate] using this
  simp [h]

/-- The entry `h_m` splits into its unit part and its positive-index part, for `m ≤ σ`. -/
theorem hh_split (σ : ℕ+) (m : ℤ) (hm : m ≤ (σ : ℤ)) :
    hh m = (if m = 0 then 1 else 0) +
      ∑ d ∈ Finset.Icc (1 : ℕ+) σ, if m = (d : ℤ) then (X d : Lambda) else 0 := by
  by_cases h0 : m < 0
  · rw [hh_of_neg h0, ite_eq_right_iff.mpr (by intro h; omega)]
    rw [Finset.sum_eq_zero]; · simp
    intro d _; rw [ite_eq_right_iff.mpr (by intro h; have := d.pos; omega)]
  · by_cases hz : m = 0
    · subst hz
      rw [hh_zero, Finset.sum_eq_zero]; · simp
      intro d _; rw [ite_eq_right_iff.mpr (by intro h; have := d.pos; omega)]
    · obtain ⟨k, hk⟩ : ∃ k : ℕ+, (k : ℤ) = m :=
        ⟨Nat.toPNat' m.toNat, by
          have := Nat.toPNat'_coe m.toNat
          have hp : 0 < m.toNat := by omega
          simp only [hp, ite_true] at this
          have h3 : (((Nat.toPNat' m.toNat : ℕ+) : ℕ) : ℤ) = ((m.toNat : ℕ) : ℤ) := by
            exact_mod_cast this
          omega⟩
      subst hk
      rw [hh_pnat, ite_eq_right_iff.mpr (fun h => absurd h hz), zero_add, Finset.sum_eq_single k]
      · simp
      · intro d _ hd
        rw [ite_eq_right_iff]
        intro h
        exact absurd (PNat.eq (by exact_mod_cast h.symm)) hd
      · intro hk
        exfalso
        apply hk
        rw [Finset.mem_Icc]
        refine ⟨show (1 : ℕ+) ≤ k from one_le, ?_⟩
        rw [← PNat.coe_le_coe]
        exact_mod_cast hm

/-- `ph:jacobi-current`, width zero: the entire unit-cofactor sum
`tr (adj A * ∂_{h_S} K_S) = rank · e - ∑_{d > 0} h_d ∂_{h_d} e`, by the homogeneous Euler
identity. -/
theorem unit_cofactor_sum (P : Profile n) :
    trace (adjugate (jtMatrix P 0) * (jtMatrix P (P.xi 0)).map (dh (cornerIdx P)))
      = ((n + 1 : ℕ) : Lambda) * P.schur
        - ∑ d ∈ Finset.Icc (1 : ℕ+) (cornerIdx P), (X d : Lambda) * dh d P.schur := by
  set A := jtMatrix P 0 with hAdef
  have hS := cornerIdx_coe P
  have hle : ∀ i j, P.xi i - P.zeta j ≤ (cornerIdx P : ℤ) := fun i j => by
    have hxi : P.xi i ≤ P.xi 0 := P.xi_strictAnti.antitone (Fin.zero_le i)
    have hz : 0 ≤ P.zeta j := by
      rw [← P.zeta_last]; exact P.zeta_strictAnti.antitone (Fin.le_last j)
    omega
  have hEuler := sum_entry_mul_cof A
  have hexp : ∀ d : ℕ+, dh d P.schur = ∑ i, ∑ j, (if P.xi i - P.zeta j = (d : ℤ) then (1 : Lambda)
      else 0) * cof A i j := by
    intro d
    rw [← det_jtMatrix_zero, derivation_det]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [hAdef, jtMatrix, of_apply, dh_hh, zero_add]
  rw [trace_adjugate_mul_eq_sum]
  simp only [Matrix.map_apply, jtMatrix, of_apply, dh_hh, hS]
  have hsplit : ∀ i j, A i j * cof A i j
      = (if P.xi i - P.zeta j = 0 then 1 else 0) * cof A i j
        + ∑ d ∈ Finset.Icc (1 : ℕ+) (cornerIdx P),
            (if P.xi i - P.zeta j = (d : ℤ) then (X d : Lambda) else 0) * cof A i j := by
    intro i j
    rw [← Finset.sum_mul, ← add_mul, ← hh_split (cornerIdx P) _ (hle i j)]
    simp [hAdef, jtMatrix]
  simp only [hsplit, Finset.sum_add_distrib] at hEuler
  simp only [Fintype.card_fin] at hEuler
  have hD : ∑ d ∈ Finset.Icc (1 : ℕ+) (cornerIdx P), (X d : Lambda) * dh d P.schur
      = ∑ i, ∑ j, ∑ d ∈ Finset.Icc (1 : ℕ+) (cornerIdx P),
          (if P.xi i - P.zeta j = (d : ℤ) then (X d : Lambda) else 0) * cof A i j := by
    simp only [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun d _ => ?_
    split_ifs <;> simp
  have e0 : ∀ i j, (if P.xi 0 + P.xi i - P.zeta j = P.xi 0 then (1 : Lambda) else 0)
      = if P.xi i - P.zeta j = 0 then 1 else 0 := fun i j => by
    simp only [show (P.xi 0 + P.xi i - P.zeta j = P.xi 0) ↔ (P.xi i - P.zeta j = 0) by omega]
  simp only [e0]
  rw [hD, ← det_jtMatrix_zero, ← hAdef]
  rw [← hEuler]
  ring

end SkewRibbonRecognition.Comparison
