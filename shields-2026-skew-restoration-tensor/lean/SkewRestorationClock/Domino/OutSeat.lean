/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Domino/OutSeat.lean (neutral strip)
import SkewRestorationClock.Domino.Identification

/-!
# The output-seat strip signal

Formalizes `shields-2026-skew-restoration-clock.tex`, «Two-copy comparisons and prime pitch»
(`sec:domino`, `lem:period-sum`: "the actual head restores just one seat of one signal"; `P1` is
zero or one according as the restored seat is on the input or on the output).

When the restored seat is on the output side, in the row set `I` at phase `r`, the signal `u` is
supported on the allowed phases `C` and `M_𝓗 u` is a multiple `a e_r` of the seat on `I`.  Then
`u = a · L e_r` (`signal_unique_out`), and the cyclic signal is `û = L e_r` (`cycSigOut`).  It moves
as `∂û = -L M_{∂𝓗} û` exactly as the input-seat signal (`cycSigOut_isCycSignal`).  Modulo `t²` the
finite strip signal is `a û` (`finite_unitU_eq_cycSigOut`).

Sorry-free.
-/

namespace SkewRestorationClock.Domino

open SkewRestorationClock.Operators PowerSeries Matrix Finset

section Unique

variable {R : Type*} [CommRing R] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A signal supported on `C` whose image under `M` is `a e_r` on `I` is `a L e_r`.** -/
theorem signal_unique_out {M L : Matrix n n R} {C I : Finset n} (hL : IsPaddedInverse M L C I)
    {r : n} {a : R} {u : n → R} (hsupp : ∀ i, i ∉ C → u i = 0)
    (hvan : ∀ i ∈ I, (M *ᵥ u) i = a * (Pi.single r 1 : n → R) i) :
    u = a • (L *ᵥ Pi.single r 1) := by
  have h1 := mulVec_eq_of_supp hL hsupp
  have h2 : L *ᵥ (M *ᵥ u - a • Pi.single r 1) = 0 := by
    refine mulVec_eq_zero_of_vanish hL fun i hi => ?_
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hvan i hi, sub_self]
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_eq_zero] at h2
  rw [← h1, h2]

end Unique

variable {K : Type*} [Field K] {p : ℕ}

/-- The output-seat signal `û = L e_r`. -/
noncomputable def cycSigOut (L : Matrix (Fin p) (Fin p) K⟦X⟧) (r : Fin p) : K⟦X⟧ :=
  ofPhases p (L *ᵥ Pi.single r 1)

theorem phaseVec_cycSigOut (L : Matrix (Fin p) (Fin p) K⟦X⟧) (r : Fin p) :
    phaseVec p (cycSigOut L r) = L *ᵥ Pi.single r 1 := by
  funext j
  exact phase_ofPhases _ j

theorem cycSigOut_isCycSignal {L : Matrix (Fin p) (Fin p) K⟦X⟧} {C I : Finset (Fin p)}
    {H : K⟦X⟧} (hL : IsPaddedInverse (phaseMat p H) L C I) (r : Fin p) :
    IsCycSignal L H (cycSigOut L r) := by
  intro D
  have he : (fun i => serDer D ((Pi.single r (1 : K⟦X⟧) : Fin p → K⟦X⟧) i)) = 0 := by
    funext i
    by_cases h : i = r
    · subst h; simp only [Pi.single_eq_same, Pi.zero_apply]; exact serD_one D
    · simp [Pi.single_eq_of_ne h]
  have dM : matD (serDer D) (phaseMat p H) = phaseMat p (serD D H) := matD_phaseMat D H
  have hdL : matD (serDer D) L = -(L * phaseMat p (serD D H) * L) := by
    rw [hL.matD_eq (serDer D), dM]
  have hv := matD_mulVec (serDer D) L (Pi.single r 1)
  rw [he, Matrix.mulVec_zero, add_zero, hdL] at hv
  rw [phaseVec_cycSigOut]
  rw [hv]
  simp only [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **The finite strip signal is `a û` with `û = L e_r` modulo `t²` (output seat).**  A finite
prefix supported on the positions of the allowed phases `C`, whose product with `𝓗` vanishes at the
positions `j p + i`, `i ∈ I`, `j < 2`, except at the seat `(r, 0)`, where it equals `a`. -/
theorem finite_signal_eq_cycSigOut (hp : 0 < p) {H : K⟦X⟧} {L : Matrix (Fin p) (Fin p) K⟦X⟧}
    {C' I : Finset (Fin p)} (hL : IsPaddedInverse (phaseMat p H) L C' I) {r : Fin p}
    (uf : ℕ → K) {a : K}
    (hsupp : ∀ k, k < 2 * p → uf k ≠ 0 → ∃ c ∈ C', (c : ℕ) = k % p)
    (hvan : ∀ i ∈ I, ∀ j, j < 2 → ¬ (j = 0 ∧ i = r) →
      coeff (j * p + i) (H * prefixSeries p uf) = 0)
    (hr : coeff r (H * prefixSeries p uf) = a) :
    ∀ k, k < 2 * p → uf k = a * coeff k (cycSigOut L r) := by
  set U := prefixSeries p uf with hU
  set π := Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧) ^ 2}) with hπ
  have hphase : ∀ i j : ℕ, i < p → coeff j (phase p U i) =
      if j * p + i < 2 * p then uf (j * p + i) else 0 := by
    intro i j hi; rw [coeff_phase, hU, coeff_prefixSeries]
  have hsupp' : ∀ i : Fin p, i ∉ C' → π (phase p U i) = 0 := by
    intro i hi
    have : phase p U i = 0 := by
      ext j
      rw [hphase i j i.2, map_zero]
      split_ifs with h
      · by_contra hne
        obtain ⟨c, hc, hcm⟩ := hsupp _ h hne
        have : (c : ℕ) = i := by
          rw [hcm]; have := i.2; rw [Nat.add_comm, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt this]
        exact hi (Fin.ext this ▸ hc)
      · rfl
    rw [this, map_zero]
  have hvan' : ∀ i ∈ I, (((phaseMat p H).map π) *ᵥ fun i => π (phase p U i)) i =
      π (C a) * (Pi.single r 1 : Fin p → K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧) ^ 2}) i := by
    intro i hi
    have h1 : (((phaseMat p H).map π) *ᵥ fun i => π (phase p U i)) i =
        π ((phaseMat p H *ᵥ phaseVec p U) i) := by
      simp [Matrix.mulVec, dotProduct, map_sum, phaseVec]
    rw [h1]
    have h2 : (phaseMat p H *ᵥ phaseVec p U) i = phase p (H * U) i := by
      rw [← phaseVec_mul]; rfl
    rw [h2]
    by_cases hir : i = r
    · subst hir
      simp only [Pi.single_eq_same, mul_one]
      rw [quotient_eq_iff]
      intro j hj
      rw [coeff_phase, coeff_C]
      interval_cases j
      · simp [hr]
      · simp only [one_ne_zero, ↓reduceIte]
        exact hvan i hi 1 (by omega) (by simp)
    · simp only [Pi.single_eq_of_ne hir, mul_zero]
      rw [← map_zero π, quotient_eq_iff]
      intro j hj
      rw [coeff_phase, hvan i hi j hj (by simp [hir]), map_zero]
  have key := signal_unique_out (hL := isPaddedInverse_map π hL) (r := r) (a := π (C a))
    (u := fun i => π (phase p U i)) hsupp' hvan'
  have hmap : ∀ (A : Matrix (Fin p) (Fin p) K⟦X⟧) (w : Fin p → K⟦X⟧) (i : Fin p),
      π ((A *ᵥ w) i) = (A.map π *ᵥ fun j => π (w j)) i := by
    intro A w i
    simp [Matrix.mulVec, dotProduct, map_sum]
  have he : (fun j => π ((Pi.single r (1 : K⟦X⟧) : Fin p → K⟦X⟧) j)) =
      (Pi.single r 1 : Fin p → K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧) ^ 2}) := by
    funext j
    by_cases h : j = r
    · subst h; simp
    · simp [Pi.single_eq_of_ne h]
  have hcyc : ∀ i : Fin p, π (phase p (cycSigOut L r) i) =
      ((L.map π) *ᵥ (Pi.single r 1 : Fin p → K⟦X⟧ ⧸ Ideal.span {(X : K⟦X⟧) ^ 2})) i := by
    intro i
    have h1 := congrFun (phaseVec_cycSigOut L r) i
    have h2 := congrArg π h1
    simp only [phaseVec] at h2
    rw [h2, hmap, he]
  intro k hk
  set i : Fin p := ⟨k % p, Nat.mod_lt _ hp⟩ with hi
  have hk' : k / p * p + (i : ℕ) = k := by
    simp only [hi]; rw [mul_comm]; exact Nat.div_add_mod k p
  have hj : k / p < 2 := by
    by_contra h; have : 2 * p ≤ k / p * p := Nat.mul_le_mul_right p (by omega); omega
  have h3 := congrFun key i
  simp only [Pi.smul_apply, smul_eq_mul] at h3
  have h4 : π (phase p U i) = π (C a * phase p (cycSigOut L r) i) := by
    rw [h3, map_mul, hcyc]
  rw [quotient_eq_iff] at h4
  have h5 := h4 (k / p) hj
  rw [coeff_C_mul, coeff_phase, coeff_phase, hk', hU, coeff_prefixSeries, if_pos hk] at h5
  exact h5

end SkewRestorationClock.Domino
