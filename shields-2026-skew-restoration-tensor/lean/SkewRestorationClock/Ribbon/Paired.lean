/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/Paired.lean (paired operator identity)
import SkewRestorationClock.Operators.Chi
import SkewRestorationClock.Operators.Motion
import SkewRestorationClock.Operators.Projection

/-!
# The paired common values

Formalizes `shields-2026-skew-restoration-clock.tex`, «The two readings of the Jacobi--Trudi
determinant» (`sec:clock`, `lem:paired`, first assertion and the first paragraph of the proof).

For a board `(L, C, I)` (a padded inverse of the proper square of `M_H`) put `U = 1 - L H`,
`V = H U`, `U^* = U` of the turned board (`antiT L`), `G = U^* U` and `W = H G`.

* `coeff_W_eq_chi`: `[z^m] (H G) = [z^m] V = χ` (complementary supports: `V` vanishes on the
  proper rows and `U^*` is supported on them together with the terminal row).
* `common_G`: two boards over the same `H` and the same derivations of the letters with the same
  terminal Schur complement `χ` have the same `G` through degree `m` (`∂_{h_k} χ = [z^{m-k}] G`
  for `k > 0`, and `[z^m] H G = χ` for the last coefficient).
* `common_W`: hence the same `W` through degree `m`.

The derivations `∂_{h_k}` of the letters of `K` and the equality of the terminal Schur complements
of two Schur-equal boards (`χ_B = s_B / ∂_{h_m} s_B`) are hypotheses here.

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewRestorationClock.Operators PowerSeries Matrix Finset

variable {K : Type*} [Field K] {m : ℕ} {H : K⟦X⟧}
  {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))}

/-- **`[z^m] (H G) = χ`.**  Complementary supports: `V = H U` vanishes on the proper rows `I` and
the reversed `U^*` is supported on `I` together with the terminal row, where it is `1`. -/
theorem coeff_W_eq_chi (hL : IsPaddedInverse (mulMat m H) L C I) (hlast : Fin.last m ∉ I) :
    coeff m (H * (unitU m (antiT L) H * unitU m L H)) = coeff m (valueV m L H) := by
  have e : H * (unitU m (antiT L) H * unitU m L H) = valueV m L H * unitU m (antiT L) H := by
    unfold valueV; ring
  rw [e, coeff_mul_eq_sum_rev]
  have hw : ∀ i : Fin (m + 1), coeff (i : ℕ) (unitU m (antiT L) H) =
      borderW (mulMat m H) L (Fin.last m) i.rev := by
    intro i
    rw [borderW_eq_unitU_antiT]
    simp [coeffVec]
  have hv : ∀ i : Fin (m + 1), coeff (m - (i : ℕ)) (valueV m L H) =
      coeffVec m (valueV m L H) i.rev := by
    intro i; simp only [coeffVec, Fin.val_rev]; congr 2; omega
  simp only [hw, hv]
  rw [← Equiv.sum_comp Fin.revPerm (fun i => coeffVec m (valueV m L H) i.rev *
    borderW (mulMat m H) L (Fin.last m) i.rev)]
  simp only [Fin.revPerm_apply, Fin.rev_rev]
  rw [Finset.sum_eq_single (Fin.last m)]
  · have h1 := borderW_b (M := mulMat m H) (L := L) (b := Fin.last m) hL.col_eq_zero hlast
    rw [h1, mul_one]
    simp [coeffVec]
  · intro j _ hj
    by_cases hjI : j ∈ I
    · rw [coeff_valueV_of_mem hL hjI, zero_mul]
    · rw [borderW_eq_zero (M := mulMat m H) (L := L) (b := Fin.last m) hL.col_eq_zero hjI hj,
        mul_zero]
  · simp

/-- The paired heat factor `G = U^* U` of a board. -/
noncomputable def gOf (m : ℕ) (H : K⟦X⟧) (L : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : K⟦X⟧ :=
  unitU m (antiT L) H * unitU m L H

/-- **Common `G`** (`lem:paired`).  Two boards over the same `H` with the same terminal Schur
complement have the same `G` through degree `m`, provided the derivations `∂_{h_k}`,
`serD D H = z^k`, `1 ≤ k ≤ m`, exist. -/
theorem common_G {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH) (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k) :
    ∀ j, j ≤ m → coeff j (gOf m H LF) = coeff j (gOf m H LH) := by
  have hlow : ∀ j, j < m → coeff j (gOf m H LF) = coeff j (gOf m H LH) := by
    intro j hj
    obtain ⟨D, hD⟩ := hder (m - j) (by omega) (by omega)
    have h1 := partial_chi_monomial D hF (by omega : m - j ≤ m) hD
    have h2 := partial_chi_monomial D hH (by omega : m - j ≤ m) hD
    rw [show m - (m - j) = j by omega] at h1 h2
    unfold gOf
    rw [← h1, ← h2, hχ]
  intro j hj
  rcases hj.lt_or_eq with hjm | rfl
  · exact hlow j hjm
  · have e1 := coeff_W_eq_chi hF hlastF
    have e2 := coeff_W_eq_chi hH hlastH
    have e3 : coeff j (H * gOf j H LF) = coeff j (H * gOf j H LH) := by
      unfold gOf; rw [e1, e2, hχ]
    rw [mul_comm H, mul_comm H, coeff_mul_eq_sum_rev, coeff_mul_eq_sum_rev, Fin.sum_univ_succ,
      Fin.sum_univ_succ] at e3
    have htail : ∑ i : Fin j, coeff (j - ((i.succ : Fin (j + 1)) : ℕ)) (gOf j H LF) *
        coeff ((i.succ : Fin (j + 1)) : ℕ) H =
        ∑ i : Fin j, coeff (j - ((i.succ : Fin (j + 1)) : ℕ)) (gOf j H LH) *
        coeff ((i.succ : Fin (j + 1)) : ℕ) H := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hlow (j - ((i.succ : Fin (j + 1)) : ℕ)) (by have := i.2; simp only [Fin.val_succ]; omega)]
    rw [htail] at e3
    have e4 := add_right_cancel e3
    simp only [Fin.val_zero, Nat.sub_zero, coeff_zero_eq_constantCoeff_apply] at e4
    exact mul_right_cancel₀ hH0 e4

/-- Inverses of series agreeing through degree `m` agree through degree `m`. -/
theorem coeff_inv_congr {f g : K⟦X⟧} (hf : constantCoeff f ≠ 0) (hg : constantCoeff g ≠ 0)
    (hfg : ∀ j, j ≤ m → coeff j f = coeff j g) : ∀ j, j ≤ m → coeff j f⁻¹ = coeff j g⁻¹ := by
  intro j hj
  have h1 : f * g⁻¹ * 1 = f * g⁻¹ := mul_one _
  have h2 : ∀ k, k < m + 1 → coeff k (f * g⁻¹) = coeff k (g * g⁻¹) :=
    fun k hk => coeff_mul_congr (B := m + 1) (fun i hi => hfg i (by omega)) (fun i _ => rfl) hk
  have h3 : g * g⁻¹ = 1 := PowerSeries.mul_inv_cancel g hg
  have h4 : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel f hf
  have h5 : g⁻¹ = f⁻¹ * (f * g⁻¹) := by rw [← mul_assoc, h4, one_mul]
  have h6 := coeff_mul_congr (B := m + 1) (f := f⁻¹) (f' := f⁻¹) (g := f * g⁻¹) (g' := 1)
    (fun _ _ => rfl) (fun k hk => by rw [h2 k hk, h3]) (n := j) (by omega)
  rw [h5, h6, mul_one]

/-- The logarithmic derivative of a product is the sum of the logarithmic derivatives. -/
theorem logDeriv_mul (D : Derivation ℤ K K) {A B : K⟦X⟧} (hA : constantCoeff A ≠ 0)
    (hB : constantCoeff B ≠ 0) :
    (A * B)⁻¹ * serD D (A * B) = A⁻¹ * serD D A + B⁻¹ * serD D B := by
  have ha : A⁻¹ * A = 1 := PowerSeries.inv_mul_cancel A hA
  have hb : B⁻¹ * B = 1 := PowerSeries.inv_mul_cancel B hB
  have hab : (A * B)⁻¹ = A⁻¹ * B⁻¹ := by
    have hAB : constantCoeff (A * B) ≠ 0 := by simp [hA, hB]
    have := PowerSeries.inv_mul_cancel (A * B) hAB
    calc (A * B)⁻¹ = (A * B)⁻¹ * (A * B * (A⁻¹ * B⁻¹)) := by
          have : A * B * (A⁻¹ * B⁻¹) = 1 := by
            calc A * B * (A⁻¹ * B⁻¹) = (A * A⁻¹) * (B * B⁻¹) := by ring
              _ = 1 := by rw [PowerSeries.mul_inv_cancel A hA, PowerSeries.mul_inv_cancel B hB,
                  one_mul]
          rw [this, mul_one]
      _ = ((A * B)⁻¹ * (A * B)) * (A⁻¹ * B⁻¹) := by ring
      _ = A⁻¹ * B⁻¹ := by rw [this, one_mul]
  rw [hab, serD_mul]
  calc A⁻¹ * B⁻¹ * (serD D A * B + A * serD D B)
      = A⁻¹ * serD D A * (B⁻¹ * B) + B⁻¹ * serD D B * (A⁻¹ * A) := by ring
    _ = A⁻¹ * serD D A + B⁻¹ * serD D B := by rw [ha, hb]; ring

/-- The logarithmic derivative of `G` is determined by `G` through degree `m`. -/
theorem coeff_logDeriv_congr (D : Derivation ℤ K K) {G G' : K⟦X⟧} (hG : constantCoeff G ≠ 0)
    (hG' : constantCoeff G' ≠ 0) (h : ∀ j, j ≤ m → coeff j G = coeff j G') :
    ∀ j, j ≤ m → coeff j (G⁻¹ * serD D G) = coeff j (G'⁻¹ * serD D G') := by
  intro j hj
  exact coeff_mul_congr (B := m + 1) (fun k hk => coeff_inv_congr hG hG' h k (by omega))
    (fun k hk => by simp only [coeff_serD]; rw [h k (by omega)]) (by omega)

theorem coeffVec_X_pow (k : Fin (m + 1)) :
    coeffVec m ((X : K⟦X⟧) ^ (k : ℕ)) = Pi.single k 1 := by
  ext i
  by_cases h : i = k
  · subst h; simp [coeffVec, coeff_X_pow]
  · have : (i : ℕ) ≠ k := fun hh => h (Fin.ext hh)
    simp [coeffVec, coeff_X_pow, this, h]

/-- **Common `P^+ + P^-`** (`lem:paired`).  Two boards over the same `H` with the same terminal
Schur complement have the same sum of the two projections.  The derivations `∂_{h_k}` and the
variations `∂_f` with `f = z^k` (`D h_n = h_{n-k}` for `n < m`) exist by hypothesis. -/
theorem common_P_sum {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k)) :
    projOp m LF H + projOp m (antiT LF) H = projOp m LH H + projOp m (antiT LH) H := by
  have hG := common_G hF hH hlastF hlastH hH0 hχ hder
  -- the turned boards
  have turn : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C → Fin.last m ∉ I →
      IsPaddedInverse (mulMat m H) (antiT L) (I.map Fin.revPerm.toEmbedding)
        (C.map Fin.revPerm.toEmbedding) ∧ 0 ∉ I.map Fin.revPerm.toEmbedding ∧
        Fin.last m ∉ C.map Fin.revPerm.toEmbedding := by
    intro L C I h h0 hl
    refine ⟨?_, ?_, ?_⟩
    · have := h.antiT
      rwa [antiT_mulMat] at this
    · rw [Finset.mem_map_equiv]
      simpa using hl
    · rw [Finset.mem_map_equiv]
      simpa using h0
  have hu : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C → constantCoeff (unitU m L H) ≠ 0 := by
    intro L C I h h0
    rw [constantCoeff_unitU L H (h.row_eq_zero 0 h0)]; exact one_ne_zero
  obtain ⟨hF', hF'0, hF'l⟩ := turn hF h0F hlastF
  obtain ⟨hH', hH'0, hH'l⟩ := turn hH h0H hlastH
  have hGF : constantCoeff (gOf m H LF) ≠ 0 := by
    unfold gOf
    simp [hu hF h0F, hu hF' hF'0]
  have hGH : constantCoeff (gOf m H LH) ≠ 0 := by
    unfold gOf
    simp [hu hH h0H, hu hH' hH'0]
  have key : ∀ k : Fin (m + 1), (projOp m LF H + projOp m (antiT LF) H) *ᵥ Pi.single k 1 =
      (projOp m LH H + projOp m (antiT LH) H) *ᵥ Pi.single k 1 := by
    intro k
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk0 | hk0
    · have hk : k = 0 := Fin.ext hk0
      subst hk
      have e1 : (Pi.single (0 : Fin (m + 1)) (1 : K) : Fin (m + 1) → K) =
          coeffVec m (1 : K⟦X⟧) := by
        rw [← pow_zero (X : K⟦X⟧)]
        exact (coeffVec_X_pow 0).symm
      rw [e1, Matrix.add_mulVec, Matrix.add_mulVec, projOp_mulVec_one hF, projOp_mulVec_one hF',
        projOp_mulVec_one hH, projOp_mulVec_one hH']
    · obtain ⟨D, hD⟩ := hvar k hk0 (by have := k.2; omega)
      have l1 := partial_log_unit D hF hlastF hD
      have l2 := partial_log_unit D hF' hF'l hD
      have l3 := partial_log_unit D hH hlastH hD
      have l4 := partial_log_unit D hH' hH'l hD
      have eF := logDeriv_mul D (hu hF' hF'0) (hu hF h0F)
      have eH := logDeriv_mul D (hu hH' hH'0) (hu hH h0H)
      have cong := coeff_logDeriv_congr (m := m) D hGF hGH hG
      have hv : coeffVec m ((X : K⟦X⟧) ^ (k : ℕ)) = Pi.single k 1 := coeffVec_X_pow k
      have cadd : ∀ f g : K⟦X⟧, coeffVec m (f + g) = coeffVec m f + coeffVec m g := by
        intro f g; ext i; simp [coeffVec]
      have eqv : coeffVec m ((gOf m H LF)⁻¹ * serD D (gOf m H LF)) =
          coeffVec m ((gOf m H LH)⁻¹ * serD D (gOf m H LH)) := by
        ext i; exact cong i (by have := i.2; omega)
      unfold gOf at eqv
      rw [eF, eH, cadd, cadd, l1, l2, l3, l4, hv] at eqv
      rw [Matrix.add_mulVec, Matrix.add_mulVec]
      have := congrArg Neg.neg eqv
      simp only [neg_add_rev, neg_neg] at this
      exact this
  ext i j
  have := congrFun (key j) i
  simpa [Matrix.mulVec_single_one] using this

/-- The paired heat `W = H G` of a board is the same through degree `m` on two boards over the same
`H` with the same terminal Schur complement (`common_W`). -/
theorem common_W {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH) (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k) :
    ∀ j, j ≤ m → coeff j (H * gOf m H LF) = coeff j (H * gOf m H LH) := by
  have hG := common_G hF hH hlastF hlastH hH0 hχ hder
  intro j hj
  exact coeff_mul_congr (B := m + 1) (fun _ _ => rfl) (fun k hk => hG k (by omega)) (by omega)

/-- **Common `K^+ + K^-`** (`lem:paired`): the sum of the two exterior multipliers
`K^σ = P^σ M_{1/W}` is the same on two boards over the same `H` with the same terminal Schur
complement. -/
theorem common_K_sum {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k)) :
    kOp LF (unitU m LF H) (unitU m (antiT LF) H) +
        kOp (antiT LF) (unitU m (antiT LF) H) (unitU m LF H) =
      kOp LH (unitU m LH H) (unitU m (antiT LH) H) +
        kOp (antiT LH) (unitU m (antiT LH) H) (unitU m LH H) := by
  have hP := common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar
  have hW := common_W hF hH hlastF hlastH hH0 hχ hder
  have turn : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C →
      IsPaddedInverse (mulMat m H) (antiT L) (I.map Fin.revPerm.toEmbedding)
        (C.map Fin.revPerm.toEmbedding) := by
    intro L C I h h0
    have := h.antiT
    rwa [antiT_mulMat] at this
  have hu : ∀ {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {C I : Finset (Fin (m + 1))},
      IsPaddedInverse (mulMat m H) L C I → 0 ∉ C → constantCoeff (unitU m L H) ≠ 0 := by
    intro L C I h h0
    rw [constantCoeff_unitU L H (h.row_eq_zero 0 h0)]; exact one_ne_zero
  have hF'0 : 0 ∉ IF.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hlastF
  have hH'0 : 0 ∉ IH.map Fin.revPerm.toEmbedding := by
    rw [Finset.mem_map_equiv]; simpa using hlastH
  have kF := kOp_pair (m := m) LF (antiT LF) hH0 (hu hF h0F) (hu (turn hF h0F) hF'0)
  have kH := kOp_pair (m := m) LH (antiT LH) hH0 (hu hH h0H) (hu (turn hH h0H) hH'0)
  have hWF : constantCoeff (wOf H (unitU m LF H) (unitU m (antiT LF) H)) ≠ 0 :=
    constantCoeff_wOf hH0 (hu hF h0F) (hu (turn hF h0F) hF'0)
  have hWH : constantCoeff (wOf H (unitU m LH H) (unitU m (antiT LH) H)) ≠ 0 :=
    constantCoeff_wOf hH0 (hu hH h0H) (hu (turn hH h0H) hH'0)
  have hWeq : ∀ j, j ≤ m → coeff j (wOf H (unitU m LF H) (unitU m (antiT LF) H)) =
      coeff j (wOf H (unitU m LH H) (unitU m (antiT LH) H)) := by
    intro j hj
    have := hW j hj
    unfold wOf gOf at *
    rw [show unitU m LF H * unitU m (antiT LF) H = unitU m (antiT LF) H * unitU m LF H by ring,
      show unitU m LH H * unitU m (antiT LH) H = unitU m (antiT LH) H * unitU m LH H by ring]
    exact this
  have hinv := mulMat_congr (m := m) (coeff_inv_congr hWF hWH hWeq)
  rw [← kF.1, ← kF.2, ← kH.1, ← kH.2, ← Matrix.add_mul, ← Matrix.add_mul, hinv]
  have := hP
  simp only [projOp] at this
  rw [this]

/-- **The paired traces** (`lem:paired`, last paragraph).  Since `P^+ + P^-` is common, every trace
`tr (M_g (P^+ + P^-))` is: this is the common value of `∂_{z^i} log d^+ d^-`
(`tr (M_{z^i} P_loc) = ∂_{z^i} log d`) on a cut square, and for `g = 1` the sum of the two ranks
(`tr P_loc = rank L_loc`). -/
theorem common_trace_mulMat {LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K}
    {CF IF CH IH : Finset (Fin (m + 1))}
    (hF : IsPaddedInverse (mulMat m H) LF CF IF) (hH : IsPaddedInverse (mulMat m H) LH CH IH)
    (h0F : 0 ∉ CF) (h0H : 0 ∉ CH) (hlastF : Fin.last m ∉ IF) (hlastH : Fin.last m ∉ IH)
    (hH0 : constantCoeff H ≠ 0)
    (hχ : coeff m (valueV m LF H) = coeff m (valueV m LH H))
    (hder : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, serD D H = X ^ k)
    (hvar : ∀ k, 1 ≤ k → k ≤ m → ∃ D : Derivation ℤ K K, IsVariation D m H (X ^ k))
    (g : K⟦X⟧) :
    Matrix.trace (mulMat m g * (projOp m LF H + projOp m (antiT LF) H)) =
      Matrix.trace (mulMat m g * (projOp m LH H + projOp m (antiT LH) H)) := by
  rw [common_P_sum hF hH h0F h0H hlastF hlastH hH0 hχ hder hvar]

/-- The cut at the boundary `i`: all entries across it above the diagonal vanish (the matrix is
lower block triangular there). -/
def CutAt (P : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : ℕ) : Prop :=
  ∀ a b : Fin (m + 1), (a : ℕ) < i → i ≤ (b : ℕ) → P a b = 0

/-- **Cut transfer** (`lem:paired`, "A cut present in both source readings transfers to both mate
readings"; the case `d > m` of the longest-crossing argument).  This is the analytic input: its
proof chooses a longest crossing component of the mate, whose extreme entry is `1/χ_C` by
`eq:border`, and uses the non-cancellation of leading terms of reciprocal monics in the same
largest letter.  Stated for the boards `F` (source) and `H` (mate) over the same `H`. -/
def CutTransfer (HS : K⟦X⟧) (LF LH : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (i : ℕ) : Prop :=
  CutAt (projOp m LF HS) i → CutAt (projOp m (antiT LF) HS) i →
    CutAt (projOp m LH HS) i ∧ CutAt (projOp m (antiT LH) HS) i

end SkewRestorationClock.Ribbon
