/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.OneTailOccupancyCount
import SkewRestorationBash.Exit.OccupancyPlacedCount
import SkewRestorationBash.CapCountsBridge
import SkewRestorationBash.Exit.BalancedCapMultiplicity
import SkewRestorationBash.Exit.BalancedOffsetCountsCap

/-!
# Equal cap multiplicities of a prime whose forward occupancy is the same at both ends

Let `π` be a selected connected prime of span `B`, and write `n_σ(j)` for the number of placed
copies of `π` at the offset-`B` corners of grid site `j` of the reading `σ` of the mate
(`occCount`).  The cap multiplicities of `π` in the two actual caps of the mate are `n_false(0)`
and `n_true(0)` (`cap_exponents_eq_placed`, `occCount_zero_eq_placedCount`), and the half-turn
reflects the sequence of sites (`occCount_reflect`): `n_true(0) = n_false(M)`.  So the two cap
multiplicities agree as soon as the forward occupancy count is the same at the two ends of the
grid.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open SkewCoframeRigidity.Coframe (CohField)

/-- A fixed-unit coherent polynomial involves no raw above the width. -/
theorem fixUnit_vars_le {w : ℕ} (K : MvPolynomial (Fin (w + 1)) ℤ) :
    ∀ t ∈ (biasFixUnit w K).vars, (t : ℕ) ≤ w := by
  classical
  induction K using MvPolynomial.induction_on with
  | C a =>
    intro t ht
    simp only [biasFixUnit, MvPolynomial.eval₂Hom_C, MvPolynomial.vars_C] at ht
    exact absurd ht (Finset.notMem_empty _)
  | add p q hp hq =>
    intro t ht
    rw [map_add] at ht
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ ht) with h | h
    · exact hp t h
    · exact hq t h
  | mul_X p i hp =>
    intro t ht
    rw [map_mul] at ht
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ ht) with h | h
    · exact hp t h
    · by_cases hi : 0 < (i : ℕ)
      · have hX : biasFixUnit w (MvPolynomial.X i) =
            (MvPolynomial.X (⟨(i : ℕ), hi⟩ : ℕ+) : MvPolynomial ℕ+ ℤ) := by
          simp only [biasFixUnit, MvPolynomial.eval₂Hom_X', hi, dite_true]
        rw [hX] at h
        have h2 : t ∈ ({(⟨(i : ℕ), hi⟩ : ℕ+)} : Finset ℕ+) := by
          rwa [MvPolynomial.vars_X (R := ℤ) (σ := ℕ+) (n := (⟨(i : ℕ), hi⟩ : ℕ+))] at h
        have h3 : t = (⟨(i : ℕ), hi⟩ : ℕ+) := Finset.mem_singleton.mp h2
        rw [h3]
        exact Nat.lt_succ_iff.mp i.isLt
      · have hX : biasFixUnit w (MvPolynomial.X i) = (1 : MvPolynomial ℕ+ ℤ) := by
          simp only [biasFixUnit, MvPolynomial.eval₂Hom_X', hi, dite_false]
        rw [hX, MvPolynomial.vars_one] at h
        exact absurd h (Finset.notMem_empty _)

/-- The original-raw avatar of a coherent polynomial has generator span at most the width. -/
theorem capRational_polynomialSpan_le {w : ℕ} (K : MvPolynomial (Fin (w + 1)) ℤ) :
    polynomialSpan (capRational K) ≤ w := by
  apply Finset.sup_le
  intro t ht
  exact fixUnit_vars_le K t (MvPolynomial.vars_map (biasFixUnit w K) (Int.castRingHom ℚ) ht)


/-- **Equal cap multiplicities from equal end occupancies.** -/
theorem cap_mult_eq_of_occupancy_ends {N w p M : ℕ} {H : Diagram} (hH : IsConnectedSkew H)
    (hNH : span H = N + 1) (hd₀ : HasPhysicalSquareCutBefore H (w + 1))
    (hd₁ : HasPhysicalSquareCutBefore (rotate H) (w + 1)) (hN : N + 1 = M * p + w) (hM : 2 ≤ M)
    (hwp : w < p) {P : CornerGluing.Diagram} {hP : CornerGluing.IsConnectedSkew P}
    (hEnds : occCount (oneTailOriginalRead H hH hNH false) p (CornerGluing.span P)
        (CornerGluing.cellSchur P hP.1) w M =
      occCount (oneTailOriginalRead H hH hNH false) p (CornerGluing.span P)
        (CornerGluing.cellSchur P hP.1) w 0)
    {rK rL : ℕ} {K' L' : Lambda}
    (hK : capRational ((((OneTailActualCap.ofCut H w hd₀).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rK * K')
    (hK' : ¬ CornerGluing.cellSchur P hP.1 ∣ K')
    (hL : capRational ((((OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard).mapBy
        (positiveRawEmbedding : PhysicalCoframeField →+* CohField)
        (one_tail_raw_before_pole_map w)).toBias.coherentDet) =
      CornerGluing.cellSchur P hP.1 ^ rL * L')
    (hL' : ¬ CornerGluing.cellSchur P hP.1 ∣ L') : rK = rL := by
  classical
  by_cases hBw : CornerGluing.span P ≤ w
  swap
  · -- no prime of span above the width divides a cap determinant
    have hz : ∀ (K : MvPolynomial (Fin (w + 1)) ℤ) (r : ℕ) (K' : Lambda),
        capRational K = CornerGluing.cellSchur P hP.1 ^ r * K' → capRational K ≠ 0 → r = 0 := by
      intro K r K' hKe hK0
      by_contra hr
      have hdvd : CornerGluing.cellSchur P hP.1 ∣ capRational K := by
        rw [hKe]
        exact Dvd.dvd.mul_right (dvd_pow_self _ hr) _
      have h1 := polynomialSpan_le_of_dvd hK0 hdvd
      have h2 := capRational_polynomialSpan_le K
      rw [CornerGluing.polynomialSpan_cellSchur hP] at h1
      omega
    have e1 := hz _ rK K' hK (capRational_ne_zero (cap_fixUnit_ne_zero
      (OneTailActualCap.ofCut H w hd₀).physicalBoard))
    have e2 := hz _ rL L' hL (capRational_ne_zero (cap_fixUnit_ne_zero
      (OneTailActualCap.ofCut (rotate H) w hd₁).physicalBoard))
    omega
  obtain ⟨hrK, hrL⟩ := cap_exponents_eq_placed hH hNH hd₀ hd₁ (P := P) (hP := hP) hBw hK hK' hL hL'
  have hπS : ∀ U' : Diagram, IsConnectedSkew U' →
      SkewGluing.cellSchur U' = CornerGluing.cellSchur P hP.1 → span U' = CornerGluing.span P := by
    intro U' hU' hUπ
    have hPs : SkewGluing.cellSchur P = CornerGluing.cellSchur P hP.1 :=
      SkewRibbonPeriod.skewCellSchur_eq_corner hP.1
    exact span_eq_of_cellSchur_eq hU' hP (hUπ.trans hPs.symm)
  have hocc : ∀ R : NoTailRead N, occCount R p (CornerGluing.span P) (CornerGluing.cellSchur P hP.1) w 0 =
      (placedCount R (CornerGluing.cellSchur P hP.1) (w - CornerGluing.span P) : ℤ) :=
    fun R => occCount_zero_eq_placedCount R p w (CornerGluing.span P) _ hBw hπS
  by_cases hBw' : CornerGluing.span P < w
  · have hB0 : 0 < CornerGluing.span P := by
      have h := span_pos (show SkewGluing.IsConnectedSkew P from hP)
      have hq : CornerGluing.span P = span P := rfl
      omega
    have hrefl := occCount_reflect (oneTailOriginalRead H hH hNH false)
      (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
      (N := N) (w := w) (d := CornerGluing.span P) (p := p) (M := M) rfl hH hNH hN hM hwp hB0 hBw'
      (j := 0) (Nat.zero_le _)
    rw [Nat.sub_zero] at hrefl
    have h1 := hocc (oneTailOriginalRead H hH hNH false)
    have h2 := hocc (oneTailOriginalRead H hH hNH true)
    rw [hrK, hrL]
    have : ((placedCount (oneTailOriginalRead H hH hNH false) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) : ℕ) : ℤ) =
      ((placedCount (oneTailOriginalRead H hH hNH true) (CornerGluing.cellSchur P hP.1)
        (w - CornerGluing.span P) : ℕ) : ℤ) := by
      rw [← h1, ← h2, hrefl, hEnds]
    exact_mod_cast this
  · have hBeq : CornerGluing.span P = w := le_antisymm hBw (not_lt.mp hBw')
    have z : ∀ R : NoTailRead N, placedCount R (CornerGluing.cellSchur P hP.1) 0 = 0 := by
      intro R
      unfold placedCount
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro k hk
      simp only [Finset.mem_range] at hk
      rintro ⟨-, -, h0, -⟩
      omega
    rw [hrK, hrL, hBeq, Nat.sub_self, z, z]

end SkewRestorationBash
