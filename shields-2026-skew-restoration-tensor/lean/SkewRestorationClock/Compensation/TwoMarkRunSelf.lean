/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkRunSelf.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.TwoMarkRunFrames
import SkewRestorationClock.Compensation.Comp2PairChartRun
import SkewRestorationClock.Compensation.Comp2PairRunLemmas
import SkewRestorationClock.Compensation.Comp2SumProfiles
import SkewRestorationClock.Compensation.Comp2PairStop
import SkewRestorationClock.Grid.FreeActionSourceDev
import SkewRestorationClock.Operators.HeadsSplitInternal
import SkewRestorationClock.Operators.HeadsSelfConst
import SkewRestorationClock.Operators.HeadsSelfUnit
import SkewRestorationClock.Operators.HeadsMotionActual

/-!
# Two-mark `HeadSplit` and `eq:real-self` without `SourceMateIni`

Formalizes `shields-2026-skew-restoration-clock.tex`, «The nonspanning reference on a free pair»
and «Transport of the last column» (`eq:real-self`), using the mate's own nonspanning neutral
projection `A = projOpOf L_A H U_H` and its turn `B = A^* = projOpOf (antiT L_A) H U_H'` as the
reference of `HeadSplit` — without taking `A` from a board head `s₀` and without `P_0^F = P_0^H`.

Main results:

* `twoMark_headSplit`: builds a `HeadSplit` over `bW m LH` with reference `A` (for any `A`
  satisfying `InitialCap Ip A` and `InitialCap Im (adj (gram w W) A)`) and actual mate blocks
  on any reflection-closed set `J` carrying mate cuts, using only `hsum_of_profiles'` (`PairedSumAt`
  of source and mate) and `source_headDev_zero` on the source — no `SourceMateIni` (`P_0^F = P_0^H`,
  `gram F = gram H`) and no source cuts at internal heads.
* `local_projOpOf_low_derivative`: differentiates a local projection `P = projOpOf L₀ H U` with
  `L₀` a padded inverse of `mulMat w H` and any gauge `U` whose log derivative agrees with `-G u`
  through degree `w` (e.g. `U_H` or `U_H'` of the mate board): gives the low derivative modulo
  `0 • E_0` required by `self_identity`.
* `twoMark_selfAll_of_neutral`: proves `eq:self` (for every driver `u ∈ R`, including `u = 1`) for
  any unreturned doubly free pair (`lamP = lamM = 0`) of `twoMark_headSplit` when `A = projOpOf L_A
  jtSeries U_H` for a padded inverse `L_A` of `mulMat w jtSeries`.
* `twoMark_real_self`: deduces the exact self identity `eq:real-self` (`X_l U_u + V_u X_l +
  2 X_l M_u X_l = 0`) for every `u ∈ R`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Grid SkewRestorationClock.Cell SkewGluing

section LocalMotion

variable {w : ℕ}

/-- **Derivative of a local projection `projOpOf L₀ H U` with a general gauge `U`** whose log
derivative agrees with `-(G *ᵥ coeffVec w u)` through degree `w`.  When `U` is the mate board's
`unitU m L H` and `G` is the mate's initial block `Ip`, this gives the exact low self derivative
required by `self_identity` for `A = projOpOf L₀ H U` (with `c = 0`), without `P_0^F = P_0^H`. -/
theorem local_projOpOf_low_derivative {m : ℕ} (hwm : w < m)
    {D : DerL} {u : LambdaField⟦X⟧}
    (hD : IsVariation D m jtSeries u)
    {L₀ : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C₀ I₀ : Finset (Fin (w + 1))} (hL₀ : IsPaddedInverse (mulMat w jtSeries) L₀ C₀ I₀)
    {U : LambdaField⟦X⟧} (hU : constantCoeff U ≠ 0)
    (G : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hlog : ∀ n ≤ w, coeff n (serD D U) = coeff n (U * (-act G u))) :
    matD D (projOpOf L₀ jtSeries U) =
      projOpOf L₀ jtSeries U * mulMat w u * (1 - projOpOf L₀ jtSeries U) +
        (mulMat w (act G u) * projOpOf L₀ jtSeries U -
          projOpOf L₀ jtSeries U * mulMat w (act G u)) := by
  set P := projOpOf L₀ jtSeries U with hPdef
  set A := mulMat w U⁻¹ with hA
  set B := mulMat w (jtSeries * U) with hB
  set g := act G u with hg
  have hP : P = A * L₀ * B := rfl
  have hq : ∀ n ≤ w, coeff n (U⁻¹ * serD D U) = coeff n (-g) := by
    intro n hn
    have h1 := coeff_mul_congr_right (a := U⁻¹) (b := serD D U) (b' := U * (-g)) hlog hn
    rw [h1, ← mul_assoc, PowerSeries.inv_mul_cancel U hU, one_mul]
  have hDA : matD D A = mulMat w g * A := by
    rw [hA, matD_mulMat]
    have hinv : ∀ n ≤ w, coeff n (serD D U⁻¹) = coeff n (g * U⁻¹) := by
      intro n hn
      rw [serD_inv D hU, show U⁻¹ * U⁻¹ * serD D U = U⁻¹ * (U⁻¹ * serD D U) by ring]
      have h1 := coeff_mul_congr_right (a := U⁻¹) (b := U⁻¹ * serD D U) (b' := -g) hq hn
      rw [map_neg, h1, ← map_neg, show -(U⁻¹ * -g) = g * U⁻¹ by ring]
    rw [mulMat_congr hinv, ← mulMat_mul]
  have hDM : matD D (mulMat w jtSeries) = mulMat w (jtSeries * u) := by
    rw [matD_mulMat]
    exact mulMat_congr fun n hn => hD n (by omega)
  have hDL : matD D L₀ = -(L₀ * (B * mulMat w u * A) * L₀) := by
    have hBAu : B * mulMat w u * A = mulMat w (jtSeries * u) := by
      rw [hB, hA, ← mulMat_mul, ← mulMat_mul]
      congr 1
      rw [show jtSeries * U * u * U⁻¹ = jtSeries * (U * U⁻¹) * u by ring,
        PowerSeries.mul_inv_cancel U hU, mul_one]
    rw [hL₀.matD_eq D, hDM, hBAu]
  have hDB : matD D B = B * (mulMat w u - mulMat w g) := by
    rw [hB, matD_mulMat]
    have hc : ∀ n ≤ w, coeff n (serD D (jtSeries * U)) = coeff n (jtSeries * U * (u - g)) := by
      intro n hn
      rw [serD_mul, map_add]
      have c1 : coeff n (serD D jtSeries * U) = coeff n ((jtSeries * u) * U) :=
        coeff_mul_congr (B := w + 1) (fun k hk => hD k (by omega)) (fun _ _ => rfl) (by omega)
      have c2 : coeff n (jtSeries * serD D U) = coeff n (jtSeries * (U * (-g))) :=
        coeff_mul_congr_right hlog hn
      rw [c1, c2, ← map_add]
      congr 1; ring
    rw [mulMat_congr hc, mulMat_mul, mulMat_sub]
  have t1 : (mulMat w g * A) * L₀ * B = mulMat w g * P := by
    rw [hP]; simp only [Matrix.mul_assoc]
  have t2 : A * (-(L₀ * (B * mulMat w u * A) * L₀)) * B = -(P * mulMat w u * P) := by
    rw [hP]; simp only [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have t3 : (A * L₀) * (B * (mulMat w u - mulMat w g)) = P * mulMat w u - P * mulMat w g := by
    rw [hP]; simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hP, matD_mul D (A * L₀) B, matD_mul D A L₀, hDA, hDL, hDB, Matrix.add_mul, t1, t2, t3,
    Matrix.mul_sub, Matrix.mul_one, ← hP]
  abel

end LocalMotion

section TwoMarkSplit

/-- **The two-mark `HeadSplit` of a mate board**, without `SourceMateIni` (`P_0^F = P_0^H`) or
source cuts at internal heads.  Given any reference `A` satisfying `InitialCap Ip A` and
`InitialCap Im (adj (gram w W) A)` against the mate's initial blocks `Ip, Im`, `hsum_of_profiles'`
and `source_headDev_zero` on the chart source `PF` give the paired-sum identity `A + A^* + μ_i E_0`
at every index `i` of a reflection-closed set `J` carrying mate cuts. -/
theorem twoMark_headSplit {r : ℕ} {PF PH : Profile (r + 1)} {χ : Chart} {p w M : ℕ}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) (hch : χ.IsChartOf PF.cells)
    (hS : PF.schur = PH.schur) (hspan : Prof.span PH = Prof.span PF)
    (hmM : Prof.span PF = M * p + w) (hp : 1 ≤ p) (hM : 1 ≤ M)
    (hwid : χ.ω.width = w) (hspD : span χ.D = M)
    (J : ℕ → Prop) (hJ : ∀ i, 1 ≤ i → i < M → J i → J (M - i))
    (hcutH : ∀ i, 1 ≤ i → i < M → J i →
      IsCut (castBoard PH hspan) (i * p) ∧ IsCut (castBoard PH hspan) (i * p + (w + 1)) ∧
      IsCut (antiT (castBoard PH hspan)) (i * p) ∧
      IsCut (antiT (castBoard PH hspan)) (i * p + (w + 1)))
    (A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hAp : InitialCap (pB (Prof.span PF) (castBoard PH hspan) 0 w) A)
    (hAm : InitialCap (pB (Prof.span PF) (antiT (castBoard PH hspan)) 0 w)
      (adj (gram w (bW (Prof.span PF) (castBoard PH hspan))) A)) :
    ∃ S : HeadSplit w (bW (Prof.span PF) (castBoard PH hspan)) M,
      S.A = A ∧
        (∀ i, 1 ≤ i → i < M → J i →
          S.Bp i = pB (Prof.span PF) (castBoard PH hspan) (i * p) w ∧
          S.Bm i = pB (Prof.span PF) (antiT (castBoard PH hspan)) (i * p) w) ∧
        S.X 0 = 0 ∧ S.X M = 0 ∧
        (∀ i, i ≤ M → S.X (M - i) =
          -adj (gram w (bW (Prof.span PF) (castBoard PH hspan))) (S.X i)) := by
  classical
  set m := Prof.span PF
  set LH := castBoard PH hspan
  obtain ⟨CH, IH, -, hH, h0H, hlH, -, -⟩ := castBoardPair PH hspan
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (bW m LH) ≠ 0 := by
    rw [bW, map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  have hGu := isUnit_det_gram (w := w) hW
  have hsym := gram_symm (w := w) (bW m LH)
  have hw0 : 0 < m := by
    have : 1 ≤ M * p := Nat.mul_pos hM hp
    omega
  set P : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun i => pB m LH (i * p) w
  set T : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField := fun i => pB m (antiT LH) (i * p) w
  set Bp' : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
    fun i => if 1 ≤ i ∧ i < M ∧ J i then P i else A
  set Bm' : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField :=
    fun i => if 1 ≤ i ∧ i < M ∧ J i then T i else adj (gram w (bW m LH)) A
  have hstarJ : ∀ i, 1 ≤ i → i < M → J i → P (M - i) = adj (gram w (bW m LH)) (T i) := by
    intro i hi1 hi2 hJi
    have hJm := hJ i hi1 hi2 hJi
    have hmwa : i * p + (w + 1) + (M - i) * p = m + 1 := by
      have : (M - i) * p + i * p = M * p := by rw [← Nat.add_mul]; congr 1; omega
      omega
    obtain ⟨c1, c2, k1, k2⟩ := hcutH i hi1 hi2 hJi
    obtain ⟨d1, d2, l1, l2⟩ := hcutH (M - i) (by omega) (by omega) hJm
    exact blk_projOp_adj_antiT hmwa d1 d2 l1 l2 k1 k2 hU hU'
  have hstar' : ∀ i, 1 ≤ i → i < M → Bp' (M - i) = adj (gram w (bW m LH)) (Bm' i) := by
    intro i hi1 hi2
    by_cases hJi : J i
    · have h1 : 1 ≤ i ∧ i < M ∧ J i := ⟨hi1, hi2, hJi⟩
      have h2 : 1 ≤ M - i ∧ M - i < M ∧ J (M - i) := ⟨by omega, by omega, hJ i hi1 hi2 hJi⟩
      simp only [Bp', Bm', h1, h2, ↓reduceIte]
      exact hstarJ i hi1 hi2 hJi
    · have h1 : ¬ (1 ≤ i ∧ i < M ∧ J i) := fun h => hJi h.2.2
      have hJm : ¬ J (M - i) := fun h => by
        have := hJ (M - i) (by omega) (by omega) h
        rw [show M - (M - i) = i by omega] at this
        exact hJi this
      have h2 : ¬ (1 ≤ M - i ∧ M - i < M ∧ J (M - i)) := fun h => hJm h.2.2
      simp only [Bp', Bm', h1, h2, ↓reduceIte, adj_adj hGu hsym]
  obtain ⟨rpA, hrpA⟩ := firstRow_diff_of_initialCap hAp
  obtain ⟨rmA, hrmA⟩ := firstRow_diff_of_initialCap hAm
  have hrowJ : ∀ i, 1 ≤ i → i < M →
      ∃ r' : Fin (w + 1) → LambdaField, P i + T i =
        A + adj (gram w (bW m LH)) A + Matrix.vecMulVec (e0 w) r' := by
    intro i hi1 hi2
    have hs0 := pairedSumAt_of_profiles hS hspan hw0 p w 0
    have hsi := pairedSumAt_of_profiles hS hspan hw0 p w i
    obtain ⟨e1, e2⟩ := blk_projOp_cast hspan (Prof.properPaddedInverse PH) (0 * p) (w + 1)
    obtain ⟨f1, f2⟩ := blk_projOp_cast hspan (Prof.properPaddedInverse PH) (i * p) (w + 1)
    have h0P : pB m (Prof.properPaddedInverse PF) (0 * p) w +
        pB m (antiT (Prof.properPaddedInverse PF)) (0 * p) w = P 0 + T 0 := by
      change Operators.blk (projOp m (Prof.properPaddedInverse PF) jtSeries) (0 * p) (0 * p)
            (w + 1) +
          Operators.blk (projOp m (antiT (Prof.properPaddedInverse PF)) jtSeries) (0 * p) (0 * p)
            (w + 1) = _
      rw [← hs0, ← e1, ← e2]; rfl
    have hiP : pB m (Prof.properPaddedInverse PF) (i * p) w +
        pB m (antiT (Prof.properPaddedInverse PF)) (i * p) w = P i + T i := by
      change Operators.blk (projOp m (Prof.properPaddedInverse PF) jtSeries) (i * p) (i * p)
            (w + 1) +
          Operators.blk (projOp m (antiT (Prof.properPaddedInverse PF)) jtSeries) (i * p) (i * p)
            (w + 1) = _
      rw [← hsi, ← f1, ← f2]; rfl
    have hsd := source_headDev_zero hχ hper hch hi1 (by rw [hspD]; exact hi2)
    rw [hwid] at hsd
    obtain ⟨rfp, hrfp⟩ := firstRow_of_headDev (Prof.properPaddedInverse PF) p w i hsd.1
    obtain ⟨rfm, hrfm⟩ := firstRow_of_headDev (antiT (Prof.properPaddedInverse PF)) p w i hsd.2
    refine ⟨rfp + rfm - rpA - rmA, ?_⟩
    have hdiff : (P i + T i) - (A + adj (gram w (bW m LH)) A) =
        ((P i + T i) - (P 0 + T 0)) - ((A - P 0) + (adj (gram w (bW m LH)) A - T 0)) := by
      abel
    have hFdiff : (P i + T i) - (P 0 + T 0) =
        (pB m (Prof.properPaddedInverse PF) (i * p) w -
          pB m (Prof.properPaddedInverse PF) 0 w) +
        (pB m (antiT (Prof.properPaddedInverse PF)) (i * p) w -
          pB m (antiT (Prof.properPaddedInverse PF)) 0 w) := by
      rw [← hiP, ← h0P]; simp only [zero_mul]; abel
    have hsum1 : P i + T i - (A + adj (gram w (bW m LH)) A) =
        Matrix.vecMulVec (e0 w) (rfp + rfm - rpA - rmA) := by
      rw [hdiff, hFdiff, hrfp, hrfm]
      change Matrix.vecMulVec (e0 w) rfp + Matrix.vecMulVec (e0 w) rfm -
        ((A - pB m LH (0 * p) w) + (adj (gram w (bW m LH)) A - pB m (antiT LH) (0 * p) w)) = _
      simp only [zero_mul] at hrpA hrmA ⊢
      rw [hrpA, hrmA]
      ext a b
      simp [Matrix.vecMulVec_apply, mul_add, mul_sub]
      ring
    rw [← hsum1]; abel
  have hpair : ∀ i, 1 ≤ i → i < M →
      ∃ μ : LambdaField, Bp' i + Bm' i = A + adj (gram w (bW m LH)) A + μ • E0 w (bW m LH) := by
    intro i hi1 hi2
    by_cases hJi : J i
    · have h1 : 1 ≤ i ∧ i < M ∧ J i := ⟨hi1, hi2, hJi⟩
      have hJm : 1 ≤ M - i ∧ M - i < M ∧ J (M - i) := ⟨by omega, by omega, hJ i hi1 hi2 hJi⟩
      obtain ⟨φ, hφ⟩ := hrowJ i hi1 hi2
      obtain ⟨ψ, hψ⟩ := hrowJ (M - i) (by omega) (by omega)
      have hdual : P (M - i) + T (M - i) = adj (gram w (bW m LH)) (P i + T i) := by
        have hs1 := hstarJ i hi1 hi2 hJi
        have hs2 := hstarJ (M - i) (by omega) (by omega) (hJ i hi1 hi2 hJi)
        rw [show M - (M - i) = i by omega] at hs2
        have hs2' : T (M - i) = adj (gram w (bW m LH)) (P i) := by
          rw [hs2, adj_adj hGu hsym]
        rw [adj_add, hs1, ← hs2']
        exact add_comm _ _
      simp only [Bp', Bm', h1, ↓reduceIte]
      exact pairSum_E0 hW A (P i + T i) (P (M - i) + T (M - i)) φ ψ hφ hψ hdual
    · have h1 : ¬ (1 ≤ i ∧ i < M ∧ J i) := fun h => hJi h.2.2
      simp only [Bp', Bm', h1, ↓reduceIte]
      exact ⟨0, by simp⟩
  obtain ⟨S, hSA, hSB, hS0, hSM, hSr⟩ := internalSplit hW M A Bp' Bm'
    (fun i => if hi : 1 ≤ i ∧ i < M then (hpair i hi.1 hi.2).choose else 0) hstar'
    (fun i hi1 hi2 => by
      simp only [show 1 ≤ i ∧ i < M from ⟨hi1, hi2⟩, ↓reduceDIte]
      exact (hpair i hi1 hi2).choose_spec)
  refine ⟨S, hSA, ?_, hS0, hSM, hSr⟩
  intro i hi1 hi2 hJi
  have h1 : 1 ≤ i ∧ i < M ∧ J i := ⟨hi1, hi2, hJi⟩
  obtain ⟨b1, b2⟩ := hSB i hi1 hi2
  refine ⟨?_, ?_⟩
  · rw [b1]; simp only [Bp', h1, and_self, ite_true]; rfl
  · rw [b2]; simp only [Bm', h1, and_self, ite_true]; rfl

end TwoMarkSplit

section RealSelf

/-- **`eq:self` for every driver `u ∈ R`** at an unreturned doubly free pair (`lamP = lamM = 0`) of
the two-mark `HeadSplit`, using the local neutral projection `A = projOpOf L_A jtSeries (unitU m
LH jtSeries)` of `ω_K` as the reference (no `SourceMateIni` and no `s₀`). -/
theorem twoMark_selfAll_of_neutral {m w M l : ℕ} (hwm : w < m)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (hlastH : Fin.last m ∉ IH)
    (hcut0 : IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1))
    {s : ℕ} (hws : s + (w + 1) ≤ m + 1)
    (cs : IsCut LH s ∧ IsCut LH (s + (w + 1)) ∧ IsCut (antiT LH) s ∧ IsCut (antiT LH) (s + (w + 1)))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))} (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (S : HeadSplit w (bW m LH) M)
    (hSA : S.A = projOpOf L_A jtSeries (unitU m LH jtSeries))
    (hAp : InitialCap (pB m LH 0 w) S.A)
    (hAm : InitialCap (pB m (antiT LH) 0 w) S.B)
    (hSBp : S.Bp l = pB m LH s w) (hSBm : S.Bm l = pB m (antiT LH) s w)
    (hP0 : S.lamP l = 0) (hM0 : S.lamM l = 0) :
    ∀ u : LambdaField⟦X⟧, ∃ c : LambdaField, selfExpr S l u = c • E0 w (bW m LH) := by
  obtain ⟨hH', h0H', hlH'⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hH0 : constantCoeff (jtSeries : LambdaField⟦X⟧) ≠ 0 := by
    rw [constantCoeff_jtSeries]; exact one_ne_zero
  have hW : constantCoeff (bW m LH) ≠ 0 := by
    rw [bW, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero hH0 hU) hU'
  have hLA' : IsPaddedInverse (mulMat w jtSeries) (antiT L_A)
      (I_A.map Fin.revPerm.toEmbedding) (C_A.map Fin.revPerm.toEmbedding) := by
    have := hLA.antiT; rwa [antiT_mulMat] at this
  have hSB : S.B = projOpOf (antiT L_A) jtSeries (unitU m (antiT LH) jtSeries) := by
    change adj (gram w (bW m LH)) S.A = _
    rw [hSA, bW, ← local_projOpOf_adj hH0 hU hU' L_A]
  set Ip := pB m LH 0 w
  set Im := pB m (antiT LH) 0 w
  obtain ⟨r₁, hr₁⟩ := firstRow_diff_of_initialCap hAp
  obtain ⟨r₂, hr₂⟩ := firstRow_diff_of_initialCap hAm
  refine selfAll_of_const S l (fun u hu => ?_) ?_
  · obtain ⟨D, hD⟩ := Domino.exists_variation_series m u hu
    have zcut : ∀ (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField), IsCut L 0 :=
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    have hlogP : ∀ n ≤ w, coeff n (serD D (unitU m LH jtSeries)) =
        coeff n (unitU m LH jtSeries * (-act Ip u)) := fun n hn =>
      serD_unitU_through hH h0H hlastH hD (by omega)
        (edgeCuts_head LH u (zcut LH) (by simpa using hcut0.1)) n hn
    have hlogM : ∀ n ≤ w, coeff n (serD D (unitU m (antiT LH) jtSeries)) =
        coeff n (unitU m (antiT LH) jtSeries * (-act Im u)) := fun n hn =>
      serD_unitU_through hH' h0H' hlH' hD (by omega)
        (edgeCuts_head (antiT LH) u (zcut (antiT LH)) (by simpa using hcut0.2)) n hn
    obtain ⟨cP, hlowP⟩ := head_low_derivative (a := s) hH h0H hlastH hD hws cs.1 cs.2.1 hcut0.1
      (bW m LH)
    obtain ⟨cM, hlowM⟩ := head_low_derivative (a := s) hH' h0H' hlH' hD hws cs.2.2.1 cs.2.2.2
      hcut0.2 (bW m LH)
    have hrefP := local_projOpOf_low_derivative hwm hD hLA hU Ip hlogP
    have hrefM := local_projOpOf_low_derivative hwm hD hLA' hU' Im hlogM
    have hDu : ∃ s' : LambdaField, act S.D u = act Ip u - act Im u + s' • (1 : LambdaField⟦X⟧) := by
      refine ⟨(r₁ - r₂) ⬝ᵥ coeffVec w u, ?_⟩
      have e1 : S.D - (Ip - Im) = Matrix.vecMulVec (e0 w) (r₁ - r₂) := by
        have e : S.D - (Ip - Im) = (S.A - Ip) - (S.B - Im) := by
          simp only [HeadSplit.D]; abel
        rw [e, hr₁, hr₂]
        ext a b; simp [Matrix.vecMulVec_apply, mul_sub]
      have hact := act_eq_smul_one (S.D - (Ip - Im)) u ((r₁ - r₂) ⬝ᵥ coeffVec w u)
        (by rw [e1, vecMulVec_e0_mulVec])
      rw [act_sub] at hact
      rw [← hact, act_sub]
      abel
    exact self_identity S D u Ip Im l hP0 hM0 ⟨cP, by rw [hSBp]; exact hlowP⟩
      ⟨cM, by rw [hSBm]; exact hlowM⟩ ⟨0, by rw [hSA, zero_smul, add_zero]; exact hrefP⟩
      ⟨0, by rw [hSB, zero_smul, add_zero]; exact hrefM⟩ hDu
  · refine selfExpr_one_of_idem hW S l hP0 hM0 ?_ ?_ ?_ ?_ ?_
    · refine ⟨0, ?_⟩
      rw [hSA, zero_smul, add_zero]
      exact local_projOpOf_idem hLA hU
    · refine ⟨0, ?_⟩
      rw [hSBp, zero_smul, add_zero]
      exact (blk_idem_board hH h0H hws cs.1 cs.2.1 hcut0.1).1
    · refine ⟨0, ?_⟩
      rw [hSBm, zero_smul, add_zero]
      exact (blk_idem_board hH' h0H' hws cs.2.2.1 cs.2.2.2 hcut0.2).1
    · refine ⟨r₁ 0, act_eq_smul_one S.A 1 (r₁ 0) ?_⟩
      rw [← e0_eq_coeffVec]
      exact blk_mulVec_e0_of_firstRow S.A Ip r₁ hr₁ (blk_init_mulVec_e0 hH (by omega))
    · refine ⟨r₂ 0, act_eq_smul_one S.B 1 (r₂ 0) ?_⟩
      rw [← e0_eq_coeffVec]
      exact blk_mulVec_e0_of_firstRow S.B Im r₂ hr₂ (blk_init_mulVec_e0 hH' (by omega))

/-- **`eq:real-self`** for the two-mark `HeadSplit`: at an unreturned doubly free pair `l`,
`X_l U_u + V_u X_l + 2 X_l M_u X_l = 0` for every `u ∈ R`. -/
theorem twoMark_real_self {m w M l : ℕ} (hwm : w < m)
    {LH : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
    {CH IH : Finset (Fin (m + 1))} (hH : IsPaddedInverse (mulMat m jtSeries) LH CH IH)
    (h0H : (0 : Fin (m + 1)) ∉ CH) (hlastH : Fin.last m ∉ IH)
    (hcut0 : IsCut LH (w + 1) ∧ IsCut (antiT LH) (w + 1))
    {s : ℕ} (hws : s + (w + 1) ≤ m + 1)
    (cs : IsCut LH s ∧ IsCut LH (s + (w + 1)) ∧ IsCut (antiT LH) s ∧ IsCut (antiT LH) (s + (w + 1)))
    {L_A : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField}
    {C_A I_A : Finset (Fin (w + 1))} (hLA : IsPaddedInverse (mulMat w jtSeries) L_A C_A I_A)
    (S : HeadSplit w (bW m LH) M)
    (hSA : S.A = projOpOf L_A jtSeries (unitU m LH jtSeries))
    (hAp : InitialCap (pB m LH 0 w) S.A)
    (hAm : InitialCap (pB m (antiT LH) 0 w) S.B)
    (hSBp : S.Bp l = pB m LH s w) (hSBm : S.Bm l = pB m (antiT LH) s w)
    (hP0 : S.lamP l = 0) (hM0 : S.lamM l = 0) (u : LambdaField⟦X⟧) :
    S.X l * S.U u + S.V u * S.X l + (2 : LambdaField) • (S.X l * mulMat w u * S.X l) = 0 := by
  obtain ⟨hH', h0H', -⟩ := board_antiT hH h0H hlastH
  have hU : constantCoeff (unitU m LH jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH.row_eq_zero 0 h0H)]; exact one_ne_zero
  have hU' : constantCoeff (unitU m (antiT LH) jtSeries) ≠ 0 := by
    rw [constantCoeff_unitU _ _ (hH'.row_eq_zero 0 h0H')]; exact one_ne_zero
  have hW : constantCoeff (bW m LH) ≠ 0 := by
    rw [bW, map_mul, map_mul, constantCoeff_jtSeries]
    exact mul_ne_zero (mul_ne_zero one_ne_zero hU) hU'
  exact real_self_exact hW S (S.X l) (S.corner_X l)
    (twoMark_selfAll_of_neutral hwm hH h0H hlastH hcut0 hws cs hLA S hSA hAp hAm hSBp hSBm
      hP0 hM0) u

end RealSelf

end SkewRestorationClock.Compensation
