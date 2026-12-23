-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Empty/SrcAnnihilator.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Empty/SrcAnnihilator.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Empty/SrcAnnihilator.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Empty.WittCurrent
import SkewRibbonPeriod.CellCut.Operators
import SkewRibbonPeriod.CellCut.BoardMatrix
import SkewCoframeRigidity.Coframe.Algebra
import SkewGluing.Irreducibility

/-!
# From an annihilator of the Schur function to an annihilator of the normalized function

Formalizes `shields-2026-skew-ribbon-period.tex`, section "The complete scalar and its second
channel" (`sec:response`, `eq:schur-complement`), as used in `prop:empty-exit` (`app:empty`,
case `μ = 1`): `f_S = Q_S / κ = h_N - w A_S⁻¹ b`, and the operators `𝓛_s` at indices `s ≥ 1` that
kill `s_S` kill `f_S`.

For strictly decreasing lists `ξ`, `ζ` of length `n + 1` with `ζ_n = 0`, `ξ_i > ζ_i` and
`N = ξ_0`, put `I = (ξ_1, …, ξ_n)`, `C = (ζ_0, …, ζ_{n-1})` and `κ = det JT(I, C)`.

* `iota_det_eq`: `s = det JT(ξ, ζ) = (-1)^n κ f_S` in the fraction field.
* `clockDer_eq_wittDer`: the clocked derivation `𝔇_s(N - s)` is `𝓛_s = V_s - (N - s) δ_s`.
* `commutator_pderiv_witt`: `[∂_{h_N}, 𝓛_s] = s ∂_{h_{N+s}}`; since `s` involves no `h_k` with
  `k > N`, `𝓛_s s = 0` gives `𝓛_s κ = 0` (`witt_kappa_eq_zero`).
* `wittK_srcF_eq_zero`: `𝓛_s s = 0` and `κ ≠ 0` give `𝓛_s f_S = 0`.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial Matrix SkewCoframeRigidity.Coframe SkewCofactorIndependence

theorem derivation_mul_of_eq_zero {R S : Type*} [CommRing R] [CommRing S] {_ : Algebra R S}
    (D : Derivation R S S) {a b : S} (ha : D a = 0) : D (a * b) = a * D b := by
  rw [Derivation.leibniz, ha, smul_zero, add_zero, smul_eq_mul]

theorem clockDer_eq_wittDer (N : ℤ) {s : ℕ} (hs : 1 ≤ s) :
    clockDer s ((N - s : ℤ) : ℚ) = SkewRibbonPeriod.wittDer N s := by
  refine derivation_ext_hh fun z => ?_
  rw [clockDer_hh (by omega), SkewRibbonPeriod.hh_eq_complete, SkewRibbonPeriod.hh_eq_complete,
    SkewRibbonPeriod.wittDer_complete N hs]
  congr 1
  push_cast; ring

theorem pderiv_hh (m : ℕ+) (z : ℤ) :
    pderiv m (hh z) = if z = ((m : ℕ) : ℤ) then 1 else 0 := by
  rcases lt_trichotomy z 0 with h | h | h
  · rw [hh_of_neg h, map_zero, if_neg (by omega)]
  · subst h
    rw [hh_zero, Derivation.map_one_eq_zero, if_neg (by have := m.pos; omega)]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ+, ((k : ℕ) : ℤ) = z := ⟨⟨z.toNat, by omega⟩, by simp; omega⟩
    rw [hh_pnat, pderiv_X]
    by_cases hk : k = m
    · subst hk; simp
    · rw [if_neg (by intro e; exact hk (PNat.coe_injective (by exact_mod_cast e)))]
      simp [Ne.symm hk]

/-- `[∂_{h_N}, 𝓛_s] = s ∂_{h_{N+s}}`. -/
theorem commutator_pderiv_witt (Nn Sn : ℕ+) :
    ⁅(pderiv Nn : Derivation ℚ Lambda Lambda),
        clockDer (Sn : ℕ) (((Nn : ℕ) - (Sn : ℕ) : ℤ) : ℚ)⁆ =
      ((Sn : ℕ) : ℚ) • (pderiv (Nn + Sn) : Derivation ℚ Lambda Lambda) := by
  refine derivation_ext_hh fun z => ?_
  rw [Derivation.commutator_apply, clockDer_hh Sn.pos, Derivation.map_smul, pderiv_hh,
    pderiv_hh, Derivation.smul_apply, pderiv_hh]
  have hc : ∀ c : Lambda, (c = 0 ∨ c = 1) →
      clockDer (Sn : ℕ) (((Nn : ℕ) - (Sn : ℕ) : ℤ) : ℚ) c = 0 := by
    rintro c (rfl | rfl)
    · exact map_zero _
    · exact Derivation.map_one_eq_zero _
  rw [hc _ (by split_ifs <;> simp), sub_zero, PNat.add_coe, Nat.cast_add]
  by_cases h : z = ((Nn : ℕ) : ℤ) + (Sn : ℕ)
  · rw [if_pos (by omega), if_pos h]
    congr 1
    rw [h]; push_cast; ring
  · rw [if_neg (by omega), if_neg h, smul_zero, smul_zero]

theorem det_mem_supported {n : ℕ} (ξ ζ : Fin n → ℤ) (L : ℕ+)
    (hb : ∀ i j, ξ i - ζ j < ((L : ℕ) : ℤ)) :
    (jtMatrix ξ ζ).det ∈ supported ℚ {k : ℕ+ | k ≠ L} :=
  det_mem_subalgebra _ _ fun i j => hh_mem_supported _ L (by have := hb i j; omega)

variable {n : ℕ} (ξ ζ : Fin (n + 1) → ℤ)

/-- `∂_{h_N} s = (-1)^n κ`. -/
theorem pderiv_det_top (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (Nn : ℕ+) (hN : ((Nn : ℕ) : ℤ) = ξ 0) :
    pderiv Nn (jtMatrix ξ ζ).det =
      (-1 : Lambda) ^ n * (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det := by
  rcases n with _ | m
  · have hs : (jtMatrix ξ ζ).det = X Nn := by
      rw [Matrix.det_fin_one]
      simp only [jtMatrix, Matrix.of_apply]
      have : ζ 0 = 0 := hz
      rw [this, sub_zero, ← hN, hh_pnat]
    rw [hs, pderiv_X_self]
    simp [Matrix.det_fin_zero]
  · obtain ⟨r, hr, hdet⟩ := det_jtMatrix_decomp hξ hζ Nn (by rw [hN, hz, sub_zero])
    have hM : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ∈
        supported ℚ {k : ℕ+ | k ≠ Nn} := by
      refine det_mem_supported _ _ Nn fun i j => ?_
      simp only [Function.comp_apply]
      have h1 : ξ (Fin.succ i) < ξ 0 := hξ (Fin.succ_pos i)
      have h2 := hζ.antitone (Fin.le_last (Fin.castSucc j))
      omega
    have hA : ((-1 : Lambda) ^ (m + 1) * (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det)
        ∈ supported ℚ {k : ℕ+ | k ≠ Nn} :=
      Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) _)
        hM
    rw [hdet, map_add, Derivation.leibniz,
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hr),
      pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported hA), pderiv_X_self]
    simp only [smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]

/-- **`𝓛_s` kills `κ` once it kills `s`.** -/
theorem witt_kappa_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    {s : ℕ} (hs : 1 ≤ s) (hN0 : 0 < ξ 0)
    (hW : clockDer s ((ξ 0 - s : ℤ) : ℚ) (jtMatrix ξ ζ).det = 0) :
    clockDer s ((ξ 0 - s : ℤ) : ℚ) (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det = 0 := by
  set Nn : ℕ+ := ⟨(ξ 0).toNat, by omega⟩
  have hN : ((Nn : ℕ) : ℤ) = ξ 0 := by simp [Nn]; omega
  obtain ⟨Sn, hSn⟩ : ∃ Sn : ℕ+, (Sn : ℕ) = s := ⟨⟨s, hs⟩, rfl⟩
  subst hSn
  have hc := congrArg (fun D : Derivation ℚ Lambda Lambda => D (jtMatrix ξ ζ).det)
    (commutator_pderiv_witt Nn Sn)
  simp only [Derivation.commutator_apply, Derivation.smul_apply] at hc
  rw [hN] at hc
  rw [hW, map_zero, zero_sub] at hc
  have hsup : pderiv (Nn + Sn) (jtMatrix ξ ζ).det = 0 := by
    refine pderiv_eq_zero_of_notMem_vars (notMem_vars_of_mem_supported
      (det_mem_supported ξ ζ _ fun i j => ?_))
    have h1 := hξ.antitone (Fin.zero_le i)
    have h2 := hζ.antitone (Fin.le_last j)
    simp only [PNat.add_coe, PNat.mk_coe]
    push_cast
    omega
  rw [hsup, smul_zero, neg_eq_zero, pderiv_det_top ξ ζ hξ hζ hz Nn hN] at hc
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_neg,
    Derivation.map_one_eq_zero] at hc
  simp only [neg_zero, smul_zero, nsmul_eq_mul, mul_zero, add_zero, smul_eq_mul] at hc
  rcases mul_eq_zero.mp hc with h | h
  · exact absurd h (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  · exact h

/-- The letters `k ↦ ι h_k` of the fraction field. -/
noncomputable def iotaLetters : ℕ → LamK := fun k => iota (hh k)

theorem letterOf_iota (z : ℤ) : letterOf iotaLetters z = iota (hh z) := by
  unfold letterOf iotaLetters
  split_ifs with h
  · rw [hh_of_neg h, map_zero]
  · congr 2; omega

/-- The beta diagram of the lists. -/
def bdOf (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hne : ∀ i, ζ i < ξ i) : BetaDiagram (n + 1) :=
  ⟨ξ, ζ, hξ, hζ, hne⟩

/-- **`eq:schur-complement`**: `ι s = (-1)^n ι κ · f_S`. -/
theorem iota_det_eq (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    iota (jtMatrix ξ ζ).det =
      iota ((-1) ^ n * (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det) *
        srcF (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0) := by
  set D : BetaDiagram (n + 1) := bdOf ξ ζ hξ hζ hne
  set I := ξ ∘ Fin.succ
  set C := ζ ∘ Fin.castSucc
  have hP : properMatrixOf iotaLetters D = srcMat I C := by
    ext i j; simp [properMatrixOf, srcMat, jtMatrix, letterOf_iota, D, bdOf, I, C]
  have hT : topVecOf iotaLetters D = srcB I := by
    ext i; simp [topVecOf, srcB, letterOf_iota, D, bdOf, I, hz]
  have hκι : (srcMat I C).det ≠ 0 := by
    unfold srcMat
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr hκ
  have hg : properMatrixOf iotaLetters D *ᵥ (-srcU I C) = -topVecOf iotaLetters D := by
    rw [hP, hT, Matrix.mulVec_neg, srcU, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hκι), Matrix.one_mulVec]
  have hS := schurOf_eq_corner_mul iotaLetters D _ hg
  have hfull : schurOf iotaLetters D = iota (jtMatrix ξ ζ).det := by
    unfold schurOf
    rw [RingHom.map_det]
    congr 1
    ext i j; simp [fullMatrixOf, jtMatrix, letterOf_iota, D, bdOf]
  have hcorner : cornerOf iotaLetters D = (-1) ^ n * iota (jtMatrix I C).det := by
    unfold cornerOf
    rw [hP, srcMat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hspan : (span D : ℤ) = ξ 0 := by
    rw [span_cast D]; simp [BetaDiagram.largestLabel, D, bdOf, hz]
  have hcp : ∀ j, (colPos D j : ℤ) = C j := fun j => by
    rw [colPos_cast D]; simp [D, bdOf, hz, C]
  rw [← hfull, hS, hcorner, coeff_series_mul_uniPoly, map_mul, map_pow, map_neg, map_one]
  congr 1
  unfold srcF
  have e0 : iotaLetters (span D) = iota (hh (ξ 0)) := by
    unfold iotaLetters; rw [hspan]
  rw [e0]
  simp only [dotProduct, srcW, Pi.neg_apply, srcU]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [letterOf_iota, hspan, hcp j]
  ring

/-- **The normalized function inherits the annihilator.** -/
theorem wittK_srcF_eq_zero (hξ : StrictAnti ξ) (hζ : StrictAnti ζ) (hz : ζ (Fin.last n) = 0)
    (hne : ∀ i, ζ i < ξ i) {s : ℕ} (hs : 1 ≤ s) (hN0 : 0 < ξ 0)
    (hW : clockDer s ((ξ 0 - s : ℤ) : ℚ) (jtMatrix ξ ζ).det = 0)
    (hκ : (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det ≠ 0) :
    wittK (ξ 0) s (srcF (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc) (ξ 0)) = 0 := by
  have hk := witt_kappa_eq_zero ξ ζ hξ hζ hz hs hN0 hW
  have e := iota_det_eq ξ ζ hξ hζ hz hne hκ
  set c : Lambda := (-1) ^ n * (jtMatrix (ξ ∘ Fin.succ) (ζ ∘ Fin.castSucc)).det with hcdef
  have hkc : clockDer s ((ξ 0 - s : ℤ) : ℚ) c = 0 := by
    rw [hcdef, Derivation.leibniz, hk, Derivation.leibniz_pow, Derivation.map_neg,
      Derivation.map_one_eq_zero]
    simp
  have h1 : wittK (ξ 0) s (iota (jtMatrix ξ ζ).det) = 0 := by
    unfold wittK; rw [fracDer_algebraMap, hW, map_zero]
  have h2 : wittK (ξ 0) s (iota c) = 0 := by
    unfold wittK; rw [fracDer_algebraMap, hkc, map_zero]
  rw [e, derivation_mul_of_eq_zero _ h2] at h1
  have hc : iota c ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).mpr ?_
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hκ
  rcases mul_eq_zero.mp h1 with h | h
  · exact absurd h hc
  · exact h

end SkewRibbonPeriod.Response
