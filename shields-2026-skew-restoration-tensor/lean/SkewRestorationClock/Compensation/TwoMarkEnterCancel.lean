/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Compensation/TwoMarkEnterCancel.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Operators.HeadAlgebra
import SkewRestorationClock.Operators.LowDerivative
import SkewRestorationClock.Operators.HeadsNeighborsAssemble
import SkewRestorationClock.Operators.EnterPaired
import SkewRestorationClock.Operators.Variation
import SkewRestorationClock.Compensation.Comp2EnteringEdge

/-!
# Algebraic cancellation on the entering edge

Formalizes `shields-2026-skew-restoration-clock.tex`, «The entering edge» (`sec:compensation`,
`eq:two-frames`, `eq:rho-motion`, `eq:local-motion`): the abstract algebraic cancellation on `Fin (w + 1)`
that extracts `X_i U_u x = 0` (`EnteringEdgeEntrance S i`) from the differentiated paired projection
identity along `f_{1, u}`.

* `enter_eta_eq`: from `A + B - A' - B' = α E_0` (`eq:two-frames`) and `u ∈ R_0`, the moving-input
  head satisfies `(1 - A - B) u = (1 - A' - B') u`.
* `localMotionVec_split`: substituting `P_i^+ = A + X_i` and `P_i^- = B - X_i` into the paired local
  motion leaves the reference local motion minus `X_i U_u x`.
* `partial_projOf`: `∂ (M_{1/U} L M_{H U}) = [M_g, P] + P M_f (1 - P)` for any padded inverse `L` of
  `M_H` and any unit series `U` with `U⁻¹ ∂ U = -g` and `∂ H = H f` through degree `w`.
* `localMotionVec_eq_matD`: for an idempotent reference head `M` with `M e_0 = c_M e_0` satisfying the
  low derivative along `u_+ = u - u(0) • 1` modulo `K E_0`, `localMotionVec M M (M u) u x = (∂ M) x`
  for `x ∈ R_0`.
* `matD_alpha_E0_mulVec`: by `eq:rho-motion`, `(∂ (α E_0)) x = α E_0 (M_η x)` for `x ∈ R_0`.
* `entering_cancel_of_two_frames`: combines the above to prove `S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0`.

Sorry-free.
-/

namespace SkewRestorationClock.Compensation

open PowerSeries Matrix SkewRestorationClock.Operators

section LocalMotion

variable {K : Type*} [Field K] {w : ℕ}

/-- The local motion expression `P_{next} M_u (x - y) + M_c y - P_{next} M_c x` of `eq:local-motion`
on `Fin (w + 1)`. -/
noncomputable def localMotionVec (Pnext : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (y : Fin (w + 1) → K) (c u x : K⟦X⟧) : Fin (w + 1) → K :=
  Pnext *ᵥ (mulMat w u *ᵥ (coeffVec w x - y)) + mulMat w c *ᵥ y -
    Pnext *ᵥ (mulMat w c *ᵥ coeffVec w x)

/-- **`η = (1 - A - B) u = (1 - A' - B') u`** for `u ∈ R_0` from `eq:two-frames`. -/
theorem enter_eta_eq {W : K⟦X⟧} {A B A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) K} {α : K}
    (hframes : A + B - A' - B' = α • E0 w W) {u : K⟦X⟧} (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    coeffVec w u - (A + B) *ᵥ coeffVec w u = coeffVec w u - (A' + B') *ᵥ coeffVec w u := by
  have hE : ((A + B) - (A' + B')) *ᵥ coeffVec w u = 0 := by
    rw [show (A + B) - (A' + B') = A + B - A' - B' by abel,
      hframes, Matrix.smul_mulVec, E0_mulVec_of_mem W _ hu, smul_zero]
  rw [Matrix.sub_mulVec, sub_eq_zero] at hE
  rw [hE]

/-- **Splitting `X_i` out of the paired `eq:local-motion`**: replacing `P_i^+ = A + X_i` and
`P_i^- = B - X_i` leaves the reference local motions minus `X_i U_u x`. -/
theorem localMotionVec_split {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (i : ℕ)
    {Pp Pm : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    (hPp : Pp = S.A + S.X i) (hPm : Pm = S.B - S.X i) (u x : K⟦X⟧) :
    localMotionVec Pp (S.A *ᵥ coeffVec w x) (act S.A u) u x +
        localMotionVec Pm (S.B *ᵥ coeffVec w x) (act S.B u) u x =
      (localMotionVec S.A (S.A *ᵥ coeffVec w x) (act S.A u) u x +
        localMotionVec S.B (S.B *ᵥ coeffVec w x) (act S.B u) u x) -
        S.X i *ᵥ (S.U u *ᵥ coeffVec w x) := by
  unfold localMotionVec
  rw [hPp, hPm]
  simp only [HeadSplit.U, HeadSplit.D, act_sub, mulMat_sub, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]
  abel

end LocalMotion

section PartialProjOf

variable {K : Type*} [Field K] (D : Derivation ℤ K K) {w : ℕ}

/-- **Entrywise derivative of `projOpOf L H U`** for any padded inverse `L` of `mulMat w H`, any
series `U` with `constantCoeff U ≠ 0` and `U⁻¹ ∂ U = -g` through degree `w`, and `∂ H = H f`
through degree `w`.  Does not assume `0 ∉ C`, `w ∉ I`, or `U = unitU w L H`. -/
theorem partial_projOf {H f U g : K⟦X⟧} {L : Matrix (Fin (w + 1)) (Fin (w + 1)) K}
    {C I : Finset (Fin (w + 1))} (hL : IsPaddedInverse (mulMat w H) L C I)
    (hU : constantCoeff U ≠ 0) (hD : ∀ n ≤ w, coeff n (serD D H) = coeff n (H * f))
    (hDU : ∀ n ≤ w, coeff n (U⁻¹ * serD D U) = -coeff n g) :
    matD D (projOpOf L H U) =
      (mulMat w g * projOpOf L H U - projOpOf L H U * mulMat w g) +
        projOpOf L H U * mulMat w f * (1 - projOpOf L H U) := by
  set A := mulMat w U⁻¹ with hA
  set B := mulMat w (H * U) with hB
  set P := projOpOf L H U with hPdef
  have hP : P = A * L * B := rfl
  have hDA : matD D A = A * mulMat w g := by
    rw [hA, matD_mulMat, ← mulMat_mul]
    refine mulMat_congr fun n hn => ?_
    rw [serD_inv D hU, map_neg, show U⁻¹ * U⁻¹ * serD D U = U⁻¹ * (U⁻¹ * serD D U) by ring,
      coeff_mul_congr_right (b' := -g) (N := w) (fun k hk => by rw [hDU k hk, map_neg]) hn,
      mul_neg, map_neg, neg_neg]
  have hDL : matD D L = -(L * mulMat w (H * f) * L) := by
    rw [hL.matD_eq D, matD_mulMat]
    congr 1
    have hc : mulMat w (serD D H) = mulMat w (H * f) := mulMat_congr hD
    rw [hc]
  have hsU : serD D U = U * (U⁻¹ * serD D U) := by
    rw [← mul_assoc, PowerSeries.mul_inv_cancel _ hU, one_mul]
  have hDB : matD D B = B * (mulMat w f - mulMat w g) := by
    rw [hB, matD_mulMat, ← mulMat_sub, ← mulMat_mul]
    refine mulMat_congr fun n hn => ?_
    rw [serD_mul, map_add,
      coeff_mul_congr (f' := H * f) (g := U) (g' := U) (B := w + 1)
        (fun k hk => hD k (by omega)) (fun _ _ => rfl) (by omega),
      hsU, show H * (U * (U⁻¹ * serD D U)) = (H * U) * (U⁻¹ * serD D U) by ring,
      coeff_mul_congr_right (a := H * U) (b := U⁻¹ * serD D U) (b' := -g) (N := w)
        (fun k hk => by rw [hDU k hk, map_neg]) hn,
      ← map_add]
    congr 1
    ring
  have hAMg : A * mulMat w g = mulMat w g * A := mulMat_comm _ _
  have hAMf : A * mulMat w f = mulMat w f * A := mulMat_comm _ _
  have hBA : B * A = mulMat w H := mulMat_mul_inv_mul H U hU
  have hHf : mulMat w (H * f) = B * A * mulMat w f := by rw [hBA, mulMat_mul]
  have hBMfA : B * A * mulMat w f = B * mulMat w f * A := by
    rw [Matrix.mul_assoc, hAMf, ← Matrix.mul_assoc]
  have e1 : A * mulMat w g * L * B = mulMat w g * (A * L * B) := by
    rw [hAMg]; simp only [Matrix.mul_assoc]
  have e2 : A * (L * mulMat w (H * f) * L) * B = (A * L * B) * mulMat w f * (A * L * B) := by
    rw [hHf, hBMfA]; simp only [Matrix.mul_assoc]
  have e3 : A * L * (B * (mulMat w f - mulMat w g)) =
      (A * L * B) * mulMat w f - (A * L * B) * mulMat w g := by
    simp only [Matrix.mul_sub, Matrix.mul_assoc]
  rw [hP, matD_mul D (A * L) B, matD_mul D A L, hDA, hDL, hDB, Matrix.add_mul, Matrix.mul_neg,
    Matrix.neg_mul, e1, e2, e3, Matrix.mul_sub, Matrix.mul_one]
  abel

end PartialProjOf

section Cancel

variable {K : Type*} [Field K] {w : ℕ}

theorem localMotionVec_eq_matrix (Pnext Pprev : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (c u x : K⟦X⟧) :
    localMotionVec Pnext (Pprev *ᵥ coeffVec w x) c u x =
      (Pnext * mulMat w u * (1 - Pprev) + mulMat w c * Pprev - Pnext * mulMat w c) *ᵥ
        coeffVec w x := by
  unfold localMotionVec
  simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.mulVec_sub,
    Matrix.one_mulVec]

/-- **A reference head's `localMotionVec` equals `(matD D M) *ᵥ x`** for `x ∈ R_0` (only needs
`M² ≡ M` modulo `K E_0`). -/
theorem localMotionVec_eq_matD {W : K⟦X⟧} (D : Derivation ℤ K K)
    (M : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hIdem : ∃ csq : K, M * M = M + csq • E0 w W) {cM c₀ : K} (hMe0 : M *ᵥ e0 w = cM • e0 w)
    {u u_plus x : K⟦X⟧} (hu_split : ∀ n ≤ w, coeff n (u - u_plus) = coeff n (c₀ • (1 : K⟦X⟧)))
    (hx : rhoRow w W ⬝ᵥ coeffVec w x = 0)
    (hDM : ∃ φ cE : K, matD D M =
      (mulMat w (act M u_plus + φ • (1 : K⟦X⟧)) * M -
        M * mulMat w (act M u_plus + φ • (1 : K⟦X⟧))) +
        M * mulMat w u_plus * (1 - M) + cE • E0 w W) :
    localMotionVec M (M *ᵥ coeffVec w x) (act M u) u x = matD D M *ᵥ coeffVec w x := by
  obtain ⟨φ, cE, hDM'⟩ := hDM
  rw [localMotionVec_eq_matrix, hDM']
  have hMu : mulMat w u = mulMat w u_plus + c₀ • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    have h1 : ∀ n ≤ w, coeff n u = coeff n (u_plus + c₀ • (1 : K⟦X⟧)) := fun n hn => by
      have h := hu_split n hn
      rw [map_sub] at h
      rw [map_add]
      linear_combination h
    rw [mulMat_congr h1, mulMat_add, mulMat_smul, mulMat_one]
  have hActU : act M u = act M u_plus + (c₀ * cM) • (1 : K⟦X⟧) := by
    have hcv : coeffVec w u = coeffVec w u_plus + c₀ • e0 w := by
      ext i
      have hi := hu_split i (by have := i.2; omega)
      rw [map_sub, coeff_smul] at hi
      simp only [e0_eq_coeffVec, coeffVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linear_combination hi
    have hcv_act : coeffVec w (act M u) =
        coeffVec w (act M u_plus + (c₀ * cM) • (1 : K⟦X⟧)) := by
      rw [coeffVec_act, hcv, Matrix.mulVec_add, Matrix.mulVec_smul, hMe0, smul_smul,
        ← coeffVec_act, e0_eq_coeffVec]
      ext i
      simpa only [coeffVec_apply, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
        using congrFun (congrArg (· + (c₀ * cM) • coeffVec w (1 : K⟦X⟧))
          (coeffVec_act M u_plus).symm) i
    ext n
    by_cases hn : n < w + 1
    · exact congrFun hcv_act ⟨n, hn⟩
    · simp [act, coeff_ofVec_of_not_lt _ hn, coeff_smul, coeff_one, show n ≠ 0 by omega]
  have hMA : mulMat w (act M u) =
      mulMat w (act M u_plus) + (c₀ * cM) • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    rw [hActU, mulMat_add, mulMat_smul, mulMat_one]
  have hMφ : mulMat w (act M u_plus + φ • (1 : K⟦X⟧)) =
      mulMat w (act M u_plus) + φ • (1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) := by
    rw [mulMat_add, mulMat_smul, mulMat_one]
  obtain ⟨csq, hIdem'⟩ := hIdem
  have hId1 : M * (1 - M) = (-csq) • E0 w W := by
    rw [Matrix.mul_sub, Matrix.mul_one, hIdem', neg_smul]; abel
  rw [hMu, hMA, hMφ]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  rw [hId1]
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    E0_mulVec_of_mem W _ hx, smul_zero, add_zero, sub_zero]
  abel

/-- **`(matD D (α • E_0)) *ᵥ x = (α • E_0) *ᵥ (M_η x)`** for `x ∈ R_0`, by `eq:rho-motion`. -/
theorem matD_alpha_E0_mulVec {W : K⟦X⟧} (D : Derivation ℤ K K) (α : K)
    {x : K⟦X⟧} (hx : rhoRow w W ⬝ᵥ coeffVec w x = 0)
    (η : Fin (w + 1) → K) (s : K)
    (hρ : ∀ j, D (rhoRow w W j) = (rhoRow w W ᵥ* mulMat w (ofVec w η + s • (1 : K⟦X⟧))) j) :
    matD D (α • E0 w W) *ᵥ coeffVec w x =
      (α • E0 w W) *ᵥ (mulMat w (ofVec w η) *ᵥ coeffVec w x) := by
  have hD : matD D (α • E0 w W) = D α • E0 w W +
      α • Matrix.vecMulVec (e0 w) (fun j => D (rhoRow w W j)) := by
    ext i j
    simp only [matD_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Derivation.leibniz, E0, Matrix.vecMulVec_apply, D_e0, mul_zero, add_zero]
    ring
  have hρ' : (fun j => D (rhoRow w W j)) =
      rhoRow w W ᵥ* mulMat w (ofVec w η) + s • rhoRow w W := by
    funext j
    rw [hρ j, mulMat_add, mulMat_smul, mulMat_one, Matrix.vecMul_add, Matrix.vecMul_smul,
      Matrix.vecMul_one]
  have hr : (fun j => D (rhoRow w W j)) ⬝ᵥ coeffVec w x =
      rhoRow w W ⬝ᵥ (mulMat w (ofVec w η) *ᵥ coeffVec w x) := by
    rw [hρ', add_dotProduct, smul_dotProduct, hx, smul_zero, add_zero, Matrix.dotProduct_mulVec]
  simp only [hD, Matrix.add_mulVec, Matrix.smul_mulVec, E0_mulVec_of_mem W _ hx, smul_zero,
    zero_add, E0_mulVec, rhoLin_apply, Matrix.vecMulVec_mulVec, op_smul_eq_smul, hr]

/-- **The entering-edge cancellation lemma**: given `eq:two-frames`, idempotence and `M e_0 = c_M e_0`
for `A, B, A', B'`, low derivatives along `u_+` (modulo `K E_0`) and `eq:rho-motion`, the
differentiated paired projection identity on `ξ` gives `S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0`. -/
theorem entering_cancel_of_two_frames {W : K⟦X⟧} {M : ℕ} (S : HeadSplit w W M) (i : ℕ)
    (Pp Pm A' B' : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (α : K)
    (hPp : Pp = S.A + S.X i) (hPm : Pm = S.B - S.X i)
    (hframes : S.A + S.B - A' - B' = α • E0 w W)
    (hIdem : (∃ csq : K, S.A * S.A = S.A + csq • E0 w W) ∧
      (∃ csq : K, S.B * S.B = S.B + csq • E0 w W) ∧
      (∃ csq : K, A' * A' = A' + csq • E0 w W) ∧
      (∃ csq : K, B' * B' = B' + csq • E0 w W))
    {cA cB cA' cB' : K}
    (hAe0 : S.A *ᵥ e0 w = cA • e0 w) (hBe0 : S.B *ᵥ e0 w = cB • e0 w)
    (hA'e0 : A' *ᵥ e0 w = cA' • e0 w) (hB'e0 : B' *ᵥ e0 w = cB' • e0 w)
    (D : Derivation ℤ K K) {u u_plus x : K⟦X⟧} {c₀ : K}
    (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) (hx : rhoRow w W ⬝ᵥ coeffVec w x = 0)
    (hu_split : ∀ n ≤ w, coeff n (u - u_plus) = coeff n (c₀ • (1 : K⟦X⟧)))
    (hDA : ∃ φ cE : K, matD D S.A =
      (mulMat w (act S.A u_plus + φ • (1 : K⟦X⟧)) * S.A -
        S.A * mulMat w (act S.A u_plus + φ • (1 : K⟦X⟧))) +
        S.A * mulMat w u_plus * (1 - S.A) + cE • E0 w W)
    (hDB : ∃ φ cE : K, matD D S.B =
      (mulMat w (act S.B u_plus + φ • (1 : K⟦X⟧)) * S.B -
        S.B * mulMat w (act S.B u_plus + φ • (1 : K⟦X⟧))) +
        S.B * mulMat w u_plus * (1 - S.B) + cE • E0 w W)
    (hDA' : ∃ φ cE : K, matD D A' =
      (mulMat w (act A' u_plus + φ • (1 : K⟦X⟧)) * A' -
        A' * mulMat w (act A' u_plus + φ • (1 : K⟦X⟧))) +
        A' * mulMat w u_plus * (1 - A') + cE • E0 w W)
    (hDB' : ∃ φ cE : K, matD D B' =
      (mulMat w (act B' u_plus + φ • (1 : K⟦X⟧)) * B' -
        B' * mulMat w (act B' u_plus + φ • (1 : K⟦X⟧))) +
        B' * mulMat w u_plus * (1 - B') + cE • E0 w W)
    {s : K} (hρ : ∀ j, D (rhoRow w W j) =
      (rhoRow w W ᵥ* mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u) +
        s • (1 : K⟦X⟧))) j)
    (hdiff : localMotionVec Pp (S.A *ᵥ coeffVec w x) (act S.A u) u x +
        localMotionVec Pm (S.B *ᵥ coeffVec w x) (act S.B u) u x -
        (localMotionVec A' (A' *ᵥ coeffVec w x) (act A' u) u x +
          localMotionVec B' (B' *ᵥ coeffVec w x) (act B' u) u x) -
        (S.A + S.B - A' - B') *ᵥ
          (mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u)) *ᵥ coeffVec w x) =
        0) :
    S.X i *ᵥ (S.U u *ᵥ coeffVec w x) = 0 := by
  have _ := hu
  have h1 := localMotionVec_eq_matD D S.A hIdem.1 hAe0 hu_split hx hDA
  have h2 := localMotionVec_eq_matD D S.B hIdem.2.1 hBe0 hu_split hx hDB
  have h3 := localMotionVec_eq_matD D A' hIdem.2.2.1 hA'e0 hu_split hx hDA'
  have h4 := localMotionVec_eq_matD D B' hIdem.2.2.2 hB'e0 hu_split hx hDB'
  have h5 := matD_alpha_E0_mulVec D α hx (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u) s hρ
  rw [localMotionVec_split S i hPp hPm u x, h1, h2, h3, h4] at hdiff
  have hsub : (matD D S.A *ᵥ coeffVec w x + matD D S.B *ᵥ coeffVec w x -
      (matD D A' *ᵥ coeffVec w x + matD D B' *ᵥ coeffVec w x)) =
      matD D (α • E0 w W) *ᵥ coeffVec w x := by
    simp only [← hframes, matD_sub, matD_add, Matrix.sub_mulVec, Matrix.add_mulVec]
    abel
  rw [← hsub, ← hframes] at h5
  have hcancel : (matD D S.A *ᵥ coeffVec w x + matD D S.B *ᵥ coeffVec w x -
      S.X i *ᵥ (S.U u *ᵥ coeffVec w x)) -
      (matD D A' *ᵥ coeffVec w x + matD D B' *ᵥ coeffVec w x) -
      (S.A + S.B - A' - B') *ᵥ
        (mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u)) *ᵥ coeffVec w x) =
      -(S.X i *ᵥ (S.U u *ᵥ coeffVec w x)) := by
    calc
      _ = ((matD D S.A *ᵥ coeffVec w x + matD D S.B *ᵥ coeffVec w x -
            (matD D A' *ᵥ coeffVec w x + matD D B' *ᵥ coeffVec w x)) -
          (S.A + S.B - A' - B') *ᵥ
            (mulMat w (ofVec w (coeffVec w u - (S.A + S.B) *ᵥ coeffVec w u)) *ᵥ coeffVec w x)) -
          S.X i *ᵥ (S.U u *ᵥ coeffVec w x) := by abel
      _ = _ := by rw [h5, sub_self, zero_sub]
  rw [hcancel, neg_eq_zero] at hdiff
  exact hdiff

end Cancel

end SkewRestorationClock.Compensation
