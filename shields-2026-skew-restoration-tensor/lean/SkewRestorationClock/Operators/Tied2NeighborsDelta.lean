/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/Tied2NeighborsDelta.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Operators.CompletionRows
import SkewRestorationClock.Operators.HeadsNeighbors

/-!
# `π X_k u = 0` from the `δ_s` term of `eq:transverse`, without the centralizer statement

Formalizes `shields-2026-skew-restoration-clock.tex`, «The end inclusions for ribbon outers»
(`sec:heads`, `lem:neighbors`): "If `X_1 = 0`, set `j = s`, `d = 1` in `eq:transverse`.  This gives
`π X_k (U_u + δ_s u ρ) = 0`."

For a row `n` of `X_k` the identity says, for `u ∈ R_0` and every `x`,
`n · (U_u x) + δ_s (n · u) ρ(x) = 0`.  The printed step restricts to `x ∈ R_0` and then needs the
centralizer statement `hcent`, which is false for the actual `D`.  With the `δ_s` term kept and the test
vector `x = e_w`, `D` skew, `corner D = 0` and `δ_s ≠ 0`, the row is a multiple of `ρ`
(`row_rho_of_delta`), so `π X_k u = 0` and `b_k = 0` (`neighbors_step_delta`).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open PowerSeries Matrix

variable {K : Type*} [Field K] {w : ℕ}

theorem coeffVec_C (c : K) : coeffVec w (PowerSeries.C c) = c • e0 w := by
  ext i
  simp only [coeffVec_apply, PowerSeries.coeff_C, Pi.smul_apply, e0, Pi.single_apply, smul_eq_mul]
  by_cases h : (i : ℕ) = 0
  · have : i = 0 := Fin.ext (by simpa using h)
    simp [h, this]
  · have : i ≠ 0 := fun h' => h (by simp [h'])
    simp [h, this]

/-- A vector pairing to zero with `R_0` is a multiple of `ρ`. -/
theorem vec_eq_smul_rho {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (y : Fin (w + 1) → K)
    (hy : ∀ u : Fin (w + 1) → K, rhoRow w W ⬝ᵥ u = 0 → u ⬝ᵥ y = 0) :
    y = (y (Fin.last w) / constantCoeff W) • rhoRow w W := by
  have hlast : rhoRow w W (Fin.last w) = constantCoeff W := by
    simp [rhoRow]
  funext j
  have h0 := hy (Pi.single j 1 - (rhoRow w W j / constantCoeff W) • Pi.single (Fin.last w) 1) (by
    rw [dotProduct_sub, dotProduct_smul, dotProduct_single, dotProduct_single, hlast]
    simp only [mul_one, smul_eq_mul]
    field_simp
    ring)
  rw [sub_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct] at h0
  simp only [one_mul, smul_eq_mul, Pi.smul_apply] at h0 ⊢
  rw [sub_eq_zero.mp h0]
  ring

theorem mulMat_eLast (F : K⟦X⟧) :
    mulMat w F *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → K) =
      (coeff 0 F) • (Pi.single (Fin.last w) 1 : Fin (w + 1) → K) := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.transpose_apply, mulMat_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  by_cases h : i = Fin.last w
  · subst h; simp
  · have hne : (i : ℕ) ≠ w := fun h' => h (Fin.ext (by simpa using h'))
    have h2 : ¬ (w ≤ (i : ℕ)) := by have := i.2; omega
    simp [h, h2]

theorem coeffVec_C_mul (c : K) (H : K⟦X⟧) : coeffVec w (PowerSeries.C c * H) = c • coeffVec w H := by
  ext i; simp [coeffVec_apply, PowerSeries.coeff_C_mul]

theorem coeffVec_add' (a b : K⟦X⟧) : coeffVec w (a + b) = coeffVec w a + coeffVec w b := by
  ext i; simp [coeffVec_apply]

theorem coeffVec_sub' (a b : K⟦X⟧) : coeffVec w (a - b) = coeffVec w a - coeffVec w b := by
  ext i; simp [coeffVec_apply]

/-- **A row `n` of `X_k` with `n · (U_u x) + δ (n · u) ρ(x) = 0` for `u ∈ R_0` and all `x` is a multiple
of `ρ`** (`δ ≠ 0`, `corner D = 0`, `D` skew). -/
theorem row_rho_of_delta {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (hDc : S.D 0 (Fin.last w) = 0) {δ : K} (hδ : δ ≠ 0) (n : Fin (w + 1) → K)
    (hn : ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      n ⬝ᵥ (S.U u *ᵥ coeffVec w x) + δ * ((n ⬝ᵥ coeffVec w u) * (rhoRow w W ⬝ᵥ coeffVec w x)) = 0) :
    ∃ c : K, n = c • rhoRow w W := by
  classical
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  set f : Fin (w + 1) → K := (gram w W)⁻¹ *ᵥ n with hf
  have hnf : gram w W *ᵥ f = n := by
    rw [hf, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGu, Matrix.one_mulVec]
  set eL : Fin (w + 1) → K := Pi.single (Fin.last w) 1 with heL
  set F : K⟦X⟧ := ofVec w f with hF
  set g : Fin (w + 1) → K := S.D *ᵥ eL with hg
  set Gg : K⟦X⟧ := ofVec w g with hGg
  set W0 : K := constantCoeff W with hW0
  set z : Fin (w + 1) → K := mulMat w F *ᵥ g - f 0 • g + (δ * W0) • f with hz
  have hcF0 : coeff 0 F = f 0 := by
    have := coeff_ofVec_fin f 0
    simpa [hF] using this
  have hrL : rhoRow w W ⬝ᵥ eL = W0 := by
    simp [heL, dotProduct_single, rhoRow, hW0]
  -- the form identity at `x = e_w`
  have hform : ∀ u : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 → bilG W (coeffVec w u) z = 0 := by
    intro u hu
    have h1 := hn u (ofVec w eL) hu
    rw [← hnf, row_form_eq hW S f u (ofVec w eL), coeffVec_ofVec] at h1
    have hE : (mulMat w F * S.D - S.D * mulMat w F) *ᵥ eL = mulMat w F *ᵥ g - f 0 • g := by
      rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, mulMat_eLast,
        Matrix.mulVec_smul, hcF0]
    rw [hE, hrL] at h1
    have h2 : gram w W *ᵥ f ⬝ᵥ coeffVec w u = bilG W (coeffVec w u) f := by
      unfold bilG; rw [dotProduct_comm]
    rw [h2] at h1
    have h3 : bilG W (coeffVec w u) z = bilG W (coeffVec w u) (mulMat w F *ᵥ g - f 0 • g) +
        δ * W0 * bilG W (coeffVec w u) f := by
      unfold bilG
      rw [hz]
      simp only [Matrix.mulVec_add, dotProduct_add, Matrix.mulVec_smul, dotProduct_smul,
        smul_eq_mul]
    rw [h3]; linear_combination h1
  -- `z` is a multiple of `e_0`
  have hGz : gram w W *ᵥ z = (z (Fin.last w) * 0 + (gram w W *ᵥ z) (Fin.last w) / W0) • rhoRow w W := by
    have := vec_eq_smul_rho hW (gram w W *ᵥ z) (fun u hu => by
      have := hform (ofVec w u) (by rwa [coeffVec_ofVec])
      rw [coeffVec_ofVec] at this
      simpa [bilG] using this)
    simpa using this
  obtain ⟨c', hc'⟩ : ∃ c' : K, z = c' • e0 w := by
    refine ⟨(gram w W *ᵥ z) (Fin.last w) / W0, ?_⟩
    have h4 : gram w W *ᵥ z = gram w W *ᵥ (((gram w W *ᵥ z) (Fin.last w) / W0) • e0 w) := by
      rw [Matrix.mulVec_smul, gram_mulVec_e0]
      simpa using hGz
    have := congrArg (fun v => (gram w W)⁻¹ *ᵥ v) h4
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu] using this
  -- the series identity
  set A : K⟦X⟧ := Gg + PowerSeries.C (δ * W0) with hA
  set Fp : K⟦X⟧ := F - PowerSeries.C (f 0) with hFp
  have hg0 : coeff 0 Gg = 0 := by
    have := coeff_ofVec_fin g 0
    simp only [hGg]
    rw [show ((0 : Fin (w + 1)) : ℕ) = 0 from rfl] at this
    rw [this, hg, heL, Matrix.mulVec_single_one]
    simpa using hDc
  have hcA : constantCoeff A = δ * W0 := by
    have : constantCoeff A = coeff 0 Gg + δ * W0 := by simp [hA]
    rw [this, hg0, zero_add]
  have hcA' : constantCoeff A ≠ 0 := by rw [hcA]; exact mul_ne_zero hδ hW
  have hcFp : constantCoeff Fp = 0 := by
    have : constantCoeff Fp = coeff 0 F - f 0 := by simp [hFp]
    rw [this, hcF0, sub_self]
  have hAFp : A * Fp = Gg * F - PowerSeries.C (f 0) * Gg + PowerSeries.C (δ * W0) * F -
      PowerSeries.C (δ * W0 * f 0) := by
    simp only [hA, hFp, map_mul]; ring
  have hvec : coeffVec w (A * Fp) = z - (δ * W0 * f 0) • e0 w := by
    rw [hAFp, coeffVec_sub', coeffVec_add', coeffVec_sub', coeffVec_C_mul, coeffVec_C_mul,
      coeffVec_C, mul_comm Gg F, ← mulMat_mulVec F Gg, hz]
    simp only [hGg, hF, coeffVec_ofVec]
  have h0A : coeffVec w (A * Fp) = 0 := by
    have hc0 : coeffVec w (A * Fp) 0 = 0 := by
      simp [coeffVec_apply, hcA, hcFp]
    rw [hvec, hc'] at hc0 ⊢
    have : c' - δ * W0 * f 0 = 0 := by simpa [e0] using hc0
    rw [← sub_smul, this, zero_smul]
  have hFp0 : coeffVec w Fp = 0 := by
    have hinv := PowerSeries.inv_mul_cancel A hcA'
    have := mulMat_mulVec (m := w) A⁻¹ (A * Fp)
    rw [h0A, Matrix.mulVec_zero, ← mul_assoc, hinv, one_mul] at this
    exact this.symm
  have hfe : f = f 0 • e0 w := by
    ext i
    have := congrFun hFp0 i
    simp only [coeffVec_apply, hFp, map_sub, coeff_C, Pi.zero_apply] at this
    have hFi : coeff (i : ℕ) F = f i := by simpa [hF] using coeff_ofVec_fin f i
    rw [hFi] at this
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · have : (i : ℕ) ≠ 0 := fun h' => hi (Fin.ext (by simpa using h'))
      simp_all [e0, Pi.single_apply]
  refine ⟨f 0, ?_⟩
  rw [← hnf]
  have := congrArg (fun v => gram w W *ᵥ v) hfe
  simp only [Matrix.mulVec_smul, gram_mulVec_e0] at this
  exact this

theorem gram_mulVec_eLast {W : K⟦X⟧} :
    gram w W *ᵥ (Pi.single (Fin.last w) 1 : Fin (w + 1) → K) = constantCoeff W • e0 w := by
  ext i
  rw [Matrix.mulVec_single_one]
  simp only [Matrix.transpose_apply, gram, Matrix.of_apply, Pi.smul_apply, e0, Pi.single_apply,
    smul_eq_mul]
  by_cases h : i = 0
  · subst h; simp
  · have h1 : (i : ℕ) ≠ 0 := fun h' => h (Fin.ext (by simpa using h'))
    have h2 : ¬ ((i : ℕ) + w ≤ w) := by omega
    simp [h, h2]

/-- **The corner of the adjoint is the corner:** `(X^*)_{0,w} = X_{0,w}`. -/
theorem corner_adj_apply {W : K⟦X⟧} (hW : constantCoeff W ≠ 0) (X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) :
    adj (gram w W) X 0 (Fin.last w) = X 0 (Fin.last w) := by
  classical
  have hGu : IsUnit (gram w W).det := isUnit_det_gram hW
  set eL : Fin (w + 1) → K := Pi.single (Fin.last w) 1 with heL
  have hGi0 : (gram w W)⁻¹ *ᵥ e0 w = (constantCoeff W)⁻¹ • eL := by
    have h1 := congrArg (fun v => (gram w W)⁻¹ *ᵥ v) (gram_mulVec_eLast (w := w) (W := W))
    simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hGu, Matrix.one_mulVec,
      Matrix.mulVec_smul] at h1
    rw [← heL] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hW, one_smul]
  have hsym : ((gram w W)⁻¹)ᵀ = (gram w W)⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, gram_symm]
  have hcol : ∀ j, (gram w W)⁻¹ 0 j = (constantCoeff W)⁻¹ * eL j := by
    intro j
    have h3 := congrFun hGi0 j
    rw [e0, Matrix.mulVec_single_one] at h3
    simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul] at h3
    have h2 : (gram w W)⁻¹ 0 j = (gram w W)⁻¹ j 0 := by
      have := congrFun (congrFun hsym j) 0
      simpa [Matrix.transpose_apply] using this
    rw [h2, h3]
  have h1 : adj (gram w W) X 0 (Fin.last w) = (adj (gram w W) X *ᵥ eL) 0 := by
    rw [heL, Matrix.mulVec_single_one]; simp
  rw [h1]
  unfold adj
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, gram_mulVec_eLast, Matrix.mulVec_smul,
    Matrix.mulVec_smul]
  have hr : ((gram w W)⁻¹ *ᵥ (Xᵀ *ᵥ e0 w)) 0 = (constantCoeff W)⁻¹ * (Xᵀ *ᵥ e0 w) (Fin.last w) := by
    simp only [Matrix.mulVec, dotProduct, hcol, heL, Pi.single_apply]
    simp
  have hx : (Xᵀ *ᵥ e0 w) (Fin.last w) = X 0 (Fin.last w) := by
    rw [e0, Matrix.mulVec_single_one]; simp
  rw [Pi.smul_apply, hr, hx, smul_eq_mul, mul_inv_cancel_left₀ hW]

/-- **`corner D = 0` for a reference of zero corner.** -/
theorem corner_D_eq_zero {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (hA : S.A 0 (Fin.last w) = 0) : S.D 0 (Fin.last w) = 0 := by
  unfold HeadSplit.D HeadSplit.B
  rw [Matrix.sub_apply, corner_adj_apply hW, hA, sub_zero]

/-- **`π X_k u = 0` and `b_k = 0` from the `δ_s` term, without the centralizer statement.**  The
hypothesis `h` is the identity `X_k U_u x + δ_s (X_k u) ρ(x) ≡ 0` of `eq:transverse` at `(j, d) = (s, 1)`
with `X_1 = 0`, on the rows other than the first, for `u ∈ R_0` and every `x`. -/
theorem neighbors_step_delta {W : K⟦X⟧} {M : ℕ} (hW : constantCoeff W ≠ 0) (S : HeadSplit w W M)
    (hDc : S.D 0 (Fin.last w) = 0) {δ : K} (hδ : δ ≠ 0)
    (Xk : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (h : ∀ u x : K⟦X⟧, rhoRow w W ⬝ᵥ coeffVec w u = 0 →
      ∀ i : Fin (w + 1), i ≠ 0 →
        (Xk *ᵥ (S.U u *ᵥ coeffVec w x)) i +
          δ * ((Xk *ᵥ coeffVec w u) i * (rhoRow w W ⬝ᵥ coeffVec w x)) = 0)
    (u : K⟦X⟧) (hu : rhoRow w W ⬝ᵥ coeffVec w u = 0) :
    (∀ i : Fin (w + 1), i ≠ 0 → (Xk *ᵥ coeffVec w u) i = 0) ∧
      rhoRow w W ⬝ᵥ (mulMat w u *ᵥ (Xk *ᵥ coeffVec w u)) = 0 := by
  have hrow : ∀ i : Fin (w + 1), i ≠ 0 → (Xk *ᵥ coeffVec w u) i = 0 := by
    intro i hi
    set n : Fin (w + 1) → K := fun j => Xk i j with hn
    obtain ⟨c, hc⟩ := row_rho_of_delta hW S hDc hδ n (fun u' x' hu' => by
      have := h u' x' hu' i hi
      simpa [Matrix.mulVec, hn] using this)
    have h2 : (Xk *ᵥ coeffVec w u) i = n ⬝ᵥ coeffVec w u := by simp [Matrix.mulVec, hn]
    rw [h2, hc, smul_dotProduct, hu, smul_zero]
  refine ⟨hrow, ?_⟩
  have hv : Xk *ᵥ coeffVec w u = (Xk *ᵥ coeffVec w u) 0 • e0 w := by
    funext i
    by_cases hi : i = 0
    · subst hi; simp [e0]
    · simp [hrow i hi, e0, Pi.single_apply, hi]
  rw [hv, Matrix.mulVec_smul, mulMat_mulVec_e0, dotProduct_smul, hu, smul_zero]

end SkewRestorationClock.Operators
