-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/LetterTransfer.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/LetterTransfer.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/LetterTransfer.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Cofaces.InverseCoeff

/-!
# Transfer of the native response through a specialization of the letters

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:mixed-native`, the row reader): the nonvanishing of the
one-period response, proved over the fraction field of `Λ` (`native_response_ne_zero`), holds over
any field whose letters specialize to those of `Λ`.

Let `R` be a commutative ring with letters `h_R : ℤ → R`, embedded in a field `K` by an injective
`f`, and let `φ : R → Frac Λ` send `h_R(n)` to `h_n` for `n < 2r`.  Every determinant, adjugate
entry and first-order inverse entry of the one-period blocks is a polynomial in the letters below
`2r`, so it maps under `f` to the `K`-quantity and under `φ` to the `Λ`-quantity; a nonzero image
under `φ` forces a nonzero element of `R`, hence a nonzero image under `f`.

* `det_ne_zero_of_spec`, `inv_entry_ne_zero_of_spec`, `first_order_ne_zero_of_spec`: the three
  transfers for matrices over `R`.
* `ellResp`: the one-period response of the mixed row record `ℓ = e_σ^T D(u)^{-1}` over any field:
  `[u^1] ℓ_x` at a native row `x`, `[u^0] ℓ_{x-r}` at `x = r + b`, and `0` elsewhere.
* `ellResp_ne_zero_of_spec`: `hsupp` of `native_closures_of_row_reader` for `ellResp` over `K`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

theorem det_map_eq {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) : (A.map g).det = g A.det :=
  (RingHom.map_det g A).symm

theorem adjugate_map_eq {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) {k : ℕ}
    (A : Matrix (Fin k) (Fin k) R) : adjugate (A.map g) = (adjugate A).map g :=
  (RingHom.map_adjugate g A).symm

theorem first_order_map {R L : Type*} [CommRing R] [Field L] (g : R →+* L) {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) R) (σ β : Fin k) :
    ((A.map g)⁻¹ * B.map g * (A.map g)⁻¹) σ β =
      ((A.map g).det)⁻¹ * ((A.map g).det)⁻¹ * g ((adjugate A * B * adjugate A) σ β) := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', adjugate_map_eq, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, ← Matrix.map_mul, ← Matrix.map_mul, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, Matrix.map_apply]
  ring

section Spec

variable {R : Type*} [CommRing R] {K F : Type*} [Field K] [Field F] (f : R →+* K)
  (hf : Function.Injective f) (φ : R →+* F) {k : ℕ}
include hf

theorem det_ne_zero_of_spec (A : Matrix (Fin k) (Fin k) R) (h : (A.map φ).det ≠ 0) :
    (A.map f).det ≠ 0 := by
  rw [det_map_eq] at h ⊢
  intro h0
  apply h
  rw [(map_eq_zero_iff f hf).mp h0, map_zero]

omit hf in
theorem inv_eq_adj {L : Type*} [Field L] (A : Matrix (Fin k) (Fin k) L) :
    A⁻¹ = (A.det)⁻¹ • adjugate A := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv']

theorem inv_entry_ne_zero_of_spec (A : Matrix (Fin k) (Fin k) R) (σ β : Fin k)
    (h : (A.map φ)⁻¹ σ β ≠ 0) : (A.map f)⁻¹ σ β ≠ 0 := by
  have hdF : (A.map φ).det ≠ 0 := fun h0 => h (by simp [inv_eq_adj, h0])
  have hdK := det_ne_zero_of_spec f hf φ A hdF
  rw [inv_eq_adj, Matrix.smul_apply, smul_eq_mul] at h ⊢
  refine mul_ne_zero (inv_ne_zero hdK) ?_
  have hF := right_ne_zero_of_mul h
  rw [adjugate_map_eq, map_apply] at hF ⊢
  intro h0
  exact hF (by rw [(map_eq_zero_iff f hf).mp h0, map_zero])

theorem first_order_ne_zero_of_spec (A B : Matrix (Fin k) (Fin k) R) (σ β : Fin k)
    (hd : (A.map φ).det ≠ 0) (h : ((A.map φ)⁻¹ * B.map φ * (A.map φ)⁻¹) σ β ≠ 0) :
    ((A.map f)⁻¹ * B.map f * (A.map f)⁻¹) σ β ≠ 0 := by
  have hdK := det_ne_zero_of_spec f hf φ A hd
  rw [first_order_map φ A B σ β] at h
  rw [first_order_map f A B σ β]
  refine mul_ne_zero (mul_ne_zero (inv_ne_zero hdK) (inv_ne_zero hdK)) ?_
  have hF := right_ne_zero_of_mul h
  intro h0
  exact hF (by rw [(map_eq_zero_iff f hf).mp h0, map_zero])

end Spec

/-! ### The response over any field -/

/-- The one-period response of the mixed row record over any field: `[u^1] ℓ_x` at a native row
`x`, `[u^0] ℓ_{x-r}` at `x = r + b`, and `0` elsewhere. -/
noncomputable def ellResp {K : Type*} [Field K] (h : ℤ → K) (r : ℕ) {k : ℕ} (ρ κ : Fin k → ℤ)
    (σ : Fin k) (x : ℤ) : K := by
  classical
  exact if hx : ∃ i, ρ i = x then PowerSeries.coeff 1 (mixedEll h r ρ κ σ hx.choose)
    else if hb : ∃ i, ρ i = x - r then PowerSeries.coeff 0 (mixedEll h r ρ κ σ hb.choose) else 0

/-- `jtF` is `jtG` at the letters of `Λ`. -/
theorem jtF_eq_jtG {k : ℕ} (ξ ζ : Fin k → ℤ) :
    jtF ξ ζ = jtG (fun n => algebraMap Lambda (FractionRing Lambda) (hh n)) ξ ζ := by
  ext i j; simp [jtF, jtG, SkewGluing.jtMatrix]

/-- The letters' Jacobi–Trudi matrix over `R`. -/
def jtR {R : Type*} (hR : ℤ → R) {k : ℕ} (ξ ζ : Fin k → ℤ) : Matrix (Fin k) (Fin k) R :=
  Matrix.of fun i j => hR (ξ i - ζ j)

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **`hsupp` over any field whose letters specialize to `Λ`.**  Let `ρ`, `κ` list the native rows
and columns, `κ σ = s`, and let `h_R : ℤ → R` be letters in a commutative ring, with
`f : R → K` injective into a field and `φ : R → Frac Λ` sending `h_R(n)` to `h_n` for every
`n < 2r`.  Then the response `ellResp (f ∘ h_R)` is nonzero at every actual row `x < N_J`. -/
theorem ellResp_ne_zero_of_spec {R : Type*} [CommRing R] {K : Type*} [Field K] (f : R →+* K)
    (hf : Function.Injective f) (φ : R →+* FractionRing Lambda) (hR : ℤ → R)
    (hφ : ∀ n : ℤ, n < 2 * μ.period → φ (hR n) = algebraMap Lambda (FractionRing Lambda) (hh n))
    {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
    (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y)
    {σ : Fin k} (hσ : κ σ = s) :
    ∀ x ∈ betaX μ.E, x < (span μ.E : ℤ) →
      ellResp (fun n => f (hR n)) μ.period.toNat ρ κ σ x ≠ 0 := by
  classical
  intro x hx hxN
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrN : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hJ : IsConnectedSkew μ.E := hl.1.1
  have hρr : ∀ i, 0 < ρ i ∧ ρ i < μ.period := fun i => by
    have := (hρ (ρ i)).mpr ⟨i, rfl⟩
    unfold nativeRows at this
    rw [Finset.mem_filter, mem_betaX_iff_Xw hJ] at this
    exact ⟨by omega, this.2⟩
  have hκ0 : ∀ j, 0 ≤ κ j := fun j => by
    have := (hκ (κ j)).mpr ⟨j, rfl⟩
    unfold nativeCols at this
    have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase this)).1
    rw [mem_betaY_iff_Yw hJ] at this
    exact this.1
  -- the matrices over `R`, `K` and `Frac Λ`
  have eK : ∀ (d : ℤ), jtG (fun n => f (hR n)) (fun i => d + ρ i) κ =
      (jtR hR (fun i => d + ρ i) κ).map f := fun d => by ext i j; simp [jtG, jtR]
  have eK0 : jtG (fun n => f (hR n)) ρ κ = (jtR hR ρ κ).map f := by ext i j; simp [jtG, jtR]
  have eF : ∀ d : ℤ, d ≤ μ.period →
      (jtR hR (fun i => d + ρ i) κ).map φ = jtF (fun i => d + ρ i) κ := fun d hd => by
    ext i j
    simp only [jtR, Matrix.map_apply, Matrix.of_apply, jtF, SkewGluing.jtMatrix]
    exact hφ _ (by have := hρr i; have := hκ0 j; omega)
  have eF0 : (jtR hR ρ κ).map φ = jtF ρ κ := by
    have := eF 0 (by omega); simpa only [zero_add] using this
  have hdF : ∀ i : Fin k, (jtF ρ κ).det ≠ 0 := fun i h0 => by
    have := native_first_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ σ i
    rw [inv_eq_adj (jtF ρ κ), h0, _root_.inv_zero, zero_smul,
      Matrix.zero_mul, Matrix.zero_mul] at this
    exact this rfl
  have hdR : ∀ i : Fin k, ((jtR hR ρ κ).map φ).det ≠ 0 := fun i => by rw [eF0]; exact hdF i
  have hdK : ∀ i : Fin k, (jtG (fun n => f (hR n)) ρ κ).det ≠ 0 := fun i => by
    rw [eK0]; exact det_ne_zero_of_spec f hf φ _ (hdR i)
  unfold ellResp
  by_cases hxr : x < μ.period
  · have hex : ∃ i, ρ i = x := (hρ x).mp (Finset.mem_filter.mpr ⟨hx, hxr⟩)
    rw [dite_eq_left hex, mixedEll_coeff_one _ _ _ _ _ _ (hdK hex.choose), neg_ne_zero, eK0,
      hrN, eK]
    refine first_order_ne_zero_of_spec f hf φ _ _ _ _ (hdR hex.choose) ?_
    rw [eF0, eF _ le_rfl]
    exact native_first_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ σ _
  · have hnx : ¬ ∃ i, ρ i = x := fun ⟨i, hi⟩ => by have := hρr i; omega
    rw [dite_eq_right hnx]
    have hnar := hl.2.2.1
    unfold MarkedInner.IsNarrow at hnar
    rw [mem_betaX_iff_Xw hJ] at hx
    have hb0 : 0 ≤ x - μ.period := by omega
    have hbv : x - μ.period < μ.width := by omega
    have hXb := mixed_Xw_high hl hc hph hb0 hbv.le
    rw [show μ.period + (x - μ.period) = x by ring, hx.2.2] at hXb
    have hb1 : 1 ≤ x - μ.period := by
      by_contra h
      have : x - μ.period = 0 := by omega
      rw [this, Xw_zero] at hXb; omega
    have hbmem : x - μ.period ∈ nativeRows μ :=
      Finset.mem_filter.mpr ⟨(mem_betaX_iff_Xw hJ _).mpr ⟨hb1, by omega, hXb.symm⟩, by omega⟩
    have hex : ∃ i, ρ i = x - ((μ.period.toNat : ℕ) : ℤ) := by rw [hrN]; exact (hρ _).mp hbmem
    rw [dite_eq_left hex, mixedEll_coeff_zero _ _ _ _ _ _ (hdK hex.choose), eK0]
    refine inv_entry_ne_zero_of_spec f hf φ _ _ _ ?_
    rw [eF0]
    exact native_zero_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ hσ
      (by rw [hex.choose_spec, hrN]; exact hbv)

end Actual

end SkewRibbonRecognition
