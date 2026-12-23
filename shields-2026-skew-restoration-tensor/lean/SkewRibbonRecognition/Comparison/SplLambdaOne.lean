-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SplLambdaOne.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SplLambdaOne.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SplLambdaOne.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplOrderOne
import SkewRibbonRecognition.Endpoints.ChartZeroOrd

/-!
# The order-one extended row record

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:endpoint-splice`, `ph:P-borders`: for
an ordinary finer with contacts `(s, t) = (v, 0)` and every integer `b`,
`[u¹] Λ_b = -cf_b` (`lambda_order_one_ordinary`), with `Λ_b = u^{⌊b/r⌋} Λ_{b mod r}` the extended
row record and `cf` the left coframe of `J`.  At an outside numerator row `i` of the endpoint
identity (`b = i - δ`) this is the first response `F_{1,P_i} = -(C_J)_{K-i}`.  The cases are the
order-one native-row formula (`leftRecord_order_one_ordinary_det`), the order-zero formula
(`leftRecord_zero_ordinary_det`) for `r ≤ b < 2r`, and the vanishing of both sides elsewhere.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints Matrix

section Lam

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)

omit hph in
theorem cfK_eq_zero_of_not_mem {n : ℕ} (P : Profile n) (x : ℤ)
    (hx : ∀ i, P.xi i ≠ x) : cfK hk P x = 0 := by
  classical
  unfold cfK
  rw [if_neg (fun h => hx 0 h.symm), dif_neg]
  rintro ⟨j, hj⟩
  exact hx _ hj

include hμ hW hca hph hneg

set_option maxHeartbeats 1600000 in
/-- **`[u¹] Λ_b = -cf_b`** for the extended row record of an ordinary finer with contacts `(v, 0)`. -/
theorem lambda_order_one_ordinary_det (ht : t = 0) (hsv : s = μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hBi : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (h0 : (blockZero hk B₀ C₀).det ≠ 0)
    (hdetT : (jtK hk (properRows (cellProfile μ.E).2.rotate)
      (properCols (cellProfile μ.E).2.rotate)).det ≠ 0)
    (b : ℤ) :
    PowerSeries.coeff 1 (lambdaSeries hk μ.period.toNat s B₀ C₀ b)
      = -cfK hk (cellProfile μ.E).2 b := by
  classical
  obtain ⟨hs1, hsv', ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hN : (cellProfile μ.E).2.xi 0 = (μ.period : ℤ) + μ.width := by
    have := span_eq_xi_zero hμ.1.1
    rw [← this]; exact hsp
  have hcf0 : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) = 1 := by
    rw [hsv, ← hN]; exact cfK_xi_zero _ _
  have hmemX : ∀ x : ℤ, (∃ i, (cellProfile μ.E).2.xi i = x) ↔ x ∈ betaX μ.E := fun x =>
    Endpoints.mem_betaX_iff.symm
  have hcfne : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0 := by rw [hcf0]; exact one_ne_zero
  have hnotX : ∀ x : ℤ, (∀ i, (cellProfile μ.E).2.xi i ≠ x) → cfK hk (cellProfile μ.E).2 x = 0 :=
    fun x hx => cfK_eq_zero_of_not_mem hk _ x hx
  have hnotmem : ∀ x : ℤ, x ∉ betaX μ.E → cfK hk (cellProfile μ.E).2 x = 0 := fun x hx =>
    hnotX x (fun i hi => hx (Endpoints.mem_betaX_iff.mpr ⟨i, hi⟩))
  have hrowX : ∀ m : ℤ, (∃ b', B₀ b' = m) → m ∈ betaX μ.E ∧ 0 < m ∧ m < μ.period := by
    rintro m ⟨b', rfl⟩
    exact (hB _).1 (Finset.mem_image_of_mem _ (Finset.mem_univ b'))
  have hnatX : ∀ m : ℤ, m ∈ betaX μ.E → 0 < m → m < μ.period → ∃ b', B₀ b' = m := by
    intro m hm h1 h2
    obtain ⟨b', -, hb'⟩ := Finset.mem_image.1 ((hB m).2 ⟨hm, h1, h2⟩)
    exact ⟨b', hb'⟩
  -- the cofactor at `r + m` vanishes unless `m` is a mark row
  have hcfhigh : ∀ m : ℤ, 0 ≤ m → m < μ.period → m ≠ s →
      (¬ (m ∈ betaX μ.E ∧ m ≤ μ.width)) → cfK hk (cellProfile μ.E).2 (μ.period + m) = 0 := by
    intro m hm0 hmr hms hnm
    apply hnotmem
    intro hx
    by_cases hmpos : 0 < m
    · obtain ⟨w, hw, hwe⟩ := hXhigh _ hx (by omega)
      have : w = m := by omega
      subst this
      rcases mem_ordMarkRows.1 hw with h | h
      · exact hms h
      · exact hnm h
    · have : m = 0 := by omega
      subst this
      exact hXr (by simpa using hx)
  have base0 : ∀ m : ℤ, 0 ≤ m → m < μ.period →
      PowerSeries.coeff 0 (lambdaBase hk μ.period.toNat s B₀ C₀ m)
        = -cfK hk (cellProfile μ.E).2 (μ.period + m) := by
    intro m hm0 hmr
    unfold lambdaBase
    by_cases hms : m = s
    · subst hms
      rw [if_pos rfl, hcf0]; simp
    · rw [if_neg hms]
      unfold rowRecordAt
      by_cases hex : ∃ b', B₀ b' = m
      · rw [dif_pos hex]
        have hz := leftRecord_zero_ordinary_det hk hneg hμ hW hca hph B₀ C₀ hBi hCi hB hC h0
          hdetT hcfne hex.choose
        rw [hex.choose_spec, hcf0] at hz
        rw [hz]
        by_cases hmv : m ≤ μ.width
        · rw [if_pos hmv]; ring
        · rw [if_neg hmv, hcfhigh m hm0 hmr hms (fun h => hmv h.2)]; simp
      · rw [dif_neg hex, map_zero]
        have : ¬ (m ∈ betaX μ.E ∧ m ≤ μ.width) := by
          rintro ⟨hx, -⟩
          have hm1 : 0 < m := hXlow m hx
          exact hex (hnatX m hx hm1 hmr)
        rw [hcfhigh m hm0 hmr hms this]; simp
  have base1 : ∀ m : ℤ, 0 ≤ m → m < μ.period →
      PowerSeries.coeff 1 (lambdaBase hk μ.period.toNat s B₀ C₀ m)
        = -cfK hk (cellProfile μ.E).2 m := by
    intro m hm0 hmr
    unfold lambdaBase
    by_cases hms : m = s
    · subst hms
      rw [if_pos rfl, hnotmem _ hsX]; simp
    · rw [if_neg hms]
      unfold rowRecordAt
      by_cases hex : ∃ b', B₀ b' = m
      · rw [dif_pos hex]
        have hz := leftRecord_order_one_ordinary_det hk hneg hμ hW hca hph ht B₀ C₀ hBi hCi hB hC
          h0 hdetT hcfne hex.choose
        rw [hex.choose_spec, hcf0, div_one] at hz
        exact hz
      · rw [dif_neg hex, map_zero, hnotmem m (fun hx => hex (hnatX m hx (hXlow m hx) hmr))]
        simp
  -- the main statement
  unfold lambdaSeries
  by_cases hb : b < 0
  · rw [if_pos hb, map_zero, hnotmem b (fun hx => by have := hXlow b hx; omega)]; simp
  · rw [if_neg hb]
    set q : ℕ := (b / (μ.period.toNat : ℤ)).toNat with hq
    set m : ℤ := b % (μ.period.toNat : ℤ) with hm
    have hrpos : (0 : ℤ) < μ.period.toNat := by omega
    have hm0 : 0 ≤ m := Int.emod_nonneg _ hrpos.ne'
    have hmr : m < μ.period := by rw [← hrz]; exact Int.emod_lt_of_pos _ hrpos
    have hbq : b = (q : ℤ) * μ.period.toNat + m := by
      have h1 : (q : ℤ) = b / (μ.period.toNat : ℤ) :=
        Int.toNat_of_nonneg (Int.ediv_nonneg (by omega) hrpos.le)
      rw [h1]
      have := Int.emod_def b (μ.period.toNat : ℤ)
      linarith [mul_comm (b / (μ.period.toNat : ℤ)) (μ.period.toNat : ℤ)]
    rw [PowerSeries.coeff_X_pow_mul']
    rcases Nat.lt_or_ge q 2 with hq2 | hq2
    · interval_cases q
      · simp only [Nat.zero_le, if_true, Nat.sub_zero]
        have : b = m := by rw [hbq]; simp
        rw [this]; exact base1 m hm0 hmr
      · simp only [le_refl, if_true, Nat.sub_self]
        have : b = μ.period + m := by rw [hbq]; push_cast; rw [hrz]; ring
        rw [this]; exact base0 m hm0 hmr
    · rw [if_neg (by omega), hnotmem b (fun hx => ?_)]
      · simp
      · obtain ⟨i, hi⟩ := Endpoints.mem_betaX_iff.mp hx
        have h1 : (cellProfile μ.E).2.xi i ≤ (cellProfile μ.E).2.xi 0 :=
          (cellProfile μ.E).2.xi_strictAnti.antitone (Fin.zero_le i)
        have h2 : (2 : ℤ) * μ.period.toNat ≤ (q : ℤ) * μ.period.toNat := by
          have : (2 : ℤ) ≤ q := by exact_mod_cast hq2
          nlinarith
        omega

end Lam

section Lam2

variable {K : Type*} [Field K] (hk : ℤ → K) (hneg : ∀ m < 0, hk m = 0)
  (hdetK : ∀ {k : ℕ} {ξ ζ : Fin k → ℤ}, StrictAnti ξ → StrictAnti ζ → (∀ i, ζ i ≤ ξ i) →
    (jtK hk ξ ζ).det ≠ 0)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph hdetK hneg

/-- **`[u¹] Λ_b = -cf_b`** for the extended row record of an ordinary finer with contacts `(v, 0)`,
over letters with every `jtK` determinant nonzero. -/
theorem lambda_order_one_ordinary (ht : t = 0) (hsv : s = μ.width) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hBi : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (b : ℤ) :
    PowerSeries.coeff 1 (lambdaSeries hk μ.period.toNat s B₀ C₀ b)
      = -cfK hk (cellProfile μ.E).2 b :=
  lambda_order_one_ordinary_det hk hneg hμ hW hca hph ht hsv B₀ C₀ hBi hCi hB hC
    (ordinary_blockZero_det_ne_zero_gen hk hdetK hμ hW hca hph B₀ C₀ hBi hCi hB hC)
    (hdetK (properRows_strictAnti _) (properCols_strictAnti _)
      (fun i => (cellProfile μ.E).2.rotate.zeta_le_xi_succ i)) b

end Lam2

end SkewRibbonRecognition
