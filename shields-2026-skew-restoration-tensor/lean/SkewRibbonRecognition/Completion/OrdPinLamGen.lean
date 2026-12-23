-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/OrdPinLamGen.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/OrdPinLamGen.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/OrdPinLamGen.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.SplLambdaOne
import SkewRibbonRecognition.Completion.JNeutralFromHR
import SkewRibbonRecognition.Completion.OrdPinEntry3

/-!
# The extended row record at general phases

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:first-response`: for an ordinary finer
with arbitrary phases `(s, t)`, `[u¹] Λ_b = -cf_b / cf_{r+s}`, given the first and zeroth order
left records.  At the neutral alphabet the records come from `J_neutral_left_record_*_of_inputs`.

* `lambda_order_one_general`, `landingF₁N_inl_general`.

Hypotheses: `DualDetInputs` and `cf_{r+s} ≠ 0` of the neutral alphabet.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewRibbonRecognition.Comparison Endpoints Matrix

section Lam

variable {K : Type*} [Field K] (hk : ℤ → K)
variable {μ : MarkedInner} {s t : ℤ}
variable (hμ : μ.IsLegal) (hW : μ.W.Nonempty) (hca : μ.case = .a) (hph : μ.IsPhases s t)
include hμ hW hca hph

theorem lambda_order_one_general {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (hBi : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hB : ∀ x, x ∈ Finset.univ.image B₀ ↔ x ∈ betaX μ.E ∧ 0 < x ∧ x < μ.period)
    (hC : ∀ y, y ∈ Finset.univ.image C₀ ↔ y ∈ betaY μ.E ∧ 0 ≤ y ∧ y < μ.period ∧ y ≠ t)
    (hcfne : cfK hk (cellProfile μ.E).2 ((μ.period : ℤ) + s) ≠ 0)
    (hL1 : ∀ b, PowerSeries.coeff 1 (Comparison.leftRecord hk μ.period.toNat s B₀ C₀ b) =
      -cfK hk (cellProfile μ.E).2 (B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s))
    (hL0 : ∀ b, PowerSeries.coeff 0 (Comparison.leftRecord hk μ.period.toNat s B₀ C₀ b) =
      if B₀ b ≤ μ.width then
        -cfK hk (cellProfile μ.E).2 (μ.period + B₀ b) / cfK hk (cellProfile μ.E).2 (μ.period + s)
      else 0)
    (b : ℤ) :
    PowerSeries.coeff 1 (Comparison.lambdaSeries hk μ.period.toNat s B₀ C₀ b)
      = -cfK hk (cellProfile μ.E).2 b / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
  classical
  obtain ⟨hs1, hsv', ht0, htv, hv1, hvr, hsp, -⟩ := ordWords hμ hW hca hph
  obtain ⟨hXlow, hXr, hsX, hXhigh, hWX⟩ := ordinary_row_flag hμ hW hca hph
  have hrz : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg (by omega)
  have hN : (cellProfile μ.E).2.xi 0 = (μ.period : ℤ) + μ.width := by
    have := span_eq_xi_zero hμ.1.1
    rw [← this]; exact hsp
  have hmemX : ∀ x : ℤ, (∃ i, (cellProfile μ.E).2.xi i = x) ↔ x ∈ betaX μ.E := fun x =>
    Endpoints.mem_betaX_iff.symm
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
      PowerSeries.coeff 0 (Comparison.lambdaBase hk μ.period.toNat s B₀ C₀ m)
        = -cfK hk (cellProfile μ.E).2 (μ.period + m) / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
    intro m hm0 hmr
    unfold lambdaBase
    by_cases hms : m = s
    · subst hms
      rw [if_pos rfl, neg_div, div_self hcfne]; simp
    · rw [if_neg hms]
      unfold rowRecordAt
      by_cases hex : ∃ b', B₀ b' = m
      · rw [dif_pos hex, hL0, hex.choose_spec]
        by_cases hmv : m ≤ μ.width
        · rw [if_pos hmv]
        · rw [if_neg hmv, hcfhigh m hm0 hmr hms (fun h => hmv h.2)]; simp
      · rw [dif_neg hex, map_zero]
        have : ¬ (m ∈ betaX μ.E ∧ m ≤ μ.width) := by
          rintro ⟨hx, -⟩
          have hm1 : 0 < m := hXlow m hx
          exact hex (hnatX m hx hm1 hmr)
        rw [hcfhigh m hm0 hmr hms this]; simp
  have base1 : ∀ m : ℤ, 0 ≤ m → m < μ.period →
      PowerSeries.coeff 1 (Comparison.lambdaBase hk μ.period.toNat s B₀ C₀ m)
        = -cfK hk (cellProfile μ.E).2 m / cfK hk (cellProfile μ.E).2 (μ.period + s) := by
    intro m hm0 hmr
    unfold lambdaBase
    by_cases hms : m = s
    · subst hms
      rw [if_pos rfl, hnotmem _ hsX]; simp
    · rw [if_neg hms]
      unfold rowRecordAt
      by_cases hex : ∃ b', B₀ b' = m
      · rw [dif_pos hex, hL1, hex.choose_spec]
      · rw [dif_neg hex, map_zero, hnotmem m (fun hx => hex (hnatX m hx (hXlow m hx) hmr))]
        simp
  -- the main statement
  unfold Comparison.lambdaSeries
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

variable {L : LandingData}

/-- **The numerator entry of the neutral first response at general phases**:
`F₁N(p) = -cf_{p-δ} / cf_{r+s}`. -/
theorem landingF₁N_inl_general (hW : L.μ.W.Nonempty) {s t : ℕ} (hca : L.μ.case = .a)
    (hph : L.μ.IsPhases (s : ℤ) (t : ℤ)) (hin : DualDetInputs hW s t)
    (hcf : cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 ((L.μ.period : ℤ) + s) ≠ 0)
    (σ : Fin (landingRows L).card) (p : OutsideP L.μ.E L.μ.width) :
    landingF₁N L s t σ (.inl p) =
      -cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (p.val - L.δ) /
        cfK (neutralAlphabet L s t) (cellProfile L.μ.E).2 (L.μ.period + s) := by
  obtain ⟨hBi, hCi, hB, hC⟩ := landing_list_flags hca hW hph
  rw [landingF₁N_inl]
  simp only [Int.toNat_natCast] at hBi hCi hB hC
  exact lambda_order_one_general (neutralAlphabet L s t) L.legal hW hca hph _ _ hBi hCi hB hC hcf
    (J_neutral_left_record_one_of_inputs hca hW hph _ _ hBi hCi hB hC hin hcf)
    (J_neutral_left_record_zero_of_inputs hca hW hph _ _ hBi hCi hB hC hin hcf) _

end SkewRibbonRecognition
