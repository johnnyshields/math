-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosGlobal2.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosGlobal2.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosGlobal2.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosGlobal

/-!
# The cap column against the native rows of a positive finer

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width" (`rt:self-global-records`): the cap `Z` with `[H Z]_b = [b = s]` for
`b ∈ X_W ∖ {v}` solves the native system at the native rows `ρ ∈ I_M`, up to the value
`θ = [H Z]_v` at the flag row `M r + v` (`pos_cap_native`), and `[H Z]_s = 1` (`pos_cap_s`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

section posCapRows

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t)
  (hW : μ.W.Nonempty)

include hl hc hph hW

/-- A residue `u < v` of `B₀` is a row of `X_W ∖ {v, s}`: the cap is orthogonal to it. -/
theorem pos_cap_residue (Zp : ℕ → FractionRing Lambda)
    (hZrows : ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
      ∑ k ∈ range μ.width, hΛ (b - k) * Zp k = if b = s then 1 else 0)
    {u : ℕ} (hu : u ∈ posB0 μ) (huv : u < μ.width) :
    ∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((u : ℤ) - k) = 0 := by
  obtain ⟨x, hx, hxu⟩ := (posB0_mem_iff hl hc hph hW u).1 hu
  have hd := ordinaryNativeData hl hc hph hW
  obtain ⟨hbp, -, -⟩ := posB0_facts hl hc hph hW
  have hu1 := (hbp u hu).1
  have hxpos : x = (u : ℤ) := by
    have h0 : 1 ≤ x := by
      rcases Finset.mem_union.1 hx with h | h
      · exact ((mem_betaX_iff_Xw hl.1.1 x).1 (Finset.mem_filter.1 h).1).1
      · exact ((mem_betaX_iff_Xw hl.1.1 x).1 (Finset.mem_filter.1 h).1).1
    omega
  have hxp : x ∈ cutBp μ := by
    rcases Finset.mem_union.1 hx with h | h
    · exact h
    · exfalso
      have := (hd.hm x h).1
      omega
  obtain ⟨hs0, hs', hsp, -, -, -⟩ := eHyps hl hc hph hW
  have hxs : x ≠ s := fun h => hsp (h ▸ hxp)
  have hxW : x ∈ (betaX μ.W).erase (μ.width : ℤ) := by
    rw [Finset.mem_erase, pivot_betaX_W hl hc hph hW]
    exact ⟨by omega, Finset.mem_insert_of_mem hxp⟩
  have := hZrows x hxW
  rw [if_neg hxs] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hxpos, hpt_eq hl hc hph hW, mul_comm]

/-- The cap against the native rows. -/
theorem pos_cap_native (Zp : ℕ → FractionRing Lambda)
    (hZrows : ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
      ∑ k ∈ range μ.width, hΛ (b - k) * Zp k = if b = s then 1 else 0)
    {M : ℕ} {R Cl : Finset ℤ}
    (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((μ.period.toNat * M + μ.width : ℕ) : ℤ) ∧
      (e % μ.period.toNat).toNat ∈ posB0 μ)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((μ.period.toNat * M + μ.width : ℕ) : ℤ) ∧
      (e % μ.period.toNat).toNat ∈ posC0 μ t)
    (hZsupp : ∀ k, Zp k ≠ 0 → k ∈ posC0 μ t ∧ k < μ.width) :
    ∀ ρ ∈ R, ∑ κ ∈ Cl, Hl (fun n : ℕ => hΛK (n : ℤ)) (ρ - κ) *
        posZs μ.period.toNat M μ.width Zp κ =
      (∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) ((μ.width : ℤ) - k)) *
        (if ρ = ((μ.period.toNat * M + μ.width : ℕ) : ℤ) then 1 else 0) := by
  intro ρ hρ
  obtain ⟨hr, hsp⟩ := period_span hl
  have hd := ordinaryNativeData hl hc hph hW
  have hrpos : 0 < μ.period.toNat := by omega
  have hr' : (0 : ℤ) < μ.period.toNat := by exact_mod_cast hrpos
  have hvr : μ.width < μ.period.toNat := by have := hd.hv; omega
  have hZ : ∀ k ∈ range μ.width, Zp k ≠ 0 → k ∈ posC0 μ t := fun k _ hk => (hZsupp k hk).1
  rw [sum_posZs hCl hrpos hvr hZ (fun κ => Hl (fun n : ℕ => hΛK (n : ℤ)) (ρ - κ))]
  obtain ⟨h0, h1, h2⟩ := (hR ρ).1 hρ
  set r := μ.period.toNat with hrdef
  have hm0 : 0 ≤ ρ % r := Int.emod_nonneg _ hr'.ne'
  have hmr : ρ % r < r := Int.emod_lt_of_pos _ hr'
  have hq := Int.emod_add_mul_ediv ρ r
  set u := (ρ % r).toNat with hu
  have hun : (u : ℤ) = ρ % r := Int.toNat_of_nonneg hm0
  have hbp := (posB0_facts hl hc hph hW).1 u h2
  -- compare the quotient with M
  by_cases hj : ρ / r < M
  · -- rows below the cap: every term has a negative index
    have hjM : ρ / r + 1 ≤ M := by omega
    have hlt : ∀ k ∈ range μ.width, ρ - ((M : ℤ) * r + k) < 0 := by
      intro k hk
      have : ((ρ / r : ℤ) + 1) * r ≤ M * r := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hjM) hr'.le
      have hk0 : (0 : ℤ) ≤ k := by positivity
      nlinarith
    have hne : ρ ≠ ((r * M + μ.width : ℕ) : ℤ) := by
      intro h
      have : ((ρ / r : ℤ) + 1) * r ≤ M * r := by
        apply mul_le_mul_of_nonneg_right (by exact_mod_cast hjM) hr'.le
      push_cast at h
      nlinarith [(by exact_mod_cast hvr : (μ.width : ℤ) < r)]
    rw [if_neg hne, mul_zero]
    exact Finset.sum_eq_zero fun k hk => by rw [Hl_neg _ (hlt k hk), mul_zero]
  · have hMj : (M : ℤ) ≤ ρ / r := by omega
    have hjM : ρ / r = M := by
      have : ρ / r < M + 1 := by
        apply Int.ediv_lt_of_lt_mul hr'
        have : (ρ : ℤ) ≤ r * M + μ.width := by push_cast at h1; exact h1
        nlinarith [(by exact_mod_cast hvr : (μ.width : ℤ) < r)]
      omega
    have hρeq : ρ = (M : ℤ) * r + u := by rw [hun]; nlinarith [hjM]
    by_cases huv : u = μ.width
    · have : ρ = ((r * M + μ.width : ℕ) : ℤ) := by push_cast; rw [hρeq, huv]; ring
      rw [if_pos this, mul_one]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      rw [hρeq, huv]; ring
    · have hne : ρ ≠ ((r * M + μ.width : ℕ) : ℤ) := by
        intro h; apply huv
        push_cast at h; rw [hρeq] at h
        have : (u : ℤ) = μ.width := by nlinarith
        exact_mod_cast this
      have hule : u ≤ μ.width := by
        have : (ρ : ℤ) ≤ r * M + μ.width := by push_cast at h1; exact h1
        rw [hρeq] at this
        have : (u : ℤ) ≤ μ.width := by nlinarith
        exact_mod_cast this
      rw [if_neg hne, mul_zero]
      have := pos_cap_residue hl hc hph hW Zp hZrows h2 (by omega)
      rw [← this]
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 2
      rw [hρeq]; ring

/-- `[H Z]_s = 1` when `s < v`. -/
theorem pos_cap_s (Zp : ℕ → FractionRing Lambda)
    (hZrows : ∀ b ∈ (betaX μ.W).erase (μ.width : ℤ),
      ∑ k ∈ range μ.width, hΛ (b - k) * Zp k = if b = s then 1 else 0)
    (hsv : s < μ.width) :
    ∑ k ∈ range μ.width, Zp k * Hl (fun n : ℕ => hΛK (n : ℤ)) (s - k) = 1 := by
  have hsW : s ∈ (betaX μ.W).erase (μ.width : ℤ) := by
    rw [Finset.mem_erase, pivot_betaX_W hl hc hph hW]
    exact ⟨by omega, Finset.mem_insert_self _ _⟩
  have := hZrows s hsW
  rw [if_pos rfl] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpt_eq hl hc hph hW, mul_comm]

end posCapRows

end SkewRibbonRecognition
