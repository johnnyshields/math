-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepMixedToep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepMixedToep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepMixedToep.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.AmpToeplitz
import SkewRibbonRecognition.Cofaces.LeftRowAlg
import SkewRibbonRecognition.Cofaces.LandingSupport
import SkewRibbonRecognition.Cofaces.TwoCopyActual
import SkewRibbonRecognition.Cofaces.MixedThetaRestricted

/-!
# The mixed left row as the left null vector of the three-period solve

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:two-copy-equation`: the coefficients of
the mixed left row `ℓ = e_σᵀ D(u)⁻¹` through `u²` satisfy the block lower-triangular Toeplitz left
system of `D₂` with the unit right-hand side at the contact column `2r + s`.

* `mixedEll_coeff_equation`: the coefficient equations of `ℓ D = e_σ`, indexed by row value.
* `toeplitz_left_solve_delta`: the vector `w (q r + b) = -ℓ b (2 - q)` solves `w D₂ = -e_{2r+s}`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset

variable {K : Type*} [CommRing K]

theorem toeplitz_left_solve_delta (h : ℤ → K) (hneg : ∀ k, k < 0 → h k = 0) (r s : ℤ) (hs0 : 0 ≤ s)
    (Bp R0 C0 Cp : Finset ℤ) (hR : ∀ b ∈ R0, 1 ≤ b ∧ b < r) (hC : ∀ c ∈ C0, 0 ≤ c ∧ c < r)
    (hBp : Bp ⊆ R0) (hCp : Cp ⊆ C0) (ℓ : ℤ → ℕ → K)
    (hE : ∀ n : ℕ, n ≤ 2 → ∀ c ∈ C0,
      ∑ b ∈ R0, ∑ m ∈ range (n + 1), ℓ b m * h ((n - m : ℤ) * r + b - c) =
        if n = 0 ∧ c = s then 1 else 0)
    (hz : ∀ b ∈ R0, b ∉ Bp → ℓ b 0 = 0) :
    ∀ y ∈ toeplitzCols r C0 Cp,
      ∑ x ∈ toeplitzRows r Bp R0, toeplitzW ℓ r x * h (x - y) = -(if y = 2 * r + s then 1 else 0) := by
  classical
  intro y hy
  rw [toeplitz_rows_sum r Bp R0 hR hBp]
  have w0 : ∀ b ∈ R0, toeplitzW ℓ r b = -ℓ b 2 := fun b hb => by
    have := hR b hb; unfold toeplitzW; rw [if_pos (by omega)]
  have w1 : ∀ b ∈ R0, toeplitzW ℓ r (r + b) = -ℓ b 1 := fun b hb => by
    have := hR b hb; unfold toeplitzW
    rw [if_neg (by omega), if_pos (by omega), add_sub_cancel_left]
  have w2 : ∀ b ∈ R0, toeplitzW ℓ r (2 * r + b) = -ℓ b 0 := fun b hb => by
    have := hR b hb; unfold toeplitzW
    have e : 2 * r + b - 2 * r = b := by ring
    rw [if_neg (by omega), if_neg (by omega), e]
  have e3 : ∑ b ∈ Bp, toeplitzW ℓ r (2 * r + b) * h (2 * r + b - y) =
      ∑ b ∈ R0, toeplitzW ℓ r (2 * r + b) * h (2 * r + b - y) := by
    refine Finset.sum_subset hBp fun b hb hbp => ?_
    rw [w2 b hb, hz b hb hbp]; simp
  have s0 : ∑ b ∈ R0, toeplitzW ℓ r b * h (b - y) = ∑ b ∈ R0, -ℓ b 2 * h (b - y) :=
    Finset.sum_congr rfl fun b hb => by rw [w0 b hb]
  have s1 : ∑ b ∈ R0, toeplitzW ℓ r (r + b) * h (r + b - y) =
      ∑ b ∈ R0, -ℓ b 1 * h (r + b - y) :=
    Finset.sum_congr rfl fun b hb => by rw [w1 b hb]
  have s2 : ∑ b ∈ R0, toeplitzW ℓ r (2 * r + b) * h (2 * r + b - y) =
      ∑ b ∈ R0, -ℓ b 0 * h (2 * r + b - y) :=
    Finset.sum_congr rfl fun b hb => by rw [w2 b hb]
  rw [e3, s0, s1, s2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  have key : ∀ (n : ℕ) (c : ℤ), n ≤ 2 → c ∈ C0 → ∀ (p : ℤ), p = 2 - n →
      y = p * r + c →
      ∑ b ∈ R0, (-ℓ b 2 * h (b - y) + -ℓ b 1 * h (r + b - y) + -ℓ b 0 * h (2 * r + b - y)) =
        -(if y = 2 * r + s then 1 else 0) := by
    intro n c hn hc p hp hy'
    have hE' := hE n hn c hc
    have hcc := hC c hc
    have hite : (if y = 2 * r + s then (1 : K) else 0) = if n = 0 ∧ c = s then 1 else 0 := by
      have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn' with rfl | rfl | rfl
      · have hp2 : p = 2 := by omega
        subst hp2
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; first | omega | exact h2.1)
      · have hp2 : p = 1 := by omega
        subst hp2
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; first | omega | exact h2.1)
      · have hp2 : p = 0 := by omega
        subst hp2
        split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; first | omega | exact h2.1)
    rw [hite, ← hE', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hbb := hR b hb
    interval_cases n
    · -- n = 0, p = 2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e1 : h (b - y) = 0 := hneg _ (by rw [hy']; push_cast at hp ⊢; nlinarith)
      have e2 : h (r + b - y) = 0 := hneg _ (by rw [hy']; push_cast at hp ⊢; nlinarith)
      have e3' : 2 * r + b - y = b - c := by rw [hy']; push_cast at hp ⊢; rw [show p = 2 by omega]; ring
      rw [e1, e2, e3']; push_cast; ring_nf
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e1 : h (b - y) = 0 := hneg _ (by rw [hy']; push_cast at hp ⊢; nlinarith)
      have e2 : r + b - y = b - c := by rw [hy']; rw [show p = 1 by omega]; ring
      have e3' : 2 * r + b - y = r + b - c := by rw [hy']; rw [show p = 1 by omega]; ring
      rw [e1, e2, e3']; push_cast; ring_nf
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have e1 : b - y = b - c := by rw [hy']; rw [show p = 0 by omega]; ring
      have e2 : r + b - y = r + b - c := by rw [hy']; rw [show p = 0 by omega]; ring
      have e3' : 2 * r + b - y = 2 * r + b - c := by rw [hy']; rw [show p = 0 by omega]; ring
      rw [e1, e2, e3']; push_cast; ring_nf
  unfold toeplitzCols at hy
  simp only [Finset.mem_union, Finset.mem_image] at hy
  rcases hy with (hy | ⟨c, hc, rfl⟩) | ⟨c, hc, rfl⟩
  · exact key 2 y (by omega) hy 0 (by norm_num) (by ring)
  · exact key 1 c (by omega) hc 1 (by norm_num) (by ring)
  · exact key 0 c (by omega) (hCp hc) 2 (by norm_num) (by ring)

section Equation

variable {F : Type*} [Field F] (h : ℤ → F) (r : ℕ) {k : ℕ} (ρ κ : Fin k → ℤ) (σ : Fin k)

/-- **The coefficient equations of `ℓ D = e_σ`.** -/
theorem mixedEll_coeff_equation (hdet : (jtG h ρ κ).det ≠ 0) (n : ℕ) (c : Fin k) :
    ∑ b, ∑ m ∈ Finset.range (n + 1),
      PowerSeries.coeff m (Comparison.mixedEll h r ρ κ σ b) * h (((n : ℤ) - m) * r + ρ b - κ c) =
        if n = 0 ∧ σ = c then 1 else 0 := by
  classical
  have := congrArg (PowerSeries.coeff n) (mixedEll_mul h r ρ κ σ hdet c)
  rw [map_sum] at this
  have e : ∀ b, PowerSeries.coeff n (Comparison.mixedEll h r ρ κ σ b *
      Comparison.fixedBlock h r ρ κ b c) =
      ∑ m ∈ Finset.range (n + 1),
        PowerSeries.coeff m (Comparison.mixedEll h r ρ κ σ b) * h (((n : ℤ) - m) * r + ρ b - κ c) :=
    fun b => by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Comparison.fixedBlock, Comparison.respSeries, Matrix.of_apply, PowerSeries.coeff_mk,
      Nat.cast_sub hmn]
    ring_nf
  simp only [e] at this
  rw [this]
  by_cases hσ : σ = c <;> by_cases hn : n = 0 <;> simp [hσ, hn, PowerSeries.coeff_one]

end Equation

end SkewRibbonRecognition

namespace SkewRibbonRecognition

open SkewGluing Comparison Finset

section System

variable {ω : MarkedInner} {s t : ℤ}

/-- The coefficient `ℓ b m` of the mixed left row at the row value `b`, and `0` off the rows. -/
noncomputable def mixedEllAt (h : ℤ → FractionRing Lambda) (r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (σ : Fin k) (b : ℤ) (m : ℕ) : FractionRing Lambda := by
  classical
  exact if hb : ∃ i, B₀ i = b then PowerSeries.coeff m (mixedEll h r B₀ C₀ σ hb.choose) else 0

theorem mixedEllAt_listed (h : ℤ → FractionRing Lambda) (r : ℕ) {k : ℕ} (B₀ C₀ : Fin k → ℤ)
    (σ : Fin k) (hB : Function.Injective B₀) (i : Fin k) (m : ℕ) :
    mixedEllAt h r B₀ C₀ σ (B₀ i) m = PowerSeries.coeff m (mixedEll h r B₀ C₀ σ i) := by
  classical
  have hex : ∃ i', B₀ i' = B₀ i := ⟨i, rfl⟩
  unfold mixedEllAt
  rw [dif_pos hex, hB hex.choose_spec]

/-- **The Toeplitz system of the mixed left row**: `w D₂ = -e_{2r+s}` on the baseline columns. -/
theorem mixed_toep_system (h : ℤ → FractionRing Lambda) (hneg : ∀ m < 0, h m = 0)
    (hvr : (ω.width : ℤ) < ω.period) (hs0 : 0 ≤ s) {k : ℕ}
    (B₀ C₀ : Fin k → ℤ) (σ : Fin k) (hB : Function.Injective B₀) (hCi : Function.Injective C₀)
    (hBr : Finset.univ.image B₀ = ordBp ω ∪ ordBm ω)
    (hCr : Finset.univ.image C₀ = ordCp ω t ∪ ordCm ω) (hσ : C₀ σ = s)
    (hlo : ∀ b, B₀ b ≤ ω.width ↔ C₀ b ≤ ω.width) (hσlow : B₀ σ ≤ ω.width)
    (hdet : (jtG h B₀ C₀).det ≠ 0) :
    ∀ y ∈ toeplitzCols ω.period (ordCp ω t ∪ ordCm ω) (ordCp ω t),
      ∑ x ∈ toeplitzRows ω.period (ordBp ω) (ordBp ω ∪ ordBm ω),
        toeplitzW (mixedEllAt h ω.period.toNat B₀ C₀ σ) ω.period x * h (x - y) =
          -(if y = 2 * ω.period + s then 1 else 0) := by
  classical
  have hrz : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg (by omega)
  have hCs : ∀ c, c ∈ ordCp ω t ∪ ordCm ω ↔ ∃ j, C₀ j = c := fun c => by
    rw [← hCr]; simp
  refine toeplitz_left_solve_delta h hneg ω.period s hs0
    (ordBp ω) (ordBp ω ∪ ordBm ω) (ordCp ω t ∪ ordCm ω) (ordCp ω t) ?_ ?_
    Finset.subset_union_left Finset.subset_union_left (mixedEllAt h ω.period.toNat B₀ C₀ σ) ?_ ?_
  · intro b hb
    rcases Finset.mem_union.mp hb with h | h
    · rw [mem_ordBp] at h; omega
    · rw [mem_ordBm] at h; omega
  · intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · rw [mem_ordCp] at h; omega
    · rw [mem_ordCm] at h; omega
  · intro n hn c hc
    obtain ⟨j, rfl⟩ := (hCs c).mp hc
    have := mixedEll_coeff_equation h ω.period.toNat B₀ C₀ σ hdet n j
    rw [← hBr, Finset.sum_image (fun a _ b _ hab => hB hab)]
    have e : ∀ b : Fin k, ∑ m ∈ Finset.range (n + 1),
        mixedEllAt h ω.period.toNat B₀ C₀ σ (B₀ b) m * h (((n : ℤ) - m) * ω.period + B₀ b - C₀ j) =
        ∑ m ∈ Finset.range (n + 1), PowerSeries.coeff m (mixedEll h ω.period.toNat B₀ C₀ σ b) *
          h (((n : ℤ) - m) * ((ω.period.toNat : ℕ) : ℤ) + B₀ b - C₀ j) := fun b => by
      rw [hrz]
      exact Finset.sum_congr rfl fun m _ => by rw [mixedEllAt_listed h _ B₀ C₀ σ hB]
    simp only [e]
    rw [this]
    by_cases hn0 : n = 0
    · by_cases hσj : σ = j
      · subst hσj; simp [hn0, hσ]
      · have : C₀ j ≠ s := fun e => hσj (hCi (by rw [hσ, e]))
        simp [hn0, hσj, this]
    · simp [hn0]
  · intro b hb hbp
    have hbm' : b ∈ ordBm ω := by
      rcases Finset.mem_union.mp hb with h | h
      · exact absurd h hbp
      · exact h
    have hbi : b ∈ Finset.univ.image B₀ := by rw [hBr]; exact hb
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hbi
    have hv : (ω.width : ℤ) < B₀ i := (mem_ordBm.mp hbm').1.1
    rw [mixedEllAt_listed h _ B₀ C₀ σ hB]
    refine mixedEll_coeff_zero_private h ω.period.toNat B₀ C₀ (fun b => B₀ b ≤ ω.width)
      (fun b c hb hc => hneg _ ?_) hdet σ hσlow i (by omega)
    have := (hlo c).not.mp hc
    omega

end System

end SkewRibbonRecognition
