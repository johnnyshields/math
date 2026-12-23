-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/LandingMixed4Flags.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/LandingMixed4Flags.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/LandingMixed4Flags.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingMixed4Lists
import SkewRibbonRecognition.Comparison.LandingMixed3Fine
import SkewRibbonRecognition.Comparison.NeutralChartSupport
import SkewRibbonRecognition.Comparison.LandingRaise

/-!
# The support premises of the grade-zero mixed chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `ph:mixed-flags`, `ph:source-chart`: on the
grade-zero mixed chart `(landingNeutralP, baseGPoly)` of a landing with finer `J` of period `r`,
width `v` and span `N_J = r + v`, the record `z^{k r} G'` lies on the actual source columns with
coarse part `e_k`, and the numerator vanishes at every raised fixed row the record meets.

At a mixed finer `X_J = X_W ⊔ B₋ ⊔ (r + X_W)` and `Y_J = (Y_W ∪ {s}) ⊔ C₋ ⊔ (r + (Y_W \ {t}))`
(`mixed_Xw_high`, `mixed_Yw_high`): every native row `b ≤ v` has its mate `r + b` a row of `J`, the
native columns are the columns of `J` below `r` other than `t`, a column `r + y` with `y < v` has
`y` a native column of size at most `v`, and `r + t` is not a column.

* `mixed_flags_of_lists`: these flags from the native lists.
* `mixed_hraise`: the raised fixed rows are rows of `J`.
* `mixed_hcoarse`, `mixed_hY`: the premises `hcoarse₀`, `hY₀` of the keyed mixed currents.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable {L : LandingData}

/-- The wave-free denominator vanishes off `t` at every non-column of `J` and beyond the span. -/
theorem coeff_baseGPoly_eq_zero (t n : ℕ) (hnt : n ≠ t)
    (h : (n : ℤ) ∉ betaY L.μ.E ∨ (span L.μ.E : ℤ) ≤ n) (hvN : L.μ.width < span L.μ.E) :
    (baseGPoly L (landingX L) t).coeff n = 0 := by
  classical
  unfold baseGPoly
  rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_right hnt, coeff_sum_C_mul_X_pow,
    coeff_sum_C_mul_X_pow]
  rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun g _ => ?_]
  · simp
  · refine ite_eq_right ?_
    rintro rfl
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    have h0 : (0 : ℤ) ≤ g.val := by omega
    rcases h with h | h
    · exact h (by rw [Int.toNat_of_nonneg h0]; exact hg.2)
    · rw [Int.toNat_of_nonneg h0] at h; omega
  · refine ite_eq_right ?_
    rintro rfl
    have hk' := Finset.mem_filter.mp hk
    have := Finset.mem_range.mp hk'.1
    rcases h with h | h
    · exact h hk'.2.2
    · omega

/-- The wave-free denominator is normalized at the returned column: `G'_t = 1`. -/
theorem coeff_baseGPoly_self (t : ℕ) (ht : (t : ℤ) ≤ L.μ.width) :
    (baseGPoly L (landingX L) t).coeff t = 1 := by
  classical
  unfold baseGPoly
  rw [coeff_add, coeff_add, coeff_X_pow, ite_eq_left rfl, coeff_sum_C_mul_X_pow,
    coeff_sum_C_mul_X_pow]
  rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun g _ => ?_]
  · simp
  · refine ite_eq_right ?_
    intro he
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    omega
  · exact ite_eq_right fun he => (Finset.mem_filter.mp hk).2.1 he.symm

/-- **The raised fixed rows are rows of `J`** at a landing with the mate implications. -/
theorem mixed_hraise (hM : Mates L.E L.w L.Q) (r v : ℕ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k' : ℕ} (B₀ : Fin k' → ℕ)
    (hB : ∀ b, B₀ b < r) (hBX : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E) :
    ∀ b (c : ℕ), 1 ≤ c → 0 ≤ (c : ℤ) * r + L.δ + B₀ b →
      (c : ℤ) * r + L.δ + B₀ b < r + v → (c : ℤ) * r + L.δ + B₀ b ∈ betaX L.μ.E := by
  intro b c hc _ hlt
  have hδ : L.δ = (L.μ.width : ℤ) - L.w := rfl
  have hwr := L.w_lt
  have hc1 : c = 1 := by
    by_contra hne
    have h2 : (2 : ℤ) * r ≤ (c : ℤ) * r := by
      have : (2 : ℤ) ≤ c := by omega
      nlinarith
    have := hB b
    omega
  subst hc1
  have hbw : ((B₀ b : ℕ) : ℤ) < L.w := by push_cast at hlt; omega
  have h := mate_row_mem L hM (hBX b) (by have := hB b; omega) hbw
  rw [← hr] at h
  simpa using h

section Flags

variable {s t : ℕ} {k' : ℕ} {m : Type*}

/-- **The mixed flags from listings of the native rows and columns.** -/
theorem mixed_flags_of_lists (hc : L.μ.case = .d) (hph : L.μ.HasPhases (s : ℤ) (t : ℤ))
    {r v : ℕ} (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) {k : ℕ}
    (B₀ C₀ : Fin k → ℕ)
    (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, (B₀ i : ℤ) = y)
    (hκ : ∀ y, y ∈ nativeCols L.μ (t : ℤ) ↔ ∃ j, (C₀ j : ℤ) = y) :
    (∀ b, B₀ b < r) ∧ (∀ c, C₀ c < r) ∧ (∀ c, C₀ c ≠ t) ∧
    (∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E) ∧
    (∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E) ∧
    (∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y) ∧
    (∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v) ∧
    ((r + t : ℕ) : ℤ) ∉ betaY L.μ.E := by
  obtain ⟨hr1, hsp⟩ := period_span L.legal
  have hE := L.legal.1.1
  have hnar := L.legal.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases L.legal hc hph
  have hrow : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E ∧ ((B₀ b : ℕ) : ℤ) < L.μ.period := fun b =>
    Finset.mem_filter.mp ((hρ _).mpr ⟨b, rfl⟩)
  have hcol : ∀ c, ((C₀ c : ℕ) : ℤ) ≠ t ∧ ((C₀ c : ℕ) : ℤ) ∈ betaY L.μ.E ∧
      ((C₀ c : ℕ) : ℤ) < L.μ.period := fun c => by
    have h := Finset.mem_erase.mp ((hκ _).mpr ⟨c, rfl⟩)
    exact ⟨h.1, (Finset.mem_filter.mp h.2).1, (Finset.mem_filter.mp h.2).2⟩
  have hrt : ((r + t : ℕ) : ℤ) ∉ betaY L.μ.E := by
    rw [mem_betaY_iff_Yw hE]
    push_cast; rw [hr]
    have := mixed_Yw_high L.legal hc hph (x := t) ht0 (by omega)
    rw [if_pos (Or.inr rfl)] at this
    omega
  refine ⟨fun b => by have := (hrow b).2; omega, fun c => by have := (hcol c).2.2; omega,
    fun c h => (hcol c).1 (by exact_mod_cast h), fun b => (hrow b).1, fun b hb => ?_,
    fun y hy hyt hY => ?_, fun y hy hY => ?_, hrt⟩
  · obtain ⟨h3, -⟩ := hrow b
    have h1 : 1 ≤ ((B₀ b : ℕ) : ℤ) := ((mem_betaX_iff_Xw hE _).mp h3).1
    have h2 := mixed_Xw_high L.legal hc hph (x := ((B₀ b : ℕ) : ℤ)) (by omega) (by omega)
    have h4 := ((mem_betaX_iff_Xw hE _).mp h3).2.2
    rw [mem_betaX_iff_Xw hE]
    push_cast; rw [hr]
    exact ⟨by omega, by omega, by omega⟩
  · exact (hκ (y : ℤ)).mp (Finset.mem_erase.mpr ⟨by exact_mod_cast hyt,
      Finset.mem_filter.mpr ⟨hY, by omega⟩⟩) |>.imp fun c hc' => by exact_mod_cast hc'
  · have hY' := (mem_betaY_iff_Yw hE _).mp hY
    push_cast at hY'
    rw [hr] at hY'
    have h2 := mixed_Yw_high L.legal hc hph (x := (y : ℤ)) (by omega) (by omega)
    have hyst : ¬ ((y : ℤ) = s ∨ (y : ℤ) = t) := fun h => by
      rw [if_pos h] at h2; omega
    rw [if_neg hyst] at h2
    have hy1 : Yw L.μ.E (y : ℤ) = 1 := by omega
    have hyt : (y : ℤ) ≠ t := fun h => hyst (Or.inr h)
    obtain ⟨c, hc'⟩ := (hκ (y : ℤ)).mp (Finset.mem_erase.mpr ⟨hyt,
      Finset.mem_filter.mpr ⟨(mem_betaY_iff_Yw hE _).mpr ⟨by omega, by omega, hy1⟩, by omega⟩⟩)
    refine ⟨c, by exact_mod_cast hc', ?_⟩
    have : (C₀ c : ℤ) = y := hc'
    omega

/-- **`hcoarse₀` on the grade-zero mixed chart.**  The record `z^{k₀ r} G'` has coefficient `[k = k₀]`
at the coarse columns `k r + t`. -/
theorem mixed_hcoarse [DecidableEq m] (t r v : ℕ) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (hvr : v < r) (ht : t ≤ v)
    (hrt : ((r + t : ℕ) : ℤ) ∉ betaY L.μ.E) (ky : m → ℕ) (hky : Function.Injective ky)
    (k₀ k : m) :
    shiftCoeff ((baseGPoly L (landingX L) t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0 := by
  have hN := span_landing (L := L)
  have hvN : L.μ.width < span L.μ.E := by omega
  unfold shiftCoeff
  rw [Polynomial.coeff_coe]
  by_cases hkk : k = k₀
  · subst hkk
    rw [ite_eq_left (by omega), ite_eq_left rfl, show ky k * r + t - ky k * r = t by omega]
    exact coeff_baseGPoly_self t (by omega)
  · rw [ite_eq_right hkk]
    have hne : ky k ≠ ky k₀ := fun h => hkk (hky h)
    split_ifs with hle
    · have hlt : ky k₀ < ky k := by
        rcases Nat.lt_or_ge (ky k₀) (ky k) with h | h
        · exact h
        · exfalso
          have : ky k * r ≤ ky k₀ * r := Nat.mul_le_mul_right r h
          rcases Nat.lt_or_ge (ky k) (ky k₀) with h' | h'
          · have : (ky k + 1) * r ≤ ky k₀ * r := Nat.mul_le_mul_right r h'
            rw [add_mul] at this; omega
          · exact hne (le_antisymm h h')
      obtain ⟨d, hd⟩ : ∃ d, ky k = ky k₀ + 1 + d := ⟨ky k - ky k₀ - 1, by omega⟩
      have he : ky k * r + t - ky k₀ * r = r + t + d * r := by rw [hd]; ring_nf; omega
      rw [he]
      refine coeff_baseGPoly_eq_zero t _ (by
        have : 0 < r := by omega
        nlinarith) ?_ hvN
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · left; rw [hd0]; simpa using hrt
      · right
        have : r ≤ d * r := Nat.le_mul_of_pos_left r hd0
        push_cast
        have : ((r : ℕ) : ℤ) ≤ ((d * r : ℕ) : ℤ) := by exact_mod_cast this
        push_cast at this
        omega
    · rfl

/-- **`hY₀` on the grade-zero mixed chart.**  Every position of the support of the record `z^{k₀ r} G'`
is a source column: `t` is the coarse column, a column of `J` below `r` other than `t` is a native
column, and a column `r + y` below the span has `y` a native column at most `v`. -/
theorem mixed_hY (t r v M : ℕ) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (hvr : v < r) (B₀ C₀ : Fin k' → ℕ)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hCY : ∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y)
    (hCY1 : ∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v)
    (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (k₀ : m) (n' : ℕ)
    (hn : (baseGPoly L (landingX L) t).coeff n' ≠ 0) :
    ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
  have hN := span_landing (L := L)
  have hvN : L.μ.width < span L.μ.E := by omega
  by_cases hnt : n' = t
  · exact ⟨.inl k₀, by simp [colVal, hnt]⟩
  have hcol : (n' : ℤ) ∈ betaY L.μ.E ∧ (n' : ℤ) < span L.μ.E := by
    by_contra hh
    refine hn (coeff_baseGPoly_eq_zero t n' hnt ?_ hvN)
    by_cases h1 : (n' : ℤ) ∈ betaY L.μ.E
    · right; push_neg at hh; exact hh h1
    · left; exact h1
  rcases Nat.lt_or_ge n' r with hnr | hnr
  · obtain ⟨c, hc⟩ := hCY n' hnr hnt hcol.1
    have hk := hky k₀
    refine ⟨.inr ⟨(⟨ky k₀, by omega⟩, c), Or.inl (by simp; omega)⟩, ?_⟩
    simp [colVal, hc]
  · obtain ⟨y, rfl⟩ : ∃ y, n' = r + y := ⟨n' - r, by omega⟩
    obtain ⟨c, hc, hcv⟩ := hCY1 y (by push_cast at hcol; omega) hcol.1
    have hk := hky k₀
    refine ⟨.inr ⟨(⟨ky k₀ + 1, by omega⟩, c), ?_⟩, ?_⟩
    · rcases Nat.lt_or_ge (ky k₀ + 1) M with h | h
      · exact Or.inl h
      · exact Or.inr ((hlo c).mpr hcv)
    · simp only [colVal, Sum.elim_inr]
      rw [hc]; ring


end Flags

end SkewRibbonRecognition.Comparison
