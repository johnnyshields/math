-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/NeutralChartSupport.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/NeutralChartSupport.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/NeutralChartSupport.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Comparison.LandingWaves

/-!
# The support premises of the grade-zero landing chart

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:ordinary-flags`, `ph:source-chart`): on the grade-zero
ordinary chart `(landingNeutralP, landingBaseG)` of a landing with finer `J` of period `r`, width
`v` and span `N_J = r + v`, the record `z^{k r} G'` lies on the actual source columns with coarse
part `e_k`, the numerator vanishes at every fixed row the record meets, and no fixed row meets an
outside wave.

The numerator carries only missing rows of `J` below `N_J`, and the denominator, normalized at
`G'_t = 1`, only present columns below `N_J`.  The premises therefore follow from the ordinary flags
in the list form of the source: every native row `B₀ b` and its mate `r + B₀ b` (at `B₀ b ≤ v`) are
rows of `J`, every column of `J` below `r` other than `t`, and every column `r + y` with `y ≤ v`,
is a native column, and `r + t` is not a column.

* `coeff_landingNeutralP_eq_zero`, `coeff_landingBaseG_eq_zero`, `coeff_landingBaseG_self`: the
  supports.
* `neutral_hcoarse`, `neutral_hY`, `neutral_hnull`, `neutral_hoff`: the premises `hcoarse₀`,
  `hY₀`, `hnull₀`, `hoff` of `landing_keyed_two_wave`.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial SkewGluing

variable {L : LandingData}

theorem span_landing : (span L.μ.E : ℤ) = L.μ.period + L.μ.width := (period_span L.legal).2

/-- The grade-zero numerator vanishes at every row of `J` and beyond the span. -/
theorem coeff_landingNeutralP_eq_zero (n : ℕ)
    (h : (n : ℤ) ∈ betaX L.μ.E ∨ (span L.μ.E : ℤ) ≤ n) (hv : 0 ≤ L.μ.width)
    (hvN : L.μ.width < span L.μ.E) : (landingNeutralP L).coeff n = 0 := by
  classical
  unfold landingNeutralP
  rw [coeff_add, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
  rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun p _ => ?_, add_zero]
  · refine ite_eq_right ?_
    rintro rfl
    have hp := p.2
    simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
    have h0 : (0 : ℤ) ≤ p.val := by omega
    rcases h with h | h
    · exact hp.2 (by rwa [Int.toNat_of_nonneg h0] at h)
    · rw [Int.toNat_of_nonneg h0] at h; omega
  · refine ite_eq_right ?_
    rintro rfl
    have hk' := Finset.mem_filter.mp hk
    have := Finset.mem_range.mp hk'.1
    rcases h with h | h
    · exact hk'.2 h
    · omega

/-- The wave-free ordinary denominator vanishes off `t` at every non-column of `J` and beyond the
span. -/
theorem coeff_landingBaseG_eq_zero (s t n : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hnt : n ≠ t)
    (h : (n : ℤ) ∉ betaY L.μ.E ∨ (span L.μ.E : ℤ) ≤ n) (hvN : L.μ.width < span L.μ.E) :
    (landingBaseG L s t).coeff n = 0 := by
  classical
  unfold landingBaseG
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hmix), sub_zero, coeff_add, coeff_add,
    coeff_X_pow, ite_eq_right hnt, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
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

/-- The wave-free ordinary denominator is normalized at the returned column: `G'_t = 1`. -/
theorem coeff_landingBaseG_self (s t : ℕ) (hmix : ¬ L.μ.case.IsMixed)
    (ht : (t : ℤ) ≤ L.μ.width) : (landingBaseG L s t).coeff t = 1 := by
  classical
  unfold landingBaseG
  rw [ite_eq_right_iff.mpr (fun h' => absurd h' hmix), sub_zero, coeff_add, coeff_add,
    coeff_X_pow, ite_eq_left rfl, coeff_sum_C_mul_X_pow, coeff_sum_C_mul_X_pow]
  rw [Finset.sum_eq_zero fun k hk => ?_, Finset.sum_eq_zero fun g _ => ?_]
  · simp
  · refine ite_eq_right ?_
    intro he
    have hg := g.2
    simp only [availableCols, Finset.mem_filter, Finset.mem_Ioo] at hg
    omega
  · exact ite_eq_right fun he => (Finset.mem_filter.mp hk).2.1 he.symm

variable {k' : ℕ} {m : Type*}

/-- **`hcoarse₀` on the grade-zero chart.**  The record `z^{k₀ r} G'` has coefficient `[k = k₀]`
at the coarse columns `k r + t`. -/
theorem neutral_hcoarse [DecidableEq m] (s₀ t r v : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (hvr : v < r) (ht : t ≤ v)
    (hrt : ((r + t : ℕ) : ℤ) ∉ betaY L.μ.E) (ky : m → ℕ) (hky : Function.Injective ky)
    (k₀ k : m) :
    shiftCoeff ((landingBaseG L s₀ t : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) (ky k₀ * r) (ky k * r + t)
      = if k = k₀ then 1 else 0 := by
  have hN := span_landing (L := L)
  have hvN : L.μ.width < span L.μ.E := by omega
  unfold shiftCoeff
  rw [Polynomial.coeff_coe]
  by_cases hkk : k = k₀
  · subst hkk
    rw [ite_eq_left (by omega), ite_eq_left rfl, show ky k * r + t - ky k * r = t by omega]
    exact coeff_landingBaseG_self s₀ t hmix (by omega)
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
      refine coeff_landingBaseG_eq_zero s₀ t _ hmix (by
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

/-- **`hnull₀` on the grade-zero chart.**  The numerator vanishes at every fixed row the record
meets: the native rows and their mates below the width are rows of `J`. -/
theorem neutral_hnull (r v M : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    (hvr : v < r) (B₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hBX : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E)
    (hBX1 : ∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E) (ky : m → ℕ) (k₀ : m)
    (q : FixIdx M v B₀) (hq : ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2) :
    (landingNeutralP L).coeff (q.1.1.val * r + B₀ q.1.2 - ky k₀ * r) = 0 := by
  have hN := span_landing (L := L)
  have hvN : L.μ.width < span L.μ.E := by omega
  have hb := hB q.1.2
  have hge : ky k₀ ≤ q.1.1.val := by
    by_contra hh
    have : (q.1.1.val + 1) * r ≤ ky k₀ * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul] at this; omega
  obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = ky k₀ + d := ⟨q.1.1.val - ky k₀, by omega⟩
  have he : q.1.1.val * r + B₀ q.1.2 - ky k₀ * r = d * r + B₀ q.1.2 := by
    rw [hd, add_mul]; omega
  rw [he]
  refine coeff_landingNeutralP_eq_zero _ ?_ (by omega) hvN
  rcases Nat.lt_or_ge d 2 with hd2 | hd2
  · interval_cases d
    · left; simpa using hBX q.1.2
    · by_cases hbv : B₀ q.1.2 ≤ v
      · left; simpa using hBX1 q.1.2 hbv
      · right; push_cast; omega
  · right
    have : 2 * r ≤ d * r := Nat.mul_le_mul_right r hd2
    have : ((2 * r : ℕ) : ℤ) ≤ ((d * r : ℕ) : ℤ) := by exact_mod_cast this
    push_cast at this ⊢
    omega

/-- **`hoff` on the grade-zero chart, at one outside input.**  No fixed row met by the record is
the position `(M - a) r + i` of an outside numerator wave. -/
theorem neutral_hoff (r v M a : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    (hvr : v < r) (B₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r)
    (hBX : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E)
    (hBX1 : ∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E) (ky : m → ℕ) (k₀ : m)
    (p : OutsideP L.μ.E L.μ.width) (q : FixIdx M v B₀)
    (hq : ky k₀ * r ≤ q.1.1.val * r + B₀ q.1.2) :
    q.1.1.val * r + B₀ q.1.2 - ky k₀ * r ≠ (M - a) * r + p.val.toNat := by
  have hN := span_landing (L := L)
  have hp := p.2
  simp only [availableRows, Finset.mem_filter, Finset.mem_Ioo] at hp
  have hb := hB q.1.2
  have hge : ky k₀ ≤ q.1.1.val := by
    by_contra hh
    have : (q.1.1.val + 1) * r ≤ ky k₀ * r := Nat.mul_le_mul_right r (by omega)
    rw [add_mul] at this; omega
  obtain ⟨d, hd⟩ : ∃ d, q.1.1.val = ky k₀ + d := ⟨q.1.1.val - ky k₀, by omega⟩
  have he : q.1.1.val * r + B₀ q.1.2 - ky k₀ * r = d * r + B₀ q.1.2 := by
    rw [hd, add_mul]; omega
  rw [he]
  intro heq
  set i := p.val.toNat with hi
  have hi0 : (i : ℤ) = p.val := Int.toNat_of_nonneg (by omega)
  have hiX : (i : ℤ) ∉ betaX L.μ.E := by rw [hi0]; exact hp.2
  -- compare phases modulo `r`
  rcases Nat.lt_or_ge i r with hir | hir
  · have := (mul_add_eq_iff (r := (r : ℤ)) (x := d) (y := B₀ q.1.2) (q := (M - a : ℕ)) (β := i)
      (by omega) (by omega) (by omega) (by omega) (by omega)).mp (by exact_mod_cast heq)
    exact hiX (by rw [← this.2]; exact_mod_cast hBX q.1.2)
  · obtain ⟨i', hi'⟩ : ∃ i', i = r + i' := ⟨i - r, by omega⟩
    have hi'v : i' < v := by omega
    have heq' : d * r + B₀ q.1.2 = (M - a + 1) * r + i' := by rw [heq, hi']; ring
    have := (mul_add_eq_iff (r := (r : ℤ)) (x := d) (y := B₀ q.1.2) (q := (M - a + 1 : ℕ))
      (β := i') (by omega) (by omega) (by omega) (by omega) (by omega)).mp
      (by exact_mod_cast heq')
    have hbv : B₀ q.1.2 ≤ v := by omega
    apply hiX
    rw [hi']
    have h1 := hBX1 q.1.2 hbv
    have : B₀ q.1.2 = i' := by exact_mod_cast this.2
    rw [this] at h1
    exact_mod_cast h1

/-- **`hY₀` on the grade-zero chart.**  Every position of the support of the record `z^{k₀ r} G'`
is a source column: `t` is the coarse column, a column of `J` below `r` other than `t` is a native
column, and a column `r + y` below the span has `y` a native column at most `v`. -/
theorem neutral_hY (s₀ t r v M : ℕ) (hmix : ¬ L.μ.case.IsMixed) (hr : (r : ℤ) = L.μ.period)
    (hv : (v : ℤ) = L.μ.width) (hvr : v < r) (B₀ C₀ : Fin k' → ℕ)
    (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v)
    (hCY : ∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y)
    (hCY1 : ∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v)
    (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (k₀ : m) (n' : ℕ)
    (hn : (landingBaseG L s₀ t).coeff n' ≠ 0) :
    ∃ z, colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2) z = ky k₀ * r + n' := by
  have hN := span_landing (L := L)
  have hvN : L.μ.width < span L.μ.E := by omega
  by_cases hnt : n' = t
  · exact ⟨.inl k₀, by simp [colVal, hnt]⟩
  have hcol : (n' : ℤ) ∈ betaY L.μ.E ∧ (n' : ℤ) < span L.μ.E := by
    by_contra hh
    refine hn (coeff_landingBaseG_eq_zero s₀ t n' hmix hnt ?_ hvN)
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

/-- **`hneutral₀` on the grade-zero chart.**  The numerator vanishes at every raised fixed row the
record meets: such a row lies at `c r + δ + b` with `c ≥ 1`, which is beyond the span or, by the
mate implications, a row of `J`. -/
theorem neutral_hneutral (r v M Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width) (hvr : v < r)
    (B₀ : Fin k' → ℕ)
    (hraise : ∀ b (c : ℕ), 1 ≤ c → 0 ≤ (c : ℤ) * r + δ + B₀ b →
      (c : ℤ) * r + δ + B₀ b < r + v → (c : ℤ) * r + δ + B₀ b ∈ betaX L.μ.E)
    (ky : m → ℕ) (hky : ∀ k, ky k + 1 ≤ M) (k₀ : m) (q : FixIdx M v B₀)
    (hq : ky k₀ * r ≤ Q + (q.1.1.val * r + B₀ q.1.2)) :
    (landingNeutralP L).coeff (Q + (q.1.1.val * r + B₀ q.1.2) - ky k₀ * r) = 0 := by
  have hN := span_landing (L := L)
  have hvN : L.μ.width < span L.μ.E := by omega
  set n := Q + (q.1.1.val * r + B₀ q.1.2) - ky k₀ * r
  have hc : 1 ≤ M + q.1.1.val - ky k₀ := by have := hky k₀; omega
  have hn : (n : ℤ) = ((M + q.1.1.val - ky k₀ : ℕ) : ℤ) * r + δ + B₀ q.1.2 := by
    have : ((M + q.1.1.val - ky k₀ : ℕ) : ℤ) = M + q.1.1.val - ky k₀ := by
      have := hky k₀; omega
    rw [this]
    simp only [n]
    push_cast [Nat.cast_sub hq]
    rw [hQ]; ring
  refine coeff_landingNeutralP_eq_zero n ?_ (by omega) hvN
  by_cases hlt : (n : ℤ) < r + v
  · left
    rw [hn] at hlt ⊢
    exact hraise q.1.2 _ hc (by rw [← hn]; positivity) hlt
  · right; omega

/-- **The keyed two-wave current on the grade-zero ordinary landing chart, support discharged.**
`landing_keyed_two_wave` with `hcoarse₀`, `hY₀`, `hnull₀`, `hoff`, `hneutral₀` derived from the
ordinary flags of the finer in list form. -/
theorem neutral_keyed_two_wave [DecidableEq m] [Fintype m] (s₀ : ℕ)
    (hmix : ¬ L.μ.case.IsMixed) (p p' : OutsideP L.μ.E L.μ.width)
    (M r v s t : ℕ) (hr : (r : ℤ) = L.μ.period) (hv : (v : ℤ) = L.μ.width)
    (B₀ C₀ : Fin k' → ℕ) (hB : ∀ b, B₀ b < r) (hC : ∀ c, C₀ c < r) (hs : s ≤ v)
    (hvr : v < r) (ht : t ≤ v) (hlo : ∀ b, B₀ b ≤ v ↔ C₀ b ≤ v) (hBinj : Function.Injective B₀)
    (hsB : ∀ b, B₀ b ≠ s)
    (hBX : ∀ b, ((B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E)
    (hBX1 : ∀ b, B₀ b ≤ v → ((r + B₀ b : ℕ) : ℤ) ∈ betaX L.μ.E)
    (hCY : ∀ y : ℕ, y < r → y ≠ t → (y : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y)
    (hCY1 : ∀ y : ℕ, y < v → ((r + y : ℕ) : ℤ) ∈ betaY L.μ.E → ∃ c, C₀ c = y ∧ C₀ c ≤ v)
    (hrt : ((r + t : ℕ) : ℤ) ∉ betaY L.μ.E)
    (jx ky : m → ℕ) (hjx : ∀ j, jx j ≤ M) (hky : ∀ k, ky k + 1 ≤ M)
    (hkyinj : Function.Injective ky) (Q : ℕ) (δ : ℤ) (hQ : (Q : ℤ) = M * r + δ)
    (hraise : ∀ b (c : ℕ), 1 ≤ c → 0 ≤ (c : ℤ) * r + δ + B₀ b →
      (c : ℤ) * r + δ + B₀ b < r + v → (c : ℤ) * r + δ + B₀ b ∈ betaX L.μ.E)
    (a a' : ℕ) (ha : 1 ≤ a) (haM : a ≤ M) (ha' : 1 ≤ a') (haM' : a' ≤ M)
    (hi0 : 0 ≤ (p.val.toNat : ℤ) - δ) (hi2 : (p.val.toNat : ℤ) - δ < 2 * r)
    (hi0' : 0 ≤ (p'.val.toNat : ℤ) - δ) (hi2' : (p'.val.toNat : ℤ) - δ < 2 * r)
    (hwrap : ∀ b, (p.val.toNat : ℤ) - δ ≠ r + B₀ b)
    (hwrap' : ∀ b, (p'.val.toNat : ℤ) - δ ≠ r + B₀ b)
    (hinj : Function.Injective (colVal (fun k => ky k * r + t)
      (fun q : FixIdx M v B₀ => q.1.1.val * r + C₀ q.1.2)))
    (hDu₀ : IsUnit (fixedBlock (alphabet (((landingNeutralP L :
      Polynomial (CoordField (LandingCoords L))) : PowerSeries (CoordField (LandingCoords L))) *
        landingBaseGinv (L := L) s₀ t)) r (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ))).det)
    (hD₀ : IsUnit (actualFixed (((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
      PowerSeries (CoordField (LandingCoords L))) * landingBaseGinv (L := L) s₀ t) M r v B₀
        C₀).det)
    (A : m → m → CoordField (LandingCoords L))
    (hcur : ∑ j, ∑ k, waveC (A j k) * actualCompress
      (waveP ((landingNeutralP L : Polynomial (CoordField (LandingCoords L))) :
        PowerSeries (CoordField (LandingCoords L))) ((M - a) * r + p.val.toNat)
        ((M - a') * r + p'.val.toNat) * waveLift (landingBaseGinv (L := L) s₀ t))
          M r v s t B₀ C₀ jx ky Q j k = 0) :
    ∑ j, ∑ k, A j k *
      ((if a ≤ ky k then
          partialField (landingPC L p') (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (ordinaryFP
            (chartAlphabet (landingNeutralP L) (landingBaseG L s₀ t)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p.val.toNat))
        else 0)
      + (if a' ≤ ky k then
          partialField (landingPC L p) (coeffZ ((jx j : ℤ) + a + a' - M - ky k) (ordinaryFP
            (chartAlphabet (landingNeutralP L) (landingBaseG L s₀ t)) r s δ
            (fun b => (B₀ b : ℤ)) (fun c => (C₀ c : ℤ)) p'.val.toNat))
        else 0)) = 0 :=
  landing_keyed_two_wave L s₀ t p p' M r v s t B₀ C₀ hB hC hs hvr hlo hBinj hsB jx ky hjx hky Q δ
    hQ a a' ha haM ha' haM' hi0 hi2 hi0' hi2' hwrap hwrap' hinj
    (fun k₀ k => neutral_hcoarse s₀ t r v hmix hr hv hvr ht hrt ky hkyinj k₀ k)
    (fun k₀ n' hn => neutral_hY s₀ t r v M hmix hr hv hvr B₀ C₀ hlo hCY hCY1 ky hky k₀ n' hn)
    (fun k₀ q hq => neutral_hnull r v M hr hv hvr B₀ hB hBX hBX1 ky k₀ q hq)
    (fun k₀ q hq => ⟨neutral_hoff r v M a hr hv hvr B₀ hB hBX hBX1 ky k₀ p q hq,
      neutral_hoff r v M a' hr hv hvr B₀ hB hBX hBX1 ky k₀ p' q hq⟩)
    (fun k₀ q hq => neutral_hneutral r v M Q δ hQ hr hv hvr B₀ hraise ky hky k₀ q hq)
    hDu₀ hD₀ A hcur

end SkewRibbonRecognition.Comparison
