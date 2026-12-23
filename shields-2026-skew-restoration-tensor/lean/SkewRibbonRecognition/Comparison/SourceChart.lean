-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Comparison/SourceChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Comparison/SourceChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Comparison/SourceChart.lean (dependency closure of the cell admission)
import Mathlib.RingTheory.PowerSeries.Basic
import SkewRibbonRecognition.Comparison.ReturnedChart

/-!
# The returned-coordinate charts are inverse rational maps

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:source-chart`, `ph:ordinary-source-chart`,
`ph:mixed-source-chart`, `ph:empty-chart`).

The proof of `ph:source-chart` has two halves, formalized separately.

* **The direct map.**  The returned coefficients `R_1, …, R_M` sit at the exponents `s + j r` and
  the outside coefficients at `(M - a) r + i`.  The seed `P'`, `G'` has zero coefficient at each
  of them (`ChartSupport`, `MixedChartSupport`): the returned exponent `r + s` lies at or below
  `N_J`, at a present finer row (ordinary) or an absent finer column (mixed), and every other one
  lies beyond `N_J`.  `chartSupport_of_flags` and `mixedChartSupport_of_flags` derive these
  hypotheses from the finer flags.
  `coeff_returnedShift`, `coeff_outsideWaves` read them back, and `ordinary_chart_recover`,
  `mixed_chart_recover`, `empty_chart_recover` recover every chart coordinate from the
  coefficients of `(P_full, G_full)`.  In particular a returned coefficient is the same function
  of `(P_full, G_full)` whatever the outside coefficients are: it is fixed when an outside
  coefficient varies (`ordinary_returned_fixed`).
* **The fixed-word solve.**  The denominator `G_full` is recovered from the whole series
  `H_full = P_full / G_full` by the linear conditions that `G_full H_full` vanishes on the fixed
  rows: `fixedWord_solve` gives the unknown denominator coefficients as `-N⁻¹ b` for the fixed
  matrix `N` whenever its determinant is a unit, and `fixedWord_unique` the uniqueness.  The
  numerator is then `G_full H_full`.  This is the inverse rational map on the open set where the
  fixed determinant is nonzero.

Sorry-free.
-/

namespace SkewRibbonRecognition.Comparison

open Polynomial

variable {K : Type*} [CommRing K]

section Direct

theorem coeff_returnedShift (M r s : ℕ) (R : ℕ → K) (e : ℕ) :
    (returnedShift M r s R).coeff e
      = ∑ j ∈ Finset.Icc 1 M, if e = s + j * r then R j else 0 := by
  unfold returnedShift
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul_X_pow]

/-- The returned coefficient `R_j` is the coefficient of `z^{s + j r}` of the returned part. -/
theorem coeff_returnedShift_at (M r s : ℕ) (R : ℕ → K) (hr : 0 < r) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 M) : (returnedShift M r s R).coeff (s + j * r) = R j := by
  rw [coeff_returnedShift M r s R, Finset.sum_eq_single j]
  · simp
  · intro b _ hb
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hb
    exact (Nat.eq_of_mul_eq_mul_right hr (by omega)).symm
  · intro h; exact absurd hj h

theorem coeff_returnedShift_of_not (M r s : ℕ) (R : ℕ → K) {e : ℕ}
    (he : ∀ j ∈ Finset.Icc 1 M, e ≠ s + j * r) : (returnedShift M r s R).coeff e = 0 := by
  rw [coeff_returnedShift M r s R]
  exact Finset.sum_eq_zero fun j hj => ite_eq_right_iff.mpr fun h' => absurd h' (he j hj)

/-- The exponent `(M - a) r + i` of the outside coordinate `(a, i)`. -/
def waveExp (M r : ℕ) (p : ℕ × ℕ) : ℕ := (M - p.1) * r + p.2

theorem coeff_outsideWaves (M r : ℕ) (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) (e : ℕ) :
    (outsideWaves M r A c).coeff e = ∑ p ∈ A, if e = waveExp M r p then c p else 0 := by
  unfold outsideWaves
  rw [finsetSum_coeff]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  rfl

/-- An outside coefficient is the coefficient at its own exponent, the exponents being distinct
on the index set. -/
theorem coeff_outsideWaves_at (M r : ℕ) (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K)
    (hinj : Set.InjOn (waveExp M r) A) {p : ℕ × ℕ} (hp : p ∈ A) :
    (outsideWaves M r A c).coeff (waveExp M r p) = c p := by
  rw [coeff_outsideWaves, Finset.sum_eq_single p]
  · simp
  · intro q hq hqp
    exact ite_eq_right_iff.mpr fun h => absurd (hinj hq hp h.symm) hqp
  · intro h; exact absurd hp h

theorem coeff_outsideWaves_of_not (M r : ℕ) (A : Finset (ℕ × ℕ)) (c : ℕ × ℕ → K) {e : ℕ}
    (he : ∀ p ∈ A, e ≠ waveExp M r p) : (outsideWaves M r A c).coeff e = 0 := by
  rw [coeff_outsideWaves]
  exact Finset.sum_eq_zero fun p hp => ite_eq_right_iff.mpr fun h' => absurd h' (he p hp)

/-- The returned exponents `s + j r`, `1 ≤ j ≤ M`. -/
def retExps (M r s : ℕ) : Finset ℕ := (Finset.Icc 1 M).image fun j => s + j * r

/-- The outside exponents of an index set. -/
def waveExps (M r : ℕ) (A : Finset (ℕ × ℕ)) : Finset ℕ := A.image (waveExp M r)

/-- The support hypotheses of the ordinary chart: the outside exponents are distinct on each
index set, no returned exponent is a numerator outside exponent, and the seed `(P', G')` has zero
coefficient at every returned exponent and at every outside exponent of its own side.  The
returned exponent `r + s` lies at or below `N_J`, at a present finer row, which is why the seed
vanishes there rather than lying below it (`scripts/check_source_chart_support.py`). -/
structure ChartSupport (M r s : ℕ) (A B : Finset (ℕ × ℕ)) (P' G' : K[X]) : Prop where
  r_pos : 0 < r
  injA : Set.InjOn (waveExp M r) A
  injB : Set.InjOn (waveExp M r) B
  disj : ∀ j ∈ Finset.Icc 1 M, ∀ p ∈ A, s + j * r ≠ waveExp M r p
  seedP_ret : ∀ j ∈ Finset.Icc 1 M, P'.coeff (s + j * r) = 0
  seedP_wave : ∀ p ∈ A, P'.coeff (waveExp M r p) = 0
  seedG_wave : ∀ p ∈ B, G'.coeff (waveExp M r p) = 0

/-- **`ph:source-chart`, ordinary direct map.**  The coefficients of the ordinary chart
`(P_full, G_full)` recover the seed off the returned and outside exponents, every returned
coefficient and every outside coefficient. -/
theorem ordinary_chart_recover {M r s : ℕ} {A B : Finset (ℕ × ℕ)} {P' G' : K[X]}
    (h : ChartSupport M r s A B P' G') (R : ℕ → K) (α β : ℕ × ℕ → K) :
    (∀ e, e ∉ retExps M r s → e ∉ waveExps M r A →
        (ordinaryPFull M r s P' R A α).coeff e = P'.coeff e) ∧
      (∀ e, e ∉ waveExps M r B → (ordinaryGFull M r G' B β).coeff e = G'.coeff e) ∧
      (∀ j ∈ Finset.Icc 1 M, (ordinaryPFull M r s P' R A α).coeff (s + j * r) = R j) ∧
      (∀ p ∈ A, (ordinaryPFull M r s P' R A α).coeff (waveExp M r p) = α p) ∧
      ∀ p ∈ B, (ordinaryGFull M r G' B β).coeff (waveExp M r p) = β p := by
  have hr := h.r_pos
  refine ⟨fun e he1 he2 => ?_, fun e he => ?_, fun j hj => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · unfold ordinaryPFull
    rw [coeff_add, coeff_add,
      coeff_returnedShift_of_not M r s R fun j hj he => he1 (Finset.mem_image.mpr ⟨j, hj, he.symm⟩),
      coeff_outsideWaves_of_not M r A α fun p hp he => he2 (Finset.mem_image.mpr ⟨p, hp, he.symm⟩)]
    ring
  · unfold ordinaryGFull
    rw [coeff_add, coeff_outsideWaves_of_not M r B β fun p hp he' =>
      he (Finset.mem_image.mpr ⟨p, hp, he'.symm⟩)]
    ring
  · unfold ordinaryPFull
    rw [coeff_add, coeff_add, coeff_returnedShift_at M r s R hr hj, h.seedP_ret j hj,
      coeff_outsideWaves_of_not M r A α fun p hp => h.disj j hj p hp]
    ring
  · unfold ordinaryPFull
    rw [coeff_add, coeff_add, coeff_outsideWaves_at M r A α h.injA hp, h.seedP_wave p hp,
      coeff_returnedShift_of_not M r s R fun j hj e => h.disj j hj p hp e.symm]
    ring
  · unfold ordinaryGFull
    rw [coeff_add, coeff_outsideWaves_at M r B β h.injB hp, h.seedG_wave p hp]
    ring

/-- **`ph:source-chart`, the returned coefficients are fixed.**  Two ordinary charts with the
same seed and the same returned coefficients and arbitrary outside coefficients read the same
returned coefficients back from their numerators. -/
theorem ordinary_returned_fixed {M r s : ℕ} {A B : Finset (ℕ × ℕ)} {P' G' : K[X]}
    (h : ChartSupport M r s A B P' G') (R : ℕ → K) (α α' : ℕ × ℕ → K) {j : ℕ}
    (hj : j ∈ Finset.Icc 1 M) :
    (ordinaryPFull M r s P' R A α).coeff (s + j * r)
      = (ordinaryPFull M r s P' R A α').coeff (s + j * r) := by
  rw [(ordinary_chart_recover h R α 0).2.2.1 j hj, (ordinary_chart_recover h R α' 0).2.2.1 j hj]

/-- The support hypotheses of the mixed chart, with the returned part in the denominator: the
seed denominator vanishes at every returned exponent (the returned exponent `r + s` is an absent
finer column) and at every denominator outside exponent. -/
structure MixedChartSupport (M r s : ℕ) (A B : Finset (ℕ × ℕ)) (P' G' : K[X]) : Prop where
  r_pos : 0 < r
  injA : Set.InjOn (waveExp M r) A
  injB : Set.InjOn (waveExp M r) B
  disj : ∀ j ∈ Finset.Icc 1 M, ∀ p ∈ B, s + j * r ≠ waveExp M r p
  seedG_ret : ∀ j ∈ Finset.Icc 1 M, G'.coeff (s + j * r) = 0
  seedP_wave : ∀ p ∈ A, P'.coeff (waveExp M r p) = 0
  seedG_wave : ∀ p ∈ B, G'.coeff (waveExp M r p) = 0

/-- **`ph:source-chart`, mixed direct map.**  The returned coefficients are read from the
denominator with the sign of `ph:mixed-source-chart`. -/
theorem mixed_chart_recover {M r s : ℕ} {A B : Finset (ℕ × ℕ)} {P' G' : K[X]}
    (h : MixedChartSupport M r s A B P' G') (R : ℕ → K) (α β : ℕ × ℕ → K) :
    (∀ e, e ∉ waveExps M r A → (mixedPFull M r P' A α).coeff e = P'.coeff e) ∧
      (∀ e, e ∉ retExps M r s → e ∉ waveExps M r B →
        (mixedGFull M r s G' R B β).coeff e = G'.coeff e) ∧
      (∀ j ∈ Finset.Icc 1 M, (mixedGFull M r s G' R B β).coeff (s + j * r) = -R j) ∧
      (∀ p ∈ A, (mixedPFull M r P' A α).coeff (waveExp M r p) = α p) ∧
      ∀ p ∈ B, (mixedGFull M r s G' R B β).coeff (waveExp M r p) = β p := by
  have hr := h.r_pos
  refine ⟨fun e he => ?_, fun e he1 he2 => ?_, fun j hj => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · unfold mixedPFull
    rw [coeff_add, coeff_outsideWaves_of_not M r A α fun p hp he' =>
      he (Finset.mem_image.mpr ⟨p, hp, he'.symm⟩)]
    ring
  · unfold mixedGFull
    rw [coeff_add, coeff_sub,
      coeff_returnedShift_of_not M r s R fun j hj he => he1 (Finset.mem_image.mpr ⟨j, hj, he.symm⟩),
      coeff_outsideWaves_of_not M r B β fun p hp he => he2 (Finset.mem_image.mpr ⟨p, hp, he.symm⟩)]
    ring
  · unfold mixedGFull
    rw [coeff_add, coeff_sub, coeff_returnedShift_at M r s R hr hj, h.seedG_ret j hj,
      coeff_outsideWaves_of_not M r B β fun p hp => h.disj j hj p hp]
    ring
  · unfold mixedPFull
    rw [coeff_add, coeff_outsideWaves_at M r A α h.injA hp, h.seedP_wave p hp]
    ring
  · unfold mixedGFull
    rw [coeff_add, coeff_sub, coeff_outsideWaves_at M r B β h.injB hp, h.seedG_wave p hp,
      coeff_returnedShift_of_not M r s R fun j hj e => h.disj j hj p hp e.symm]
    ring

/-- **`ph:empty-chart`, direct map.**  The empty chart is the ordinary chart at returned phase
zero: its returned coefficients sit at `z^{j r}`. -/
theorem emptyPFull_eq (M r : ℕ) (P : K[X]) (R : ℕ → K) (A : Finset (ℕ × ℕ)) (α : ℕ × ℕ → K) :
    emptyPFull M r P R A α = ordinaryPFull M r 0 P R A α := by
  unfold emptyPFull ordinaryPFull returnedShift
  simp

theorem empty_chart_recover {M r : ℕ} {A B : Finset (ℕ × ℕ)} {P G : K[X]}
    (h : ChartSupport M r 0 A B P G) (R : ℕ → K) (α β : ℕ × ℕ → K) :
    (∀ e, e ∉ retExps M r 0 → e ∉ waveExps M r A →
        (emptyPFull M r P R A α).coeff e = P.coeff e) ∧
      (∀ e, e ∉ waveExps M r B → (emptyGFull M r G B β).coeff e = G.coeff e) ∧
      (∀ j ∈ Finset.Icc 1 M, (emptyPFull M r P R A α).coeff (j * r) = R j) ∧
      (∀ p ∈ A, (emptyPFull M r P R A α).coeff (waveExp M r p) = α p) ∧
      ∀ p ∈ B, (emptyGFull M r G B β).coeff (waveExp M r p) = β p := by
  have e := ordinary_chart_recover h R α β
  rw [emptyPFull_eq]
  exact ⟨e.1, e.2.1, fun j hj => by simpa using e.2.2.1 j hj, e.2.2.2.1, e.2.2.2.2⟩

/-! ### The support hypotheses from the finer flags -/

/-- The ordinary numerator outside index set: depths `1 ≤ a ≤ M - 1` and inputs `v < i < r + v`
at missing finer rows. -/
noncomputable def ordinaryWaveSet (M r v : ℕ) (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (M - 1) ×ˢ Finset.Ioo v (r + v)).filter fun p => p.2 ∉ X

/-- The denominator outside index set: inputs at present finer columns. -/
noncomputable def presentWaveSet (M r v : ℕ) (Y : Finset ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 (M - 1) ×ˢ Finset.Ioo v (r + v)).filter fun p => p.2 ∈ Y

/-- The mixed numerator outside index set, at missing finer rows. -/
noncomputable def missingWaveSet (M r v : ℕ) (X : Finset ℕ) : Finset (ℕ × ℕ) :=
  ordinaryWaveSet M r v X

theorem waveExp_injOn (M r v : ℕ) (S : Finset (ℕ × ℕ))
    (hS : ∀ p ∈ S, 1 ≤ p.1 ∧ p.1 ≤ M - 1 ∧ v < p.2 ∧ p.2 < r + v) :
    Set.InjOn (waveExp M r) S := by
  intro p hp q hq he
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hS p hp
  obtain ⟨hq1, hq2, hq3, hq4⟩ := hS q hq
  unfold waveExp at he
  have hr : 0 < r := by omega
  -- both inputs lie in the window `(v, v + r)`, so the depths agree
  have hpa : M - p.1 = M - q.1 := by
    rcases lt_trichotomy (M - p.1) (M - q.1) with h | h | h
    · exfalso
      have : (M - p.1 + 1) * r ≤ (M - q.1) * r := Nat.mul_le_mul_right _ h
      nlinarith
    · exact h
    · exfalso
      have : (M - q.1 + 1) * r ≤ (M - p.1) * r := Nat.mul_le_mul_right _ h
      nlinarith
  have h1 : p.1 = q.1 := by omega
  have h2 : p.2 = q.2 := by rw [hpa] at he; omega
  exact Prod.ext h1 h2

theorem mem_waveSet_bounds {M r v : ℕ} {X : Finset ℕ} {p : ℕ × ℕ}
    (hp : p ∈ (Finset.Icc 1 (M - 1) ×ˢ Finset.Ioo v (r + v)).filter fun p => p.2 ∉ X) :
    1 ≤ p.1 ∧ p.1 ≤ M - 1 ∧ v < p.2 ∧ p.2 < r + v ∧ p.2 ∉ X := by
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
  exact ⟨h1, h2, h3, h4, h5⟩

theorem mem_presentWaveSet_bounds {M r v : ℕ} {Y : Finset ℕ} {p : ℕ × ℕ}
    (hp : p ∈ presentWaveSet M r v Y) :
    1 ≤ p.1 ∧ p.1 ≤ M - 1 ∧ v < p.2 ∧ p.2 < r + v ∧ p.2 ∈ Y := by
  unfold presentWaveSet at hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ioo] at hp
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hp
  exact ⟨h1, h2, h3, h4, h5⟩

/-- A returned exponent equals an outside exponent only at the input `r + s`. -/
theorem ret_eq_wave_input {M r v s j : ℕ} {p : ℕ × ℕ} (hvr : v < r) (hs : s ≤ v)
    (hp3 : v < p.2) (hp4 : p.2 < r + v) (he : s + j * r = waveExp M r p) : p.2 = r + s := by
  unfold waveExp at he
  obtain hjk | hjk | hjk : j ≤ M - p.1 ∨ j = M - p.1 + 1 ∨ M - p.1 + 2 ≤ j := by omega
  · have h1 := Nat.mul_le_mul_right r hjk
    generalize j * r = A at he h1
    generalize (M - p.1) * r = B at he h1
    omega
  · subst hjk
    have h1 : (M - p.1 + 1) * r = (M - p.1) * r + r := by ring
    rw [h1] at he
    generalize (M - p.1) * r = B at he
    omega
  · have h1 := Nat.mul_le_mul_right r hjk
    have h2 : (M - p.1 + 2) * r = (M - p.1) * r + 2 * r := by ring
    rw [h2] at h1
    generalize j * r = A at he h1
    generalize (M - p.1) * r = B at he h1
    omega

theorem waveExp_gt {M r v : ℕ} {p : ℕ × ℕ} (hp1 : 1 ≤ p.1) (hp2 : p.1 ≤ M - 1) (hp3 : v < p.2) :
    r + v < waveExp M r p := by
  unfold waveExp
  have : 1 * r ≤ (M - p.1) * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- **The ordinary support from the flags.**  For a finer of period `r > v`, contact `s ≤ v`,
present rows `X` containing `r + s` (by `ph:ordinary-flags`, `s ∈ X_W` and `r + X_W ⊆ X_J`), a seed
numerator vanishing at the present rows (the null record) and a seed of degree at most `N_J`,
the ordinary chart on the missing-row and present-column outside sets satisfies the support
hypotheses. -/
theorem chartSupport_of_flags {M r v s : ℕ} (hvr : v < r) (hs : s ≤ v) (X Y : Finset ℕ)
    (P' G' : K[X]) (hrs : r + s ∈ X) (hPnull : ∀ x ∈ X, P'.coeff x = 0)
    (hPdeg : P'.natDegree ≤ r + v) (hGdeg : G'.natDegree ≤ r + v) :
    ChartSupport M r s (ordinaryWaveSet M r v X) (presentWaveSet M r v Y) P' G' where
  r_pos := by omega
  injA := waveExp_injOn M r v _ fun p hp => by
    have := mem_waveSet_bounds hp; omega
  injB := waveExp_injOn M r v _ fun p hp => by
    have := mem_presentWaveSet_bounds hp; omega
  disj := fun j _ p hp he => by
    obtain ⟨-, -, h3, h4, h5⟩ := mem_waveSet_bounds hp
    exact h5 (ret_eq_wave_input hvr hs h3 h4 he ▸ hrs)
  seedP_ret := fun j hj => by
    rw [Finset.mem_Icc] at hj
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 1 := by omega
      rw [one_mul, add_comm]; exact hPnull _ hrs
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have : 2 * r ≤ j * r := Nat.mul_le_mul_right r h
      omega
  seedP_wave := fun p hp => by
    obtain ⟨h1, h2, h3, -, -⟩ := mem_waveSet_bounds hp
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg (waveExp_gt h1 h2 h3))
  seedG_wave := fun p hp => by
    obtain ⟨h1, h2, h3, -, -⟩ := mem_presentWaveSet_bounds hp
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGdeg (waveExp_gt h1 h2 h3))

/-- **The mixed support from the flags.**  For a mixed finer with `r + s` an absent finer column
(by `ph:mixed-flags`, `s ∉ Y_W`), a seed denominator vanishing at the absent columns up to `N_J`,
and a seed of degree at most `N_J`, the mixed chart satisfies the support hypotheses. -/
theorem mixedChartSupport_of_flags {M r v s : ℕ} (hvr : v < r) (hs : s ≤ v) (X Y : Finset ℕ)
    (P' G' : K[X]) (hrs : r + s ∉ Y) (hGnull : ∀ y ≤ r + v, y ∉ Y → G'.coeff y = 0)
    (hPdeg : P'.natDegree ≤ r + v) (hGdeg : G'.natDegree ≤ r + v) :
    MixedChartSupport M r s (missingWaveSet M r v X) (presentWaveSet M r v Y) P' G' where
  r_pos := by omega
  injA := waveExp_injOn M r v _ fun p hp => by
    have := mem_waveSet_bounds hp; omega
  injB := waveExp_injOn M r v _ fun p hp => by
    have := mem_presentWaveSet_bounds hp; omega
  disj := fun j _ p hp he => by
    obtain ⟨-, -, h3, h4, h5⟩ := mem_presentWaveSet_bounds hp
    exact hrs (ret_eq_wave_input hvr hs h3 h4 he ▸ h5)
  seedG_ret := fun j hj => by
    rw [Finset.mem_Icc] at hj
    rcases Nat.lt_or_ge j 2 with h | h
    · obtain rfl : j = 1 := by omega
      rw [one_mul, add_comm]; exact hGnull _ (by omega) hrs
    · refine coeff_eq_zero_of_natDegree_lt ?_
      have : 2 * r ≤ j * r := Nat.mul_le_mul_right r h
      omega
  seedP_wave := fun p hp => by
    obtain ⟨h1, h2, h3, -, -⟩ := mem_waveSet_bounds hp
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hPdeg (waveExp_gt h1 h2 h3))
  seedG_wave := fun p hp => by
    obtain ⟨h1, h2, h3, -, -⟩ := mem_presentWaveSet_bounds hp
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hGdeg (waveExp_gt h1 h2 h3))

/-- `ph:ordinary-flags` puts `r + s` among the finer rows: `s ∈ X_W` and `r + X_W ⊆ X_J`. -/
theorem ordinary_rs_mem {r s : ℕ} {XW XJ : Finset ℕ} (hs : s ∈ XW) (h : ∀ x ∈ XW, r + x ∈ XJ) :
    r + s ∈ XJ := h s hs

/-- `ph:mixed-flags` leaves `r + s` out of the finer columns
`Y_J = (Y_W ∪ {s}) ∪ C_- ∪ (r + (Y_W \ {t}))` when `s ∉ Y_W`, `Y_W ∪ {s} ⊆ [0, v]` and
`C_- ⊆ (v, r)`. -/
theorem mixed_rs_not_mem {r v s t : ℕ} {YW Cm : Finset ℕ} (hvr : v < r) (hs : s ≤ v)
    (hsY : s ∉ YW) (hYW : ∀ y ∈ YW, y ≤ v) (hCm : ∀ c ∈ Cm, v < c ∧ c < r) :
    r + s ∉ (insert s YW) ∪ Cm ∪ ((YW.erase t).image (r + ·)) := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, not_or]
  refine ⟨⟨⟨by omega, fun h => by have := hYW _ h; omega⟩, fun h => by
    have := hCm _ h; omega⟩, ?_⟩
  rintro ⟨y, ⟨-, hy⟩, he⟩
  exact hsY (by rwa [show y = s by omega] at hy)

end Direct

section FixedWord

open PowerSeries

variable {k : ℕ}

/-- The fixed matrix `N_{a,b} = h_{x_a - c_b}` of the fixed-word solve, on the fixed rows `x` and
the unknown denominator columns `c`, zero when `x_a < c_b`. -/
noncomputable def fixedMatrix (H : PowerSeries K) (x c : Fin k → ℕ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun a b => if c b ≤ x a then coeff (x a - c b) H else 0

/-- The denominator with seed `G₀` and unknown coefficients `g` at the columns `c`. -/
noncomputable def denomWith (G₀ : PowerSeries K) (c : Fin k → ℕ) (g : Fin k → K) :
    PowerSeries K :=
  G₀ + ∑ b, PowerSeries.C (g b) * PowerSeries.X ^ c b

theorem coeff_denomWith_mul (G₀ H : PowerSeries K) (c : Fin k → ℕ) (g : Fin k → K) (x : ℕ) :
    coeff x (denomWith G₀ c g * H)
      = coeff x (G₀ * H) + ∑ b, g b * (if c b ≤ x then coeff (x - c b) H else 0) := by
  unfold denomWith
  rw [add_mul, map_add, Finset.sum_mul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']

/-- The fixed-row conditions as a linear system: `N g = -b` with `b_a = [z^{x_a}](G₀ H)`. -/
theorem fixedWord_system (G₀ H : PowerSeries K) (x c : Fin k → ℕ) (g : Fin k → K)
    (hnull : ∀ a, coeff (x a) (denomWith G₀ c g * H) = 0) :
    (fixedMatrix H x c).mulVec g = -fun a => coeff (x a) (G₀ * H) := by
  funext a
  have e := hnull a
  rw [coeff_denomWith_mul] at e
  simp only [Matrix.mulVec, dotProduct, fixedMatrix, Matrix.of_apply, Pi.neg_apply]
  have hc : ∑ b, (if c b ≤ x a then coeff (x a - c b) H else 0) * g b
      = ∑ b, g b * (if c b ≤ x a then coeff (x a - c b) H else 0) :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [hc]
  linear_combination e

/-- **The fixed-word solve.**  When the fixed determinant is a unit, the unknown denominator
coefficients are `g = -N⁻¹ b`: the denominator is a rational function of the whole series. -/
theorem fixedWord_solve (G₀ H : PowerSeries K) (x c : Fin k → ℕ) (g : Fin k → K)
    (hdet : IsUnit (fixedMatrix H x c).det)
    (hnull : ∀ a, coeff (x a) (denomWith G₀ c g * H) = 0) :
    g = -(fixedMatrix H x c)⁻¹.mulVec fun a => coeff (x a) (G₀ * H) := by
  have e := congrArg (fun v => (fixedMatrix H x c)⁻¹.mulVec v) (fixedWord_system G₀ H x c g hnull)
  simp only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec,
    Matrix.mulVec_neg] at e
  exact e

/-- **Uniqueness of the fixed-word solve**: two denominators with the same seed meeting the same
fixed-row conditions agree, and so do the numerators `G H`. -/
theorem fixedWord_unique (G₀ H : PowerSeries K) (x c : Fin k → ℕ) (g g' : Fin k → K)
    (hdet : IsUnit (fixedMatrix H x c).det)
    (hnull : ∀ a, coeff (x a) (denomWith G₀ c g * H) = 0)
    (hnull' : ∀ a, coeff (x a) (denomWith G₀ c g' * H) = 0) :
    g = g' ∧ denomWith G₀ c g * H = denomWith G₀ c g' * H := by
  have h : g = g' := by
    rw [fixedWord_solve G₀ H x c g hdet hnull, fixedWord_solve G₀ H x c g' hdet hnull']
  exact ⟨h, by rw [h]⟩

/-- **`ph:source-chart`, the inverse map on the open set.**  Two ordinary chart points whose
denominators share the fixed seed `G₀` and the unknown columns `c`, whose numerators vanish on the
fixed rows `x`, and whose quotients are the same whole series `H`, with the fixed determinant a
unit, have the same returned coefficients, the same outside coefficients, and seeds agreeing off
the returned and outside exponents. -/
theorem ordinary_chart_injective {M r s : ℕ} {A B : Finset (ℕ × ℕ)} (G₀ H : PowerSeries K)
    (x c : Fin k → ℕ) (hdet : IsUnit (fixedMatrix H x c).det)
    {P₁ G₁ P₂ G₂ : K[X]} (h₁ : ChartSupport M r s A B P₁ G₁) (h₂ : ChartSupport M r s A B P₂ G₂)
    (R₁ R₂ : ℕ → K) (α₁ α₂ β₁ β₂ : ℕ × ℕ → K) (g₁ g₂ : Fin k → K)
    (hden₁ : (ordinaryGFull M r G₁ B β₁ : PowerSeries K) = denomWith G₀ c g₁)
    (hden₂ : (ordinaryGFull M r G₂ B β₂ : PowerSeries K) = denomWith G₀ c g₂)
    (hH₁ : (ordinaryGFull M r G₁ B β₁ : PowerSeries K) * H = ordinaryPFull M r s P₁ R₁ A α₁)
    (hH₂ : (ordinaryGFull M r G₂ B β₂ : PowerSeries K) * H = ordinaryPFull M r s P₂ R₂ A α₂)
    (hrow₁ : ∀ a, (ordinaryPFull M r s P₁ R₁ A α₁).coeff (x a) = 0)
    (hrow₂ : ∀ a, (ordinaryPFull M r s P₂ R₂ A α₂).coeff (x a) = 0) :
    (∀ e, e ∉ retExps M r s → e ∉ waveExps M r A → P₁.coeff e = P₂.coeff e) ∧
      (∀ e, e ∉ waveExps M r B → G₁.coeff e = G₂.coeff e) ∧
      (∀ j ∈ Finset.Icc 1 M, R₁ j = R₂ j) ∧ (∀ p ∈ A, α₁ p = α₂ p) ∧
        ∀ p ∈ B, β₁ p = β₂ p := by
  have hn₁ : ∀ a, coeff (x a) (denomWith G₀ c g₁ * H) = 0 := fun a => by
    rw [← hden₁, hH₁, Polynomial.coeff_coe]; exact hrow₁ a
  have hn₂ : ∀ a, coeff (x a) (denomWith G₀ c g₂ * H) = 0 := fun a => by
    rw [← hden₂, hH₂, Polynomial.coeff_coe]; exact hrow₂ a
  obtain ⟨hg, hGH⟩ := fixedWord_unique G₀ H x c g₁ g₂ hdet hn₁ hn₂
  have hP : ordinaryPFull M r s P₁ R₁ A α₁ = ordinaryPFull M r s P₂ R₂ A α₂ := by
    apply Polynomial.coe_injective
    rw [← hH₁, ← hH₂, hden₁, hden₂, hGH]
  have hG : ordinaryGFull M r G₁ B β₁ = ordinaryGFull M r G₂ B β₂ := by
    apply Polynomial.coe_injective
    rw [hden₁, hden₂, hg]
  have e₁ := ordinary_chart_recover h₁ R₁ α₁ β₁
  have e₂ := ordinary_chart_recover h₂ R₂ α₂ β₂
  refine ⟨fun e he1 he2 => ?_, fun e he => ?_, fun j hj => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · rw [← e₁.1 e he1 he2, ← e₂.1 e he1 he2, hP]
  · rw [← e₁.2.1 e he, ← e₂.2.1 e he, hG]
  · rw [← e₁.2.2.1 j hj, ← e₂.2.2.1 j hj, hP]
  · rw [← e₁.2.2.2.1 p hp, ← e₂.2.2.2.1 p hp, hP]
  · rw [← e₁.2.2.2.2 p hp, ← e₂.2.2.2.2 p hp, hG]

end FixedWord

end SkewRibbonRecognition.Comparison
