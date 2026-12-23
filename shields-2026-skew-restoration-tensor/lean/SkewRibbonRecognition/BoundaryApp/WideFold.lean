-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/WideFold.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/WideFold.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/WideFold.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.UpperCharges
import SkewRibbonRecognition.BoundaryApp.ResidueCycles
import SkewGluing.FoldSupplied.MixedChart
import SkewGluing.MixedFold
import SkewGluing.Lines
import SkewGluing.NecessityReduction.Statements

/-!
# The residue fold of a finer under an upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" and "The upper width
equal to the finer period" (`app:boundary`, `rt:wide`, ordinary finer with `g > 1`; `rt:boundary`,
`g > 1`).

Let `E = V ∘_μ J` be a proper chart of period `r` with a nonempty case-(a) mark, carrying a legal
upper mark `ω` of width `w ≥ r` and period `Q`, `r ∤ Q`, with `g = gcd (r, Q) ≥ 2`.  The words of
`E` have period `r` off the finer holes (`shields-2026-skew-gluing.tex#lem:gluing-coding`), and the upper
comparisons
`rt:upper-charges` make them constant on every hole-free residue class modulo `g`
(`ResidueCycles.class_eq`).  Read on the first window, which is the window of `J`, these are the
class hypotheses of the ordinary residue fold, so `J` has a proper legal chart of period `g`, and
aligned composition lifts it to `E` (`wide_ordinary_a`).  Its score `(v mod g, g + v mod g)` is
strictly below `(v, r + v)` (`fold_score`).

**Differs from the paper's route.**  The paper builds the period-`g` inner and outer from the
drift and channel counts; here the class conditions are fed to the ordinary residue fold of the
companion gluing paper, which carries that construction.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewGluing.FoldSupplied ResidueCycles

/-- **The score of a fold.**  A proper legal chart of `E = V ∘_μ J` of period `g`, with `g ∣ r` and
`g < r`, has width `v mod g` and strictly smaller score than `(V, μ)`. -/
theorem fold_score {μ : MarkedInner} {V : Diagram} (hχ : (⟨V, μ⟩ : Chart).IsProperLegal)
    {ψ : Chart} (hψ : ψ.IsProperLegal) (hψE : ψ.IsChartOf (μ.compose V)) {g : ℕ}
    (hper : ψ.period = g) (hgr : (g : ℤ) ∣ μ.period) (hglt : (g : ℤ) < μ.period) :
    ψ.ω.width = μ.width % g ∧ ψ.score < (⟨V, μ⟩ : Chart).score := by
  obtain ⟨-, hwq, -, hN⟩ := Lines.chart_numerics hχ
  have hq := hχ.2.2.2.period_pos
  have hqc : ((μ.period.toNat : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hgr' : g ∣ μ.period.toNat := by
    rw [← hqc] at hgr; exact_mod_cast hgr
  have hglt' : g < μ.period.toNat := by omega
  have hψt : ψ.period.toNat = g := by rw [hper]; simp
  have hN' : span (μ.compose V) = span V * μ.period.toNat + μ.width := hN
  refine ⟨?_, ?_⟩
  · have h1 := hψ.width_eq_span_mod hψE
    change ψ.ω.width = span (μ.compose V) % ψ.period.toNat at h1
    rw [h1, hψt, hN', Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hgr']
    simp
  · rw [hψ.score_eq hψE, hχ.score_eq ⟨0, by rw [SkewGluing.translate_zero]⟩, hψt]
    exact score_lt_of_dvd hgr' hglt'

variable {μ ω : MarkedInner} {V : Diagram}

/-- The words of `E = V ∘_μ J` agree with those of `J` on `[1, r)`, and read the steps `r`. -/
theorem wordB_rep_zero (hl : μ.IsLegalNonempty) (hV : IsConnectedSkew V) (hV2 : 2 ≤ span V)
    (hca : μ.case = .a) {s t : ℤ} (hph : μ.IsPhases s t) :
    wordB (μ.compose V) (rep μ.period.toNat 0) = 0 := by
  simp only [rep, ite_true]
  exact wordB_compose_period hl hV hV2 hca hph

/-- **`rt:wide`, ordinary(a) finer with `g ≥ 2`; `rt:boundary`, ordinary(a) finer with `g ≥ 2`.**
The finer inner has a proper legal chart of period `g = gcd (r, Q)`, lifted to `E`. -/
theorem wide_ordinary_a (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hW : μ.W.Nonempty)
    (hca : μ.case = .a) (hω : ω.IsLegal) (hE : ω.E = μ.compose V)
    (hrw : μ.period ≤ ω.width) (hnd : ¬ μ.period ∣ ω.period)
    (hg2 : 2 ≤ Int.gcd μ.period ω.period) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
      ψ.period = Int.gcd μ.period ω.period := by
  classical
  have hl : μ.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hV : IsConnectedSkew V := hχ.1
  obtain ⟨-, -, hV2, -⟩ := Lines.chart_numerics hχ
  change 2 ≤ span V at hV2
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  set r : ℕ := μ.period.toNat with hrdef
  have hq := hl.1.period_pos
  have hrc : ((r : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hvr := hl.width_lt_period
  set E := μ.compose V with hEdef
  set Q : ℤ := ω.period with hQdef
  set g : ℕ := Int.gcd μ.period ω.period with hgdef
  have hgr : (g : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
  have hgQ : (g : ℤ) ∣ Q := Int.gcd_dvd_right _ _
  have hgr' : g ∣ r := by rw [← hrc] at hgr; exact_mod_cast hgr
  have hQpos : 0 < Q := hω.period_pos
  have hglt : g < r := by
    have hle : g ≤ r := Nat.le_of_dvd (by omega) hgr'
    rcases lt_or_eq_of_le hle with h | h
    · exact h
    · exfalso; apply hnd; rw [← hrc, ← h]; exact hgQ
  have hgpos : 0 < g := by omega
  -- the upper mark
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  have hωl : ω.IsLegalNonempty := ⟨hω, hωW⟩
  have hspω : (span E : ℤ) = Q + ω.widthZ := by rw [← hE]; exact hω.1.span_eq
  set L : ℕ := span E - 1 with hLdef
  have hL : (L : ℤ) = Q + ω.widthZ - 1 := by
    have hw1 := hωl.width_pos
    unfold MarkedInner.widthZ at hw1 hspω ⊢
    have : 1 ≤ span E := by omega
    rw [hLdef]; push_cast [this]; omega
  have hwZ : ω.widthZ = ω.width := rfl
  have hrL : (r : ℤ) ≤ L := by omega
  -- the periodicity of the words
  obtain ⟨pA, pB⟩ := hl.gluing_coding_periodic hV hph
  rw [hca] at pA pB
  change PeriodWords.PeriodExcept L r {t} (wordA E) at pA
  change PeriodWords.PeriodExcept L r {s} (wordB E) at pB
  have pB' : PeriodWords.PeriodExcept L r {s} (fun x => -wordB E x) := by
    intro x hx hs; simp only [pB x hx hs]
  have hupA : ∀ i, 1 ≤ i → i ≤ ω.widthZ - 1 → wordA E (i + Q) ≤ wordA E i := by
    intro i h1 h2; rw [← hE]; exact wordA_upper_le hωl h1 h2
  have hupB : ∀ i, 1 ≤ i → i ≤ ω.widthZ - 1 → -wordB E (i + Q) ≤ -wordB E i := by
    intro i h1 h2; rw [← hE]; have := wordB_upper_le hωl h1 h2; linarith
  have hrw' : ((r : ℕ) : ℤ) ≤ ω.widthZ := by rw [hrc]; exact hrw
  have hQw : Q + ω.widthZ - 1 ≤ (L : ℤ) := by omega
  have hEc : IsConnectedSkew E := hl.isConnectedSkew_compose hV
  -- the class hypotheses of the fold
  have hrepB : ∀ ρ : ℕ, ρ < g → 1 ≤ rep r (ρ : ℤ) ∧ rep r (ρ : ℤ) ≤ r ∧
      rep r (ρ : ℤ) % (g : ℤ) = ρ := by
    intro ρ hρ
    have hb := rep_bounds (r := r) (ρ := ρ) (by omega) (by omega) (by omega)
    refine ⟨hb.1, hb.2, ?_⟩
    unfold rep
    split_ifs with h
    · have : (ρ : ℤ) = 0 := h
      rw [this]; exact Int.emod_eq_zero_of_dvd (by rw [hrc]; exact hgr)
    · exact Int.emod_eq_of_lt (by omega) (by omega)
  have hpos : 0 < r := by omega
  have hB : FullOrEmptyOff (nativeRowSet μ.E r s.toNat) g r s.toNat := by
    refine fullOrEmptyOff_of_residues hgpos hgr' (fun ρ => wordB E (rep r (ρ : ℤ))) ?_ ?_
    · intro k hk1 hk2 hne
      have hks : k ≠ s.toNat := fun h => hne (by rw [h])
      have hJ := wordB_E_eq_compose hl hV hk1 hk2
      have hrep := hrepB (k % g) (Nat.mod_lt _ hgpos)
      have hcl : ((k : ℤ)) % (Int.gcd ((r : ℕ) : ℤ) Q : ℤ) =
          rep r ((k % g : ℕ) : ℤ) % (Int.gcd ((r : ℕ) : ℤ) Q : ℤ) := by
        rw [hrc, ← hgdef, hrep.2.2]; push_cast; rfl
      have heq := class_eq (f := fun x => -wordB E x) (H := {s}) hpos hrw' hQpos hQw pB' hupB
        (x := k) (y := rep r ((k % g : ℕ) : ℤ)) (by omega) (by omega) hrep.1 (by omega) hcl
        (by
          intro h hh
          rw [Finset.mem_singleton] at hh
          rw [hh, hrc, ← hgdef]
          intro hc; apply hne
          have : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
          rw [← this] at hc
          exact_mod_cast hc.symm)
        (by
          intro _ z hz1 hz2
          have hb := Lines.wordB_bit hEc hz1 (by omega)
          have h0 := wordB_compose_period hl hV hV2 hca hph
          change -wordB E z ≤ -wordB E (r : ℕ)
          rw [h0]; omega)
      unfold nativeRowSet
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hks, false_or]
      constructor
      · rintro ⟨-, -, h⟩
        rw [hJ] at h; linarith
      · intro h
        refine ⟨hk2, hk1, ?_⟩
        rw [hJ]; linarith
    · intro _
      have hs0 : (0 : ℕ) ≠ s.toNat := by omega
      have h0 := wordB_rep_zero hl hV hV2 hca hph
      simp only [Nat.cast_zero]
      rw [h0]
      simp [nativeRowSet, hs0]
  have hC : FullOrEmptyOff (nativeColSet μ.E r) g r t.toNat := by
    have htc : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht1
    have hA1 : t ≠ 0 → wordA E (r : ℤ) = 1 :=
      fun ht0 => wordA_compose_period hl hV hV2 hca hph ht0
    refine fullOrEmptyOff_of_residues hgpos hgr' (fun ρ => wordA E (rep r (ρ : ℤ))) ?_ ?_
    · intro k hk1 hk2 hne
      have hJ := wordA_E_eq_compose hl hV hk1 hk2
      have hrep := hrepB (k % g) (Nat.mod_lt _ hgpos)
      have hcl : ((k : ℤ)) % (Int.gcd ((r : ℕ) : ℤ) Q : ℤ) =
          rep r ((k % g : ℕ) : ℤ) % (Int.gcd ((r : ℕ) : ℤ) Q : ℤ) := by
        rw [hrc, ← hgdef, hrep.2.2]; push_cast; rfl
      have hnt : t % (g : ℤ) ≠ (k : ℤ) % g := by
        intro hc; apply hne
        rw [← htc] at hc
        exact_mod_cast hc.symm
      have heq := class_eq (f := wordA E) (H := {t}) hpos hrw' hQpos hQw pA hupA
        (x := k) (y := rep r ((k % g : ℕ) : ℤ)) (by omega) (by omega) hrep.1 (by omega) hcl
        (by
          intro h hh
          rw [Finset.mem_singleton] at hh
          rw [hh, hrc, ← hgdef]
          exact hnt)
        (by
          intro hk0 z hz1 hz2
          have hb := Lines.wordA_bit hEc hz1 (by omega)
          have ht0 : t ≠ 0 := by
            intro h0; apply hnt; rw [h0]; rw [hrc, ← hgdef] at hk0; simp [hk0]
          rw [hA1 ht0]; omega)
      unfold nativeColSet
      have hk0 : k ≠ 0 := by omega
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hk0, false_or]
      constructor
      · rintro ⟨-, -, h⟩
        rw [hJ] at h; rw [← heq]; exact h
      · intro h
        refine ⟨hk2, hk1, ?_⟩
        rw [hJ, heq]; exact h
    · intro hne
      have ht0 : t ≠ 0 := by
        intro h0; apply hne; rw [h0]; simp
      simp only [Nat.cast_zero]
      have : wordA E (rep r 0) = 1 := by simp only [rep, ite_true]; exact hA1 ht0
      rw [this]
      simp [nativeColSet]
  obtain ⟨χ', -, -, -, -, -, -, -, h1, h2, -, h4, -⟩ := ordinary_fold_lift (χ := ⟨V, μ⟩) (F := E) hχ
    ⟨0, by rw [SkewGluing.translate_zero]; rfl⟩ hca hW hph hg2 hgr' hglt hB hC
  exact ⟨χ', h1, h2, h4⟩

end SkewRibbonRecognition
