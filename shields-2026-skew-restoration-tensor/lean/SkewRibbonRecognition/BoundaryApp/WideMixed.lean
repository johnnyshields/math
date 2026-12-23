-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/BoundaryApp/WideMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/BoundaryApp/WideMixed.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/BoundaryApp/WideMixed.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.BoundaryApp.WideOrdinary
import SkewGluing.FoldSupplied.HypMixed

/-!
# A mixed finer under a wide upper mark

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Wide upper marks" (`app:boundary`,
`rt:wide`, mixed finer).

Let `E = V ∘_μ J` be a proper chart of period `r` with a mixed mark, carrying a legal upper mark of
width `w > r` and period `Q` with `r ∤ Q`.  In case (d) the finer `B` word has the full period `r`
and the `A` word has period `r` off the two phase classes; the upper comparisons make the `B` word
constant on every class modulo `g = gcd (r, Q)`, so `g > 1` (`B_v = 1`, `B_r = 0`), and the `A`
word constant off the two phase classes.  These are the class hypotheses of the mixed residue fold,
which gives a proper legal case-(d) chart of `J` of period `g`, lifted to `E` by aligned
composition (`wide_mixed_d`).  Case (c) is transported by antitransposition (`wide_mixed`).

**Differs from the paper's route.**  The paper builds the period-`g` inner from the window counts;
here the class conditions are fed to the mixed residue fold of the companion gluing paper, which
carries that construction.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.MarkedInner SkewGluing.FoldSupplied ResidueCycles

/-- A residue class of a set whose members follow one proposition is full or empty. -/
theorem class_full_or_empty {S : Finset ℕ} {g r ρ : ℕ} {P : Prop}
    (h : ∀ j, j < r / g → (j * g + ρ ∈ S ↔ P)) :
    (∀ j, j < r / g → j * g + ρ ∈ S) ∨ (∀ j, j < r / g → j * g + ρ ∉ S) := by
  by_cases hP : P
  · exact Or.inl fun j hj => (h j hj).mpr hP
  · exact Or.inr fun j hj hm => hP ((h j hj).mp hm)

variable {μ ω : MarkedInner} {V : Diagram}

/-- **`rt:wide`, case-(d) finer.** -/
theorem wide_mixed_d (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hW : μ.W.Nonempty)
    (hcd : μ.case = .d) (hω : ω.IsLegal) (hE : ω.E = μ.compose V)
    (hrw : μ.period < ω.width) (hnd : ¬ μ.period ∣ ω.period) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
      ψ.period = Int.gcd μ.period ω.period := by
  classical
  have hl : μ.IsLegalNonempty := ⟨hχ.2.2.2, hW⟩
  have hV : IsConnectedSkew V := hχ.1
  obtain ⟨-, -, hV2, hNnat⟩ := Lines.chart_numerics hχ
  change 2 ≤ span V at hV2
  change span (μ.compose V) = span V * μ.period.toNat + μ.width at hNnat
  obtain ⟨s, t, hph⟩ := hl.exists_phases
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  set r : ℕ := μ.period.toNat with hrdef
  have hq := hl.1.period_pos
  have hrc : ((r : ℕ) : ℤ) = μ.period := Int.toNat_of_nonneg hq.le
  have hvr := hl.width_lt_period
  have hv1 := hl.width_pos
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
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  have hωl : ω.IsLegalNonempty := ⟨hω, hωW⟩
  set w : ℤ := ω.widthZ with hwdef
  have hrw' : (r : ℤ) < w := by rw [hrc]; exact hrw
  have hspω : (span E : ℤ) = Q + w := by rw [← hE]; exact hω.1.span_eq
  set L : ℕ := span E - 1 with hLdef
  have hL : (L : ℤ) = Q + w - 1 := by
    have hw1 := hωl.width_pos
    have : 1 ≤ span E := by omega
    rw [hLdef]; push_cast [this]; omega
  have hQw : Q + w - 1 ≤ (L : ℤ) := by omega
  -- the words
  obtain ⟨pA, pB⟩ := hl.gluing_coding_periodic hV hph
  rw [hcd] at pA pB
  change PeriodWords.PeriodExcept L r {t, s} (wordA E) at pA
  change PeriodWords.PeriodExcept L r ∅ (wordB E) at pB
  have pB' : PeriodWords.PeriodExcept L r ∅ (fun x => -wordB E x) := by
    intro x hx hs; show -wordB E x = -wordB E (x + r); rw [pB x hx hs]
  have hupA : ∀ i, 1 ≤ i → i ≤ w - 1 → wordA E (i + Q) ≤ wordA E i := by
    intro i h1 h2; rw [← hE]; exact wordA_upper_le hωl h1 h2
  have hupB : ∀ i, 1 ≤ i → i ≤ w - 1 → -wordB E (i + Q) ≤ -wordB E i := by
    intro i h1 h2; rw [← hE]; have := wordB_upper_le hωl h1 h2; linarith
  have hr0 : 0 < r := by omega
  have eqB : ∀ x y : ℤ, 1 ≤ x → x ≤ L → 1 ≤ y → y ≤ L → x % (g : ℤ) = y % g →
      wordB E x = wordB E y := by
    intro x y h1 h2 h3 h4 hxy
    have := eq_of_upper_le (f := fun x => -wordB E x) (H := ∅) hr0 hrw'.le hQpos hQw pB' hupB
      h1 h2 h3 h4 (by rw [hrc, ← hgdef]; exact hxy) (by simp) (Or.inl hrw')
    have e : -wordB E x = -wordB E y := this
    linarith
  have eqA : ∀ x y : ℤ, 1 ≤ x → x ≤ L → 1 ≤ y → y ≤ L → x % (g : ℤ) = y % g →
      x % (g : ℤ) ≠ t % g → x % (g : ℤ) ≠ s % g → wordA E x = wordA E y := by
    intro x y h1 h2 h3 h4 hxy hxt hxs
    refine eq_of_upper_le (H := {t, s}) hr0 hrw'.le hQpos hQw pA hupA h1 h2 h3 h4
      (by rw [hrc, ← hgdef]; exact hxy) ?_ (Or.inl hrw')
    intro h hh
    rw [hrc, ← hgdef]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · exact fun e => hxt e.symm
    · exact fun e => hxs e.symm
  -- the caps
  obtain ⟨-, -, -, -, hBv, hBr⟩ := hl.caps_d hV hcd hph
  change wordB E μ.widthZ = 1 at hBv
  change wordB E μ.period = 0 at hBr
  rw [← hrc] at hBr
  have hSE : (span E : ℤ) = span V * r + μ.widthZ := by
    rw [hNnat]; push_cast; rfl
  have hrL : (r : ℤ) ≤ L := by
    have : (2 : ℤ) * r ≤ (span V : ℤ) * r := by
      have : (2 : ℤ) ≤ span V := by exact_mod_cast hV2
      nlinarith
    have hwr : μ.widthZ < (r : ℤ) := by rw [hrc]; exact hvr
    have hL' : (L : ℤ) = span E - 1 := by
      rw [hLdef]; have : 1 ≤ span E := by omega
      push_cast [this]; ring
    linarith
  -- `g ≥ 2`
  have hg2 : 2 ≤ g := by
    by_contra hlt
    have hg1 : g = 1 := by
      have : 0 < g := Nat.pos_of_dvd_of_pos hgr' (by omega)
      omega
    have hvr' : μ.widthZ < (r : ℤ) := by rw [hrc]; exact hvr
    have := eqB μ.widthZ r (by omega) (by omega) (by omega) hrL (by rw [hg1]; simp)
    omega
  have hgpos : 0 < g := by omega
  -- the first window
  have hJA : ∀ k : ℕ, 1 ≤ k → k < r → wordA μ.E k = wordA E k :=
    fun k h1 h2 => wordA_E_eq_compose hl hV h1 h2
  have hJB : ∀ k : ℕ, 1 ≤ k → k < r → wordB μ.E k = wordB E k :=
    fun k h1 h2 => wordB_E_eq_compose hl hV h1 h2
  have hjg : ∀ ρ j : ℕ, ρ < g → j < r / g → j * g + ρ < r := by
    intro ρ j hρ hj
    obtain ⟨R, hR⟩ := hgr'
    rw [hR, Nat.mul_div_cancel_left _ hgpos] at hj
    rw [hR]
    have : (j + 1) * g ≤ R * g := Nat.mul_le_mul_right g hj
    nlinarith
  have hmodg : ∀ ρ j : ℕ, ρ < g → ((j * g + ρ : ℕ) : ℤ) % (g : ℤ) = ρ := by
    intro ρ j hρ
    push_cast
    rw [show ((j : ℤ) * g + ρ) = ρ + g * j by ring, Int.add_mul_emod_self_left]
    exact Int.emod_eq_of_lt (by omega) (by omega)
  have hrg : (r : ℤ) % (g : ℤ) = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast hgr')
  have hB : FullOrEmptyAll (mixRowSet μ.E r) g r := by
    intro ρ hρ
    by_cases hρ0 : ρ = 0
    · subst hρ0
      refine Or.inr fun j hj hm => ?_
      unfold mixRowSet at hm
      simp only [Finset.mem_filter, Finset.mem_range, add_zero] at hm
      obtain ⟨hk, hk1, hk2⟩ := hm
      rw [hJB _ hk1 hk] at hk2
      have := eqB (j * g : ℕ) r (by exact_mod_cast hk1) (by omega) (by omega) hrL (by
        have := hmodg 0 j hgpos; simp only [add_zero, Nat.cast_zero] at this; rw [this, hrg])
      omega
    · apply class_full_or_empty (P := wordB E ρ = 1)
      intro j hj
      have hk := hjg ρ j hρ hj
      have hk1 : 1 ≤ j * g + ρ := by omega
      unfold mixRowSet
      simp only [Finset.mem_filter, Finset.mem_range, hk, hk1, true_and]
      rw [hJB _ hk1 hk]
      have := eqB ((j * g + ρ : ℕ) : ℤ) ρ (by exact_mod_cast hk1) (by omega) (by omega)
        (by omega) (by rw [hmodg ρ j hρ, Int.emod_eq_of_lt (by omega) (by omega)])
      rw [this]
  have hC : FullOrEmptyOff2 (mixColSet μ.E r t.toNat) g r t.toNat s.toNat := by
    have htc : (t.toNat : ℤ) = t := Int.toNat_of_nonneg ht1
    have hsc : (s.toNat : ℤ) = s := Int.toNat_of_nonneg (by omega)
    intro ρ hρ hρt hρs
    have hρt' : (ρ : ℤ) ≠ t % g := by
      intro e; apply hρt; rw [← htc] at e; exact_mod_cast e
    have hρs' : (ρ : ℤ) ≠ s % g := by
      intro e; apply hρs; rw [← hsc] at e; exact_mod_cast e
    have hne_t : ∀ j, j < r / g → j * g + ρ ≠ t.toNat := by
      intro j hj e
      apply hρt'
      rw [← hmodg ρ j hρ, e, htc]
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have ht0 : 1 ≤ t := by
        by_contra h0
        have : t = 0 := by omega
        apply hρt'; rw [this]; simp
      have hAr : wordA E r = 1 := by
        have := hl.wordA_period_d hV hV2 hcd hph ht0
        rw [← hrc] at this; exact this
      refine Or.inl fun j hj => ?_
      unfold mixColSet nativeColSet
      rw [Finset.mem_erase]
      refine ⟨hne_t j hj, ?_⟩
      rw [Finset.mem_insert]
      by_cases hj0 : j = 0
      · left; simp [hj0]
      · right
        have hk := hjg 0 j hgpos hj
        have hk1 : 1 ≤ j * g + 0 := by
          have : 1 ≤ j := by omega
          nlinarith
        simp only [Finset.mem_filter, Finset.mem_range, hk, hk1, true_and]
        rw [hJA _ hk1 hk]
        have := eqA ((j * g + 0 : ℕ) : ℤ) r (by exact_mod_cast hk1) (by omega) (by omega) hrL
          (by rw [hmodg 0 j hgpos, hrg]; simp) (by rw [hmodg 0 j hgpos]; simpa using hρt')
          (by rw [hmodg 0 j hgpos]; simpa using hρs')
        rw [this, hAr]
    · apply class_full_or_empty (P := wordA E ρ = 1)
      intro j hj
      have hk := hjg ρ j hρ hj
      have hk1 : 1 ≤ j * g + ρ := by omega
      unfold mixColSet nativeColSet
      rw [Finset.mem_erase, Finset.mem_insert]
      have hk0 : j * g + ρ ≠ 0 := by omega
      simp only [hne_t j hj, hk0, ne_eq, not_false_eq_true, true_and, false_or,
        Finset.mem_filter, Finset.mem_range, hk, hk1]
      rw [hJA _ hk1 hk]
      have := eqA ((j * g + ρ : ℕ) : ℤ) ρ (by exact_mod_cast hk1) (by omega) (by omega) (by omega)
        (by rw [hmodg ρ j hρ, Int.emod_eq_of_lt (by omega) (by omega)])
        (by rw [hmodg ρ j hρ]; exact hρt') (by rw [hmodg ρ j hρ]; exact hρs')
      rw [this]
  obtain ⟨χ', -, -, -, -, -, -, -, -, -, h1, h2, -, h4, -⟩ := mixed_fold_lift (χ := ⟨V, μ⟩) (F := E) hχ
    ⟨0, by rw [SkewGluing.translate_zero]; rfl⟩ hcd hW hph hg2 hgr' hglt hB hC
  exact ⟨χ', h1, h2, h4⟩

/-- **`rt:wide`, mixed finer.** -/
theorem wide_mixed (hχ : (⟨V, μ⟩ : Chart).IsProperLegal) (hmix : μ.case.IsMixed)
    (hω : ω.IsLegal) (hE : ω.E = μ.compose V) (hrw : μ.period < ω.width)
    (hnd : ¬ μ.period ∣ ω.period) :
    ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
      ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
      ψ.score < (⟨V, μ⟩ : Chart).score := by
  have hq : 0 < μ.period := hχ.2.2.2.period_pos
  have hW : μ.W.Nonempty := by
    by_contra hne
    have hWe := Finset.not_nonempty_iff_eq_empty.mp hne
    have hc : μ.case = .a := by
      have h := hχ.eq_emptyMarkH hWe
      change μ = _ at h
      rw [h]; rfl
    rcases hmix with h | h <;> rw [hc] at h <;> cases h
  have hωW : ω.W.Nonempty := by
    by_contra hne
    have := MarkedInner.width_eq_zero_of_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hne)
    omega
  have finish : ∀ ψ : Chart, ψ.IsProperLegal → ψ.IsChartOf (μ.compose V) →
      ψ.period = Int.gcd μ.period ω.period →
      ∃ ψ : Chart, ψ.IsProperLegal ∧ ψ.IsChartOf (μ.compose V) ∧
        ψ.period = Int.gcd μ.period ω.period ∧ ψ.ω.width = μ.width % Int.gcd μ.period ω.period ∧
        ψ.score < (⟨V, μ⟩ : Chart).score := by
    intro ψ h1 h2 h3
    have hgr : ((Int.gcd μ.period ω.period : ℕ) : ℤ) ∣ μ.period := Int.gcd_dvd_left _ _
    have hglt : ((Int.gcd μ.period ω.period : ℕ) : ℤ) < μ.period := by
      have hle := Int.le_of_dvd hq hgr
      rcases lt_or_eq_of_le hle with h | h
      · exact h
      · exfalso; apply hnd; rw [← h]; exact Int.gcd_dvd_right _ _
    obtain ⟨e1, e2⟩ := fold_score hχ h1 h2 h3 hgr hglt
    exact ⟨ψ, h1, h2, h3, e1, e2⟩
  rcases hmix with hcc | hcd
  · have hχ' : (⟨V, μ.anti⟩ : Chart).IsProperLegal := Chart.IsProperLegal.at (χ := ⟨V, μ⟩) hχ hW
    have hW' : μ.anti.W.Nonempty := by
      change (antitranspose μ.W).Nonempty
      exact antitranspose_nonempty_iff.mpr hW
    have hcd' : μ.anti.case = .d := by rw [anti_case, hcc]; rfl
    have hω' : ω.anti.IsLegal := isLegal_anti hω hωW
    have hE' : ω.anti.E = μ.anti.compose V := by
      rw [anti_E, hE]; exact antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1
    have hrw' : μ.anti.period < ω.anti.width := by rw [period_anti, width_anti]; exact hrw
    have hnd' : ¬ μ.anti.period ∣ ω.anti.period := by rw [period_anti, period_anti]; exact hnd
    obtain ⟨ψ, h1, h2, h3⟩ := wide_mixed_d hχ' hW' hcd' hω' hE' hrw' hnd'
    have h2' : ψ.IsChartOf (antitranspose (μ.compose V)) := by
      rw [antitranspose_compose_of_isLegal hχ.2.2.2 hχ.1]; exact h2
    obtain ⟨ψ', k1, k2, k3⟩ := chart_of_antitranspose h1 h2'
    rw [period_anti, period_anti] at h3
    exact finish ψ' k1 k2 (k3.trans h3)
  · obtain ⟨ψ, h1, h2, h3⟩ := wide_mixed_d hχ hW hcd hω hE hrw hnd
    exact finish ψ h1 h2 h3

end SkewRibbonRecognition
