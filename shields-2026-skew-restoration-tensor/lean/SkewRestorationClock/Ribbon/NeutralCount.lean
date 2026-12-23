/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/NeutralCount.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.NeutralSuffix
import SkewRestorationClock.Ribbon.RankLists

/-!
# Counts of starts in the neutral and initial heads

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `eq:suffix`, `lem:private-count`: "At `l = 0` necessarily
`r_0 = q - 1`, `j = q`, `z_1 = 0`"): for the local boards of an initial head and a neutral head with
`Alt` flags, the number `q` of starts of a color in the neutral head and the number `r₀` in the
initial head satisfy `q ≤ r₀`, or `q = r₀ + 1` and the neutral head has a start at `0`
(`neutral_count`).  If the alteration is at `a ≥ 1`, the neutral head has column `0` and no row `0`
(`alt_pos_zero`); if it is at `a = 0`, the two boards have the same starts of every color
(`startsColor_eq_of_alt_zero`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing SkewRestorationClock.Operators

open Classical in
theorem neutral_count {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} (eI : CI ≃ II)
    (eN : CN ≃ IN)
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ) {a : ℕ}
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI)
    (h0N : (0 : Fin (w + 1)) ∈ CN) (h0NI : (0 : Fin (w + 1)) ∉ IN) :
    (startsColor eN s₀).card ≤ (startsColor eI s₀).card ∨
      ((startsColor eN s₀).card = (startsColor eI s₀).card + 1 ∧ 0 ∈ startsColor eN s₀) := by
  obtain ⟨B, hB⟩ := exists_posComp_zero eN hwN h0N h0NI
  have hcol0 : 0 ∉ (boardFlags eI).2 := by
    simp only [boardFlags, Finset.mem_image, not_exists, not_and]
    intro x hx hx0
    exact h0I (by rwa [show x = 0 from Fin.ext hx0] at hx)
  have hI0 : ∀ k, 0 ≤ hAt (boardFlags eI) k := fun k => by
    rw [hAt_boardFlags eI hwI]; exact Int.natCast_nonneg _
  obtain ⟨h1, h2, h3, h4⟩ := suffix_sets (spanDetermined_spanColor s₀) hI0 halt.1 halt.2 hcol0 hB
    (σ, true) (w + 1)
  have e1 := startsColor_eq_startsOf_span heI hwI hs₀ hCS
  have e2 := startsColor_eq_startsOf_span heN hwN hs₀ hCS
  simp only [← e1, ← e2] at h1 h2 h3 h4
  set SI := startsColor eI s₀ with hSI
  set SN := startsColor eN s₀ with hSN
  have hsubI : ∀ s ∈ SI, s < w + 1 := fun s hs => by
    rw [hSI, mem_startsColor] at hs
    obtain ⟨c, -, rfl⟩ := hs; exact c.1.2
  have hsubN : ∀ s ∈ SN, s < w + 1 := fun s hs => by
    rw [hSN, mem_startsColor] at hs
    obtain ⟨c, -, rfl⟩ := hs; exact c.1.2
  have hTN : SN.filter (B < ·) = SI.filter (B < ·) := by
    ext s
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hs, hB'⟩; exact ⟨(h1 s hB' (hsubN s hs)).mpr hs, hB'⟩
    · rintro ⟨hs, hB'⟩; exact ⟨(h1 s hB' (hsubI s hs)).mp hs, hB'⟩
  have hSIc : SI.card = (SI.filter (· ≤ B)).card + (SI.filter (B < ·)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs; by_cases h : s ≤ B
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, by omega⟩
      · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
    · rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hSNc : SN.card = (SN.filter (· ≤ B)).card + (SN.filter (B < ·)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext s; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs; by_cases h : s ≤ B
        · exact Or.inl ⟨hs, h⟩
        · exact Or.inr ⟨hs, by omega⟩
      · rintro (⟨hs, -⟩ | ⟨hs, -⟩) <;> exact hs
    · rw [Finset.disjoint_left]; intro s h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
  have hZsub : SN.filter (· ≤ B) ⊆ {0} := fun s hs => by
    simp only [Finset.mem_filter] at hs
    simpa using h2 s hs.1 hs.2
  rcases Finset.subset_singleton_iff.mp hZsub with hZe | hZe
  · left
    rw [hSNc, hSIc, hZe, hTN]; simp
  · right
    have h0 : 0 ∈ SN := by
      have : 0 ∈ SN.filter (· ≤ B) := by rw [hZe]; simp
      exact (Finset.mem_filter.mp this).1
    have hAe : SI.filter (· ≤ B) = ∅ := by
      ext s
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      rintro ⟨hs, hsB⟩
      have := h4 h0 s hs
      omega
    refine ⟨?_, h0⟩
    rw [hSNc, hSIc, hZe, hAe, hTN]; simp; omega

section Degenerate

variable {w : ℕ} {CI II CN IN : Finset (Fin (w + 1))} {eI : CI ≃ II} {eN : CN ≃ IN}

/-- **If the alteration is at `a ≥ 1`, the neutral head has column `0` and no row `0`.** -/
theorem alt_pos_zero
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ)) {a : ℕ} (ha : 1 ≤ a)
    (halt : Alt (boardFlags eI) (boardFlags eN) a) (h0I : (0 : Fin (w + 1)) ∉ CI) :
    (0 : Fin (w + 1)) ∈ CN ∧ (0 : Fin (w + 1)) ∉ IN := by
  have h1 := halt.1 1
  rw [hAt_boardFlags eN hwN, hAt_boardFlags eI hwI] at h1
  simp only [le_refl, true_and, ha, ↓reduceIte] at h1
  have hz0 : ((0 : Fin (w + 1)) : ℕ) = 0 := rfl
  have hI : cross eI 1 = 0 := by
    refine cross_zero_of fun c hc => ?_
    have : (c : Fin (w + 1)) = 0 := Fin.ext (by omega)
    exact absurd (this ▸ c.2) h0I
  have hN : 0 < cross eN 1 := by omega
  obtain ⟨c, hc1, hc2⟩ := cross_pos hN
  have hc0 : (c : Fin (w + 1)) = 0 := Fin.ext (by omega)
  refine ⟨by rw [← hc0]; exact c.2, fun h0 => ?_⟩
  obtain ⟨c', hc'⟩ := eN.surjective ⟨0, h0⟩
  have h2 := hwN c'
  have h3 : ((eN c' : Fin (w + 1)) : ℕ) = 0 := by rw [hc']; rfl
  have hc'0 : c' = c := Subtype.ext (Fin.ext (by omega))
  rw [hc'0] at h3
  omega

/-- **If the alteration is at `0`, the neutral head has the starts of the initial head.** -/
theorem startsColor_eq_of_alt_zero
    (heI : ∀ c d : CI, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eI c : Fin (w + 1)) : ℕ) < ((eI d : Fin (w + 1)) : ℕ))
    (hwI : ∀ c : CI, ((c : Fin (w + 1)) : ℕ) ≤ ((eI c : Fin (w + 1)) : ℕ))
    (heN : ∀ c d : CN, ((c : Fin (w + 1)) : ℕ) < (d : Fin (w + 1)) →
      ((eN c : Fin (w + 1)) : ℕ) < ((eN d : Fin (w + 1)) : ℕ))
    (hwN : ∀ c : CN, ((c : Fin (w + 1)) : ℕ) ≤ ((eN c : Fin (w + 1)) : ℕ))
    {s₀ : Lambda} {σ : ℕ} (hs₀ : Prime s₀) (hCS : ColorSpan s₀ σ)
    (halt : Alt (boardFlags eI) (boardFlags eN) 0) (h0I : (0 : Fin (w + 1)) ∉ CI) :
    startsColor eN s₀ = startsColor eI s₀ := by
  classical
  have hz0 : ((0 : Fin (w + 1)) : ℕ) = 0 := rfl
  have hI1 : hAt (boardFlags eI) 1 = 0 := by
    rw [hAt_boardFlags eI hwI]
    have : cross eI 1 = 0 := by
      refine cross_zero_of fun c hc => ?_
      have : (c : Fin (w + 1)) = 0 := Fin.ext (by omega)
      exact absurd (this ▸ c.2) h0I
    simp [this]
  have hh : ∀ k, hAt (boardFlags eN) k = hAt (boardFlags eI) k := fun k => by
    have := halt.1 k
    have h0 : ¬ (1 ≤ k ∧ k ≤ 0) := by omega
    rw [if_neg h0, add_zero] at this
    exact this
  rw [startsColor_eq_startsOf_span heN hwN hs₀ hCS, startsColor_eq_startsOf_span heI hwI hs₀ hCS]
  ext x
  unfold startsOf
  simp only [Finset.mem_filter, Finset.mem_range]
  have hPC : ∀ a b, IsPosComp (boardFlags eN) a b ↔ IsPosComp (boardFlags eI) a b := fun a b => by
    unfold IsPosComp; simp only [hh]
  constructor
  · rintro ⟨hx, b, hP, hc⟩
    refine ⟨hx, b, (hPC x b).mp hP, ?_⟩
    have hx1 : 1 ≤ x := by
      by_contra hn
      have : x = 0 := by omega
      subst this
      have := hP.2.2.1 0 le_rfl hP.1
      rw [← hh] at hI1 
      simp only [zero_add] at this
      omega
    have := localFlags_congr (F := boardFlags eN) (G := boardFlags eI) (a := x) (b := b)
      (fun k hk _ => (halt.2 k (by omega)).1) (fun k hk _ => (halt.2 k (by omega)).2)
    rwa [this] at hc
  · rintro ⟨hx, b, hP, hc⟩
    refine ⟨hx, b, (hPC x b).mpr hP, ?_⟩
    have hx1 : 1 ≤ x := by
      by_contra hn
      have : x = 0 := by omega
      subst this
      have := hP.2.2.1 0 le_rfl hP.1
      simp only [zero_add] at this
      omega
    have := localFlags_congr (F := boardFlags eN) (G := boardFlags eI) (a := x) (b := b)
      (fun k hk _ => (halt.2 k (by omega)).1) (fun k hk _ => (halt.2 k (by omega)).2)
    rwa [this]

end Degenerate

end SkewRestorationClock.Ribbon
