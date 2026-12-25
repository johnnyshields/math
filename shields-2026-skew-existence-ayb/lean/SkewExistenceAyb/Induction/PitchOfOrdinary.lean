/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.CommonDivisor
import SkewExistenceAyb.Induction.SlotCounts

/-!
# `subsec:relocation`: oriented words with ordinary slots carry the pitch data

Hence the relocation claim holds for two such words whenever `gcd f e >= 2`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- **The pitch data of an oriented word with ordinary slots.** -/
theorem exists_pitchData {C : Diagram} (hC : IsConnectedSkew C) {f : ℕ}
    (ho : IsOrientedWord C hC f) (hord : OrdinarySlots C f) :
    ∃ v1 v2, PitchData C f v1 v2 := by
  obtain ⟨h3, htwo⟩ := two_of_each hC ho hord
  obtain ⟨hf2, hfN, -⟩ := ho
  obtain ⟨a, b, hab⟩ := hord
  set N := span C with hN
  set M := N / f with hM
  set w := N % f with hw
  have hwf : w < f := Nat.mod_lt _ (by omega)
  have hNM : N = M * f + w := (Nat.div_add_mod' N f).symm
  have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have ma : (Label.X, a) ∈ diagramVariesSet C f := by rw [hab]; simp
  have mb : (Label.Y, b) ∈ diagramVariesSet C f := by rw [hab]; simp
  have hV : (diagramVariesSet C f).card ≤ 2 := by rw [hab]; exact card_le_two
  obtain ⟨⟨-, ends, -, -⟩, χ, hχ, hch, hper, hwid, hMs, -⟩ :=
    two_positions hC hf2 hM2 hwf (hN ▸ hNM) hV
  have la : a < f := (mem_variesSet.mp ma).1
  have lb : b < f := (mem_variesSet.mp mb).1
  obtain ⟨s, t, hph, -, -, hVs, hports⟩ :=
    chart_phases hC hχ hch hper hwid hf2 hM2 hwf (hN ▸ hNM) hV
  have cwD := closedWord_wordX_wordY hχ.1
  have pair : ∀ j ≤ M, SkewRestorationClock.Words.support (wordX C) (wordY C) .X (j * f + a)
      + SkewRestorationClock.Words.support (wordX C) (wordY C) .Y (j * f + b) - 1
        = wordY χ.D j - wordX χ.D j := by
    intro j hj
    have p := hports j hj
    rw [hab] at hVs
    have m1 : (Label.X, a) ∈ portSlots χ.ω.case s t := by rw [← hVs]; simp
    have m2 : (Label.Y, b) ∈ portSlots χ.ω.case s t := by rw [← hVs]; simp
    cases hcase : χ.ω.case <;> rw [hcase] at p m1 m2 <;>
      simp only [PortEquations, portSlots, mem_insert, mem_singleton, Prod.mk.injEq,
        reduceCtorEq, false_and, true_and, or_false, false_or, or_self] at p m1 m2
    all_goals
      obtain ⟨p1, p2⟩ := p
      subst m1 m2
      simp only [SkewRestorationClock.Words.support, p1, p2]; ring
  have sums : ∀ j ≤ M, ∑ i ∈ range (j + 1),
      (SkewRestorationClock.Words.support (wordX C) (wordY C) .X (i * f + a)
        + SkewRestorationClock.Words.support (wordX C) (wordY C) .Y (i * f + b) - 1)
        = wordHeight (wordX χ.D) (wordY χ.D) j := by
    intro j hj
    exact sum_congr rfl fun i hi => pair i (by have := mem_range.mp hi; omega)
  have inV : ∀ v : Label × ℕ, v = (Label.X, a) ∨ v = (Label.Y, b) → v ∈ diagramVariesSet C f := by
    rintro v (rfl | rfl)
    exacts [ma, mb]
  refine ⟨(.X, a), (.Y, b),
    { ne := by simp
      lt1 := la
      lt2 := lb
      three := h3
      const := ?_
      two := fun v hv z hz => htwo v (inV v hv) z hz
      head := fun v hv => (ends v (inV v hv)).2.1
      tail := fun v hv => by rw [← hN, ← hM]; exact (ends v (inV v hv)).2.2
      strict := fun j hj => by
        rw [← hN, ← hM] at hj
        dsimp only
        rw [sums j (by omega)]
        exact cwD.height_pos j (by omega)
      closed := by
        rw [← hN, ← hM]
        dsimp only
        rw [sums M le_rfl, ← hMs]
        exact cwD.height_span
      le1 := (ends _ ma).1
      le2 := (ends _ mb).1 }⟩
  intro l i hi j hj hij n1 n2
  have nv : (l, i % f) ∉ diagramVariesSet C f := by
    rw [hab, mem_insert, mem_singleton, not_or]
    exact ⟨n1, n2⟩
  have const := not_varies_iff.mp fun hc => nv (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
  have := const i j hi hj rfl hij.symm
  cases l <;> simp only [word] at this <;> simp only [SkewRestorationClock.Words.support, this]

/-- **The relocation claim for ordinary marks**, when `gcd f e >= 2`. -/
theorem relocation_ordinary {C C' : Diagram} (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C')
    (hs : span C' = span C) {f e : ℕ} (ho : IsOrientedWord C hC f)
    (ho' : IsOrientedWord C' hC' e) (hord : OrdinarySlots C f) (hord' : OrdinarySlots C' e)
    (hg : 2 ≤ Nat.gcd f e) {x y : Label × ℕ} (h1 : losses C C' ⊆ {x})
    (h2 : losses C' C ⊆ {y}) : CommonTemplate (Nat.gcd f e) C C' := by
  by_cases hfe : f ∣ e
  · exact (relocation_ordinary_of_dvd hC hC' hs ho ho' hord hord' (Or.inl hfe) h1 h2).2
  by_cases hef : e ∣ f
  · exact (relocation_ordinary_of_dvd hC hC' hs ho ho' hord hord' (Or.inr hef) h1 h2).2
  obtain ⟨v1, v2, d⟩ := exists_pitchData hC ho hord
  obtain ⟨w1, w2, d'⟩ := exists_pitchData hC' ho' hord'
  exact relocation_of_gcd hC hC' hs rfl hg hfe hef d d' h1 h2

end SkewExistenceAyb.Induction
