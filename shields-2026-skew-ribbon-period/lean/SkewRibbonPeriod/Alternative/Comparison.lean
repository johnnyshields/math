/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Alternative.Source
import SkewRibbonPeriod.Main.CapWindowFilterFinal

/-!
# The ordinary alternative scalar on an actual comparison

Formalizes `shields-2026-skew-ribbon-period.tex`, section "An alternative geometric realization of
the scalar" (`app:alternative`, `prop:alternative-scalar`, ordinary case): "In the ordinary case
the aligned genuine clock is `λ = a + σ - τ`.  The entire source scalar is therefore
`-B_{r,t}(Ê, F̂)` ... Both are excluded by `thm:end-filter`.  The remaining changes satisfy
`eq:directional-domain`, including all private changes.  The supplied whole zero and
`lem:directional-contact` give literal equality."

`alt_ordinary_comparison` takes an actual comparison in the hard domain with a competing chart that
is not mixed, and the clocked zero of `S ∈ {F, AT F}` at `λ = a + σ - τ`.  The cap profile, the
`q`-periodic increments, the Boolean state, the end-pole filter on the windows and the clocked zero
of the normalized function are the proved statements of `sec:geometry`, `sec:response` and
`sec:poles`; the conclusion is that the modified cofaces `Ê` and `F̂` have the same full beta lists.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor Response Finset

section

variable {n : ℕ} {F H : Diagram} {χ χ' : Chart} {c : Comparison n F H χ χ'} {A B g L r : ℕ}
  {σ τ : ℤ}

/-- **`prop:alternative-scalar`, ordinary case.**  At the cap profile of the source and its
clocked zero at `λ = a + σ - τ`, the modified upper coface `Ê` (rows `{a + σ} ∪ I_R`, columns
`C_R`) and the modified lower coface `F̂` (the `q`-shifted rows and columns, with the extra column
`τ`) of `S ∈ {F, AT F}` have the same full beta lists. -/
theorem alt_ordinary_comparison (x : CapCtx c A B g L r σ τ) (hm : ¬ χ'.ω.case.IsMixed)
    (S : Diagram) (hS : S = F ∨ S = antitranspose F) (hz : ClockZero S B g L σ τ) :
    rowsEg (univ.image (cellProfile S).2.xi)
        ((cellProfile S).2.xi 0 - ((B * g : ℕ) : ℤ) - r + σ)
        ((cellProfile S).2.xi 0 - ((B * g : ℕ) : ℤ)) =
      rowsF (univ.image (cellProfile S).2.xi) ((B * g : ℕ) : ℤ) ∧
    colsE (univ.image (cellProfile S).2.zeta) ((cellProfile S).2.xi 0 - ((B * g : ℕ) : ℤ)) =
      colsFg (univ.image (cellProfile S).2.zeta) ((B * g : ℕ) : ℤ) τ := by
  classical
  have hFc := connected_source x
  have hAc := isConnectedSkew_antitranspose hFc
  have hg : 0 < g := by have := x.hrg; omega
  have hq : 0 < B * g := Nat.mul_pos (by have := x.hB2; omega) hg
  have hAL := hAL_source x
  have hcM : (r : ℤ) + ((B * g : ℕ) : ℤ) ≤ ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by have := x.hBA; omega)
    have := x.hrg
    push_cast; nlinarith
  have hcq : (r : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := by
    have : (B + 1) * g ≤ L * g := Nat.mul_le_mul_right _ (by have := x.hBA; omega)
    have := x.hrg
    push_cast; nlinarith
  have hordχ : ¬ χ.ω.case.IsMixed := fun h => hm ((typeCompat c x).mpr h)
  have hw := ordWindows_of_clock booleanQState ordResponse x hm hordχ S hS hz
  obtain ⟨hb1, hb2⟩ := booleanQState c x hm S hS hz
  have hSc : IsConnectedSkew S ∧ span S = L * g + r ∧
      CapProfile (cellProfile S).2 (B * g) r ((L * g : ℕ) : ℤ) σ τ := by
    rcases hS with rfl | rfl
    · exact ⟨hFc, x.hspan, x.hpr⟩
    · exact ⟨hAc, by rw [span_antitranspose]; exact x.hspan,
        capProfile_antitranspose hFc (by omega) hcM (by rw [x.hspan]; push_cast; omega) x.hpr⟩
  obtain ⟨hSconn, hSspan, hSpr⟩ := hSc
  have hper : ∀ k : ℕ, (r : ℤ) < k → (k : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) →
      wordA S (k : ℤ) - wordB S (k : ℤ) =
        wordA S ((k + B * g : ℕ) : ℤ) - wordB S ((k + B * g : ℕ) : ℤ) := by
    intro k hk hkq
    have hk' : r < k := by exact_mod_cast hk
    have hkq' : k + B * g < L * g := by
      have : (k : ℤ) + ((B * g : ℕ) : ℤ) < ((L * g : ℕ) : ℤ) := hkq
      exact_mod_cast this
    have key := increment_q_periodic c x.hd1 x.hd2 x.hDl x.hCl x.hpA x.hqB x.hB2 x.hcop x.hspan
      x.hr0 x.hrg hk' hkq'
    rcases hS with rfl | rfl
    · linarith
    · have h1 : (1 : ℤ) ≤ (k : ℤ) := by omega
      have h2 : (k : ℤ) < span F := by rw [x.hspan]; push_cast at hkq ⊢; nlinarith
      have h3 : (1 : ℤ) ≤ ((k + B * g : ℕ) : ℤ) := by omega
      have h4 : ((k + B * g : ℕ) : ℤ) < span F := by
        rw [x.hspan]; push_cast at hkq ⊢; nlinarith
      rw [wordA_antitranspose hFc h1 h2, wordB_antitranspose hFc h1 h2,
        wordA_antitranspose hFc h3 h4, wordB_antitranspose hFc h3 h4]
      linarith
  have hspanZ : (span S : ℤ) = ((L * g : ℕ) : ℤ) + r := by rw [hSspan]; push_cast; ring
  have hO := altOrd_of_source hSconn hspanZ (q := B * g) (c := r) (σ := σ) (τ := τ)
    (by exact_mod_cast hq) (by positivity) hcq x.hσ0 x.hσc x.hτ0 x.hτc hSpr hper hb1 hb2 hw
  set P := (cellProfile S).2 with hP
  have hNN : P.xi 0 = ((L * g : ℕ) : ℤ) + r := by rw [← span_eq_xi_zero hSconn]; exact hspanZ
  have hN0 := heights_profile P
  have hNX : P.xi 0 ∈ univ.image P.xi := mem_image_of_mem _ (mem_univ _)
  have h0Y : (0 : ℤ) ∈ univ.image P.zeta := by
    rw [← P.zeta_last]; exact mem_image_of_mem _ (mem_univ _)
  have hc' : ((univ.image P.zeta).erase 0).card = ((univ.image P.xi).erase (P.xi 0)).card := by
    rw [card_erase_of_mem h0Y, card_erase_of_mem hNX,
      card_image_of_injective _ P.zeta_strictAnti.injective,
      card_image_of_injective _ P.xi_strictAnti.injective]
  have hne : ∀ k, P.zeta k < P.xi k := fun k => by
    have := P.xi_sub_zeta k; have := P.r_pos k; omega
  have hκ := kappa_ne_zero_profile P
  have hz' : clockDer (B * g) (capClock B g L σ τ) (jtMatrix P.xi P.zeta).det = 0 := hz
  have hDz0 := clock_srcF_eq_zero P.xi P.zeta P.xi_strictAnti P.zeta_strictAnti P.zeta_last hne
    (s := B * g) hq (capClock B g L σ τ) (P.xi_pos 0) hz' hκ
  rw [← srcF_desc_eq P hc'] at hDz0
  have hlam : capClock B g L σ τ =
      (((P.xi 0 - ((B * g : ℕ) : ℤ) - r + σ - τ : ℤ)) : ℚ) := by
    unfold capClock
    rw [hNN]
    push_cast
    ring
  rw [hlam] at hDz0
  exact hO.ordinary hc' hDz0

end

end SkewRibbonPeriod
