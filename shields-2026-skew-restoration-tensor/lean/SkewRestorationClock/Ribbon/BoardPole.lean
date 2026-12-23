/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Ribbon/BoardPole.lean (private-count and pole-threshold route for the ribbon private words)
import SkewRestorationClock.Ribbon.ColorAlgebra
import SkewRestorationClock.Ribbon.ColorOrder
import SkewRestorationClock.Ribbon.PoleChain
import SkewRestorationClock.Ribbon.Dominance

/-!
# The expansion at the pole of a color

Formalizes `shields-2026-skew-restoration-clock.tex`, «Ribbon outers and stationary private
intervals» (`sec:ribbon-outer`, `lem:threshold`): "At positive span use the monic `χ_C` as pole
coordinate."

Let `s = a₀ h_b + R₀` be a linear form (`LinForm`), `letter p = toLexHom (letterHom p)` and
`c₀ = letter R₀ / letter a₀`.

* `expand_linear`: a linear form `a h_b + r` with the same ratio `r / a` expands to
  `letter a · T`.
* `expand_const_mul`: the expansion of a rational multiple.
* `others_form`: `s` and `c₀` in the form of `PoleValuation`, so that `evalAt_ne_zero_of_irreducible`
  applies to the blocks of other colors (`evalAt_ne_zero_nonassoc`).

Sorry-free.
-/

namespace SkewRestorationClock.Ribbon

open SkewGluing MvPolynomial SkewRestorationClock.Operators

/-- The image of a polynomial in the ordered field. -/
noncomputable def letter (p : Lambda) : KK := toLexHom (letterHom p)

theorem letter_ne_zero {p : Lambda} (hp : p ≠ 0) : letter p ≠ 0 :=
  (map_ne_zero_iff _ toLexHom_injective).mpr ((map_ne_zero_iff _ letterHom_injective).mpr hp)

theorem regular_C (u : KK) : Regular (HahnSeries.C u : LaurentSeries KK) :=
  ⟨PowerSeries.C u, by simp [HahnSeries.ofPowerSeries_C]⟩

/-- The expansion point of the prime `s = a₀ h_b + R₀`. -/
noncomputable def expPoint (a₀ R₀ : Lambda) : KK := letter R₀ / letter a₀

theorem expand_linear {b : ℕ+} {a₀ R₀ : Lambda} (ha₀ : a₀ ≠ 0) (a r : Lambda) (ha : b ∉ a.vars)
    (hr : b ∉ r.vars) (hratio : letter r * letter a₀ = letter R₀ * letter a) :
    expandHom b (expPoint a₀ R₀) (a * X b + r) =
      HahnSeries.C (letter a) * HahnSeries.single (1 : ℤ) (1 : KK) := by
  rw [map_add, map_mul, expandHom_X_self, expandHom_free b _ a ha, expandHom_free b _ r hr]
  have hla : letter a₀ ≠ 0 := letter_ne_zero ha₀
  have hcc : letter a * expPoint a₀ R₀ = letter r := by
    unfold expPoint
    field_simp
    linear_combination hratio.symm
  change HahnSeries.C (letter a) * _ + HahnSeries.C (letter r) = _
  rw [mul_sub, ← map_mul HahnSeries.C, hcc]
  ring

/-- A rational multiple of a polynomial free of `h_b` expands to its image. -/
theorem expand_free' {b : ℕ+} (c : KK) (p : Lambda) (hp : b ∉ p.vars) :
    expandHom b c p = HahnSeries.C (letter p) := expandHom_free b c p hp

/-- The prime in the form of `PoleValuation`. -/
theorem others_form {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) :
    ∃ a' r' : MvPolynomial (Others b) ℚ, a' ≠ 0 ∧
      rename (Subtype.val : Others b → ℕ+) a' * X b + rename (Subtype.val : Others b → ℕ+) r' = s ∧
      othersHom b r' / othersHom b a' = expPoint a₀ R₀ := by
  have hfree : ∀ p : Lambda, b ∉ p.vars → ∃ q : MvPolynomial (Others b) ℚ,
      rename (Subtype.val : Others b → ℕ+) q = p := fun p hp =>
    exists_rename_eq_of_vars_subset_range p (Subtype.val : Others b → ℕ+) Subtype.val_injective
      (by intro n hn; exact ⟨⟨n, fun h => hp (h ▸ hn)⟩, rfl⟩)
  obtain ⟨a', ha'⟩ := hfree a₀ hs.fa
  obtain ⟨r', hr'⟩ := hfree R₀ hs.fR
  refine ⟨a', r', ?_, by rw [ha', hr', hs.eq], ?_⟩
  · intro h; rw [h, map_zero] at ha'; exact hs.ne ha'.symm
  · unfold expPoint letter
    simp only [othersHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [ha', hr']

/-- **A prime not associated to `s` has nonzero value at the pole.** -/
theorem evalAt_ne_zero_nonassoc {b : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀)
    (hirr : Irreducible s) (p : Lambda) (hp : Irreducible p) (hna : ¬ Associated s p) :
    (expandHom b (expPoint a₀ R₀) p).coeff 0 ≠ 0 := by
  obtain ⟨a', r', ha', hform, hc⟩ := others_form hs
  rw [coeff_expandHom_zero', ← hc]
  refine evalAt_ne_zero_of_irreducible b a' r' ha' (by rw [hform]; exact hirr) p hp
    (by rw [hform]; exact hna)

theorem LinForm.vars_R_lt {b : ℕ+} {s a R : Lambda} (h : LinForm b s a R) :
    ∀ k ∈ R.vars, k < b := by
  intro k hk
  have hR : R = s + -(a * X b) := by rw [h.eq]; ring
  have hk' : k ≤ b := by
    rw [hR] at hk
    rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hk) with h1 | h1
    · exact h.le k h1
    · rw [MvPolynomial.vars_neg] at h1
      rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ h1) with h2 | h2
      · exact (h.lea k h2).le
      · rw [MvPolynomial.vars_X] at h2
        exact (Finset.mem_singleton.mp h2) ▸ le_rfl
  exact lt_of_le_of_ne hk' (fun hkb => h.fR (hkb ▸ hk))

theorem letter_mem_lowSub {b j : ℕ+} (p : Lambda) (hp : ∀ k ∈ p.vars, k < j) (hpb : b ∉ p.vars) :
    letter p ∈ lowSub b j := by
  have h0 : (0 : KK) ∈ lowSub b j := zero_mem _
  have := evalAt_mem_lowSub h0 p hp
  rw [← coeff_expandHom_zero', expandHom_free b 0 p hpb] at this
  simpa [letter] using this

theorem expPoint_mem {b j : ℕ+} {s a₀ R₀ : Lambda} (hs : LinForm b s a₀ R₀) (hbj : b < j) :
    expPoint a₀ R₀ ∈ lowSub b j :=
  div_mem (letter_mem_lowSub R₀ (fun k hk => (hs.vars_R_lt k hk).trans hbj) hs.fR)
    (letter_mem_lowSub a₀ (fun k hk => (hs.lea k hk).trans hbj) hs.fa)

end SkewRestorationClock.Ribbon
