/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleFaithfulBar

/-!
# Equal cleared residues of two positive heads cross-multiply

Equal cleared residues `\overline{N_0}/\overline{D_0} = \overline{N_1}/\overline{D_1}` of two heads
give `g ∣ N_0 D_1 - N_1 D_0`.  The prime `g` involves only raws up to `d`, so differentiating in a
higher raw `ζ` keeps the divisibility: `g ∣ ∂N_0 D_1 - ∂N_1 D_0`.  The top coefficients are
`∂_ζ N_i = k a_i` with a common `k` not divisible by `g`, so `g ∣ a_0 D_1 - a_1 D_0`.  That
combination lies below the top raw `h_d` of `g`, hence vanishes.
-/

namespace SkewRestorationBash

namespace Faithful

open MvPolynomial

variable {σ : Type*} [DecidableEq σ] {F : Type*} [Field F]

/-- Equal cleared residues give `g ∣ N₀ D₁ - N₁ D₀`. -/
theorem dvd_cross_of_residue_eq {g : MvPolynomial σ ℚ} (res : Residue (F := F) g)
    {N₀ D₀ N₁ D₁ : MvPolynomial σ ℚ} (hD₀ : ¬ g ∣ D₀) (hD₁ : ¬ g ∣ D₁)
    (h : res.bar N₀ / res.bar D₀ = res.bar N₁ / res.bar D₁) : g ∣ N₀ * D₁ - N₁ * D₀ := by
  have h0 : res.bar D₀ ≠ 0 := fun h' => hD₀ ((res.ker _).mp h')
  have h1 : res.bar D₁ ≠ 0 := fun h' => hD₁ ((res.ker _).mp h')
  rw [div_eq_div_iff h0 h1] at h
  apply (res.ker _).mp
  rw [map_sub, map_mul, map_mul]
  linear_combination h

/-- Differentiating in a raw absent from `g` keeps divisibility by `g`. -/
theorem dvd_pderiv_of_dvd {g x : MvPolynomial σ ℚ} (ζ : σ) (hg : pderiv ζ g = 0) (h : g ∣ x) :
    g ∣ pderiv ζ x := by
  obtain ⟨t, rfl⟩ := h
  rw [Derivation.leibniz, hg]
  exact ⟨pderiv ζ t, by simp [smul_eq_mul]⟩

/-- A multiple of `g` of degree zero in a raw in which `g` has positive degree vanishes. -/
theorem eq_zero_of_dvd_of_degreeOf {g x : MvPolynomial σ ℚ} (d : σ) (hg : 1 ≤ g.degreeOf d)
    (hx : x.degreeOf d = 0) (h : g ∣ x) : x = 0 := by
  by_contra hne
  obtain ⟨t, rfl⟩ := h
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hne (by simp)
  rw [degreeOf_mul_eq hg0 ht0] at hx
  omega

/-- The polynomial-level top-derivative comparison of two heads: equal cleared residues give
`a₀ D₁ = a₁ D₀`.  Hypotheses: `g ∤ D_i` ("`g\\nmid s_B`"); `ζ` is a raw above those of `g`, `D_i`
(`pderiv ζ g = 0`, `pderiv ζ D_i = 0`); the top coefficients `∂_ζ N_i = k a_i` with `g ∤ k`
("`g\\nmid u\\kappa_W\\kappa_Y`"); and `a₀ D₁ - a₁ D₀` lies below the top raw `h_d` of `g` ("`a_0b_1-a_1b_0`,
which lies strictly below `h_d`"). -/
theorem cross_of_residue_eq {g : MvPolynomial σ ℚ} (hgp : Prime g) (res : Residue (F := F) g)
    {N₀ D₀ N₁ D₁ a₀ a₁ k : MvPolynomial σ ℚ} (hD₀ : ¬ g ∣ D₀) (hD₁ : ¬ g ∣ D₁)
    (h : res.bar N₀ / res.bar D₀ = res.bar N₁ / res.bar D₁)
    (ζ : σ) (hg : pderiv ζ g = 0) (hDd₀ : pderiv ζ D₀ = 0) (hDd₁ : pderiv ζ D₁ = 0)
    (hN₀ : pderiv ζ N₀ = k * a₀) (hN₁ : pderiv ζ N₁ = k * a₁) (hk : ¬ g ∣ k)
    (d : σ) (hgd : 1 ≤ g.degreeOf d) (hlow : (a₀ * D₁ - a₁ * D₀).degreeOf d = 0) :
    a₀ * D₁ = a₁ * D₀ := by
  have h1 := dvd_cross_of_residue_eq res hD₀ hD₁ h
  have h2 := dvd_pderiv_of_dvd ζ hg h1
  have h3 : pderiv ζ (N₀ * D₁ - N₁ * D₀) = k * (a₀ * D₁ - a₁ * D₀) := by
    rw [map_sub, Derivation.leibniz, Derivation.leibniz, hDd₀, hDd₁, hN₀, hN₁]
    simp only [smul_eq_mul]
    ring
  rw [h3] at h2
  have h4 : g ∣ a₀ * D₁ - a₁ * D₀ := (hgp.dvd_or_dvd h2).resolve_left hk
  exact sub_eq_zero.mp (eq_zero_of_dvd_of_degreeOf d hgd hlow h4)

/-- A prime `g` does not divide an irreducible `s` that is not an associate of `g`: for a connected
head with `s_B ≠ g` this gives `g ∤ s_B`. -/
theorem not_dvd_of_irreducible {R : Type*} [CommRing R] [IsDomain R] {g s : R} (hg : Prime g)
    (hs : Irreducible s) (hna : ¬ Associated g s) : ¬ g ∣ s :=
  fun h => hna (hg.irreducible.associated_of_dvd hs h)


/-- A positive head and a genuine unit have distinct cleared residues: the unit's response
`\overline{s_Q}` does not involve the high raw `ζ`, while a positive head's top coefficient
`a₀ = ∂_{h_v}s_B` is nonzero. -/
theorem positive_ne_unit {g : MvPolynomial σ ℚ} (hgp : Prime g) (res : Residue (F := F) g)
    {N₀ D₀ N₁ a₀ k : MvPolynomial σ ℚ} (hD₀ : ¬ g ∣ D₀) (hg1 : ¬ g ∣ 1)
    (ζ : σ) (hg : pderiv ζ g = 0) (hDd₀ : pderiv ζ D₀ = 0)
    (hN₀ : pderiv ζ N₀ = k * a₀) (hN₁ : pderiv ζ N₁ = 0) (hk : ¬ g ∣ k) (ha₀ : a₀ ≠ 0)
    (d : σ) (hgd : 1 ≤ g.degreeOf d) (hlow : a₀.degreeOf d = 0) :
    ¬ (res.bar N₀ / res.bar D₀ = res.bar N₁ / res.bar 1) := by
  intro h
  have := cross_of_residue_eq (a₁ := 0) (D₁ := 1) hgp res hD₀ hg1 h ζ hg hDd₀ (by simp)
    hN₀ (by simpa using hN₁) hk d hgd (by simpa using hlow)
  exact ha₀ (by simpa using this)

end Faithful

end SkewRestorationBash
