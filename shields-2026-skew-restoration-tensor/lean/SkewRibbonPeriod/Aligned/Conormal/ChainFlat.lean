-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/ChainFlat.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/ChainFlat.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/ChainFlat.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.FlatMod

/-!
# Every complete link of the conormal chain is spectator-flat

Formalizes `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex` (`app:aligned`): "The
source is a connected prime of larger span, so its residue is nonzero.  Polynomial degree
additivity in each spectator therefore makes every complete link in `eq:ordered-conormal-chain`
spectator-flat."

`links_flat_mod_of_Dlt`: let `Q` be a flat prime with a high generator, and suppose `A`, the
source times the proper corners, is flat, prime to `Q`, and congruent modulo `Q` to the product of
the numerators `N_i`.  Then every `N_i` is spectator-flat modulo `Q` at the label.
`Dlt_list_prod` and `Dlt_intCast_mul` make `A` flat from its signed factors.

`links_flat_mod`: let `Q` be a prime with a high generator dividing a nonzero flat polynomial, and
suppose the source times the proper corners, `A`, is flat and prime to `Q`, and is congruent
modulo `Q` to the product of the numerators `N_i`.  Then every `N_i` is spectator-flat modulo `Q`
at every high nonpivot label: `Δ_s N_i ∈ Q Λ[low⁻¹]`.  This is the input `hflat` of `link_cap_exact`
and `link_trunc`.  The congruence is what `Chain.win_chain_perm` supplies.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial

namespace PivotSystem

variable {P : PivotSystem}

/-- **Every link is flat modulo the high prime**, from the flatness of `Q` and of the source
times the corners. -/
theorem links_flat_mod_of_Dlt {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) {J : ℕ} {Q A : Lambda}
    (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars) (heq : P.q ≤ (e : ℕ)) (hQD : P.Dlt s J Q = 0)
    (hAD : P.Dlt s J A = 0) (hQA : ¬ Q ∣ A) (l : List Lambda) (hchain : Q ∣ A - l.prod) :
    ∀ N ∈ l, P.Dlt s J N ∈ P.primeExt Q := by
  have h0 : (0 : LamK) ∈ P.primeExt Q := ⟨0, 1, dvd_zero _, P.isLowUnit_one, by simp⟩
  have hAD' : P.Dlt s J A ∈ P.primeExt Q := by rw [hAD]; exact h0
  have hprod : P.Dlt s J l.prod ∈ P.primeExt Q := Dlt_mem_of_dvd_sub hsq J hQD hAD' hchain
  have hnd : ¬ Q ∣ l.prod := fun h => hQA (by
    have := dvd_add hchain h
    rwa [sub_add_cancel] at this)
  intro N hN
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hN
  have e : (l₁ ++ N :: l₂).prod = N * (l₁.prod * l₂.prod) := by
    rw [List.prod_append, List.prod_cons]; ring
  rw [e] at hprod hnd
  exact Dlt_factor_mod hsq J hQ he heq hQD hnd hprod

/-- A product of flat polynomials is flat. -/
theorem Dlt_list_prod (s : ℕ+) (J : ℕ) (l : List Lambda) (h : ∀ f ∈ l, P.Dlt s J f = 0) :
    P.Dlt s J l.prod = 0 := by
  induction l with
  | nil => simpa using P.Dlt_C s J 1
  | cons f l ih =>
    rw [List.prod_cons, Dlt_mul, h f List.mem_cons_self,
      ih fun g hg => h g (List.mem_cons_of_mem _ hg)]
    simp

/-- An integer multiple of a flat polynomial is flat. -/
theorem Dlt_intCast_mul (s : ℕ+) (J : ℕ) (m : ℤ) {f : Lambda} (h : P.Dlt s J f = 0) :
    P.Dlt s J ((m : Lambda) * f) = 0 := by
  rw [Dlt_mul, h, show ((m : Lambda)) = C (m : ℚ) by simp, P.Dlt_C]
  simp

/-- **Every link is flat modulo the high prime.** -/
theorem links_flat_mod {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) (hs : ∀ i, 1 ≤ i → s ≠ P.x i) {J : ℕ}
    {Q G₀ A : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars) (heq : P.q ≤ (e : ℕ))
    (hG₀ : G₀ ∈ P.flatAlg J) (hG₀0 : G₀ ≠ 0) (hQG : Q ∣ G₀) (hA : A ∈ P.flatAlg J)
    (hQA : ¬ Q ∣ A) (l : List Lambda) (hchain : Q ∣ A - l.prod) :
    ∀ N ∈ l, P.Dlt s J N ∈ P.primeExt Q := by
  have hQD : P.Dlt s J Q = 0 := by
    obtain ⟨R, rfl⟩ := hQG
    exact Dlt_factor hsq (Dlt_flat hsq hs J hG₀) hG₀0
  exact links_flat_mod_of_Dlt hsq hQ he heq hQD (Dlt_flat hsq hs J hA) hQA l hchain

end PivotSystem

end SkewRibbonPeriod.Response
