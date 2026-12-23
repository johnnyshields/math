/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.ContextKappa

/-!
# The component decomposition of a determinant at an arbitrary prime

`detA_eq_pow_mul_not_dvd` for the whole of a profile is generalized to an arbitrary prime `g` of the
Schur ring: a weak cap determinant is `g^k u` with `g ∤ u`, where `k` counts the components whose
whole is associated to `g`, and `g ∤ κ` exactly when no component is associated to `g`.
-/

namespace SkewRestorationBash

open SkewGluing SkewCofactorIndependence
open SkewCoframeRigidity.CapRecognition (WeakCap)

theorem prod_schur_pow_mul {g : Lambda} (hg : Prime g) (comp : Multiset CapComponent) :
    ∃ (k : ℕ) (u : Lambda), (comp.map fun x => x.2.schur).prod = g ^ k * u ∧ ¬ g ∣ u ∧
      (k = 0 ↔ ∀ x ∈ comp, ¬ Associated g x.2.schur) := by
  classical
  induction comp using Multiset.induction_on with
  | empty =>
    refine ⟨0, 1, by simp, hg.not_dvd_one, by simp⟩
  | cons x comp ih =>
    obtain ⟨k, u, hprod, hu, hk⟩ := ih
    have hirrx : Irreducible x.2.schur := capComponent_irreducible x
    by_cases hx : Associated g x.2.schur
    · obtain ⟨v, hv⟩ := hx
      refine ⟨k + 1, (v : Lambda) * u, ?_, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hprod, ← hv]
        ring
      · intro h
        exact hu ((hg.dvd_or_dvd h).resolve_left (fun hd => hg.not_unit (isUnit_of_dvd_unit hd v.isUnit)))
      · constructor
        · intro h; omega
        · intro h
          exact absurd ⟨v, hv⟩ (h x (Multiset.mem_cons_self _ _))
    · have hxd : ¬ g ∣ x.2.schur := fun h =>
        hx (associated_of_dvd_dvd h (hg.irreducible.dvd_symm hirrx h))
      refine ⟨k, x.2.schur * u, ?_, ?_, ?_⟩
      · rw [Multiset.map_cons, Multiset.prod_cons, hprod]
        ring
      · intro h
        rcases hg.dvd_or_dvd h with h1 | h1
        · exact hxd h1
        · exact hu h1
      · constructor
        · intro h y hy
          rcases Multiset.mem_cons.mp hy with rfl | hy
          · exact hx
          · exact (hk.mp h) y hy
        · intro h
          exact hk.mpr fun y hy => h y (Multiset.mem_cons_of_mem hy)

/-- **Cofactor at a prime.**  The determinant of a weak cap is `g^k u` with `g ∤ u`. -/
theorem detA_eq_pow_mul_not_dvd_of_prime {r : ℕ} (c : WeakCap r) {g : Lambda} (hg : Prime g) :
    ∃ (k : ℕ) (u : Lambda), c.detA = g ^ k * u ∧ ¬ g ∣ u := by
  obtain ⟨comp, uu, hdet, -⟩ := weakCap_factorization r c
  obtain ⟨k, u, h1, h2, -⟩ := prod_schur_pow_mul hg comp
  exact ⟨k, u, hdet.trans h1, h2⟩

/-- **Last occurrence at a prime:** `g ∤ κ` exactly when no component of the factorization is
associated to `g`. -/
theorem not_dvd_detA_iff_no_associated {r : ℕ} (c : WeakCap r) {g : Lambda} (hg : Prime g) :
    ¬ g ∣ c.detA ↔
      ∃ (comp : Multiset CapComponent) (uu : ℕ),
        c.detA = (comp.map fun x => x.2.schur).prod ∧
        r = (comp.map fun x => x.1 + 1).sum + uu ∧ ∀ x ∈ comp, ¬ Associated g x.2.schur := by
  constructor
  · intro hnd
    obtain ⟨comp, uu, hdet, hr⟩ := weakCap_factorization r c
    obtain ⟨k, u, h1, h2, h3⟩ := prod_schur_pow_mul hg comp
    refine ⟨comp, uu, hdet, hr, h3.mp ?_⟩
    by_contra hk
    exact hnd (by rw [hdet, h1]; exact (dvd_pow_self g hk).mul_right u)
  · rintro ⟨comp, uu, hdet, -, hno⟩ hdvd
    obtain ⟨k, u, h1, h2, h3⟩ := prod_schur_pow_mul hg comp
    have hk : k = 0 := h3.mpr hno
    rw [hdet, h1, hk, pow_zero, one_mul] at hdvd
    exact h2 hdvd

end SkewRestorationBash
