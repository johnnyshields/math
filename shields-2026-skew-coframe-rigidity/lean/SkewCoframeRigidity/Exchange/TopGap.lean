/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.Exchange.Sigma

/-!
# The top gaps of the generic causal matrix

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The finite causal commutant»
(`thm:finite-exchange`), the remark after the theorem: with `q = min Σ`, every entry of the generic
causal matrix on a gap `k > M - q` is its own independent variable, and at `k = M - q` the starts
`0` and `q` are tied and no others are.  Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe

variable {n : ℕ}

theorem eqvGen_joinRel_false {Sg : Finset ℕ} {M k : ℕ} (h : ∀ a b, ¬ joinRel Sg M k a b)
    {a b : ℕ} (hab : Relation.EqvGen (joinRel Sg M k) a b) : a = b := by
  induction hab with
  | rel x y hxy => exact (h x y hxy).elim
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Above the top gap `M - q` no two starts are joined. -/
theorem quot_mk_eq_iff_of_gap {Sg : Finset ℕ} {M q k : ℕ} (hq : ∀ j ∈ Sg, q ≤ j) (hq1 : 1 ≤ q)
    (hk : M - q < k) (y y' : ℕ) :
    Quot.mk (joinRel Sg M k) y = Quot.mk (joinRel Sg M k) y' ↔ y = y' := by
  constructor
  · intro h
    refine eqvGen_joinRel_false (fun a b hab => ?_) (Quot.eqvGen_exact h)
    obtain ⟨-, hb, j, hj, rfl⟩ := hab
    have := hq j hj
    omega
  · rintro rfl; rfl

/-- At the top gap `k = M - q` exactly the starts `0` and `q` are tied. -/
theorem quot_mk_eq_iff_of_top {Sg : Finset ℕ} {M q : ℕ} (hqS : q ∈ Sg) (hq : ∀ j ∈ Sg, q ≤ j)
    (hq1 : 1 ≤ q) (hqM : q ≤ M) (y y' : ℕ) :
    Quot.mk (joinRel Sg M (M - q)) y = Quot.mk (joinRel Sg M (M - q)) y' ↔
      y = y' ∨ (y = 0 ∧ y' = q) ∨ (y = q ∧ y' = 0) := by
  constructor
  · intro h
    have key : ∀ a b, Relation.EqvGen (joinRel Sg M (M - q)) a b →
        a = b ∨ (a = 0 ∧ b = q) ∨ (a = q ∧ b = 0) := by
      intro a b hab
      induction hab with
      | rel x y hxy =>
        obtain ⟨hx, hy, j, hj, rfl⟩ := hxy
        have := hq j hj
        right; left
        omega
      | refl x => exact Or.inl rfl
      | symm x y _ ih => omega
      | trans x y z _ _ ih1 ih2 => omega
    exact key _ _ (Quot.eqvGen_exact h)
  · rintro (rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rfl
    · rw [h1, h2]; exact Quot.sound ⟨by omega, by omega, q, hqS, by omega⟩
    · rw [h1, h2]; exact (Quot.sound ⟨by omega, by omega, q, hqS, by omega⟩).symm

/-- Two entries of the same gap share a variable exactly when their starts are in one component.
No consumer: the translation of the component statements to `genericL`. -/
theorem genericL_eq_iff (Sg : Finset ℕ) (M k y y' : ℕ) (hy : y ≤ M - k) (hy' : y' ≤ M - k) :
    genericL Sg M (y + k) y = genericL Sg M (y' + k) y' ↔
      Quot.mk (joinRel Sg M k) y = Quot.mk (joinRel Sg M k) y' := by
  have h1 : ∀ z, z ≤ M - k → k ≤ M → genericL Sg M (z + k) z =
      MvPolynomial.X (⟨k, Quot.mk _ z⟩ : CompVar Sg M) := by
    intro z hz hkM
    unfold genericL
    rw [ite_eq_left ⟨by omega, by omega⟩]
    have e : z + k - z = k := by omega
    have key : ∀ (m m' : ℕ) (hm : m = m'), (MvPolynomial.X (⟨m, Quot.mk (joinRel Sg M m) z⟩ :
        CompVar Sg M) : MvPolynomial (CompVar Sg M) ℚ) = MvPolynomial.X ⟨m', Quot.mk _ z⟩ := by
      intro m m' hm; subst hm; rfl
    exact key _ _ e
  by_cases hkM : k ≤ M
  · rw [h1 y hy hkM, h1 y' hy' hkM]
    constructor
    · intro h
      have := MvPolynomial.X_injective (σ := CompVar Sg M) (R := ℚ) h
      exact eq_of_heq (Sigma.mk.inj_iff.mp this).2
    · intro h; rw [h]
  · have : y = 0 := by omega
    have : y' = 0 := by omega
    subst_vars
    simp [genericL]

namespace Point

variable {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

theorem q_le_of_mem {j : ℕ} (hj : j ∈ p.sigma) (hn : p.sigma.Nonempty) : p.q ≤ j := by
  unfold Point.q
  rw [dite_eq_left hn]
  exact Finset.min'_le _ _ hj

theorem q_mem (hn : p.sigma.Nonempty) : p.q ∈ p.sigma := by
  unfold Point.q
  rw [dite_eq_left hn]
  exact Finset.min'_mem _ _

/-- Every entry of the generic causal matrix on a gap `k > M - q` is an independent variable (the
remark after `thm:finite-exchange`; no consumer). -/
theorem top_gap_independent (hn : p.sigma.Nonempty) {k : ℕ} (hk : S.M - p.q < k) (y y' : ℕ) :
    Quot.mk (joinRel p.sigma S.M k) y = Quot.mk (joinRel p.sigma S.M k) y' ↔ y = y' :=
  quot_mk_eq_iff_of_gap (fun _ hj => p.q_le_of_mem hj hn)
    (by have hm := p.q_mem hn
        simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at hm
        exact hm.1.1) hk y y'

/-- At the gap `k = M - q` the starts `0` and `q` are tied and no other two starts are (the remark
after `thm:finite-exchange`; no consumer). -/
theorem top_gap_tied (hn : p.sigma.Nonempty) (y y' : ℕ) :
    Quot.mk (joinRel p.sigma S.M (S.M - p.q)) y = Quot.mk (joinRel p.sigma S.M (S.M - p.q)) y' ↔
      y = y' ∨ (y = 0 ∧ y' = p.q) ∨ (y = p.q ∧ y' = 0) := by
  have hm := p.q_mem hn
  simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at hm
  exact quot_mk_eq_iff_of_top (p.q_mem hn) (fun _ hj => p.q_le_of_mem hj hn) hm.1.1 hm.1.2 y y'

end Point

end SkewCoframeRigidity.Exchange
