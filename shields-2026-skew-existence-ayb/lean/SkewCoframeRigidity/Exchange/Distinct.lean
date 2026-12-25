/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/Exchange/Distinct.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.Exchange.Setting
import SkewCoframeRigidity.Exchange.Sigma
import SkewCoframeRigidity.Coframe.Coprime

/-!
# A nonliteral comparison has a nonempty `Σ`

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «Periodic refinements of coframe exchange»
(`sec:periodic-exchange`): if `A ≠ B` then `Σ ≠ ∅`.  The paper reads this from the equality of the
proper coframes recovering both flags; here `Σ = ∅` makes every entry of the generic causal matrix
an independent variable, and `eq:exchange-minors` forces the flag lists of `A` and `B` to agree.
Sorry-free.
-/

namespace SkewCoframeRigidity.Exchange

open SkewCofactorIndependence SkewCoframeRigidity.Coframe Polynomial
open scoped Polynomial Matrix

variable {n : ℕ}

theorem eqvGen_empty (M k : ℕ) {a b : ℕ} (h : Relation.EqvGen (joinRel ∅ M k) a b) :
    a = b := by
  induction h with
  | rel x y h =>
    obtain ⟨-, -, j, hj, -⟩ := h
    exact absurd hj (by simp)
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- Without relations, the variables of the generic causal matrix are indexed by the entries. -/
theorem varOf_injective (M : ℕ) {x y x' y' : ℕ}
    (h : (⟨x - y, Quot.mk (joinRel ∅ M (x - y)) y⟩ : CompVar ∅ M) =
      ⟨x' - y', Quot.mk (joinRel ∅ M (x' - y')) y'⟩) (hxy : y ≤ x) (hxy' : y' ≤ x') :
    x = x' ∧ y = y' := by
  have key : ∀ (k k' : ℕ) (a b : ℕ), (⟨k, Quot.mk (joinRel ∅ M k) a⟩ : CompVar ∅ M) =
      ⟨k', Quot.mk (joinRel ∅ M k') b⟩ → k = k' ∧ a = b := by
    intro k k' a b h
    have h1 := (Sigma.mk.inj_iff.mp h)
    obtain ⟨rfl, h2⟩ := h1
    refine ⟨rfl, ?_⟩
    have := Quot.eqvGen_exact (eq_of_heq h2)
    exact eqvGen_empty M k this
  obtain ⟨h1, h2⟩ := key _ _ _ _ h
  omega

/-- The variable of the entry `(x, y)` when no starts are joined. -/
def varOf (M x y : ℕ) : CompVar (∅ : Finset ℕ) M := ⟨x - y, Quot.mk _ y⟩

theorem genericL_empty (M x y : ℕ) (h : y ≤ x ∧ x ≤ M) :
    genericL ∅ M x y = MvPolynomial.X (varOf M x y) := by
  unfold genericL
  rw [ite_eq_left h]
  rfl

/-- With every entry an independent variable, equal minors force equal flag lists. -/
theorem eq_of_minors_eq_empty (M : ℕ) (A B : BetaDiagram (n + 1))
    (hArow : ∀ i, A.row i ≤ M) (hAcol : ∀ i, 0 ≤ A.col i)
    (hBrow : ∀ i, B.row i ≤ M) (hBcol : ∀ i, 0 ≤ B.col i)
    (h : minorOf (genericL ∅ M) A = minorOf (genericL ∅ M) B) : A = B := by
  classical
  let a : CompVar (∅ : Finset ℕ) M → ℚ := fun w =>
    if ∃ k : Fin (n + 1), w = varOf M (A.row k).toNat (A.col k).toNat then 1 else 0
  have hAij : ∀ i j : Fin (n + 1), MvPolynomial.eval a
      (genericL ∅ M (A.row i).toNat (A.col j).toNat) = if i = j then 1 else 0 := by
    intro i j
    have hi := hArow i
    have hj := hAcol j
    by_cases hv : (A.col j).toNat ≤ (A.row i).toNat ∧ (A.row i).toNat ≤ M
    · rw [genericL_empty M _ _ hv, MvPolynomial.eval_X]
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        simp only [a]
        rw [ite_eq_left ⟨i, rfl⟩]
      · rw [ite_eq_right hij]
        simp only [a]
        rw [ite_eq_right]
        rintro ⟨k, hk⟩
        have hvk : (A.col k).toNat ≤ (A.row k).toNat := by
          have := A.row_nonempty k
          have := hAcol k
          omega
        obtain ⟨h1, h2⟩ := varOf_injective M hk hv.1 hvk
        have hri : 0 ≤ A.row i := by have := A.row_nonempty i; have := hAcol i; omega
        have hrk : 0 ≤ A.row k := by have := A.row_nonempty k; have := hAcol k; omega
        have hck := hAcol k
        apply hij
        have e1 : A.row i = A.row k := by omega
        have e2 : A.col j = A.col k := by omega
        exact (A.row_strictAnti.injective e1).trans (A.col_strictAnti.injective e2).symm
    · rw [genericL]
      rw [ite_eq_right hv, map_zero]
      by_cases hij : i = j
      · subst hij
        exfalso
        apply hv
        have := A.row_nonempty i
        omega
      · rw [ite_eq_right hij]
  have hmapA : (MvPolynomial.eval a : MvPolynomial (CompVar (∅ : Finset ℕ) M) ℚ →+* ℚ).mapMatrix
      (causalMat ∅ M A) = 1 := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.one_apply]
    exact hAij i j
  have hdet1 : MvPolynomial.eval a (minorOf (genericL ∅ M) B) = 1 := by
    rw [← h, minorOf_eq_det,
      show MvPolynomial.eval a (causalMat ∅ M A).det =
        (MvPolynomial.eval a : MvPolynomial (CompVar (∅ : Finset ℕ) M) ℚ →+* ℚ)
          (causalMat ∅ M A).det from rfl, RingHom.map_det, hmapA, Matrix.det_one]
  rw [minorOf_eq_det,
    show MvPolynomial.eval a (causalMat ∅ M B).det =
      (MvPolynomial.eval a : MvPolynomial (CompVar (∅ : Finset ℕ) M) ℚ →+* ℚ)
        (causalMat ∅ M B).det from rfl, RingHom.map_det, Matrix.det_apply'] at hdet1
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hdet1]; exact one_ne_zero)
  have hprod : ∀ i, (MvPolynomial.eval a : MvPolynomial (CompVar (∅ : Finset ℕ) M) ℚ →+* ℚ)
      (causalMat ∅ M B (σ i) i) ≠ 0 := by
    intro i
    have := right_ne_zero_of_mul hσ
    exact (Finset.prod_ne_zero_iff.mp this) i (Finset.mem_univ i)
  have hκ : ∀ i, ∃ k : Fin (n + 1), (B.row (σ i)).toNat = (A.row k).toNat ∧
      (B.col i).toNat = (A.col k).toNat := by
    intro i
    have h0 := hprod i
    change MvPolynomial.eval a (genericL ∅ M (B.row (σ i)).toNat (B.col i).toNat) ≠ 0 at h0
    by_cases hv : (B.col i).toNat ≤ (B.row (σ i)).toNat ∧ (B.row (σ i)).toNat ≤ M
    · rw [genericL_empty M _ _ hv, MvPolynomial.eval_X] at h0
      simp only [a] at h0
      by_cases hex : ∃ k : Fin (n + 1), varOf M (B.row (σ i)).toNat (B.col i).toNat =
          varOf M (A.row k).toNat (A.col k).toNat
      · obtain ⟨k, hk⟩ := hex
        have hvk : (A.col k).toNat ≤ (A.row k).toNat := by
          have := A.row_nonempty k
          have := hAcol k
          omega
        obtain ⟨h1, h2⟩ := varOf_injective M hk hv.1 hvk
        exact ⟨k, h1, h2⟩
      · rw [ite_eq_right hex] at h0
        exact absurd rfl h0
    · rw [genericL, ite_eq_right hv, map_zero] at h0
      exact absurd rfl h0
  choose κ hκ using hκ
  have hrowB : ∀ i, B.row (σ i) = A.row (κ i) := fun i => by
    have h1 := (hκ i).1
    have hr1 : 0 ≤ B.row (σ i) := by have := B.row_nonempty (σ i); have := hBcol (σ i); omega
    have hr2 : 0 ≤ A.row (κ i) := by have := A.row_nonempty (κ i); have := hAcol (κ i); omega
    omega
  have hcolB : ∀ i, B.col i = A.col (κ i) := fun i => by
    have h1 := (hκ i).2
    have := hBcol i
    have := hAcol (κ i)
    omega
  have hinj : Function.Injective κ := fun i i' hii => by
    have e : B.col i = B.col i' := by rw [hcolB, hcolB, hii]
    exact B.col_strictAnti.injective e
  have hsurj : Function.Surjective κ := Finite.injective_iff_surjective.mp hinj
  have hr : Set.range A.row = Set.range B.row := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨i, rfl⟩ := hsurj k
      exact ⟨σ i, hrowB i⟩
    · rintro ⟨i', rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective i'
      exact ⟨κ i, (hrowB i).symm⟩
  have hc : Set.range A.col = Set.range B.col := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨i, rfl⟩ := hsurj k
      exact ⟨i, hcolB i⟩
    · rintro ⟨i, rfl⟩
      exact ⟨κ i, (hcolB i).symm⟩
  have hrow := strictAnti_eq_of_range_eq A.row_strictAnti B.row_strictAnti hr
  have hcol := strictAnti_eq_of_range_eq A.col_strictAnti B.col_strictAnti hc
  obtain ⟨r1, c1, _, _, _⟩ := A
  obtain ⟨r2, c2, _, _, _⟩ := B
  simp only at hrow hcol
  subst hrow hcol
  rfl

namespace Point

variable {S : Setting n} {E : Type*} [Field E] [CharZero E] (p : Point S E)

/-- If `A ≠ B` then `Σ` is nonempty.

**Differs from the paper's route.**  The paper recovers both flag lists from equal proper coframes
by the support test of `sc:atlas` and `sc:coprime`, which at a point of the graph needs the
nonvanishing of the atlas coordinates there.  Here `Σ = ∅` makes every entry of the generic causal
matrix an independent variable, and `eq:exchange-minors` forces the flag lists to agree. -/
theorem sigma_nonempty_of_ne (hne : S.A ≠ S.B) : p.sigma.Nonempty := by
  by_contra hemp
  have hS : p.sigma = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
  have h := finite_exchange_minors p
  rw [hS] at h
  have hbound : ∀ D : BetaDiagram (n + 1), S.IsMember D → (∀ i, D.row i ≤ S.M) ∧
      (∀ i, 0 ≤ D.col i) := by
    intro D hD
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have := D.row_strictAnti.antitone (Fin.zero_le i)
      have := Coframe.row_zero_eq D hD.normalized
      have := hD.span_eq
      omega
    · exact hD.normalized ▸ D.col_strictAnti.antitone (Fin.le_last i)
  exact hne (eq_of_minors_eq_empty S.M S.A S.B (hbound S.A (Or.inl rfl)).1
    (hbound S.A (Or.inl rfl)).2 (hbound S.B (Or.inr rfl)).1 (hbound S.B (Or.inr rfl)).2 h)

/-- If `A ≠ B` then `q = min Σ < M`.  No consumer in this tree: the paper's `q < M` for a nonliteral
comparison, used by the periodic-refinement sections. -/
theorem q_lt_M_of_ne (hne : S.A ≠ S.B) : p.q < S.M := p.q_lt_M (p.sigma_nonempty_of_ne hne)

/-- `q = min Σ = ord_z (β - 1)` whenever `Σ` is nonempty (equivalently `A ≠ B`; for `A = B`,
`β = 1` and the order is `⊤`). -/
theorem q_eq_order_of_nonempty (hn : p.sigma.Nonempty) :
    (p.q : ℕ∞) = PowerSeries.order (p.beta - 1) := by
  have hq : p.q = p.sigma.min' hn := by unfold Point.q; rw [dite_eq_left hn]
  have hqmem : p.q ∈ p.sigma := by rw [hq]; exact Finset.min'_mem _ _
  have hmem := hqmem
  simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc] at hmem
  symm
  rw [PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi => ?_⟩
  · rw [map_sub, PowerSeries.coeff_one, ite_eq_right_iff.mpr (fun h => by omega), sub_zero]
    exact hmem.2
  · rw [map_sub, PowerSeries.coeff_one]
    by_cases h0 : i = 0
    · subst h0
      simp [p.constantCoeff_beta]
    · rw [ite_eq_right_iff.mpr (fun h => by omega), sub_zero]
      by_contra hc
      have hin : i ∈ p.sigma := by
        simp only [Point.sigma, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨by omega, by omega⟩, hc⟩
      have := Finset.min'_le _ _ hin
      omega


/-- `q = min Σ = ord_z (β - 1)` for a nonliteral comparison (and `q < M`, `q_lt_M_of_ne`). -/
theorem q_eq_order (hne : S.A ≠ S.B) : (p.q : ℕ∞) = PowerSeries.order (p.beta - 1) :=
  p.q_eq_order_of_nonempty (p.sigma_nonempty_of_ne hne)

end Point

end SkewCoframeRigidity.Exchange
