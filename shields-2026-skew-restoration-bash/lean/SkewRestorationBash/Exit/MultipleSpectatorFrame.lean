/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCoarseOnly
import SkewRestorationBash.Exit.MultipleDerivationFrame

/-!
# The coordinate frame of the residue field

The spectator-flat elements form a subfield `F` of the residue field.  The letters above the
selected span that are not pivots are the spectators `z`.  For each spectator `u` there is a
compensated derivation, fixing the coarse images and every spectator-flat element, which moves `u`
alone among the spectators.  By the derivation criterion the spectators are algebraically
independent over `F`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- The spectator-flat elements of the residue field form a subfield. -/
def spectatorFlatSubfield (ω : MarkedInner) (hω : ω.IsLegal) (M₀ : ℕ) :
    Subfield (OtherField c.top) where
  carrier := {x | SpectatorFlat c ω hω M₀ x}
  zero_mem' := SpectatorFlat.zero c
  one_mem' := by
    intro I _ index hindex weight _
    exact Derivation.map_one_eq_zero _
  add_mem' := fun ha hb => SpectatorFlat.add c ha hb
  mul_mem' := fun ha hb => SpectatorFlat.mul c ha hb
  neg_mem' := by
    intro x hx I _ index hindex weight hfix
    rw [map_neg, hx index hindex weight hfix, neg_zero]
  inv_mem' := by
    intro x hx I _ index hindex weight hfix
    rw [Derivation.leibniz_inv, hx index hindex weight hfix]
    simp

/-- **A compensated driver for a spectator.**  For a raw `s` above the selected span that is not
a pivot there is a derivation killing every spectator-flat element, whose value on a non-pivot
generator `k` above the span is `1` at `k = s` and `0` otherwise. -/
theorem exists_driver {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width)
    (s : ℕ+) (hs : c.top < s) (hne : ∀ i, pivot i ≠ s)
    {M₀ : ℕ} (hcover : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width < s) :
    ∃ D : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ x, SpectatorFlat c ω hω M₀ x → D x = 0) ∧
      ∀ (k : ℕ+) (hk : c.top < k), (∀ i, pivot i ≠ k) →
        D (residueGenerator c.top ⟨k, ne_of_gt hk⟩) = if s = k then 1 else 0 := by
  classical
  let ι := {i : Fin n // s < pivot i}
  let K := OtherField c.top
  let f : Fin n → Lambda := fun i => ω.modifiedGenerator hω (coarse i)
  have hder (i : Fin n) (j : ℕ+) (hj : c.top < j) :
      residueGeneratorDeriv c.top ⟨j, ne_of_gt hj⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i))) =
        c.residueMap (pderiv j (ω.modifiedGenerator hω (coarse i))) :=
    residueGeneratorDeriv_residueMap c j hj _
  have hzero (i j : Fin n) (hij : pivot i < pivot j) : pderiv (pivot j) (f i) = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have he := hω.modifiedGenerator_var_le (coarse i) (pivot j) hmem
    rw [← hphase i] at he
    have hlt : (pivot i : ℤ) < (pivot j : ℤ) := by exact_mod_cast hij
    omega
  -- the Jacobian of the images above `s`
  let A : Matrix ι ι K := fun i j => c.residueMap (pderiv (pivot j.1) (f i.1))
  let b : ι → K := fun i => -c.residueMap (pderiv s (f i.1))
  have htri : A.IsLowerTriangular := by
    intro i j hij
    change c.residueMap (pderiv (pivot j.1) (f i.1)) = 0
    rw [hzero i.1 j.1 (hpivot (show i.1 < j.1 from hij)), map_zero]
  have hdg (i : ι) : A i i ≠ 0 := by
    change c.residueMap (pderiv (pivot i.1) (f i.1)) ≠ 0
    exact rowProbeLead_ne_zero c hω hp (coarse i.1) (pivot i.1) (hphase i.1)
  have hdet : IsUnit A.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [Matrix.det_of_isLowerTriangular A htri]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => hdg i)
  let w : ι → K := A⁻¹ *ᵥ b
  have hw : A *ᵥ w = b := by
    change A *ᵥ (A⁻¹ *ᵥ b) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hdet, Matrix.one_mulVec]
  let index : Option ι → ℕ+ := fun o => o.elim s (fun j => pivot j.1)
  have hindex : ∀ o, c.top < index o := fun o => o.rec hs (fun j => hpiv j.1)
  let wt : Option ι → K := fun o => o.elim 1 w
  have hexp : ∀ g : K, protectedResidueSpectator c index hindex wt g =
      residueGeneratorDeriv c.top ⟨s, ne_of_gt hs⟩ g +
        ∑ j : ι, w j * residueGeneratorDeriv c.top ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩ g := by
    intro g
    rw [protectedResidueSpectator_apply, Fintype.sum_option]
    simp only [wt, index, Option.elim_none, Option.elim_some, one_mul]
  have hδy : ∀ i : ι, protectedResidueSpectator c index hindex wt (c.residueMap (f i.1)) = 0 := by
    intro i
    rw [hexp, hder i.1 s hs]
    have e : ∑ j : ι, w j * residueGeneratorDeriv c.top ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩
        (c.residueMap (ω.modifiedGenerator hω (coarse i.1))) =
        ∑ j : ι, w j * c.residueMap (pderiv (pivot j.1) (f i.1)) :=
      Finset.sum_congr rfl fun j _ => by rw [hder i.1 _ (hpiv j.1)]
    rw [e]
    have h := congrFun hw i
    change ∑ j, A i j * w j = b i at h
    have : ∑ j : ι, w j * c.residueMap (pderiv (pivot j.1) (f i.1)) = b i := by
      rw [← h]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [this]
    change c.residueMap (pderiv s (f i.1)) + -c.residueMap (pderiv s (f i.1)) = 0
    ring
  have hfix : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      protectedResidueSpectator c index hindex wt (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
    intro m hm
    have hbefore : (m : ℤ) * ω.period + ω.width < s →
        protectedResidueSpectator c index hindex wt
          (c.residueMap (ω.modifiedGenerator hω m)) = 0 := by
      intro hlt
      apply protected_residue_spectator_fixes_earlier_coarse c hω m index hindex wt
      intro o
      rcases o with _ | j
      · exact hlt
      · change (m : ℤ) * ω.period + ω.width < ((pivot j.1 : ℕ+) : ℤ)
        have : (s : ℤ) < pivot j.1 := by exact_mod_cast j.2
        omega
    rcases hcover m hm with ⟨i, rfl⟩ | hlt
    · by_cases hi : s < pivot i
      · exact hδy ⟨i, hi⟩
      · apply hbefore
        have : pivot i < s := lt_of_le_of_ne (not_lt.mp hi) (hne i)
        rw [← hphase i]
        exact_mod_cast this
    · exact hbefore hlt
  refine ⟨protectedResidueSpectator c index hindex wt, fun x hx => hx index hindex wt hfix, ?_⟩
  intro k hk hk'
  rw [protectedResidueSpectator_apply, Fintype.sum_option]
  have h1 : ∀ j : ι, residueGeneratorDeriv c.top ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩
      (residueGenerator c.top ⟨k, ne_of_gt hk⟩) = 0 := by
    intro j
    rw [residueGeneratorDeriv_generator]
    have : (⟨k, ne_of_gt hk⟩ : {j : ℕ+ // j ≠ c.top}) ≠ ⟨pivot j.1, ne_of_gt (hpiv j.1)⟩ := by
      intro h
      exact hk' j.1 (congrArg Subtype.val h).symm
    rw [if_neg this]
  simp only [wt, index, Option.elim_none, Option.elim_some, one_mul, h1, mul_zero,
    Finset.sum_const_zero, add_zero, residueGeneratorDeriv_generator]
  by_cases h : s = k
  · subst h; simp
  · have : (⟨k, ne_of_gt hk⟩ : {j : ℕ+ // j ≠ c.top}) ≠ ⟨s, ne_of_gt hs⟩ := by
      intro h'
      exact h (congrArg Subtype.val h').symm
    rw [if_neg this, if_neg h]

/-- The spectators: raws above the selected span that are not pivots. -/
abbrev Spectators (c : SelectedCoordinate Y hY) {n : ℕ} (pivot : Fin n → ℕ+) :=
  {u : ℕ+ // c.top < u ∧ ∀ i, pivot i ≠ u}

/-- The spectator generators of the residue field. -/
noncomputable def spectatorGenerator {n : ℕ} (pivot : Fin n → ℕ+) (u : Spectators c pivot) :
    OtherField c.top :=
  residueGenerator c.top ⟨u.1, ne_of_gt u.2.1⟩

/-- **The spectators are algebraically independent over the spectator-flat subfield.** -/
theorem spectators_algebraicIndependent {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hlist : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width ≤ c.top) :
    AlgebraicIndependent (spectatorFlatSubfield c ω hω M₀) (spectatorGenerator c pivot) := by
  classical
  have hcov : ∀ s : ℕ+, c.top < s → ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width < s := by
    intro s hs m hm
    rcases hlist m hm with h | h
    · exact Or.inl h
    · right
      have : (c.top : ℤ) < s := by exact_mod_cast hs
      omega
  have hex : ∀ u : Spectators c pivot, ∃ D : Derivation ℚ (OtherField c.top) (OtherField c.top),
      (∀ x, SpectatorFlat c ω hω M₀ x → D x = 0) ∧
      ∀ (k : ℕ+) (hk : c.top < k), (∀ i, pivot i ≠ k) →
        D (residueGenerator c.top ⟨k, ne_of_gt hk⟩) = if u.1 = k then 1 else 0 :=
    fun u => exists_driver c hω hp pivot coarse hpivot hpiv hphase u.1 u.2.1 u.2.2
      (hcov u.1 u.2.1)
  choose D hDflat hDgen using hex
  refine algebraicIndependent_of_derivations (fun u => (D u : OtherField c.top → OtherField c.top))
    (fun u a b => (D u).map_add a b)
    (fun u a b => by simpa [smul_eq_mul] using (D u).leibniz a b)
    (fun u b => hDflat u b.1 b.2) (fun u k => ?_)
  rw [spectatorGenerator, hDgen u k.1 k.2.1 k.2.2]
  by_cases h : u = k
  · rw [if_pos (congrArg Subtype.val h), if_pos h]
  · rw [if_neg (fun h' => h (Subtype.ext h')), if_neg h]

end SkewRestorationBash
