/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleSpectatorFrame
import SkewRestorationBash.Exit.MultipleLeadingChainFlat

/-!
# Triangular inversion: the residue of every polynomial is a polynomial in the spectators

Manuscript, `a22repeat:image-ring`: "Triangular inversion is a polynomial change of coordinates
over \(\mathbb K\) between the original high raws and \((\mathbf y,\mathbf z)\)."

Let `F` be the subfield of spectator-flat elements of the residue field and `z` the spectators.
Every letter at or below the selected span is flat, so it lies in `F`.  A spectator is a
generator.  A pivot letter `h_u`, `u = m p + w`, is recovered from the flat coarse image
`y_m = c_m h_u + d_m`: the coefficient `c_m` is a product of low normalizing factors, and `d_m` is a
polynomial in the letters below `u`.  By induction on the letter index, the residue of every
letter, hence of every polynomial, lies in the image of `F[z]`.
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- A polynomial with vanishing partial derivative at a letter does not involve that letter. -/
theorem notMem_vars_of_pderiv_eq_zero (P : Lambda) (i : ℕ+) (h : pderiv i P = 0) :
    i ∉ P.vars := by
  classical
  intro hi
  obtain ⟨m, hm, hmi⟩ := (mem_vars i).mp hi
  have hmi' : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmi)
  have h0 := congrArg (fun Q => Q.coeff (m - Finsupp.single i 1)) h
  simp only [coeff_pderiv] at h0
  have hmm : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext v
    by_cases hv : v = i
    · subst hv; simp; omega
    · simp [hv]
  rw [hmm] at h0
  have hnat : ((m - Finsupp.single i 1 : ℕ+ →₀ ℕ) i : ℕ) + 1 = m i := by
    simp; omega
  have hcast : ((((m - Finsupp.single i 1 : ℕ+ →₀ ℕ) i : ℕ) : ℚ) + 1) = (m i : ℚ) := by
    exact_mod_cast hnat
  rw [hcast] at h0
  have hne : (m i : ℚ) ≠ 0 := by exact_mod_cast hmi'.ne'
  have hc : P.coeff m ≠ 0 := mem_support_iff.mp hm
  exact (mul_eq_zero.mp (by simpa using h0)).elim hc hne

/-- A product of polynomials of span below `n` has span below `n`. -/
theorem polynomialSpan_mul_lt {f g : Lambda} {n : ℕ} (hf : polynomialSpan f < n)
    (hg : polynomialSpan g < n) : polynomialSpan (f * g) < n :=
  (polynomialSpan_mul_le f g).trans_lt (max_lt hf hg)

theorem polynomialSpan_pow_lt {f : Lambda} {n : ℕ} (hn : 0 < n) (hf : polynomialSpan f < n)
    (k : ℕ) : polynomialSpan (f ^ k) < n :=
  (polynomialSpan_pow_le f k).trans_lt hf

/-- The top coefficient of the modified generator has span below the period. -/
theorem pderiv_modifiedGenerator_top_span {ω : MarkedInner} (hω : ω.IsLegal) (m L : ℕ+)
    (hL : (L : ℤ) = (m : ℤ) * ω.period + ω.width) :
    (polynomialSpan (pderiv L (ω.modifiedGenerator hω m)) : ℤ) < ω.period := by
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := by omega
  obtain ⟨p, hpZ⟩ : ∃ p : ℕ, (p : ℤ) = ω.period := ⟨ω.period.toNat, Int.toNat_of_nonneg hp₀.le⟩
  have hp : 0 < p := by omega
  have hA : polynomialSpan (ω.normalA hω) < p := by
    have := hω.normal_mark_spans.1
    omega
  have hB : polynomialSpan (ω.normalB hω) < p := by
    have := hω.normal_mark_spans.2
    omega
  have hT : polynomialSpan (ω.normalTheta hω) < p := by
    have := hω.normalTheta_span_le
    omega
  have hC : polynomialSpan (ω.normalC hω) < p := by
    have := hω.normalC_span_le
    omega
  rw [hω.pderiv_modifiedGenerator_top m L hL]
  have hs1 : polynomialSpan ((-1 : Lambda) ^ (((ω.compose (horizontalRow m)).image Prod.fst).card
      - 1)) < p := by
    refine (polynomialSpan_pow_le _ _).trans_lt ?_
    have : polynomialSpan (-1 : Lambda) = 0 := by
      simp [polynomialSpan]
    omega
  have h1 := polynomialSpan_pow_lt hp hA ((m : ℕ) - 1)
  have h2 := polynomialSpan_pow_lt hp hC (m : ℕ)
  have h3 := polynomialSpan_pow_lt hp hB ((m : ℕ) - 1)
  have := polynomialSpan_mul_lt h1
    (polynomialSpan_mul_lt hs1 (polynomialSpan_mul_lt (polynomialSpan_mul_lt hT h2) h3))
  rw [← hpZ]
  exact_mod_cast this

/-- The modified generator is linear in its top letter with the low coefficient: the remainder
involves only the letters below it. -/
theorem modifiedGenerator_linear_top {ω : MarkedInner} (hω : ω.IsLegal) (m L : ℕ+)
    (hL : (L : ℤ) = (m : ℤ) * ω.period + ω.width) :
    ∀ k ∈ (ω.modifiedGenerator hω m - pderiv L (ω.modifiedGenerator hω m) * X L).vars, k < L := by
  intro k hk
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := by omega
  set lead := pderiv L (ω.modifiedGenerator hω m) with hlead
  have hlow : (polynomialSpan lead : ℤ) < ω.period := pderiv_modifiedGenerator_top_span hω m L hL
  have hm : (1 : ℤ) ≤ m := by exact_mod_cast m.pos
  have hLp : ω.period ≤ (L : ℤ) := by
    have h := mul_le_mul_of_nonneg_right hm hp₀.le
    rw [one_mul] at h
    omega
  have hlz : pderiv L lead = 0 := by
    apply pderiv_eq_zero_of_notMem_vars
    intro hmem
    have : (L : ℕ) ≤ polynomialSpan lead := Finset.le_sup hmem
    have : (L : ℤ) ≤ polynomialSpan lead := by exact_mod_cast this
    omega
  have hdz : pderiv L (ω.modifiedGenerator hω m - lead * X L) = 0 := by
    rw [map_sub, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hlz, pderiv_X]
    simp [hlead]
  have hnotL := notMem_vars_of_pderiv_eq_zero _ L hdz
  have hle : (k : ℤ) ≤ L := by
    rcases Finset.mem_union.mp (vars_sub_subset (p := ω.modifiedGenerator hω m) (q := lead * X L) hk) with h | h
    · have := hω.modifiedGenerator_var_le m k h
      omega
    · rcases Finset.mem_union.mp (vars_mul _ _ h) with h' | h'
      · have : (k : ℕ) ≤ polynomialSpan lead := Finset.le_sup h'
        have : (k : ℤ) ≤ polynomialSpan lead := by exact_mod_cast this
        omega
      · have : k = L := by
          rw [vars_X] at h'
          simpa using h'
        rw [this]

  have hne : k ≠ L := fun h => hnotL (h ▸ hk)
  have : (k : ℕ) < L := lt_of_le_of_ne (by exact_mod_cast hle) (fun h => hne (PNat.coe_injective h))
  exact_mod_cast this

/-- The residue of a polynomial lies in a subring that contains the rationals and the residues of
all its letters. -/
theorem residue_mem_subring (R : Subring (OtherField c.top))
    (hq : ∀ q : ℚ, algebraMap ℚ (OtherField c.top) q ∈ R) (P : Lambda)
    (h : ∀ k ∈ P.vars, c.residueMap (X k) ∈ R) : c.residueMap P ∈ R := by
  classical
  rw [show c.residueMap P = c.residueMap (∑ m ∈ P.support, monomial m (P.coeff m)) from
    congrArg _ P.as_sum, map_sum]
  refine Subring.sum_mem _ fun m hm => ?_
  rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
  refine Subring.mul_mem _ ?_ (Subring.prod_mem _ fun k hk => ?_)
  · have : c.residueMap (C (P.coeff m)) = algebraMap ℚ (OtherField c.top) (P.coeff m) := by
      have := RingHom.ext_rat (c.residueMap.comp (algebraMap ℚ Lambda))
        (algebraMap ℚ (OtherField c.top))
      exact congrArg (fun f => f (P.coeff m)) this
    rw [this]
    exact hq _
  · rw [map_pow]
    refine Subring.pow_mem _ (h k ?_) _
    exact (mem_vars k).mpr ⟨m, hm, hk⟩

/-- **Triangular inversion.**  The residue of every polynomial lies in the image of the polynomial
ring in the spectators over the spectator-flat subfield. -/
theorem residue_mem_spectator_polynomials {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hM : ∀ i, (coarse i : ℕ) ≤ M₀) (P : Lambda) :
    ∃ N : MvPolynomial (Spectators c pivot) (spectatorFlatSubfield c ω hω M₀),
      c.residueMap P = aeval (spectatorGenerator c pivot) N := by
  classical
  let F := spectatorFlatSubfield c ω hω M₀
  let Rs : Subalgebra F (OtherField c.top) := (aeval (spectatorGenerator c pivot)).range
  have hF : ∀ x, SpectatorFlat c ω hω M₀ x → x ∈ Rs := fun x hx =>
    ⟨C (⟨x, hx⟩ : F), by show aeval _ (C _) = x; rw [aeval_C]; rfl⟩
  have hqF : ∀ q : ℚ, algebraMap ℚ (OtherField c.top) q ∈ Rs := by
    intro q
    have : algebraMap ℚ (OtherField c.top) q = algebraMap F (OtherField c.top)
        (algebraMap ℚ F q) := IsScalarTower.algebraMap_apply ℚ F (OtherField c.top) q
    rw [this]
    exact Rs.algebraMap_mem _
  have hlowflat : ∀ f : Lambda, polynomialSpan f ≤ (c.top : ℕ) →
      SpectatorFlat c ω hω M₀ (c.residueMap f) := by
    intro f hf I _ index hindex weight _
    exact protected_residue_spectator_fixes_low c index hindex weight f hf
  have hletter : ∀ k : ℕ+, c.residueMap (X k) ∈ Rs := by
    intro k
    induction' hkn : (k : ℕ) using Nat.strong_induction_on with kn ih generalizing k
    by_cases hk : (k : ℕ) ≤ c.top
    · apply hF
      apply hlowflat
      refine Finset.sup_le fun j hj => ?_
      rw [vars_X] at hj
      simp only [Finset.mem_singleton] at hj
      rw [hj]; exact hk
    · have hkt : c.top < k := by exact_mod_cast not_le.mp hk
      by_cases hsp : ∀ i, pivot i ≠ k
      · have : c.residueMap (X k) = spectatorGenerator c pivot ⟨k, hkt, hsp⟩ := by
          rw [spectatorGenerator, c.residueMap_other k (ne_of_gt hkt)]
          rfl
        rw [this]
        exact ⟨X ⟨k, hkt, hsp⟩, by show aeval _ (X _) = _; rw [aeval_X]⟩
      · push Not at hsp
        obtain ⟨i, hi⟩ := hsp
        have hphi := hphase i
        rw [hi] at hphi
        let m := coarse i
        have hy : SpectatorFlat c ω hω M₀ (c.residueMap (ω.modifiedGenerator hω m)) :=
          by intro I _ index hindex weight hfix; exact hfix m (hM i)
        have hlead : SpectatorFlat c ω hω M₀ (rowProbeLead c ω hω m k) :=
          SpectatorFlat.rowProbeLead c hp m k hphi
        have hne := rowProbeLead_ne_zero c hω hp m k hphi
        set leadP := pderiv k (ω.modifiedGenerator hω m) with hleadP
        have hd := modifiedGenerator_linear_top hω m k hphi
        have hdres : c.residueMap (ω.modifiedGenerator hω m - leadP * X k) ∈ Rs := by
          apply residue_mem_subring c Rs.toSubring hqF
          intro j hj
          have hjk := hd j hj
          exact ih j (by rw [← hkn]; exact_mod_cast hjk) j rfl
        have hsplit : c.residueMap (X k) =
            (rowProbeLead c ω hω m k)⁻¹ *
              (c.residueMap (ω.modifiedGenerator hω m) -
                c.residueMap (ω.modifiedGenerator hω m - leadP * X k)) := by
          rw [map_sub, map_mul, sub_sub_cancel]
          have : c.residueMap leadP = rowProbeLead c ω hω m k := rfl
          rw [this, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
        rw [hsplit]
        refine Subalgebra.mul_mem _ (hF _ ?_) (Subalgebra.sub_mem _ (hF _ hy) hdres)
        exact (spectatorFlatSubfield c ω hω M₀).inv_mem hlead
  have hmem : c.residueMap P ∈ Rs.toSubring :=
    residue_mem_subring c Rs.toSubring hqF P (fun k _ => hletter k)
  obtain ⟨N, hN⟩ := hmem
  exact ⟨N, hN.symm⟩

/-- **The coordinate frame of the residue field.**  The coarse field is the subfield of
spectator-flat elements, the spectators are the non-pivot letters above the selected span, and
the spectators are independent over it. -/
noncomputable def spectatorFrameOf {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hlist : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width ≤ c.top) :
    SpectatorFrame c ω hω M₀ where
  F := spectatorFlatSubfield c ω hω M₀
  σ := Spectators c pivot
  z := spectatorGenerator c pivot
  indep := spectators_algebraicIndependent c hω hp pivot coarse hpivot hpiv hphase hlist
  coarse_flat := fun b => b.2
  flat_coarse := fun x hx => ⟨⟨x, hx⟩, rfl⟩

/-- **Flatness of the leading-chain factors, with the coordinate frame supplied.**  Factors of the
form residue of a polynomial over a flat nonzero residue, whose product is the flat leading
coefficient of the parent, are each spectator-flat.  The remaining inputs are the residue
Hessenberg identity (`hessenberg`), the flatness of the parent (`parent_flat`), and that the
denominators are flat (`hden`); the coordinate theorem is no longer an input. -/
theorem leading_chain_factors_flat_of_fractions {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {n : ℕ} (pivot coarse : Fin n → ℕ+) (hpivot : StrictMono pivot)
    (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hM : ∀ i, (coarse i : ℕ) ≤ M₀)
    (hlist : ∀ m : ℕ+, (m : ℕ) ≤ M₀ →
      (∃ i, coarse i = m) ∨ (m : ℤ) * ω.period + ω.width ≤ c.top)
    {e : ℕ} (B : Fin (e + 1) → OtherField c.top) (χ₀ : OtherField c.top)
    (a b : Fin (e + 1) → Lambda)
    (hB : ∀ i, B i = c.residueMap (a i) / c.residueMap (b i))
    (ha : ∀ i, c.residueMap (a i) ≠ 0) (hbne : ∀ i, c.residueMap (b i) ≠ 0)
    (hden : ∀ i, SpectatorFlat c ω hω M₀ (c.residueMap (b i)))
    (hessenberg : ∏ i, B i = χ₀) (parent_flat : SpectatorFlat c ω hω M₀ χ₀) :
    ∀ i, SpectatorFlat c ω hω M₀ (B i) := by
  classical
  let fr := spectatorFrameOf c hω hp pivot coarse hpivot hpiv hphase hlist
  have hN : ∀ i, ∃ N : MvPolynomial (Spectators c pivot) (spectatorFlatSubfield c ω hω M₀),
      c.residueMap (a i) = aeval (spectatorGenerator c pivot) N := fun i =>
    residue_mem_spectator_polynomials c hω hp pivot coarse hpiv hphase hM (a i)
  choose N hNeq using hN
  let u : Fin (e + 1) → spectatorFlatSubfield c ω hω M₀ := fun i =>
    ⟨(c.residueMap (b i))⁻¹, (spectatorFlatSubfield c ω hω M₀).inv_mem (hden i)⟩
  refine leading_chain_factors_flat c fr B χ₀ hessenberg parent_flat N u ?_ ?_ ?_
  · intro i h0
    apply ha i
    rw [hNeq i, h0]
    exact map_zero _
  · intro i h0
    apply hbne i
    have : (c.residueMap (b i))⁻¹ = 0 := congrArg Subtype.val h0
    exact inv_eq_zero.mp this
  · intro i
    rw [hB i, hNeq i, div_eq_mul_inv]
    rfl

end SkewRestorationBash
