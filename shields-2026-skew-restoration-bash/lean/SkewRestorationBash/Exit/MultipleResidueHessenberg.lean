/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.RepeatedPrimeLinks
import SkewRestorationBash.Exit.MultipleCoarseField
import SkewCornerDescent.Matrix.OriginalResidueFactorization

/-!
# The residue Hessenberg identity and the flatness of its factors

Manuscript, `a22repeat:hessenberg`: "\(\det\mathcal H_H(\chi)=(-\chi)^e\chi_H\)", and
`a22repeat:all-phase`: "At \(\chi=0\) the matrix is triangular, so \(\det\mathcal
H_H(0)=\prod_{i=0}^e B_i(0)\ne0\)."  With `a22repeat:actual-links`, "\(B_i\) is the monic whole of
an actual connected diagram \(Z_i\)".

The ordered response of the parent profile at the selected prime is upper triangular, and its
diagonal entries are the monic responses of the actual cap and link numerators
(`repeated_response_numerator`).  The parent whole factors as a nonzero lower scalar times their
product (`originalHessenberg_residue_factorization`).  If the parent whole and the denominators of
the numerators are coarse, every factor is coarse.

Inputs left as hypotheses:
* `hparent`, the parent: "The original whole of \(H\) and its complete proper corner belong to
  \(\mathbb K[\mathbf y]\), up to their fixed nonzero low normalizations"
  (`a22repeat:image-ring`).
* `hden`, the denominators: "Its denominators are products of regular component wholes and selected
  proper corners, all spectator-flat and nonzero at \(f\)".
* `hP0`, "the original parent whole is not divisible by \(f\)" (`a22repeat:all-phase`).
-/

open scoped BigOperators Matrix

namespace SkewRestorationBash

open SkewCornerDescent.Matrix SkewCornerDescent.Matrix.SelectedCoordinate
open MvPolynomial CornerGluing

variable {Y : Diagram} {hY : IsConnectedSkew Y} (c : SelectedCoordinate Y hY)

/-- **The residue Hessenberg identity.**  The parent whole is a nonzero lower scalar times the
product of the monic responses of its actual cap and link numerators. -/
theorem parent_whole_eq_scalar_mul_responses {n : ℕ} (P : Profile n)
    (hpos : 0 < originalSelectedCount (hD := hY) P)
    (hmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ)) :
    ∃ F ∈ residueLowerField c.top c.top, F ≠ 0 ∧
      c.residueMap P.schur =
        F * ∏ i : Fin (originalSelectedCount (hD := hY) P + 1),
          numeratorMonicResponse c (repeatedResponseNumerator c P hpos i) := by
  obtain ⟨F, hF, hF0, h⟩ := c.originalHessenberg_residue_factorization P hmax
  refine ⟨F, hF, hF0, ?_⟩
  rw [h]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (repeated_response_numerator c P hpos i).2.2.2.2

/-- **Flatness of the cap and link responses.**  If the parent whole and the denominators of the
actual numerators are coarse, every monic response of a cap or link numerator is coarse, hence
spectator-flat.  This is `a22repeat:all-phase`, from the product being coarse. -/
theorem repeated_responses_mem_coarse {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {m : ℕ} (pivot coarse : Fin m → ℕ+)
    (hpivot : StrictMono pivot) (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hM : ∀ i, (coarse i : ℕ) ≤ M₀)
    (hlist : ∀ m' : ℕ+, (m' : ℕ) ≤ M₀ →
      (∃ i, coarse i = m') ∨ (m' : ℤ) * ω.period + ω.width ≤ c.top)
    {n : ℕ} (P : Profile n) (hpos : 0 < originalSelectedCount (hD := hY) P)
    (hmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (hP0 : c.residueMap P.schur ≠ 0)
    (hparent : c.residueMap P.schur ∈ coarseField c ω hω M₀)
    (hden : ∀ i : Fin (originalSelectedCount (hD := hY) P + 1),
      c.residueMap (pderiv (repeatedResponseNumerator c P hpos i).topVar
        (repeatedResponseNumerator c P hpos i).schur) ∈ coarseField c ω hω M₀) :
    ∀ i : Fin (originalSelectedCount (hD := hY) P + 1),
      numeratorMonicResponse c (repeatedResponseNumerator c P hpos i) ∈
        coarseField c ω hω M₀ := by
  classical
  obtain ⟨F, hF, hF0, h⟩ := parent_whole_eq_scalar_mul_responses c P hpos hmax
  have hFc : F ∈ coarseField c ω hω M₀ := Subfield.subset_closure (Or.inl hF)
  set B : Fin (originalSelectedCount (hD := hY) P + 1) → OtherField c.top := fun i =>
    numeratorMonicResponse c (repeatedResponseNumerator c P hpos i) with hBdef
  have hprod : ∏ i, B i = c.residueMap P.schur / F := by
    rw [h, mul_div_cancel_left₀ _ hF0]
  have hχ₀ : c.residueMap P.schur / F ∈ coarseField c ω hω M₀ :=
    (coarseField c ω hω M₀).div_mem hparent hFc
  have hχne : c.residueMap P.schur / F ≠ 0 := div_ne_zero hP0 hF0
  have hBne : ∀ i, B i ≠ 0 := fun i h0 => hχne (by
    rw [← hprod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) h0)
  refine chain_factors_mem_coarse c hω hp pivot coarse hpivot hpiv hphase hM hlist B
    (c.residueMap P.schur / F) (fun i => (repeatedResponseNumerator c P hpos i).schur)
    (fun i => pderiv (repeatedResponseNumerator c P hpos i).topVar
      (repeatedResponseNumerator c P hpos i).schur) (fun i => rfl) ?_ ?_ hden hprod hχ₀
  · intro i h0
    apply hBne i
    change c.residueMap _ / c.residueMap _ = 0
    rw [h0, zero_div]
  · exact fun i => (repeated_response_numerator c P hpos i).2.2.1

/-- The residue of the marked image of a polynomial in the coarse generators `h_1, …, h_{M₀}` is a
polynomial in the coarse images, hence coarse. -/
theorem residue_marked_image_mem_coarse {ω : MarkedInner} (hω : ω.IsLegal) {M₀ : ℕ} (g : Lambda)
    (hg : ∀ k ∈ g.vars, (k : ℕ) ≤ M₀) :
    c.residueMap (ω.modifiedCompositionMap hω g) ∈ coarseField c ω hω M₀ := by
  classical
  let R := (coarseField c ω hω M₀).toSubring
  rw [show ω.modifiedCompositionMap hω g =
      ω.modifiedCompositionMap hω (∑ m ∈ g.support, monomial m (g.coeff m)) from
    congrArg _ g.as_sum, map_sum, map_sum]
  refine Subring.sum_mem R fun m hm => ?_
  rw [monomial_eq, map_mul, map_mul, Finsupp.prod, map_prod, map_prod]
  refine Subring.mul_mem R ?_ (Subring.prod_mem R fun k hk => ?_)
  · have : c.residueMap (ω.modifiedCompositionMap hω (C (g.coeff m))) =
        algebraMap ℚ (OtherField c.top) (g.coeff m) := by
      have := RingHom.ext_rat ((c.residueMap.comp (ω.modifiedCompositionMap hω : Lambda →+* Lambda)).comp
        (algebraMap ℚ Lambda)) (algebraMap ℚ (OtherField c.top))
      exact congrArg (fun f => f (g.coeff m)) this
    rw [this, eq_ratCast (algebraMap ℚ (OtherField c.top))]
    exact SubfieldClass.ratCast_mem (coarseField c ω hω M₀) _
  · rw [map_pow, map_pow]
    refine Subring.pow_mem R ?_ _
    have hk' : (k : ℕ) ≤ M₀ := hg k ((mem_vars k).mpr ⟨m, hm, hk⟩)
    have : ω.modifiedCompositionMap hω (X k) = ω.modifiedGenerator hω k := by
      simp [MarkedInner.modifiedCompositionMap]
    rw [this]
    exact residue_coarse_image_mem c k hk'

/-- **The parent is coarse.**  "The original forward identity writes \(s_H=s_F\) as a fixed low
unit times the original marked image of the appropriate coarse whole polynomial": a whole of that
form has coarse residue. -/
theorem parent_mem_coarse_of_marked_image {ω : MarkedInner} (hω : ω.IsLegal) {M₀ : ℕ}
    {n : ℕ} (P : Profile n) (u g : Lambda) (hu : polynomialSpan u ≤ (c.top : ℕ))
    (hg : ∀ k ∈ g.vars, (k : ℕ) ≤ M₀)
    (hP : P.schur = u * ω.modifiedCompositionMap hω g) :
    c.residueMap P.schur ∈ coarseField c ω hω M₀ := by
  rw [hP, map_mul]
  exact (coarseField c ω hω M₀).mul_mem (residue_mem_coarseField_of_span c u hu)
    (residue_marked_image_mem_coarse c hω g hg)

/-- A nonzero polynomial of span below the selected span is nonzero in the residue. -/
theorem residue_ne_zero_of_span_lt {f : Lambda} (hf : f ≠ 0) (hlt : polynomialSpan f < (c.top : ℕ)) :
    c.residueMap f ≠ 0 := by
  apply (c.residueMap_ne_zero_iff _).mpr
  apply c.not_dvd_lower hf
  apply mem_supported.mpr
  intro j hj
  exact (Finset.le_sup hj).trans_lt hlt

/-- **The parent is coarse, from the forward identity.**  A parent whose whole is the whole of a
composite `D ∘ E` with a connected outer `D` of span at most `M₀` has coarse residue: the marked
image of `s_D` is, up to a sign and the low normalizations, the whole of the composite.
Manuscript, `a22repeat:image-ring`: "The original forward identity writes \(s_H=s_F\) as a fixed
low unit times the original marked image of the appropriate coarse whole polynomial." -/
theorem parent_mem_coarse_of_composite {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {M₀ : ℕ} {D : Diagram} (hD : IsConnectedSkew D)
    (hspan : span D ≤ M₀) {n : ℕ} (P : Profile n)
    (hP : P.schur = cellSchur (ω.compose D) (hω.connected_compose hD).1) :
    c.residueMap P.schur ∈ coarseField c ω hω M₀ := by
  obtain ⟨sign, hsign⟩ := hω.modifiedCompositionMap_cellSchur hD
  obtain ⟨hA, hB, hC, hT⟩ := hω.normal_factors_ne_zero
  have hw : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  have hw₀ : (0 : ℤ) ≤ ω.width := by positivity
  have hp₀ : 0 < ω.period := by omega
  obtain ⟨p, hpZ⟩ : ∃ p : ℕ, (p : ℤ) = ω.period := ⟨ω.period.toNat, Int.toNat_of_nonneg hp₀.le⟩
  have hpp : 0 < p := by omega
  have hpt : p ≤ (c.top : ℕ) := by exact_mod_cast (hpZ ▸ hp : (p : ℤ) ≤ c.top)
  have hAs : polynomialSpan (ω.normalA hω) < p := by have := hω.normal_mark_spans.1; omega
  have hBs : polynomialSpan (ω.normalB hω) < p := by have := hω.normal_mark_spans.2; omega
  have hCs : polynomialSpan (ω.normalC hω) < p := by have := hω.normalC_span_le; omega
  set den : Lambda := ω.normalA hω ^ (D.card - (D.image Prod.fst).card) *
      ω.normalB hω ^ (D.card - (D.image Prod.snd).card) *
      ω.normalC hω ^ (D.card - span D) with hden
  have hden_span : polynomialSpan den < p :=
    polynomialSpan_mul_lt (polynomialSpan_mul_lt (polynomialSpan_pow_lt hpp hAs _)
      (polynomialSpan_pow_lt hpp hBs _)) (polynomialSpan_pow_lt hpp hCs _)
  have hden0 : den ≠ 0 := mul_ne_zero (mul_ne_zero (pow_ne_zero _ hA) (pow_ne_zero _ hB))
    (pow_ne_zero _ hC)
  have hden_res : c.residueMap den ≠ 0 :=
    residue_ne_zero_of_span_lt c hden0 (lt_of_lt_of_le hden_span hpt)
  have hdenc : c.residueMap den ∈ coarseField c ω hω M₀ :=
    residue_mem_coarseField_of_span c den (lt_of_lt_of_le hden_span hpt).le
  have hg : ∀ k ∈ (cellSchur D hD.1).vars, (k : ℕ) ≤ M₀ := fun k hk =>
    (Finset.le_sup hk).trans ((polynomialSpan_cellSchur_le D hD.1).trans hspan)
  have hΦ := residue_marked_image_mem_coarse c hω (cellSchur D hD.1) hg
  have heq : c.residueMap (ω.modifiedCompositionMap hω (cellSchur D hD.1)) =
      (-1) ^ sign * (c.residueMap den * c.residueMap P.schur) := by
    rw [hsign, hP, map_mul, map_pow, map_neg, map_one, map_mul]
  have hfin : c.residueMap P.schur =
      ((-1) ^ sign)⁻¹ * (c.residueMap den)⁻¹ *
        c.residueMap (ω.modifiedCompositionMap hω (cellSchur D hD.1)) := by
    rw [heq]
    have hs : ((-1 : OtherField c.top) ^ sign) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
    field_simp
  rw [hfin]
  refine (coarseField c ω hω M₀).mul_mem ((coarseField c ω hω M₀).mul_mem ?_
    ((coarseField c ω hω M₀).inv_mem hdenc)) hΦ
  exact (coarseField c ω hω M₀).inv_mem ((coarseField c ω hω M₀).pow_mem
    ((coarseField c ω hω M₀).neg_mem (coarseField c ω hω M₀).one_mem) _)

/-- **Flatness of the cap and link responses, denominators derived.**  Under the maximal-prime
condition `hmax` (every edge component has span at most the selected span), the cofactor of every
actual numerator is a lower-field element, so only the parent hypotheses remain. -/
theorem repeated_responses_mem_coarse_of_maximal {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {m : ℕ} (pivot coarse : Fin m → ℕ+)
    (hpivot : StrictMono pivot) (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hM : ∀ i, (coarse i : ℕ) ≤ M₀)
    (hlist : ∀ m' : ℕ+, (m' : ℕ) ≤ M₀ →
      (∃ i, coarse i = m') ∨ (m' : ℤ) * ω.period + ω.width ≤ c.top)
    {n : ℕ} (P : Profile n) (hpos : 0 < originalSelectedCount (hD := hY) P)
    (hmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ))
    (hP0 : c.residueMap P.schur ≠ 0)
    (hparent : c.residueMap P.schur ∈ coarseField c ω hω M₀) :
    ∀ i : Fin (originalSelectedCount (hD := hY) P + 1),
      numeratorMonicResponse c (repeatedResponseNumerator c P hpos i) ∈
        coarseField c ω hω M₀ := by
  refine repeated_responses_mem_coarse c hω hp pivot coarse hpivot hpiv hphase hM hlist P hpos hmax
    hP0 hparent fun i => ?_
  exact residue_mem_coarseField_of_span c _ (repeated_response_numerator_cofactor_span_le c P hpos
    hmax i)

/-- A unit of the symmetric-function ring has generator span zero. -/
theorem polynomialSpan_eq_zero_of_isUnit {u : Lambda} (hu : IsUnit u) : polynomialSpan u = 0 := by
  obtain ⟨v, huv⟩ := hu.exists_right_inv
  have hu0 : u ≠ 0 := fun h => by simp [h] at huv
  have hv0 : v ≠ 0 := fun h => by simp [h] at huv
  have hd := totalDegree_mul_of_isDomain hu0 hv0
  rw [huv, totalDegree_one] at hd
  have h0 : u.totalDegree = 0 := by omega
  have hC : u = C (u.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp h0
  rw [hC]
  simp [polynomialSpan]

/-- **The parent whole is regular at the selected prime.**  A connected diagram `H` whose span
exceeds the selected span has a whole that the selected prime does not divide.  Manuscript,
`a22repeat:all-phase`: "Connected irreducibility and \(S<N\) imply that the original parent whole
is not divisible by \(f\)." -/
theorem parent_residue_ne_zero {H : Diagram} (hH : IsConnectedSkew H)
    (hspan : (c.top : ℕ) < span H) : c.residueMap (cellSchur H hH.1) ≠ 0 := by
  rw [c.residueMap_ne_zero_iff]
  intro hd
  obtain ⟨r, hr⟩ := hd
  have hirr := irreducible_cellSchur hH
  have hD0 : cellSchur Y hY.1 ≠ 0 := cellSchur_ne_zero Y hY.1
  have hspD : polynomialSpan (cellSchur Y hY.1) = (c.top : ℕ) := by
    rw [polynomialSpan_cellSchur hY, c.span_eq]
  have hspH : polynomialSpan (cellSchur H hH.1) = span H := polynomialSpan_cellSchur hH
  rcases hirr.isUnit_or_isUnit hr with hu | hu
  · have := polynomialSpan_eq_zero_of_isUnit hu
    rw [hspD] at this
    exact c.top.pos.ne' this
  · have hr0 : r ≠ 0 := hu.ne_zero
    have hspr := polynomialSpan_eq_zero_of_isUnit hu
    have := polynomialSpan_mul _ _ hD0 hr0
    rw [← hr, hspH, hspD, hspr, max_eq_left (Nat.zero_le _)] at this
    omega

/-- **Flatness of every cap and link response, from the composite parent.**  For a parent whose
whole is that of a composite `D ∘ E` with a connected outer `D` of span at most `M₀`, whose top
exceeds the selected span, and with every edge component of span at most the selected span, every
monic response of an actual cap or link numerator is a member of the coarse field.  No flatness
hypothesis remains: `hP0`, `hparent` and `hden` are all derived. -/
theorem repeated_responses_mem_coarse_of_composite {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period ≤ (c.top : ℤ)) {m : ℕ} (pivot coarse : Fin m → ℕ+)
    (hpivot : StrictMono pivot) (hpiv : ∀ i, c.top < pivot i)
    (hphase : ∀ i, (pivot i : ℤ) = (coarse i : ℤ) * ω.period + ω.width) {M₀ : ℕ}
    (hM : ∀ i, (coarse i : ℕ) ≤ M₀)
    (hlist : ∀ m' : ℕ+, (m' : ℕ) ≤ M₀ →
      (∃ i, coarse i = m') ∨ (m' : ℤ) * ω.period + ω.width ≤ c.top)
    {D : Diagram} (hD : IsConnectedSkew D) (hspanD : span D ≤ M₀)
    {n : ℕ} (P : Profile n) (hpos : 0 < originalSelectedCount (hD := hY) P)
    (hP : P.schur = cellSchur (ω.compose D) (hω.connected_compose hD).1)
    (htop : (c.top : ℕ) < (P.topVar : ℕ))
    (hmax : ∀ C ∈ edgeComponents (diagramInterior P.cells), span C ≤ (c.top : ℕ)) :
    ∀ i : Fin (originalSelectedCount (hD := hY) P + 1),
      numeratorMonicResponse c (repeatedResponseNumerator c P hpos i) ∈
        coarseField c ω hω M₀ := by
  have hP0 : c.residueMap P.schur ≠ 0 := by
    have hs : (c.top : ℕ) < span P.cells := by rw [P.span_cells_eq_topVar]; exact htop
    have := parent_residue_ne_zero c P.isConnectedSkew_cells hs
    rwa [cellSchur_cells] at this
  exact repeated_responses_mem_coarse_of_maximal c hω hp pivot coarse hpivot hpiv hphase hM hlist P
    hpos hmax hP0 (parent_mem_coarse_of_composite c hω hp hD hspanD P hP)

end SkewRestorationBash
