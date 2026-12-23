-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/EndpointRecovery.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/EndpointRecovery.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/EndpointRecovery.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.EndpointIrreducible
import SkewRibbonRecognition.Completion.SelfInnerSplit
import SkewRibbonRecognition.Completion.LineTail

/-!
# Recovery of a diagram from its endpoint product

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Endpoint scalars and ordinary reflection"
(`app:endpoints`, `rt:endpoint-product`): "Rotation exchanges the two endpoint polynomials exactly.
Unique factorization of `L_D R_D`, with each factor normalized to have constant term one, therefore
recovers `L_D`, `R_D` up to exchange.  Their nonzero supports are `{N - xᵢ}` and `{yⱼ}`.  They
recover both full flag lists, and exchange is precisely whole rotation."

For a profile `P` with beta lists `ξ`, `ζ`:

* `PL P` is the left endpoint polynomial `∑ᵢ C_{i,m} z^{ξ₀ - ξᵢ}` and `PR P = PL P*`
  (`PR_eq`: `∑ⱼ C_{1,j} z^{ζⱼ}`), the rotation exchanging the two;
* `endpointLeft_eq`, `endpointRight_eq`, `endpointCorner_eq`: the endpoint polynomials of a
  connected diagram, as stated in `SelfInnerSplit`, are those of its profile;
* `support_PL`: the support of `PL P` is `{ξ₀ - ξᵢ}`;
* `endpointProductRecovery`: `EndpointProductRecovery`.  The equality is stated with the
  denominators `a²` cleared, so the factorization runs in `Λ[z]`; a unit of `Λ[z]` is a nonzero
  rational constant and does not change a support.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Matrix EndpointPoly

namespace EndpointRec

variable {n : ℕ}

/-- The beta lists of a profile are admissible. -/
theorem adm (P : Profile n) : Adm P.xi P.zeta where
  a_anti := P.xi_strictAnti
  b_anti := P.zeta_strictAnti
  lt i := by have := P.xi_sub_zeta i; have := P.r_pos i; omega
  conn j := by have := P.xi_succ_sub_zeta_castSucc j; omega

/-- The left endpoint polynomial of a profile. -/
noncomputable def PL (P : Profile n) : Polynomial Lambda := ψ (EndpointPoly.em P.xi P.zeta).det

/-- The right endpoint polynomial: the left one of the rotation. -/
noncomputable def PR (P : Profile n) : Polynomial Lambda := PL P.rotate

theorem PL_eq (P : Profile n) :
    PL P = ∑ i, Polynomial.C (adjugate (jtMatrix P.xi P.zeta) (Fin.last n) i) *
      Polynomial.X ^ (P.xi 0 - P.xi i).toNat := by
  rw [PL, EndpointPoly.em, ψ_det_genEM]

theorem jt_rotate (P : Profile n) :
    jtMatrix P.rotate.xi P.rotate.zeta =
      ((jtMatrix P.xi P.zeta).transpose).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  simp only [jtMatrix, of_apply, submatrix_apply, transpose_apply, Fin.revPerm_apply,
    Profile.xi_rotate, Profile.zeta_rotate]
  rw [show P.xi 0 - P.zeta i.rev - (P.xi 0 - P.xi j.rev) = P.xi j.rev - P.zeta i.rev by ring]

theorem PR_eq (P : Profile n) :
    PR P = ∑ j, Polynomial.C (adjugate (jtMatrix P.xi P.zeta) j 0) *
      Polynomial.X ^ (P.zeta j).toNat := by
  rw [PR, PL_eq, jt_rotate, adjugate_submatrix_equiv_self, ← adjugate_transpose]
  rw [← Equiv.sum_comp Fin.revPerm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [submatrix_apply, transpose_apply, Fin.revPerm_apply, Fin.rev_last, Fin.rev_rev,
    Profile.xi_rotate, Fin.rev_zero, P.zeta_last]
  congr 3; ring

/-! ### Supports -/

theorem coeff_PL (P : Profile n) (i : Fin (n + 1)) :
    (PL P).coeff (P.xi 0 - P.xi i).toNat = adjugate (jtMatrix P.xi P.zeta) (Fin.last n) i := by
  rw [PL, EndpointPoly.em]; exact coeff_ψ_det_genEM _ _ (adm P).e_injective i

theorem support_PL (P : Profile n) :
    (PL P).support = Finset.univ.image fun i => (P.xi 0 - P.xi i).toNat := by
  ext k
  rw [Polynomial.mem_support_iff, Finset.mem_image]
  constructor
  · intro hk
    by_contra hno
    push Not at hno
    apply hk
    rw [PL_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Polynomial.coeff_C_mul_X_pow, if_neg (fun h => hno i (Finset.mem_univ _) h.symm)]
  · rintro ⟨i, -, rfl⟩
    rw [coeff_PL]; exact adj_last_ne_zero (adm P) i

theorem natDegree_PL_pos (P : Profile (n + 1)) : 0 < (PL P).natDegree := by
  have h : (PL P).coeff (P.xi 0 - P.xi (Fin.last (n + 1))).toNat ≠ 0 := by
    rw [coeff_PL]; exact adj_last_ne_zero (adm P) _
  have hpos : 0 < (P.xi 0 - P.xi (Fin.last (n + 1))).toNat := by
    have := P.xi_strictAnti (show (0 : Fin (n + 2)) < Fin.last (n + 1) from Fin.last_pos)
    omega
  exact lt_of_lt_of_le hpos (Polynomial.le_natDegree_of_ne_zero h)

theorem PL_irreducible (P : Profile (n + 1)) : Irreducible (PL P) :=
  (MulEquiv.irreducible_iff ψ.toMulEquiv).mpr (em_irreducible n _ _ (adm P))

theorem PL_one (P : Profile 0) : PL P = 1 := by
  rw [PL, det_em_one, map_one]

/-! ### Associated polynomials -/

theorem support_eq_of_associated {p q : Polynomial Lambda} (h : Associated p q) :
    p.support = q.support := by
  obtain ⟨u, rfl⟩ := h
  obtain ⟨r, hr, hu⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← hu]
  ext k
  rw [Polynomial.mem_support_iff, Polynomial.mem_support_iff, Polynomial.coeff_mul_C]
  exact ⟨fun h1 h2 => h1 ((mul_eq_zero.mp h2).resolve_right hr.ne_zero),
    fun h1 h2 => h1 (by rw [h2, zero_mul])⟩

theorem not_dvd_C {p : Polynomial Lambda} (hp : 0 < p.natDegree) {c : Lambda} (hc : c ≠ 0) :
    ¬ p ∣ Polynomial.C c := by
  intro h
  have := Polynomial.natDegree_le_of_dvd h (by simpa using hc)
  rw [Polynomial.natDegree_C] at this
  omega

theorem image_toNat_eq {k k' : ℕ} {f : Fin k → ℤ} {g : Fin k' → ℤ} (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ i, 0 ≤ g i)
    (h : Finset.univ.image (fun i => (f i).toNat) = Finset.univ.image fun i => (g i).toNat) :
    Set.range f = Set.range g := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    have : (f i).toNat ∈ Finset.univ.image fun i => (g i).toNat :=
      h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
    exact ⟨j, by have := hf i; have := hg j; omega⟩
  · rintro ⟨i, rfl⟩
    have : (g i).toNat ∈ Finset.univ.image fun i => (f i).toNat :=
      h.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp this
    exact ⟨j, by have := hf j; have := hg i; omega⟩

theorem PR_rotate_eq (P : Profile n) : PR P.rotate = PL P := by
  rw [PR, Profile.rotate_rotate]

theorem support_PR (P : Profile n) :
    (PR P).support = Finset.univ.image fun i : Fin (n + 1) => (P.zeta i.rev).toNat := by
  rw [PR, support_PL]
  congr 1
  funext i
  rw [Profile.xi_rotate, Profile.xi_rotate, Fin.rev_zero, P.zeta_last]
  congr 1; ring

theorem PR_irreducible (P : Profile (n + 1)) : Irreducible (PR P) := PL_irreducible _

theorem natDegree_PR_pos (P : Profile (n + 1)) : 0 < (PR P).natDegree := natDegree_PL_pos _

/-! ### Two supports determine the profile -/

theorem card_support_PL (P : Profile n) : (PL P).support.card = n + 1 := by
  rw [support_PL, Finset.card_image_of_injective _ (adm P).e_injective, Finset.card_univ,
    Fintype.card_fin]

theorem anyProfile_eq_of_supports {n' : ℕ} (P : Profile n) (P' : Profile n')
    (h0 : P.xi 0 = P'.xi 0) (hL : (PL P).support = (PL P').support)
    (hR : (PR P).support = (PR P').support) :
    (⟨n, P⟩ : AnyProfile) = ⟨n', P'⟩ := by
  have hn : n = n' := by
    have := congrArg Finset.card hL
    rw [card_support_PL, card_support_PL] at this
    omega
  subst hn
  rw [support_PL, support_PL] at hL
  rw [support_PR, support_PR] at hR
  have hx : P.xi = P'.xi := by
    have hr := image_toNat_eq (f := fun i => P.xi 0 - P.xi i) (g := fun i => P'.xi 0 - P'.xi i)
      (fun i => by have := P.xi_strictAnti.antitone (Fin.zero_le i); omega)
      (fun i => by have := P'.xi_strictAnti.antitone (Fin.zero_le i); omega) hL
    apply SkewCoframeRigidity.Coframe.strictAnti_eq_of_range_eq P.xi_strictAnti P'.xi_strictAnti
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : P.xi 0 - P.xi i ∈ Set.range fun i => P'.xi 0 - P'.xi i := hr ▸ ⟨i, rfl⟩
      exact ⟨j, by simp only at hj; omega⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : P'.xi 0 - P'.xi i ∈ Set.range fun i => P.xi 0 - P.xi i := hr.symm ▸ ⟨i, rfl⟩
      exact ⟨j, by simp only at hj; omega⟩
  have hz : P.zeta = P'.zeta := by
    have hr := image_toNat_eq (f := fun i : Fin (n + 1) => P.zeta i.rev)
      (g := fun i : Fin (n + 1) => P'.zeta i.rev)
      (fun i => P.zeta_nonneg _) (fun i => P'.zeta_nonneg _) hR
    apply SkewCoframeRigidity.Coframe.strictAnti_eq_of_range_eq P.zeta_strictAnti
      P'.zeta_strictAnti
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : P.zeta i.rev.rev ∈ Set.range fun i : Fin (n + 1) => P'.zeta i.rev :=
        hr ▸ ⟨i.rev, rfl⟩
      exact ⟨j.rev, by simpa [Fin.rev_rev] using hj⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ : P'.zeta i.rev.rev ∈ Set.range fun i : Fin (n + 1) => P.zeta i.rev :=
        hr.symm ▸ ⟨i.rev, rfl⟩
      exact ⟨j.rev, by simpa [Fin.rev_rev] using hj⟩
  have : P = P' := by
    ext i
    · have h1 := P.xi_sub_zeta i; have h2 := P'.xi_sub_zeta i
      rw [hx, hz] at h1; omega
    · have h1 := P.xi_succ_sub_zeta_castSucc i; have h2 := P'.xi_succ_sub_zeta_castSucc i
      rw [hx, hz] at h1; omega
  rw [this]

/-! ### Unique factorization -/

theorem PL_zero (P : Profile 0) : PL P = 1 := PL_one P

theorem PR_zero (P : Profile 0) : PR P = 1 := PL_one _

/-- The factorization step: from `PL PR C(c'²) = PL' PR' C(c²)` with `c, c' ≠ 0` and at least two
rows on the left, the pair `(PL, PR)` is associated to `(PL', PR')` or to `(PR', PL')`. -/
theorem assoc_of_product {n' : ℕ} (P : Profile (n + 1)) (P' : Profile n') {c c' : Lambda}
    (hc : c ≠ 0) (hc' : c' ≠ 0)
    (hE : PL P * PR P * Polynomial.C (c' ^ 2) = PL P' * PR P' * Polynomial.C (c ^ 2)) :
    (Associated (PL P) (PL P') ∧ Associated (PR P) (PR P')) ∨
      (Associated (PL P) (PR P') ∧ Associated (PR P) (PL P')) := by
  have hpL := (PL_irreducible P).prime
  have hpR := (PR_irreducible P).prime
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero _ hc
  have hc2' : c' ^ 2 ≠ 0 := pow_ne_zero _ hc'
  have hCne : Polynomial.C (c' ^ 2) ≠ 0 := by simpa using hc2'
  have hL0 : PL P ≠ 0 := (PL_irreducible P).ne_zero
  have hdL : PL P ∣ PL P' * PR P' := by
    have : PL P ∣ PL P' * PR P' * Polynomial.C (c ^ 2) := ⟨PR P * Polynomial.C (c' ^ 2), by
      rw [← hE]; ring⟩
    exact (hpL.dvd_or_dvd this).resolve_right (not_dvd_C (natDegree_PL_pos P) hc2)
  rcases hpL.dvd_or_dvd hdL with h1 | h1
  · -- `PL P ∣ PL P'`
    rcases n' with _ | n'
    · rw [PL_zero] at h1; exact absurd (isUnit_of_dvd_one h1) (PL_irreducible P).not_isUnit
    have ha := (PL_irreducible P).associated_of_dvd (PL_irreducible P') h1
    obtain ⟨u, hu⟩ := ha
    rw [← hu] at hE
    have hE' : PR P * Polynomial.C (c' ^ 2) = (u : Polynomial Lambda) * PR P' *
        Polynomial.C (c ^ 2) := by
      apply mul_left_cancel₀ hL0; linear_combination hE
    have hdR : PR P ∣ PR P' := by
      have : PR P ∣ (u : Polynomial Lambda) * PR P' * Polynomial.C (c ^ 2) :=
        ⟨_, hE'.symm⟩
      rcases hpR.dvd_or_dvd this with h2 | h2
      · rcases hpR.dvd_or_dvd h2 with h3 | h3
        · exact absurd (isUnit_of_dvd_unit h3 u.isUnit) (PR_irreducible P).not_isUnit
        · exact h3
      · exact absurd h2 (not_dvd_C (natDegree_PR_pos P) hc2)
    exact Or.inl ⟨⟨u, hu⟩, (PR_irreducible P).associated_of_dvd (PR_irreducible P') hdR⟩
  · rcases n' with _ | n'
    · rw [PR_zero] at h1; exact absurd (isUnit_of_dvd_one h1) (PL_irreducible P).not_isUnit
    have ha := (PL_irreducible P).associated_of_dvd (PR_irreducible P') h1
    obtain ⟨u, hu⟩ := ha
    rw [← hu] at hE
    have hE' : PR P * Polynomial.C (c' ^ 2) = PL P' * (u : Polynomial Lambda) *
        Polynomial.C (c ^ 2) := by
      apply mul_left_cancel₀ hL0; linear_combination hE
    have hdR : PR P ∣ PL P' := by
      have : PR P ∣ PL P' * (u : Polynomial Lambda) * Polynomial.C (c ^ 2) := ⟨_, hE'.symm⟩
      rcases hpR.dvd_or_dvd this with h2 | h2
      · rcases hpR.dvd_or_dvd h2 with h3 | h3
        · exact h3
        · exact absurd (isUnit_of_dvd_unit h3 u.isUnit) (PR_irreducible P).not_isUnit
      · exact absurd h2 (not_dvd_C (natDegree_PR_pos P) hc2)
    exact Or.inr ⟨⟨u, hu⟩, (PR_irreducible P).associated_of_dvd (PL_irreducible P') hdR⟩

/-- **Recovery on profiles.**  Equal spans and the product equality give `P' = P` or
`P' = P*`. -/
theorem profile_of_product {n' : ℕ} (P : Profile n) (P' : Profile n') {c c' : Lambda}
    (hc : c ≠ 0) (hc' : c' ≠ 0) (h0 : P.xi 0 = P'.xi 0)
    (hE : PL P * PR P * Polynomial.C (c' ^ 2) = PL P' * PR P' * Polynomial.C (c ^ 2)) :
    (⟨n', P'⟩ : AnyProfile) = ⟨n, P⟩ ∨ (⟨n', P'⟩ : AnyProfile) = ⟨n, P.rotate⟩ := by
  have hrot0 : P'.rotate.xi 0 = P'.xi 0 := by
    rw [Profile.xi_rotate, Fin.rev_zero, P'.zeta_last, sub_zero]
  rcases n with _ | n
  · rcases n' with _ | n'
    · left
      have : P' = P := by
        ext i
        · obtain rfl : i = 0 := Fin.ext (by omega)
          have h1 := P.xi_sub_zeta 0; have h2 := P'.xi_sub_zeta 0
          have hz1 : P.zeta 0 = 0 := P.zeta_last
          have hz2 : P'.zeta 0 = 0 := P'.zeta_last
          exact_mod_cast (show ((P'.r 0 : ℕ) : ℤ) = P.r 0 by omega)
        · exact i.elim0
      rw [this]
    · exfalso
      rw [PL_zero, PR_zero, one_mul, one_mul] at hE
      have hdeg := congrArg Polynomial.natDegree hE
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul (by
          exact mul_ne_zero (PL_irreducible P').ne_zero (PR_irreducible P').ne_zero)
          (by simpa using pow_ne_zero 2 hc),
        Polynomial.natDegree_C, Polynomial.natDegree_mul (PL_irreducible P').ne_zero
          (PR_irreducible P').ne_zero] at hdeg
      have := natDegree_PL_pos P'
      omega
  rcases assoc_of_product P P' hc hc' hE with ⟨hL, hR⟩ | ⟨hL, hR⟩
  · left
    exact (anyProfile_eq_of_supports P P' h0 (support_eq_of_associated hL)
      (support_eq_of_associated hR)).symm
  · right
    have e := anyProfile_eq_of_supports P P'.rotate (h0.trans hrot0.symm)
      (by rw [support_eq_of_associated hL]; rfl)
      (by rw [support_eq_of_associated hR, PR_rotate_eq])
    obtain ⟨rfl, hh⟩ := Sigma.mk.inj_iff.mp e
    cases eq_of_heq hh
    rw [Profile.rotate_rotate]

/-! ### The endpoint polynomials of a diagram -/

theorem keyedAdj_eq (P : Profile n) (i j : Fin (n + 1)) :
    Comparison.keyedAdj P (P.xi i) (P.zeta j) = adjugate (jtMatrix P.xi P.zeta) j i := by
  classical
  unfold Comparison.keyedAdj
  have hx : ∃ i', P.xi i' = P.xi i := ⟨i, rfl⟩
  have hy : ∃ j', P.zeta j' = P.zeta j := ⟨j, rfl⟩
  rw [dif_pos hx, dif_pos hy]
  have e1 : hx.choose = i := P.xi_strictAnti.injective hx.choose_spec
  have e2 : hy.choose = j := P.zeta_strictAnti.injective hy.choose_spec
  have e3 : Comparison.jtMatrix P 0 = jtMatrix P.xi P.zeta := by
    funext a b
    change hh (0 + P.xi a - P.zeta b) = hh (P.xi a - P.zeta b)
    rw [zero_add]
  rw [e1, e2, e3]

section Diagram

variable {D : Diagram} (hD : IsConnectedSkew D)
include hD

theorem span_eq : (span D : ℤ) = (cellProfile D).2.xi 0 := Comparison.span_eq_xi_zero hD

theorem endpointLeft_eq : endpointLeft D = PL (cellProfile D).2 := by
  unfold endpointLeft Comparison.diagramAdj Comparison.betaX
  rw [PL_eq, Finset.sum_image fun a _ b _ h => (cellProfile D).2.xi_strictAnti.injective h,
    span_eq hD]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← (cellProfile D).2.zeta_last, keyedAdj_eq]

theorem endpointRight_eq : endpointRight D = PR (cellProfile D).2 := by
  unfold endpointRight Comparison.diagramAdj Comparison.betaY
  rw [PR_eq, Finset.sum_image fun a _ b _ h => (cellProfile D).2.zeta_strictAnti.injective h,
    span_eq hD]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [keyedAdj_eq]

theorem endpointCorner_eq :
    endpointCorner D = adjugate (jtMatrix (cellProfile D).2.xi (cellProfile D).2.zeta)
      (Fin.last _) 0 := by
  unfold endpointCorner Comparison.diagramAdj
  rw [span_eq hD, ← (cellProfile D).2.zeta_last, keyedAdj_eq]

theorem endpointCorner_ne_zero : endpointCorner D ≠ 0 := by
  rw [endpointCorner_eq hD]; exact adj_last_ne_zero (adm _) 0

end Diagram

end EndpointRec

open EndpointRec

/-- **`rt:endpoint-product`.** -/
theorem endpointProductRecovery : EndpointProductRecovery := by
  intro D D' hD hD' hs hE
  unfold EndpointProductEq at hE
  rw [endpointLeft_eq hD, endpointRight_eq hD, endpointLeft_eq hD', endpointRight_eq hD'] at hE
  have h0 : (cellProfile D').2.xi 0 = (cellProfile D).2.xi 0 := by
    rw [← span_eq hD, ← span_eq hD', hs]
  rcases profile_of_product (cellProfile D).2 (cellProfile D').2 (endpointCorner_ne_zero hD)
    (endpointCorner_ne_zero hD') h0.symm hE with h | h
  · left
    exact translate_of_profile hD hD' rfl h
  · right
    exact translate_rotate_of_profile hD hD' rfl h

end SkewRibbonRecognition
