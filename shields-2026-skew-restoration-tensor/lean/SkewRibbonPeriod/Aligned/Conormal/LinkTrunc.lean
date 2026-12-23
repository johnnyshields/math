-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/LinkTrunc.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/LinkTrunc.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/LinkTrunc.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.LinkCap
import SkewRibbonPeriod.Aligned.Conormal.TailCoframe
import SkewRibbonPeriod.Aligned.Conormal.WindowChain

/-!
# A link numerator's cap product is the native two-cap product modulo `z^q`

Formalizes the normalized link identities of `lem:conormal-caps` in
`shields-2026-skew-ribbon-period.tex` (`app:aligned`):
`g_{F,+} g_{V_1,-} ≡ g_{V_i,+} g_{V_{i+1},-} ≡ g_{V_e,+} g_{F,-} ≡ g_{U,+} g_{U,-} (mod z^q)`,
in the form `window_chain` consumes, for a single numerator read as a profile.

`link_trunc`: let `Pn` be a profile of top label `jq + u`, `j ≥ 2`, with singleton cuts at
`q - 1` and at `jq + u - q`, which is spectator-flat modulo a high prime `Q` on its last open band,
with proper coefficient fixed there and prime to `Q`.  Then its endpoint coframe product `R L`
agrees with that of the row probe `Row_j ∘_η U` in every coefficient below `z^q`.  The constant
coefficient is one on both sides; the others are `link_cap_mark`, with the cap coefficient low by
`profile_cap_low`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

/-- The upper coframe of a profile has constant term one. -/
theorem srcL_coeff_zero_profile {n : ℕ} (P : Profile n) :
    (srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)).coeff 0 = 1 := by
  rw [srcL_eq_srcR_rev]
  refine srcR_coeff_zero fun j => ?_
  simp only [Function.comp_apply]
  have := P.xi_strictAnti (Fin.succ_pos (Fin.rev j))
  omega

/-- The lower coframe of a profile has constant term one. -/
theorem srcR_coeff_zero_profile {n : ℕ} (P : Profile n) :
    (srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).coeff 0 = 1 := by
  unfold srcR
  rw [Polynomial.coeff_sub, Polynomial.coeff_one_zero, Polynomial.finsetSum_coeff,
    Finset.sum_eq_zero, sub_zero]
  intro j _
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg, mul_zero]
  intro h
  have h1 := P.zeta_strictAnti (Fin.castSucc_lt_last j)
  rw [P.zeta_last] at h1
  simp only [Function.comp_apply] at h
  omega

/-- The cap product of a profile has constant term one. -/
theorem capProd_coeff_zero {n : ℕ} (P : Profile n) :
    (srcR (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) *
      srcL (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) (P.xi 0)).coeff 0 = 1 := by
  rw [Polynomial.mul_coeff_zero, srcR_coeff_zero_profile, srcL_coeff_zero_profile, mul_one]

/-- **The link identity modulo `z^q`.**  A profile of top label `jq + u`, `j ≥ 2`, with singleton
cuts at `q - 1` and `jq + u - q`, spectator-flat modulo a high prime on its last open band with a
fixed proper coefficient prime to that prime, has the cap product of the row probe `Row_j ∘_η U`
modulo `z^q`. -/
theorem link_trunc {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {j J : ℕ}
    (hj : 2 ≤ j) (hjJ : j < J) {Q : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars)
    (heq : η.period.toNat ≤ (e : ℕ)) {n : ℕ} (Pn : Profile n)
    (htop : ((j * η.period.toNat + η.width : ℕ) : ℤ) = Pn.xi 0)
    (hlo : height (Finset.univ.image Pn.xi) (Finset.univ.image Pn.zeta) (η.period - 1) = 1)
    (hup : height (Finset.univ.image Pn.xi) (Finset.univ.image Pn.zeta)
      (Pn.xi 0 - η.period) = 1)
    (hband : ∀ s : ℕ+, (j - 1) * η.period.toNat + η.width < s →
      (s : ℕ) < j * η.period.toNat + η.width →
      pderiv s (pderiv ((pivotSystemOfMark hη).x j) Pn.schur) = 0 ∧
        (pivotSystemOfMark hη).Dlt s J Pn.schur ∈ (pivotSystemOfMark hη).primeExt Q)
    (hκ : ¬ Q ∣ pderiv ((pivotSystemOfMark hη).x j) Pn.schur) :
    let Pr := (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2
    TruncEq η.period.toNat
      (srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
        srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0))
      (srcR (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) *
        srcL (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) (Pr.xi 0)) := by
  intro Pr t ht
  have hq0 := hη.period_pos
  have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hq0.le
  have hqn : 2 ≤ η.period.toNat := by omega
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · rw [capProd_coeff_zero, capProd_coeff_zero]
  have h1 : (j - 1) * η.period.toNat + η.period.toNat = j * η.period.toNat := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hjq : 2 * η.period.toNat ≤ j * η.period.toNat := Nat.mul_le_mul_right _ hj
  obtain ⟨s, hsv⟩ : ∃ s : ℕ+, (s : ℕ) = j * η.period.toNat + η.width - t :=
    ⟨⟨j * η.period.toNat + η.width - t, by omega⟩, rfl⟩
  have hs1 : (j - 1) * η.period.toNat + η.width < s := by rw [hsv]; omega
  have hs2 : (s : ℕ) < j * η.period.toNat + η.width := by rw [hsv]; omega
  have hsq : η.period.toNat ≤ (s : ℕ) := by rw [hsv]; omega
  obtain ⟨hfix, hflat⟩ := hband s hs1 hs2
  have hN : Pn.xi 0 = ((j * η.period.toNat + η.width : ℕ) : ℤ) := htop.symm
  have htN : (Pn.xi 0 - ((s : ℕ) : ℤ)).toNat = t := by rw [hN, hsv]; omega
  have hcapt : ∀ m : ℕ+, η.period.toNat ≤ (m : ℕ) →
      gradK m ((srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
        srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0)).coeff t) = 0 := by
    intro m hm
    have hc0 : (0 : ℤ) ≤ η.period - 1 := by omega
    have hc1 : η.period - 1 < Pn.xi 0 - 1 - (η.period - 1) := by
      have hlt : 2 * η.period.toNat < j * η.period.toNat + η.width + 1 := by omega
      have hlt' : ((2 * η.period.toNat : ℕ) : ℤ) < ((j * η.period.toNat + η.width : ℕ) : ℤ) + 1 :=
        by exact_mod_cast hlt
      rw [hN]; push_cast at hlt' ⊢; rw [hd] at hlt'; omega
    have hup' : height (Finset.univ.image Pn.xi) (Finset.univ.image Pn.zeta)
        (Pn.xi 0 - 1 - (η.period - 1)) = 1 := by
      rw [show Pn.xi 0 - 1 - (η.period - 1) = Pn.xi 0 - η.period by ring]; exact hup
    have hm' : η.period - 1 < ((m : ℕ) : ℤ) := by rw [← hd]; omega
    have ht' : (t : ℤ) ≤ η.period - 1 := by rw [← hd]; omega
    exact profile_cap_low Pn hc0 hc1 hlo hup' hm' ht'
  have hcap : ∀ m : ℕ+, η.period.toNat ≤ (m : ℕ) →
      gradK m ((srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
        srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0)).coeff
          (Pn.xi 0 - s).toNat) = 0 := by
    intro m hm; rw [htN]; exact hcapt m hm
  have key := link_cap_mark hη hq hj hjJ hsq hs1 hs2 hQ he heq Pn htop hfix hflat hκ hcap
  obtain ⟨hPN, hcoef⟩ := key
  generalize hPdef : (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2 = P' at hPN hcoef
  have htr : (P'.xi 0 - ((s : ℕ) : ℤ)).toNat = t := by rw [← hPN, htN]
  rw [htN, htr] at hcoef
  have hP' : Pr = P' := hPdef
  rw [hP']
  rw [hcoef]

end SkewRibbonPeriod
