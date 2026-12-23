-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Aligned/Conormal/LinkCap.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Aligned/Conormal/LinkCap.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Aligned/Conormal/LinkCap.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Aligned.Conormal.FlatMod
import SkewRibbonPeriod.Aligned.Conormal.ProbeCut
import SkewRibbonPeriod.Aligned.Conormal.MarkSystem
import SkewRibbonPeriod.Empty.SrcAnnihilator

/-!
# The last-band cap identity of a link numerator

Formalizes the link paragraph of `lem:conormal-caps` in `shields-2026-skew-ribbon-period.tex`
(`app:aligned`): "Apply the same last-`q` gradient to each actual link numerator above.  The proved
bound on its complete proper coefficient makes that coefficient fixed on the entire last open band.
Its conormal equation has only the raw derivative there and the last-pivot compensation; all lower
compensators vanish and all higher pivots exceed its span.  Division by its actual nonzero proper
coefficient gives `eq:whole-cap-product` modulo the selected high prime, with all occurrences and
their original normalization retained.  After taking the physically bounded caps, every coefficient
belongs to the raw low field.  The high prime has an independent fresh pivot, so reduction modulo
that prime is injective on this field.  The identity is therefore an exact truncated low identity."

* `link_band_mod`: for a polynomial `N` of span at most the pivot `x_j`, spectator-flat modulo a
  high prime `Q` at a label `s` of the last open band, `c_j ∂_{h_s} N ≡ ∂_{h_s} y_j ∂_{h_{x_j}} N`
  modulo `Q`.  This is the conormal equation: only the last pivot compensates.
* `exists_low_frac`: an element of the fraction field fixed by every `∂_{h_m}`, `m ≥ q`, is a
  fraction of two polynomials below `q`.  The reduced fraction `f/g` has `g ∣ ∂_{h_m} g`, so
  `∂_{h_m} g = 0` by degree.
* `eq_of_fixed_of_dvd`: two such fixed elements that agree modulo a high prime are equal.
* `link_cap_exact`: for a profile of top label `x_j`, flat modulo `Q`, whose proper coefficient
  `∂_{h_{x_j}} s` is fixed on the band and prime to `Q`, a fixed coefficient `[z^{x_j - s}] R L` of
  its endpoint coframe product equals any fixed `β` with `β c_j = ∂_{h_s} y_j`.
* `link_cap_mark`: for the pivot system of a legal mark, `β` is the coefficient of the row probe
  `Row_j ∘_η U`, so the link's coefficient is the native window coefficient.

Sorry-free.
-/

namespace SkewRibbonPeriod.Response

open SkewGluing MvPolynomial

/-- A generator occurring in a polynomial over `ℚ` has a nonzero partial derivative. -/
theorem pderiv_ne_zero_of_mem_vars {f : Lambda} {m : ℕ+} (hm : m ∈ f.vars) : pderiv m f ≠ 0 := by
  classical
  obtain ⟨s, hs, hsm⟩ := (mem_vars m).1 hm
  have h1 : 1 ≤ s m := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hsm)
  have hle : Finsupp.single m 1 ≤ s := by
    intro k
    by_cases hk : k = m
    · subst hk; simpa using h1
    · simp [Ne.symm hk]
  intro h
  have e := congrArg (fun p : Lambda => p.coeff (s - Finsupp.single m 1)) h
  rw [coeff_pderiv, tsub_add_cancel_of_le hle, _root_.MvPolynomial.coeff_zero] at e
  rcases mul_eq_zero.1 e with h2 | h2
  · exact (mem_support_iff.1 hs) h2
  · have h3 : (0 : ℚ) < (((s - Finsupp.single m 1 : ℕ+ →₀ ℕ) m : ℕ) : ℚ) + 1 := by positivity
    exact h3.ne' h2

/-- A polynomial with zero derivative in every generator `h_m`, `m ≥ q`, is below `q`. -/
theorem mem_supported_of_pderiv {q : ℕ} {f : Lambda}
    (hf : ∀ m : ℕ+, q ≤ (m : ℕ) → pderiv m f = 0) : f ∈ supported ℚ {k : ℕ+ | (k : ℕ) < q} := by
  rw [mem_supported]
  intro k hk
  simp only [Set.mem_ofPred_eq]
  by_contra hkq
  exact pderiv_ne_zero_of_mem_vars (Finset.mem_coe.1 hk) (hf k (by omega))

/-- **A fixed fraction is a low fraction.**  An element of the fraction field killed by every
`∂_{h_m}`, `m ≥ q`, is `a / c` for polynomials `a`, `c ≠ 0` below `q`. -/
theorem exists_low_frac {q : ℕ} {x : LamK} (hx : ∀ m : ℕ+, q ≤ (m : ℕ) → gradK m x = 0) :
    ∃ a c : Lambda, c ≠ 0 ∧ a ∈ supported ℚ {k : ℕ+ | (k : ℕ) < q} ∧
      c ∈ supported ℚ {k : ℕ+ | (k : ℕ) < q} ∧ x * iota c = iota a := by
  obtain ⟨f, g, hrel, hfg⟩ := IsFractionRing.exists_reduced_fraction Lambda x
  have hg0 : (g : Lambda) ≠ 0 := nonZeroDivisors.coe_ne_zero g
  have hspec : x * iota g = iota f := by rw [← hfg]; exact IsLocalization.mk'_spec _ _ _
  have key : ∀ m : ℕ+, q ≤ (m : ℕ) → pderiv m f = 0 ∧ pderiv m (g : Lambda) = 0 := by
    intro m hm
    have e := congrArg (gradK m) hspec
    rw [derivation_mul_of_eq_zero _ (hx m hm), PivotSystem.gradK_iota,
      PivotSystem.gradK_iota] at e
    -- `∂f · g = f · ∂g`
    have e2 : pderiv m f * g = f * pderiv m (g : Lambda) := by
      apply IsFractionRing.injective Lambda LamK
      rw [map_mul, map_mul, ← e, ← hspec]; ring
    have hdvd : (g : Lambda) ∣ f * pderiv m (g : Lambda) := ⟨pderiv m f, by rw [← e2]; ring⟩
    have hgd : (g : Lambda) ∣ pderiv m (g : Lambda) := hrel.symm.dvd_of_dvd_mul_left hdvd
    have hg' : pderiv m (g : Lambda) = 0 := by
      by_contra hne
      obtain ⟨r, hr⟩ := hgd
      have hr0 : r ≠ 0 := by rintro rfl; rw [mul_zero] at hr; exact hne hr
      have h1 := degreeOf_mul_eq (n := m) hg0 hr0
      have h2 := SkewRibbonPeriod.degreeOf_pderiv_self_le m (g : Lambda)
      rw [hr, h1] at h2
      have h3 : degreeOf m (g : Lambda) = 0 := by omega
      exact hne (pderiv_eq_zero_of_notMem_vars fun hmv =>
        (mem_vars_iff_degreeOf_ne_zero.1 hmv) h3)
    refine ⟨?_, hg'⟩
    rw [hg', mul_zero] at e2
    exact (mul_eq_zero.1 e2).resolve_right hg0
  exact ⟨f, g, hg0, mem_supported_of_pderiv fun m hm => (key m hm).1,
    mem_supported_of_pderiv fun m hm => (key m hm).2, hspec⟩

/-- **Fixed elements agreeing modulo a high prime are equal.**  If `α b₁ = a₁` and `β b₂ = a₂` with
`α`, `β` fixed by every `∂_{h_m}`, `m ≥ q`, and `Q ∣ a₁ b₂ - a₂ b₁` for a prime `Q` with a generator
`h_e`, `e ≥ q`, dividing neither `b₁` nor `b₂`, then `α = β`. -/
theorem eq_of_fixed_of_dvd {q : ℕ} {Q : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars)
    (heq : q ≤ (e : ℕ)) {α β : LamK} (hα : ∀ m : ℕ+, q ≤ (m : ℕ) → gradK m α = 0)
    (hβ : ∀ m : ℕ+, q ≤ (m : ℕ) → gradK m β = 0) {a₁ b₁ a₂ b₂ : Lambda}
    (h₁ : α * iota b₁ = iota a₁) (h₂ : β * iota b₂ = iota a₂) (hb₁ : ¬ Q ∣ b₁) (hb₂ : ¬ Q ∣ b₂)
    (h : Q ∣ a₁ * b₂ - a₂ * b₁) : α = β := by
  obtain ⟨a, c, hc0, ha, hc, hac⟩ := exists_low_frac hα
  obtain ⟨a', c', hc0', ha', hc', hac'⟩ := exists_low_frac hβ
  have e1 : a₁ * c = a * b₁ := IsFractionRing.injective Lambda LamK (by
    rw [map_mul, map_mul, ← h₁, ← hac]; ring)
  have e2 : a₂ * c' = a' * b₂ := IsFractionRing.injective Lambda LamK (by
    rw [map_mul, map_mul, ← h₂, ← hac']; ring)
  have hdiv : Q ∣ b₁ * b₂ * (a * c' - a' * c) := by
    have : b₁ * b₂ * (a * c' - a' * c) = (a₁ * b₂ - a₂ * b₁) * (c * c') := by
      linear_combination (-(b₂ * c')) * e1 + (b₁ * c) * e2
    rw [this]; exact Dvd.dvd.mul_right h _
  have hlow : Q ∣ a * c' - a' * c := by
    rcases hQ.dvd_or_dvd hdiv with h3 | h3
    · rcases hQ.dvd_or_dvd h3 with h4 | h4
      · exact absurd h4 hb₁
      · exact absurd h4 hb₂
    · exact h3
  have hcross := eq_of_cross_dvd_of_fresh (T := {k : ℕ+ | (k : ℕ) < q}) he
    (by simp only [Set.mem_ofPred_eq]; omega) ha ha' hc hc' hlow
  have hι0 : iota c ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2 hc0
  have hι0' : iota c' ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective Lambda LamK)).2 hc0'
  apply mul_right_cancel₀ (mul_ne_zero hι0 hι0')
  have e3 := congrArg iota hcross
  simp only [map_mul] at e3
  linear_combination (iota c') * hac - (iota c) * hac' + e3

namespace PivotSystem

variable {P : PivotSystem}

/-- The fresh coefficient is the derivative of the pivot polynomial in its pivot. -/
theorem pderiv_y_pivot {j : ℕ} (hj : 1 ≤ j) : pderiv (P.x j) (P.y j) = P.c j := by
  unfold y
  rw [map_add, Derivation.leibniz, pderiv_X_self,
    pderiv_eq_zero_of_lt (n := P.q) (P.c_vars j hj) (P.q_le j hj),
    pderiv_eq_zero_of_lt (n := P.x j) (P.d_vars j hj) le_rfl]
  simp

/-- On the band, the last compensating coefficient is `a_{sj} c_j = -∂_{h_s} y_j`. -/
theorem aCoef_band {s : ℕ+} (hsq : P.q ≤ (s : ℕ)) {j : ℕ} (hj : 1 ≤ j) (hsx : (s : ℕ) < P.x j)
    (hlow : ∀ i, 1 ≤ i → i < j → (P.x i : ℕ) < s) :
    P.aCoef s j * iota (P.c j) = -iota (pderiv s (P.y j)) := by
  have hc0 := iota_ne_zero (P.c_ne j hj)
  have hDc : P.Dlt s j (P.c j) = 0 := Dlt_low hsq j (P.c_vars j hj)
  have hDd : P.Dlt s j (P.d j) = iota (pderiv s (P.d j)) := by
    unfold Dlt
    rw [gradK_iota]
    refine add_eq_left.2 (Finset.sum_eq_zero fun i hi => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    rw [aCoef_eq_zero_of_lt i h1 (hlow i h1 h2), zero_mul]
  have hy : pderiv s (P.y j) = pderiv s (P.d j) := by
    unfold y
    rw [map_add, Derivation.leibniz, pderiv_X, Pi.single_apply,
      if_neg (fun h => by rw [h] at hsx; exact lt_irrefl _ hsx),
      pderiv_eq_zero_of_lt (n := P.q) (P.c_vars j hj) hsq]
    simp
  rw [aCoef_eq P hj, hDc, hDd, hy, zero_mul, zero_add]
  field_simp

/-- **The conormal equation of a link modulo a high prime.**  If `N` uses no generator above the
pivot `x_j`, and is spectator-flat modulo a prime `Q` with a high generator at a label `s ≥ q`
strictly between `x_{j-1}` and `x_j`, then `Q ∣ c_j ∂_{h_s} N - ∂_{h_s} y_j ∂_{h_{x_j}} N`. -/
theorem link_band_mod {Q : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars)
    (heq : P.q ≤ (e : ℕ)) {j J : ℕ} (hj : 1 ≤ j) (hjJ : j < J) {s : ℕ+} (hsq : P.q ≤ (s : ℕ))
    (hsx : (s : ℕ) < P.x j) (hlow : ∀ i, 1 ≤ i → i < j → (P.x i : ℕ) < s) {N : Lambda}
    (hvars : ∀ k ∈ N.vars, (k : ℕ) ≤ P.x j) (hflat : P.Dlt s J N ∈ P.primeExt Q) :
    Q ∣ P.c j * pderiv s N - pderiv s (P.y j) * pderiv (P.x j) N := by
  have hsplit : P.Dlt s J N = gradK s (iota N) + P.aCoef s j * gradK (P.x j) (iota N) := by
    unfold Dlt
    congr 1
    rw [Finset.sum_eq_single j]
    · intro i hi hne
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [aCoef_eq_zero_of_lt i h1 (hlow i h1 hlt), zero_mul]
      · rw [gradK_iota, pderiv_eq_zero_of_lt (n := (P.x j : ℕ) + 1) (fun k hk => by
            have := hvars k hk; omega) (by have := P.x_mono j i hj hgt; omega), map_zero, mul_zero]
    · intro hj'; exact absurd (Finset.mem_Ico.mpr ⟨hj, hjJ⟩) hj'
  have hcl : iota (P.c j) ∈ P.lowLoc := P.iota_mem_lowLoc _
  have hm := lowLoc_mul_primeExt hcl hflat
  have e : iota (P.c j) * P.Dlt s J N =
      iota (P.c j * pderiv s N - pderiv s (P.y j) * pderiv (P.x j) N) := by
    rw [hsplit, gradK_iota, gradK_iota]
    simp only [map_sub, map_mul]
    linear_combination (iota (pderiv (P.x j) N)) * aCoef_band hsq hj hsx hlow
  rw [e, iota_mem_primeExt hQ he heq] at hm
  exact hm

/-- **The exact last-band cap identity of a link numerator.**  Let `Pn` be a profile of top label
`x_j`, spectator-flat modulo a prime `Q` with a high generator at a label `s ≥ q` of the last open
band, whose proper coefficient `∂_{h_{x_j}} s_{Pn}` is fixed by `∂_{h_s}` and prime to `Q`.  If the
coefficient `[z^{x_j - s}] R L` of its endpoint coframe product is fixed by every high derivation,
it equals every fixed `β` with `β c_j = ∂_{h_s} y_j`. -/
theorem link_cap_exact {Q : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars)
    (heq : P.q ≤ (e : ℕ)) {j J : ℕ} (hj : 1 ≤ j) (hjJ : j < J) {s : ℕ+} (hsq : P.q ≤ (s : ℕ))
    (hsx : (s : ℕ) < P.x j) (hlow : ∀ i, 1 ≤ i → i < j → (P.x i : ℕ) < s) {n : ℕ}
    (Pn : Profile n) (htop : ((P.x j : ℕ) : ℤ) = Pn.xi 0)
    (hfix : pderiv s (pderiv (P.x j) Pn.schur) = 0) (hflat : P.Dlt s J Pn.schur ∈ P.primeExt Q)
    (hκ : ¬ Q ∣ pderiv (P.x j) Pn.schur)
    (hcap : ∀ m : ℕ+, P.q ≤ (m : ℕ) → gradK m ((srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
      srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0)).coeff (Pn.xi 0 - s).toNat) = 0)
    {β : LamK} (hβ : ∀ m : ℕ+, P.q ≤ (m : ℕ) → gradK m β = 0)
    (hβy : β * iota (P.c j) = iota (pderiv s (P.y j))) :
    (srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
      srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0)).coeff (Pn.xi 0 - s).toNat =
        β := by
  have hvars : ∀ k ∈ Pn.schur.vars, (k : ℕ) ≤ P.x j := by
    intro k hk
    have := (mem_supported.1 (SkewMarkedFactor.profile_schur_mem Pn)) (Finset.mem_coe.2 hk)
    simp only [Set.mem_ofPred_eq] at this
    omega
  have hco := SkewRibbonPeriod.coframe_coeff_of_fixed Pn (P.x j) htop s (by omega) hfix
  have hmod := link_band_mod hQ he heq hj hjJ hsq hsx hlow hvars hflat
  have hcQ : ¬ Q ∣ P.c j := not_dvd_low he heq ⟨P.c_ne j hj, by
    rw [mem_supported]; intro k hk; exact P.c_vars j hj k hk⟩
  refine eq_of_fixed_of_dvd hQ he heq hcap hβ hco hβy hκ hcQ ?_
  rw [show pderiv s Pn.schur * P.c j - pderiv s (P.y j) * pderiv (P.x j) Pn.schur =
    P.c j * pderiv s Pn.schur - pderiv s (P.y j) * pderiv (P.x j) Pn.schur by ring]
  exact hmod

end PivotSystem

end SkewRibbonPeriod.Response

namespace SkewRibbonPeriod

open SkewGluing SkewMarkedFactor MvPolynomial Response

theorem pivotSystemOfMark_x_eq {η : MarkedInner} (hη : η.IsLegal) {j : ℕ} (hj : 1 ≤ j) :
    (pivotSystemOfMark hη).x j = pv (periodPNat η hη) η.width ⟨j, hj⟩ := by
  change (if h : 1 ≤ j then pv (periodPNat η hη) η.width ⟨j, h⟩ else 1) = _
  rw [dif_pos hj]

/-- **The link cap identity for a legal mark.**  For the pivot system of a legal mark of period
`q ≥ 2` and width `u`, a profile of top label `jq + u`, `j ≥ 2`, spectator-flat modulo a high prime
at a label `s ≥ q` of its last open band, with fixed proper coefficient prime to `Q` and a fixed cap
coefficient at `z^{jq+u-s}`, has that coefficient equal to the native coefficient of the row probe
`Row_j ∘_η U`.  Legality enters through `row_probe_cap_low`. -/
theorem link_cap_mark {η : MarkedInner} (hη : η.IsLegal) (hq : 2 ≤ η.period) {j J : ℕ}
    (hj : 2 ≤ j) (hjJ : j < J) {s : ℕ+} (hsq : η.period.toNat ≤ (s : ℕ))
    (hs1 : (j - 1) * η.period.toNat + η.width < s) (hs2 : (s : ℕ) < j * η.period.toNat + η.width)
    {Q : Lambda} (hQ : Prime Q) {e : ℕ+} (he : e ∈ Q.vars) (heq : η.period.toNat ≤ (e : ℕ))
    {n : ℕ} (Pn : Profile n) (htop : ((j * η.period.toNat + η.width : ℕ) : ℤ) = Pn.xi 0)
    (hfix : pderiv s (pderiv ((pivotSystemOfMark hη).x j) Pn.schur) = 0)
    (hflat : (pivotSystemOfMark hη).Dlt s J Pn.schur ∈ (pivotSystemOfMark hη).primeExt Q)
    (hκ : ¬ Q ∣ pderiv ((pivotSystemOfMark hη).x j) Pn.schur)
    (hcap : ∀ m : ℕ+, η.period.toNat ≤ (m : ℕ) →
      gradK m ((srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
        srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0)).coeff
          (Pn.xi 0 - s).toNat) = 0) :
    let Pr := (cellProfile (η.compose (rowCells 0 (j : ℤ)))).2
    Pn.xi 0 = Pr.xi 0 ∧
    (srcR (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) *
        srcL (Pn.xi ∘ Fin.succ) (Pn.zeta ∘ Fin.castSucc) (Pn.xi 0)).coeff (Pn.xi 0 - s).toNat =
      (srcR (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) *
        srcL (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) (Pr.xi 0)).coeff (Pr.xi 0 - s).toNat := by
  intro Pr
  have hj1 : 1 ≤ j := by omega
  set K : ℕ+ := ⟨j, by omega⟩ with hKdef
  have hq0 := hη.period_pos
  have hd : ((η.period.toNat : ℕ) : ℤ) = η.period := Int.toNat_of_nonneg hq0.le
  have hKz : (0 : ℤ) < (K : ℕ) := by exact_mod_cast K.pos
  have hRow : IsConnectedSkew (rowCells 0 (j : ℤ)) := isConnectedSkew_rowCells hKz
  have hRK : (K : ℕ) = span (rowCells 0 (j : ℤ)) := by
    rw [SkewMarkedFactor.span_rowCells']; rfl
  have hGr := hη.isConnectedSkew_compose hRow
  have htopr : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) = Pr.xi 0 := by
    rw [← span_eq_xi_zero hGr, MarkedInner.span_compose hRow hη, pv_coe, periodPNat_coe, ← hRK]
    push_cast; rw [hd]
  have hSr : compositionMap η (cellSchur (rowCells 0 (j : ℤ))) =
      fullNormalizer η (rowCells 0 (j : ℤ)) * Pr.schur := by
    rw [compositionMap_cellSchur hη hRow, cellSchur_of_isConnectedSkew hGr]
  have hK1 : ((K : ℕ) - 1) * η.period.toNat + η.width < s := hs1
  have er := whole_cap_fine hη hRow K hRK (fullNormalizer_ne_zero hη _)
    (fullNormalizer_mem_supported hη _) Pr hSr htopr hsq hK1 hs2.le
  have hpvK : (((pv (periodPNat η hη) η.width K : ℕ+) : ℕ) : ℤ) =
      ((j * η.period.toNat + η.width : ℕ) : ℤ) := rfl
  have hPrN : Pr.xi 0 = Pn.xi 0 := by rw [← htopr, hpvK, htop]
  refine ⟨hPrN.symm, ?_⟩
  have hx : (pivotSystemOfMark hη).x j = pv (periodPNat η hη) η.width K :=
    pivotSystemOfMark_x_eq hη hj1
  have hy : (pivotSystemOfMark hη).y j = compositionMap η (X K) := pivotSystemOfMark_y hη j hj1
  have hc : (pivotSystemOfMark hη).c j = pderiv (pv (periodPNat η hη) η.width K)
      (compositionMap η (X K)) := by
    rw [← hx, ← hy, PivotSystem.pderiv_y_pivot hj1]
  have hxj : (((pivotSystemOfMark hη).x j : ℕ+) : ℕ) = j * η.period.toNat + η.width := by
    rw [hx]; rfl
  refine PivotSystem.link_cap_exact hQ he heq hj1 hjJ hsq ?_ ?_ Pn ?_ hfix hflat hκ hcap
    (β := (srcR (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) *
        srcL (Pr.xi ∘ Fin.succ) (Pr.zeta ∘ Fin.castSucc) (Pr.xi 0)).coeff (Pr.xi 0 - s).toNat)
    ?_ ?_
  · rw [hxj]; exact hs2
  · intro i hi1 hij
    have hxi : (((pivotSystemOfMark hη).x i : ℕ+) : ℕ) = i * η.period.toNat + η.width := by
      rw [pivotSystemOfMark_x_eq hη hi1]; rfl
    rw [hxi]
    have : i * η.period.toNat ≤ (j - 1) * η.period.toNat := Nat.mul_le_mul_right _ (by omega)
    omega
  · rw [hxj]; exact htop
  · intro m hm
    have hP : Pr.xi 0 = ((j * η.period.toNat + η.width : ℕ) : ℤ) := by rw [← htopr, hpvK]
    have h1 : (j - 1) * η.period.toNat + η.period.toNat = j * η.period.toNat := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hj1]
    have hqn : 1 ≤ η.period.toNat := by omega
    have ht' : ((Pr.xi 0 - s).toNat : ℤ) < ((η.period.toNat : ℕ) : ℤ) := by
      rw [hP]
      generalize (j - 1) * η.period.toNat = A at h1 hs1
      generalize j * η.period.toNat = B at h1 hs1 ⊢
      generalize η.period.toNat = qn at h1 hs1 hqn ⊢
      omega
    have ht : ((Pr.xi 0 - s).toNat : ℤ) < η.period := by rwa [hd] at ht'
    have hmz : η.period ≤ ((m : ℕ) : ℤ) := by rw [← hd]; exact_mod_cast hm
    have key := row_probe_cap_low hη hq (K := j) hj hmz ht
    convert key using 3
  · rw [hc, hy]; exact er

end SkewRibbonPeriod
