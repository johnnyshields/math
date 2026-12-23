/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FreeActionTermKappa.lean (full module, restored from the slim version for the cell admission closure)
import SkewRestorationClock.Compensation.Comp2NormalLift
import SkewRestorationClock.Grid.FieldCondition
import SkewRestorationClock.Grid.TrialCoarseLow
import SkewRestorationClock.Grid.FreeActionEndData
import SkewRestorationClock.Strip.WordsStripBelow
import SkewRestorationClock.Strip.WordsWindows
import SkewRestorationClock.Cell.CopyRowDet
import SkewRestorationClock.Grid.LocalInverse
import SkewRestorationClock.Windows.BordersWinSchur
import SkewRestorationClock.Windows.BordersWinFirstChild

/-!
# The terminal child of `lem:free-action`: the monic is small at the prime

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, proof): "an incident child has strip derivative by `eq:strip`, even at its
terminal by the vanishing correction and fixed monic."

For a prime `f = c h_S + r` with `c`, `r` free of `h_S`:

* `LetterFree.floc_inv`: a nonzero quotient of polynomials free of `h_S` is a unit at `f`;
* `fLoc_of_derivation_zero`: a nonzero element of `Frac Λ` killed by `∂_{h_S}` is a unit at `f`
  (reduce the fraction, `not_dvd_of_der_eq`: `f^k ∣ a` for all `k` contradicts finite
  multiplicity, using `f ∤ ∂_{h_S} f`);
* `properDet_not_dvd`: the proper determinant of a profile of span at most `S` is prime to `f`;
* `valueV_top_small`: if `f` divides the Schur function of such a profile, the top coefficient
  `[z^m] (H U_P)` is small at `f`;
* `termKappa_small` (`hκ` of the terminal child): for a connected outer `A` of span `M ≥ 2` with
  `S = M p + w` and `f ∣ s_{ω ∘ A}`, the value `χ_A(c) / c_1` is small at `f`.  It uses the strip
  relation `[z^{M p + w}] (H U_{ω ∘ A}) = α χ_A(c)` with `α` a unit at `f` (`termStrip_alpha`), the
  top coefficient small, and `c_1` a unit at `f` or zero because `2 p ≤ S`;
* `not_termKappa_small_of_span_one`: for `M = 1` the value is `1`, so `hκ` fails for every `f`;
* `exists_termDataStrip_of_schur`: the `TermDataStrip` from the Schur function of the child;
* `locSeries_termChild` (`hlocY`): every coefficient of the input of a connected diagram of span at
  most `S` is regular at `f` (the entries of its proper padded inverse have the proper determinant
  as denominator).

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Windows
  SkewRestorationClock.Ribbon SkewRestorationClock.Compensation SkewRestorationClock.Strip
  SkewRestorationClock.Domino PowerSeries MvPolynomial

section Der

variable {f : Lambda}

/-- **A nonzero element prime to `f` in the multiplicity sense.**  If `f` is prime, `a ≠ 0`,
`a`, `b` are relatively prime, `D f` is not divisible by `f`, and `a D b = b D a`, then `f ∤ a`. -/
theorem not_dvd_of_der_eq (hf : Prime f) (D : Derivation ℤ Lambda Lambda) (hDf : ¬ f ∣ D f)
    {a b : Lambda} (hab : IsRelPrime a b) (ha : a ≠ 0) (hE : a * D b = b * D a) :
    ¬ f ∣ a := by
  intro hfa
  have hf0 : f ≠ 0 := hf.ne_zero
  have hfb : ¬ f ∣ b := fun hfb => hf.not_isUnit (hab hfa hfb)
  have hall : ∀ j : ℕ, f ^ (j + 1) ∣ a := by
    intro j
    induction j with
    | zero => simpa using hfa
    | succ j ih =>
      obtain ⟨q, rfl⟩ := ih
      have hq0 : f ^ (j + 1) ≠ 0 := pow_ne_zero _ hf0
      have hD : D (f ^ (j + 1) * q) = f ^ (j + 1) * D q + q * ((j + 1 : ℕ) * f ^ j * D f) := by
        rw [Derivation.leibniz, Derivation.leibniz_pow]
        simp only [smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul]
        ring
      rw [hD] at hE
      have h1 : f ^ j * (f * (q * D b - b * D q) - (j + 1 : ℕ) * (b * q * D f)) = 0 := by
        linear_combination hE
      have h2 : f * (q * D b - b * D q) = (j + 1 : ℕ) * (b * q * D f) := by
        have := (mul_eq_zero.1 h1).resolve_left (pow_ne_zero _ hf0)
        linear_combination this
      have hj : IsUnit (((j + 1 : ℕ) : Lambda)) := by
        have h : IsUnit (((j + 1 : ℕ) : ℚ)) :=
          isUnit_iff_ne_zero.2 (by exact_mod_cast Nat.succ_ne_zero j)
        simpa using h.map (MvPolynomial.C : ℚ →+* Lambda)
      have h3 : f ∣ b * q * D f := by
        have : f ∣ ((j + 1 : ℕ) : Lambda) * (b * q * D f) := ⟨_, h2.symm⟩
        exact (hj.dvd_mul_left).1 this
      have h4 : f ∣ q := by
        rcases hf.dvd_or_dvd h3 with h | h
        · rcases hf.dvd_or_dvd h with h | h
          · exact absurd h hfb
          · exact h
        · exact absurd h hDf
      obtain ⟨q', rfl⟩ := h4
      exact ⟨q', by ring⟩
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_prime_left hf ha
  exact hn (hall n)

/-- **The linear prime does not divide its derivative in the top letter.** -/
theorem not_dvd_letterDer {S : ℕ+} {c r : Lambda} (hc : c ≠ 0) (hcS : S ∉ c.vars)
    (hr : S ∉ r.vars) : ¬ c * X S + r ∣ letterDer (S : ℕ) (c * X S + r) := by
  rw [letterDer_eq_pderiv, map_add, Derivation.leibniz, pderiv_eq_zero_of_notMem_vars hcS,
    pderiv_eq_zero_of_notMem_vars hr, pderiv_X_self]
  simp only [smul_eq_mul, mul_one, add_zero, mul_zero]
  intro h
  exact hc (eq_zero_of_mem_span_of_free_gen hc hcS hr hcS (Ideal.mem_span_singleton.2 h))

/-- **A nonzero element killed by `∂_{h_S}` is a unit at `f`.**  For a prime `f` with
`f ∤ ∂_{h_S} f`, a nonzero `α ∈ Frac Λ` with `∂_{h_S} α = 0` has a denominator prime to `f`, and so
has `α⁻¹`. -/
theorem fLoc_of_derivation_zero (hf : Prime f) (S : ℕ) (hDf : ¬ f ∣ letterDer S f)
    {α : LambdaField} (hα : α ≠ 0) (hD : extendDer (letterDer S) α = 0) :
    FLoc f α ∧ FLoc f α⁻¹ := by
  have hinj := IsFractionRing.injective Lambda LambdaField
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := Lambda) α
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap Lambda LambdaField b ≠ 0 := fun h => hb0 (hinj (by rw [h, map_zero]))
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hα (by rw [← hab, map_zero, zero_div])
  have hαb : α * algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a := by
    rw [← hab, div_mul_cancel₀ _ hbK]
  obtain ⟨a', b', c', hrel, hca, hcb⟩ := UniqueFactorizationMonoid.exists_reduced_factors a ha0 b
  have hc0 : c' ≠ 0 := fun h => ha0 (by rw [← hca, h, zero_mul])
  have ha'0 : a' ≠ 0 := fun h => ha0 (by rw [← hca, h, mul_zero])
  have hb'0 : b' ≠ 0 := fun h => hb0 (by rw [← hcb, h, mul_zero])
  have hcK : algebraMap Lambda LambdaField c' ≠ 0 := fun h => hc0 (hinj (by rw [h, map_zero]))
  have hαb' : α * algebraMap Lambda LambdaField b' = algebraMap Lambda LambdaField a' := by
    have h := hαb
    rw [← hca, ← hcb, map_mul, map_mul] at h
    exact mul_left_cancel₀ hcK (by linear_combination h)
  have hDe := congrArg (extendDer (letterDer S)) hαb'
  rw [Windows.derOn_mul, hD, extendDer_algebraMap, extendDer_algebraMap] at hDe
  simp only [mul_zero, add_zero] at hDe
  have hE : a' * letterDer S b' = b' * letterDer S a' := by
    apply hinj
    simp only [map_mul]
    have : algebraMap Lambda LambdaField a' = α * algebraMap Lambda LambdaField b' := hαb'.symm
    rw [this]
    have h2 : α * algebraMap Lambda LambdaField (letterDer S b') =
        algebraMap Lambda LambdaField (letterDer S a') := hDe
    linear_combination (algebraMap Lambda LambdaField b') * h2
  have h1 : ¬ f ∣ a' := not_dvd_of_der_eq hf (letterDer S) hDf hrel ha'0 hE
  have h2 : ¬ f ∣ b' :=
    not_dvd_of_der_eq hf (letterDer S) hDf hrel.symm hb'0 hE.symm
  have hprime : (Ideal.span {f}).IsPrime := FLoc.prime_ideal hf
  refine ⟨⟨a', b', fun h => h2 (Ideal.mem_span_singleton.1 h), hαb'⟩,
    ⟨b', a', fun h => h1 (Ideal.mem_span_singleton.1 h), ?_⟩⟩
  have hαK := hα
  field_simp
  linear_combination -hαb'

end Der

section Units

variable {S : ℕ+} {c r f : Lambda}

/-- **The inverse of a nonzero quotient free of `h_S` is regular at `f = c h_S + r`.** -/
theorem LetterFree.floc_inv (hfe : f = c * X S + r) (hc : c ≠ 0)
    (hcS : S ∉ c.vars) (hrS : S ∉ r.vars) {x : LambdaField} (hx : LetterFree S x) (hx0 : x ≠ 0) :
    FLoc f x⁻¹ := by
  obtain ⟨a, b, ha, hb, hb0, e⟩ := hx
  have hinj := IsFractionRing.injective Lambda LambdaField
  have ha0 : a ≠ 0 := by
    rintro rfl
    have : x * algebraMap Lambda LambdaField b = 0 := by rw [e, map_zero]
    rcases mul_eq_zero.1 this with h | h
    · exact hx0 h
    · exact hb0 (hinj (by rw [h, map_zero]))
  refine ⟨b, a, fun hmem => ha0 ?_, ?_⟩
  · rw [hfe] at hmem
    exact eq_zero_of_mem_span_of_free_gen hc hcS hrS ha hmem
  · have haK : algebraMap Lambda LambdaField a ≠ 0 := fun h => ha0 (hinj (by rw [h, map_zero]))
    rw [← e]
    field_simp

end Units

section Phases

/-- **The first phase of a legal mark is unique.** -/
theorem hasPhases_fst_unique {ω : MarkedInner} {s t s' t' : ℤ} (h : ω.HasPhases s t)
    (h' : ω.HasPhases s' t') : s = s' := by
  rcases h with ⟨hW, rfl, rfl⟩ | ⟨hW, hp⟩ <;> rcases h' with ⟨hW', rfl, rfl⟩ | ⟨hW', hp'⟩
  · rfl
  · exact absurd hW hW'.ne_empty
  · exact absurd hW' hW.ne_empty
  · obtain ⟨hs1, hs2, -, -, hl, -⟩ := hp
    obtain ⟨hs1', hs2', -, -, hl', -⟩ := hp'
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (hl s (by omega) (by omega)).2 le_rfl
      exact absurd ((hl' s (by omega) (by omega)).1 this) (by omega)
    · have := (hl' s' (by omega) (by omega)).2 le_rfl
      exact absurd ((hl s' (by omega) (by omega)).1 this) (by omega)

end Phases

section Top

variable {f : Lambda}

/-- **The proper determinant of a profile uses only the letters below its span.** -/
theorem properDet_mem_supported_span {n : ℕ} (P : Profile n) :
    (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ∈
      supported ℚ {k : ℕ+ | (k : ℕ) < Prof.span P} := by
  classical
  set Sub := supported ℚ {k : ℕ+ | (k : ℕ) < Prof.span P} with hSub
  have hent : ∀ i j, jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) i j ∈ Sub := by
    intro i j
    simp only [jtMatrix, Matrix.of_apply, Function.comp]
    refine Cell.hh_mem_supported ?_
    have h1 := P.xi_strictAnti (show (0 : Fin (n + 1)) < i.succ from Fin.succ_pos i)
    have h2 := P.zeta_nonneg j.castSucc
    have h3 := P.xi_pos 0
    unfold Prof.span
    omega
  let g : Sub →+* Lambda := (Sub.val : Sub →ₐ[ℚ] Lambda).toRingHom
  have hmap : jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc) =
      g.mapMatrix (Matrix.of fun i j => (⟨_, hent i j⟩ : Sub)) := by
    ext i j; rfl
  rw [hmap, ← RingHom.map_det]
  exact SetLike.coe_mem _

/-- **A profile of span at most `S` has a proper determinant prime to `f = c h_S + r`.**  The
determinant is nonzero and lies in the letters below the span. -/
theorem properDet_not_dvd {n : ℕ} (P : Profile n) {c r : Lambda} {S : ℕ+} (hfe : f = c * X S + r)
    (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars) (hspan : Prof.span P ≤ (S : ℕ)) :
    ¬ f ∣ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det := by
  have hD0 : (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det ≠ 0 :=
    det_jtMatrix_ne_zero (P.xi_strictAnti.comp_strictMono (Fin.strictMono_succ))
      (P.zeta_strictAnti.comp_strictMono (Fin.strictMono_castSucc))
      (fun i => P.zeta_le_xi_succ i)
  have hDS : S ∉ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det.vars := fun hv => by
    have := (mem_supported.1 (properDet_mem_supported_span P)) (by simpa using hv)
    simp only [Set.mem_ofPred_eq] at this
    omega
  intro hdvd
  rw [hfe] at hdvd
  exact hD0 (eq_zero_of_mem_span_of_free_gen hc hcS hr hDS (Ideal.mem_span_singleton.2 hdvd))

/-- **The top coefficient of the signal of a profile is small at a prime dividing its Schur
function.**  For `f = c h_S + r` with `c`, `r` free of `h_S`, a profile `P` of span at most `S` and
`f ∣ s_P`, the top coefficient `χ_P = [z^m] (H U_P)` lies in `f Λ_{(f)}`: `s_P = ± det(proper) χ_P`
with the proper determinant nonzero in the letters below `S` (`Prof.det_full_eq`). -/
theorem valueV_top_small {n : ℕ} (P : Profile n) {c r : Lambda} {S : ℕ+}
    (hfe : f = c * X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hspan : Prof.span P ≤ (S : ℕ)) (hS : f ∣ P.schur) :
    FSmall f (coeff (Prof.span P)
      (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) := by
  have h := Prof.det_full_eq P
  have hnd := properDet_not_dvd P hfe hc hcS hr hspan
  refine ⟨(-1) ^ n * P.schur, (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det, ?_,
    fun hmem => hnd (Ideal.mem_span_singleton.1 hmem), ?_⟩
  · exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton.2 hS)
  · have hsq : ((-1 : LambdaField) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; simp
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [h]
    linear_combination (-(algebraMap Lambda LambdaField
      (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det *
      coeff (Prof.span P) (valueV (Prof.span P) (Prof.properPaddedInverse P) jtSeries))) * hsq

/-- **Every coefficient of the input of a profile is regular at `f` when the proper determinant is
prime to `f`.**  The entries of the proper padded inverse are cofactors over the determinant
(`entries_floc_of_padded`); the input has degree at most the span. -/
theorem locSeries_unitU_proper {n : ℕ} (P : Profile n) (hf : Prime f)
    (hne : ¬ f ∣ (jtMatrix (P.xi ∘ Fin.succ) (P.zeta ∘ Fin.castSucc)).det) (d : ℕ) :
    FLoc f (coeff d (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)) := by
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hent := entries_floc_of_padded hf hL (by
    rw [valSet_image_row, valSet_image_col, bd_profile_proper]
    exact fun h => hne (Ideal.mem_span_singleton.1 h))
  by_cases hd : d ≤ Prof.span P
  · exact locSeries_unitU_of_entries hf hent d hd
  · unfold unitU
    rw [map_sub, coeff_ofVec_of_not_lt _ (by omega), PowerSeries.coeff_one,
      ite_eq_right_iff.2 (fun h => by omega), sub_zero]
    exact FLoc.zero hf

/-- **`hlocY` for the terminal child: the input of a connected diagram of span at most `S` is
regular at `f` in every degree.** -/
theorem locSeries_diagU_of_span_le {c r : Lambda} {S : ℕ+} {B : Diagram} (hf : Prime f)
    (hfe : f = c * X S + r) (hc : c ≠ 0) (hcS : S ∉ c.vars) (hr : S ∉ r.vars)
    (hB : IsConnectedSkew B) (hspan : span B ≤ (S : ℕ)) (m : ℕ) :
    LocSeries f m (diagU B) := fun d _ =>
  locSeries_unitU_proper (cellProfile B).2 hf
    (properDet_not_dvd (cellProfile B).2 hfe hc hcS hr (by rw [span_cellProfile hB]; exact hspan)) d

end Top

section Kappa

open SkewRestorationClock.Words SkewRestorationClock.Strip SkewRestorationClock.Domino
  SkewRestorationClock.Operators

/-- **The monic relation of `lem:strip` for the coarse series of the row strip.**  For a legal mark
with phase `s`, a connected outer `A` and the coarse series `c` and padded inverse `Lc` of the row
strip `ω ∘ R` (`R` any row outer of span `N > span A`), the top coefficient
`[z^{M p + w}] (H U_{ω ∘ A})` equals `α χ_A(c)` with `α ≠ 0` killed by every derivation killing
`h_1, …, h_w`. -/
theorem termStrip_alpha {p : ℕ} {ω : MarkedInner} (hω : ω.IsLegal) (hp : ω.period = p)
    (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A)
    {R : Diagram} {N : ℕ} (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N)
    (c : LambdaField⟦X⟧)
    (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField)
    (hHc : ∀ i, coeff i c =
      coeff (i * p + s) (diagSignal (ω.compose R)
        (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) :
    ∃ α : LambdaField, α ≠ 0 ∧
      (∀ D : DerOn LambdaField, (∀ i ≤ ω.width, D (coeff i jtSeries) = 0) → D α = 0) ∧
      coeff (span A * p + ω.width) (jtSeries * diagU (ω.compose A)) =
        α * coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) := by
  obtain ⟨l, l', c₀', h0, h0', -, -, ⟨α, hα0, hαD, hαeq⟩, -, -, ⟨Lc₀, hLc₀, hl⟩,
    ⟨s₀, t₀, hph₀, -, hHc₀⟩⟩ :=
    lem_strip (M := span A) (N := N) hω hp hf2 hA hR rfl hspR hMN hRrow
  have hss : s = s₀ := by
    have := hasPhases_fst_unique hph hph₀
    exact_mod_cast this
  subst hss
  obtain rfl : c = c₀' := PowerSeries.ext fun i => by rw [hHc₀ i, hHc i]
  have hLeq : Lc = Lc₀ := hLc.unique hLc₀
  subst hLeq
  subst hl
  exact ⟨α, hα0, hαD, hαeq⟩

/-- **`hκ`: the terminal monic is small at the prime.**  Let `f = c h_S + r` be a prime with `c`,
`r` free of `h_S`, `ω` a legal mark of period `p ≥ 2` with phase `s`, and `A` a connected outer of
span `M ≥ 2` with `S = M p + w`, whose composite `ω ∘ A` has Schur function divisible by `f` (the
selected whole).  Then for the coarse series `c` of the row strip `ω ∘ R` (`R` any row outer of
span `N > M`), and the padded inverse `Lc` of the coarse board of `A`, the value `χ_A(c) / c_1` of
`lem:strip` lies in `f Λ_{(f)}`.

Proof.  `[z^{M p + w}] (H U_{ω ∘ A}) = α χ_A(c)` with `α` killed by `∂_{h_S}` (`lem:strip`), hence a
unit at `f` (`fLoc_of_derivation_zero`); the left side is `± s_{ω ∘ A} / det(proper)` with the
proper determinant in the letters below `S` (`valueV_top_small`); `c_1 = σ_{p+s} / σ_s` is a
quotient of polynomials free of `h_S` because `2 p ≤ S` (`diagSignal_lowCoeffs_row`), so it is a
unit at `f` or zero. -/
theorem termKappa_small {p : ℕ} {fpr c₀ r₀ : Lambda} {S : ℕ+} {ω : MarkedInner} (hω : ω.IsLegal)
    (hp : ω.period = p) (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t) {A : Diagram}
    (hA : IsConnectedSkew A)
    {R : Diagram} {N : ℕ} (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N)
    (hf : Prime fpr) (hfe : fpr = c₀ * X S + r₀) (hc : c₀ ≠ 0)
    (hcS : S ∉ c₀.vars) (hr : S ∉ r₀.vars) (hSspan : (S : ℕ) = span A * p + ω.width)
    (hM2 : 2 ≤ span A) (hschur : fpr ∣ (cellProfile (ω.compose A)).2.schur)
    (c : LambdaField⟦X⟧)
    (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField)
    (hHc : ∀ i, coeff i c =
      coeff (i * p + s) (diagSignal (ω.compose R)
        (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) :
    FSmall fpr (algebraMap Lambda LambdaField 1 *
      (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c)) := by
  have hw := width_lt_of_legal hω hp
  obtain ⟨α, hα0, hαD, hαeq⟩ := termStrip_alpha hω hp hf2 hph hA hR hspR hRrow hMN c Lc hHc hLc
  -- the top coefficient is small
  have hspanP : Prof.span (cellProfile (ω.compose A)).2 = span A * p + ω.width :=
    strip_span hω hp hA
  have hV : FSmall fpr (coeff (span A * p + ω.width) (jtSeries * diagU (ω.compose A))) := by
    have h := valueV_top_small (cellProfile (ω.compose A)).2 hfe hc hcS hr
      (by rw [hspanP, hSspan]) hschur
    have e : coeff (Prof.span (cellProfile (ω.compose A)).2)
        (valueV (Prof.span (cellProfile (ω.compose A)).2)
          (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) jtSeries) =
        coeff (span A * p + ω.width) (jtSeries * diagU (ω.compose A)) := by
      rw [← hspanP]; rfl
    rwa [e] at h
  -- `α` is a unit at `f`
  have hSw : ω.width < (S : ℕ) := by
    have := Nat.mul_le_mul_right p hM2
    omega
  have hDk : ∀ i ≤ ω.width, extendDer (letterDer (S : ℕ)) (coeff i jtSeries) = 0 := by
    intro i hi
    simp only [jtSeries, coeff_mk, SkewGluing.hh_natCast]
    rw [extendDer_algebraMap, letterDer_hPos i S S.pos]
    have : i ≠ (S : ℕ) := by omega
    simp [this]
  have hDf : ¬ fpr ∣ letterDer (S : ℕ) fpr := by
    rw [hfe]; exact not_dvd_letterDer hc hcS hr
  obtain ⟨-, hαinv⟩ := fLoc_of_derivation_zero hf (S : ℕ) hDf hα0 (hαD _ hDk)
  -- `c_1` is a unit at `f` or zero
  have hS2 : 2 * p ≤ (S : ℕ) := by
    have := Nat.mul_le_mul_right p hM2
    omega
  have hs : s ≤ ω.width := by
    obtain ⟨⟨-, hs2, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph
    have : (s : ℤ) ≤ (ω.width : ℤ) := hs2
    exact_mod_cast this
  have hlow := diagSignal_lowCoeffs_row hω hp hf2 hR hspR hRrow (m := p + s) (j := 1)
    (by omega) (by omega) (by omega : (1 + 1) * p ≤ (S : ℕ)) (xPortLabel ω.case)
  have hLF : LetterFree S (coeff 1 c) := by
    rw [hHc 1, div_eq_mul_inv]
    exact LetterFree.mul (by simpa [Nat.one_mul] using hlow (p + s) le_rfl)
      (hlow s (by omega)).inv
  by_cases h1 : coeff 1 c = 0
  · rw [h1, div_zero, mul_zero]; exact FSmall.zero hf
  · have hc1 : FLoc fpr (coeff 1 c)⁻¹ := LetterFree.floc_inv hfe hc hcS hr hLF h1
    have hα' : coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) =
        α⁻¹ * coeff (span A * p + ω.width) (jtSeries * diagU (ω.compose A)) := by
      rw [hαeq]; field_simp
    have e : algebraMap Lambda LambdaField 1 *
        (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c) =
        (α⁻¹ * (coeff 1 c)⁻¹) *
          coeff (span A * p + ω.width) (jtSeries * diagU (ω.compose A)) := by
      rw [map_one, one_mul, hα', div_eq_mul_inv]; ring
    rw [e]
    exact FSmall.of_loc_mul hf (FLoc.mul hf hαinv hc1) hV

/-- **The top coefficient of the coarse product for a span-one outer is `c_1`.**  `[z^1](c l) = c_1`
because `c_0 = l_0 = 1` and `l_M = 0` (flags of the padded inverse). -/
theorem coeff_span_one_coarse {A : Diagram} (hA : IsConnectedSkew A) (hA1 : span A = 1)
    (c : LambdaField⟦X⟧) (hc0 : coeff 0 c = 1)
    (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField)
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) :
    coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) = coeff 1 c := by
  obtain ⟨hl0, hlY, -⟩ := unitU_flags (cellProfile A).2 hLc
  have hspos := Words.span_pos hA
  have hsp : Prof.span (cellProfile A).2 = span A := span_cellProfile hA
  have hlM : coeff (span A) (unitU (Prof.span (cellProfile A).2) Lc c) = 0 :=
    hlY (span A) hspos (by rw [hsp]) (by rw [← wordY_cellProfile hA]; exact wordY_span hA)
  rw [hA1] at hlM ⊢
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [hc0, hl0, hlM]

/-- **No terminal child of span one has the small monic of `lem:strip`.**  For `M = 1` the value
`χ_A(c) / c_1` is `1`: `c_1 ≠ 0` because `[z^{p + w}] (H U_{ω ∘ A}) = α c_1` is a nonzero
multiple of `s_{ω ∘ A} / det(proper)`.  Since `1` is not in `f Λ_{(f)}`, the field `hκ` of a
terminal child cannot hold at `a = t = 1`, for any `f`. -/
theorem not_termKappa_small_of_span_one {p : ℕ} {fpr : Lambda} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) (hA1 : span A = 1)
    {R : Diagram} {N : ℕ} (hR : IsConnectedSkew R) (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) (hMN : span A < N)
    (c : LambdaField⟦X⟧)
    (Lc : Matrix (Fin (Prof.span (cellProfile A).2 + 1)) (Fin (Prof.span (cellProfile A).2 + 1))
      LambdaField)
    (hHc : ∀ i, coeff i c =
      coeff (i * p + s) (diagSignal (ω.compose R)
        (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hLc : IsPaddedInverse (mulMat (Prof.span (cellProfile A).2) c) Lc
      (Finset.univ.image (Prof.properCol (cellProfile A).2))
      (Finset.univ.image (Prof.properRow (cellProfile A).2))) :
    ¬ FSmall fpr (algebraMap Lambda LambdaField 1 *
      (coeff (span A) (c * unitU (Prof.span (cellProfile A).2) Lc c) / coeff 1 c)) := by
  have hσ := sigma_port_ne_zero hω hp hph hR
  have hc0 : coeff 0 c = 1 := by
    rw [hHc 0, Nat.zero_mul, Nat.zero_add]; exact div_self hσ
  have hcl := coeff_span_one_coarse hA hA1 c hc0 Lc hLc
  have hc1 : coeff 1 c ≠ 0 := by
    intro h0
    obtain ⟨α, -, -, hαeq⟩ := termStrip_alpha hω hp hf2 hph hA hR hspR hRrow hMN c Lc hHc hLc
    rw [hcl, h0, mul_zero] at hαeq
    have hspanP : Prof.span (cellProfile (ω.compose A)).2 = span A * p + ω.width :=
      strip_span hω hp hA
    have e : coeff (Prof.span (cellProfile (ω.compose A)).2)
        (valueV (Prof.span (cellProfile (ω.compose A)).2)
          (Prof.properPaddedInverse (cellProfile (ω.compose A)).2) jtSeries) =
        coeff (span A * p + ω.width) (jtSeries * diagU (ω.compose A)) := by
      rw [← hspanP]; rfl
    have h := Prof.det_full_eq (cellProfile (ω.compose A)).2
    rw [e, hαeq, mul_zero] at h
    exact Prof.det_fullSquare_ne_zero (cellProfile (ω.compose A)).2
      (by rw [Prof.det_fullSquare, h])
  rw [hcl, div_self hc1, map_one, one_mul]
  rintro ⟨a, b, ha, hb, h⟩
  have h' : algebraMap Lambda LambdaField b = algebraMap Lambda LambdaField a := by
    simpa using h
  exact hb (by rwa [IsFractionRing.injective Lambda LambdaField h'])

/-- **The terminal child of `lem:free-action` from the Schur function of its composite.** -/
theorem exists_termDataStrip_of_schur {p a : ℕ} {fpr c₀ r₀ : Lambda} {S : ℕ+} {ω : MarkedInner}
    (hω : ω.IsLegal) (hp : ω.period = p) (hf2 : 2 ≤ p) {s t : ℕ} (hph : ω.HasPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) (ha1 : 1 ≤ a) (haM : a ≤ span A) (hf : Prime fpr)
    (hfe : fpr = c₀ * X S + r₀) (hc : c₀ ≠ 0) (hcS : S ∉ c₀.vars) (hr : S ∉ r₀.vars)
    (hSspan : (S : ℕ) = span A * p + ω.width) (hM2 : 2 ≤ span A)
    (hschur : fpr ∣ (cellProfile (ω.compose A)).2.schur) :
    ∃ T : Strip.TermDataStrip fpr p a, T.ω = ω ∧ T.A = A :=
  exists_termDataStrip hω hp hf2 hph hA ha1 haM hf
    (fun c Lc hHc hLc => termKappa_small hω hp hf2 hph hA
      (rowOuter_connected (span A + 1) (by omega)) (span_rowOuter (span A + 1) (by omega))
      (fun i hi _ => wordY_rowOuter (span A + 1) (by omega) i hi) (by omega) hf hfe hc hcS hr
      hSspan hM2 hschur c Lc hHc hLc)

/-- **The Schur function of a translate of the cells is the Schur function of the diagram.**  If
`P.cells` is a translate of `D`, then `(cellProfile D).2.schur = P.schur`. -/
theorem schur_cellProfile_of_translate {n : ℕ} (P : Profile n) {D : Diagram} {u : ℤ × ℤ}
    (h : P.cells = translate u D) : (cellProfile D).2.schur = P.schur := by
  have hD : D = translate (-u) P.cells := by
    rw [h, translate_translate, neg_add_cancel, translate_zero]
  rw [cellProfile_of_eq_translate hD]

/-- **`hschur` for an occurrence composite.**  If a profile `P` (the profile of a component) has
cells a translate of `ω ∘ D` and `f = P.schur`, then `f` divides, indeed equals, the Schur function
of `(cellProfile (ω.compose D)).2`, the input of `termKappa_small`. -/
theorem schur_dvd_of_cells_translate {n : ℕ} (P : Profile n) {ω : MarkedInner} {D : Diagram}
    {u : ℤ × ℤ} {f : Lambda} (hf : f = P.schur) (h : P.cells = translate u (ω.compose D)) :
    f ∣ (cellProfile (ω.compose D)).2.schur := by
  rw [schur_cellProfile_of_translate P h, hf]

/-- **`f` divides the Schur function of an occurrence composite.**  The component of an
occurrence `k` of `O : ProfileOcc P f s` has Schur function `± f` (`compProfile_schur_occ`); if its
cells are a translate of `ω ∘ D`, then `f` divides the Schur function of `(cellProfile (ω ∘ D)).2`,
the `hschur` input of `termKappa_small`. -/
theorem schur_dvd_occ_composite {n : ℕ} {P : Profile n} {f : Lambda} {s : ℕ}
    (O : ProfileOcc P f s) {k : ℕ} (hk : k < O.r) {ω : MarkedInner} {D : Diagram} {v : ℤ × ℤ}
    (hcells : (compProfile (O.flags.comp k hk)).cells = translate v (ω.compose D)) :
    f ∣ (cellProfile (ω.compose D)).2.schur := by
  obtain ⟨ε, hε⟩ := compProfile_schur_occ O hk
  rw [schur_cellProfile_of_translate _ hcells, hε]
  exact dvd_mul_left _ _

/-- **`hlocY` for a terminal child, in the form of the chart theorem.**  For `T : TermDataStrip`
with `M p + w ≤ S` the signal of the child is regular at `f` in every degree. -/
theorem locSeries_termChild {p a : ℕ} {fpr c₀ r₀ : Lambda} {S : ℕ+} (hf : Prime fpr)
    (hfe : fpr = c₀ * X S + r₀) (hc : c₀ ≠ 0) (hcS : S ∉ c₀.vars) (hr : S ∉ r₀.vars)
    (T : TermDataStrip fpr p a) (hS : T.M * p + T.ω.width ≤ (S : ℕ)) (m : ℕ) :
    LocSeries fpr m (childOf hf (Sum.inr T.toTermData)).U := by
  have hC := T.hω.isConnectedSkew_compose T.hA
  refine locSeries_diagU_of_span_le hf hfe hc hcS hr hC ?_ m
  rw [span_compose_nat T.hω T.hp T.hA, T.hspA]
  exact hS

end Kappa

end SkewRestorationClock.Grid
