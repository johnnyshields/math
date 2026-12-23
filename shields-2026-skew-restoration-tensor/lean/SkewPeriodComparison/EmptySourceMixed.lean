-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/EmptySourceMixed.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/EmptySourceMixed.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/EmptySourceMixed.lean (dependency closure of the cell admission)
import SkewPeriodComparison.Arithmetic
import SkewPeriodComparison.Bell
import SkewPeriodComparison.CornerData
import SkewPeriodComparison.OoCovariance
import SkewPeriodComparison.RootedTransport
import SkewMarkedFactor.CharacterExpansion
import SkewMarkedFactor.MixedVanishing
import SkewRibbonPeriod.Empty.WeightedPeeling
import SkewRibbonPeriod.Reduction.FreshDescent.LineShape
import SkewRibbonPeriod.Reduction.NonlineExitCaseA
import GluingCore.Aligned.LowerAssemble

/-!
# Empty ordinary source and smaller mixed period

`prop:empty-source-mixed`: the prime power divides the reduced larger ordinary period.
The clock, outer-span bound, and lower landing are separated from the Hall-tail input.
-/

namespace SkewPeriodComparison.EmptySourceMixed

open Finset MvPolynomial SkewGluing SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod

/-- The sufficient Hall-tail cutoff uses the multiplier of the smaller mixed period. -/
def cutoff (b L : ℕ) : ℕ := b - b / L + 1

/-- The reversed-period clock of `prop:empty-source-mixed`. The harmonic is a positive
mixed-period multiple. It can lie below the ordinary period, so low-field invariance does not
follow from a large-shift argument. -/
theorem reversed_clock {a b d ℓ e : ℕ} (hb : 0 < b) (hba : b < a) (hd : 0 < d)
    (hcop : Nat.Coprime a b) (hℓ : ℓ.Prime) (he : 1 ≤ e) (hL : ℓ ^ e ∣ a) :
    let L := ℓ ^ e
    let s := (a / L) * (b * d)
    2 ≤ L ∧ 0 < a / L ∧ b * d ≤ s ∧ (s < a * d ↔ b < L) ∧ L * s = b * (a * d) ∧
      s / (a * d) = b / L ∧ ¬ ℓ ∣ b ∧ cutoff b L ≤ b + 1 := by
  have hL₂ : 2 ≤ ℓ ^ e := by
    have h := Nat.pow_le_pow_right hℓ.pos he
    rw [pow_one] at h
    exact hℓ.one_lt.trans_le h
  have hLpos : 0 < ℓ ^ e := by omega
  obtain ⟨c, hc⟩ := hL
  have hcpos : 0 < c := by
    by_contra! h
    have hc0 : c = 0 := by omega
    simp [hc0] at hc
    omega
  have hquot : a / ℓ ^ e = c := by rw [hc, Nat.mul_div_cancel_left _ hLpos]
  have hs : (a / ℓ ^ e) * (b * d) = c * (b * d) := by rw [hquot]
  have hmul : ℓ ^ e * ((a / ℓ ^ e) * (b * d)) = b * (a * d) := by
    rw [hs, hc]
    ring
  have hs_lt : (a / ℓ ^ e) * (b * d) < a * d ↔ b < ℓ ^ e := by
    rw [hs, hc]
    have h1 : c * (b * d) = (c * d) * b := by ring
    have h2 : ℓ ^ e * c * d = (c * d) * ℓ ^ e := by ring
    rw [h1, h2, Nat.mul_lt_mul_left (Nat.mul_pos hcpos hd)]
  have hfloor : ((a / ℓ ^ e) * (b * d)) / (a * d) = b / ℓ ^ e := by
    rw [hs, hc]
    calc
      _ = (b * (c * d)) / (ℓ ^ e * (c * d)) := by congr 1 <;> ring
      _ = _ := Nat.mul_div_mul_right _ _ (Nat.mul_pos hcpos hd)
  exact ⟨hL₂, hquot.symm ▸ hcpos,
    hs.symm ▸ Nat.le_mul_of_pos_left _ hcpos, hs_lt, hmul, hfloor,
    prime_not_dvd hℓ he ⟨c, hc⟩ hcop.symm, Nat.add_le_add_right (Nat.sub_le _ _) _⟩

/-- A positive source outer span on the reversed grid reaches the sufficient cutoff. -/
theorem cutoff_le_outer_span {b L K : ℕ} (hK : 1 ≤ K) :
    cutoff b L ≤ 1 + b * K := by
  have h := Nat.mul_le_mul_left b hK
  simp only [Nat.mul_one] at h
  exact (Nat.add_le_add_right (Nat.sub_le b (b / L)) 1).trans (by
    rw [Nat.add_comm 1 (b * K)]
    exact Nat.add_le_add_right h 1)

/-- In the empty source case the two actual span equations already determine the outer
progressions. No Hall hypothesis or strict section inventory is used. -/
theorem empty_source_outer_grid {ω η : MarkedInner} (hω : ω.IsLegalEmpty) (hη : η.IsLegal)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b d : ℕ} (hb : 0 < b) (hd : 0 < d) (hcop : Nat.Coprime a b)
    (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d) :
    ∃ K : ℕ, 0 < K ∧ span D = 1 + b * K ∧ span C = span V + a * K := by
  have hP := MarkedInner.span_compose hD hω.1
  have hC' := MarkedInner.span_compose hC hη
  have hV' := MarkedInner.span_compose hV hη
  have hF := span_eq_of_cellSchur_eq (hω.1.isConnectedSkew_compose hD)
    (hη.isConnectedSkew_compose hC) hPar
  have hE := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1.1 hinner
  have he := hω.span_eq
  have hw : (ω.width : ℤ) = 0 := hω.width_zero
  have hp' : ω.period = (a : ℤ) * d :=
    (Int.toNat_of_nonneg hω.1.period_pos.le).symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d :=
    (Int.toNat_of_nonneg hη.period_pos.le).symm.trans (by exact_mod_cast hq)
  rw [hw, add_zero] at hP
  rw [hF, hC'] at hP
  rw [hE, he] at hV'
  have hclock : ((a : ℤ) * d) * ((span D : ℤ) - 1) =
      ((b : ℤ) * d) * ((span C : ℤ) - span V) := by
    rw [← hp', ← hq']
    linear_combination -hP - hV'
  obtain ⟨k, hkD, hkC⟩ := section_grid hcop.isCoprime (by exact_mod_cast hb.ne')
    (by exact_mod_cast hd) hclock
  have hm : (2 : ℤ) ≤ (span D : ℤ) := by
    exact_mod_cast (GluingCore.two_le_span_of_two_le_card hD hD₂)
  have hk : 1 ≤ k := section_increment_pos (by exact_mod_cast hb) (hkD ▸ hm)
  have hc : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
  refine ⟨k.toNat, by omega, ?_, ?_⟩
  · exact_mod_cast (show (span D : ℤ) = 1 + (b : ℤ) * (k.toNat : ℤ) by rwa [hc])
  · exact_mod_cast (show (span C : ℤ) = (span V : ℤ) + (a : ℤ) * (k.toNat : ℤ) by rwa [hc])

/-- The two lower assertions needed to land a prescribed smaller mixed child. No rooted
existence assertion for an arbitrary class is used. -/
abbrev LowerLanding (n : ℕ) : Prop :=
  ∀ E : Diagram, GluingCore.IsConnectedSkew E → E.card < n →
    RootRestoration (GluingCore.cellSchur E) ∧
      GluingCore.RootedKeyInvariance (GluingCore.cellSchur E)

/-- A literal mixed chart of `E`, with the translated parent and its period recorded. -/
def HasMixedChartAt (E : Diagram) (q : ℕ) : Prop :=
  ∃ χ : GluingCore.Chart, χ.IsProperLegal ∧ χ.IsChartOf E ∧ χ.ω.case.IsMixed ∧
    χ.period.toNat = q

/-- Land the prescribed source-minimal mixed child in the literal inner, not merely in a
Schur-equivalent representative. The marked inner is transported by at most rotation. -/
theorem land_mixed_child {E : Diagram} {χ : GluingCore.Chart} {n : ℕ}
    (hE : GluingCore.IsConnectedSkew E) (hmin : χ.IsSourceMinimal χ.parent)
    (hm : χ.ω.case.IsMixed) (hEq : GluingCore.cellSchur χ.parent = GluingCore.cellSchur E)
    (hArea : E.card < n) (hLower : LowerLanding n) :
    ∃ ψ : GluingCore.Chart, ψ.IsProperLegal ∧ ψ.IsChartOf E ∧ ψ.ω.case.IsMixed ∧
      (ψ.ω = χ.ω ∨ ψ.ω = χ.ω.rotate) ∧ ψ.period = χ.period := by
  have hχC : GluingCore.connectedClass (GluingCore.cellSchur E) χ.parent :=
    ⟨hmin.1.2.2.2.isConnectedSkew_compose hmin.1.1, hEq⟩
  have hEC : GluingCore.connectedClass (GluingCore.cellSchur E) E := ⟨hE, rfl⟩
  have hF := (restoration_and_key_iff (GluingCore.cellSchur E)).mp (hLower E hE hArea)
  have hM := (hF χ.parent χ hχC hmin E).mp hEC
  obtain ⟨ψ, hp, hψ, hω, -, hperiod⟩ := GluingCore.exists_transfer_chart hmin.1 hM
  refine ⟨ψ, hp, hψ, ?_, hω, hperiod⟩
  rcases hω with h | h
  · exact h.symm ▸ hm
  · rw [h, GluingCore.MarkedInner.isMixed_rotate_iff]
    exact hm

/-- Every positive harmonic of a literal landed mixed chart kills its inner function. -/
theorem landed_mixed_hall_zero {E : Diagram} {q s : ℕ} (hland : HasMixedChartAt E q)
    (hs : 0 < s) (hqs : q ∣ s) : pDeriv s (cellSchur E) = 0 := by
  obtain ⟨χ, hχ, hE, hM, hq⟩ := hland
  obtain ⟨k, hk⟩ := hqs
  have hk₀ : 0 < k := by
    by_contra! hn
    have : k = 0 := by omega
    simp [this] at hk
    omega
  have hP : GluingCore.IsConnectedSkew χ.parent := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨v, hv⟩ := hE
  have hEC : IsConnectedSkew E := hv.symm ▸ GluingCore.isConnectedSkew_translate v hP
  have hEq : cellSchur E = GluingCore.cellSchur E :=
    (cellSchur_eq_corner hEC).trans (CornerGluing.cellSchur_eq_gluing E hEC.1)
  have hzero : GluingCore.Plan.pDeriv (k * χ.period.toNat)
      (GluingCore.cellSchur χ.parent) = 0 := by
    have hpos : 0 < k * χ.period.toNat := by
      rw [hq, mul_comm k q, ← hk]
      exact hs
    rcases hM with hl | hr
    · rw [GluingCore.Plan.pDeriv_cellSchur_left hP.1 hpos]
      simp [GluingCore.Plan.ribbonSumLeft, GluingCore.Chart.parent, GluingCore.Chart.period,
        GluingCore.Plan.Corner.corner_no_leftRibbons hχ.2.2.2 hl hχ.1 hk₀]
    · rw [GluingCore.Plan.pDeriv_cellSchur_right hP.1 hpos]
      simp [GluingCore.Plan.ribbonSumRight, GluingCore.Chart.parent, GluingCore.Chart.period,
        GluingCore.Plan.Corner.corner_no_rightRibbons_d hχ.2.2.2 hr hχ.1 hk₀]
  rw [hEq, hv, GluingCore.cellSchur_translate]
  change GluingCore.Plan.pDeriv s (GluingCore.cellSchur χ.parent) = 0
  rwa [hq, mul_comm k q, ← hk] at hzero

private theorem coordinate_word_coeff (l : List ℕ+) (F : Lambda) (d : powerExponent) :
    powerZ d * (coordinateWord l F).coeff d =
      powerZ (d + wordExponent l) * F.coeff (d + wordExponent l) := by
  induction l generalizing F with
  | nil => simp [coordinateWord]
  | cons k l ih =>
    rw [coordinateWord_cons, ih, coeff_coordinateDeriv, wordExponent_cons,
      ← add_assoc, powerZ_add_single]
    ring

private theorem coordinate_word_vars (l : List ℕ+) (F : Lambda) :
    (coordinateWord l F).vars ⊆ F.vars := by
  intro i hi
  obtain ⟨d, hd, hid⟩ := (mem_vars_iff_mem_support i).mp hi
  have hcoeff : F.coeff (d + wordExponent l) ≠ 0 := by
    intro h
    have he := coordinate_word_coeff l F d
    rw [h, mul_zero] at he
    exact mul_ne_zero (powerZ_nonzero d) (mem_support_iff.mp hd) he
  refine (mem_vars_iff_mem_support i).mpr ⟨_, mem_support_iff.mpr hcoeff, ?_⟩
  have hd₀ := Finsupp.mem_support_iff.mp hid
  apply Finsupp.mem_support_iff.mpr
  rw [Finsupp.add_apply]
  omega

private theorem monomial_of_full_index {j : ℕ+} {d : powerExponent}
    (hweight : Finsupp.weight degWeight d = (j : ℕ)) (hj : j ∈ d.support) :
    d = Finsupp.single j 1 := by
  let a := d - Finsupp.single j 1
  have hle : Finsupp.single j 1 ≤ d :=
    Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj))
  have ha : a + Finsupp.single j 1 = d := tsub_add_cancel_of_le hle
  have hw := congrArg (Finsupp.weight degWeight) ha
  rw [map_add, Finsupp.weight_single, one_nsmul, hweight] at hw
  have h₀ : Finsupp.weight degWeight a = 0 := by
    change Finsupp.weight degWeight a + (j : ℕ) = (j : ℕ) at hw
    omega
  have hz : a = 0 := by
    ext i
    have h := Finsupp.le_weight degWeight (by exact i.ne_zero) a
    rw [h₀] at h
    simpa using h
  rw [hz, zero_add] at ha
  exact ha.symm

private theorem kills_supported (δ : Derivation ℚ Lambda Lambda) (Φ : Lambda →ₐ[ℚ] Lambda)
    {T : Set ℕ+} (h : ∀ j ∈ T, δ (Φ (X j)) = 0)
    {F : Lambda} (hF : F ∈ supported ℚ T) : δ (Φ F) = 0 := by
  let S : Subalgebra ℚ Lambda :=
    { carrier := {F | δ (Φ F) = 0}
      mul_mem' := by
        intro f g hf hg
        change δ (Φ f) = 0 at hf
        change δ (Φ g) = 0 at hg
        change δ (Φ (f * g)) = 0
        rw [map_mul]
        exact derivation_eq_zero_mul hf hg
      add_mem' := by
        intro f g hf hg
        change δ (Φ f) = 0 at hf
        change δ (Φ g) = 0 at hg
        change δ (Φ (f + g)) = 0
        rw [map_add, map_add, hf, hg, add_zero]
      zero_mem' := by simp
      one_mem' := by simp
      algebraMap_mem' := by
        intro r
        change δ (Φ (algebraMap ℚ Lambda r)) = 0
        rw [AlgHom.commutes, Derivation.map_algebraMap] }
  have hs : supported ℚ T ≤ S := by
    rw [supported_eq_adjoin_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, hj, rfl⟩
    exact h j hj
  exact hs hF

/-- A derivation killing the images of every coordinate derivative of a homogeneous
polynomial also kills the image of each active generator. -/
theorem active_generators_fixed (δ : Derivation ℚ Lambda Lambda)
    (Φ : Lambda →ₐ[ℚ] Lambda) {F : Lambda} {n : ℕ}
    (hF : F.IsWeightedHomogeneous degWeight n)
    (hstock : ∀ l : List ℕ+, δ (Φ (coordinateWord l F)) = 0) :
    ∀ j ∈ F.vars, δ (Φ (X j)) = 0 := by
  classical
  intro j
  induction j using PNat.strongInductionOn with
  | _ j ih =>
    intro hj
    obtain ⟨d, hd, hjd⟩ := (mem_vars_iff_mem_support j).mp hj
    have hd₀ := mem_support_iff.mp hd
    let e := d - Finsupp.single j 1
    let l := positiveWord e
    let W := coordinateWord l F
    let M := Finsupp.single j (1 : ℕ)
    have he : e + M = d := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hjd)))
    have hWe : M + wordExponent l = d := by
      rw [show wordExponent l = e from wordExponent_positiveWord e, add_comm, he]
    have hcoef : W.coeff M ≠ 0 := by
      intro h
      have heq := coordinate_word_coeff l F M
      change (coordinateWord l F).coeff M = 0 at h
      rw [h, mul_zero, hWe] at heq
      exact mul_ne_zero (powerZ_nonzero d) hd₀ heq.symm
    have hsumWeight : (l.map fun k : ℕ+ => (k : ℕ)).sum + (j : ℕ) = n := by
      have hah := congrArg (Finsupp.weight degWeight) he
      have hl : Finsupp.weight degWeight e = (l.map fun k : ℕ+ => (k : ℕ)).sum :=
        (exponentWord_sum e).symm
      change Finsupp.weight degWeight (e + Finsupp.single j 1) =
        Finsupp.weight degWeight d at hah
      rw [map_add, hl, Finsupp.weight_single, one_nsmul, hF hd₀] at hah
      exact hah
    have hW : W.IsWeightedHomogeneous degWeight (j : ℕ) := by
      have h := homogeneous_coordinateWord hF l
      rwa [show n - (l.map fun k : ℕ+ => (k : ℕ)).sum = (j : ℕ) by omega] at h
    have hkill := hstock l
    change δ (Φ W) = 0 at hkill
    have heq : δ (Φ W) = ∑ c ∈ W.support, δ (Φ (monomial c (W.coeff c))) := by
      conv_lhs => rw [W.as_sum]
      simp only [map_sum]
    rw [heq, Finset.sum_eq_single M] at hkill
    · rw [← C_mul_X_eq_monomial, ← MvPolynomial.algebraMap_eq, map_mul, AlgHom.commutes]
        at hkill
      simp only [Derivation.leibniz, Derivation.map_algebraMap, smul_eq_mul, mul_zero,
        add_zero] at hkill
      have hc : algebraMap ℚ Lambda (W.coeff M) ≠ 0 := by
        rw [MvPolynomial.algebraMap_eq]
        exact C_ne_zero.mpr hcoef
      exact (mul_eq_zero.mp hkill).resolve_left hc
    · intro c hc hcM
      have hweight := hW (mem_support_iff.mp hc)
      apply kills_supported δ Φ (T := {i | i < j ∧ i ∈ F.vars})
      · intro i hi
        exact ih i hi.1 hi.2
      · apply mem_supported.mpr
        intro i hi
        have hi' : i ∈ c.support := by
          rw [vars_monomial (mem_support_iff.mp hc)] at hi
          exact hi
        have hij : i < j := by
          have hh := Finsupp.le_weight_of_ne_zero' degWeight (Finsupp.mem_support_iff.mp hi')
          rw [hweight] at hh
          refine lt_of_le_of_ne (show i ≤ j from hh) ?_
          intro h
          subst i
          exact hcM (monomial_of_full_index hweight hi')
        refine ⟨hij, coordinate_word_vars l F ((mem_vars_iff_mem_support i).mpr ⟨c, hc, hi'⟩)⟩
    · intro hn
      exact (hn (mem_support_iff.mpr hcoef)).elim

private theorem sign_killed (δ : Derivation ℚ Lambda Lambda) {ε : Lambda}
    (hε : ε = 1 ∨ ε = -1) : δ ε = 0 := by
  rcases hε with rfl | rfl <;> simp

private theorem ordinary_sign (ω : MarkedInner) : ooSigma ω = 1 ∨ ooSigma ω = -1 := by
  unfold ooSigma
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

private theorem sign_ne_zero {ε : Lambda} (hε : ε = 1 ∨ ε = -1) : ε ≠ 0 := by
  rcases hε with rfl | rfl <;> simp

/-- Actual Hall covariance gives the stock of coordinate derivatives needed for active
descent, including the sign of the supplied vertical map. -/
theorem active_power_images_fixed {ω : MarkedInner} (hω : ω.IsLegal)
    (ho : ω.IsOrdinary) {s n : ℕ} (hs : 0 < s) {Q : Lambda}
    (hQ : Q.IsWeightedHomogeneous degWeight n)
    (hχ : pDeriv s (ooChi ω) = 0)
    (hΦ : pDeriv s (compositionMap ω Q) = 0)
    (j : ℕ+) (hj : j ∈ (powerSumEquiv.symm Q).vars) :
    pDeriv s (compositionMap ω (pPoly j)) = 0 := by
  have hp : 0 < ω.period.toNat := by have := hω.period_pos; omega
  have hn : ooChi ω ≠ 0 := by
    unfold ooChi
    exact mul_ne_zero (sign_ne_zero (ordinary_sign ω)) (xi_ne_zero hω.readoutLegal ho)
  have hsigma := sign_killed (pDeriv s) (ordinary_sign ω)
  have step (k : ℕ+) (F : Lambda) (hf : pDeriv s (compositionMap ω F) = 0) :
      pDeriv s (compositionMap ω (pDeriv k F)) = 0 := by
    have hcov := oo_hall_covariance hω ho (k := k) (by exact k.pos) F
    have he := congrArg (pDeriv s) hcov
    change pDeriv s (pDeriv ((k : ℕ) * ω.period.toNat) (compositionMap ω F)) =
      pDeriv s (ooSigma ω * ooChi ω ^ (k : ℕ) * compositionMap ω (pDeriv k F)) at he
    rw [pDeriv_commute hs (Nat.mul_pos k.pos hp), hf, map_zero, Derivation.leibniz,
      derivation_eq_zero_mul hsigma (derivation_eq_zero_pow hχ _)] at he
    simp only [smul_eq_mul, mul_zero, add_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (sign_ne_zero (ordinary_sign ω)) (pow_ne_zero _ hn))
  have stock (l : List ℕ+) (F : Lambda) (hf : pDeriv s (compositionMap ω F) = 0) :
      pDeriv s (compositionMap ω (pDerivWord (l.map fun k : ℕ+ => (k : ℕ)) F)) = 0 := by
    induction l generalizing F with
    | nil => exact hf
    | cons k l ih =>
      rw [List.map_cons, KernelAux.pDerivWord_cons]
      exact ih _ (step k F hf)
  let F := powerSumEquiv.symm Q
  let Φ : Lambda →ₐ[ℚ] Lambda := (compositionMap ω).comp powerSumEquiv.toAlgHom
  have hstock (l : List ℕ+) : pDeriv s (Φ (coordinateWord l F)) = 0 := by
    change pDeriv s (compositionMap ω (powerSumEquiv (coordinateWord l F))) = 0
    rw [← pDerivWord_powerSumEquiv, show powerSumEquiv F = Q from powerSumEquiv.apply_symm_apply Q]
    exact stock l Q hΦ
  have he := active_generators_fixed (pDeriv s) Φ (homogeneous_powerSumEquiv_symm hQ)
    hstock j hj
  change pDeriv s (compositionMap ω (powerSumEquiv (X j))) = 0 at he
  rwa [powerSumEquiv_X] at he

/-- The actual span is a nonzero active mode of `s_D` in power-sum coordinates. -/
theorem outer_span_active {D : Diagram} (hD : IsConnectedSkew D) {j : ℕ+}
    (hj : (j : ℕ) = span D) : j ∈ (powerSumEquiv.symm (cellSchur D)).vars := by
  by_contra hnot
  have hz := pderiv_eq_zero_of_notMem_vars hnot
  have hδ : pDeriv j (cellSchur D) = 0 := by
    calc
      _ = pDeriv j (powerSumEquiv (powerSumEquiv.symm (cellSchur D))) := by
        rw [powerSumEquiv.apply_symm_apply]
      _ = _ := by rw [pDeriv_powerSumEquiv, hz, mul_zero, map_zero]
  have he := pDeriv_eq_pderiv (d := j) (f := cellSchur D) fun i hi => by
    rw [hj]
    exact mem_supported.mp (cellSchur_mem_smallGens hD.1) hi
  have hcorner := CornerGluing.pderiv_cellSchur_corner hD j hj
  rw [← cellSchur_eq_corner hD, ← he, hδ] at hcorner
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (CornerGluing.cellSchur_ne_zero _ _) hcorner.symm

private theorem empty_normalizers_fixed {ω : MarkedInner} (hω : ω.IsLegalEmpty)
    (ho : ω.IsOrdinary) {s : ℕ} (hs : 0 < s)
    (hE : pDeriv s (cellSchur ω.E) = 0) (D : Diagram) :
    pDeriv s (ooChi ω) = 0 ∧ pDeriv s (fullNormalizer ω D) = 0 := by
  have hp : 0 < ω.period.toNat := by have := hω.1.period_pos; omega
  have hxi : pDeriv s (xi ω) = 0 := by
    rw [xi, pDeriv_commute hs hp, hE, map_zero]
  have hχ : pDeriv s (ooChi ω) = 0 := by
    unfold ooChi
    exact derivation_eq_zero_mul (sign_killed _ (ordinary_sign ω)) hxi
  have hA : normalizerRow ω = 1 := by
    rw [normalizerRow, hω.2, cellSchur_empty]
  have hB : normalizerColumn ω = 1 := by
    rw [normalizerColumn, EsDiff.hatMarkFin_empty hω.2, cellSchur_empty]
  let ε : Lambda := (-1) ^ ω.v.1.natAbs
  have hε : pDeriv s ε = 0 := derivation_eq_zero_pow (by simp) _
  have hε₀ : ε ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hfact : ooChi ω = ε * normalizerDiagonal ω := by
    rw [ooChi_eq hω.1 ho, hA, hB, one_mul, one_mul]
  have hZ : pDeriv s (normalizerDiagonal ω) = 0 := by
    rw [hfact] at hχ
    simp only [Derivation.leibniz, hε, smul_eq_mul, mul_zero, add_zero] at hχ
    exact (mul_eq_zero.mp hχ).resolve_left hε₀
  refine ⟨hχ, ?_⟩
  unfold fullNormalizer normalizationFactor
  rw [hA, hB, one_pow, one_pow, one_mul, one_mul]
  exact derivation_eq_zero_mul (by simp)
    (derivation_eq_zero_pow hZ _)

/-- The Hall iterate at the reversed harmonic is exactly the corresponding aligned Hall
derivation, in every coefficient ring of the prime characteristic. -/
theorem reversed_hall_iterate {R : Type*} [CommRing R] {a b d ℓ e : ℕ}
    [Fact ℓ.Prime] [CharP R ℓ] (hb : 0 < b) (hba : b < a) (hd : 0 < d)
    (hcop : Nat.Coprime a b) (he : 1 ≤ e) (hL : ℓ ^ e ∣ a) :
    let s := (a / ℓ ^ e) * (b * d)
    (⇑(hallDerivationR (R := R) s))^[ℓ ^ e] = ⇑(hallDerivationR (R := R) (b * (a * d))) := by
  let s := (a / ℓ ^ e) * (b * d)
  obtain ⟨-, -, -, -, hclock, -, -, -⟩ := reversed_clock hb hba hd hcop (Fact.out : ℓ.Prime) he hL
  change (⇑(hallDerivationR (R := R) s))^[ℓ ^ e] =
    ⇑(hallDerivationR (R := R) (b * (a * d)))
  have hclk : ℓ ^ e * s = b * (a * d) := hclock
  rw [iterate_hallDerivationR ℓ s e, hclk]

/-- The series of modified row powers; the constant coefficient is the empty row. -/
noncomputable def emptyRowSeries (ω : MarkedInner) : PowerSeries Lambda :=
  PowerSeries.map (compositionMap ω).toRingHom hSeries

/-- With the empty mark, the positive coefficients are the actual row powers, with no
normalizing row factor. -/
theorem empty_row_series_coeff {ω : MarkedInner} (hω : ω.IsLegalEmpty) (j : ℕ+) :
    PowerSeries.coeff (j : ℕ) (emptyRowSeries ω) = cellSchur (rowComposite ω j) := by
  have hA : normalizerRow ω = 1 := by rw [normalizerRow, hω.2, cellSchur_empty]
  rw [emptyRowSeries, PowerSeries.coeff_map, hSeries, PowerSeries.coeff_mk, hPos_pnat]
  change compositionMap ω (X j) = _
  rw [compositionMap_X, modifiedGen, hA, one_pow, one_mul]

theorem empty_row_series_constant (ω : MarkedInner) :
    PowerSeries.coeff 0 (emptyRowSeries ω) = 1 := by
  simp [emptyRowSeries, hSeries, hPos, PowerSeries.coeff_map]

/-- The complete aligned Hall identity for the row series at its covariance scale
`χz`, including the sign of the supplied empty reading. The equality of this scale
with the determinant scale still belongs to the actual transfer presentation. -/
theorem empty_row_series_hall {ω : MarkedInner} (hω : ω.IsLegalEmpty) (ho : ω.IsOrdinary)
    {k : ℕ} (hk : 0 < k) :
    coeffDeriv (pDeriv (k * ω.period.toNat)) (emptyRowSeries ω) =
      PowerSeries.C (ooSigma ω * ooChi ω ^ k) *
        (PowerSeries.X ^ k * emptyRowSeries ω) := by
  let Φ := (compositionMap ω).toRingHom
  have hm : PowerSeries.map Φ (PowerSeries.X ^ k * hSeries) =
      PowerSeries.X ^ k * emptyRowSeries ω := by
    rw [map_mul, map_pow, PowerSeries.map_X]
    rfl
  apply PowerSeries.ext
  intro n
  have hcoeff : PowerSeries.coeff n (emptyRowSeries ω) =
      compositionMap ω (PowerSeries.coeff n hSeries) := PowerSeries.coeff_map _ _ _
  rw [coeff_coeffDeriv, hcoeff, oo_hall_covariance hω.1 ho hk, ← coeff_coeffDeriv,
    coeffDeriv_hSeries hk, PowerSeries.coeff_C_mul, ← hm, PowerSeries.coeff_map]
  rfl

/-- The remaining analytic input: the actual empty ordinary transfer presentation on the
landed mixed inner must supply the fixed coefficients of `lem:ordinary-transfer` and the
nonvanishing conclusion of `thm:hall-tail`. The condition is on the original supplied
ordinary map, in either empty reading. -/
def EmptyTransferHallTail (ω : MarkedInner) (q : ℕ) : Prop :=
  HasMixedChartAt ω.E q →
    ∀ {ℓ e s k : ℕ}, ℓ.Prime → 1 ≤ e → 0 < s → q ∣ s →
      ℓ ^ e * s = k * ω.period.toNat → ¬ ℓ ∣ k →
      ∀ j : ℕ+, k - s / ω.period.toNat + 1 ≤ (j : ℕ) →
        pDeriv s (compositionMap ω (pPoly j)) ≠ 0

/-- Conditional leakage at every prime-power cutoff in `prop:empty-source-mixed`. -/
theorem empty_source_leaks_of_hall_tail {ω : MarkedInner} {q a b d ℓ e : ℕ}
    (hland : HasMixedChartAt ω.E q) (hTail : EmptyTransferHallTail ω q)
    (hp : ω.period.toNat = a * d) (hq : q = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b)
    (hℓ : ℓ.Prime) (he : 1 ≤ e) (hL : ℓ ^ e ∣ a) (j : ℕ+)
    (hj : cutoff b (ℓ ^ e) ≤ (j : ℕ)) :
    pDeriv ((a / ℓ ^ e) * q) (compositionMap ω (pPoly j)) ≠ 0 := by
  obtain ⟨-, hdiv, -, -, hclock, hfloor, hprime, -⟩ := reversed_clock hb hba hd hcop hℓ he hL
  have hqs : q ∣ (a / ℓ ^ e) * q := dvd_mul_left _ _
  apply hTail hland hℓ he (Nat.mul_pos hdiv (by rw [hq]; exact Nat.mul_pos hb hd)) hqs
    (by rw [hp, hq]; exact hclock) hprime j
  rw [hp, hq, hfloor]
  exact hj

/-- The empty-source contradiction when the mixed chart has already landed. Mixed Hall
annihilation, active descent, and the active span mode are derived; only the transfer-tail
leakage is conditional. -/
theorem empty_source_mixed_of_landing {ω η : MarkedInner} (hω : ω.IsLegalEmpty)
    (ho : ω.IsOrdinary) (hη : η.IsLegal) (hm : η.case.IsMixed)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hland : HasMixedChartAt ω.E η.period.toNat)
    (hTail : EmptyTransferHallTail ω η.period.toNat)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  obtain ⟨K, hK, hDspan, -⟩ := empty_source_outer_grid hω hη hD hC hV hD₂ hPar hinner
    hb hd hcop hp hq
  let ℓ := a.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  have hL : ℓ ^ 1 ∣ a := by simpa only [pow_one] using Nat.minFac_dvd a
  let k := a / ℓ ^ 1
  let s := k * η.period.toNat
  have hk : 0 < k := (reversed_clock hb hba hd hcop hℓ (e := 1) le_rfl hL).2.1
  have hs : 0 < s := Nat.mul_pos hk (by rw [hq]; exact Nat.mul_pos hb hd)
  have hqS : η.period.toNat ∣ s := dvd_mul_left _ _
  have hzero := mixed_period_derivative_zero hη.readoutLegal hm hC hk
  change pDeriv s (cellSchur (η.compose C)) = 0 at hzero
  rw [← hPar] at hzero
  have hE := landed_mixed_hall_zero hland hs hqS
  obtain ⟨hχ, hN⟩ := empty_normalizers_fixed hω ho hs hE D
  have hΦ : pDeriv s (compositionMap ω (cellSchur D)) = 0 := by
    rw [compositionMap_cellSchur hω.1 hD, Derivation.leibniz, hN, hzero]
    simp
  let j : ℕ+ := ⟨span D, card_pos.mpr (hD.2.1.image content)⟩
  have hactive := outer_span_active hD (j := j) rfl
  have hfix := active_power_images_fixed hω.1 ho hs (isWeightedHomogeneous_cellSchur hD.1)
    hχ hΦ j hactive
  have hbound : cutoff b (ℓ ^ 1) ≤ (j : ℕ) := by
    change cutoff b (ℓ ^ 1) ≤ span D
    rw [hDspan]
    exact cutoff_le_outer_span hK
  exact (empty_source_leaks_of_hall_tail hland hTail hp hq hb hba hd hcop hℓ le_rfl hL
    j hbound) hfix

private theorem gluing_compose (ω : MarkedInner) (D : Diagram) :
    (toCornerMark ω).toGluing.compose D = ω.compose D :=
  ((toCornerMark ω).toGluing_compose D).trans (toCornerMark_compose ω D)

private theorem gluing_schur {E : Diagram} (hE : IsConnectedSkew E) :
    cellSchur E = GluingCore.cellSchur E :=
  (cellSchur_eq_corner hE).trans (CornerGluing.cellSchur_eq_gluing E hE.1)

/-- The width-zero larger source's literal inner inherits the prescribed actual mixed child
under the lower landing package. Only the child area is passed to the lower hypotheses. -/
theorem land_inherited_mixed_chart {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hm : η.case.IsMixed)
    (hmin : (GluingCore.Chart.mk C (toCornerMark η).toGluing).IsSourceMinimal
      ((toCornerMark η).toGluing.compose C))
    (hnl : ¬ GluingCore.LineInner (toCornerMark η).toGluing)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hVspan : 2 ≤ span V)
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hLower : LowerLanding (ω.compose D).card) :
    HasMixedChartAt ω.E η.period.toNat := by
  let χ := GluingCore.Chart.mk C (toCornerMark η).toGluing
  let ψ := GluingCore.Chart.mk V (toCornerMark η).toGluing
  have hχ : χ.IsSourceMinimal χ.parent := hmin
  have hV : IsConnectedSkew V :=
    CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  have hV₂ : 2 ≤ V.card := hVspan.trans Finset.card_image_le
  have hψ : ψ.IsSourceMinimal ψ.parent := (GluingCore.outer_minimal hχ hnl hV hV₂).1
  have hmix : ψ.ω.case.IsMixed := by
    change (toCornerMark η).toGluing.case.IsMixed
    rcases hm with h | h
    · left
      simp [toCornerMark, toCornerCase, CornerGluing.MarkedInner.toGluing,
        CornerGluing.AttachCase.toGluing, h]
    · right
      simp [toCornerMark, toCornerCase, CornerGluing.MarkedInner.toGluing,
        CornerGluing.AttachCase.toGluing, h]
  have hChild : ψ.parent = η.compose V := gluing_compose η V
  have hLarge : χ.parent = η.compose C := gluing_compose η C
  have hlt := GluingCore.Chart.IsProperLegal.child_card_descent hχ.1 (C := V) hVmem
  change ψ.parent.card < χ.parent.card at hlt
  rw [hChild, hLarge] at hlt
  have hE := hω.2.2.2.1.1
  have hVC := hη.2.2.2.isConnectedSkew_compose hV
  have hF := hω.2.2.2.isConnectedSkew_compose hω.1
  have hH := hη.2.2.2.isConnectedSkew_compose hη.1
  have hEa : ω.E.card = (η.compose V).card :=
    SkewGluing.card_eq_of_cellSchur_eq hVC hE.1 hinner.symm
  have hFa : (η.compose C).card = (ω.compose D).card :=
    SkewGluing.card_eq_of_cellSchur_eq hF hH.1 hPar.symm
  have hArea : ω.E.card < (ω.compose D).card := by
    rw [hEa, ← hFa]
    exact hlt
  have hEq : GluingCore.cellSchur ψ.parent = GluingCore.cellSchur ω.E := by
    rw [hChild]
    exact (gluing_schur hVC).symm.trans (hinner.trans (gluing_schur hE))
  obtain ⟨ζ, hζ, hζE, hmixζ, -, hperiod⟩ :=
    land_mixed_child hE hψ hmix hEq hArea hLower
  refine ⟨ζ, hζ, hζE, hmixζ, ?_⟩
  rw [hperiod]
  change (toCornerMark η).toGluing.period.toNat = η.period.toNat
  rfl

/-- The lower-package version of `prop:empty-source-mixed`, conditional only on the
empty-transfer Hall tail. Strict beta ancestry is supplied as an actual candidate component
and its inherited Schur equality. -/
theorem empty_source_mixed_of_lower {ω η : MarkedInner} {D C V : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hEmpty : ω.W = ∅) (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hmin : (GluingCore.Chart.mk C (toCornerMark η).toGluing).IsSourceMinimal
      ((toCornerMark η).toGluing.compose C))
    (hnl : ¬ GluingCore.LineInner (toCornerMark η).toGluing)
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hVmem : V ∈ CornerGluing.edgeComponents (CornerGluing.diagramInterior C))
    (hVspan : 2 ≤ span V) (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hLower : LowerLanding (ω.compose D).card)
    (hTail : EmptyTransferHallTail ω η.period.toNat)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  have hland := land_inherited_mixed_chart hω hη hm hmin hnl hPar hVmem hVspan hinner hLower
  have hV := CornerGluing.isConnectedSkew_component (CornerGluing.IsSkew.interior hη.1.1) hVmem
  exact empty_source_mixed_of_landing ⟨hω.2.2.2, hEmpty⟩ ho hη.2.2.2 hm hω.1 hη.1 hV
    hω.2.1 hPar hinner hland hTail hp hq hb hba hd hcop

/-- The strict beta comparison in the two supplied gauges. The core extraction produces the
actual inherited component; restoration and rooted keys then land it strictly below the
parent area. The only analytic hypothesis is `EmptyTransferHallTail`. -/
theorem empty_source_mixed {ω η : MarkedInner} {D C : Diagram}
    (hω : (Chart.mk D ω).IsProperLegal) (hη : (Chart.mk C η).IsProperLegal)
    (hEmpty : ω.W = ∅) (ho : ω.IsOrdinary) (hm : η.case.IsMixed)
    (hminω : (GluingCore.Chart.mk D (toCornerMark ω).toGluing).IsSourceMinimal
      ((toCornerMark ω).toGluing.compose D))
    (hminη : (GluingCore.Chart.mk C (toCornerMark η).toGluing).IsSourceMinimal
      ((toCornerMark η).toGluing.compose C))
    (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hβ : cellSchur ω.E ≠ cellSchur η.E)
    (hdis : CornerGluing.HasDiscreteInterior D)
    (ht : (CornerGluing.diagramInterior D).Nonempty)
    (hlt : η.period < ω.period) (hnd : ¬ η.period ∣ ω.period)
    (hLower : LowerLanding (ω.compose D).card)
    (hTail : EmptyTransferHallTail ω η.period.toNat) : False := by
  have hnl : ¬ GluingCore.LineInner (toCornerMark η).toGluing := by
    intro h
    exact not_mixed_of_line hη.2.2.2 hη.2.2.1 h hm
  have hωC := hω.2.2.2.isConnectedSkew_compose hω.1
  have hηC := hη.2.2.2.isConnectedSkew_compose hη.1
  have hPar' : GluingCore.cellSchur ((toCornerMark ω).toGluing.compose D) =
      GluingCore.cellSchur ((toCornerMark η).toGluing.compose C) := by
    rw [gluing_compose, gluing_compose]
    exact (gluing_schur hωC).symm.trans (hPar.trans (gluing_schur hηC))
  obtain ⟨V, hVmem, hV, he, -, hbranch⟩ :=
    GluingCore.beta_reduction hminω hminη hPar' hlt hnl hdis ht
  have hVspan : 2 ≤ span V := by
    by_contra! h1
    have hpos : 0 < span V := card_pos.mpr (hV.2.1.image content)
    have hs : GluingCore.span V = 1 := by
      change span V = 1
      omega
    have h := ((hbranch.1 hs).1)
    exact hβ ((gluing_schur hω.2.2.2.1.1).trans
      (h.trans (gluing_schur hη.2.2.2.1.1).symm))
  have hinner : cellSchur (η.compose V) = cellSchur ω.E := by
    change GluingCore.cellSchur ω.E =
      GluingCore.cellSchur ((toCornerMark η).toGluing.compose V) at he
    rw [gluing_compose] at he
    exact (gluing_schur (hη.2.2.2.isConnectedSkew_compose hV)).trans
      (he.symm.trans (gluing_schur hω.2.2.2.1.1).symm)
  have hp₀ : (ω.period.toNat : ℤ) = ω.period := Int.toNat_of_nonneg hω.2.2.2.period_pos.le
  have hq₀ : (η.period.toNat : ℤ) = η.period := Int.toNat_of_nonneg hη.2.2.2.period_pos.le
  have hqpos : 0 < η.period.toNat := by
    have h : 0 < η.period := hη.2.2.2.period_pos
    omega
  have hlt' : η.period.toNat < ω.period.toNat := by omega
  have hnd' : ¬ η.period.toNat ∣ ω.period.toNat := fun h =>
    hnd (by simpa only [hp₀, hq₀] using Int.natCast_dvd_natCast.mpr h)
  obtain ⟨a, b, d, hp, hq, hcop, hb, hba, hd⟩ := gcd_data hqpos hlt' hnd'
  exact empty_source_mixed_of_lower hω hη hEmpty ho hm hminη hnl hPar hVmem
    hVspan hinner hLower hTail hp hq (by omega) hba hd hcop

end SkewPeriodComparison.EmptySourceMixed
