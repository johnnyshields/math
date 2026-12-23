-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/HallTailCorollaries.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/HallTailCorollaries.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/HallTailCorollaries.lean (dependency closure of the cell admission)
import SkewPeriodComparison.HallTailFixedness
import Mathlib.Algebra.IsPrimePow

/-!
# Cross-type harmonic leakage

`cor:cross-type` uses different fixedness arguments in its two period
orders. A mixed source gives a harmonic larger than the ordinary period;
when the ordinary period is larger, a literal mixed chart on its inner is
used instead. `prop:prime-power-mo` extends the first clock to every prime
power divisor and optimizes the sufficient cutoff and the harmonic separately.
-/

namespace SkewPeriodComparison.HallTailCorollaries

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor SkewRibbonPeriod
open EmptySourceMixed PositiveReadoutHallTail HallTailFixedness OrdinaryTransferActions

noncomputable section

private theorem prime_power_clock {a b d ℓ e : ℕ} (hb : 0 < b) (hba : b < a) (hd : 0 < d)
    (hcop : Nat.Coprime a b) (hℓ : ℓ.Prime) (he : 0 < e) (hL : ℓ ^ e ∣ b) :
    let L := ℓ ^ e
    let s := (b / L) * (a * d)
    b * d < s ∧ L * s = a * (b * d) ∧ s / (b * d) = a / L ∧
      ¬ ℓ ∣ a ∧ cutoff a L ≤ a := by
  let L := ℓ ^ e
  let c := b / L
  have hL₀ : 0 < L := pow_pos hℓ.pos _
  have hLb : L ≤ b := Nat.le_of_dvd hb hL
  have hcb : L * c = b := Nat.mul_div_cancel' hL
  have hcp : 0 < c := Nat.div_pos hLb hL₀
  change b * d < c * (a * d) ∧ L * (c * (a * d)) = a * (b * d) ∧
    (c * (a * d)) / (b * d) = a / L ∧ ¬ ℓ ∣ a ∧ cutoff a L ≤ a
  refine ⟨harmonic_gt hd hL hL₀ hba hLb, ?_, ?_, prime_not_dvd hℓ he hL hcop,
    cutoff_le hL₀ (hLb.trans hba.le)⟩
  · rw [← hcb]
    ring
  · calc
      (c * (a * d)) / (b * d) = (a * (c * d)) / (L * (c * d)) := by
        congr 1
        · ring
        · rw [← hcb]
          ring
      _ = a / L := Nat.mul_div_mul_right _ _ (Nat.mul_pos hcp hd)

/-- `prop:prime-power-mo`: every prime power dividing the reduced ordinary
period gives the stated harmonic and sufficient cutoff, without landing. -/
theorem mixed_source_prime_power_leakage {η : MarkedInner} (hη : η.IsLegalNonempty)
    (ho : η.IsOrdinary) {a b d ℓ e : ℕ} (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b)
    [Fact ℓ.Prime] (he : 0 < e) (hL : ℓ ^ e ∣ b) (j : ℕ+)
    (hj : cutoff a (ℓ ^ e) ≤ (j : ℕ)) :
    pDeriv ((b / ℓ ^ e) * (a * d)) (compositionMap η (pPoly j)) ≠ 0 := by
  obtain ⟨hlarge, hclock, hfloor, hprime, -⟩ :=
    prime_power_clock hb hba hd hcop (Fact.out : ℓ.Prime) he hL
  apply positive_hall_tail_of_period_le hη ho (ℓ := ℓ) (e := e) (k := a) he
    (by rw [hq]; exact hlarge.le) (by rw [hq]; exact hclock) hprime j
  rwa [hq, hfloor]

/-- First direction of `cor:cross-type`: the prime harmonic fixes the entire
low field, and no mixed chart on the ordinary inner is required. -/
theorem mixed_source_prime_leakage {η : MarkedInner} (hη : η.IsLegalNonempty)
    (ho : η.IsOrdinary) {a b d ℓ : ℕ} (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b)
    [Fact ℓ.Prime] (hℓb : ℓ ∣ b) :
    cutoff a ℓ ≤ a ∧ ∀ j : ℕ+, cutoff a ℓ ≤ (j : ℕ) →
      pDeriv ((b / ℓ) * (a * d)) (compositionMap η (pPoly j)) ≠ 0 := by
  have hℓ : ℓ.Prime := Fact.out
  refine ⟨cutoff_le hℓ.pos ((Nat.le_of_dvd hb hℓb).trans hba.le), ?_⟩
  intro j hj
  simpa only [pow_one] using mixed_source_prime_power_leakage hη ho hq hb hba hd hcop
    (ℓ := ℓ) (e := 1) (by decide) (by simpa only [pow_one] using hℓb) j
    (by simpa only [pow_one] using hj)

/-- Second direction of `cor:cross-type`: any eligible prime power gives
leakage using the actual mixed chart on the larger ordinary inner. -/
theorem ordinary_source_prime_power_leakage {ω : MarkedInner} (hω : ω.IsLegalNonempty)
    (ho : ω.IsOrdinary) {q a b d ℓ e : ℕ} (hland : HasMixedChartAt ω.E q)
    (hP : ω.period.toNat = b * d) (hq : q = a * d)
    (ha : 0 < a) (hab : a < b) (hd : 0 < d) (hcop : Nat.Coprime a b)
    [Fact ℓ.Prime] (he : 0 < e) (hL : ℓ ^ e ∣ b) :
    cutoff a (ℓ ^ e) ≤ a + 1 ∧ ∀ j : ℕ+, cutoff a (ℓ ^ e) ≤ (j : ℕ) →
      pDeriv ((b / ℓ ^ e) * q) (compositionMap ω (pPoly j)) ≠ 0 := by
  obtain ⟨-, -, -, -, hclock, hfloor, hprime, hcut⟩ :=
    reversed_clock ha hab hd hcop.symm (Fact.out : ℓ.Prime) he hL
  refine ⟨hcut, ?_⟩
  intro j hj
  apply positive_hall_tail_of_landed hω ho (ℓ := ℓ) (e := e) (k := a) hland
    (dvd_mul_left _ _) he (by rw [hP, hq]; exact hclock) hprime j
  rwa [hP, hq, hfloor]

/-- The actual minimizers in `prop:prime-power-mo`. These concern the
sufficient cutoff and harmonic, not the first nonvanishing mode. -/
theorem prime_power_mo_optima {b : ℕ} (hb : 1 < b) (a p : ℕ) :
    b.minFac.Prime ∧ b.minFac ∣ b ∧
    ∃ Lmax : ℕ, IsPrimePow Lmax ∧ Lmax ∣ b ∧
      ∀ L : ℕ, IsPrimePow L → L ∣ b →
        b.minFac ≤ L ∧ L ≤ Lmax ∧ cutoff a b.minFac ≤ cutoff a L ∧
          (b / Lmax) * p ≤ (b / L) * p := by
  classical
  have hmin : b.minFac.Prime := Nat.minFac_prime (by omega)
  let S := (Finset.Icc 2 b).filter fun L => IsPrimePow L ∧ L ∣ b
  have hs (L : ℕ) (hpow : IsPrimePow L) (hdiv : L ∣ b) : L ∈ S := by
    obtain ⟨ℓ, e, hℓ, he, rfl⟩ := (isPrimePow_nat_iff L).mp hpow
    have hL₂ : 2 ≤ ℓ ^ e := hℓ.two_le.trans (by
      simpa only [pow_one] using Nat.pow_le_pow_right hℓ.pos he)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hL₂, Nat.le_of_dvd (by omega) hdiv⟩,
      (isPrimePow_nat_iff _).mpr ⟨ℓ, e, hℓ, he, rfl⟩, hdiv⟩
  have hm : IsPrimePow b.minFac := (isPrimePow_nat_iff _).mpr ⟨_, 1, hmin, by decide, pow_one _⟩
  have hne : S.Nonempty := ⟨_, hs _ hm (Nat.minFac_dvd b)⟩
  let Lmax := S.max' hne
  obtain ⟨-, hpow, hdiv⟩ := Finset.mem_filter.mp (Finset.max'_mem S hne)
  refine ⟨hmin, Nat.minFac_dvd _, Lmax, hpow, hdiv, ?_⟩
  intro L hL hLb
  have hLL := S.le_max' L (hs L hL hLb)
  have hL₂ : 2 ≤ L := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hs L hL hLb)).1).1
  have hminL := Nat.minFac_le_of_dvd hL₂ hLb
  exact ⟨hminL, hLL, cutoff_mono hmin.pos hminL, harmonic_anti (by omega) hLL⟩

section EffectiveField

local instance : Field TransferField := FractionRing.field Lambda
local instance : Algebra ℚ TransferField := inferInstanceAs (Algebra ℚ (FractionRing Lambda))
local instance : Module ℚ TransferField := Algebra.toModule
local instance : Module TransferField TransferField := Semiring.toModule

private def cutCoefficients (ω : MarkedInner) {v r d : ℕ}
    (B : OrdinaryTransfer.FinalBetaCut ω.period.toNat ω.width v r (Fin d)) : Set Lambda :=
  {normalizerRow ω, (-1 : Lambda) ^ d * (B.leftBulk.bulk hh |>.map PowerSeries.constantCoeff).det,
      crossCorrection B hh} ∪
    Set.range (OrdinaryTransfer.leftCofactor (B.leftBulk.left hh)) ∪
    Set.range (OrdinaryTransfer.leftCofactor (B.right hh).transpose) ∪
    Set.range (incomingCorrection B hh) ∪ Set.range (outgoingCorrection B hh)

/-- The effective coefficient field of the actual integral presentation
named in `lem:ordinary-transfer`; the formal parameter is separate. -/
def effectiveCoefficientField (ω : MarkedInner) {v r d : ℕ}
    (B : OrdinaryTransfer.FinalBetaCut ω.period.toNat ω.width v r (Fin d)) : Subfield TransferField :=
  Subfield.closure (completeMap '' cutCoefficients ω B)

private def killedField (s : ℕ) : Subfield TransferField :=
  OrdinaryTransfer.fixedField (K := ℚ) (A := TransferField) (fun _ : Unit => hallAction s)

/-- `EffectiveFixedness` is exactly annihilation of the named effective
coefficient field. In particular it does not require all low generators to
be fixed. This equivalence is for the actual determinant presentation, not
for an arbitrary rational representation of the same series. -/
theorem effective_fixedness_iff (ω : MarkedInner) (s : ℕ) {v r d : ℕ}
    (B : OrdinaryTransfer.FinalBetaCut ω.period.toNat ω.width v r (Fin d)) :
    EffectiveFixedness ω s B ↔ ∀ x ∈ effectiveCoefficientField ω B, hallAction s x = 0 := by
  have hz (x : Lambda) : completeMap x ∈ killedField s ↔ pDeriv s x = 0 := by
    constructor
    · intro hx
      have he : hallAction s (completeMap x) = 0 := hx ()
      rw [hallAction_completeMap] at he
      exact (map_eq_zero_iff completeMap (IsFractionRing.injective Lambda TransferField)).mp he
    · intro hx t
      rw [hallAction_completeMap, hx, map_zero]
  have hF : (∀ x ∈ effectiveCoefficientField ω B, hallAction s x = 0) ↔
      effectiveCoefficientField ω B ≤ killedField s :=
    ⟨fun h x hx _ => h x hx, fun h x hx => h hx ()⟩
  rw [hF, effectiveCoefficientField, Subfield.closure_le, Set.image_subset_iff]
  simp only [cutCoefficients, Set.union_subset_iff, Set.insert_subset_iff, Set.singleton_subset_iff,
    Set.range_subset_iff, Set.mem_preimage]
  constructor
  · intro h
    exact ⟨⟨⟨⟨⟨(hz _).mpr h.normalizer, (hz _).mpr h.scale, (hz _).mpr h.cross⟩,
      fun j => (hz _).mpr (h.left j)⟩, fun i => (hz _).mpr (h.right i)⟩,
      fun i => (hz _).mpr (h.incoming i)⟩, fun j => (hz _).mpr (h.outgoing j)⟩
  · rintro ⟨⟨⟨⟨⟨hA, hθ, hC⟩, hl⟩, hr⟩, hi⟩, ho⟩
    exact ⟨(hz _).mp hA, (hz _).mp hθ, fun j => (hz _).mp (hl j),
      fun i => (hz _).mp (hr i), fun i => (hz _).mp (hi i), fun j => (hz _).mp (ho j),
      (hz _).mp hC⟩

/-- The fixedness package for the Hall-tail consumer is equivalent to a
literal final beta cut whose effective coefficient field is killed. -/
theorem has_effective_fixed_cut_iff (ω : MarkedInner) (s : ℕ) :
    HasEffectiveFixedCut ω s ↔
      ∃ (v r d : ℕ) (B : OrdinaryTransfer.FinalBetaCut ω.period.toNat ω.width v r (Fin d)),
        StrictAnti B.leftBulk.bulkRows ∧ StrictAnti B.leftBulk.bulkCols ∧
        StrictAnti B.leftBulk.leftRows ∧ StrictAnti B.leftBulk.leftCols ∧
        StrictAnti B.rightRows ∧ StrictAnti B.rightCols ∧
        (∀ n, Set.range (B.betaRow n) =
          Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.xi) ∧
        (∀ n, Set.range (B.betaCol n) =
          Set.range (cellProfile (ω.compose (rowCells 0 ((n + 1 : ℕ) : ℤ)))).2.zeta) ∧
        ∀ x ∈ effectiveCoefficientField ω B, hallAction s x = 0 := by
  unfold HasEffectiveFixedCut
  simp_rw [effective_fixedness_iff]

end EffectiveField

private theorem comparison_grid {ω η : MarkedInner} (hω : ω.IsLegal) (hη : η.IsLegal)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hd : 0 < d) (hcop : Nat.Coprime a b) :
    ∃ K : ℕ, 1 ≤ K ∧ span D = 1 + b * K ∧ span C = span V + a * K := by
  have hF := span_eq_of_cellSchur_eq (hω.isConnectedSkew_compose hD)
    (hη.isConnectedSkew_compose hC) hPar
  have hE := span_eq_of_cellSchur_eq (hη.isConnectedSkew_compose hV) hω.1.1 hinner
  have hωD := MarkedInner.span_compose hD hω
  have hηC := MarkedInner.span_compose hC hη
  have hηV := MarkedInner.span_compose hV hη
  have hωE := hω.1.span_eq
  rw [hF, hηC] at hωD
  rw [hE, hωE] at hηV
  have hp' : ω.period = (a : ℤ) * d :=
    hω.period_toNat_cast.symm.trans (by exact_mod_cast hp)
  have hq' : η.period = (b : ℤ) * d :=
    hη.period_toNat_cast.symm.trans (by exact_mod_cast hq)
  have hgrid : ((a : ℤ) * d) * ((span D : ℤ) - 1) =
      ((b : ℤ) * d) * ((span C : ℤ) - span V) := by
    rw [← hp', ← hq']
    linear_combination -hωD - hηV
  obtain ⟨K, hKD, hKC⟩ := section_grid hcop.isCoprime (by exact_mod_cast hb.ne')
    (by exact_mod_cast hd) hgrid
  have hD₂' : (2 : ℤ) ≤ span D :=
    (by exact_mod_cast (GluingCore.two_le_span_of_two_le_card hD hD₂))
  have hK : 1 ≤ K := section_increment_pos (by exact_mod_cast hb) (hKD ▸ hD₂')
  have hK' : (K.toNat : ℤ) = K := Int.toNat_of_nonneg (by omega)
  refine ⟨K.toNat, by omega, ?_, ?_⟩
  · exact_mod_cast (show (span D : ℤ) = 1 + (b : ℤ) * K.toNat by rwa [hK'])
  · exact_mod_cast (show (span C : ℤ) = (span V : ℤ) + (a : ℤ) * K.toNat by rwa [hK'])

private theorem chi_fixed_of_normalizers {ω : MarkedInner} (hω : ω.IsLegal)
    (ho : ω.IsOrdinary) {s : ℕ}
    (hA : pDeriv s (normalizerRow ω) = 0) (hB : pDeriv s (normalizerColumn ω) = 0)
    (hZ : pDeriv s (normalizerDiagonal ω) = 0) : pDeriv s (ooChi ω) = 0 := by
  rw [ooChi_eq hω ho]
  exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _)
    (derivation_eq_zero_mul (derivation_eq_zero_mul hA hB) hZ)

private theorem parent_span_mode_fixed {ω : MarkedInner} (hω : ω.IsLegal) (ho : ω.IsOrdinary)
    {D : Diagram} (hD : IsConnectedSkew D) {s : ℕ} (hs : 0 < s)
    (hA : pDeriv s (normalizerRow ω) = 0) (hB : pDeriv s (normalizerColumn ω) = 0)
    (hZ : pDeriv s (normalizerDiagonal ω) = 0)
    (hPar : pDeriv s (cellSchur (ω.compose D)) = 0)
    (j : ℕ+) (hj : (j : ℕ) = span D) : pDeriv s (compositionMap ω (pPoly j)) = 0 := by
  have hN : pDeriv s (fullNormalizer ω D) = 0 := by
    unfold fullNormalizer normalizationFactor
    exact derivation_eq_zero_mul (derivation_eq_zero_pow (by simp) _)
      (derivation_eq_zero_mul
        (derivation_eq_zero_mul (derivation_eq_zero_pow hA _) (derivation_eq_zero_pow hB _))
        (derivation_eq_zero_pow hZ _))
  have hΦ : pDeriv s (compositionMap ω (cellSchur D)) = 0 := by
    rw [compositionMap_cellSchur hω hD, Derivation.leibniz, hN, hPar]
    simp
  exact active_power_images_fixed hω ho hs (isWeightedHomogeneous_cellSchur hD.1)
    (chi_fixed_of_normalizers hω ho hA hB hZ) hΦ j (outer_span_active hD hj)

/-- The first parent exclusion in `cor:cross-type` at the inherited-function
entry of `prop:beta-reduction`. It uses no literal landing or lower package. -/
theorem mixed_source_ordinary_parent_exclusion {ω η : MarkedInner}
    (hω : ω.IsLegal) (hm : ω.case.IsMixed) (hη : η.IsLegalNonempty) (ho : η.IsOrdinary)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 1 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  obtain ⟨K, hK, -, hCspan⟩ := comparison_grid hω hη.1 hD hC hV hD₂ hPar hinner hp hq
    (by omega) hd hcop
  let ℓ := b.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hℓb : ℓ ∣ b := Nat.minFac_dvd _
  let k := b / ℓ
  let s := k * ω.period.toNat
  have hk : 0 < k := Nat.div_pos (Nat.le_of_dvd (by omega) hℓb) hℓ.pos
  have hqs : η.period.toNat < s := by
    rw [show s = k * ω.period.toNat from rfl, hp, hq]
    exact harmonic_gt hd hℓb hℓ.pos hba (Nat.le_of_dvd (by omega) hℓb)
  have hs : 0 < s := by omega
  have hzero := mixed_period_derivative_zero hω.readoutLegal hm hD hk
  change pDeriv s (cellSchur (ω.compose D)) = 0 at hzero
  rw [hPar] at hzero
  have hA : pDeriv s (normalizerRow η) = 0 :=
    pDeriv_cellSchur_eq_zero_of_span_lt (hη.1.span_W_lt.trans hqs)
  have hB : pDeriv s (normalizerColumn η) = 0 :=
    pDeriv_cellSchur_eq_zero_of_span_lt (hη.1.span_hatMarkFin_lt.trans hqs)
  have hZ : pDeriv s (normalizerDiagonal η) = 0 :=
    pDeriv_cellSchur_eq_zero_of_span_lt (hη.1.span_hatMiddleFin_lt.trans hqs)
  let j : ℕ+ := ⟨span C, Finset.card_pos.mpr (hC.2.1.image content)⟩
  obtain ⟨hcut, hleak⟩ := mixed_source_prime_leakage hη ho hq (by omega) hba hd hcop hℓb
  have hj : cutoff a ℓ ≤ (j : ℕ) := hcut.trans (by
    change a ≤ span C
    rw [hCspan]
    have := Nat.mul_le_mul_left a hK
    simp only [Nat.mul_one] at this
    omega)
  have hz := parent_span_mode_fixed hη.1 ho hC hs hA hB hZ hzero j rfl
  change pDeriv ((b / ℓ) * ω.period.toNat) (compositionMap η (pPoly j)) = 0 at hz
  rw [hp] at hz
  exact hleak j hj hz

/-- The opposite parent exclusion at the same inherited-function entry.
Here the literal mixed chart on the larger ordinary inner is required. -/
theorem ordinary_source_mixed_parent_exclusion {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary) (hη : η.IsLegal) (hm : η.case.IsMixed)
    {D C V : Diagram} (hD : IsConnectedSkew D) (hC : IsConnectedSkew C) (hV : IsConnectedSkew V)
    (hD₂ : 2 ≤ D.card) (hPar : cellSchur (ω.compose D) = cellSchur (η.compose C))
    (hinner : cellSchur (η.compose V) = cellSchur ω.E)
    (hland : HasMixedChartAt ω.E η.period.toNat)
    {a b d : ℕ} (hp : ω.period.toNat = a * d) (hq : η.period.toNat = b * d)
    (hb : 0 < b) (hba : b < a) (hd : 0 < d) (hcop : Nat.Coprime a b) : False := by
  obtain ⟨K, hK, hDspan, -⟩ := comparison_grid hω.1 hη hD hC hV hD₂ hPar hinner hp hq hb hd hcop
  let ℓ := a.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime (by omega)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hL : ℓ ^ 1 ∣ a := by simpa only [pow_one] using Nat.minFac_dvd a
  let k := a / ℓ ^ 1
  let s := k * η.period.toNat
  have hk : 0 < k := (reversed_clock hb hba hd hcop hℓ (e := 1) le_rfl hL).2.1
  have hs : 0 < s := Nat.mul_pos hk (by rw [hq]; exact Nat.mul_pos hb hd)
  have hz := mixed_period_derivative_zero hη.readoutLegal hm hC hk
  change pDeriv s (cellSchur (η.compose C)) = 0 at hz
  rw [← hPar] at hz
  obtain ⟨ζ, X, u, hζ, hc, hX, hx, hQ⟩ := MixedWidth.exists_readout_of_landed hland
  obtain ⟨hA, hB, hZ⟩ := MixedWidth.normalizers_killed_of_mixed_chart
    hω.1.readoutLegal ho hζ hc hX u hx hk
  rw [hQ] at hA hB hZ
  let j : ℕ+ := ⟨span D, Finset.card_pos.mpr (hD.2.1.image content)⟩
  have hj : cutoff b (ℓ ^ 1) ≤ (j : ℕ) := by
    change cutoff b (ℓ ^ 1) ≤ span D
    rw [hDspan]
    exact cutoff_le_outer_span hK
  have hleak := (ordinary_source_prime_power_leakage hω ho hland hp hq hb hba hd hcop.symm
    (ℓ := ℓ) (e := 1) (by decide) hL).2 j hj
  exact hleak (parent_span_mode_fixed hω.1 ho hD hs hA hB hZ hz j rfl)

end
end SkewPeriodComparison.HallTailCorollaries
