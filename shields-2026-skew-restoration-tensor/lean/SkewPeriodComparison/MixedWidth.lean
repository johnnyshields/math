-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/MixedWidth.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/MixedWidth.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/MixedWidth.lean (dependency closure of the cell admission)
import SkewPeriodComparison.OrdinaryTransferScale

/-!
# Width of an ordinary mark on a landed mixed chart

For `lem:mixed-width` the mixed southeast word extends to all residues,
including zero. The ordinary cap inequalities force invariance under the
ordinary period if the width covers a complete mixed period. The end caps
then contradict that invariance directly, without a Hall determinant argument.
-/

namespace SkewPeriodComparison.MixedWidth

open SkewGluing SkewGluing.MarkedInner SkewGluing.Plan SkewMarkedFactor
open OrdinaryTransfer
open scoped BigOperators

noncomputable section

private def periodBit (E : Diagram) {q : ℕ} (i : ZMod q) : ℤ :=
  if i.val = 0 then 0 else wordB E i.val

private theorem periodBit_zero (E : Diagram) (q : ℕ) : periodBit E (0 : ZMod q) = 0 := by
  simp [periodBit, ZMod.val_zero]

private theorem mixed_period_lt_span {η : MarkedInner} (hm : η.IsReadoutLegal)
    (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D) :
    η.period.toNat < span (η.compose D) := by
  have hη := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  obtain ⟨-, -, hs, hw, -⟩ := mixed_boundary_caps hm hd hD
  have hD₀ : 0 < span D := Finset.card_pos.mpr (hD.2.1.image content)
  have hm' := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ span D by exact_mod_cast hD₀)
    hη.period_pos.le
  have hs' : (η.period.toNat : ℤ) < span (η.compose D) := by
    rw [hη.period_toNat_cast]
    linarith
  exact_mod_cast hs'

private theorem periodBit_word {η : MarkedInner} (hm : η.IsReadoutLegal)
    (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D)
    (n : ℕ) (hn₀ : 0 < n) (hn : n < span (η.compose D)) :
    periodBit (η.compose D) (n : ZMod η.period.toNat) = wordB (η.compose D) n := by
  let q := η.period.toNat
  let E := η.compose D
  have hη := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hq₀ : 0 < q := by have := hη.period_pos; omega
  have hq : (q : ℤ) = η.period := hη.period_toNat_cast
  change n < span E at hn
  change periodBit E (n : ZMod q) = wordB E n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases lt_trichotomy n q with hlt | rfl | hgt
    · simp only [periodBit, ZMod.val_natCast_of_lt hlt, ite_eq_right hn₀.ne']
    · rw [ZMod.natCast_self, periodBit_zero]
      have hzero := (mixed_boundary_caps hm hd hD).2.1
      change wordB E η.period = 0 at hzero
      rw [hq, hzero]
    · have hsub : n - q < n := by omega
      have hn' : 0 < n - q := by omega
      have hcast : ((n : ZMod q)) = ((n - q : ℕ) : ZMod q) := by
        calc
          (n : ZMod q) = ((n - q + q : ℕ) : ZMod q) := by rw [Nat.sub_add_cancel hgt.le]
          _ = _ := by rw [Nat.cast_add, ZMod.natCast_self, add_zero]
      have hstep := mixed_boundary hm hd hD (t := ((n - q : ℕ) : ℤ))
        (by exact_mod_cast hn') (by rw [← hq, ← Nat.cast_add, Nat.sub_add_cancel hgt.le]; exact_mod_cast hn)
      have hword : wordB E n = wordB E (n - q : ℕ) := by
        change southeastStep E (minContent E + ((n - q : ℕ) : ℤ) + η.period) =
          wordB E (n - q : ℕ) at hstep
        rw [← hq, add_assoc, ← Nat.cast_add, Nat.sub_add_cancel hgt.le] at hstep
        exact hstep
      rw [hcast, ih (n - q) hsub hn' (hsub.trans hn), hword]

private theorem periodBit_last {η : MarkedInner} (hm : η.IsReadoutLegal)
    (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D) :
    periodBit (η.compose D) (span (η.compose D) : ZMod η.period.toNat) = 1 := by
  let E := η.compose D
  let q := η.period.toNat
  have hl := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  obtain ⟨hstep, -, hspan, hW₀, hWq⟩ := mixed_boundary_caps hm hd hD
  have hw : 0 < η.width := by change 0 < (η.width : ℤ) at hW₀; exact_mod_cast hW₀
  have hwq : η.width < q := by
    change (η.width : ℤ) < η.period at hWq
    rw [← hl.period_toNat_cast] at hWq
    exact_mod_cast hWq
  have hn : span E = q * span D + η.width := by
    change (span E : ℤ) = η.period * span D + (η.width : ℤ) at hspan
    rw [← hl.period_toNat_cast, ← Nat.cast_mul, ← Nat.cast_add] at hspan
    exact_mod_cast hspan
  have hz : wordB E η.width = 1 := hstep
  change periodBit E (span E : ZMod q) = 1
  rw [hn, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
    periodBit_word hm hd hD _ hw (hwq.trans (mixed_period_lt_span hm hd hD)), hz]

private theorem wordB_eq_hi (ω : MarkedInner) (x : ℤ) :
    wordB ω.E x = ω.hi (x - 1) - ω.hi x := by
  unfold wordB bitB MarkedInner.hi
  rw [add_sub_assoc]

private theorem cap_gap (ω : MarkedInner) (x : ℤ) :
    wordB ω.E (x + ω.period) - wordB ω.E x = ω.dHi (x - 1) - ω.dHi x := by
  rw [wordB_eq_hi, wordB_eq_hi, show x + ω.period - 1 = x - 1 + ω.period by ring]
  unfold dHi
  ring

private theorem ordinary_cap_le {ω : MarkedInner} (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    {x : ℤ} (hx₀ : 1 ≤ x) (hx : x < ω.widthZ) :
    wordB ω.E x ≤ wordB ω.E (x + ω.period) := by
  obtain ⟨s, t, hph⟩ := hω.exists_phases
  have hh₀ := ord_offsets hω ho hph (b := x - 1) (by omega) (by omega)
  have hh₁ := ord_offsets hω ho hph (b := x) (by omega) (by omega)
  have hgap := cap_gap ω x
  rcases ordT_cases ho with hT | hT
  · obtain ⟨-, -, h₀, h₀'⟩ := hh₀.1 hT
    obtain ⟨-, -, h₁, h₁'⟩ := hh₁.1 hT
    by_cases hs : s ≤ x - 1
    · rw [h₀ hs, h₁ (by omega)] at hgap
      omega
    · rw [h₀' (by omega)] at hgap
      by_cases ht : s ≤ x
      · rw [h₁ ht] at hgap
        omega
      · rw [h₁' (by omega)] at hgap
        omega
  · obtain ⟨h₀, h₀', -, -⟩ := hh₀.2 hT
    obtain ⟨h₁, h₁', -, -⟩ := hh₁.2 hT
    by_cases ht : x < t
    · rw [h₀ (by omega), h₁ ht] at hgap
      omega
    · rw [h₁' (by omega)] at hgap
      by_cases hs : x - 1 < t
      · rw [h₀ hs] at hgap
        omega
      · rw [h₀' (by omega)] at hgap
        omega

set_option maxHeartbeats 1000000 in
/-- Width bound in the southeast-periodic `(V,H)` gauge. -/
theorem positive_width_lt_of_mixed_d {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    (hm : η.IsReadoutLegal) (hd : η.case = .d) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D)) :
    (ω.width : ℤ) < η.period := by
  let E := η.compose D
  let p := ω.period.toNat
  let q := η.period.toNat
  let w := ω.width
  have hη := mixed_readout_legal hm (show η.case.IsMixed from Or.inr hd)
  have hE := hη.isConnectedSkew_compose hD
  have hq : (q : ℤ) = η.period := hη.period_toNat_cast
  have hp : (p : ℤ) = ω.period := hω.1.period_toNat_cast
  have hq₀ : 0 < q := by have := hη.period_pos; omega
  have hp₀ : 0 < p := by have := hω.1.period_pos; omega
  have hw₀ : 0 < w := by have h := hω.width_pos; change 0 < (w : ℤ) at h; exact_mod_cast h
  have hN : span E = p + w := by
    have h := hω.1.1.span_eq
    rw [hinner, span_translate, ← hp] at h
    exact_mod_cast h
  have hqN : q < span E := mixed_period_lt_span hm hd hD
  let _ : NeZero q := ⟨hq₀.ne'⟩
  let T : ZMod q → ℤ := periodBit E
  have hT₀ : T 0 = 0 := periodBit_zero E q
  have hTlast : T (span E) = 1 := periodBit_last hm hd hD
  have hword (n : ℕ) (hn₀ : 0 < n) (hn : n < span E) :
      T (n : ZMod q) = wordB ω.E n := by
    rw [hinner, wordB_translate hE u (by exact_mod_cast hn₀) (by exact_mod_cast hn)]
    exact periodBit_word hm hd hD n hn₀ hn
  by_contra! hwide
  have hwide' : q ≤ w := by rw [← hq] at hwide; exact_mod_cast hwide
  have hmono : ∀ a : ZMod q, T a ≤ T (a + (p : ZMod q)) := by
    intro a
    have hval : a.val < q := ZMod.val_lt a
    by_cases ha₀ : a.val = 0
    · have ha : a = 0 := by
        rw [← ZMod.natCast_zmod_val a, ha₀, Nat.cast_zero]
      rw [ha, hT₀, zero_add, hword p hp₀ (by omega)]
      have hpE : p < span (η.compose D) := by change p < span E; omega
      have hbit : wordB E p = 0 ∨ wordB E p = 1 :=
        ((isBitData_of_isConnectedSkew hE).2.1 p (by omega) (by omega)).2
      rw [hinner, wordB_translate hE u (by exact_mod_cast hp₀) (by exact_mod_cast hpE)]
      change 0 ≤ wordB E p
      omega
    · let n := a.val
      have ha : (n : ZMod q) = a := ZMod.natCast_zmod_val a
      have hn₀ : 0 < n := Nat.pos_of_ne_zero ha₀
      have hn : n < w := hval.trans_le hwide'
      rw [← ha, ← Nat.cast_add, hword n hn₀ (by omega), hword (n + p) (by omega) (by omega)]
      rw [Nat.cast_add, hp]
      exact ordinary_cap_le hω ho (by exact_mod_cast hn₀) (by change (n : ℤ) < (w : ℤ); exact_mod_cast hn)
  have hsum : (∑ a : ZMod q, T (a + (p : ZMod q))) = ∑ a : ZMod q, T a :=
    Equiv.sum_comp (Equiv.addRight (p : ZMod q)) T
  have hinv (a : ZMod q) : T (a + (p : ZMod q)) = T a := by
    by_contra hne
    have hstrict : T a < T (a + (p : ZMod q)) := lt_of_le_of_ne (hmono a) (Ne.symm hne)
    have ht : (∑ b : ZMod q, T b) < ∑ b : ZMod q, T (b + (p : ZMod q)) :=
      Finset.sum_lt_sum (fun b _ => hmono b) ⟨a, Finset.mem_univ _, hstrict⟩
    omega
  have hpword : wordB ω.E ω.period = 0 := by
    have he := hinv (0 : ZMod q)
    rw [zero_add, hT₀, hword p hp₀ (by omega), hp] at he
    exact he
  have hwword : wordB ω.E ω.widthZ = 1 := by
    have he := hinv (w : ZMod q)
    have hs : (w : ZMod q) + (p : ZMod q) = (span E : ZMod q) := by
      rw [← Nat.cast_add, hN, Nat.add_comm]
    rw [hs, hTlast, hword w hw₀ (by omega)] at he
    exact he.symm
  have hconst (n : ℕ) (hn : n < w) : ω.dHi n = ω.dHi 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have hn₀ : 0 < n + 1 := Nat.succ_pos n
      have he := hinv ((n + 1 : ℕ) : ZMod q)
      rw [← Nat.cast_add, hword (n + 1 + p) (by omega) (by omega),
        hword (n + 1) hn₀ (by omega), Nat.cast_add (_ : ℕ) p, hp] at he
      have hgap := cap_gap ω ((n + 1 : ℕ) : ℤ)
      rw [he, sub_self, Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hgap
      exact (sub_eq_zero.mp hgap.symm).symm.trans (ih (by omega))
  have hend : ω.dHi (ω.widthZ - 1) = ω.dHi 0 := by
    have hh := hconst (w - 1) (by omega)
    rw [Int.natCast_sub (by omega : 1 ≤ w), Nat.cast_one] at hh
    exact hh
  have hcaps := (ord_E_facts hω ho).2
  rw [wordB_eq_hi] at hpword hwword
  rcases ordT_cases ho with hT | hT
  · obtain ⟨⟨-, -, hwc⟩, hpc, -, -⟩ := hcaps.1 hT
    omega
  · obtain ⟨⟨hwc, -, -⟩, -, -, hpc⟩ := hcaps.2 hT
    omega

/-- Width bound for a literal landed mixed chart in either orientation. -/
theorem positive_width_lt_of_mixed_chart {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    (hm : η.IsReadoutLegal) (hcase : η.case.IsMixed) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D)) :
    (ω.width : ℤ) < η.period := by
  have hη := mixed_readout_legal hm hcase
  rcases hcase with hc | hd
  · have hω' : ω.rotate.IsLegalNonempty := ⟨isLegal_rotate hω.1, rotate_W_nonempty hω.2⟩
    have ho' : ω.rotate.IsOrdinary := fun hc' => ho ((isMixed_rotate_iff ω).mp hc')
    have hinner' : ω.rotate.E = translate (-u) (η.rotate.compose (SkewGluing.rotate D)) := by
      rw [rotate_E, hinner, rotate_translate_eq, rotate_compose hD.2.1]
    have hh := positive_width_lt_of_mixed_d hω' ho' (isLegal_rotate hη).readoutLegal
      (rotate_case_d hc) (isConnectedSkew_rotate hD) (-u) hinner'
    simpa only [width_rotate, period_rotate] using hh
  · exact positive_width_lt_of_mixed_d hω ho hm hd hD u hinner

/-- The width part of `lem:mixed-width`, including both empty readings. -/
theorem width_lt_of_mixed_chart {ω η : MarkedInner}
    (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    (hm : η.IsReadoutLegal) (hcase : η.case.IsMixed) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D)) :
    (ω.width : ℤ) < η.period := by
  have hq := (mixed_readout_legal hm hcase).period_pos
  have hz (hW : ω.W = ∅) : ω.width = 0 := by simp [MarkedInner.width, hW, span, contents]
  rcases hω with h | ⟨_, he⟩
  · rcases h.1.2 with he | hn
    · rw [hz he.1, Nat.cast_zero]
      exact hq
    · exact positive_width_lt_of_mixed_chart ⟨h, hn.1⟩ ho hm hcase hD u hinner
  · rw [hz (by rw [he]; rfl), Nat.cast_zero]
    exact hq

private def geometryCase : GluingCore.AttachCase → AttachCase
  | .a => .a
  | .b => .b
  | .c => .c
  | .d => .d

private def geometryMark (η : GluingCore.MarkedInner) : MarkedInner :=
  ⟨η.E, η.W, η.v, geometryCase η.case⟩

private theorem geometryMark_legal (η : GluingCore.MarkedInner) (hη : η.IsLegal) :
    (geometryMark η).IsLegal := by
  refine ⟨⟨hη.1.1, ?_⟩, hη.2.1, hη.2.2.1, hη.2.2.2.1, hη.2.2.2.2⟩
  rcases hη.1.2 with he | hn
  · refine Or.inl ⟨he.1, he.2.1, ?_⟩
    change geometryCase η.case = .a
    rw [he.2.2]
    rfl
  · refine Or.inr ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2.1, ?_⟩
    obtain ⟨ha, hb, hc, hd⟩ := hn.2.2.2.2.2.2
    have hinj : Function.Injective geometryCase := by
      intro x y h
      cases x <;> cases y <;> simp_all [geometryCase]
    exact ⟨fun h => ha (hinj h), fun h => hb (hinj h), fun h => hc (hinj h), fun h => hd (hinj h)⟩

private theorem geometryMark_mixed (η : GluingCore.MarkedInner) (hη : η.case.IsMixed) :
    (geometryMark η).case.IsMixed := by
  cases η with
  | mk E W v ac =>
    cases ac <;> simp_all [geometryMark, geometryCase, GluingCore.AttachCase.IsMixed, AttachCase.IsMixed]

private theorem geometryMark_compose (η : GluingCore.MarkedInner) (D : Diagram) :
    (geometryMark η).compose D = η.compose D := by
  cases η with
  | mk E W v ac => cases ac <;> rfl

private theorem geometryMark_period (η : GluingCore.MarkedInner) :
    (geometryMark η).period = η.period := rfl

/-- Convert a literal landed chart from the restoration API to the geometric
readout API. Neither the diagram nor the period is changed. -/
theorem exists_readout_of_landed {E : Diagram} {q : ℕ}
    (hland : EmptySourceMixed.HasMixedChartAt E q) :
    ∃ (η : MarkedInner) (D : Diagram) (u : ℤ × ℤ), η.IsReadoutLegal ∧ η.case.IsMixed ∧
      IsConnectedSkew D ∧ E = translate u (η.compose D) ∧ η.period.toNat = q := by
  obtain ⟨χ, hχ, ⟨u, hu⟩, hc, hq⟩ := hland
  let η := geometryMark χ.ω
  have hη := geometryMark_legal χ.ω hχ.2.2.2
  refine ⟨η, χ.D, u, hη.readoutLegal, geometryMark_mixed χ.ω hc, hχ.1, ?_, (congrArg Int.toNat
    (geometryMark_period χ.ω)).trans hq⟩
  change E = translate u ((geometryMark χ.ω).compose χ.D)
  rw [geometryMark_compose]
  exact hu

/-- Width bound at the literal chart boundary used by restoration. -/
theorem width_lt_of_landed_mixed {ω : MarkedInner} {q : ℕ}
    (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    (hland : EmptySourceMixed.HasMixedChartAt ω.E q) : ω.width < q := by
  obtain ⟨η, D, u, hm, hc, hD, hinner, hq⟩ := exists_readout_of_landed hland
  have hw := width_lt_of_mixed_chart hω ho hm hc hD u hinner
  rw [← (mixed_readout_legal hm hc).period_toNat_cast, hq] at hw
  exact_mod_cast hw

/-- All three ordinary normalizers are fixed by each positive mixed harmonic.
The two cap normalizers have span at most the width; the diagonal normalizer
is then fixed by commuting the two Hall derivations in the factorization. -/
theorem normalizers_killed_of_mixed_chart {ω η : MarkedInner}
    (hω : ω.IsReadoutLegal) (ho : ω.IsOrdinary)
    (hm : η.IsReadoutLegal) (hcase : η.case.IsMixed) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D)) {k : ℕ} (hk : 0 < k) :
    pDeriv (k * η.period.toNat) (normalizerRow ω) = 0 ∧
    pDeriv (k * η.period.toNat) (normalizerColumn ω) = 0 ∧
    pDeriv (k * η.period.toNat) (normalizerDiagonal ω) = 0 := by
  have hη := mixed_readout_legal hm hcase
  have hq : 0 < η.period.toNat := by have := hη.period_pos; omega
  have hw := width_lt_of_mixed_chart hω ho hm hcase hD u hinner
  rw [← hη.period_toNat_cast] at hw
  have hw' : ω.width < η.period.toNat := by exact_mod_cast hw
  have hqp : η.period.toNat ≤ k * η.period.toNat := by
    simpa only [one_mul] using Nat.mul_le_mul_right η.period.toNat (show 1 ≤ k from hk)
  have hwk := hw'.trans_le hqp
  have hAP : pDeriv (k * η.period.toNat) (normalizerRow ω) = 0 :=
    pDeriv_cellSchur_eq_zero_of_span_lt hwk
  have hBP : pDeriv (k * η.period.toNat) (normalizerColumn ω) = 0 :=
    pDeriv_cellSchur_eq_zero_of_span_lt ((span_hatMarkFin_le ω).trans_lt hwk)
  refine ⟨hAP, hBP, ?_⟩
  have hp : 0 < ω.period.toNat := by
    rcases hω with he | ⟨hE, he⟩
    · have := he.period_pos
      omega
    · rw [he, SkewMarkedFactor.empty_period_eq]
      have := (emptyMarkH_isLegal hE).period_pos
      omega
  have hE : pDeriv (k * η.period.toNat) (cellSchur ω.E) = 0 := by
    rw [hinner, cellSchur_translate]
    exact mixed_period_derivative_zero hm hcase hD hk
  have hxi : pDeriv (k * η.period.toNat) (xi ω) = 0 := by
    rw [xi, pDeriv_commute (Nat.mul_pos hk hq) hp, hE, map_zero]
  have hε : pDeriv (k * η.period.toNat) (edgeSign ω 1 : Lambda) = 0 := by simp
  rw [xi_factor_normalizers hω ho] at hxi
  simp only [Derivation.leibniz, hε, hAP, hBP, smul_eq_mul, mul_zero, add_zero] at hxi
  obtain ⟨hA, hB, -⟩ := normalizers_ne_zero hω
  exact (mul_eq_zero.mp hxi).resolve_left (mul_ne_zero (mul_ne_zero (edgeSign_ne_zero ω 1) hA) hB)

private theorem row_normalizer_rotate (ω : MarkedInner) : normalizerRow ω.rotate = normalizerRow ω := by
  simp [normalizerRow, MarkedInner.rotate, MarkedInner.upper, cellSchur_rotate, cellSchur_translate]

private theorem ordinary_row_series_rotate {ω : MarkedInner} (hω : ω.IsLegal) :
    ordinaryRowPowerSeries ω.rotate = ordinaryRowPowerSeries ω := by
  apply PowerSeries.ext
  intro n
  by_cases hn : n = 0
  · simp [ordinaryRowPowerSeries, hn, row_normalizer_rotate]
  · simp only [ordinaryRowPowerSeries, PowerSeries.coeff_mk, ite_eq_right hn]
    have hD : IsConnectedSkew (rowCells 0 (n : ℤ)) := isConnectedSkew_rowCells (by omega)
    exact (cellSchur_compose_eq_rotate_compose hω hD hD rfl).symm

private theorem ordinary_covariance_scale_rotate (ω : MarkedInner) :
    ooChi ω.rotate = ooChi ω := by
  have hσ : ooSigma ω.rotate = ooSigma ω := by
    cases h : ω.case <;> simp [ooSigma, rotate_case, h, AttachCase.rotate]
  simp only [ooChi, hσ, xi, period_rotate, rotate_E, cellSchur_rotate]

private abbrev CF := FractionRing Lambda
private abbrev embed : Lambda →+* CF := algebraMap Lambda CF

set_option maxHeartbeats 1200000 in
/-- The actual positive-width ordinary transfer at the Hall parameter, with
the coefficient field fixed by the landed mixed harmonic family. Width is
derived from the two literal charts, not supplied at the transfer boundary. -/
theorem ordinary_positive_mixed_rational_transfer_of_chart {ω η : MarkedInner}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    (hm : η.IsReadoutLegal) (hcase : η.case.IsMixed) {D : Diagram} (hD : IsConnectedSkew D)
    (u : ℤ × ℤ) (hinner : ω.E = translate u (η.compose D))
    {K σ : Type*} [CommRing K] [Algebra K CF] (Δ : σ → Derivation K CF CF)
    (hΔ : ∀ i, (∀ b < (ω.period.toNat : ℤ), Δ i (embed (hh b)) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ P : Lambda, Δ i (embed P) =
        embed (pDeriv (k * η.period.toNat) P)) :
    let S := fixedField Δ
    let h := fun b : ℤ => embed (hh b)
    let θ := embed (ooChi ω) / embed (normalizerRow ω)
    θ ∈ S ∧ θ ≠ 0 ∧
    ∃ (num den : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : PowerSeries CF),
      PowerSeries.map embed (ordinaryRowPowerSeries ω) = PowerSeries.rescale θ G ∧
      PowerSeries.constantCoeff (residueEval S h den) ≠ 0 ∧
      laurentEval S h den ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ CF G = laurentEval S h num / laurentEval S h den := by
  have hη := mixed_readout_legal hm hcase
  rcases hcase with hc | hd
  · have hω' : ω.rotate.IsLegalNonempty := ⟨isLegal_rotate hω.1, rotate_W_nonempty hω.2⟩
    have ho' : ω.rotate.IsOrdinary := fun hc' => ho ((isMixed_rotate_iff ω).mp hc')
    have hinner' : ω.rotate.E = translate (-u) (η.rotate.compose (SkewGluing.rotate D)) := by
      rw [rotate_E, hinner, rotate_translate_eq, rotate_compose hD.2.1]
    have hm' := (isLegal_rotate hη).readoutLegal
    have hd' := rotate_case_d hc
    have hD' := isConnectedSkew_rotate hD
    have hw := positive_width_lt_of_mixed_d hω' ho' hm' hd' hD' (-u) hinner'
    have ht := ordinary_positive_mixed_rational_transfer hω' ho' hm' hd' hD' (-u) hinner' hw Δ hΔ
    simpa only [period_rotate, ordinary_covariance_scale_rotate, row_normalizer_rotate,
      ordinary_row_series_rotate hω.1] using! ht
  · have hw := positive_width_lt_of_mixed_d hω ho hm hd hD u hinner
    exact ordinary_positive_mixed_rational_transfer hω ho hm hd hD u hinner hw Δ hΔ

/-- The fixed-coefficient transfer for the literal mixed chart produced by
restoration, at its recorded period `q`. -/
theorem ordinary_positive_mixed_rational_transfer_of_landed {ω : MarkedInner} {q : ℕ}
    (hω : ω.IsLegalNonempty) (ho : ω.IsOrdinary)
    (hland : EmptySourceMixed.HasMixedChartAt ω.E q)
    {K σ : Type*} [CommRing K] [Algebra K CF] (Δ : σ → Derivation K CF CF)
    (hΔ : ∀ i, (∀ b < (ω.period.toNat : ℤ), Δ i (embed (hh b)) = 0) ∨
      ∃ k : ℕ, 0 < k ∧ ∀ P : Lambda, Δ i (embed P) = embed (pDeriv (k * q) P)) :
    let S := fixedField Δ
    let h := fun b : ℤ => embed (hh b)
    let θ := embed (ooChi ω) / embed (normalizerRow ω)
    θ ∈ S ∧ θ ≠ 0 ∧
    ∃ (num den : MvPolynomial (Option (Fin ω.period.toNat)) S) (G : PowerSeries CF),
      PowerSeries.map embed (ordinaryRowPowerSeries ω) = PowerSeries.rescale θ G ∧
      PowerSeries.constantCoeff (residueEval S h den) ≠ 0 ∧
      laurentEval S h den ≠ 0 ∧
      HahnSeries.ofPowerSeries ℤ CF G = laurentEval S h num / laurentEval S h den := by
  obtain ⟨η, D, u, hm, hc, hD, hinner, hq⟩ := exists_readout_of_landed hland
  exact ordinary_positive_mixed_rational_transfer_of_chart hω ho hm hc hD u hinner Δ (hq ▸ hΔ)

end
end SkewPeriodComparison.MixedWidth
