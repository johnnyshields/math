-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/ZeroPort.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/ZeroPort.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/ZeroPort.lean (dependency closure of the cell admission)
import SkewGluing.FoldSupplied.HypOrdinary
import SkewRibbonRecognition.Children.ChartBridge

/-!
# Zero-row comparisons align the row ports

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:zero-port`).

* `row_ports_align`: two closed row phase words of period `f` on `[0, m f + a]`, with phases `p`,
  `q`, whose complete observed comparison under the shift `u` is an equality on a window of length
  at least `f - 1`, and whose one-filled native words have equal totals, have aligned phases:
  `p + u ≡ q (mod f)`.  This is `ge:eq:zero-balance` summed over the residues.
* `filled_total_carried`: two charts through one full marked inner have the same one-filled native
  row word, so the totals agree.
* `zero_port_carried`: for two proper ordinary or EMPTY charts through one full marked inner, the
  comparison `X_T(x + u) = X_S(x)` on a window of length at least `f - 1` forces `f ∣ u`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

/-- A native value is read at its residue. -/
theorem PhaseCaps.native_mod {f m a p : ℕ} {U : ℕ → ℤ} (h : PhaseCaps f m a p U)
    {x : ℕ} (hx : x ≤ m * f + a) (hxp : x % f ≠ p) :
    U x = filledNative U p 1 (x % f) := by
  unfold filledNative
  simp only [hxp, ↓reduceIte]
  have hle : x % f ≤ x := Nat.mod_le x f
  exact h.word.native_eq hx (by omega) (Nat.mod_mod x f).symm hxp

/-- **The zero-balance identity.**  Under an exact row comparison on a window of length at least
`f - 1`, the filled native words satisfy `F_T(z + u) - F_S(z) = -[z = p ∧ z + u ≢ q]`. -/
theorem zero_balance {f m a p q u : ℕ} {US UT : ℕ → ℤ} (hS : PhaseCaps f m a p US)
    (hT : PhaseCaps f m a q UT) (ha : a < f) (huH : u ≤ m * f + a)
    (hwin : f - 1 ≤ m * f + a - u) (hcmp : ∀ x ≤ m * f + a - u, UT (x + u) = US x) {z : ℕ}
    (hz : z < f) :
    filledNative UT q 1 ((z + u) % f) - filledNative US p 1 z =
      -(if z = p ∧ (z + u) % f ≠ q then 1 else 0) := by
  have hp := hS.le; have hq := hT.le
  have hzz : z % f = z := Nat.mod_eq_of_lt hz
  by_cases hzp : z = p
  · subst hzp
    by_cases hq' : (z + u) % f = q
    · simp [filledNative, hq']
    · have e := hcmp z (by omega)
      rw [hS.low, hT.native_mod (by omega) hq'] at e
      unfold filledNative at e ⊢
      simp only [hq', ↓reduceIte] at e ⊢
      simp [e, hq']
  · by_cases hq' : (z + u) % f = q
    · -- the target terminal cap
      have hx : m * f + q - u ≤ m * f + a - u := by omega
      have e := hcmp (m * f + q - u) hx
      rw [show m * f + q - u + u = m * f + q by omega, hT.top] at e
      have hxz : (m * f + q - u) % f = z := by
        have h1 : (m * f + q - u + u) % f = (z + u) % f := by
          rw [show m * f + q - u + u = m * f + q by omega, hq', Nat.mul_comm,
            Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have h2 := Nat.ModEq.add_right_cancel' u h1
        unfold Nat.ModEq at h2
        rwa [hzz] at h2
      have e2 : US (m * f + q - u) = US z :=
        hS.word.native_eq (by omega) (by omega) (by rw [hxz, hzz]) (by rw [hxz]; exact hzp)
      unfold filledNative
      simp only [hq', hzp, ↓reduceIte, false_and]
      linarith
    · have e := hcmp z (by omega)
      rw [hT.native_mod (by omega) hq', hS.native_mod (by omega) (by rwa [hzz]), hzz] at e
      simp [e, hzp]

/-- **`ge:zero-port`, the residue count.**  Exact row comparison on a window of length at least
`f - 1` and equal one-filled native totals align the phases: `(p + u) mod f = q`. -/
theorem row_ports_align {f m a p q u : ℕ} {US UT : ℕ → ℤ} (hS : PhaseCaps f m a p US)
    (hT : PhaseCaps f m a q UT) (ha : a < f) (huH : u ≤ m * f + a)
    (hwin : f - 1 ≤ m * f + a - u) (hcmp : ∀ x ≤ m * f + a - u, UT (x + u) = US x)
    (hsum : ∑ z ∈ range f, filledNative UT q 1 z = ∑ z ∈ range f, filledNative US p 1 z) :
    (p + u) % f = q := by
  have hf : 0 < f := by omega
  have hp := hS.le
  have hshift : ∑ z ∈ range f, filledNative UT q 1 ((z + u) % f) =
      ∑ z ∈ range f, filledNative UT q 1 z :=
    (sum_shift_eq hf (F := fun z => filledNative UT q 1 ((z + u) % f))
      (G := filledNative UT q 1) (fun r _ => rfl)).symm
  have hbal : ∑ z ∈ range f, (filledNative UT q 1 ((z + u) % f) - filledNative US p 1 z) = 0 := by
    rw [sum_sub_distrib, hshift, hsum, sub_self]
  rw [sum_congr rfl (fun z hz => zero_balance hS hT ha huH hwin hcmp (mem_range.1 hz)),
    sum_neg_distrib, neg_eq_zero, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
    mul_one] at hbal
  by_contra hne
  have : p ∈ (range f).filter (fun z => z = p ∧ (z + u) % f ≠ q) :=
    mem_filter.2 ⟨mem_range.2 (by omega), rfl, hne⟩
  have hpos := card_pos.2 ⟨p, this⟩
  have : (((range f).filter (fun z => z = p ∧ (z + u) % f ≠ q)).card : ℤ) = 0 := hbal
  omega

/-! ### Carried charts through one full marked inner -/

/-- The phases of a mark are unique. -/
theorem isPhases_unique {ω : MarkedInner} {s t s' t' : ℤ} (h : ω.IsPhases s t)
    (h' : ω.IsPhases s' t') : s = s' ∧ t = t' := by
  obtain ⟨hs1, hs2, ht1, ht2, hS, hT⟩ := h
  obtain ⟨hs1', hs2', ht1', ht2', hS', hT'⟩ := h'
  constructor
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (hS s (by omega) (by omega)).2 le_rfl
      have := (hS' s (by omega) (by omega)).1 this
      omega
    · have := (hS' s' (by omega) (by omega)).2 le_rfl
      have := (hS s' (by omega) (by omega)).1 this
      omega
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := (hT' t (by omega) (by omega)).2 hlt
      have := (hT t (by omega) (by omega)).1 this
      omega
    · have := (hT t' (by omega) (by omega)).2 hlt
      have := (hT' t' (by omega) (by omega)).1 this
      omega

/-- Two parents of one nonempty legal marked inner have the same closed row word on the first
period. -/
theorem closedX_first_period {ω : MarkedInner} (hl : ω.IsLegalNonempty) {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hD2 : 2 ≤ span D)
    (hD2' : 2 ≤ span D') {z : ℕ} (hz : z < ω.period.toNat) :
    closedX (ω.compose D) z = closedX (ω.compose D') z := by
  rcases Nat.eq_zero_or_pos z with rfl | hz0
  · simp [closedX_zero]
  have h1 := period_le_span_compose hl hD hD2
  have h2 := period_le_span_compose hl hD' hD2'
  rw [closedX_interior hz0 (by omega), closedX_interior hz0 (by omega),
    ← wordB_E_eq_compose hl hD hz0 hz, ← wordB_E_eq_compose hl hD' hz0 hz]

/-- The same for the empty mark: both parents agree on the first period. -/
theorem closedX_first_period_empty {ω : MarkedInner} (he : ω.IsLegalEmpty) {D D' : Diagram}
    (hD : IsConnectedSkew D) (hD' : IsConnectedSkew D') (hD2 : 2 ≤ span D)
    (hD2' : 2 ≤ span D') {z : ℕ} (hz : z < ω.period.toNat) (hz0 : z ≠ 0) :
    closedX (ω.compose D) z = closedX (ω.compose D') z := by
  have hq := he.period_pos
  have hG := period_toNat he.1
  have hN := span_compose_empty_nat he hD
  have hN' := span_compose_empty_nat he hD'
  have b1 : 2 * ω.period.toNat ≤ span D * ω.period.toNat := Nat.mul_le_mul_right _ hD2
  have b2 : 2 * ω.period.toNat ≤ span D' * ω.period.toNat := Nat.mul_le_mul_right _ hD2'
  rw [closedX_interior (by omega) (by omega), closedX_interior (by omega) (by omega)]
  rw [he.1.wordB_compose_first hD (by omega) (by omega),
    he.1.wordB_compose_first hD' (by omega) (by omega)]

theorem width_pos_of_phases {ω : MarkedInner} {s t : ℤ} (h : ω.IsPhases s t) : 0 < ω.width := by
  have : (1 : ℤ) ≤ ω.widthZ := h.1.trans h.2.1
  unfold widthZ at this; omega

theorem width_zero_of_empty {ω : MarkedInner} (h : ω.W = ∅) : ω.width = 0 := by
  rw [width, h]; rfl

/-- **`ge:zero-port`, carried ordinary and EMPTY charts.**  Two proper legal ordinary or EMPTY
charts with one full marked inner and parents `S`, `T` of span `H`, whose row words satisfy
`X_T(x + u) = X_S(x)` for `0 ≤ x ≤ H - u` with `H - u ≥ f - 1`, have aligned row ports: the
period divides `u`. -/
theorem zero_port_carried {ω : MarkedInner} {D D' S T : Diagram}
    (hχ : (Chart.mk D ω).IsProperLegal) (hχ' : (Chart.mk D' ω).IsProperLegal)
    (hmix : ¬ ω.case.IsMixed) (hS : (Chart.mk D ω).IsChartOf S)
    (hT : (Chart.mk D' ω).IsChartOf T) (hST : span S = span T) {u : ℕ} (huH : u ≤ span S)
    (hwin : ω.period.toNat - 1 ≤ span S - u)
    (hcmp : ∀ x ≤ span S - u, closedX T (x + u) = closedX S x) :
    ω.period.toNat ∣ u := by
  obtain ⟨hNS, pS, qS, hrelS, capS, -⟩ := chart_bridge_ordinary hχ hmix hS
  obtain ⟨hNT, pT, qT, hrelT, capT, -⟩ := chart_bridge_ordinary hχ' hmix hT
  have hω : ω.IsLegal := hχ.2.2.2
  set f := ω.period.toNat with hfdef
  have hf : 0 < f := by have := hω.period_pos; omega
  change span S = span D * f + ω.width at hNS
  change span T = span D' * f + ω.width at hNT
  have hmm : span D = span D' := by
    rw [hNS, hNT] at hST
    exact Nat.eq_of_mul_eq_mul_right hf (Nat.add_right_cancel hST)
  change PhaseCaps f (span D') ω.width pT (closedX T) at capT
  rw [← hmm] at capT
  change PhaseCaps f (span D) ω.width pS (closedX S) at capS
  have hm2 : 2 ≤ span D := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hm2' : 2 ≤ span D' := two_le_span_of_two_le_card hχ'.1 hχ'.2.1
  have ha : ω.width < f := by
    by_cases hW : ω.W = ∅
    · rw [width_zero_of_empty hW]; exact hf
    · have := (show ω.IsLegalNonempty from
        ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩).width_lt_period
      unfold widthZ at this; omega
  -- the two row phases agree, and the phase is zero only for the empty mark
  have hpp : pS = pT ∧ (ω.W = ∅ → pS = 0) := by
    rcases hrelS with ⟨hW, h1, -⟩ | ⟨s, t, hph, hA, hB⟩
    · rcases hrelT with ⟨-, h2, -⟩ | ⟨s', t', hph', -, -⟩
      · exact ⟨h1.trans h2.symm, fun _ => h1⟩
      · exact absurd (width_zero_of_empty hW) (width_pos_of_phases hph').ne'
    · rcases hrelT with ⟨hW, -, -⟩ | ⟨s', t', hph', hA', hB'⟩
      · exact absurd (width_zero_of_empty hW) (width_pos_of_phases hph).ne'
      · obtain ⟨rfl, rfl⟩ := isPhases_unique hph hph'
        refine ⟨?_, fun hW => absurd (width_zero_of_empty hW) (width_pos_of_phases hph).ne'⟩
        rcases (show ω.case = .a ∨ ω.case = .b by
            unfold AttachCase.IsMixed at hmix; cases hh : ω.case <;> simp_all) with hc | hc
        · have := (hA hc).1; have := (hA' hc).1; omega
        · have := (hB hc).1; have := (hB' hc).1; omega
  obtain ⟨rfl, hp0⟩ := hpp
  -- equal filled totals: the one-filled native words coincide
  have hbig : 2 * f ≤ span D * f := Nat.mul_le_mul_right f hm2
  have hbig' : 2 * f ≤ span D' * f := Nat.mul_le_mul_right f hm2'
  have hfirst : ∀ z, z < f → z ≠ pS → closedX T z = closedX S z := by
    intro z hz hzp
    obtain ⟨v, hv⟩ := hS
    obtain ⟨v', hv'⟩ := hT
    have hPc : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hχ.1
    have hPc' : IsConnectedSkew (ω.compose D') := hω.isConnectedSkew_compose hχ'.1
    have s1 : span (ω.compose D) = span S := by rw [hv]; exact (span_translate v).symm
    have s2 : span (ω.compose D') = span T := by rw [hv']; exact (span_translate v').symm
    have e1 : closedX S z = closedX (ω.compose D) z := by
      rw [hv]; exact closedX_translate hPc v (by omega)
    have e2 : closedX T z = closedX (ω.compose D') z := by
      rw [hv']; exact closedX_translate hPc' v' (by omega)
    rw [e1, e2]
    by_cases hW : ω.W = ∅
    · exact closedX_first_period_empty ⟨hω, hW⟩ hχ'.1 hχ.1 hm2' hm2 hz
        (fun h => hzp (h.trans (hp0 hW).symm))
    · exact closedX_first_period ⟨hω, Finset.nonempty_iff_ne_empty.2 hW⟩ hχ'.1 hχ.1 hm2'
        hm2 hz
  have hsum : ∑ z ∈ range f, filledNative (closedX T) pS 1 z =
      ∑ z ∈ range f, filledNative (closedX S) pS 1 z := by
    refine sum_congr rfl fun z hz => ?_
    unfold filledNative
    split_ifs with hzp
    · rfl
    · exact hfirst z (mem_range.1 hz) hzp
  rw [hNS] at huH hwin hcmp
  have h1 := row_ports_align capS capT ha huH hwin hcmp hsum
  have h2 : (pS + u) % f = (pS + 0) % f := by
    rw [h1, add_zero, Nat.mod_eq_of_lt (by have := capS.le; omega)]
  exact Nat.modEq_zero_iff_dvd.1 (Nat.ModEq.add_left_cancel' pS h2)

end SkewRibbonRecognition
