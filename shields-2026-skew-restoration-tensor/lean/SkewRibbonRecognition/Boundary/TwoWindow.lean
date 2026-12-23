-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Boundary/TwoWindow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Boundary/TwoWindow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Boundary/TwoWindow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Boundary.ZeroPortCrossed
import SkewGluing.Decoder
import SkewRibbonRecognition.Children.SameMark

/-!
# The two-window construction, ordinary and EMPTY roots

Formalizes `shields-2026-skew-ribbon-recognition.tex`, "Zero-row comparisons and two-window
sewing" (`sec:boundary`, `ge:two-window`, the ordinary and EMPTY assertions).

Let `P`, `S`, `T` be connected, `N_P = H + L`, `N_S = N_T = H`, with the four cut identities
`ge:eq:two-cuts` at distinct edits `α ≠ β` in `[L, H]` and the negative window
`X_T(x + D) = X_S(x)` (`0 ≤ x ≤ H - D`).  Let the children carry proper charts, carried or
crossed, through one full legal ordinary or EMPTY marked inner `K` of period `f ≥ 2`, and assume the
coverage bounds `ge:eq:coverage`.  Then `f ∣ L`, `f ∣ D`, both children carry the chart through `K`
itself, and `P` carries a proper chart through the same full `K`, with both factors strictly
smaller in occupied area (`two_window_ordinary`).

* `native_shift`: the native words of an ordinary or EMPTY inner of period `f`, width `a`, agree at
  `j` and `j + f` (`0 ≤ j ≤ a`) away from the variable slots.
* `natPos_mod`, `natPos_bounds`: the native position read by a composite has the residue of the
  position and lies in `[0, f + a]`.
* `chart_native`: a chart's closed words repeat the native words at every nonvariable position
  (`IsLegal.compose_native`, read through a translation).

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing SkewGluing.FoldSupplied MarkedInner Finset

theorem Xw_natCast (P : Diagram) (n : ℕ) : Xw P n = closedX P n := by
  unfold Xw closedX; simp [Nat.cast_inj]

theorem Yw_natCast (P : Diagram) (n : ℕ) : Yw P n = closedY P n := by
  unfold Yw closedY; simp [Nat.cast_inj]

/-! ### The native position -/

theorem natPos_bounds {f m k a : ℤ} (hf : 0 < f) (ha0 : 0 ≤ a)
    (hk : k ≤ m * f + a) : 0 ≤ natPos f m k ∧ natPos f m k ≤ f + a := by
  unfold natPos
  split_ifs with h
  · omega
  · have hd := Int.emod_add_mul_ediv (k - 1) f
    have h1 := Int.emod_nonneg (k - 1) hf.ne'
    have h2 := Int.emod_lt_of_pos (k - 1) hf
    rcases le_total ((k - 1) / f) (m - 1) with hq | hq
    · rw [min_eq_left hq]; constructor <;> nlinarith
    · rw [min_eq_right hq]
      constructor
      · nlinarith
      · nlinarith

/-- The native position has the residue of the position. -/
theorem natPos_mod {f m k : ℤ} (hk : 0 ≤ k) : natPos f m k % f = k % f := by
  unfold natPos
  split_ifs with h
  · rw [show k = 0 by omega]
  · rw [show k - f * min ((k - 1) / f) (m - 1) = k + f * (-min ((k - 1) / f) (m - 1)) by ring,
      Int.add_mul_emod_self_left]

/-! ### Native words at the two positions of one residue -/

section Native

variable {ω : MarkedInner}

/-- **Native shift.**  On an ordinary, EMPTY or type-(d) legal inner, the closed native words agree
at `j` and `j + f` for `0 ≤ j ≤ a`, away from the variable slots. -/
theorem native_shift (hω : ω.IsLegal) (hcase : ¬ ω.case.IsMixed ∨ ω.case = .d) {s t : ℤ}
    (hph : ω.HasPhases s t) {j : ℕ} (hj : j ≤ ω.width) :
    ((j : ℤ) % ω.period ∉ holesB ω.case s t →
        Xw ω.E ((j : ℤ) + ω.period) = Xw ω.E j) ∧
      ((j : ℤ) % ω.period ∉ holesA ω.case s t →
        Yw ω.E ((j : ℤ) + ω.period) = Yw ω.E j) := by
  have hG := period_toNat hω
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hph⟩
  · have he : ω.IsLegalEmpty := ⟨hω, hW⟩
    have hj0 : j = 0 := by have := width_zero_of_empty hW; omega
    subst hj0
    simp [he.case_a, holesA, holesB]
  have hl : ω.IsLegalNonempty := ⟨hω, hW⟩
  have hN : span ω.E = ω.period.toNat + ω.width := span_E_nat hl
  have hJ : IsConnectedSkew ω.E := hω.1.1
  set f := ω.period.toNat with hf
  set v := ω.width with hv
  have hspan : (span ω.E : ℤ) = (f : ℤ) + v := by rw [hN]; push_cast; ring
  have hv1 := hl.width_pos
  have hvf0 := hl.width_lt_period
  unfold widthZ at hv1 hvf0
  rw [← hG]
  have hjmod : ∀ {S : Finset ℤ}, (j : ℤ) % (f : ℤ) ∉ S ↔ (j : ℤ) ∉ S := by
    intro S
    have hvf : v < f := by
      have := hl.width_lt_period; unfold widthZ at this; omega
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
  simp only [hjmod]
  -- interior readings
  have iX : ∀ k : ℕ, 1 ≤ k → k < f + v → Xw ω.E k = wordB ω.E k := fun k h1 h2 =>
    Xw_of_mem (by exact_mod_cast h1) (by rw [hspan]; exact_mod_cast h2)
  have iY : ∀ k : ℕ, 1 ≤ k → k < f + v → Yw ω.E k = wordA ω.E k := fun k h1 h2 =>
    Yw_of_mem (by exact_mod_cast h1) (by rw [hspan]; exact_mod_cast h2)
  have topX : Xw ω.E ((v : ℤ) + f) = 1 := by
    rw [show (v : ℤ) + f = (span ω.E : ℤ) by rw [hspan]; ring]; exact Xw_span (by omega)
  have topY : Yw ω.E ((v : ℤ) + f) = 0 := by
    rw [show (v : ℤ) + f = (span ω.E : ℤ) by rw [hspan]; ring]; exact Yw_span (by omega)
  rcases hcase with hmix | hcd
  swap
  · -- type (d): the row word has no slot, the column word the two slots `t`, `s`
    have hw := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords hl hcd hph
    have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
    have hs0 := hph.1; have ht0 := hph.2.2.1
    simp only [hcd, holesA, holesB, Finset.notMem_empty, not_false_eq_true, true_implies,
      Finset.mem_insert, Finset.mem_singleton, not_or]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨?_, fun h => ?_⟩
      · rw [Nat.cast_zero, zero_add, iX f (by omega) (by omega), Xw_zero]; exact hw.B_r
      · have ht1 : 1 ≤ t.toNat := by omega
        rw [Nat.cast_zero, zero_add, iY f (by omega) (by omega), Yw_zero, hw.A_r, ite_eq_left ht1]
    rcases Nat.lt_or_ge j v with hjv | hjv
    · rw [show (j : ℤ) + f = ((f + j : ℕ) : ℤ) by push_cast; ring]
      refine ⟨?_, fun h => ?_⟩
      · rw [iX (f + j) (by omega) (by omega), iX j hj0 (by omega)]
        push_cast; exact hw.copyB j hj0 hjv
      · rw [iY (f + j) (by omega) (by omega), iY j hj0 (by omega)]
        push_cast
        rw [hw.copyA j hj0 hjv, ite_eq_right (show j ≠ s.toNat by omega),
          ite_eq_right (show j ≠ t.toNat by omega)]
        ring
    · have hjv' : j = v := by omega
      rw [hjv']
      refine ⟨?_, fun h => ?_⟩
      · rw [topX, iX _ (by omega) (by omega)]; exact hw.B_v.symm
      · rw [topY, iY _ (by omega) (by omega), hw.A_v, ite_eq_right (show s.toNat ≠ v by omega)]
  rcases (show ω.case = .a ∨ ω.case = .b by
      rcases hc : ω.case with _ | _ | _ | _ <;> simp [AttachCase.IsMixed, hc] at hmix ⊢) with
    hca | hcb
  · have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hl hca hph
    have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
    have hs0 := hph.1; have ht0 := hph.2.2.1
    simp only [hca, holesA, holesB, mem_singleton]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [Nat.cast_zero, zero_add, iX f (by omega) (by omega), Xw_zero]; exact hw.B_r
      · have ht1 : 1 ≤ t.toNat := by omega
        rw [Nat.cast_zero, zero_add, iY f (by omega) (by omega), Yw_zero]
        rw [hw.A_r, ite_eq_left ht1]
    rcases Nat.lt_or_ge j v with hjv | hjv
    · rw [show (j : ℤ) + f = ((f + j : ℕ) : ℤ) by push_cast; ring]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [iX _ (by omega) (by omega), iX j hj0 (by omega)]
        have := hw.copyB j hj0 hjv
        rw [ite_eq_right (show j ≠ s.toNat by omega), add_zero] at this
        exact this
      · rw [iY _ (by omega) (by omega), iY j hj0 (by omega)]
        have := hw.copyA j hj0 hjv
        rw [ite_eq_right (show j ≠ t.toNat by omega), sub_zero] at this
        exact this
    · have hjv' : j = v := by omega
      rw [hjv']
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · rw [topX, iX _ (by omega) (by omega)]
        have := hw.B_v
        rw [ite_eq_left (show s.toNat < v by omega)] at this
        exact this.symm
      · rw [topY, iY _ (by omega) (by omega)]; exact hw.A_v.symm
  · have hla : ω.anti.IsLegalNonempty := ⟨isLegal_anti hω hW, antitranspose_nonempty_iff.2 hW⟩
    have hcaA : ω.anti.case = .a := by simp [hcb, AttachCase.anti]
    have hw := SkewGluing.FoldSupplied.IsLegalNonempty.ordWords hla hcaA (hl.isPhases_anti hph)
    rw [period_anti, width_anti] at hw
    have hs1 := hw.s_pos; have hs2 := hw.s_le; have ht := hw.t_lt; have hvr := hw.v_lt
    have hs0 := hph.1; have ht0 := hph.2.2.1
    have eB : ∀ k : ℕ, 1 ≤ k → k < f + v → wordB ω.E k = 1 - wordA ω.anti.E k := by
      intro k hk1 hk2
      change wordB ω.E k = 1 - wordA (antitranspose ω.E) k
      rw [ordFold_wordA_antitranspose hJ (by exact_mod_cast hk1)
        (by rw [hspan]; exact_mod_cast hk2)]
      ring
    have eA : ∀ k : ℕ, 1 ≤ k → k < f + v → wordA ω.E k = 1 - wordB ω.anti.E k := by
      intro k hk1 hk2
      change wordA ω.E k = 1 - wordB (antitranspose ω.E) k
      rw [ordFold_wordB_antitranspose hJ (by exact_mod_cast hk1)
        (by rw [hspan]; exact_mod_cast hk2)]
      ring
    simp only [hcb, holesA, holesB, mem_singleton]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · refine ⟨fun h => ?_, fun _ => ?_⟩
      · have ht1 : 1 ≤ t.toNat := by omega
        rw [Nat.cast_zero, zero_add, iX f (by omega) (by omega), Xw_zero,
          eB f (by omega) (by omega)]
        have := hw.A_r
        rw [ite_eq_left ht1] at this
        change 1 - wordA ω.anti.E (f : ℕ) = 0
        rw [this]; ring
      · rw [Nat.cast_zero, zero_add, iY f (by omega) (by omega), Yw_zero,
          eA f (by omega) (by omega)]
        have := hw.B_r
        change 1 - wordB ω.anti.E (f : ℕ) = 1
        rw [this]; ring
    rcases Nat.lt_or_ge j v with hjv | hjv
    · rw [show (j : ℤ) + f = ((f + j : ℕ) : ℤ) by push_cast; ring]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [iX _ (by omega) (by omega), iX j hj0 (by omega), eB _ (by omega) (by omega),
          eB j hj0 (by omega)]
        have := hw.copyA j hj0 hjv
        rw [ite_eq_right (show j ≠ t.toNat by omega), sub_zero] at this
        change 1 - wordA ω.anti.E ((f + j : ℕ) : ℤ) = 1 - wordA ω.anti.E (j : ℤ)
        rw [this]
      · rw [iY _ (by omega) (by omega), iY j hj0 (by omega), eA _ (by omega) (by omega),
          eA j hj0 (by omega)]
        have := hw.copyB j hj0 hjv
        rw [ite_eq_right (show j ≠ s.toNat by omega), add_zero] at this
        change 1 - wordB ω.anti.E ((f + j : ℕ) : ℤ) = 1 - wordB ω.anti.E (j : ℤ)
        rw [this]
    · have hjv' : j = v := by omega
      rw [hjv']
      refine ⟨fun _ => ?_, fun h => ?_⟩
      · rw [topX, iX _ (by omega) (by omega), eB _ (by omega) (by omega)]
        have := hw.A_v
        change 1 = 1 - wordA ω.anti.E (v : ℤ)
        rw [this]; ring
      · rw [topY, iY _ (by omega) (by omega), eA _ (by omega) (by omega)]
        have := hw.B_v
        rw [ite_eq_left (show s.toNat < v by omega)] at this
        change 0 = 1 - wordB ω.anti.E (v : ℤ)
        rw [this]; ring

/-- Native positions of one residue in `[0, f + a]` carry one value, away from the variable
slots. -/
theorem native_eq_of_mod (hω : ω.IsLegal) (hcase : ¬ ω.case.IsMixed ∨ ω.case = .d) {s t : ℤ}
    (hph : ω.HasPhases s t) {p q : ℤ} (hp0 : 0 ≤ p) (hp : p ≤ ω.period + ω.width)
    (hq0 : 0 ≤ q) (hq : q ≤ ω.period + ω.width) (hpq : p % ω.period = q % ω.period) :
    (p % ω.period ∉ holesB ω.case s t → Xw ω.E p = Xw ω.E q) ∧
      (p % ω.period ∉ holesA ω.case s t → Yw ω.E p = Yw ω.E q) := by
  have hf := hω.period_pos
  have hwf : (ω.width : ℤ) < ω.period := hω.2.2.1.2
  -- each position is its residue or its residue plus `f`
  have red : ∀ x : ℤ, 0 ≤ x → x ≤ ω.period + ω.width →
      x = x % ω.period ∨ (x = x % ω.period + ω.period ∧ x % ω.period ≤ ω.width) := by
    intro x h0 h1
    have hd := Int.emod_add_mul_ediv x ω.period
    have e1 := Int.emod_nonneg x hf.ne'
    have e2 := Int.emod_lt_of_pos x hf
    have : x / ω.period = 0 ∨ x / ω.period = 1 := by
      have : x / ω.period < 2 := by
        by_contra hc; push Not at hc; nlinarith
      have : 0 ≤ x / ω.period := Int.ediv_nonneg h0 hf.le
      omega
    rcases this with h | h
    · left; rw [h] at hd; linarith
    · right; rw [h] at hd; constructor <;> linarith
  have shift : ∀ x : ℤ, 0 ≤ x → x ≤ ω.period + ω.width →
      (x % ω.period ∉ holesB ω.case s t → Xw ω.E x = Xw ω.E (x % ω.period)) ∧
      (x % ω.period ∉ holesA ω.case s t → Yw ω.E x = Yw ω.E (x % ω.period)) := by
    intro x h0 h1
    rcases red x h0 h1 with h | ⟨h, hle⟩
    · rw [← h]; exact ⟨fun _ => rfl, fun _ => rfl⟩
    · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = x % ω.period :=
        ⟨(x % ω.period).toNat, Int.toNat_of_nonneg (Int.emod_nonneg x hf.ne')⟩
      have key := native_shift hω hcase hph (j := j) (by omega)
      have hjm : (j : ℤ) % ω.period = x % ω.period := by
        rw [hj, Int.emod_emod_of_dvd _ (dvd_refl _)]
      rw [hjm, ← hj] at key
      rw [h, ← hj, Int.add_emod_right, hjm, ← hj]
      exact key
  have sp := shift p hp0 hp
  have sq := shift q hq0 hq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [sp.1 h, sq.1 (hpq ▸ h), hpq]
  · rw [sp.2 h, sq.2 (hpq ▸ h), hpq]

end Native

/-- **The chart reads the native words.**  If `F` has the proper legal chart `(D, ω)`, then at every
position of `F` whose residue is not a variable slot, the closed words of `F` repeat the closed
native words of the inner at `natPos f (N_D) k`. -/
theorem chart_native {ω : MarkedInner} {D F : Diagram} (hχ : (Chart.mk D ω).IsProperLegal)
    (hF : (Chart.mk D ω).IsChartOf F) (hf : 2 ≤ ω.period) {s t : ℤ} (hph : ω.HasPhases s t) :
    ∀ n : ℕ, n ≤ span F →
      (((n : ℤ) % ω.period ∉ holesB ω.case s t →
        closedX F n = Xw ω.E (natPos ω.period (span D) n)) ∧
      ((n : ℤ) % ω.period ∉ holesA ω.case s t →
        closedY F n = Yw ω.E (natPos ω.period (span D) n))) := by
  intro n hn
  have hω := hχ.2.2.2
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (ω.compose D) at hv
  have hC : IsConnectedSkew (ω.compose D) := hω.isConnectedSkew_compose hχ.1
  have hsp : span F = span (ω.compose D) := by rw [hv, span_translate]
  have key := hω.compose_native hph hf hχ.1 n (by positivity) (by rw [← hsp]; exact_mod_cast hn)
  rw [hv, closedX_translate hC v (by rw [← hsp]; exact hn),
    closedY_translate hC v (by rw [← hsp]; exact hn), ← Xw_natCast, ← Yw_natCast]
  exact key

/-- A chart's closed words at a nonvariable position equal the native words at any native position
`q ∈ [0, f + a]` of the same residue. -/
theorem chart_native_at {ω : MarkedInner} {D F : Diagram} (hχ : (Chart.mk D ω).IsProperLegal)
    (hF : (Chart.mk D ω).IsChartOf F) (hcase : ¬ ω.case.IsMixed ∨ ω.case = .d)
    (hf : 2 ≤ ω.period) {s t : ℤ}
    (hph : ω.HasPhases s t) {n : ℕ} (hn : n ≤ span F) {q : ℤ} (hq0 : 0 ≤ q)
    (hq : q ≤ ω.period + ω.width) (hqn : q % ω.period = (n : ℤ) % ω.period) :
    (((n : ℤ) % ω.period ∉ holesB ω.case s t → closedX F n = Xw ω.E q) ∧
      ((n : ℤ) % ω.period ∉ holesA ω.case s t → closedY F n = Yw ω.E q)) := by
  have hω := hχ.2.2.2
  have hNF : (span F : ℤ) = span D * ω.period + ω.width := by
    obtain ⟨v, hv⟩ := hF
    change F = SkewGluing.translate v (ω.compose D) at hv
    rw [hv, span_translate]; exact span_compose hχ.1 hω
  have key := chart_native hχ hF hf hph n hn
  have hb := natPos_bounds (f := ω.period) (m := span D) (k := n) (by omega)
    (show (0 : ℤ) ≤ ω.width by positivity) (by rw [← hNF]; exact_mod_cast hn)
  have hm := natPos_mod (f := ω.period) (m := span D) (show (0 : ℤ) ≤ n by positivity)
  have e := native_eq_of_mod hω hcase hph hb.1 hb.2 hq0 hq (by rw [hm, hqn])
  rw [hm] at e
  exact ⟨fun h => (key.1 h).trans (e.1 h), fun h => (key.2 h).trans (e.2 h)⟩

/-- A rotated chart is a chart through the mark once the mark is self-rotational. -/
theorem chart_of_rotate_equiv {ω : MarkedInner} {D F : Diagram}
    (hrot : ω.EquivTranslate ω.rotate) (hχ : (Chart.mk D ω.rotate).IsProperLegal)
    (hF : (Chart.mk D ω.rotate).IsChartOf F) :
    (Chart.mk D ω).IsProperLegal ∧ (Chart.mk D ω).IsChartOf F := by
  obtain ⟨w, hw⟩ := hrot
  rw [← MarkedInner.translate_eq_translateBy] at hw
  refine ⟨⟨hχ.1, hχ.2.1, ?_, ?_⟩, ?_⟩
  · have := hχ.2.2.1
    change 2 ≤ (SkewGluing.rotate ω.E).card at this
    rwa [Chart.card_rotate] at this
  · have := hχ.2.2.2
    exact isLegal_rotate_iff.1 this
  · obtain ⟨v, hv⟩ := hF
    refine ⟨v + w, ?_⟩
    change F = SkewGluing.translate v (ω.rotate.compose D) at hv
    change F = SkewGluing.translate (v + w) (ω.compose D)
    rw [hv, hw, MarkedInner.compose_translate, SkewGluing.translate_translate]

/-- **A complete window makes a crossed child carried.**  With `S` carried through `K` and `T`
carried or crossed, a complete exact row comparison in either direction puts `T` on `K` itself. -/
theorem carried_of_window {K : MarkedInner} {DS DT S T : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T) ∨
      ((Chart.mk DT K.rotate).IsProperLegal ∧ (Chart.mk DT K.rotate).IsChartOf T))
    (hmix : ¬ K.case.IsMixed) (hST : span S = span T) {u : ℕ} (huH : u ≤ span S)
    (hwin : K.period.toNat - 1 ≤ span S - u)
    (hcmp : (∀ x ≤ span S - u, closedX T (x + u) = closedX S x) ∨
      (∀ x ≤ span S - u, closedX S (x + u) = closedX T x)) :
    (Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T := by
  rcases hTch with h | ⟨hχT, hTc⟩
  · exact h
  have hmix' : ¬ K.rotate.case.IsMixed := by
    rcases hc : K.case with _ | _ | _ | _ <;>
      simp [AttachCase.IsMixed, hc, AttachCase.rotate] at hmix ⊢
  rcases hcmp with hcmp | hcmp
  · obtain ⟨hrot, -, -⟩ := zero_port_crossed hχS hχT hmix hSc hTc hST huH hwin hcmp
    exact chart_of_rotate_equiv (EquivTranslate.symm hrot) hχT hTc
  · have hχS' : (Chart.mk DS K.rotate.rotate).IsProperLegal := by
      rw [MarkedInner.rotate_rotate]; exact hχS
    have hSc' : (Chart.mk DS K.rotate.rotate).IsChartOf S := by
      rw [MarkedInner.rotate_rotate]; exact hSc
    have huH' : u ≤ span T := hST ▸ huH
    have hwin' : K.rotate.period.toNat - 1 ≤ span T - u := hST ▸ hwin
    have hcmp' : ∀ x ≤ span T - u, closedX S (x + u) = closedX T x := hST ▸ hcmp
    obtain ⟨hrot, -, -⟩ := zero_port_crossed hχT hχS' hmix' hTc hSc' hST.symm huH' hwin' hcmp'
    rw [MarkedInner.rotate_rotate] at hrot
    exact chart_of_rotate_equiv hrot hχT hTc

/-- The outer and the inner of a proper legal chart are strictly smaller than the parent. -/
theorem chart_sizes {ω : MarkedInner} {D F : Diagram} (hχ : (Chart.mk D ω).IsProperLegal)
    (hF : (Chart.mk D ω).IsChartOf F) (hf : 2 ≤ ω.period) :
    D.card < F.card ∧ ω.E.card < F.card := by
  have hω := hχ.2.2.2
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  have hFc : IsConnectedSkew F := by
    obtain ⟨v, hv⟩ := hF
    change F = SkewGluing.translate v (ω.compose D) at hv
    rw [hv]; exact isConnectedSkew_translate v (hω.isConnectedSkew_compose hχ.1)
  have hm2 := two_le_span_of_two_le_card hχ.1 hχ.2.1
  have hNF : (span F : ℤ) = (span D : ℕ) * ω.period + ω.widthZ := by
    obtain ⟨v, hv⟩ := hF
    change F = SkewGluing.translate v (ω.compose D) at hv
    rw [hv, span_translate]; exact span_compose hχ.1 hω
  obtain ⟨A, hA, hspA, -, huniq, -, hsz, -⟩ := decoder hω hf hph hFc
    (le_trans (by norm_num) hm2) hNF
    (fun k hk0 hk => by
      obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
      rw [Xw_natCast, Yw_natCast]
      exact chart_native hχ hF hf hph n (by exact_mod_cast hk))
  obtain ⟨-, -, h1, h2⟩ := hsz hm2
  obtain ⟨v, hv⟩ := hF
  change F = SkewGluing.translate v (ω.compose D) at hv
  obtain ⟨w, hw⟩ := huniq D hχ.1 v hv
  rw [hw, SkewGluing.translate, Finset.card_image_of_injective _ (add_left_injective _)]
  exact ⟨h1, h2⟩

/-- **The two windows decode the parent.**  If both children carry proper charts through one full
legal ordinary, EMPTY or type-(d) marked inner `M` whose period divides `L`, the four cut
identities make `P` a proper composition through `M` itself, strictly larger than both factors. -/
theorem two_window_decode {P S T : Diagram} {H L α β : ℕ} (hP : IsConnectedSkew P)
    (hNP : span P = H + L) (hNS : span S = H) (hNT : span T = H) (hL : 0 < L)
    (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutXS : ∀ x ≤ H, closedX S x = closedX P x)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutXT : ∀ x ≤ H, closedX T x = closedX P (x + L))
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    {K : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hχT : (Chart.mk DT K).IsProperLegal) (hTc : (Chart.mk DT K).IsChartOf T)
    (hcase : ¬ K.case.IsMixed ∨ K.case = .d) (hf : 2 ≤ K.period) (hfL : K.period.toNat ∣ L) :
    ∃ A : Diagram, (Chart.mk A K).IsProperLegal ∧ (Chart.mk A K).IsChartOf P ∧
      A.card < P.card ∧ K.E.card < P.card := by
  have hω : K.IsLegal := hχS.2.2.2
  set f := K.period.toNat with hfdef
  have hG : (f : ℤ) = K.period := period_toNat hω
  -- spans and phases
  obtain ⟨s, t, hph⟩ := hω.exists_hasPhases
  have hNSz : (H : ℤ) = (span DS : ℕ) * K.period + K.widthZ := by
    obtain ⟨v, hv⟩ := hSc
    change S = SkewGluing.translate v (K.compose DS) at hv
    rw [← hNS, hv, span_translate]; exact span_compose hχS.1 hω
  have hwf : (K.width : ℤ) < K.period := hω.2.2.1.2
  obtain ⟨l, hl⟩ := hfL
  have hfpos : (0 : ℤ) < K.period := by omega
  have hmS := two_le_span_of_two_le_card hχS.1 hχS.2.1
  have hl1 : 1 ≤ l := by
    rcases Nat.eq_zero_or_pos l with h | h
    · rw [h] at hl; omega
    · exact h
  have hNPz : (span P : ℤ) = ((span DS + l : ℕ) : ℤ) * K.period + K.widthZ := by
    rw [hNP]; push_cast; rw [hl]; push_cast; rw [hG]; unfold widthZ at hNSz ⊢; linarith
  -- residues: shifting by `L` preserves them
  have resL : ∀ n : ℕ, ((n + L : ℕ) : ℤ) % K.period = (n : ℤ) % K.period := by
    intro n
    rw [hl]; push_cast; rw [hG, show (n : ℤ) + K.period * l = n + K.period * l by ring,
      Int.add_mul_emod_self_left]
  -- the edits sit at variable column slots
  have edit_hole : ∀ e : ℕ, L ≤ e → e ≤ H → (e = α ∨ e = β) →
      (e : ℤ) % K.period ∈ holesA K.case s t := by
    intro e he1 he2 he
    by_contra hnot
    have hb := natPos_bounds (f := K.period) (m := span DS) (k := e) hfpos
      (show (0 : ℤ) ≤ K.width by positivity)
      (by have : (e : ℤ) ≤ H := by exact_mod_cast he2
          unfold widthZ at hNSz; linarith)
    have hm := natPos_mod (f := K.period) (m := span DS) (show (0 : ℤ) ≤ e by positivity)
    have hS := (chart_native_at hχS hSc hcase hf hph (n := e) (by omega) hb.1 hb.2 hm).2 hnot
    have hres : ((e - L : ℕ) : ℤ) % K.period = (e : ℤ) % K.period := by
      have := resL (e - L); rw [Nat.sub_add_cancel he1] at this; exact this.symm
    have hT := (chart_native_at hχT hTc hcase hf hph (n := e - L) (by omega) hb.1 hb.2
      (by rw [hm, hres])).2 (by rwa [hres])
    have e1 := cutYT (e - L) (by omega)
    have e2 := cutYS e he2
    rw [Nat.sub_add_cancel he1] at e1
    rw [hS] at e2
    rw [hT] at e1
    rcases he with rfl | rfl
    · rw [ite_eq_left rfl, ite_eq_right hαβ] at *
      linarith
    · rw [ite_eq_left rfl, ite_eq_right (Ne.symm hαβ)] at *
      linarith
  -- the parent reads the native words: the decoder
  have hnat : ∀ k : ℤ, 0 ≤ k → k ≤ (span P : ℤ) →
      (k % K.period ∉ holesB K.case s t →
        Xw P k = Xw K.E (natPos K.period (span DS + l : ℕ) k)) ∧
      (k % K.period ∉ holesA K.case s t →
        Yw P k = Yw K.E (natPos K.period (span DS + l : ℕ) k)) := by
    intro k hk0 hk
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = k := ⟨k.toNat, Int.toNat_of_nonneg hk0⟩
    rw [Xw_natCast, Yw_natCast]
    have hnN : n ≤ H + L := by rw [← hNP]; exact_mod_cast hk
    have hb := natPos_bounds (f := K.period) (m := (span DS + l : ℕ)) (k := n) hfpos
      (show (0 : ℤ) ≤ K.width by positivity) (by unfold widthZ at hNPz; rw [← hNPz]; exact hk)
    have hm := natPos_mod (f := K.period) (m := (span DS + l : ℕ)) (show (0 : ℤ) ≤ n by positivity)
    rcases Nat.lt_or_ge H n with hHn | hnH
    · -- the last window, read on `T`
      have hnL : L ≤ n := by omega
      have hres : ((n - L : ℕ) : ℤ) % K.period = (n : ℤ) % K.period := by
        have := resL (n - L); rw [Nat.sub_add_cancel hnL] at this; exact this.symm
      have hTn := chart_native_at hχT hTc hcase hf hph (n := n - L)
        (by rw [hNT]; omega)
        hb.1 hb.2 (by rw [hm, hres])
      have e1 := cutXT (n - L) (by omega)
      have e2 := cutYT (n - L) (by omega)
      rw [Nat.sub_add_cancel hnL] at e1 e2
      rw [ite_eq_right (show n ≠ α by omega), add_zero] at e2
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [← e1]; exact hTn.1 (by rwa [hres])
      · rw [← e2]; exact hTn.2 (by rwa [hres])
    · -- the first window, read on `S`
      have hSn := chart_native_at hχS hSc hcase hf hph (n := n) (by omega) hb.1 hb.2 hm
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [← cutXS n hnH]; exact hSn.1 h
      · have hnβ : n ≠ β := fun e => h (e ▸ edit_hole β hβ.1 hβ.2 (Or.inr rfl))
        have := cutYS n hnH
        rw [ite_eq_right hnβ, sub_zero] at this
        rw [← this]; exact hSn.2 h
  obtain ⟨A, hA, hspA, ⟨u, hu⟩, -, -, hsz, -⟩ := decoder hω hf hph hP (by omega) hNPz hnat
  obtain ⟨hA2, -, hAP, hEP⟩ := hsz (le_trans hmS (Nat.le_add_right _ _))
  exact ⟨A, ⟨hA, hA2, hχS.2.2.1, hω⟩, ⟨u, hu⟩, hAP, hEP⟩

/-- **`ge:two-window`, ordinary and EMPTY roots.**  Let `P`, `S`, `T` be connected with
`N_P = H + L`, `N_S = N_T = H`, `D < H`, the four cut identities `ge:eq:two-cuts` at distinct
edits `α`, `β ∈ [L, H]`, and the negative window `X_T(x + D) = X_S(x)` for `0 ≤ x ≤ H - D`.
Let `S` have a proper legal chart through a full legal ordinary or EMPTY marked inner `K` of
period `f ≥ 2`, and `T` one through `K` or through `K*`.  Under the coverage bounds
`ge:eq:coverage`, `f ∣ L`, `f ∣ D`, the child `T` carries the chart through `K` itself, `P`
carries a proper legal chart through the same full `K`, every factor is strictly smaller in
occupied area, and equal Schur functions of the children give equal outer functions. -/
theorem two_window_ordinary {P S T : Diagram} {H L D α β : ℕ} (hP : IsConnectedSkew P)
    (hNP : span P = H + L) (hNS : span S = H) (hNT : span T = H) (hL : 0 < L) (hDH : D < H)
    (hα : L ≤ α ∧ α ≤ H) (hβ : L ≤ β ∧ β ≤ H) (hαβ : α ≠ β)
    (cutXS : ∀ x ≤ H, closedX S x = closedX P x)
    (cutYS : ∀ x ≤ H, closedY S x = closedY P x - if x = β then 1 else 0)
    (cutXT : ∀ x ≤ H, closedX T x = closedX P (x + L))
    (cutYT : ∀ x ≤ H, closedY T x = closedY P (x + L) + if x + L = α then 1 else 0)
    (hneg : ∀ x ≤ H - D, closedX T (x + D) = closedX S x)
    {K : MarkedInner} {DS DT : Diagram}
    (hχS : (Chart.mk DS K).IsProperLegal) (hSc : (Chart.mk DS K).IsChartOf S)
    (hTch : ((Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T) ∨
      ((Chart.mk DT K.rotate).IsProperLegal ∧ (Chart.mk DT K.rotate).IsChartOf T))
    (hmix : ¬ K.case.IsMixed) (hf : 2 ≤ K.period)
    (hcov1 : K.period.toNat - 1 ≤ H - min L D)
    (hcov2 : Nat.gcd K.period.toNat (min L D) - 1 ≤ H - max L D) :
    K.period.toNat ∣ L ∧ K.period.toNat ∣ D ∧
      (Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T ∧
      (∃ A : Diagram, (Chart.mk A K).IsProperLegal ∧ (Chart.mk A K).IsChartOf P ∧
        A.card < P.card ∧ K.E.card < P.card) ∧
      DS.card < S.card ∧ K.E.card < S.card ∧ DT.card < T.card ∧ K.E.card < T.card ∧
      (cellSchur S = cellSchur T → cellSchur DS = cellSchur DT) := by
  have hω : K.IsLegal := hχS.2.2.2
  set f := K.period.toNat with hfdef
  have hG : (f : ℤ) = K.period := period_toNat hω
  have hf2 : 2 ≤ f := by omega
  have hST : span S = span T := by rw [hNS, hNT]
  have hLH : L < H := by omega
  -- the two complete windows
  have pos : ∀ x ≤ span T - L, closedX S (x + L) = closedX T x := by
    intro x hx
    rw [hNT] at hx
    rw [cutXS _ (by omega), cutXT _ (by omega)]
  have neg : ∀ x ≤ span S - D, closedX T (x + D) = closedX S x := by
    intro x hx; rw [hNS] at hx; exact hneg x hx
  -- the window with the smaller shift makes `T` carried
  have hTK : (Chart.mk DT K).IsProperLegal ∧ (Chart.mk DT K).IsChartOf T := by
    rcases le_total L D with hLD | hDL
    · rw [min_eq_left hLD] at hcov1
      exact carried_of_window hχS hSc hTch hmix hST (by omega) (by rw [hNS]; omega)
        (Or.inr fun x hx => pos x (by rw [← hST]; exact hx))
    · rw [min_eq_right hDL] at hcov1
      exact carried_of_window hχS hSc hTch hmix hST (by omega) (by rw [hNS]; omega)
        (Or.inl neg)
  obtain ⟨hχT, hTc⟩ := hTK
  have hdL : ∀ h : f - 1 ≤ H - L, f ∣ L := fun h =>
    zero_port_carried hχT hχS hmix hTc hSc hST.symm (by omega) (by rw [hNT]; exact h) pos
  have hdD : ∀ h : f - 1 ≤ H - D, f ∣ D := fun h =>
    zero_port_carried hχS hχT hmix hSc hTc hST (by omega) (by rw [hNS]; exact h) neg
  have hLD : f ∣ L ∧ f ∣ D := by
    rcases le_total L D with hle | hle
    · rw [min_eq_left hle] at hcov1 hcov2
      rw [max_eq_right hle] at hcov2
      have h1 := hdL hcov1
      rw [Nat.gcd_eq_left h1] at hcov2
      exact ⟨h1, hdD hcov2⟩
    · rw [min_eq_right hle] at hcov1 hcov2
      rw [max_eq_left hle] at hcov2
      have h1 := hdD hcov1
      rw [Nat.gcd_eq_left h1] at hcov2
      exact ⟨hdL hcov2, h1⟩
  obtain ⟨hfL, hfD⟩ := hLD
  obtain ⟨A, hAχ, hAc, hAP, hEP⟩ := two_window_decode hP hNP hNS hNT hL hα hβ hαβ cutXS cutYS
    cutXT cutYT hχS hSc hχT hTc (Or.inl hmix) hf hfL
  have hS2 := chart_sizes hχS hSc hf
  have hT2 := chart_sizes hχT hTc hf
  refine ⟨hfL, hfD, hχT, hTc, ⟨A, hAχ, hAc, hAP, hEP⟩,
    hS2.1, hS2.2, hT2.1, hT2.2, fun hst => ?_⟩
  obtain ⟨v, hv⟩ := hSc
  obtain ⟨v', hv'⟩ := hTc
  change S = SkewGluing.translate v (K.compose DS) at hv
  change T = SkewGluing.translate v' (K.compose DT) at hv'
  rw [hv, hv', cellSchur_translate, cellSchur_translate] at hst
  exact same_mark_injective hω hχS.1 hχT.1 hst

end SkewRibbonRecognition
