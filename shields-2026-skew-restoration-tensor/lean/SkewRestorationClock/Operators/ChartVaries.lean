/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Operators/ChartVaries.lean (private-count and pole-threshold route for the ribbon private words)
import SkewGluing.Decoder
import SkewRestorationClock.Words.Signals
import SkewRestorationClock.Words.Slots
import SkewRestorationClock.Words.Chart
import SkewRestorationClock.Statements.Setting

/-!
# At most two labeled residues of a chart parent vary

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary
words» (`sec:words`, `eq:ports`: "all remaining bits repeat the inner bits"), in the form used by
`prop:ribbon-outer` and `sec:heads`.

`varies_le_two_chart`: the closed words of the parent `D ∘_ω E` of a proper legal chart of pitch
`p` have at most two varying labeled residues modulo `p`, the endpoints of the span included; they
are among the two variable slots of the table `eq:ports`.  No hypothesis on `thm:pitch` is used.

The interior of each residue class is periodic off the holes
(`SkewGluing.MarkedInner.IsLegal.periodExcept_both`).  The class of the phase `0` meets the
endpoint `0` and the class of the width `w` meets the endpoint `N`; the bits of the inner at the
positions `p` and `w` agree with the endpoint values off the holes
(`native_bits_lowerH`, `native_bits_lowerV`, `native_bits_upperH`, `native_bits_upperV`, one pair
for each attachment of the inner, from the end caps and the phases of the marks).

Sorry-free.
-/

namespace SkewRestorationClock.Operators

open SkewGluing SkewRestorationClock SkewRestorationClock.Words

/-! ### The end bits of a legal nonempty inner -/

section NativeBits

variable {ω : MarkedInner} {s t : ℤ}

/-- Horizontal lower attachment: the column bit at `w` is `0`, and the row bit at `w` is `1` when
the lower tail starts before `w`. -/
theorem native_bits_lowerH (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hH : ω.LowerH) :
    ω.lo (ω.widthZ - 1) - ω.lo ω.widthZ = 0 ∧
      (s < ω.widthZ → ω.hi (ω.widthZ - 1) - ω.hi ω.widthZ = 1) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.lower_caps_H hH
  obtain ⟨-, -, -, -, hS, -⟩ := hph
  have bB := h.bit_hi' (a := ω.widthZ - 1) (b := ω.widthZ) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun hs => ?_⟩
  have hT := (hS (ω.widthZ - 1) (by omega) (by omega)).mpr (by omega)
  unfold MarkedInner.TailLower at hT
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hT
  omega

/-- Vertical lower attachment: the row bit at `w` is `1`, and the column bit at `w` is `0` when
the lower tail starts before `w`. -/
theorem native_bits_lowerV (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hV : ω.LowerV) :
    ω.hi (ω.widthZ - 1) - ω.hi ω.widthZ = 1 ∧
      (s < ω.widthZ → ω.lo (ω.widthZ - 1) - ω.lo ω.widthZ = 0) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.lower_caps_V hV
  obtain ⟨-, -, -, -, hS, -⟩ := hph
  have bA := h.bit_lo' (a := ω.widthZ - 1) (b := ω.widthZ) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun hs => ?_⟩
  have hT := (hS (ω.widthZ - 1) (by omega) (by omega)).mpr (by omega)
  unfold MarkedInner.TailLower at hT
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hT
  omega

/-- Horizontal upper attachment: the row bit at `p` is `0`, and the column bit at `p` is `1` when
the upper tail is nonempty. -/
theorem native_bits_upperH (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hH : ω.UpperH) :
    ω.hi (ω.period - 1) - ω.hi ω.period = 0 ∧
      (0 < t → ω.lo (ω.period - 1) - ω.lo ω.period = 1) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.upper_caps_H hH
  obtain ⟨-, -, -, -, -, hT⟩ := hph
  have bA := h.bit_lo' (a := ω.period - 1) (b := ω.period) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun ht => ?_⟩
  have hU := (hT 0 (le_refl _) (by omega)).mpr ht
  unfold MarkedInner.TailUpper at hU
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hU
  omega

/-- Vertical upper attachment: the column bit at `p` is `1`, and the row bit at `p` is `0` when
the upper tail is nonempty. -/
theorem native_bits_upperV (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) (hV : ω.UpperV) :
    ω.lo (ω.period - 1) - ω.lo ω.period = 1 ∧
      (0 < t → ω.hi (ω.period - 1) - ω.hi ω.period = 0) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  obtain ⟨c1, c2, c3⟩ := h.upper_caps_V hV
  obtain ⟨-, -, -, -, -, hT⟩ := hph
  have bB := h.bit_hi' (a := ω.period - 1) (b := ω.period) (by ring) (by omega) (by omega)
  refine ⟨by omega, fun ht => ?_⟩
  have hU := (hT 0 (le_refl _) (by omega)).mpr ht
  unfold MarkedInner.TailUpper at hU
  simp only [MarkedInner.dLo, MarkedInner.dHi] at c1 c3 hU
  omega

/-- The closed row word of `E` at an interior position is the difference of last rows. -/
theorem Xw_inner {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span ω.E : ℤ)) :
    Xw ω.E k = ω.hi (k - 1) - ω.hi k := by
  rw [Xw_of_mem h1 h2]
  unfold wordB bitB MarkedInner.hi
  have e : minContent ω.E + k - 1 = minContent ω.E + (k - 1) := by ring
  rw [e]

/-- The closed column word of `E` at an interior position is the difference of first rows. -/
theorem Yw_inner {k : ℤ} (h1 : 1 ≤ k) (h2 : k < (span ω.E : ℤ)) :
    Yw ω.E k = ω.lo (k - 1) - ω.lo k := by
  rw [Yw_of_mem h1 h2]
  unfold wordA bitA MarkedInner.lo
  have e : minContent ω.E + k - 1 = minContent ω.E + (k - 1) := by ring
  rw [e]

/-- **The bits of the inner at the positions `p` and `w` agree with the endpoint values off the
holes.**  The closed words of `E` have `X_p = 0`, `Y_p = 1` unless the residue `0` is a hole, and
`X_w = 1`, `Y_w = 0` unless the residue `w` is a hole. -/
theorem native_end_bits (h : ω.IsLegalNonempty) (hph : ω.IsPhases s t) :
    ((0 : ℤ) ∉ holesB ω.case s t → Xw ω.E ω.period = 0) ∧
    ((0 : ℤ) ∉ holesA ω.case s t → Yw ω.E ω.period = 1) ∧
    (ω.widthZ ∉ holesB ω.case s t → Xw ω.E ω.widthZ = 1) ∧
    (ω.widthZ ∉ holesA ω.case s t → Yw ω.E ω.widthZ = 0) := by
  have hw := h.width_pos
  have hq := h.width_lt_period
  have hspE : (span ω.E : ℤ) = ω.period + ω.widthZ := h.1.1.span_eq
  obtain ⟨hs1, hs2, ht1, ht2, -, -⟩ := id hph
  have eXp := Xw_inner (ω := ω) (k := ω.period) (by omega) (by omega)
  have eYp := Yw_inner (ω := ω) (k := ω.period) (by omega) (by omega)
  have eXw := Xw_inner (ω := ω) (k := ω.widthZ) (by omega) (by omega)
  have eYw := Yw_inner (ω := ω) (k := ω.widthZ) (by omega) (by omega)
  rw [eXp, eYp, eXw, eYw]
  have hat := h.attach
  cases hc : ω.case
  · obtain ⟨hl, hu⟩ := hat.1 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerH h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperH h hph hu
    simp only [holesA, holesB, Finset.mem_singleton]
    refine ⟨fun _ => u1, fun h0 => u2 (by omega), fun h0 => l2 (by omega), fun _ => l1⟩
  · obtain ⟨hl, hu⟩ := hat.2.1 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerV h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperV h hph hu
    simp only [holesA, holesB, Finset.mem_singleton]
    refine ⟨fun h0 => u2 (by omega), fun _ => u1, fun _ => l1, fun h0 => l2 (by omega)⟩
  · obtain ⟨hl, hu⟩ := hat.2.2.1 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerH h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperV h hph hu
    simp only [holesA, holesB, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
    refine ⟨fun h0 => u2 (by omega), fun _ => u1, fun h0 => l2 (by omega), fun _ => l1⟩
  · obtain ⟨hl, hu⟩ := hat.2.2.2 hc
    obtain ⟨l1, l2⟩ := native_bits_lowerV h hph hl
    obtain ⟨u1, u2⟩ := native_bits_upperH h hph hu
    simp only [holesA, holesB, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty]
    refine ⟨fun _ => u1, fun h0 => u2 (by omega), fun _ => l1, fun h0 => l2 (by omega)⟩

end NativeBits

/-! ### Constancy on a residue class -/

/-- A word on `[0, N]` that is periodic off the residues `S` on the interior, with the two end
values matching the interior class, is constant on each residue class off `S`: it equals its value
at the least interior position of the class (`p` for the class of `0`). -/
theorem word_class_const (W : ℤ → ℤ) {f N : ℤ} {S : Finset ℤ} (hf : 0 < f)
    (hper : ∀ x, 1 ≤ x → x + f ≤ N - 1 → x % f ∉ S → W x = W (x + f))
    (h0 : (0 : ℤ) ∉ S → W 0 = W f)
    (hN : N % f ∉ S → W N = W (if N % f = 0 then f else N % f))
    {k : ℤ} (hk0 : 0 ≤ k) (hkN : k ≤ N) (hS : k % f ∉ S) :
    W k = W (if k % f = 0 then f else k % f) := by
  rcases hk0.eq_or_lt with h | hpos
  · subst h
    simp only [Int.zero_emod, ite_true] at hS ⊢
    exact h0 hS
  · by_cases hkn : k = N
    · subst hkn
      exact hN hS
    · have hk2 : k ≤ N - 1 := by omega
      have hr0 : 0 ≤ k % f := Int.emod_nonneg k hf.ne'
      have hrf : k % f < f := Int.emod_lt_of_pos k hf
      have hdiv : f * (k / f) + k % f = k := Int.mul_ediv_add_emod k f
      by_cases hr : k % f = 0
      · simp only [hr, ↓reduceIte]
        have hq1 : 1 ≤ k / f := by
          by_contra hc
          have : k / f ≤ 0 := by omega
          nlinarith
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = k / f - 1 := ⟨(k / f - 1).toNat, by omega⟩
        have hfS : f % f ∉ S := by
          rw [Int.emod_self]
          simpa [hr] using hS
        have hup := chain_up W hf.le hper n f (by omega) hfS (by
          have : f + (n : ℤ) * f = k := by rw [hn]; nlinarith
          omega)
        have e : f + (n : ℤ) * f = k := by rw [hn]; nlinarith
        rw [e] at hup
        exact hup
      · simp only [hr, ↓reduceIte]
        have hr1 : 1 ≤ k % f := by omega
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = k / f := ⟨(k / f).toNat, by
          have := Int.ediv_nonneg hpos.le hf.le
          omega⟩
        have hrS : (k % f) % f ∉ S := by
          rw [Int.emod_emod_of_dvd _ dvd_rfl]
          exact hS
        have e : k % f + (n : ℤ) * f = k := by rw [hn]; nlinarith
        have hup := chain_up W hf.le hper n (k % f) hr1 hrS (by omega)
        rw [e] at hup
        exact hup

/-! ### The chart parent -/

section Compose

variable {ω : MarkedInner} {D : Diagram} {s t : ℤ}

theorem natPos_period {f m : ℤ} (hf : 0 < f) (hm : 1 ≤ m) : natPos f m f = f := by
  unfold natPos
  have h0 : (f - 1) / f = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [show ¬ f ≤ 0 by omega, ↓reduceIte, h0, min_eq_left (by omega : (0 : ℤ) ≤ m - 1)]
  ring

theorem natPos_width {f m w : ℤ} (hm : 1 ≤ m) (hw1 : 1 ≤ w) (hwf : w < f) :
    natPos f m w = w := by
  unfold natPos
  have h0 : (w - 1) / f = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  simp only [show ¬ w ≤ 0 by omega, ↓reduceIte, h0, min_eq_left (by omega : (0 : ℤ) ≤ m - 1)]
  ring

/-- The hypotheses of `word_class_const` for the closed words of a composite. -/
theorem compose_class_const (hω : ω.IsLegal) (hph : ω.HasPhases s t) (hf : 2 ≤ ω.period)
    (hD : IsConnectedSkew D) (k : ℤ) (hk0 : 0 ≤ k) (hkN : k ≤ (span (ω.compose D) : ℤ)) :
    (k % ω.period ∉ holesB ω.case s t →
      Xw (ω.compose D) k =
        Xw (ω.compose D) (if k % ω.period = 0 then ω.period else k % ω.period)) ∧
    (k % ω.period ∉ holesA ω.case s t →
      Yw (ω.compose D) k =
        Yw (ω.compose D) (if k % ω.period = 0 then ω.period else k % ω.period)) := by
  have hf0 : 0 < ω.period := by omega
  have hnar := hω.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hspD := SkewGluing.span_pos hD
  have hN := MarkedInner.span_compose hD hω
  have hCc := hω.isConnectedSkew_compose hD
  have hspC1 := SkewGluing.span_pos hCc
  have hnat := hω.compose_native hph hf hD
  obtain ⟨pA, pB⟩ := hω.periodExcept_both hph hD
  have hL : (((span (ω.compose D) - 1 : ℕ)) : ℤ) = (span (ω.compose D) : ℤ) - 1 := by omega
  have hp : ((ω.period.toNat : ℕ) : ℤ) = ω.period := Int.toNat_of_nonneg hf0.le
  have perX : ∀ x, 1 ≤ x → x + ω.period ≤ (span (ω.compose D) : ℤ) - 1 →
      x % ω.period ∉ holesB ω.case s t →
      Xw (ω.compose D) x = Xw (ω.compose D) (x + ω.period) := by
    intro x h1 h2 h3
    have hx : x ∈ Finset.Icc (1 : ℤ) (((span (ω.compose D) - 1 : ℕ) : ℤ) -
        ((ω.period.toNat : ℕ) : ℤ)) := by
      rw [Finset.mem_Icc, hL, hp]; omega
    have h3' : x % ((ω.period.toNat : ℕ) : ℤ) ∉ holesB ω.case s t := by
      rw [hp]; exact h3
    have := pB x hx h3'
    rw [hp] at this
    rw [Xw_of_mem h1 (by omega), Xw_of_mem (by omega) (by omega)]
    exact this
  have perY : ∀ x, 1 ≤ x → x + ω.period ≤ (span (ω.compose D) : ℤ) - 1 →
      x % ω.period ∉ holesA ω.case s t →
      Yw (ω.compose D) x = Yw (ω.compose D) (x + ω.period) := by
    intro x h1 h2 h3
    have hx : x ∈ Finset.Icc (1 : ℤ) (((span (ω.compose D) - 1 : ℕ) : ℤ) -
        ((ω.period.toNat : ℕ) : ℤ)) := by
      rw [Finset.mem_Icc, hL, hp]; omega
    have h3' : x % ((ω.period.toNat : ℕ) : ℤ) ∉ holesA ω.case s t := by
      rw [hp]; exact h3
    have := pA x hx h3'
    rw [hp] at this
    rw [Yw_of_mem h1 (by omega), Yw_of_mem (by omega) (by omega)]
    exact this
  rcases hph with ⟨hW, rfl, rfl⟩ | ⟨hW, hphn⟩
  · -- empty mark: both labels have the hole `0`, which contains `0` and `N`
    have hE : ω.IsLegalEmpty := ⟨hω, hW⟩
    have hc := hE.case_a
    have hw0 := hE.width_zero
    have hNf : (span (ω.compose D) : ℤ) % ω.period = 0 := by
      rw [hN]
      have : ((ω.width : ℤ)) = 0 := hw0
      rw [this]
      simp
    have hmemB : (0 : ℤ) ∈ holesB ω.case 0 0 := by simp [holesB, hc]
    have hmemA : (0 : ℤ) ∈ holesA ω.case 0 0 := by simp [holesA, hc]
    constructor
    · intro hS
      refine word_class_const (Xw (ω.compose D)) hf0 perX (fun h0 => absurd hmemB h0)
        (fun h0 => absurd (by rw [hNf]; exact hmemB) h0) hk0 hkN hS
    · intro hS
      refine word_class_const (Yw (ω.compose D)) hf0 perY (fun h0 => absurd hmemA h0)
        (fun h0 => absurd (by rw [hNf]; exact hmemA) h0) hk0 hkN hS
  · have hn : ω.IsLegalNonempty := ⟨hω, hW⟩
    obtain ⟨fX, fY, wX, wY⟩ := native_end_bits hn hphn
    have hw1 := hn.width_pos
    have hwf := hn.width_lt_period
    have hwZ : ω.widthZ = (ω.width : ℤ) := rfl
    have hNf : (span (ω.compose D) : ℤ) % ω.period = ω.widthZ := by
      rw [hN, hwZ, Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega)
        (by omega)]
    have hwmod : ω.widthZ % ω.period = ω.widthZ := Int.emod_eq_of_lt (by omega) (by omega)
    have hfmod : ω.period % ω.period = 0 := Int.emod_self
    have hwne : ω.widthZ ≠ 0 := by omega
    have hspm : 1 ≤ (span D : ℤ) := by exact_mod_cast hspD
    obtain ⟨nfX, nfY⟩ := hnat ω.period (by omega) (by
      have : (span D : ℤ) * ω.period + ω.width ≥ ω.period := by nlinarith
      omega)
    obtain ⟨nwX, nwY⟩ := hnat ω.widthZ (by omega) (by
      have : (span D : ℤ) * ω.period ≥ ω.period := by nlinarith
      omega)
    rw [natPos_period hf0 hspm] at nfX nfY
    rw [natPos_width hspm hw1 hwf] at nwX nwY
    constructor
    · intro hS
      refine word_class_const (Xw (ω.compose D)) hf0 perX ?_ ?_ hk0 hkN hS
      · intro h0
        rw [Xw_zero, nfX (by rw [hfmod]; exact h0), fX h0]
      · intro hS'
        rw [hNf] at hS' ⊢
        simp only [hwne, ↓reduceIte]
        rw [Xw_span hspC1, nwX (by rw [hwmod]; exact hS'), wX hS']
    · intro hS
      refine word_class_const (Yw (ω.compose D)) hf0 perY ?_ ?_ hk0 hkN hS
      · intro h0
        rw [Yw_zero, nfY (by rw [hfmod]; exact h0), fY h0]
      · intro hS'
        rw [hNf] at hS' ⊢
        simp only [hwne, ↓reduceIte]
        rw [Yw_span hspC1, nwY (by rw [hwmod]; exact hS'), wY hS']

end Compose

/-! ### The theorem -/

/-- **At most two labeled residues of the parent of a proper legal chart vary.**  The varying
labeled residues modulo the pitch `p` of the closed words of `D ∘_ω E`, the endpoints included,
lie in the variable slots `portSlots` of the table `eq:ports`, so there are at most two of them.
No hypothesis `thm:pitch` is used. -/
theorem varies_le_two_chart {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p) :
    (diagramVariesSet χ.parent p).card ≤ 2 := by
  have hch : χ.IsChartOf χ.parent := ⟨0, (translate_zero).symm⟩
  obtain ⟨-, -, -, hp2, -⟩ := hχ.span_data hch
  obtain ⟨⟨hD, -, -, hω⟩, hper⟩ := hχ
  have hpe : χ.ω.period = (p : ℤ) := hper
  have hf2 : 2 ≤ χ.ω.period := by rw [hpe]; exact_mod_cast hp2
  have hC := hω.isConnectedSkew_compose hD
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hω
  obtain ⟨⟨hs0, -, ht0, -⟩, -⟩ := MarkedInner.HasPhases.facts hω hph0
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  have hcc := fun (k : ℤ) (h0 : 0 ≤ k) (hN : k ≤ (span (χ.ω.compose χ.D) : ℤ)) =>
    compose_class_const hω hph0 hf2 hD k h0 hN
  have hsub : diagramVariesSet χ.parent p ⊆ portSlots χ.ω.case s t := by
    rintro ⟨ℓ, r⟩ hmem
    obtain ⟨hr, hv⟩ := mem_variesSet.mp hmem
    by_contra hnot
    refine (not_varies_iff.mpr ?_) hv
    intro i j hi hj hir hjr
    have hmod : ∀ k : ℕ, k % p = r → (k : ℤ) % χ.ω.period = (r : ℤ) := fun k hk => by
      rw [hpe, ← hk]; exact_mod_cast rfl
    cases ℓ
    · have hnB : (r : ℤ) ∉ holesB χ.ω.case s t := fun hm => hnot (by
        rw [portSlots_eq_holes]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(r : ℤ), hm, by simp⟩))
      have key : ∀ k : ℕ, k ≤ span χ.parent → k % p = r → wordX χ.parent k =
          Xw χ.parent (if (r : ℤ) = 0 then χ.ω.period else (r : ℤ)) := fun k hk hkr => by
        have := (hcc (k : ℤ) (by positivity) (by exact_mod_cast hk)).1
          (by rw [hmod k hkr]; exact hnB)
        rw [hmod k hkr] at this
        change wordX (χ.ω.compose χ.D) k = Xw (χ.ω.compose χ.D) _
        rw [← Xw_eq_wordX hC hk]
        exact this
      exact (key i hi hir).trans (key j hj hjr).symm
    · have hnA : (r : ℤ) ∉ holesA χ.ω.case s t := fun hm => hnot (by
        rw [portSlots_eq_holes]
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(r : ℤ), hm, by simp⟩))
      have key : ∀ k : ℕ, k ≤ span χ.parent → k % p = r → wordY χ.parent k =
          Yw χ.parent (if (r : ℤ) = 0 then χ.ω.period else (r : ℤ)) := fun k hk hkr => by
        have := (hcc (k : ℤ) (by positivity) (by exact_mod_cast hk)).2
          (by rw [hmod k hkr]; exact hnA)
        rw [hmod k hkr] at this
        change wordY (χ.ω.compose χ.D) k = Yw (χ.ω.compose χ.D) _
        rw [← Yw_eq_wordY hC hk]
        exact this
      exact (key i hi hir).trans (key j hj hjr).symm
  exact (Finset.card_le_card hsub).trans (by
    rw [portSlots_eq_labels]
    exact Finset.card_le_two)

/-! ### Translates -/

/-- The varying labeled residues of a connected diagram are unchanged by translation. -/
theorem diagramVariesSet_translate {B : Diagram} (hB : IsConnectedSkew B) (v : ℤ × ℤ) (p : ℕ) :
    diagramVariesSet (translate v B) p = diagramVariesSet B p := by
  have hsp := span_translate (D := B) v
  have hw : ∀ (ℓ : Label) (i : ℕ), i ≤ span B →
      word (wordX (translate v B)) (wordY (translate v B)) ℓ i =
        word (wordX B) (wordY B) ℓ i := by
    intro ℓ i hi
    cases ℓ
    · exact wordX_translate hB v hi
    · exact wordY_translate hB v hi
  ext ⟨ℓ, r⟩
  simp only [diagramVariesSet, mem_variesSet, hsp]
  refine and_congr_right fun _ => ?_
  unfold Varies
  constructor
  · rintro ⟨i, hi, j, hj, h1, h2, h3⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact ⟨i, hi, j, hj, h1, h2, by rwa [hw ℓ i (by omega), hw ℓ j (by omega)] at h3⟩
  · rintro ⟨i, hi, j, hj, h1, h2, h3⟩
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    exact ⟨i, hi, j, hj, h1, h2, by rwa [← hw ℓ i (by omega), ← hw ℓ j (by omega)] at h3⟩

/-- **At most two varying residues for every diagram that is a translate of the parent of a
proper legal chart** (the form in which the source board `PF.cells` of a chart enters). -/
theorem varies_le_two_of_chartOf {p : ℕ} {χ : Chart} (hχ : IsProperLegalOfPitch χ p)
    {F B : Diagram} (hF : χ.IsChartOf F) (hB : IsConnectedSkew B) (v : ℤ × ℤ)
    (hFB : F = translate v B) : (diagramVariesSet B p).card ≤ 2 := by
  obtain ⟨u, hu⟩ := hF
  have hC : IsConnectedSkew χ.parent := hχ.1.2.2.2.isConnectedSkew_compose hχ.1.1
  have h1 := diagramVariesSet_translate hC u p
  have h2 := diagramVariesSet_translate hB v p
  rw [← hu] at h1
  rw [← hFB] at h2
  rw [← h2, h1]
  exact varies_le_two_chart hχ

/-! ### Non-vacuity

The chart figure `domino ∘_ω E` (pitch `3`, width `2`) is a proper legal chart of pitch `3`, so
the hypothesis of `varies_le_two_chart` is satisfiable. -/

example : IsProperLegalOfPitch (⟨domino, chartFigureInner⟩ : Chart) 3 := by
  refine ⟨?_, by decide +kernel⟩
  unfold Chart.IsProperLegal
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  exact (by decide : MarkedInner.IsLegal chartFigureInner)

end SkewRestorationClock.Operators
