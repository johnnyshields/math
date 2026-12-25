/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-tensor/lean/SkewRestorationTensor/ChartWordBounds.lean (cited tensor)
import SkewRestorationTensor.DivisorWordBounds
import SkewRestorationTensor.WindowWords

/-!
# Chart words and first-window bounds

First-window tests pass from a proper chart to its literal inner in both readings.
The coding of legal charts supplies whole-word first-period upper bounds, including the caps.
These are components of `lem:divisor-test`.
-/

namespace SkewRestorationTensor

open SkewGluing SkewRestorationClock.Words

/-- The number of first-window seats is the width plus the terminal height. -/
theorem card_firstSeats_eq_height {B : Diagram} {g : ℕ}
    (hB : IsConnectedSkew B) (hg : 0 < g) (hspan : g ≤ span B + 1) :
    ((firstSeats B g).card : ℤ) = (g : ℤ) + heightB B (g - 1) := by
  classical
  have hsum :
      ((firstSeats B g).card : ℤ) =
        ∑ a ∈ seatUniverse g, support (wordX B) (wordY B) a.1 a.2 := by
    change (((seatUniverse g).filter fun a =>
      support (wordX B) (wordY B) a.1 a.2 = 1).card : ℤ) = _
    rw [← Finset.sum_boole (fun a : Label × ℕ =>
      support (wordX B) (wordY B) a.1 a.2 = 1) (seatUniverse g)]
    apply Finset.sum_congr rfl
    intro a ha
    have har : a.2 < g := by simpa [seatUniverse] using ha
    have habin := support_binary (closedWord_wordX_wordY hB) a.1 (by omega : a.2 ≤ span B)
    rcases habin with hzero | hone
    · simp [hzero]
    · simp [hone]
  rw [hsum]
  have hsplit :
      (∑ a ∈ seatUniverse g, support (wordX B) (wordY B) a.1 a.2) =
        ∑ r ∈ Finset.range g, (1 + (wordY B r - wordX B r)) := by
    rw [seatUniverse, Finset.sum_product, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Label.sum_univ]
    simp only [support]
    ring
  rw [hsplit]
  simp only [Finset.sum_add_distrib]
  have hg' : g - 1 + 1 = g := Nat.sub_add_cancel (by omega)
  simp [heightB, wordHeight, hg']

/-- A proper chart has exactly `g + 1` occupied seats in its first `g` sites. -/
theorem chart_firstSeats_card {B : Diagram} {χ : Chart} {g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = g) : (firstSeats B g).card = g + 1 := by
  obtain ⟨_, hg, hM, hw, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hgspan : g ≤ span B + 1 := by
    have hm := Nat.mul_le_mul_right g hM
    omega
  have hfacts := chart_facts hB hχ hch hper rfl hg hM hw hN
  have hzero : heightB χ.D 0 = 1 := by
    simp [heightB, wordHeight_zero, wordY_zero, wordX_zero]
  have hsample := hfacts.2.2.2.2 0 (by omega)
  have hcut : heightB B (g - 1) = 1 := by
    simpa only [zero_mul, zero_add, one_mul, hzero] using
      (hsample.1.trans hsample.2.1).symm
  have hcount := card_firstSeats_eq_height hB (by omega : 0 < g) hgspan
  rw [hcut] at hcount
  exact_mod_cast hcount

/-- The first-`g` seat count holds in both readings of a proper chart. -/
theorem chart_firstSeats_card_both {B : Diagram} {χ : Chart} {g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = g) :
    (firstSeats B g).card = g + 1 ∧ (firstSeats (rotate B) g).card = g + 1 := by
  have hperR : χ.rotate.period = g := by
    change χ.ω.rotate.period = g
    rw [MarkedInner.period_rotate]
    exact hper
  exact ⟨chart_firstSeats_card hB hχ hch hper,
    chart_firstSeats_card (isConnectedSkew_rotate hB) hχ.rotate
      (TwoRoots.chart_rotate hχ hch) hperR⟩

/-- Equal closed words give equal labeled support at the same site. -/
theorem support_eq_of_words {A B : Diagram} {k : ℕ}
    (h : wordX A k = wordX B k ∧ wordY A k = wordY B k) (l : Label) :
    support (wordX A) (wordY A) l k = support (wordX B) (wordY B) l k := by
  cases l <;> simp [support, h.1, h.2]

/-- A proper chart and its inner have equal support labels on the first period in both readings. -/
theorem chart_inner_first_support {B : Diagram} {χ : Chart} {p M w : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (l : Label) {k : ℕ} (hk : k < p) :
    support (wordX χ.ω.E) (wordY χ.ω.E) l k = support (wordX B) (wordY B) l k ∧
    support (wordX (rotate χ.ω.E)) (wordY (rotate χ.ω.E)) l k =
      support (wordX (rotate B)) (wordY (rotate B)) l k := by
  exact ⟨support_eq_of_words (chart_inner_first_window hB hχ hch hper hwid hp hM hw hN hk) l,
    support_eq_of_words (chart_inner_turned_window hB hχ hch hper hwid hp hM hw hN hk) l⟩

/-- The first-`g` seat sets agree for a chart and its inner in both readings. -/
theorem chart_inner_firstSeats {B : Diagram} {χ : Chart} {p M w g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hgp : g ≤ p) :
    firstSeats χ.ω.E g = firstSeats B g ∧
      firstSeats (rotate χ.ω.E) g = firstSeats (rotate B) g := by
  constructor <;> ext ⟨l, r⟩
  all_goals simp only [firstSeats, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
    Finset.mem_range, true_and]
  all_goals by_cases hr : r < g
  · have he := chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l (by omega : r < p)
    simp [hr, he.1]
  · simp [hr]
  · have he := chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l (by omega : r < p)
    simp [hr, he.2]
  · simp [hr]

/-- A two-reading first-period divisor test passes from a chart to its literal inner. -/
theorem chart_first_test_to_inner {B : Diagram} {χ : Chart} {p M w g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hg : 0 < g) (hgp : g ≤ p)
    (hfirst : ∀ l k, k < p → k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g))
    (hfirstR : ∀ l k, k < p → k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % g)) :
    (∀ l k, k < p → k ≤ span χ.ω.E →
      support (wordX χ.ω.E) (wordY χ.ω.E) l k ≤
        support (wordX χ.ω.E) (wordY χ.ω.E) l (k % g)) ∧
    (∀ l k, k < p → k ≤ span (rotate χ.ω.E) →
      support (wordX (rotate χ.ω.E)) (wordY (rotate χ.ω.E)) l k ≤
        support (wordX (rotate χ.ω.E)) (wordY (rotate χ.ω.E)) l (k % g)) := by
  have hpB : p ≤ span B := by
    have hm := Nat.mul_le_mul_right p hM
    omega
  constructor
  · intro l k hk _
    have hr : k % g < p := by have := Nat.mod_lt k hg; omega
    have h1 := (chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l hk).1
    have h2 := (chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l hr).1
    rw [h1, h2]
    exact hfirst l k hk (by omega)
  · intro l k hk _
    have hr : k % g < p := by have := Nat.mod_lt k hg; omega
    have h1 := (chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l hk).2
    have h2 := (chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l hr).2
    rw [h1, h2]
    exact hfirstR l k hk (by rw [span_rotate]; omega)

/-- Periodicity off a hole identifies any positive internal phase with its first occurrence. -/
theorem periodExcept_eq_first {N p k : ℕ} {S : Finset ℤ} {f : ℤ → ℤ}
    (hp : 0 < p) (hk : k < N) (hr : 0 < k % p)
    (hper : PeriodWords.PeriodExcept (N - 1) p S f)
    (hS : ((k % p : ℕ) : ℤ) ∉ S) :
    f (k : ℤ) = f ((k % p : ℕ) : ℤ) := by
  have hN : 0 < N := by omega
  have hcastN : ((N - 1 : ℕ) : ℤ) = (N : ℤ) - 1 := by omega
  have hstep : ∀ x : ℤ, 1 ≤ x → x + p ≤ (N : ℤ) - 1 → x % (p : ℤ) ∉ S →
      f x = f (x + p) := by
    intro x hx hxN hxS
    apply hper x _ hxS
    rw [Finset.mem_Icc, hcastN]
    omega
  have hre : k % p + (k / p) * p = k := by
    simpa [Nat.mul_comm] using Nat.mod_add_div k p
  have hreZ : ((k % p : ℕ) : ℤ) + ((k / p : ℕ) : ℤ) * p = k := by
    exact_mod_cast hre
  have hrp : ((k % p : ℕ) : ℤ) % (p : ℤ) = k % p := by
    exact_mod_cast Nat.mod_eq_of_lt (Nat.mod_lt k hp)
  have h := chain_up f (f := (p : ℤ)) (N := (N : ℤ)) (S := S) (by omega) hstep
    (k / p) ((k % p : ℕ) : ℤ) (by omega) (by rw [hrp]; exact hS) (by rw [hreZ]; omega)
  rwa [hreZ] at h

/-- The initial copy of every labeled port has support one. -/
theorem initial_port_support {ω : MarkedInner} {D : Diagram} {p s t : ℕ}
    (hω : ω.IsLegal) (hD : IsConnectedSkew D) (hp : ω.period = p)
    (hph : ω.HasPhases s t) {l : Label} {r : ℕ}
    (hport : (l, r) ∈ portSlots ω.case s t) :
    support (wordX (ω.compose D)) (wordY (ω.compose D)) l r = 1 := by
  have h0 := compose_ports_words hω hp hph hD (j := 0) (by omega)
  simp only [wordX_zero, wordY_zero] at h0
  cases hc : ω.case <;>
    simp only [hc, PortEquations, zero_mul, zero_add, sub_self, sub_zero] at h0 <;>
    simp only [hc, portSlots, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hport
  all_goals rcases hport with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all [support]

/-- A nonport labeled residue is not a hole in its corresponding boundary word. -/
theorem nonport_not_hole (cs : AttachCase) (s t r : ℕ) (l : Label)
    (h : (l, r) ∉ portSlots cs s t) :
    match l with
    | .X => (r : ℤ) ∉ holesB cs s t
    | .Y => (r : ℤ) ∉ holesA cs s t := by
  cases cs <;> cases l <;> simp [portSlots, holesA, holesB] at h ⊢ <;> tauto

/-- The closed word of a proper chart parent is bounded by its first period. -/
theorem chart_parent_first_period_upper {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hper : χ.period = p) :
    ∀ l k, k ≤ span χ.parent →
      support (wordX χ.parent) (wordY χ.parent) l k ≤
        support (wordX χ.parent) (wordY χ.parent) l (k % p) := by
  let P := χ.ω.compose χ.D
  have hP : IsConnectedSkew P := hχ.2.2.2.isConnectedSkew_compose hχ.1
  obtain ⟨_, hp, _, _, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hp0 : 0 < p := by omega
  have hpω : χ.ω.period = (p : ℤ) := hper
  obtain ⟨s0, t0, hph0⟩ := MarkedInner.IsLegal.exists_hasPhases hχ.2.2.2
  obtain ⟨⟨hs0, _, ht0, _⟩, _, _, _, _, _⟩ := MarkedInner.HasPhases.facts hχ.2.2.2 hph0
  obtain ⟨s, rfl⟩ := Int.eq_ofNat_of_zero_le hs0
  obtain ⟨t, rfl⟩ := Int.eq_ofNat_of_zero_le ht0
  obtain ⟨hA, hX⟩ := hχ.2.2.2.periodExcept_both hph0 hχ.1
  rw [hpω, Int.toNat_natCast] at hA hX
  change ∀ l k, k ≤ span P →
    support (wordX P) (wordY P) l k ≤ support (wordX P) (wordY P) l (k % p)
  intro l k hk
  have hr : k % p < p := Nat.mod_lt _ hp0
  have hrN : k % p ≤ span P := by have := Nat.mod_le k p; omega
  have hbin := support_binary (closedWord_wordX_wordY hP) l hk
  have hbinR := support_binary (closedWord_wordX_wordY hP) l hrN
  by_cases hr0 : k % p = 0
  · have hfirst : support (wordX P) (wordY P) l (k % p) = 1 := by
      rw [hr0]
      cases l <;> simp [support, wordX_zero, wordY_zero]
    omega
  by_cases hcap : k = span P
  · have hlast : support (wordX P) (wordY P) l k = 0 := by
      rw [hcap]
      cases l <;> simp [support, wordX_span hP, wordY_span hP]
    omega
  by_cases hport : (l, k % p) ∈ portSlots χ.ω.case s t
  · have hfirst : support (wordX P) (wordY P) l (k % p) = 1 :=
      initial_port_support hχ.2.2.2 hχ.1 hpω hph0 hport
    omega
  · have hklt : k < span P := by omega
    have hkpos : 1 ≤ k := by have := Nat.mod_le k p; omega
    have hrpos : 1 ≤ k % p := by omega
    have hrlt : k % p < span P := lt_of_le_of_lt (Nat.mod_le k p) hklt
    have hh := nonport_not_hole χ.ω.case s t (k % p) l hport
    cases l
    · have he := periodExcept_eq_first (N := span P) (p := p) (k := k) hp0 hklt
        (by omega) hX hh
      rw [wordB_eq_wordX hkpos hklt, wordB_eq_wordX hrpos hrlt] at he
      simp [support, he]
    · have he := periodExcept_eq_first (N := span P) (p := p) (k := k) hp0 hklt
        (by omega) hA hh
      rw [wordA_eq_wordY hkpos hklt, wordA_eq_wordY hrpos hrlt] at he
      simp [support, he]

/-- Any proper chart has the first-period upper bound, in both readings. -/
theorem chart_first_period_upper {B : Diagram} {χ : Chart} {p : ℕ}
    (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B) (hper : χ.period = p) :
    (∀ l k, k ≤ span B →
      support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate B) →
      support (wordX (rotate B)) (wordY (rotate B)) l k ≤
        support (wordX (rotate B)) (wordY (rotate B)) l (k % p)) := by
  have forward {F : Diagram} {ψ : Chart} (hψ : ψ.IsProperLegal) (hF : ψ.IsChartOf F)
      (hpψ : ψ.period = p) :
      ∀ l k, k ≤ span F →
        support (wordX F) (wordY F) l k ≤ support (wordX F) (wordY F) l (k % p) := by
    obtain ⟨u, hu⟩ := hF
    have hP : IsConnectedSkew ψ.parent := hψ.2.2.2.isConnectedSkew_compose hψ.1
    intro l k hk
    have hkP : k ≤ span ψ.parent := by rw [hu, span_translate] at hk; exact hk
    have hrP : k % p ≤ span ψ.parent := (Nat.mod_le k p).trans hkP
    have h := chart_parent_first_period_upper hψ hpψ l k hkP
    rw [hu]
    cases l <;>
      simp only [support, wordX_translate hP u hkP, wordY_translate hP u hkP,
        wordX_translate hP u hrP, wordY_translate hP u hrP] at h ⊢ <;> exact h
  have hperR : χ.rotate.period = p := by
    change χ.ω.rotate.period = p
    rw [MarkedInner.period_rotate]
    exact hper
  exact ⟨forward hχ hch hper, forward hχ.rotate (TwoRoots.chart_rotate hχ hch) hperR⟩

/-- The one-copy inner inherits the first-period upper bound, including its terminal cap. -/
theorem chart_inner_first_period_upper {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) :
    ∀ l k, k ≤ span χ.ω.E →
      support (wordX χ.ω.E) (wordY χ.ω.E) l k ≤
        support (wordX χ.ω.E) (wordY χ.ω.E) l (k % p) := by
  obtain ⟨_, hp, hM, hw, _, _, hE, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hbound := (chart_first_period_upper hχ hch hper).1
  intro l k hk
  by_cases hkp : k < p
  · rw [Nat.mod_eq_of_lt hkp]
  · have hp0 : 0 < p := by omega
    have hr : k % p < p := Nat.mod_lt k hp0
    have hMprod : (span χ.D - 1) * p + p = span χ.D * p := by
      have hm : span χ.D - 1 + 1 = span χ.D := Nat.sub_add_cancel (by omega)
      calc
        (span χ.D - 1) * p + p = (span χ.D - 1 + 1) * p := by ring
        _ = span χ.D * p := by rw [hm]
    have hj : (span χ.D - 1) * p + k ≤ span B := by
      rw [hN, ← hMprod]
      omega
    have hmod : ((span χ.D - 1) * p + k) % p = k % p := by
      simp [Nat.add_mod]
    have hwords := chart_inner_words hB hχ hch hper rfl hp hM hw hN k (by omega)
    simp only [innerSel_ge (by omega : p ≤ k)] at hwords
    have he : support (wordX χ.ω.E) (wordY χ.ω.E) l k =
        support (wordX B) (wordY B) l ((span χ.D - 1) * p + k) := by
      cases l <;> simp [support, hwords.1, hwords.2]
    have hrword := (chart_inner_first_support hB hχ hch hper rfl hp hM hw hN l hr).1
    rw [he, hrword]
    have h := hbound l ((span χ.D - 1) * p + k) hj
    rw [hmod] at h
    exact h

/-- The first-`g` upper bound throughout the first `p` closed-word sites. -/
def FirstPeriodTest (B : Diagram) (p g : ℕ) : Prop :=
  ∀ l k, k < p → k ≤ span B →
    support (wordX B) (wordY B) l k ≤ support (wordX B) (wordY B) l (k % g)

/-- The two-reading seat count and first-window criterion of `lem:divisor-test`. -/
def DivisorWindowTest (B : Diagram) (p g : ℕ) : Prop :=
  (firstSeats B g).card = g + 1 ∧ (firstSeats (rotate B) g).card = g + 1 ∧
    FirstPeriodTest B p g ∧ FirstPeriodTest (rotate B) p g

/-- A proper pitch-`g` chart supplies the two-reading word criterion for every window length. -/
theorem divisorWindowTest_of_chart {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = g) : DivisorWindowTest B p g := by
  obtain ⟨hcard, hcardR⟩ := chart_firstSeats_card_both hB hχ hch hper
  obtain ⟨hupper, hupperR⟩ := chart_first_period_upper hχ hch hper
  exact ⟨hcard, hcardR, fun l k _ hk => hupper l k hk,
    fun l k _ hk => hupperR l k hk⟩

/-- Matching first-window supports transport the first-period test in either direction. -/
theorem firstPeriodTest_iff_of_support {A B : Diagram} {p g : ℕ}
    (hg : 0 < g) (hgp : g ≤ p) (hA : p ≤ span A) (hB : p ≤ span B)
    (heq : ∀ l k, k < p →
      support (wordX A) (wordY A) l k = support (wordX B) (wordY B) l k) :
    FirstPeriodTest A p g ↔ FirstPeriodTest B p g := by
  constructor
  · intro h l k hk _
    have hr : k % g < p := by have := Nat.mod_lt k hg; omega
    rw [← heq l k hk, ← heq l (k % g) hr]
    exact h l k hk (by omega)
  · intro h l k hk _
    have hr : k % g < p := by have := Nat.mod_lt k hg; omega
    rw [heq l k hk, heq l (k % g) hr]
    exact h l k hk (by omega)

/-- The two-reading word criterion agrees for a chart and its literal inner. -/
theorem divisorWindowTest_inner_iff {B : Diagram} {χ : Chart} {p M w g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hwid : χ.ω.width = w)
    (hp : 2 ≤ p) (hM : 2 ≤ M) (hw : w < p) (hN : span B = M * p + w)
    (hg : 0 < g) (hgp : g ≤ p) :
    DivisorWindowTest χ.ω.E p g ↔ DivisorWindowTest B p g := by
  have hseats := chart_inner_firstSeats hB hχ hch hper hwid hp hM hw hN hgp
  have hEsp : p ≤ span χ.ω.E := by
    have he := (chart_facts hB hχ hch hper hwid hp hM hw hN).2.1
    omega
  have hBsp : p ≤ span B := by
    have hm := Nat.mul_le_mul_right p hM
    omega
  have heq : ∀ l k, k < p →
      support (wordX χ.ω.E) (wordY χ.ω.E) l k = support (wordX B) (wordY B) l k :=
    fun l k hk => (chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l hk).1
  have heqR : ∀ l k, k < p →
      support (wordX (rotate χ.ω.E)) (wordY (rotate χ.ω.E)) l k =
        support (wordX (rotate B)) (wordY (rotate B)) l k :=
    fun l k hk => (chart_inner_first_support hB hχ hch hper hwid hp hM hw hN l hk).2
  have ht := firstPeriodTest_iff_of_support hg hgp hEsp hBsp heq
  have htR := firstPeriodTest_iff_of_support hg hgp
    (by rw [span_rotate]; exact hEsp) (by rw [span_rotate]; exact hBsp) heqR
  simp only [DivisorWindowTest, hseats.1, hseats.2, ht, htR]

/-- A proper chart's one-copy inner has the first-period bound in both readings. -/
theorem chart_inner_first_period_upper_both {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) :
    (∀ l k, k ≤ span χ.ω.E →
      support (wordX χ.ω.E) (wordY χ.ω.E) l k ≤
        support (wordX χ.ω.E) (wordY χ.ω.E) l (k % p)) ∧
    (∀ l k, k ≤ span (rotate χ.ω.E) →
      support (wordX (rotate χ.ω.E)) (wordY (rotate χ.ω.E)) l k ≤
        support (wordX (rotate χ.ω.E)) (wordY (rotate χ.ω.E)) l (k % p)) := by
  have hperR : χ.rotate.period = p := by
    change χ.ω.rotate.period = p
    rw [MarkedInner.period_rotate]
    exact hper
  exact ⟨chart_inner_first_period_upper hB hχ hch hper,
    chart_inner_first_period_upper (isConnectedSkew_rotate hB) hχ.rotate
      (TwoRoots.chart_rotate hχ hch) hperR⟩

/-- Existence of a proper legal chart with a prescribed pitch. -/
def HasProperPitch (B : Diagram) (g : ℕ) : Prop :=
  ∃ χ : Chart, χ.IsProperLegal ∧ χ.IsChartOf B ∧ χ.period = g

/-- The word criterion produces a divisor-pitch chart of the parent. -/
theorem properPitch_of_divisorWindowTest {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p)
    (htest : DivisorWindowTest B p g) : HasProperPitch B g := by
  obtain ⟨_, hp, hM, _, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hspan : 2 * g ≤ span B := by
    have h2 := two_periods_of_proper_divisor (by omega : 0 < g) hgp hdiv
    have hm := Nat.mul_le_mul_right p hM
    omega
  obtain ⟨hcard, hcardR, hfirst, hfirstR⟩ := htest
  obtain ⟨hperiod, hperiodR⟩ := chart_first_period_upper hχ hch hper
  obtain ⟨ψ, hψ, hψB, hψp, -⟩ :=
    divisor_chart_of_two_reading_bounds hB (by omega) hg hspan hdiv hcard hcardR
      hperiod hfirst hperiodR hfirstR
  exact ⟨ψ, hψ, hψB, hψp⟩

/-- On the parent, a proper divisor pitch is equivalent to the two-reading word criterion. -/
theorem properPitch_iff_divisorWindowTest {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    HasProperPitch B g ↔ DivisorWindowTest B p g := by
  constructor
  · rintro ⟨ψ, hψ, hψB, hψp⟩
    exact divisorWindowTest_of_chart hB hψ hψB hψp
  · exact properPitch_of_divisorWindowTest hB hχ hch hper hg hgp hdiv

/-- On the one-copy inner, the same word criterion is equivalent to a proper divisor pitch. -/
theorem inner_properPitch_iff_divisorWindowTest {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    HasProperPitch χ.ω.E g ↔ DivisorWindowTest χ.ω.E p g := by
  have hE : IsConnectedSkew χ.ω.E := hχ.2.2.2.1.1
  constructor
  · rintro ⟨ψ, hψ, hψE, hψp⟩
    exact divisorWindowTest_of_chart hE hψ hψE hψp
  · rintro ⟨hcard, hcardR, hfirst, hfirstR⟩
    have hEspan := (chart_numerics hper.symm hχ).2.2.2.2.2.2.1
    obtain ⟨hperiod, hperiodR⟩ := chart_inner_first_period_upper_both hB hχ hch hper
    obtain ⟨ψ, hψ, hψE, hψp, -⟩ :=
      one_copy_chart_of_two_reading_bounds hE hg hgp hdiv hEspan hcard hcardR
        hperiod hfirst hperiodR hfirstR
    exact ⟨ψ, hψ, hψE, hψp⟩

/-- Proper divisor pitches occur on a chart parent exactly when they occur on its inner. -/
theorem properPitch_parent_iff_inner {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    HasProperPitch B g ↔ HasProperPitch χ.ω.E g := by
  obtain ⟨_, hp, hM, hw, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have ht := divisorWindowTest_inner_iff hB hχ hch hper rfl hp hM hw hN (by omega)
    (by omega : g ≤ p)
  exact (properPitch_iff_divisorWindowTest hB hχ hch hper hg hgp hdiv).trans
    (ht.symm.trans (inner_properPitch_iff_divisorWindowTest hB hχ hch hper hg hgp hdiv).symm)

/-- Divisor-pitch existence, its word test, and uniqueness of the smaller inner. -/
theorem divisor_test_words {B : Diagram} {χ : Chart} {p g : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) (hg : 2 ≤ g) (hgp : g < p) (hdiv : g ∣ p) :
    (HasProperPitch B g ↔ DivisorWindowTest B p g) ∧
    (HasProperPitch B g ↔ HasProperPitch χ.ω.E g) ∧
    (∀ ψ ξ : Chart, ψ.IsProperLegal → ψ.IsChartOf B → ψ.period = g →
      ξ.IsProperLegal → ξ.IsChartOf χ.ω.E → ξ.period = g →
      ∃ v, ξ.ω.E = translate v ψ.ω.E) := by
  refine ⟨properPitch_iff_divisorWindowTest hB hχ hch hper hg hgp hdiv,
    properPitch_parent_iff_inner hB hχ hch hper hg hgp hdiv, ?_⟩
  intro ψ ξ hψ hψB hψg hξ hξE hξg
  exact divisor_chart_inners_translate hB hχ hch hper hψ hψB hψg hξ hξE hξg hg hgp hdiv

/-- A supplied proper chart has at most two varying labeled residues. The two upper
bounds give a lower bound in the forward word by reflecting and complementing. -/
theorem chart_at_most_two_slots {B : Diagram} {χ : Chart} {p : ℕ}
    (hB : IsConnectedSkew B) (hχ : χ.IsProperLegal) (hch : χ.IsChartOf B)
    (hper : χ.period = p) : (diagramVariesSet B p).card ≤ 2 := by
  obtain ⟨_, hp, hM, _, _, _, _, _⟩ := chart_numerics hper.symm hχ
  have hN := (chart_numerics_of_isChartOf hper.symm hχ hch).1
  have hSpan : p ≤ span B + 1 := by
    have := Nat.mul_le_mul_right p hM
    omega
  obtain ⟨hcard, hcardR⟩ := chart_firstSeats_card_both hB hχ hch hper
  obtain ⟨hupper, hupperR⟩ := chart_first_period_upper hχ hch hper
  have step (X Y : ℕ → ℤ) (l : Label) (k : ℕ) (hk : k < p) :
      support X Y l k ≤ support X Y l (k % p) := by rw [Nat.mod_eq_of_lt hk]
  obtain ⟨hhi, hlo⟩ := two_reading_seat_bounds hB (by omega) (by omega) hSpan (dvd_rfl)
    hupper (fun l k hk _ => step _ _ l k hk) hupperR (fun l k hk _ => step _ _ l k hk)
  apply varying_residues_le_two_of_bounds hB (by omega) hSpan (firstSeats B p)
    (reverseLowerSeats B p) hcard (card_reverseLowerSeats (by omega) hSpan hcardR) _ hlo hhi
  intro a ha
  simpa [seatUniverse] using (Finset.mem_sdiff.mp ha).1

end SkewRestorationTensor
