/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/WordsPorts.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Bounds
import SkewRestorationClock.Ribbon.CapTable

/-!
# The variable slots and the heads of a composite strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Composition from the closed boundary words»
(`eq:ports`) and «Inputs of a marked strip» (`eq:signals`, `lem:strip`): "The two variable
positions, called ports, are ordered by the support bits `y_j, 1 - x_j` of the outer", and the
heads of the strip `R ∘_ω E` of a row outer `R`.

Setting: `ω` legal of period `p ≥ 2` with phases `(s, t)`, width `w = ω.width`, `R` a connected
row outer of span `N` (`hRrow`: the column word vanishes at `1, …, N`), `A` any connected outer.

* `diagramVariesSet_compose_subset`, `card_diagramVariesSet_compose_le`: the varying labeled
  residues of `ω ∘ A` lie among the two variable slots `portSlots`, so there are at most two
  (the hypothesis `hV` of `capTable_of_diagram`, `prop_two_slots`).
* `wordX_row_eq_zero`: the row word of a row outer vanishes below its span.  With `hRrow` the
  port bits of the strip at the block `a`, `1 ≤ a < N`, are `x_a = y_a = 0`
  (`strip_portEquations_neutral`).
* `compose_head_eq`: the head `[j p, j p + w]` of the words of `ω ∘ A` at the block `j ≤ span A` is
  the head of the block `0` with the two slots reset to the outer bits `(x_j, y_j)`.
* `strip_heads`: with `(Rb, Cb)` the base lists, the head of the strip at the block `0` is
  `slotHead … 0 1` (the initial cap of `eq:cap-table`) and at each block `1 ≤ a < N` it is
  `slotHead … 0 0` (a neutral head).  `headLists_zero_compose_eq`: the head at the block `0` is the
  same for every connected outer.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Ribbon

variable {ω : MarkedInner} {s t p : ℕ}

/-- The width of a legal mark is below its period. -/
theorem width_lt_of_legal (hω : ω.IsLegal) (hp : ω.period = p) : ω.width < p := by
  have := hω.2.2.1.2
  have : (ω.width : ℤ) < p := by rw [← hp]; exact this
  exact_mod_cast this

/-- The phases of a legal mark lie in the head, and are distinct in the mixed cases. -/
theorem phases_le (hω : ω.IsLegal) (hph : ω.HasPhases s t) :
    s ≤ ω.width ∧ t ≤ ω.width ∧ (s ≠ t ∨ ¬ ω.case.IsMixed) := by
  obtain ⟨⟨-, hs1, -, ht1⟩, -, -, hmix, -, -⟩ := MarkedInner.HasPhases.facts hω hph
  have e : (ω.widthZ : ℤ) = (ω.width : ℤ) := rfl
  refine ⟨by omega, by omega, ?_⟩
  by_cases hm : ω.case.IsMixed
  · left; exact_mod_cast hmix hm
  · right; exact hm

theorem card_portSlots_le (cs : AttachCase) (s t : ℕ) : (portSlots cs s t).card ≤ 2 := by
  cases cs <;> simp only [portSlots] <;> exact Finset.card_le_two

/-- **The varying labeled residues of a composite are among its two variable slots.** -/
theorem diagramVariesSet_compose_subset (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) :
    diagramVariesSet (ω.compose A) p ⊆ portSlots ω.case s t := by
  rintro ⟨ℓ, r⟩ ha
  unfold diagramVariesSet at ha
  rw [mem_variesSet] at ha
  obtain ⟨hr, hv⟩ := ha
  by_contra hport
  rw [varies_iff_support] at hv
  obtain ⟨i, hi, j, hj, hir, hjr, hne⟩ := hv
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact hne (support_compose_class hω hp hf hph hA (by omega) (by omega) (hir.trans hjr.symm) ℓ
    (by rw [hir]; exact hport))

/-- **At most two labeled residues vary** on the words of a composite (`hV` of
`capTable_of_diagram`). -/
theorem card_diagramVariesSet_compose_le (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) :
    (diagramVariesSet (ω.compose A) p).card ≤ 2 :=
  (Finset.card_le_card (diagramVariesSet_compose_subset hω hp hf hph hA)).trans
    (card_portSlots_le _ _ _)

/-- **The row word of a row outer vanishes below its span.** -/
theorem wordX_row_eq_zero {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ} (ha1 : 1 ≤ a) (haN : a < N) :
    wordX R a = 0 := by
  have h1 := heightB_row hR hspR hRrow (j := a) haN
  have h0 := heightB_row hR hspR hRrow (j := a - 1) (by omega)
  have hy := hRrow a ha1 (by omega)
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  have hb : b + 1 - 1 = b := by omega
  rw [hb] at h0
  unfold heightB wordHeight at h1 h0
  rw [Finset.sum_range_succ] at h1
  omega

/-- **The port bits of the strip at an internal block are `x_a = y_a = 0`.** -/
theorem strip_portEquations_neutral (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {a : ℕ} (ha1 : 1 ≤ a) (haN : a < N) :
    PortEquations ω.case (wordX (ω.compose R)) (wordY (ω.compose R)) p s t a 0 0 := by
  have h := compose_ports_words hω hp hph hR (j := a) (by omega)
  rwa [wordX_row_eq_zero hR hspR hRrow ha1 haN, hRrow a ha1 (by omega)] at h

/-- The port bits of any connected outer at the block `0` are `(x_0, y_0) = (0, 1)`. -/
theorem compose_portEquations_zero (hω : ω.IsLegal) (hp : ω.period = p) (hph : ω.HasPhases s t)
    {A : Diagram} (hA : IsConnectedSkew A) :
    PortEquations ω.case (wordX (ω.compose A)) (wordY (ω.compose A)) p s t 0 0 1 := by
  have h := compose_ports_words hω hp hph hA (j := 0) (Nat.zero_le _)
  rwa [wordX_zero, wordY_zero] at h

/-- The entries of the words of a composite at the nonslot phases of the block `j` repeat those of
the block `0`. -/
theorem compose_head_rep (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj : j ≤ span A) :
    ∀ r, r ≤ ω.width →
      (r ∉ rowSlots ω.case s t →
        wordX (ω.compose A) (j * p + r) = wordX (ω.compose A) r) ∧
      (r ∉ colSlots ω.case s t →
        wordY (ω.compose A) (j * p + r) = wordY (ω.compose A) r) := by
  intro r hr
  have hw := width_lt_of_legal hω hp
  have hsp := span_compose_nat hω hp hA
  have hjp : j * p ≤ span A * p := Nat.mul_le_mul_right p hj
  have hmod : (j * p + r) % p = r % p := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right]
  have hrp : r % p = r := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hrs
    have hport : (Label.X, (j * p + r) % p) ∉ portSlots ω.case s t := by
      rw [hmod, hrp]; rwa [← mem_rowSlots_iff]
    have := support_compose_class hω hp hf hph hA (k := j * p + r) (k' := r) (by omega)
      (by omega) hmod Label.X hport
    simp only [support] at this
    omega
  · intro hrs
    have hport : (Label.Y, (j * p + r) % p) ∉ portSlots ω.case s t := by
      rw [hmod, hrp]; rwa [← mem_colSlots_iff]
    have := support_compose_class hω hp hf hph hA (k := j * p + r) (k' := r) (by omega)
      (by omega) hmod Label.Y hport
    simpa only [support] using this

/-- **The head of a block of a composite** is the head of the block `0` with the two slots reset
to the outer bits `(x_j, y_j)` (`eq:ports`). -/
theorem compose_head_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A : Diagram} (hA : IsConnectedSkew A) {j : ℕ} (hj : j ≤ span A) :
    headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width j =
      slotHead ω.case s t (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).1
        (headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0).2
        (wordX A j) (wordY A j) := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  exact blockHead_eq hs ht hst (compose_head_rep hω hp hf hph hA hj)
    (compose_ports_words hω hp hph hA hj)

/-- The head of the block `0` of the words of a composite does not depend on the outer. -/
theorem headLists_zero_compose_eq (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) :
    headLists (wordX (ω.compose A)) (wordY (ω.compose A)) p ω.width 0 =
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0 := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  have hw := width_lt_of_legal hω hp
  have hpA := Words.span_pos hA
  have hpR := Words.span_pos hR
  have hval := fun (B : Diagram) (hB : IsConnectedSkew B) =>
    portEquations_val (X := wordX (ω.compose B)) (Y := wordY (ω.compose B)) (p := p)
      (cs := ω.case) (s := s) (t := t) hst (compose_portEquations_zero hω hp hph hB)
  have key : ∀ r, r ≤ ω.width →
      (wordX (ω.compose A) r = 1 ↔ wordX (ω.compose R) r = 1) ∧
      (wordY (ω.compose A) r = 1 ↔ wordY (ω.compose R) r = 1) := by
    intro r hr
    have hfix : ∀ ℓ, (ℓ, r) ∉ portSlots ω.case s t →
        support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ r =
          support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ r := by
      intro ℓ hport
      have hrp : r % p = r := Nat.mod_eq_of_lt (by omega)
      rcases le_total (span A) (span R) with hle | hle
      · exact support_compose_fixed hω hp hf hph hA hR hle
          (k := r) (by nlinarith) ℓ (by rw [hrp]; exact hport)
      · exact (support_compose_fixed hω hp hf hph hR hA hle
          (k := r) (by nlinarith) ℓ (by rw [hrp]; exact hport)).symm
    constructor
    · by_cases hmem : r ∈ rowSlots ω.case s t
      · have h1 := (hval A hA).1 r hmem
        have h2 := (hval R hR).1 r hmem
        simp only [zero_mul, zero_add] at h1 h2
        exact h1.trans h2.symm
      · have := hfix Label.X (by rwa [← mem_rowSlots_iff])
        simp only [support] at this
        constructor <;> intro h <;> omega
    · by_cases hmem : r ∈ colSlots ω.case s t
      · have h1 := (hval A hA).2 r hmem
        have h2 := (hval R hR).2 r hmem
        simp only [zero_mul, zero_add] at h1 h2
        exact h1.trans h2.symm
      · have := hfix Label.Y (by rwa [← mem_colSlots_iff])
        simp only [support] at this
        rw [this]
  unfold headLists
  simp only [zero_mul, zero_add]
  refine Prod.ext ?_ ?_
  · ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((key r (by omega)).1).mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((key r (by omega)).1).mpr h2⟩
  · ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((key r (by omega)).2).mp h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, ((key r (by omega)).2).mpr h2⟩

/-- **The heads of the strip.**  With `(Rb, Cb)` the base lists (`IsBase`: the head at the outer
bits `(1, 1)`), the head of the strip `R ∘_ω E` at the block `0` is `slotHead … 0 1` (the initial
cap of `eq:cap-table`) and at each internal block `1 ≤ a < N` it is `slotHead … 0 0` (a neutral
head of the table). -/
theorem strip_heads (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {R : Diagram} (hR : IsConnectedSkew R) {N : ℕ} (hspR : span R = N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) :
    ∃ Rb Cb : Finset ℕ, IsBase ω.case s t Rb Cb ∧
      headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0 =
        slotHead ω.case s t Rb Cb 0 1 ∧
      ∀ a, 1 ≤ a → a < N →
        headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width a =
          slotHead ω.case s t Rb Cb 0 0 := by
  obtain ⟨hs, ht, hst⟩ := phases_le hω hph
  set H0 := headLists (wordX (ω.compose R)) (wordY (ω.compose R)) p ω.width 0 with hH0
  refine ⟨(slotHead ω.case s t H0.1 H0.2 1 1).1, (slotHead ω.case s t H0.1 H0.2 1 1).2,
    isBase_slotHead ω.case s t hst, ?_, ?_⟩
  · have hRC : slotHead ω.case s t (slotHead ω.case s t H0.1 H0.2 1 1).1
        (slotHead ω.case s t H0.1 H0.2 1 1).2 = slotHead ω.case s t H0.1 H0.2 := by
      funext x y
      exact slotHead_slotHead ω.case s t _ _ 1 1 x y
    rw [hRC]
    have := compose_head_eq hω hp hf hph hR (j := 0) (Nat.zero_le _)
    rw [wordX_zero, wordY_zero] at this
    exact this
  · intro a ha1 haN
    have hRC : slotHead ω.case s t (slotHead ω.case s t H0.1 H0.2 1 1).1
        (slotHead ω.case s t H0.1 H0.2 1 1).2 = slotHead ω.case s t H0.1 H0.2 := by
      funext x y
      exact slotHead_slotHead ω.case s t _ _ 1 1 x y
    rw [hRC]
    have := compose_head_eq hω hp hf hph hR (j := a) (by omega)
    rw [wordX_row_eq_zero hR hspR hRrow ha1 haN, hRrow a ha1 (by omega)] at this
    exact this

end SkewRestorationClock.Strip
