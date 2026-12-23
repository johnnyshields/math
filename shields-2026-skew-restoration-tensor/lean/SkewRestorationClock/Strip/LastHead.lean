/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Strip/LastHead.lean (InitialCap from window equality: initialCap_of_windows for the source-end cap)
import SkewRestorationClock.Strip.Shape
import SkewRestorationClock.Strip.Band

/-!
# The last head of a composite strip

Formalizes `shields-2026-skew-restoration-clock.tex`, «Inputs of a marked strip» (`sec:windows`,
`lem:strip`): "The correction to the displayed trial input on the final head is `z^{mp} χ_A(c)`
times a low vector", and the value `χ_{A ∘ L} = α_L χ_A(c)`.

Foundations used by `Strip.Chi`.  `diagU_unique`: a series that satisfies the zero conditions of
the strip of a connected diagram `B` through the degree `span B` is `U_B`.  `trial_last`: the value
of the trial signal `G · l(z^p)` at a hole of the last head of `A ∘_ω E` is the port value
`σ_0 χ_A(c)` at the second port and zero elsewhere.

Sorry-free.
-/

namespace SkewRestorationClock.Strip

open SkewGluing SkewRestorationClock.Words SkewRestorationClock.Operators
  SkewRestorationClock.Domino PowerSeries

variable {B : Diagram}

/-- At every position `1 ≤ k ≤ span B` where `Y` vanishes the signal `U_B` vanishes. -/
theorem diagU_eq_zero_of_wordY (hB : IsConnectedSkew B) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ span B)
    (hy : wordY B k = 0) : coeff k (diagU B) = 0 := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hkP : k < Prof.span P + 1 := by omega
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hk0 : (⟨k, hkP⟩ : Fin (Prof.span P + 1)) ≠ 0 := fun e => by
    have := congrArg Fin.val e
    simp at this
    omega
  have hnot : (⟨k, hkP⟩ : Fin (Prof.span P + 1)) ∉ Finset.univ.image (Prof.properCol P) := by
    rw [mem_properCol_iff]
    rintro ⟨h1, -⟩
    rw [← wordY_cellProfile hB k] at h1
    omega
  have := hS.supp _ hk0 hnot
  simpa [diagU] using this

/-- **Uniqueness through the span.**  A series with `v(0) = 1` that vanishes at the positions
`1 ≤ k ≤ span B` with `Y_k = 0`, and whose product with `H` vanishes at the positions `i < span B`
with `X_i = 1`, has the coefficients of `U_B` through degree `span B`. -/
theorem diagU_unique (hB : IsConnectedSkew B) {v : LambdaField⟦X⟧} (hv0 : coeff 0 v = 1)
    (hvY : ∀ k, 1 ≤ k → k ≤ span B → wordY B k = 0 → coeff k v = 0)
    (hvX : ∀ i, i < span B → wordX B i = 1 → coeff i (jtSeries * v) = 0) :
    ∀ k, k ≤ span B → coeff k (diagU B) = coeff k v := by
  set P := (cellProfile B).2 with hP
  have hspan : Prof.span P = span B := span_cellProfile hB
  have hL := Prof.isPaddedInverse_properPaddedInverse P
  have hS := isStripSignal_smul_unitU hL (Prof.properPadded_zero_notMem P)
    (a := (1 : LambdaField)) one_ne_zero
  rw [map_one, one_mul] at hS
  have hcw := closedWord_wordX_wordY hB
  have hcut : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ Prof.span P).card =
      ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
        (i : ℕ) ≤ Prof.span P).card := by
    rw [Finset.filter_true_of_mem (fun i _ => by have := i.2; omega),
      Finset.filter_true_of_mem (fun i _ => by have := i.2; omega),
      Finset.card_image_of_injective _ (Prof.properRow_injective P),
      Finset.card_image_of_injective _ (Prof.properCol_injective P)]
  intro k hk
  have hkP : k < Prof.span P + 1 := by omega
  have key := strip_unique_below (u := diagU B) (v := v) hL (q := Prof.span P) hcut
    (by rw [coeff_zero_diagU B, hv0])
    (fun k hkq hk0 hknot => hS.supp k hk0 hknot)
    (fun k hkq hk0 hknot => by
      refine hvY k (by have : (k : ℕ) ≠ 0 := fun e => hk0 (Fin.ext e); omega) (by omega) ?_
      have hn : ¬ (wordY P.cells k = 1 ∧ (k : Fin (Prof.span P + 1)) ≠ 0) := fun hh =>
        hknot ((mem_properCol_iff _ _).mpr hh)
      have hy : ¬ wordY B k = 1 := fun e => hn ⟨by rw [← wordY_cellProfile hB k]; exact e, hk0⟩
      rcases (hcw.binary_le (k := k) (by omega)).2 with h | h
      · exact h
      · exact absurd h hy)
    (fun i hi hiq => hS.vanish i hi)
    (fun i hi hiq => by
      have hx := (mem_properRow_iff P i).mp (by simpa using hi)
      have hi' : (i : ℕ) < span B := by
        have := hx.2
        have h2 : (i : ℕ) ≠ Prof.span P := fun e => this (Fin.ext (by simpa using e))
        have := i.2
        omega
      rw [← wordX_cellProfile hB i] at hx
      exact hvX i hi' hx.1)
  exact key ⟨k, hkP⟩ (by simp only; omega)

variable {ω : MarkedInner} {s t p : ℕ}

/-- **Fixed slots agree between a composite and a longer one, through the last head.**  At a
position `k ≤ span (A ∘_ω E)` whose labeled residue is not a variable slot, the composites of `A`
and of `R` have the same support label. -/
theorem support_compose_fixed_last (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p)
    (hph : ω.HasPhases s t) {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R)
    (hmN : span A ≤ span R) {k : ℕ} (hk : k ≤ span (ω.compose A)) (ℓ : Label)
    (hport : (ℓ, k % p) ∉ portSlots ω.case s t) :
    support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ k =
      support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ k := by
  have hp0 : 0 < p := by omega
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  have hpos := Words.span_pos hA
  obtain ⟨⟨-, -, -, -⟩, -, -, -, -, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  have hw : ω.width < p := by
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  set rep : ℕ := if k % p = 0 then p else k % p with hrep
  have hrepmod : rep % p = k % p := by
    rw [hrep]; split_ifs with h
    · rw [Nat.mod_self, h]
    · exact Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)
  have hrep1 : 1 ≤ rep := by rw [hrep]; split_ifs with h <;> omega
  have hrepp : rep ≤ p := by
    rw [hrep]; split_ifs with h
    · exact le_rfl
    · exact (Nat.mod_lt _ hp0).le
  have hp1 : p ≤ span A * p := Nat.le_mul_of_pos_left p hpos
  have hrepA : rep ≤ span (ω.compose A) := by omega
  have hmp := Nat.mul_le_mul_right p hmN
  have hrepR : rep ≤ span (ω.compose R) := by omega
  have hkR : k ≤ span (ω.compose R) := by omega
  have e1 := support_compose_class hω hp hf hph hA hk hrepA hrepmod.symm ℓ hport
  have e2 := support_compose_class hω hp hf hph hR hkR hrepR hrepmod.symm ℓ hport
  have e3 := support_compose_fixed hω hp hf hph hA hR hmN (k := rep) (by omega) ℓ
    (by rw [hrepmod]; exact hport)
  rw [e1, e3, ← e2]


/-- **The trial signal on the last head.**  Let `A` have span `M < N = span R` with `l_M = 0`.  At a
hole `M p + r`, `r ≤ w`, of the last head of `A ∘_ω E`, the trial `G · l(z^p)` of a signal `G` of
the row strip has the value `σ_0 [z^M](c l)` at the second port and `0` elsewhere. -/
theorem trial_last (hω : ω.IsLegal) (hp : ω.period = p) (hf : 2 ≤ p) (hph : ω.HasPhases s t)
    {A R : Diagram} (hA : IsConnectedSkew A) (hR : IsConnectedSkew R) {M N : ℕ}
    (hspA : span A = M) (hspR : span R = N) (hMN : M < N)
    (hRrow : ∀ i, 1 ≤ i → i ≤ N → wordY R i = 0) {l c : LambdaField⟦X⟧}
    (hσ : coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) ≠ 0)
    (hHc : ∀ i, coeff i c = coeff (i * p + s) (diagSignal (ω.compose R) (xPortLabel ω.case)) /
      coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)))
    (hlM : coeff M l = 0) {r : ℕ} (hr : r ≤ ω.width) (ℓ : Label)
    (hk1 : 1 ≤ M * p + r)
    (h : support (wordX (ω.compose A)) (wordY (ω.compose A)) ℓ (M * p + r) = 0) :
    coeff (M * p + r) (diagSignal (ω.compose R) ℓ * gridExpand p l) =
      if ℓ = xPortLabel ω.case ∧ r = s then
        coeff s (diagSignal (ω.compose R) (xPortLabel ω.case)) * coeff M (c * l) else 0 := by
  have hp0 : 0 < p := by omega
  have hC := hω.isConnectedSkew_compose hA
  have hC' := hω.isConnectedSkew_compose hR
  have hsA := span_compose_nat hω hp hA
  have hsR := span_compose_nat hω hp hR
  rw [hspA] at hsA
  rw [hspR] at hsR
  obtain ⟨⟨hs0, hs1, ht0, ht1⟩, -, -, hmix, hw0, hwp⟩ := MarkedInner.HasPhases.facts hω hph
  obtain ⟨hsp, htp⟩ := phases_lt hω hp hph
  have hw : ω.width < p := by
    have : (ω.width : ℤ) < p := by rw [← hp]; exact hwp
    exact_mod_cast this
  have hrp : r < p := by omega
  have hdist := ports_distinct (cs := ω.case) (s := s) (t := t) (by
    intro hm
    have := hmix hm
    omega)
  have hNp : (M + 1) * p ≤ N * p := Nat.mul_le_mul_right p (Nat.succ_le_of_lt hMN)
  rw [Nat.add_mul, Nat.one_mul] at hNp
  by_cases hyp : ℓ = yPortLabel ω.case ∧ r = t
  · obtain ⟨rfl, rfl⟩ := hyp
    have hcond : ¬ (yPortLabel ω.case = xPortLabel ω.case ∧ r = s) := fun hh => by
      obtain ⟨h1, h2⟩ := hh
      exact hdist (by rw [h1, h2])
    rw [if_neg hcond, coeff_mul_gridExpand_first hp0 _ l M r hrp, hlM, mul_zero]
    intro i hi1 hiM
    refine diagSignal_eq_zero hC' _ (by have := Nat.mul_pos (by omega : 0 < i) hp0; omega) ?_ ?_
    · have : i * p ≤ M * p := Nat.mul_le_mul_right p hiM
      omega
    · have := (compose_signals hω hp hph hR (j := i) (by omega)).1
      rw [this]
      exact hRrow i hi1 (by omega)
  · by_cases hxp : ℓ = xPortLabel ω.case ∧ r = s
    · obtain ⟨rfl, rfl⟩ := hxp
      rw [if_pos ⟨rfl, rfl⟩, coeff_mul_gridExpand_second hp0 _ l c M r hrp hσ hHc]
    · rw [if_neg hxp]
      have hport : (ℓ, r) ∉ portSlots ω.case s t := by
        rw [portSlots_eq_labels]
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or]
        exact ⟨fun hh => hyp hh, fun hh => hxp hh⟩
      refine coeff_mul_gridExpand_eq_zero hp0 _ l M r hrp fun i hi => ?_
      have hq : i * p + r ≤ span (ω.compose A) := by
        have : i * p ≤ M * p := Nat.mul_le_mul_right p hi
        omega
      have hmod' : (i * p + r) % p = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
      have hmod'' : (M * p + r) % p = r := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrp]
      have hfix := support_compose_fixed_last hω hp hf hph hA hR (by omega) hq ℓ
        (by rw [hmod']; exact hport)
      have hcls := support_compose_class hω hp hf hph hA (k := i * p + r) (k' := M * p + r) hq
        (by omega) (hmod'.trans hmod''.symm) ℓ (by rw [hmod']; exact hport)
      have hs0' : support (wordX (ω.compose R)) (wordY (ω.compose R)) ℓ (i * p + r) = 0 := by
        rw [← hfix, hcls, h]
      have hpos : 1 ≤ i * p + r := by
        by_contra hno
        have h0 : i * p + r = 0 := by omega
        rw [h0] at hs0'
        cases ℓ <;> simp [support, wordX_zero, wordY_zero] at hs0'
      have hMi : i * p ≤ M * p := Nat.mul_le_mul_right p hi
      exact diagSignal_eq_zero hC' ℓ hpos (by omega) hs0'

end SkewRestorationClock.Strip
