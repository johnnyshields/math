/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.Residues

/-!
# The short test for divisibility of `D(P, Q)`

Formalizes `shields-2026-skew-ribbon-cuts.tex`, `cor:short-test`.

For ribbons `P, Q` of weight `n` with equal inventories and `h ∣ n`, `h < n`, the following are
equivalent: (i) `h ∣ D(P, Q)`; (ii) `h ∣ t` at every birth `t < n - h`; (iii) for every `t < n - h`
the contexts of total weight `t` starting at a multiple of `h` have the same polynomial for `P` and
for `Q`.

(i) gives (ii) because every common inner weight divides every birth; (ii) gives (iii) by balance
on the union of components of the residue class of `0`; (iii) gives (ii) at the first violating
birth by the unit discrepancy; (ii) gives (i) by the least modulus among the multiples of `h`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- Equal words: `D(P, P) = n`. -/
lemma commonInnerWeight_self {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) (hn : 0 < n) :
    commonInnerWeight n P P = n := by
  obtain ⟨b, -, hb, hdvd, -⟩ := residues_eq hP hn
  have hn' : CommonInner n P P n := (commonInner_iff hP hP hn dvd_rfl).2
    ⟨fun _ _ _ _ => Iff.rfl, fun x y _ hxn _ hyn hxy _ => by
      have : x = y := by
        unfold Nat.ModEq at hxy
        rwa [Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn] at hxy
      rw [this]⟩
  rw [commonInnerWeight_eq hn hb hdvd]
  exact Nat.dvd_antisymm hb.2.1 (hdvd n hn')

/-- The residue class of `0` modulo `h` in `{0, …, t}`. -/
def multSet (h t : ℕ) : Finset ℕ := (range (t + 1)).filter (h ∣ ·)

/-- (i) gives (ii). -/
theorem dvd_birth_of_dvd_D {n : ℕ} {P Q : Finset ℕ} (hn : 0 < n) (hP : IsCutSet n P)
    (hQ : IsCutSet n Q) (hG : G n P = G n Q) {h : ℕ} (hD : h ∣ commonInnerWeight n P Q) :
    ∀ t ∈ births P Q (n - 1), h ∣ t := by
  obtain ⟨hci, -, -⟩ := residues_main hn hP hQ hG
  have hbits := (commonInner_iff hP hQ hci.1 hci.2.1).1 hci
  intro t ht
  exact hD.trans (births_dvd hbits (n - 1) (by omega) t ht)

/-- (ii) gives (iii). -/
theorem ctx_eq_of_dvd_births {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {h : ℕ}
    (hdiv : ∀ t ∈ births P Q (n - 1), t < n - h → h ∣ t) {t : ℕ} (ht : t < n - h) :
    ctxPoly n P t (multSet h t) = ctxPoly n Q t (multSet h t) := by
  have htn : t < n := by omega
  refine ctx_balanced hP hQ hG htn ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hab
  have hall : ∀ d ∈ births P Q t, h ∣ d := fun d hd =>
    hdiv d (births_mono (by omega : t ≤ n - 1) hd) (by have := (births_subset hd).2; omega)
  have hmod := reach_modEq hall hab
  have hha : h ∣ a := (Finset.mem_filter.mp ha).2
  have : h ∣ b := (Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 hha)))
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), this⟩

/-- (iii) gives (ii): at the first birth violating (ii), the components of `H_t^-` lie in single
residues modulo `h`, and the unit discrepancy at residue zero is nonzero. -/
theorem dvd_births_of_ctx_eq {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {h : ℕ}
    (hctx : ∀ t, t < n - h → ctxPoly n P t (multSet h t) = ctxPoly n Q t (multSet h t)) :
    ∀ t ∈ births P Q (n - 1), t < n - h → h ∣ t := by
  classical
  by_contra hcon
  push Not at hcon
  have hex : ∃ t, t ∈ births P Q (n - 1) ∧ t < n - h ∧ ¬ h ∣ t := hcon
  obtain ⟨htb, htlt, htnd⟩ := Nat.find_spec hex
  set t := Nat.find hex with ht
  have htn : t < n := by omega
  have hts : t ∈ births P Q t :=
    (mem_births_iff_le (births_subset htb).2 (t := t) (t' := n - 1) (s := t)).2 ⟨htb, le_rfl⟩
  have ht1 := (births_subset htb).1
  have hnew : t ∉ births P Q (t - 1) := fun h' => by have := (births_subset h').2; omega
  have hall : ∀ d ∈ births P Q (t - 1), h ∣ d := by
    intro d hd
    have hdt := (births_subset hd).2
    have hdb : d ∈ births P Q (n - 1) := births_mono (by omega : t - 1 ≤ n - 1) hd
    by_contra hnd
    exact Nat.find_min hex (by omega : d < t) ⟨hdb, by omega, hnd⟩
  have hclosed : IsClosed (births P Q (t - 1)) t (multSet h t) := by
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro a ha b hb hab
    have hmod := reach_modEq hall hab
    have hha : h ∣ a := (Finset.mem_filter.mp ha).2
    have : h ∣ b := Nat.modEq_zero_iff_dvd.1 (hmod.symm.trans (Nat.modEq_zero_iff_dvd.2 hha))
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), this⟩
  have hbr := bridge hP hQ hG htn hclosed
  rw [hctx t htlt] at hbr
  have hjoin := add_left_cancel hbr
  have hD := joinDisc_closed hts hnew (multSet h t) hclosed
  have h0 : (0 : ℕ) ∈ multSet h t := by
    simp only [multSet, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, dvd_zero h⟩
  have htn' : t ∉ multSet h t := by
    simp only [multSet, Finset.mem_filter, Finset.mem_range]
    exact fun hh => htnd hh.2
  rw [ite_eq_left h0, ite_eq_right htn'] at hD
  have hzero : joinDisc P Q t (birthData P Q t).1 (multSet h t) = 0 := by
    unfold joinDisc
    rw [hjoin]
    ring
  rw [hzero] at hD
  rcases birthData_eps hts with h' | h' <;> omega

/-- `2 h ≤ n` for a proper divisor `h` of `n`. -/
lemma two_mul_le_of_dvd {n h : ℕ} (hhn : h ∣ n) (hlt : h < n) : 2 * h ≤ n := by
  obtain ⟨m, hm⟩ := hhn
  by_contra hcon
  have : m ≤ 1 := by
    by_contra hm1
    have : h * 2 ≤ h * m := Nat.mul_le_mul_left _ (by omega)
    omega
  have : h * m ≤ h * 1 := Nat.mul_le_mul_left _ this
  omega

/-- (ii) gives (i). -/
theorem dvd_D_of_dvd_births {n : ℕ} {P Q : Finset ℕ} (hn : 0 < n) (hP : IsCutSet n P)
    (hQ : IsCutSet n Q) (hG : G n P = G n Q) {h : ℕ} (hh0 : 0 < h) (hhn : h ∣ n) (hlt : h < n)
    (hdiv : ∀ t ∈ births P Q (n - 1), t < n - h → h ∣ t) : h ∣ commonInnerWeight n P Q := by
  by_cases hPQ : P = Q
  · subst hPQ
    rw [commonInnerWeight_self hP hn]
    exact hhn
  have h2 := two_mul_le_of_dvd hhn hlt
  -- `h` divides every switch
  have hlow : ∀ s, 0 < s → s < n → ¬ (s ∈ P ↔ s ∈ Q) → 2 * s < n → h ∣ s := by
    intro s hs0 hsn hsw hs2
    have hr := switch_reach hs0 hsw
    have hall : ∀ d ∈ births P Q s, h ∣ d := fun d hd =>
      hdiv d (births_mono (by omega : s ≤ n - 1) hd) (by have := (births_subset hd).2; omega)
    exact Nat.modEq_zero_iff_dvd.1 (reach_modEq hall hr).symm
  have hsw : ∀ s, 0 < s → s < n → ¬ (s ∈ P ↔ s ∈ Q) → h ∣ s := by
    intro s hs0 hsn hsw
    rcases lt_trichotomy (2 * s) n with hlt2 | heq | hgt
    · exact hlow s hs0 hsn hsw hlt2
    · exact absurd (mid_eq hP hQ hG hs0 heq) hsw
    · have hc := switch_compl hP hQ hG hs0 hsn hsw
      have := hlow (n - s) (by omega) (by omega) hc (by omega)
      have h3 := Nat.dvd_sub hhn this
      rwa [show n - (n - s) = s by omega] at h3
  obtain ⟨b, hb0, hbn, hbd, hhb, hreq, hmin⟩ := exists_min_req_h hP hQ hG hn hPQ hsw
  have hhb' : h ≤ b := Nat.le_of_dvd hb0 hhb
  have hdivb : ∀ v ∈ births P Q (n - 1), v < n - b → b ∣ v := fun v hv hvb =>
    births_dvd_least_h hb0 hbn hbd hhb hreq hmin (hdiv v hv (by omega)) hv hvb
  have hbits := innerBits_of_hdiv hP hQ hG hb0 hbn hbd hreq hdivb
  have hci := (commonInner_iff hP hQ hb0 hbd).2 hbits
  exact hhb.trans (commonInner_dvd ⟨hn, hP, hQ, hG⟩ hci)

/-- `cor:short-test`: (i) `h ∣ D(P, Q)`, (ii) `h ∣ t` at every birth `t < n - h`, (iii) the contexts
of every total weight `t < n - h` starting at a multiple of `h` agree. -/
theorem short_test {n : ℕ} {P Q : Finset ℕ} (hn : 0 < n) (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {h : ℕ} (hh0 : 0 < h) (hhn : h ∣ n) (hlt : h < n) :
    [h ∣ commonInnerWeight n P Q,
      ∀ t ∈ births P Q (n - 1), t < n - h → h ∣ t,
      ∀ t, t < n - h → ctxPoly n P t (multSet h t) = ctxPoly n Q t (multSet h t)].TFAE := by
  tfae_have 1 → 2 := fun hD t ht _ => dvd_birth_of_dvd_D hn hP hQ hG hD t ht
  tfae_have 2 → 3 := fun hdiv t ht => ctx_eq_of_dvd_births hP hQ hG hdiv ht
  tfae_have 3 → 2 := fun hctx => dvd_births_of_ctx_eq hP hQ hG hctx
  tfae_have 2 → 1 := fun hdiv => dvd_D_of_dvd_births hn hP hQ hG hh0 hhn hlt hdiv
  tfae_finish

end SkewRibbonCuts
