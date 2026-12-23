/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCoarsenings.LocalAlternativeProof
import SkewRibbonCoarsenings.Recognition

/-!
# The labeled finite-output form of the local alternative, and the repeated-pair refinement

Formalizes `shields-2026-skew-ribbon-coarsenings.tex`, section `sec:realization`
(`prop:local-alternative`, `eq:coarse-local-budget`) and the repeated-pair assertion of
`lem:labels`.

`LabeledLocalAlternative H` is `prop:local-alternative` with the third output as the paper states
it: a positive labeled list `a` of total `n` with at most `H n` entries and `0 < |ΔK(a)| ≤ 2`.
`labeledLocalAlternative_of_covers` proves it for every budget covering the detector blocks.
`labeled_diff_repeated_unit` is the repeated-pair clause of `lem:labels`: a repeated pair forces
`|Δm| = 1`.  Sorry-free.
-/

namespace SkewRibbonCoarsenings

open Nested

/-- `λ` has a repeated pair: some part occurs exactly twice. -/
def HasRepeatedPart (lam : Multiset ℕ) : Prop := ∃ j ∈ lam.toFinset, lam.count j = 2

/-- A positive labeled list of total `n` with at most `H n` entries and `0 < |ΔK| ≤ 2`: the third
output of `prop:local-alternative`. -/
def LabeledCertificate (H : ℕ → ℕ) (n : ℕ) (S S' : Finset ℕ) : Prop :=
  ∃ (r : ℕ) (a : Fin r → ℕ), (∀ i, 0 < a i) ∧ ∑ i, a i = n ∧ r ≤ H n ∧
    (K S a : ℤ) - K S' a ≠ 0 ∧ |(K S a : ℤ) - K S' a| ≤ 2

/-- `prop:local-alternative` in its labeled finite-output formulation, for the budget `H`: literal
equality or reversal, a literal common inner factor, or a labeled list `a` of total `n` with at
most `H n` entries and `0 < |ΔK(a)| ≤ 2`. -/
def LabeledLocalAlternative (H : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (S S' : Finset ℕ), IsCutSet n S → IsCutSet n S' →
    S' = S ∨ S' = revCuts n S ∨
    (∃ (p d : ℕ) (A A' E S'' : Finset ℕ), 3 ≤ p ∧ p ∣ d ∧ p ≤ d ∧ d ∣ n ∧ d < n ∧
        IsCutSet (n / p) A ∧ IsCutSet (n / p) A' ∧ IsCutSet p E ∧
        S = compCuts (n / p) A p E ∧ (S'' = S' ∨ S'' = revCuts n S') ∧
        S'' = compCuts (n / p) A' p E ∧ d = supportGcd (vFun n S S'')) ∨
    LabeledCertificate H n S S'

/-- The parts of a positive labeled list are positive (`eq:K`). -/
lemma sortParts_pos {r : ℕ} {a : Fin r → ℕ} (ha : ∀ i, 0 < a i) : ∀ x ∈ sortParts a, 0 < x := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hx
  exact ha i

/-- The sum of `sort a` is the total of the labeled list `a` (`eq:K`). -/
lemma sortParts_sum {r : ℕ} (a : Fin r → ℕ) : (sortParts a).sum = ∑ i, a i := by
  unfold sortParts; rw [← Finset.sum_eq_multiset_sum]

/-- `lem:labels`, repeated-pair clause: if `0 < |ΔK| ≤ 2` and `sort a` has a repeated pair, then
`Δm = ±1`. -/
theorem labeled_diff_repeated_unit {n : ℕ} (hn : 0 < n) {S S' : Finset ℕ} (hS : IsCutSet n S)
    (hS' : IsCutSet n S') {r : ℕ} (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = n)
    (h0 : (K S a : ℤ) - K S' a ≠ 0) (h2 : |(K S a : ℤ) - K S' a| ≤ 2)
    (hrep : HasRepeatedPart (sortParts a)) :
    (mult n S (sortParts a) : ℤ) - mult n S' (sortParts a) = 1 ∨
      (mult n S (sortParts a) : ℤ) - mult n S' (sortParts a) = -1 := by
  rw [labeled_diff_eq hn hS hS' a ha hsum] at h0 h2
  obtain ⟨j, hj, hc⟩ := hrep
  have hfac : ∀ i ∈ (sortParts a).toFinset, 1 ≤ ((sortParts a).count i).factorial :=
    fun i _ => Nat.factorial_pos _
  have hk : 2 ≤ kappa (sortParts a) := by
    have : ((sortParts a).count j).factorial ≤ kappa (sortParts a) := by
      unfold kappa; exact Finset.single_le_prod hfac hj
    rw [hc] at this; simpa [Nat.factorial] using this
  set m : ℤ := (mult n S (sortParts a) : ℤ) - mult n S' (sortParts a) with hm
  set k : ℤ := (kappa (sortParts a) : ℤ) with hkk
  have hk2 : 2 ≤ k := by omega
  have hm0 : m ≠ 0 := fun h => h0 (by rw [h]; ring)
  have habs : |k * m| = k * |m| := by rw [abs_mul, abs_of_pos (by omega)]
  have hm1 : 1 ≤ |m| := Int.one_le_abs hm0
  have : |m| = 1 := by nlinarith
  rcases abs_cases m with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

/-- A multiset is the sorted value multiset of some labeled list, of length its cardinality. -/
lemma exists_labeled_of_multiset (lam : Multiset ℕ) :
    ∃ (r : ℕ) (a : Fin r → ℕ), r = Multiset.card lam ∧ sortParts a = lam := by
  refine ⟨lam.toList.length, lam.toList.get, by simp, ?_⟩
  unfold sortParts
  rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]

/-- A multiset `λ ⊢ n` with at most `H n` parts whose labeled counts `κ(λ) m_β(λ)`,
`κ(λ) m_γ(λ)` are at most two and whose ordinary coefficients differ gives a labeled certificate
(`lem:labels`, `eq:label-factor`). -/
theorem labeledCertificate_of_multiset {H : ℕ → ℕ} {n : ℕ} (hn : 0 < n) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet n S') {lam : Multiset ℕ} (hpos : ∀ x ∈ lam, 0 < x)
    (hsum : lam.sum = n) (hcard : Multiset.card lam ≤ H n)
    (h1 : kappa lam * mult n S lam ≤ 2) (h2 : kappa lam * mult n S' lam ≤ 2)
    (hne : mult n S lam ≠ mult n S' lam) : LabeledCertificate H n S S' := by
  obtain ⟨r, a, hr, ha⟩ := exists_labeled_of_multiset lam
  subst ha
  have hapos : ∀ i, 0 < a i := fun i => hpos _ (Multiset.mem_map.2 ⟨i, Finset.mem_univ_val _, rfl⟩)
  have hasum : ∑ i, a i = n := by rw [← sortParts_sum]; exact hsum
  have hK := labeled_count_eq hn hS a hapos hasum
  have hK' := labeled_count_eq hn hS' a hapos hasum
  have hkp := kappa_pos (sortParts a)
  refine ⟨r, a, hapos, hasum, hr ▸ hcard, ?_, ?_⟩
  · rw [hK, hK']
    intro h
    have : kappa (sortParts a) * mult n S (sortParts a) =
        kappa (sortParts a) * mult n S' (sortParts a) := by exact_mod_cast sub_eq_zero.1 h
    exact hne (Nat.eq_of_mul_eq_mul_left hkp this)
  · rw [hK, hK']
    rw [abs_le]
    constructor <;> push_cast <;> omega

/-- `κ(p, p) = 2` (`lem:labels`, repeated pair). -/
lemma kappa_pair_self (p : ℕ) : kappa ({p, p} : Multiset ℕ) = 2 := by
  unfold kappa
  have : ({p, p} : Multiset ℕ).toFinset = {p} := by ext x; simp
  rw [this]; simp

/-- `κ(p, q) = 1` for `p ≠ q` (`lem:labels`). -/
lemma kappa_pair_ne {p q : ℕ} (h : p ≠ q) : kappa ({p, q} : Multiset ℕ) = 1 := by
  unfold kappa
  have : ({p, q} : Multiset ℕ).toFinset = {p, q} := by ext x; simp
  rw [this, Finset.prod_pair h]
  simp [Multiset.count_singleton, h, h.symm]

/-- Weights two to four: `κ(λ) m_β(λ) ≤ 2` for the two-block candidates (`prop:local-alternative`, weights at most four). -/
theorem small_kappa_mult : ∀ m ∈ ({2, 3, 4} : Finset ℕ), ∀ lam ∈ smallCands m,
    ∀ S ∈ (Finset.Ioo 0 m).powerset, kappa lam * mult m S lam ≤ 2 := by
  decide +kernel

/-- The labeled count is invariant under reversing the composition (`lem:labels`, `eq:label-factor`). -/
lemma mult_revCuts_K {n : ℕ} (hn : 0 < n) {S : Finset ℕ} (hS : IsCutSet n S) {r : ℕ}
    (a : Fin r → ℕ) (ha : ∀ i, 0 < a i) (hsum : ∑ i, a i = n) :
    K (revCuts n S) a = K S a := by
  rw [labeled_count_eq hn (revCuts_isCutSet hS) a ha hsum, labeled_count_eq hn hS a ha hsum,
    mult_revCuts_eq hn hS (sortParts_pos ha)]

/-- Orientation of the second composition does not change a labeled certificate (`prop:local-alternative`). -/
lemma labeledCertificate_transfer {H : ℕ → ℕ} {n : ℕ} (hn : 0 < n) {S S' S'' : Finset ℕ}
    (hS' : IsCutSet n S') (hor : S'' = S' ∨ S'' = revCuts n S')
    (h : LabeledCertificate H n S S'') : LabeledCertificate H n S S' := by
  rcases hor with rfl | rfl
  · exact h
  · obtain ⟨r, a, ha, hsum, hr, h0, h2⟩ := h
    rw [mult_revCuts_K hn hS' a ha hsum] at h0 h2
    exact ⟨r, a, ha, hsum, hr, h0, h2⟩

/-- A labeled certificate gives a coarse certificate with the repeated-pair refinement. -/
theorem labeledCertificate_cert {H : ℕ → ℕ} {n : ℕ} (hn : 0 < n) {S S' : Finset ℕ}
    (hS : IsCutSet n S) (hS' : IsCutSet n S') (h : LabeledCertificate H n S S') :
    ∃ lam : Multiset ℕ, CoarseCertificate H n S S' lam ∧
      (HasRepeatedPart lam →
        (mult n S lam : ℤ) - mult n S' lam = 1 ∨ (mult n S lam : ℤ) - mult n S' lam = -1) := by
  obtain ⟨r, a, ha, hsum, hr, h0, h2⟩ := h
  obtain ⟨hm, hd⟩ := labeled_diff_small hn hS hS' a ha hsum h0 h2
  refine ⟨sortParts a, ⟨sortParts_pos ha, by rw [sortParts_sum]; exact hsum, ?_, hm, hd⟩,
    fun hrep => labeled_diff_repeated_unit hn hS hS' a ha hsum h0 h2 hrep⟩
  simpa [sortParts] using hr

/-- `prop:local-alternative` (labeled form), weights at most four. -/
theorem small_labeled_alternative {H : ℕ → ℕ} {n : ℕ} (hn : n ≤ 4) (hH2 : 2 ≤ n → 2 ≤ H n)
    {S S' : Finset ℕ} (hS : IsCutSet n S) (hS' : IsCutSet n S') :
    S' = S ∨ S' = revCuts n S ∨ LabeledCertificate H n S S' := by
  have hmem : n ∈ ({0, 1, 2, 3, 4} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  rcases small_decide n hmem S (Finset.mem_powerset.mpr hS) S' (Finset.mem_powerset.mpr hS') with
    h | h | ⟨lam, hl, hne⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have : n = 0 ∨ n = 1 := by omega
      rcases this with rfl | rfl <;> simp [smallCands] at hl
    have hm : n ∈ ({2, 3, 4} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    obtain ⟨h1, h2, h3, -⟩ := small_facts n hm lam hl
    exact labeledCertificate_of_multiset (by omega) hS hS' h1 h2 (h3.trans (hH2 hn2))
      (small_kappa_mult n hm lam hl S (Finset.mem_powerset.mpr hS))
      (small_kappa_mult n hm lam hl S' (Finset.mem_powerset.mpr hS')) hne

/-- `prop:local-alternative` in its labeled finite-output formulation, for every budget covering
the detector blocks (`eq:coarse-local-budget` supplies the covering budgets). -/
theorem labeledLocalAlternative_of_covers {H : ℕ → ℕ} (hc : BudgetCovers H) :
    LabeledLocalAlternative H := by
  intro n S S' hS hS'
  by_cases hn4 : n ≤ 4
  · exact (small_labeled_alternative hn4 (hc.two n) hS hS').imp id (fun h => h.imp id
      (fun h => Or.inr h))
  have hn5 : 5 ≤ n := by omega
  have hn : 0 < n := by omega
  by_cases hid : S' = S
  · exact Or.inl hid
  by_cases hrev : S' = revCuts n S
  · exact Or.inr (Or.inl hrev)
  right; right
  by_cases h2 : TwoBlockEq n S S'
  swap
  · right
    simp only [TwoBlockEq, not_forall] at h2
    obtain ⟨p, q, hp, hq, hpq, hne⟩ := h2
    have a1 := mult_two_le hS hp hq hpq
    have a2 := mult_two_le hS' hp hq hpq
    have hk : kappa ({p, q} : Multiset ℕ) * mult n S {p, q} ≤ 2 ∧
        kappa ({p, q} : Multiset ℕ) * mult n S' {p, q} ≤ 2 := by
      by_cases hpq' : p = q
      · subst hpq'
        rw [kappa_pair_self]
        rw [mult_two hS hp hp hpq, mult_two hS' hp hp hpq]
        split_ifs <;> omega
      · rw [kappa_pair_ne hpq']; omega
    refine labeledCertificate_of_multiset hn hS hS' ?_ ?_ ?_ hk.1 hk.2 hne
    · intro x hx
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx
      omega
    · simpa using hpq
    · have := hc.two n (by omega); simp; omega
  have htau := tau_eq_of_twoBlockEq hn hS hS' h2
  have htau' : ∀ x : ZMod n, cutInd n S x + cutInd n S (-x) =
      cutInd n S' x + cutInd n S' (-x) := htau
  by_cases hfe : FEq (uFun n S S') (vFun n S S')
  swap
  · right
    have hex : ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = n ∧
        triangleSum (uFun n S S') (vFun n S S') (a : ZMod n) (b : ZMod n) (c : ZMod n) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      exact hfe (fe_of_triangle_zero (uFun_odd htau') (vFun_odd htau') (uFun_mul_vFun htau') hn
        (fun a b c ha hb hc' habc => hcon a b c ha hb hc' habc))
    obtain ⟨a, b, c, ha, hb, hc', habc, hne⟩ := hex
    have hlist : ∀ i, 0 < (![a, b, c] : Fin 3 → ℕ) i := by
      intro i; fin_cases i <;> simpa
    have hsum : ∑ i, (![a, b, c] : Fin 3 → ℕ) i = n := by
      rw [Fin.sum_univ_three]; simpa using habc
    have h3 := three_difference hS hS' htau' hlist hsum
    have hlab : ∀ i, lab n ![a, b, c] i = ((![a, b, c] : Fin 3 → ℕ) i : ZMod n) := fun i => rfl
    rw [hlab 0, hlab 1, hlab 2] at h3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h3
    have hD0 : (K S ![a, b, c] : ℤ) - K S' ![a, b, c] ≠ 0 := by
      rw [h3]; exact neg_ne_zero.mpr hne
    have hD2 : |(K S ![a, b, c] : ℤ) - K S' ![a, b, c]| ≤ 2 := by
      rw [h3, abs_neg]
      exact triangleSum_abs_le (fun x => uFun_ternary S S' x) (fun x => vFun_ternary S S' x)
        (uFun_mul_vFun (fun x => htau x)) _ _ _
    exact ⟨3, _, hlist, hsum, by have := hc.three n hn5; simpa using this, hD0, hD2⟩
  haveI : NeZero n := ⟨hn.ne'⟩
  obtain ⟨S'', hor, d, e, hN⟩ := normalization supportSeparation hS hS' h2 hfe (Ne.symm hid) hrev
  have hn9 := setting_nine_le hN
  have hS'' : IsCutSet n S'' := hN.cuts'
  have hfin : ∀ (p : ℕ) (A A' E : Finset ℕ), 3 ≤ p → p ∣ d → p ∣ n → IsCutSet (n / p) A →
      IsCutSet (n / p) A' → IsCutSet p E → S = compCuts (n / p) A p E →
      S'' = compCuts (n / p) A' p E →
      (∃ (p d : ℕ) (A A' E S'' : Finset ℕ), 3 ≤ p ∧ p ∣ d ∧ p ≤ d ∧ d ∣ n ∧ d < n ∧
        IsCutSet (n / p) A ∧ IsCutSet (n / p) A' ∧ IsCutSet p E ∧
        S = compCuts (n / p) A p E ∧ (S'' = S' ∨ S'' = revCuts n S') ∧
        S'' = compCuts (n / p) A' p E ∧ d = supportGcd (vFun n S S'')) := by
    intro p A A' E h3 hpd _ hA hA' hE h1 h2
    exact ⟨p, d, A, A', E, S'', h3, hpd, Nat.le_of_dvd hN.d_pos hpd, hN.d_dvd_n, hN.d_lt, hA, hA',
      hE, h1, hor, h2, hN.d_eq⟩
  by_cases he3 : e = 3
  · left
    subst he3
    obtain ⟨h3n, -, -, -, -, A, A', E, hA, hA', hE, h1, h2⟩ := ratios_three hN
    exact hfin 3 A A' E le_rfl hN.e_dvd_d h3n hA hA' hE h1 h2
  have he4 : 4 ≤ e := by have := hN.three_le_e; omega
  by_cases hfv : FourBlockVanish n S S'' d
  swap
  · right
    simp only [FourBlockVanish, not_forall] at hfv
    obtain ⟨a, r, s, z, ha, hr, hs, hz, hva, hrd, hsd, hzd, hsum, hne⟩ := hfv
    have hb := four_bound hN ha hr hs hz hva hrd hsd hzd hsum
    have hlist : ∀ i, 0 < (![a, r, s, z] : Fin 4 → ℕ) i := by
      intro i; fin_cases i <;> simpa
    have hsum' : ∑ i, (![a, r, s, z] : Fin 4 → ℕ) i = n := by
      rw [Fin.sum_univ_four]; simpa using hsum
    exact labeledCertificate_transfer hn hS' hor
      ⟨4, _, hlist, hsum', by simpa using hc.start hN he4, hne, hb⟩
  have h0 := mask_periodic_of_four_vanish hN hfv
  rcases termination_or_detector hN h0 with
    ⟨p, A, A', E, h3, -, hpd, hpn, -, hA, hA', hE, h1, h2⟩ | ⟨L, a, r, s, z, y, hcm, hl, hpd⟩
  · left
    exact hfin p A A' E h3 hpd hpn hA hA' hE h1 h2
  · right
    obtain ⟨-, hb, -, hsum⟩ := nested_identity hN hpd.data
    exact labeledCertificate_transfer hn hS' hor
      ⟨_, _, (fun i => hpd.data.detList_pos i), hsum, by simpa using hc.chain hN hcm hl he4,
        hpd.ne, hb⟩

/-- `prop:local-alternative` in its labeled finite-output form with the arithmetic budget `B`. -/
theorem labeledLocalAlternativeB : LabeledLocalAlternative arithBound :=
  labeledLocalAlternative_of_covers budgetCovers_arithBound

/-- `prop:local-alternative` in its labeled finite-output form with the budget `Ω(n) + 2` of
`eq:coarse-local-budget`. -/
theorem labeledLocalAlternativeOmega :
    LabeledLocalAlternative (fun n => ArithmeticFunction.cardFactors n + 2) :=
  labeledLocalAlternative_of_covers budgetCovers_omega

end SkewRibbonCoarsenings
