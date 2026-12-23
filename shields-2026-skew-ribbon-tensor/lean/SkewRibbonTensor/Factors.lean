/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.FactorConstruction
import SkewRibbonTensor.Orientation
import SkewRibbonTensor.PinnedSelection
import SkewRibbonTensor.PinnedTensor
import SkewRibbonClock.PairedLists

/-!
# Common inner factors, pinned gap test, and classification

Formalizes `shields-2026-skew-ribbon-tensor.tex`, section `subsec:results` (`thm:pinned-test`,
`cor:common-inner`) and section `sec:factors` (`eq:cuts`, `eq:substitution`, `thm:classification`).

The first-changing diagonal proves the pinned gap test (`thm_pinned_test`).  The common inner
factor construction then gives `cor_common_inner` and the classification of canonical lists
(`thm_classification_iff`, `thm_classification_card`).
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings SkewRibbonAYB SkewRibbonClock Finset MvPolynomial

private theorem no_supported_change_of_tests {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hG : IsCutSet N G) (hG' : G' = G ∨ G' = revCuts N G) (hprof : ProfileData N d m p F G' γ)
    (oc : OrbitChoice d m F γ) (sel : PinnedSelection d m F γ oc)
    (hall : AllGridEq N d F G)
    (hsel : ∀ e ∈ sel.entries, EntryEq N d e.u e.v e.r e.k e.j F G) :
    ∀ a, IsSupported m (sampleCuts d m F) (sampleCuts d m G') a →
      PreservesAllCols d m F a := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hNpos : 0 < N := by rw [hprof.N_eq]; exact Nat.mul_pos hd hm
  have hall' : AllGridEq N d F G' := fun lam hlam hsum => by
    rw [mult_eq_of_eq_or_rev hNpos hG hG' lam]
    exact hall lam hlam hsum
  have hsel' : ∀ e ∈ sel.entries, EntryEq N d e.u e.v e.r e.k e.j F G' := by
    intro e he ν hν_pos hν_sum
    rw [mult_eq_of_eq_or_rev hNpos hG hG']
    exact hsel e he ν hν_pos hν_sum
  by_contra hcon
  push Not at hcon
  classical
  set k := Nat.find hcon
  have hk_spec := Nat.find_spec hcon
  have hk : IsFirstSupportedChange d m F G' k :=
    ⟨hk_spec.1, hk_spec.2, fun a ha hsupp => by
      by_contra hnp
      exact Nat.find_min hcon ha ⟨hsupp, hnp⟩⟩
  obtain ⟨hk_le, r₀, hr₀0, hr₀d, _, _, hnc_r₀, _, _, _, hsel_r₀, hsel_dr₀⟩ :=
    cor_first_change hprof hall' hk
  have hk1 : 1 ≤ k := hk.1.2.1
  obtain ⟨⟨u₀, v₀, r'⟩, ht_mem, hr'eq⟩ := oc.covers r₀ hr₀0 hr₀d hnc_r₀
  obtain ⟨_, _, _, _, htriple₀⟩ := oc.valid (u₀, v₀, r') ht_mem
  have hex_sel : ∃ j < m - k, selector d γ F u₀ r' k j ≠ 0 := by
    rcases hr'eq with rfl | rfl
    · exact hsel_r₀ u₀ v₀ htriple₀
    · exact hsel_dr₀ u₀ v₀ htriple₀
  obtain ⟨j₀, hj₀, hsel_ne₀⟩ := hex_sel
  have hsome := sel.complete k hk1 hk_le ⟨u₀, v₀, r', j₀, ht_mem, hj₀, hsel_ne₀⟩
  cases hsel_k : sel.select k with
  | none =>
    rw [hsel_k] at hsome
    simp at hsome
  | some p' =>
    rcases p' with ⟨u, v, r, j⟩
    have hspec := sel.mem_spec k u v r j hsel_k
    have hent_mem : (⟨k, u, v, r, j⟩ : SelectedEntry) ∈ sel.entries :=
      (sel.mem_entries_iff ⟨k, u, v, r, j⟩).mpr hsel_k
    have hentry : EntryEq N d u v r k j F G' := hsel' ⟨k, u, v, r, j⟩ hent_mem
    obtain ⟨_, _, hγr, _, htriple⟩ := oc.valid (u, v, r) hspec.2.2.1
    have hbelow : ∀ h : ℕ, 0 < h → ∀ hhk : h < k,
        ∀ i, 0 < i → i < d → ∀ a, a + h < m →
          sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨h, Nat.lt_trans hhk hk.1.1⟩ *
            (colDelta d F i a h : GridRing) = 0 := by
      intro h hh0 hhk i hi0 hid a hah
      by_cases hsupp_h : IsSupported m (sampleCuts d m F) (sampleCuts d m G') h
      · have hpres := hk.2.2 h hhk hsupp_h i hi0 hid a hah
        rw [hpres, Int.cast_zero, mul_zero]
      · have hhm := Nat.lt_trans hhk hk.1.1
        have hRz : sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨h, hhm⟩ = 0 := by
          by_contra hne
          exact hsupp_h ⟨hhm, hh0, hne⟩
        rw [hRz, zero_mul]
    have hjk : j + k < m := by have := hspec.2.2.2.1; omega
    have hdiag := (prop_diagonal hprof hall' htriple hγr hbelow).2 j hjk
    have hzero : pinnedMatrix N d m u v r γ F G' ⟨j + k, hjk⟩ ⟨j, by omega⟩ = 0 :=
      (pinnedMatrix_eq_zero_iff hprof.N_eq hprof.hF hprof.hG' htriple hjk).mpr hentry
    rw [hzero] at hdiag
    have hRk : sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨k, hk.1.1⟩ ≠ 0 := hk.1.2.2
    have hsel_q : (MvPolynomial.C (selector d γ F u r k j : ℚ) : GridRing) ≠ 0 := by
      intro h0
      apply hspec.2.2.2.2
      have h1 := congrArg MvPolynomial.constantCoeff h0
      simp only [MvPolynomial.constantCoeff_C, map_zero, Int.cast_eq_zero] at h1
      exact h1
    have hfin : (⟨k, hk.1.1⟩ : Fin m) = ⟨k, by omega⟩ := rfl
    rw [← hfin] at hdiag
    have hprod_ne :
        -sampleR m (sampleCuts d m F) (sampleCuts d m G') ⟨k, hk.1.1⟩ *
          (MvPolynomial.C (selector d γ F u r k j : ℚ) : GridRing) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr hRk) hsel_q
    exact hprod_ne hdiag.symm

/-- `thm:pinned-test` (pinned gap test): under `ProfileData N d m p F G' γ` with
`G' = G ∨ G' = revCuts N G`, for any orbit choice `oc` and selection `sel` (which has
`sel.entries.card ≤ m - 2`), `ribbon N F = ribbon N G` holds if and only if `F` and `G` agree
on all multisets with parts divisible by `d` and on every selected entry. -/
theorem thm_pinned_test {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hG : IsCutSet N G) (hG' : G' = G ∨ G' = revCuts N G) (hprof : ProfileData N d m p F G' γ)
    (oc : OrbitChoice d m F γ) (sel : PinnedSelection d m F γ oc) :
    ribbon N F = ribbon N G ↔
      AllGridEq N d F G ∧ ∀ e ∈ sel.entries, EntryEq N d e.u e.v e.r e.k e.j F G := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hNpos : 0 < N := by rw [hprof.N_eq]; exact Nat.mul_pos hd hm
  constructor
  · intro hrib
    have hmult := (ribbon_eq_iff_mult_eq hNpos hprof.hF hG).mp hrib
    exact ⟨fun lam _ _ => hmult lam, fun e _ ν _ _ => hmult _⟩
  · rintro ⟨hall, hsel⟩
    have hall' : AllGridEq N d F G' := fun lam hlam hsum => by
      rw [mult_eq_of_eq_or_rev hNpos hG hG' lam]
      exact hall lam hlam hsum
    have hno := no_supported_change_of_tests hG hG' hprof oc sel hall hsel
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, hribFG'⟩ :=
      common_inner_of_no_supported_change hprof hall' hno
    have hribG'G : ribbon N G' = ribbon N G := by
      rcases hG' with rfl | rfl
      · rfl
      · exact ribbon_revCuts hNpos hG
    exact hribFG'.trans hribG'G

/-- `cor:common-inner`: if the tests of `thm:pinned-test` hold, there exist nonpalindromic
ribbons `A, A', E` of weights at least `3` and strictly less than `N`, with `|E| = q`
satisfying `d * leastColPeriod d m F ∣ q ∣ p`, such that `F = A ∘ E`, `G' = A' ∘ E`, and
`ribbon (N / q) A = ribbon (N / q) A'`. -/
theorem cor_common_inner {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hG : IsCutSet N G) (hG' : G' = G ∨ G' = revCuts N G) (hprof : ProfileData N d m p F G' γ)
    (oc : OrbitChoice d m F γ) (sel : PinnedSelection d m F γ oc)
    (hall : AllGridEq N d F G)
    (hsel : ∀ e ∈ sel.entries, EntryEq N d e.u e.v e.r e.k e.j F G) :
    ∃ (q : ℕ) (A A' E : Finset ℕ),
      d * leastColPeriod d m F ∣ q ∧ q ∣ p ∧
      3 ≤ q ∧ q < N ∧ 3 ≤ N / q ∧ N / q < N ∧ N = (N / q) * q ∧
      IsCutSet (N / q) A ∧ IsCutSet (N / q) A' ∧ IsCutSet q E ∧
      A ≠ revCuts (N / q) A ∧ A' ≠ revCuts (N / q) A' ∧ E ≠ revCuts q E ∧
      F = compCuts (N / q) A q E ∧ G' = compCuts (N / q) A' q E ∧
      ribbon (N / q) A = ribbon (N / q) A' := by
  have hd : 0 < d := by have := hprof.three_d; omega
  have hm : 0 < m := by have := hprof.three_m; omega
  have hNpos : 0 < N := by rw [hprof.N_eq]; exact Nat.mul_pos hd hm
  have hall' : AllGridEq N d F G' := fun lam hlam hsum => by
    rw [mult_eq_of_eq_or_rev hNpos hG hG' lam]
    exact hall lam hlam hsum
  have hno := no_supported_change_of_tests hG hG' hprof oc sel hall hsel
  obtain ⟨q, A, A', E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -⟩ :=
    common_inner_of_no_supported_change hprof hall' hno
  exact ⟨q, A, A', E, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩

/-! ### `CommonInnerStatement` and `thm:classification` -/

/-- `SkewRibbonAYB.CommonInnerStatement` deduced from `exists_profile` and
`cor_common_inner`. -/
theorem commonInnerStatement : SkewRibbonAYB.CommonInnerStatement := by
  intro N F H hF hH hGeq hHF hHFrev
  have hN : 0 < N := by
    by_contra h0
    have hNz : N = 0 := by omega
    subst hNz
    have hFe : F = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := Finset.mem_Ioo.mp (hF hx); omega
    have hHe : H = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := Finset.mem_Ioo.mp (hH hx); omega
    exact hHF (hHe.trans hFe.symm)
  have hrib : ribbon N F = ribbon N H := (schur_eq_iff_G_eq hN hF hH).mpr hGeq
  have hmult : ∀ lam : Multiset ℕ, mult N F lam = mult N H lam :=
    (ribbon_eq_iff_mult_eq hN hF hH).mp hrib
  have h3 : EqThroughThree N F H := fun lam _ => hmult lam
  obtain ⟨H', d, m, p, γ, hH'or, hprof, _⟩ := exists_profile hN hF hH hHF hHFrev h3
  obtain ⟨oc⟩ := nonempty_orbitChoice hprof
  let sel := defaultPinnedSelection oc
  have hall : AllGridEq N d F H := fun lam _ _ => hmult lam
  have hsel : ∀ e ∈ sel.entries, EntryEq N d e.u e.v e.r e.k e.j F H :=
    fun e _ ν _ _ => hmult _
  obtain ⟨q, A, A', E, -, -, h3q, hqN, h3Nq, hNqN, hNmul, hA, hA', hE, -, -, -,
      hFe, hHe, hribA⟩ := cor_common_inner hH hH'or hprof oc sel hall hsel
  have hNqpos : 0 < N / q := by omega
  have hGA : SkewRibbonCoarsenings.G (N / q) A = SkewRibbonCoarsenings.G (N / q) A' :=
    (schur_eq_iff_G_eq hNqpos hA hA').mp hribA
  exact ⟨H', hH'or, N / q, q, A, A', E, hNmul.symm, h3Nq, hNqN, h3q, hqN,
    hA, hA', hE, hFe, hHe, hGA⟩

/-- Equality is equivalent to a pair of product presentations related by factor reversal,
and implies equality of the substitution operators. -/
theorem pairedListsStatement : SkewRibbonAYB.Rib.PairedListsStatement :=
  SkewRibbonClock.pairedListsStatement_of_commonInner commonInnerStatement

/-- Every valid ribbon has a unique canonical list of factors (`sec:factors`). -/
theorem thm_canonical_list {s : SkewRibbonAYB.Rib} (hs : s.Valid) :
    ∃! L : List SkewRibbonAYB.Rib,
      SkewRibbonAYB.Rib.IsCanonicalList L ∧ SkewRibbonAYB.Rib.prod L = s :=
  SkewRibbonAYB.canonical_list hs

private lemma ribbon_eq_iff_G_eq_rib {f g : SkewRibbonAYB.Rib}
    (hf : f.Valid) (hg : g.Valid) (hw : f.w = g.w) :
    ribbon f.w f.c = ribbon g.w g.c ↔
      SkewRibbonCoarsenings.G f.w f.c = SkewRibbonCoarsenings.G g.w g.c := by
  obtain ⟨n, S⟩ := f
  obtain ⟨m, T⟩ := g
  change n = m at hw
  subst hw
  exact schur_eq_iff_G_eq hf.1 hf.2 hg.2

private theorem schurClass_eq_ribbon_eq {f : SkewRibbonAYB.Rib} (hf : f.Valid) :
    {g : SkewRibbonAYB.Rib | g.Valid ∧ ribbon g.w g.c = ribbon f.w f.c} =
      (f.schurClass : Set SkewRibbonAYB.Rib) := by
  ext g
  rw [Finset.mem_coe]
  constructor
  · rintro ⟨hg, h⟩
    have hw : g.w = f.w := SkewRibbonAYB.ribbon_weight_eq hg.1 hf.1 hg.2 hf.2 h
    refine SkewRibbonAYB.Rib.mem_schurClass.mpr ⟨hw, ?_, ?_⟩
    · have hc := hg.2
      unfold IsCutSet at hc
      rwa [hw] at hc
    · have hG := (ribbon_eq_iff_G_eq_rib hg hf hw).mp h
      rwa [hw] at hG
  · intro h
    have hg := SkewRibbonAYB.Rib.schurClass_valid hf h
    obtain ⟨hw, -, hG⟩ := SkewRibbonAYB.Rib.mem_schurClass.mp h
    exact ⟨hg, (ribbon_eq_iff_G_eq_rib hg hf hw).mpr (by rwa [hw])⟩

/-- `thm:classification` (Billera--Thomas--van Willigenburg), first assertion: valid ribbons
with canonical lists `L, L'` have equal ribbon Schur functions if and only if `L, L'` have the
same length and corresponding factors equal or reversed. -/
theorem thm_classification_iff {f g : SkewRibbonAYB.Rib} (hf : f.Valid) (hg : g.Valid)
    {L L' : List SkewRibbonAYB.Rib} (hL : SkewRibbonAYB.Rib.IsCanonicalList L)
    (hfL : SkewRibbonAYB.Rib.prod L = f) (hL' : SkewRibbonAYB.Rib.IsCanonicalList L')
    (hgL : SkewRibbonAYB.Rib.prod L' = g) :
    ribbon f.w f.c = ribbon g.w g.c ↔
      List.Forall₂ (fun a b => b = a ∨ b = SkewRibbonAYB.Rib.rev a) L L' := by
  constructor
  · intro h
    have hw : f.w = g.w := SkewRibbonAYB.ribbon_weight_eq hf.1 hg.1 hf.2 hg.2 h
    exact (SkewRibbonAYB.main_iff pairedListsStatement hf hg hw hL hfL hL' hgL).mp
      ((ribbon_eq_iff_G_eq_rib hf hg hw).mp h)
  · intro hrel
    obtain ⟨hw, hG, -⟩ := SkewRibbonClock.Rib.paired_psi_G (fun x hx => (hL.1 x hx).1) hrel
    rw [hfL, hgL] at hw hG
    exact (ribbon_eq_iff_G_eq_rib hf hg hw.symm).mpr hG.symm

/-- `thm:classification` (Billera--Thomas--van Willigenburg), second assertion: the number of
valid ribbons with the ribbon Schur function of `f` is `2 ^ r`, where `r` is the number of
factors in the canonical list of `f` that differ from their reversal. -/
theorem thm_classification_card {f : SkewRibbonAYB.Rib} (hf : f.Valid)
    {L : List SkewRibbonAYB.Rib} (hL : SkewRibbonAYB.Rib.IsCanonicalList L)
    (hfL : SkewRibbonAYB.Rib.prod L = f) :
    Set.ncard {g : SkewRibbonAYB.Rib | g.Valid ∧ ribbon g.w g.c = ribbon f.w f.c} =
      2 ^ (L.countP fun a => decide (SkewRibbonAYB.Rib.rev a ≠ a)) := by
  rw [schurClass_eq_ribbon_eq hf, Set.ncard_coe_finset]
  exact SkewRibbonAYB.main_card pairedListsStatement hf hL hfL

end SkewRibbonTensor
