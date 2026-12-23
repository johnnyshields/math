/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.CertificateAssembly
import SkewRibbonTensor.FactorConstruction
import SkewRibbonTensor.PinnedSelection
import SkewRibbonTensor.PinnedTensor

/-!
# Distinguishing counts and a basis of tests

The first changing birth gives an individual count in a selected entry (`thm:certificate`).
Keeping independent rows over the chosen orbits instead gives the tests of `cor:basis`.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings

private lemma profile_weight_pos {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) : 0 < N := by
  rw [hprof.N_eq]
  exact Nat.mul_pos (by have := hprof.three_d; omega) (by have := hprof.three_m; omega)

private lemma oriented_allGridEq {N d : ℕ} {F G G' : Finset ℕ} (hN : 0 < N)
    (hG : IsCutSet N G) (hG' : G' = G ∨ G' = revCuts N G) (hall : AllGridEq N d F G) :
    AllGridEq N d F G' := by
  intro lam hpos hsum
  rw [mult_eq_of_eq_or_rev hN hG hG']
  exact hall lam hpos hsum

private theorem ribbon_eq_of_preserves_all_supported {N d m p : ℕ} {F G G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ) (hG : IsCutSet N G)
    (hG' : G' = G ∨ G' = revCuts N G) (hall : AllGridEq N d F G')
    (hno : ∀ a, IsSupported m (sampleCuts d m F) (sampleCuts d m G') a →
      PreservesAllCols d m F a) : ribbon N F = ribbon N G := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, _, heq⟩ :=
    common_inner_of_no_supported_change hprof hall hno
  rcases hG' with rfl | rfl
  · exact heq
  · exact heq.trans (ribbon_revCuts (profile_weight_pos hprof) hG)

/-- `eq:certificate` for any fitted entry of a prescribed triple at the first supported change.
Even if the selector is zero, the signed inventory formula holds. -/
theorem first_change_certificate_inventory {N d m p u v r k j : ℕ} {F G G' : Finset ℕ}
    {γ : ZMod d → ℤ} (hprof : ProfileData N d m p F G' γ) (hG : IsCutSet N G)
    (hG' : G' = G ∨ G' = revCuts N G) (hall : AllGridEq N d F G')
    (hk : IsFirstSupportedChange d m F G' k) (hchoice : IsTripleChoice d γ u v r)
    (hγr : γ (r : ZMod d) = 0) (hjk : j + k < m) :
    let lam := birthCertificate N d (sampleCuts d m F) (sampleCuts d m G') u v r k j
    let Δ : ℤ := (mult N F lam : ℤ) - (mult N G lam : ℤ)
    (multFactorial (Bfamily N d u v r k j) : ℤ) * Δ =
        γ (v : ZMod d) * birthSign (sampleCuts d m F) (sampleCuts d m G') k *
          selector d γ F u r k j ∧
      (selector d γ F u r k j ≠ 0 → |Δ| = 1 ∨ |Δ| = 2) := by
  have hb := (firstSupportedChange_iff_first_changing_birth.mp hk).2.1
  have hdiag := (prop_diagonal hprof hall hchoice hγr
    (sampleR_mul_colDelta_eq_zero_before_first_change hk)).2 j hjk
  exact birth_certificate_inventory hprof hG hG' hchoice hjk hb hdiag

open Classical in
/-- Choose the exterior of the first changing birth in the entry selected at that displacement.
The comparison of columns uses only the off-grid differences, and the birth computation uses
only `P` and `Q`. -/
noncomputable def chooseBirthCertificate {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    {oc : OrbitChoice d m F γ} (sel : PinnedSelection d m F γ oc) (N : ℕ) (P Q : Finset ℕ) :
    Option (SelectedEntry × Multiset ℕ) :=
  if hex : ∃ k < m, isBirth P Q k ∧ ¬ PreservesAllCols d m F k then
    let k := Nat.find hex
    (sel.select k).map fun (u, v, r, j) => (⟨k, u, v, r, j⟩, birthCertificate N d P Q u v r k j)
  else none

/-- `thm:certificate`: with all-grid agreement, the birth procedure either certifies Schur equality
or returns a multiset in a selected entry with the claimed part and discrepancy bounds. -/
theorem thm_certificate {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hG : IsCutSet N G)
    (hG' : G' = G ∨ G' = revCuts N G) (hall : AllGridEq N d F G)
    (oc : OrbitChoice d m F γ) (sel : PinnedSelection d m F γ oc) :
    let out := chooseBirthCertificate sel N (sampleCuts d m F) (sampleCuts d m G')
    (out = none ∧ ribbon N F = ribbon N G) ∨
      ∃ e lam, out = some (e, lam) ∧ e ∈ sel.entries ∧
        (∃ ν : Multiset ℕ, (∀ a ∈ ν, 0 < a) ∧ ν.sum = e.k ∧
          lam = Bfamily N d e.u e.v e.r e.k e.j + ν.map (d * ·)) ∧
        lam.card ≤ 3 + Nat.log 2 (m - 1) ∧
        (let Δ : ℤ := (mult N F lam : ℤ) - (mult N G lam : ℤ); |Δ| = 1 ∨ |Δ| = 2) := by
  classical
  dsimp only
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  have hall' := oriented_allGridEq (profile_weight_pos hprof) hG hG' hall
  by_cases hex : ∃ k < m, isBirth P Q k ∧ ¬ PreservesAllCols d m F k
  · let k := Nat.find hex
    obtain ⟨hkm, hb, hchange⟩ := Nat.find_spec hex
    have hk : IsFirstSupportedChange d m F G' k :=
      firstSupportedChange_iff_first_changing_birth.mpr ⟨hkm, hb, hchange, fun a ha hba => by
        by_contra hnp
        exact Nat.find_min hex ha ⟨lt_trans ha hkm, hba, hnp⟩⟩
    obtain ⟨hk_le, t, j₀, hjk, hne⟩ := first_change_has_chosen_selector hprof hall' hk
      (orbitTriple oc) (fun t => (orbitTriple_spec oc t).2.2.2) (orbitTriple_covers oc)
    have ht := orbitTriple_spec oc t
    have hsome := sel.complete k hk.1.2.1 hk_le
      ⟨(orbitTriple oc t).1, (orbitTriple oc t).2.1, (orbitTriple oc t).2.2, j₀,
        ht.1, by omega, hne⟩
    cases he : sel.select k with
    | none => simp [he] at hsome
    | some x =>
      obtain ⟨u, v, r, j⟩ := x
      obtain ⟨_, _, hmem, hfit, hne⟩ := sel.mem_spec k u v r j he
      obtain ⟨_, _, hγr, _, hc⟩ := oc.valid _ hmem
      have hi := first_change_certificate_inventory hprof hG hG' hall' hk hc hγr
        (show j + k < m by omega)
      refine Or.inr ⟨⟨k, u, v, r, j⟩, birthCertificate N d P Q u v r k j, ?_,
        (sel.mem_entries_iff _).mpr he, ⟨birthExt P Q k, birthExt_pos hb, birthExt_sum hb, rfl⟩,
        certificate_card_parts hprof.three_m hk_le hb, hi.2 hne⟩
      rw [chooseBirthCertificate, dite_eq_left hex]
      change (sel.select k).map _ = _
      rw [he]; rfl
  · have hno : ∀ a < m, isBirth P Q a → PreservesAllCols d m F a := by
      intro a ha hb
      by_contra hnp
      exact hex ⟨a, ha, hb, hnp⟩
    refine Or.inl ⟨?_, ribbon_eq_of_preserves_all_supported hprof hG hG' hall'
      (preservesAllCols_of_no_changing_birth hno)⟩
    rw [chooseBirthCertificate, dite_eq_right hex]

/-- The independent birth comparisons for the given orbit choices and sampled cut sets. -/
noncomputable def OrbitChoice.certificateBasis {d m : ℕ} {F : Finset ℕ} {γ : ZMod d → ℤ}
    (oc : OrbitChoice d m F γ) (N : ℕ) (P Q : Finset ℕ) : List (Multiset ℕ) :=
  birthBasis N d m γ (orbitTriple oc) P Q

/-- `cor:basis`: the prescribed list has at most `b * (m - D)` multisets, with `b` the number of
represented target orbits and `D` the birth gcd. Their counts agree exactly for Schur-equal
pairs.
**Differs from the paper's route.** The greedy reduction uses unrestricted words on singleton
orbits rather than imposing palindromicity before selecting rows. The list may be longer, but
the bound comes from the same periodic kernel and the rows agree on the actual columns. -/
theorem cor_basis {N d m p : ℕ} {F G G' : Finset ℕ} {γ : ZMod d → ℤ}
    (hprof : ProfileData N d m p F G' γ) (hG : IsCutSet N G)
    (hG' : G' = G ∨ G' = revCuts N G) (hall : AllGridEq N d F G) (oc : OrbitChoice d m F γ) :
    let P := sampleCuts d m F
    let Q := sampleCuts d m G'
    let tests := oc.certificateBasis N P Q
    tests.length ≤ oc.orbitKeys.card * (m - birthGcd m P Q) ∧
      (∀ lam ∈ tests, lam.card ≤ 3 + Nat.log 2 (m - 1)) ∧
      ((∀ lam ∈ tests, mult N F lam = mult N G lam) ↔ ribbon N F = ribbon N G) := by
  dsimp only
  let P := sampleCuts d m F
  let Q := sampleCuts d m G'
  have hN := profile_weight_pos hprof
  have hall' := oriented_allGridEq hN hG hG' hall
  obtain ⟨hlen, hcard⟩ := birthBasis_bounds (N := N) hprof.three_m γ (orbitTriple oc) P Q
  refine ⟨hlen, hcard, ⟨?_, fun heq lam _ => (ribbon_eq_iff_mult_eq hN hprof.hF hG).mp heq lam⟩⟩
  intro hagree
  rcases first_change_or_preserves_all_supported (d := d) (m := m) (F := F) (G' := G') with
    ⟨k, hk⟩ | hno
  · obtain ⟨t, j, hjk, hs, hmem⟩ := birthBasis_has_first_change hprof hall' hk (orbitTriple oc)
      (fun t => (orbitTriple_spec oc t).2.2.2) (fun t => (orbitTriple_spec oc t).2.2.1)
      (orbitTriple_covers oc)
    have hcount := hagree _ hmem
    have hspec := orbitTriple_spec oc t
    have hdiff := (first_change_certificate_inventory hprof hG hG' hall' hk hspec.2.2.2
      hspec.2.2.1 hjk).2 hs
    rw [hcount, sub_self, abs_zero] at hdiff
    omega
  · exact ribbon_eq_of_preserves_all_supported hprof hG hG' hall' hno

end SkewRibbonTensor
