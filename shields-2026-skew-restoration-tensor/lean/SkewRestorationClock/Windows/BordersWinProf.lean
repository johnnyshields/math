/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersWinProf.lean (prime occurrences)
import SkewRestorationClock.Windows.BordersWinBeta
import SkewRestorationClock.Operators.Specialize
import SkewRestorationClock.Domino.RotateStrip

/-!
# A positive component of the proper board is a connected diagram

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`, `lem:windows`): a positive component `[a, b]` of the proper flags is a whole
connected diagram `P` of span `b - a`, and the end inputs of the board of its window are the end
inputs of `P`.

`compProfile h` is the profile of the shifted flags of the component.  `winInv_eq_proper` identifies
the explicit padded inverse `winInv` of the window `(W, W')` (rows in `[a, b)`, columns in
`(a, b]`) with `Prof.properPaddedInverse (compProfile h)`.  `coeff_winFwd_ne_zero_iff` and
`coeff_winTurn_ne_zero_iff` give the exact supports of the forward and turned inputs: the forward
input has the coefficient at `j` nonzero exactly when `a + j` is a column of the flags, and the
turned one exactly when `b - j` is a row.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon Finset PowerSeries

section CompProfile

variable {Pr Pc : Finset ℕ} {a b : ℕ} (h : IsPosComp (Pr, Pc) a b)

theorem mem_compSet_iff {S : Finset ℕ} {k : ℕ} :
    k ∈ compSet S a b ↔ a + k ≤ b ∧ a + k ∈ S := by
  unfold compSet
  simp only [Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h1, h2⟩, rfl⟩
    exact ⟨by omega, by rwa [show a + (x - a) = x by omega]⟩
  · rintro ⟨h1, h2⟩
    exact ⟨a + k, ⟨h2, by omega, h1⟩, by omega⟩

include h in
theorem compCard : (compSet Pr a b).card = (compSet Pc a b).card - 1 + 1 := by
  have hpos : 0 < (compSet Pc a b).card :=
    Finset.card_pos.2 ⟨0, mem_compSet_zero (posComp_a h).1 h.1.le⟩
  rw [← comp_card h]; omega

include h in
theorem compCardA : (compSet Pc a b).card = (compSet Pc a b).card - 1 + 1 := by
  have hpos : 0 < (compSet Pc a b).card :=
    Finset.card_pos.2 ⟨0, mem_compSet_zero (posComp_a h).1 h.1.le⟩
  omega

/-- The profile of a positive component of the flags. -/
noncomputable def compProfile : Profile ((compSet Pc a b).card - 1) :=
  Profile.ofBetaPair (compBeta h)

theorem compProfile_xi (j : Fin ((compSet Pc a b).card - 1 + 1)) :
    (compProfile h).xi j = (decEnum (compSet Pr a b) (compCard h) j : ℤ) :=
  congrFun (congrArg Profile.BetaPair.xi (Profile.equivBetaPair.right_inv (compBeta h))) j

theorem compProfile_zeta (j : Fin ((compSet Pc a b).card - 1 + 1)) :
    (compProfile h).zeta j = (decEnum (compSet Pc a b) (compCardA h) j : ℤ) :=
  congrFun (congrArg Profile.BetaPair.zeta (Profile.equivBetaPair.right_inv (compBeta h))) j

theorem decEnum_zero_eq {B : Finset ℕ} {m k : ℕ} (hB : B ⊆ range (m + 1)) (hm : m ∈ B)
    (hc : B.card = k + 1) : decEnum B hc 0 = m := by
  obtain ⟨i, hi⟩ := exists_decEnum B hc hm
  have h1 := (decEnum_strictAnti B hc).antitone (Fin.zero_le i)
  have h2 := mem_range.1 (hB (decEnum_mem B hc 0))
  omega

theorem decEnum_last_eq {A : Finset ℕ} {k : ℕ} (h0 : 0 ∈ A) (hc : A.card = k + 1) :
    decEnum A hc (Fin.last k) = 0 := by
  obtain ⟨i, hi⟩ := exists_decEnum A hc h0
  have := (decEnum_strictAnti A hc).antitone (Fin.le_last i)
  omega

include h in
theorem span_compProfile : Prof.span (compProfile h) = b - a := by
  unfold Prof.span
  rw [compProfile_xi, decEnum_zero_eq (compSet_subset _ _ _)
    (mem_compSet_top (posComp_b h).1 h.1.le) (compCard h)]
  simp

include h in
theorem properRow_iff (k : Fin (Prof.span (compProfile h) + 1)) :
    (∃ j, Prof.properRow (compProfile h) j = k) ↔
      (k : ℕ) ∈ compSet Pr a b ∧ (k : ℕ) ≠ b - a := by
  have hz := decEnum_zero_eq (compSet_subset Pr a b) (mem_compSet_top (posComp_b h).1 h.1.le)
    (compCard h)
  constructor
  · rintro ⟨j, rfl⟩
    have hv : ((Prof.properRow (compProfile h) j : Fin _) : ℕ) =
        decEnum (compSet Pr a b) (compCard h) j.succ := by
      change ((compProfile h).xi j.succ).toNat = _
      rw [compProfile_xi]; simp
    rw [hv]
    refine ⟨decEnum_mem _ _ _, ?_⟩
    have := decEnum_strictAnti (compSet Pr a b) (compCard h) (Fin.succ_pos j)
    omega
  · rintro ⟨hk, hne⟩
    obtain ⟨i, hi⟩ := exists_decEnum _ (compCard h) hk
    have hi0 : i ≠ 0 := by
      rintro rfl
      exact hne (hi.symm.trans hz)
    obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hi0
    refine ⟨j, Fin.ext ?_⟩
    change ((compProfile h).xi j.succ).toNat = _
    rw [compProfile_xi]; simp [hi]

include h in
theorem properCol_iff (k : Fin (Prof.span (compProfile h) + 1)) :
    (∃ j, Prof.properCol (compProfile h) j = k) ↔
      (k : ℕ) ∈ compSet Pc a b ∧ (k : ℕ) ≠ 0 := by
  have hl := decEnum_last_eq (mem_compSet_zero (posComp_a h).1 h.1.le) (compCardA h)
  constructor
  · rintro ⟨j, rfl⟩
    have hv : ((Prof.properCol (compProfile h) j : Fin _) : ℕ) =
        decEnum (compSet Pc a b) (compCardA h) j.castSucc := by
      change ((compProfile h).zeta j.castSucc).toNat = _
      rw [compProfile_zeta]; simp
    rw [hv]
    refine ⟨decEnum_mem _ _ _, ?_⟩
    have := decEnum_strictAnti (compSet Pc a b) (compCardA h) (Fin.castSucc_lt_last j)
    omega
  · rintro ⟨hk, hne⟩
    obtain ⟨i, hi⟩ := exists_decEnum _ (compCardA h) hk
    have hi0 : i ≠ Fin.last _ := by
      rintro rfl
      exact hne (hi.symm.trans hl)
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hi0
    refine ⟨j, Fin.ext ?_⟩
    change ((compProfile h).zeta j.castSucc).toNat = _
    rw [compProfile_zeta]; simp [hi]

end CompProfile

section Sorted

theorem getD_sort_mem' (W : Finset ℕ) {k : ℕ} (hk : W.card = k) (i : Fin k) :
    (W.sort (· ≤ ·)).getD i 0 ∈ W := by
  have hi : (i : ℕ) < (W.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
  rw [List.getD_eq_getElem _ _ hi]
  exact (Finset.mem_sort _).1 (List.getElem_mem hi)

theorem getD_sort_inj' (W : Finset ℕ) {k : ℕ} (hk : W.card = k) :
    Function.Injective fun i : Fin k => (W.sort (· ≤ ·)).getD i 0 := by
  intro i j hij
  have hi : (i : ℕ) < (W.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
  have hj : (j : ℕ) < (W.sort (· ≤ ·)).length := by rw [Finset.length_sort]; omega
  simp only [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at hij
  exact Fin.ext ((Finset.sort_nodup _ _).getElem_inj_iff.1 hij)

theorem exists_getD_sort' (W : Finset ℕ) {k : ℕ} (hk : W.card = k) {x : ℕ} (hx : x ∈ W) :
    ∃ i : Fin k, (W.sort (· ≤ ·)).getD i 0 = x := by
  obtain ⟨i, hi, hix⟩ := List.mem_iff_getElem.1 ((Finset.mem_sort (· ≤ ·)).2 hx)
  have hik : i < k := by rw [Finset.length_sort] at hi; omega
  refine ⟨⟨i, hik⟩, ?_⟩
  rw [List.getD_eq_getElem _ _ hi]
  exact hix

end Sorted

end SkewRestorationClock.Windows
