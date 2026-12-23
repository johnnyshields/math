/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-ribbon-clock/lean/SkewRibbonClock/Core/RepetitionConds.lean (the mixed-derivative route to the repetition and descent steps; reused unchanged)
import SkewRibbonClock.Core.RepetitionDescent

/-!
# The hypotheses of propagation for the descent list

Formalizes `shields-2026-skew-ribbon-clock.tex`, section `sec:repetition` (`prop:repetition`).

For a switch `E` and a descent `L` from the weight `E` (`Valid`), the list `D = E :: L` satisfies
`PropList` (`propList_of_valid`) and `PropHyp` (`propHyp_of_valid`): at every prefix only the next
entry of `D` is allowed by the rule for `X` (`cond1_aux`), and `t_{k-s} = r_k` for every proper
nonempty prefix of weight `s` (`cond2_core`).
Sorry-free.
-/

namespace SkewRibbonClock

open SkewRibbonCoarsenings Finset

section Conds

variable {N : ℕ} {F H : Finset ℕ} {p ℓ : ℕ} {B0 : ZMod p → ℤ} {T : ℕ → ℕ} {m : ℕ}

theorem Valid.one_le_index {F : Finset ℕ} {T : ℕ → ℕ} {j d : ℕ} {L : List ℕ}
    (h : Valid F T j d L) (hL : L ≠ []) : 1 ≤ j := by
  cases h with
  | nil => exact absurd rfl hL
  | cons j' => omega

/-- Strict prefixes of a descent have weight divisible by `T_1`. -/
theorem Valid.dvd_prefix (hch : Chain N F p ℓ T m) {j d : ℕ} {L : List ℕ}
    (h : Valid F T j d L) (hj : j ≤ m + 1) (hd : T 1 ∣ d) :
    ∀ i, i < L.length → T 1 ∣ d + (L.take i).sum := by
  induction h with
  | nil j d => intro i hi; simp at hi
  | cons j d x L hx0 hTx hnTx hne hV ih =>
    intro i hi
    cases i with
    | zero => simpa using hd
    | succ i =>
      have hLne : L ≠ [] := by
        intro h0; subst h0; simp at hi
      have hj1 : 1 ≤ j := hV.one_le_index hLne
      have h1x : T 1 ∣ x := (hch.dvd_le hj1 (by omega)).trans hTx
      have := ih (by omega) (Dvd.dvd.add hd h1x) i (by simpa using hi)
      simpa [List.take_succ_cons, add_assoc] using this

theorem sgn_u_shift (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {s u : ℕ}
    (hu0 : 0 < u) (hu : ¬ ℓ ∣ u) (hs : T 1 ∣ s) (hsu : s + u < N) :
    sgn F u = sgn H (s + u) := by
  have hPer : Per N F ℓ (T 1) := by
    have := hch.per 0 (Nat.zero_le m)
    rwa [hch.zero] at this
  have hℓs : ℓ ∣ s := (hch.ell_dvd (by omega : 1 ≤ m + 1)).trans hs
  have hnl : ¬ ℓ ∣ s + u := fun h => hu ((Nat.dvd_add_right hℓs).mp h)
  have hmod : u ≡ s + u [MOD T 1] := by
    have := ((Nat.modEq_zero_iff_dvd.mpr hs).add_right u).symm
    simpa using this
  rw [← hp.agree (s + u) (by omega) hsu (hp.not_dvd_p hnl)]
  exact Per.eq_of_modEq hp.ell_dvd_N hPer (hch.ell_dvd (by omega : 1 ≤ m + 1)) hu0
    (by omega) (by omega) hsu hu hmod

theorem sgn_y_shift (hp : Profile N F H p ℓ B0) {s y : ℕ} (hy0 : 0 < y)
    (hy : B0 (y : ZMod p) ≠ 0) (hs : ℓ ∣ s) (hsy : s + y < N) :
    sgn F y = sgn H (s + y) := by
  have hB : B0 ((s + y : ℕ) : ZMod p) = B0 (y : ZMod p) := hp.B0_add_dvd hs y
  have hpy : ¬ p ∣ y := not_dvd_of_B0_ne hp hy
  have hB' : B0 ((s + y : ℕ) : ZMod p) ≠ 0 := by rw [hB]; exact hy
  have hpsy : ¬ p ∣ s + y := not_dvd_of_B0_ne hp hB'
  rw [← hp.agree (s + y) (by omega) hsy hpsy]
  have e1 := hp.B0_eq_sgn hy0 (by omega) hpy hy
  have e2 := hp.B0_eq_sgn (by omega : 0 < s + y) hsy hpsy hB'
  rw [← e1, ← e2, hB]

/-- At every strict prefix of the descent only the next entry is allowed by the rule for `X`,
among the remaining entries and the test positions `u`, `y`. -/
theorem cond1_aux (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {u y : ℕ}
    (hu0 : 0 < u) (hu : ¬ ℓ ∣ u) (hy0 : 0 < y) (hy : B0 (y : ZMod p) ≠ 0)
    {j d : ℕ} {L : List ℕ} (hV : Valid F T j d L) (hj : j ≤ m + 1) (hTd : T j ∣ d)
    (h1 : T 1 ∣ d) (hbu : d + L.sum + u < N) (hby : d + L.sum + y < N) :
    ∀ i, i < L.length → ∀ z ∈ (L.toFinset ∪ {u, y}) \ (L.take i).toFinset,
      (sgn F z ≠ sgn H (d + (L.take i).sum + z) ↔ z = L.getD i 0) := by
  induction hV with
  | nil j d => intro i hi; simp at hi
  | cons j d x L hx0 hTx hnTx hne hV ih =>
    intro i hi z hz
    have hlx : ℓ ∣ x := (hch.ell_dvd (by omega : j ≤ m + 1)).trans hTx
    have hℓd : ℓ ∣ d := (hch.ell_dvd hj).trans hTd
    have hsum : L.sum ≤ (x :: L).sum := by simp
    cases i with
    | zero =>
      have hz' : z = x ∨ z ∈ L ∨ z = u ∨ z = y := by
        have := (Finset.mem_sdiff.mp hz).1
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          List.mem_cons] at this
        tauto
      show (sgn F z ≠ sgn H (d + 0 + z) ↔ z = x)
      rcases hz' with hzx | hzL | hzu | hzy
      · rw [hzx]
        have hnd : ¬ T (j + 1) ∣ d + x := fun h => hnTx ((Nat.dvd_add_right hTd).mp h)
        have hnp : ¬ p ∣ d + x := fun h => hnd ((hch.dvd_p _ hj).trans h)
        have hbx : d + x < N := by simp at hbu; omega
        refine ⟨fun _ => rfl, fun _ => ?_⟩
        rw [add_zero, ← hp.agree (d + x) (by omega) hbx hnp]
        exact hne
      · obtain ⟨c, hc, -, hc2⟩ := hV.layer z hzL
        have hzx : z ≠ x := by
          rintro rfl
          exact hc2 ((hch.dvd_le (by omega : c + 1 ≤ j) (by omega)).trans hTx)
        have hz0 : 0 < z := hV.pos z hzL
        have hzs : z ≤ L.sum := List.le_sum_of_mem hzL
        have := sgn_later hp hch (c := c) (j := j + 1) (d := d) (z := z) (by omega) hj hTd hz0
          (by simp at hbu; omega) hc2
        rw [add_zero]
        exact ⟨fun h => absurd this h, fun h => absurd h hzx⟩
      · rw [hzu]
        have hux : u ≠ x := fun h => hu (h ▸ hlx)
        have := sgn_u_shift hp hch hu0 hu h1 (by simp at hbu; omega)
        rw [add_zero]
        exact ⟨fun h => absurd this h, fun h => absurd h hux⟩
      · rw [hzy]
        have hyx : y ≠ x := by
          intro h
          apply hy
          rw [h]
          exact hp.B0_of_dvd hlx
        have := sgn_y_shift hp hy0 hy hℓd (by simp at hby; omega)
        rw [add_zero]
        exact ⟨fun h => absurd this h, fun h => absurd h hyx⟩
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      have hLne : L ≠ [] := by
        intro h0; subst h0; simp at hi'
      have hj1 : 1 ≤ j := hV.one_le_index hLne
      have h1x : T 1 ∣ x := (hch.dvd_le hj1 (by omega)).trans hTx
      have hz' : z ≠ x ∧ z ∉ L.take i ∧ (z ∈ L ∨ z = u ∨ z = y) := by
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset, not_or] at hz2
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
          Finset.mem_singleton] at hz1
        refine ⟨hz2.1, hz2.2, ?_⟩
        rcases hz1 with (h | h) | h | h
        · exact absurd h hz2.1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      obtain ⟨hzx, hzt, hzm⟩ := hz'
      have hzmem : z ∈ (L.toFinset ∪ {u, y}) \ (L.take i).toFinset := by
        refine Finset.mem_sdiff.mpr ⟨?_, by simpa using hzt⟩
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hzm with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have hd' : T j ∣ d + x := Dvd.dvd.add ((hch.dvd j (by omega)).trans hTd) hTx
      have key := ih (by omega) hd' (Dvd.dvd.add h1 h1x) (by simp at hbu; omega)
        (by simp at hby; omega) i hi' z hzmem
      show (sgn F z ≠ sgn H (d + (x + (L.take i).sum) + z) ↔ z = L.getD i 0)
      rw [show d + (x + (L.take i).sum) + z = d + x + (L.take i).sum + z by ring]
      exact key

/-- `t_{k-s} = r_k` for a position `k` off `ℓℤ` and a weight `s < k` divisible by `T_1`. -/
theorem cond2_core (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {s k : ℕ}
    (hs : T 1 ∣ s) (hsk : s < k) (hkN : k < N) (hk : ¬ ℓ ∣ k) :
    sgn (revCuts N H) (k - s) = sgn (revCuts N F) k := by
  have hPer : Per N F ℓ (T 1) := by
    have := hch.per 0 (Nat.zero_le m)
    rwa [hch.zero] at this
  have hℓs : ℓ ∣ s := (hch.ell_dvd (by omega : 1 ≤ m + 1)).trans hs
  rw [sgn_rev N H (by omega) (by omega), sgn_rev N F (by omega) hkN.le]
  have hnk : ¬ ℓ ∣ N - k := fun h => hk ((Nat.dvd_sub_iff_right hkN.le hp.ell_dvd_N).mp h)
  have hnk2 : ¬ ℓ ∣ N - k + s := fun h => hnk ((Nat.dvd_add_left hℓs).mp h)
  rw [show N - (k - s) = (N - k) + s by omega]
  rw [← hp.agree ((N - k) + s) (by omega) (by omega) (hp.not_dvd_p hnk2)]
  have hmod : N - k ≡ N - k + s [MOD T 1] := by
    have := ((Nat.modEq_zero_iff_dvd.mpr hs).add_left (N - k)).symm
    simpa using this
  exact (Per.eq_of_modEq hp.ell_dvd_N hPer (hch.ell_dvd (by omega : 1 ≤ m + 1)) (by omega)
    (by omega) (by omega) (by omega) hnk hmod).symm

/-- A defect `u` and a test position `y` with nonzero level: `u + y ∉ ℓℤ`. -/
theorem not_dvd_add_uy (hp : Profile N F H p ℓ B0) {u y : ℕ} (hneu : Neutral N F H u)
    (hu0 : 0 < u) (huN : u < N) (hu : ¬ ℓ ∣ u) (hy : B0 (y : ZMod p) ≠ 0) :
    ¬ ℓ ∣ u + y := by
  rintro ⟨c, hc⟩
  have hBu : B0 (u : ZMod p) = 0 := (hp.neutral_iff hu0 huN (hp.not_dvd_p hu)).mp hneu
  have hcast := congrArg (Nat.cast : ℕ → ZMod p) hc
  push_cast at hcast
  have h : (y : ZMod p) = -(u : ZMod p) + ((c : ℤ) : ZMod p) * (ℓ : ZMod p) := by
    push_cast
    linear_combination hcast
  apply hy
  rw [hp.B0_cong h, hp.B0_odd, hBu, neg_zero]


/-- The list `E :: L` of a switch and a descent satisfies the shape requirements of
`lem:propagation`. -/
theorem propList_of_valid (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {E : ℕ}
    (hE : E ∈ switches N F H) {L : List ℕ} (hV : Valid F T (m + 1) E L)
    (hbound : E + L.sum < N) : PropList N F H p ℓ (E :: L) := by
  have hEp : p ∣ E := hp.p_dvd_switch E hE
  obtain ⟨hE0, hEN, -⟩ := switch_mem_bounds hE
  refine ⟨List.cons_ne_nil _ _, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_cons.mpr ⟨?_, hV.nodup hch le_rfl⟩
    intro hmem
    obtain ⟨c, hc, h1, h2⟩ := hV.layer E hmem
    exact h2 ((hch.dvd_p _ (by omega)).trans hEp)
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨hE0, hEN⟩
    · exact ⟨hV.pos a ha, by have := List.le_sum_of_mem ha; omega⟩
  · intro a ha
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact hE
  · intro b hb
    have hb' : b ∈ L := by simpa using hb
    obtain ⟨c, hc, h1, h2⟩ := hV.layer b hb'
    exact ⟨(hch.ell_dvd (by omega)).trans h1, fun h => h2 ((hch.dvd_p _ (by omega)).trans h)⟩

/-- Both conditions of `lem:propagation` hold for every test of the list `E :: L`. -/
theorem propHyp_of_valid (hp : Profile N F H p ℓ B0) (hch : Chain N F p ℓ T m) {E : ℕ}
    (hE : E ∈ switches N F H) {L : List ℕ} (hV : Valid F T (m + 1) E L)
    (hTE : T (m + 1) ∣ E) : PropHyp N F H p ℓ B0 (E :: L) := by
  have hEp : p ∣ E := hp.p_dvd_switch E hE
  have hℓE : ℓ ∣ E := hp.ell_dvd.trans hEp
  obtain ⟨hE0, hEN, hEsw⟩ := switch_mem_bounds hE
  intro u hu y hy0 hyB huy
  obtain ⟨hneu, hnu, hu0, huN, -⟩ := hu
  rw [List.sum_cons] at huN huy
  have hBE : B0 (E : ZMod p) = 0 := hp.B0_of_dvd hℓE
  have hT1E : T 1 ∣ E := (hch.dvd_le (by omega) le_rfl).trans hTE
  refine ⟨?_, ?_⟩
  · intro i hi z hz
    cases i with
    | zero =>
      have hz' : z = E ∨ z ∈ L ∨ z = u ∨ z = y := by
        have := (Finset.mem_sdiff.mp hz).1
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton,
          List.mem_cons] at this
        tauto
      show (sgn F z ≠ sgn H (0 + z) ↔ z = E)
      rw [zero_add]
      rcases hz' with hzE | hzL | hzu | hzy
      · rw [hzE]
        exact ⟨fun _ => rfl, fun _ => hEsw⟩
      · obtain ⟨c, hc, h1, h2⟩ := hV.layer z hzL
        have hz0 := hV.pos z hzL
        have hzs : z ≤ L.sum := List.le_sum_of_mem hzL
        have hzp : ¬ p ∣ z := fun h => h2 ((hch.dvd_p _ (by omega)).trans h)
        have hzE : z ≠ E := fun h => hzp (h ▸ hEp)
        have := hp.agree z hz0 (by omega) hzp
        exact ⟨fun h => absurd this h, fun h => absurd h hzE⟩
      · rw [hzu]
        have hux : u ≠ E := fun h => hnu (h ▸ hℓE)
        exact ⟨fun h => absurd hneu.1 h, fun h => absurd h hux⟩
      · rw [hzy]
        have hyE : y ≠ E := fun h => hyB (h ▸ hBE)
        have := hp.agree y hy0 (by omega) (not_dvd_of_B0_ne hp hyB)
        exact ⟨fun h => absurd this h, fun h => absurd h hyE⟩
    | succ i =>
      have hi' : i < L.length := by simpa using hi
      have hz' : z ≠ E ∧ z ∉ L.take i ∧ (z ∈ L ∨ z = u ∨ z = y) := by
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hz
        simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_insert,
          List.mem_toFinset, not_or] at hz2
        simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
          Finset.mem_singleton] at hz1
        refine ⟨hz2.1, hz2.2, ?_⟩
        rcases hz1 with (h | h) | h | h
        · exact absurd h hz2.1
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      obtain ⟨hzE, hzt, hzm⟩ := hz'
      have hzmem : z ∈ (L.toFinset ∪ {u, y}) \ (L.take i).toFinset := by
        refine Finset.mem_sdiff.mpr ⟨?_, by simpa using hzt⟩
        simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        rcases hzm with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      have key := cond1_aux hp hch hu0 hnu hy0 hyB hV le_rfl hTE hT1E (by omega) (by omega)
        i hi' z hzmem
      show (sgn F z ≠ sgn H (E + (L.take i).sum + z) ↔ z = L.getD i 0)
      exact key
  · intro i hi1 hi2
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hi' : i < L.length := by simpa using hi2
    have hpre := hV.dvd_prefix hch le_rfl hT1E i hi'
    have hℓk : ¬ ℓ ∣ (E + L.sum) + u + y := by
      have hℓD : ℓ ∣ E + L.sum := by
        have : ∀ z ∈ L, ℓ ∣ z := by
          intro z hz
          obtain ⟨c, hc, h1, h2⟩ := hV.layer z hz
          exact (hch.ell_dvd (by omega)).trans h1
        have hL : ℓ ∣ L.sum := List.dvd_sum this
        exact Dvd.dvd.add hℓE hL
      intro h
      have h' : ℓ ∣ (E + L.sum) + (u + y) := by rwa [← add_assoc]
      exact not_dvd_add_uy hp hneu hu0 (by omega) hnu hyB ((Nat.dvd_add_right hℓD).mp h')
    have hle : (L.take i).sum ≤ L.sum := by
      have := List.sum_take_add_sum_drop L i
      omega
    show sgn (revCuts N H) (E + L.sum + u + y - (E + (L.take i).sum)) =
      sgn (revCuts N F) (E + L.sum + u + y)
    rw [show E + L.sum + u + y - (E + (L.take i).sum) =
      (E + L.sum + u + y) - (E + (L.take i).sum) from rfl]
    exact cond2_core hp hch hpre (by omega) (by omega) hℓk

end Conds

end SkewRibbonClock
