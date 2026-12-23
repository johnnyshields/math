/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonCuts.ResiduesReq

/-!
# Terminal residues: `thm:positions`(ii)

Formalizes `shields-2026-skew-ribbon-cuts.tex`, section `sec:residues` (proof of
`thm:positions`(ii)).

For ribbons `P ≠ Q` with equal inventories let `b` be the least divisor of `n` such that the graph
on `{0, …, n-1}` with the births below `n - b` as edge distances connects every residue class
modulo `b` (`exists_min_req`).  Every birth below `n - b` is a multiple of `b`
(`births_dvd_least`).  On the graph `H_{n-b}`, the component property for the pair and for the
turned pair (`births_reflect`) makes the bits of both words agree and repeat modulo `b` off the
`b`-grid, so `b` is a common inner weight (`innerBits_of_least`).  Every common inner weight divides
all births, hence `b`, which is therefore `D(P, Q)`; the classes of `H_{n-1}` are the residues
modulo `b`.  Equal words have no births and `D = n`.
-/

namespace SkewRibbonCuts

open SkewRibbonCoarsenings Finset

/-- If every birth below `n - b` is a multiple of `b` and `Req b` holds, the bits of both words
agree and repeat modulo `b` off the `b`-grid. -/
lemma innerBits_of_hdiv {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {b : ℕ} (hb0 : 0 < b) (hbn : b < n) (hbd : b ∣ n)
    (hreq : Req P Q n b) (hdiv : ∀ v ∈ births P Q (n - 1), v < n - b → b ∣ v) :
    InnerBits n P Q b := by
  classical
  have hbd' := hbd
  obtain ⟨m, hm⟩ := hbd
  have hm2 : 2 ≤ m := by
    by_contra h
    have : m ≤ 1 := by omega
    have : b * m ≤ b * 1 := Nat.mul_le_mul_left _ this
    omega
  set t0 := n - b with ht0
  have hbt0 : b ≤ t0 := by
    have : b * 2 ≤ b * m := Nat.mul_le_mul_left _ hm2
    omega
  have hbt0d : b ∣ t0 := Nat.dvd_sub hbd' dvd_rfl
  have hbirth : ∀ v ∈ births P Q t0, b ∣ v := by
    intro v hv
    have hv' : v ∈ births P Q (n - 1) := births_mono (by omega : t0 ≤ n - 1) hv
    rcases lt_or_eq_of_le (births_subset hv).2 with h | h
    · exact hdiv v hv' h
    · rw [h]; exact hbt0d
  have hcp := hcp_births P Q t0
  have hcp' := hcp_births (revCuts n P) (revCuts n Q) t0
  rw [births_reflect hP hQ hG t0 (by omega)] at hcp'
  have hnoreach : ∀ x, ¬ b ∣ x → ¬ Reach (births P Q t0) t0 0 x := by
    intro x hnd h
    exact hnd (Nat.modEq_zero_iff_dvd.1 (reach_modEq hbirth h).symm)
  have low : ∀ x, 1 ≤ x → x ≤ t0 → ¬ b ∣ x →
      (x ∈ P ↔ x ∈ Q) ∧ (x ∈ revCuts n P ↔ x ∈ revCuts n Q) := fun x h1 h2 hnd =>
    ⟨(hcp t0 le_rfl x x h1 h2 h2 (hnoreach x hnd) Relation.ReflTransGen.refl).2,
      (hcp' t0 le_rfl x x h1 h2 h2 (hnoreach x hnd) Relation.ReflTransGen.refl).2⟩
  have hnd_compl : ∀ x, x ≤ n → ¬ b ∣ x → ¬ b ∣ n - x := fun x hx hnd h =>
    hnd (by
      have := Nat.dvd_sub hbd' h
      rwa [show n - (n - x) = x by omega] at this)
  have agree : ∀ x, 0 < x → x < n → ¬ b ∣ x → (x ∈ P ↔ x ∈ Q) := by
    intro x hx hxn hnd
    by_cases hxt : x ≤ t0
    · exact (low x hx hxt hnd).1
    · have := (low (n - x) (by omega) (by omega) (hnd_compl x hxn.le hnd)).2
      rw [mem_revCuts_iff hP (by omega), mem_revCuts_iff hQ (by omega),
        show n - (n - x) = x by omega] at this
      exact this
  have step : ∀ u d, d ∈ births P Q (n - 1) → d < n - b → u + d ≤ n - 1 → ¬ b ∣ u →
      (u ∈ P ↔ u + d ∈ P) := by
    intro u d hd hdlt hud hnd
    have hbd1 : b ∣ d := hdiv d hd hdlt
    have hu1 : 1 ≤ u := Nat.pos_of_ne_zero (fun h => hnd (h ▸ dvd_zero b))
    by_cases hle : u + d ≤ t0
    · have hdb : d ∈ births P Q t0 := (mem_births_iff_le (by omega : t0 ≤ n - 1)).2 ⟨hd, by omega⟩
      have hr : Reach (births P Q t0) t0 u (u + d) :=
        Relation.ReflTransGen.single ⟨by omega, hle, d, hdb, Or.inl rfl⟩
      exact (hcp t0 le_rfl u (u + d) hu1 (by omega) hle (hnoreach u hnd) hr).1
    · have hdt : d + b ≤ t0 := by
        have := Nat.le_of_dvd (by omega : 0 < t0 - d) (Nat.dvd_sub hbt0d hbd1)
        omega
      have hdb : d ∈ births P Q t0 := (mem_births_iff_le (by omega : t0 ≤ n - 1)).2 ⟨hd, by omega⟩
      have hx1 : ¬ b ∣ n - (u + d) := hnd_compl (u + d) (by omega) (fun h =>
        hnd ((Nat.dvd_add_left hbd1).1 h))
      have hr : Reach (births P Q t0) t0 (n - (u + d)) (n - u) :=
        Relation.ReflTransGen.single ⟨by omega, by omega, d, hdb, Or.inl (by omega)⟩
      have := (hcp' t0 le_rfl (n - (u + d)) (n - u) (by omega) (by omega) (by omega)
        (hnoreach _ hx1) hr).1
      rw [mem_revCuts_iff hP (by omega), mem_revCuts_iff hP (by omega),
        show n - (n - (u + d)) = u + d by omega, show n - (n - u) = u by omega] at this
      exact this.symm
  have hEdvd : ∀ d ∈ edgeSet P Q n b, b ∣ d := fun d hd =>
    hdiv d (mem_edgeSet.1 hd).1 (mem_edgeSet.1 hd).2
  have const : ∀ x y, 0 < x → x < n → 0 < y → y < n → x ≡ y [MOD b] → ¬ b ∣ x →
      (x ∈ P ↔ y ∈ P) := by
    intro x y hx hxn hy hyn hxy hnd
    have hr := hreq x y (by omega) (by omega) hxy
    have key : ∀ y', Reach (edgeSet P Q n b) (n - 1) x y' → (x ∈ P ↔ y' ∈ P) := by
      intro y' h
      induction h with
      | refl => exact Iff.rfl
      | @tail c y' hxc hcy ih =>
        have hcx : x ≡ c [MOD b] := reach_modEq hEdvd hxc
        have hnc : ¬ b ∣ c := fun h => hnd (Nat.modEq_zero_iff_dvd.1 (hcx.trans
          (Nat.modEq_zero_iff_dvd.2 h)))
        obtain ⟨hc, hy', d, hd, hd'⟩ := hcy
        rw [mem_edgeSet] at hd
        have hbd2 := hEdvd d (mem_edgeSet.2 hd)
        rcases hd' with h | h
        · subst h
          exact ih.trans (step c d hd.1 hd.2 hy' hnc)
        · subst h
          have hny : ¬ b ∣ y' := fun h => hnc ((Nat.dvd_add_left hbd2).2 h)
          exact ih.trans (step y' d hd.1 hd.2 hc hny).symm
    exact key y hr
  exact ⟨agree, const⟩

/-- For the least connecting modulus `b`, the bits of both words agree and repeat modulo `b` off
the `b`-grid. -/
lemma innerBits_of_least {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) {b : ℕ} (hb0 : 0 < b) (hbn : b < n) (hbd : b ∣ n)
    (hreq : Req P Q n b) (hmin : ∀ c, 0 < c → c ∣ n → Req P Q n c → b ≤ c) :
    InnerBits n P Q b :=
  innerBits_of_hdiv hP hQ hG hb0 hbn hbd hreq
    (fun v hv hvb => births_dvd_least hb0 hbn hbd hreq hmin hv hvb)

/-- The common inner weight `b` and the residues: `thm:positions`(ii) for `P ≠ Q`. -/
lemma residues_ne {n : ℕ} {P Q : Finset ℕ} (hP : IsCutSet n P) (hQ : IsCutSet n Q)
    (hG : G n P = G n Q) (hn : 0 < n) (hne : P ≠ Q) :
    ∃ b, 0 < b ∧ CommonInner n P Q b ∧ (∀ e, CommonInner n P Q e → e ∣ b) ∧
      ∀ a a', a ≤ n - 1 → a' ≤ n - 1 → (finest P Q (n - 1) a a' ↔ a ≡ a' [MOD b]) := by
  obtain ⟨b, hb0, hbn, hbd, hreq, hmin⟩ := exists_min_req hP hQ hG hn hne
  have hbits := innerBits_of_least hP hQ hG hb0 hbn hbd hreq hmin
  have hci : CommonInner n P Q b := (commonInner_iff hP hQ hb0 hbd).2 hbits
  have hall : ∀ v ∈ births P Q (n - 1), b ∣ v := births_dvd hbits (n - 1) (by omega)
  refine ⟨b, hb0, hci, ?_, ?_⟩
  · intro e he
    have hbitse := (commonInner_iff hP hQ he.1 he.2.1).1 he
    have hall' := births_dvd hbitse (n - 1) (by omega)
    have hr := hreq 0 b (Nat.zero_le _) (by omega) (Nat.modEq_zero_iff_dvd.2 dvd_rfl).symm
    have := reach_modEq (fun d hd => hall' d (mem_edgeSet.1 hd).1) hr
    exact Nat.modEq_zero_iff_dvd.1 this.symm
  · intro a a' ha ha'
    constructor
    · intro h
      exact reach_modEq hall h
    · intro h
      exact reach_mono (Finset.filter_subset _ _) le_rfl (hreq a a' ha ha' h)

/-- The common inner weight `n` and the singleton classes: `thm:positions`(ii) for `P = Q`. -/
lemma residues_eq {n : ℕ} {P : Finset ℕ} (hP : IsCutSet n P) (hn : 0 < n) :
    ∃ b, 0 < b ∧ CommonInner n P P b ∧ (∀ e, CommonInner n P P e → e ∣ b) ∧
      ∀ a a', a ≤ n - 1 → a' ≤ n - 1 → (finest P P (n - 1) a a' ↔ a ≡ a' [MOD b]) := by
  refine ⟨n, hn, ?_, fun e he => he.2.1, ?_⟩
  · refine (commonInner_iff hP hP hn dvd_rfl).2 ⟨fun _ _ _ _ => Iff.rfl, ?_⟩
    intro x y _ hxn _ hyn hxy _
    have : x = y := by
      have := hxy
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hxn, Nat.mod_eq_of_lt hyn] at this
    rw [this]
  · intro a a' ha ha'
    unfold finest
    rw [births_self]
    constructor
    · intro h
      have : a = a' := by
        rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hc, _⟩
        · exact h
        · obtain ⟨_, _, d, hd, _⟩ := hc
          simp at hd
      rw [this]
    · intro h
      have : a = a' := by
        unfold Nat.ModEq at h
        rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
      rw [this]
      exact Relation.ReflTransGen.refl

open Classical in
/-- `D(P, Q)` is the greatest of the common inner weights when one of them is divisible by all. -/
lemma commonInnerWeight_eq {n : ℕ} {P Q : Finset ℕ} (hn : 0 < n) {b : ℕ}
    (hb : CommonInner n P Q b) (hdvd : ∀ e, CommonInner n P Q e → e ∣ b) :
    commonInnerWeight n P Q = b := by
  unfold commonInnerWeight
  apply le_antisymm
  · refine Finset.sup_le fun e he => ?_
    rw [Finset.mem_filter] at he
    exact Nat.le_of_dvd hb.1 (hdvd e he.2)
  · exact Finset.le_sup (f := id)
      (Finset.mem_filter.2 ⟨Nat.mem_divisors.2 ⟨hb.2.1, hn.ne'⟩, hb⟩)

/-- The terminal data of `thm:positions`(ii). -/
lemma residues_main {n : ℕ} {P Q : Finset ℕ} (hn : 0 < n) (hP : IsCutSet n P)
    (hQ : IsCutSet n Q) (hG : G n P = G n Q) :
    CommonInner n P Q (commonInnerWeight n P Q) ∧
      (∀ e, CommonInner n P Q e → e ∣ commonInnerWeight n P Q) ∧
      ∀ a a', a ≤ n - 1 → a' ≤ n - 1 →
        (finest P Q (n - 1) a a' ↔ a ≡ a' [MOD commonInnerWeight n P Q]) := by
  by_cases hPQ : P = Q
  · subst hPQ
    obtain ⟨b, hb0, hb, hdvd, hfin⟩ := residues_eq hP hn
    have := commonInnerWeight_eq hn hb hdvd
    rw [this]
    exact ⟨hb, hdvd, hfin⟩
  · obtain ⟨b, hb0, hb, hdvd, hfin⟩ := residues_ne hP hQ hG hn hPQ
    have := commonInnerWeight_eq hn hb hdvd
    rw [this]
    exact ⟨hb, hdvd, hfin⟩

/-- `thm:positions`(ii): at `t = n - 1` the classes are the residues modulo `D(P, Q)`.

  **Differs from the paper's route.** The least modulus connecting every residue is taken over all
  divisors of `n` (not only divisors of the gcd of the switches), and the bound `3g \le n` is not
  used. -/
theorem finest_residues {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) :
    ∀ a ≤ n - 1, ∀ b ≤ n - 1,
      finest P Q (n - 1) a b ↔ a ≡ b [MOD commonInnerWeight n P Q] :=
  fun a ha b hb => (residues_main h.pos h.hP h.hQ h.hG).2.2 a b ha hb

/-- `thm:positions`(ii): every common inner weight divides `D(P, Q)`. -/
theorem commonInner_dvd {n : ℕ} {P Q : Finset ℕ} (h : PositionHyp n P Q) {e : ℕ}
    (he : CommonInner n P Q e) : e ∣ commonInnerWeight n P Q :=
  (residues_main h.pos h.hP h.hQ h.hG).2.1 e he

end SkewRibbonCuts
