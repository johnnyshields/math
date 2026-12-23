/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonTensor.Defs

/-!
# Orientation, spacing, and triple choices

Formalizes `shields-2026-skew-ribbon-tensor.tex`, section `sec:orientation` (`eq:pair`,
`eq:triple`, `eq:signed`, `lem:tournament`, `prop:profile`) and the orientation/choice setup
(`eq:profile`, `eq:choice`) of `subsec:results`.

Given two cut sets `F, G` of weight `N` agreeing through three parts (`EqThroughThree`),
`eq_pair_of_eqThroughThree` derives `eq:pair`, `eq_triple_of_twoBlockEq` states the labeled
three-part identity `eq:triple`, and `eq_signed_of_eqThroughThree` derives `eq:signed`.
`tournament` proves `lem:tournament` by the bipartite tournament and quotient descent of the
paper.  `exists_aligned_reading` selects the unique reading `G' ∈ {G, revCuts N G}` agreeing
with `F` at the first asymmetric step, `exists_profile` builds `ProfileData`, and
`exists_triple_choice` produces a choice `IsTripleChoice` for any neutral residue (`eq:choice`).
Sorry-free.
-/

namespace SkewRibbonTensor

open SkewRibbonCoarsenings Finset

/-! ### `lem:tournament`: bipartite tournament and quotient descent -/

section Tournament

private theorem card_quot_lt {G QG : Type*} [Fintype G] [Fintype QG] (f : G → QG)
    (hsurj : Function.Surjective f) {q z : G} (hfq : f q = f z) (hqz : q ≠ z) :
    Fintype.card QG < Fintype.card G := by
  classical
  let g := Function.surjInv hsurj
  have hg : Function.RightInverse g f := Function.rightInverse_surjInv hsurj
  have hnot : ¬ (q ∈ Finset.univ.image g ∧ z ∈ Finset.univ.image g) := by
    rintro ⟨hqim, hzim⟩
    obtain ⟨yq, -, hyq⟩ := Finset.mem_image.mp hqim
    obtain ⟨yz, -, hyz⟩ := Finset.mem_image.mp hzim
    have heq : yq = yz := by
      calc yq = f (g yq) := (hg yq).symm
        _ = f q := by rw [hyq]
        _ = f z := hfq
        _ = f (g yz) := by rw [hyz]
        _ = yz := hg yz
    exact hqz (by rw [← hyq, ← hyz, heq])
  have hsub : Finset.univ.image g ⊂ (Finset.univ : Finset G) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.subset_univ _, fun heq => hnot ?_⟩
    rw [heq]
    exact ⟨Finset.mem_univ _, Finset.mem_univ _⟩
  have hlt := Finset.card_lt_card hsub
  rwa [Finset.card_image_of_injective _ hg.injective, Finset.card_univ, Finset.card_univ] at hlt

private theorem tournament_sink_of_no_rect {G : Type*} [AddCommGroup G]
    {P Q : Finset G} (hP : P.Nonempty) (hPP : ∀ x ∈ P, -x ∉ P) (hQQ : ∀ x ∈ Q, -x ∉ Q)
    (hPQ : ∀ x ∈ P, x ∉ Q)
    (hsum : ∀ x ∈ P, ∀ y ∈ Q, (x + y ∈ P ∨ x + y ∈ Q) ∧ (x - y ∈ P ∨ y - x ∈ Q)) :
    (∃ q ∈ Q, ∀ p ∈ P, p + q ∈ P) ∨ (∃ p ∈ P, ∀ q ∈ Q, p + q ∈ Q) := by
  classical
  have hPPnQ : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ + p₂ ∉ Q := by
    intro p₁ hp₁ p₂ hp₂ hpq
    rcases (hsum p₁ hp₁ (p₁ + p₂) hpq).2 with h1 | h1
    · rw [show p₁ - (p₁ + p₂) = -p₂ by abel] at h1; exact hPP p₂ hp₂ h1
    · rw [show p₁ + p₂ - p₁ = p₂ by abel] at h1; exact hPQ p₂ hp₂ h1
  have hQQnP : ∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ + q₂ ∉ P := by
    intro q₁ hq₁ q₂ hq₂ hqp
    rcases (hsum (q₁ + q₂) hqp q₁ hq₁).2 with h1 | h1
    · rw [show q₁ + q₂ - q₁ = q₂ by abel] at h1; exact hPQ q₂ h1 hq₂
    · rw [show q₁ - (q₁ + q₂) = -q₂ by abel] at h1; exact hQQ q₂ hq₂ h1
  let V := {p : G // p ∈ P} ⊕ {q : G // q ∈ Q}
  let edge : V → V → Prop := fun v w =>
    match v, w with
    | Sum.inl p, Sum.inr q => p.1 + q.1 ∈ P
    | Sum.inr q, Sum.inl p => p.1 + q.1 ∉ P
    | _, _ => False
  have no_rect : ∀ p₁ p₂ : {p : G // p ∈ P}, ∀ q₁ q₂ : {q : G // q ∈ Q},
      ¬ (edge (Sum.inl p₁) (Sum.inr q₁) ∧ edge (Sum.inr q₁) (Sum.inl p₂) ∧
         edge (Sum.inl p₂) (Sum.inr q₂) ∧ edge (Sum.inr q₂) (Sum.inl p₁)) := by
    rintro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ ⟨h11, h21, h22, h12⟩
    change p₁ + q₁ ∈ P at h11
    change p₂ + q₁ ∉ P at h21
    change p₂ + q₂ ∈ P at h22
    change p₁ + q₂ ∉ P at h12
    have h21Q : p₂ + q₁ ∈ Q := (hsum p₂ hp₂ q₁ hq₁).1.resolve_left h21
    have h12Q : p₁ + q₂ ∈ Q := (hsum p₁ hp₁ q₂ hq₂).1.resolve_left h12
    have hsPQ : p₁ + q₁ + q₂ ∈ P ∨ p₁ + q₁ + q₂ ∈ Q := (hsum (p₁ + q₁) h11 q₂ hq₂).1
    have hsP : p₁ + q₁ + q₂ ∉ P := by
      rw [show p₁ + q₁ + q₂ = (p₁ + q₂) + q₁ by abel]; exact hQQnP _ h12Q _ hq₁
    have hsQ : p₁ + q₁ + q₂ ∈ Q := hsPQ.resolve_left hsP
    have htPQ : p₂ + (p₁ + q₁ + q₂) ∈ P ∨ p₂ + (p₁ + q₁ + q₂) ∈ Q := (hsum p₂ hp₂ _ hsQ).1
    have htQ : p₂ + (p₁ + q₁ + q₂) ∉ Q := by
      rw [show p₂ + (p₁ + q₁ + q₂) = (p₂ + q₂) + (p₁ + q₁) by abel]; exact hPPnQ _ h22 _ h11
    have htP : p₂ + (p₁ + q₁ + q₂) ∉ P := by
      rw [show p₂ + (p₁ + q₁ + q₂) = (p₂ + q₁) + (p₁ + q₂) by abel]; exact hQQnP _ h21Q _ h12Q
    exact htPQ.elim htP htQ
  by_contra hnosink
  push Not at hnosink
  have hall : ∀ v : V, ∃ w : V, edge v w := by
    intro v
    rcases v with ⟨p, hp⟩ | ⟨q, hq⟩
    · obtain ⟨q, hq, hnq⟩ := hnosink.2 p hp
      exact ⟨Sum.inr ⟨q, hq⟩, (hsum p hp q hq).1.resolve_right hnq⟩
    · obtain ⟨p, hp, hnp⟩ := hnosink.1 q hq
      exact ⟨Sum.inl ⟨p, hp⟩, hnp⟩
  let IsCycle : ℕ → (ℕ → V) → Prop := fun L c =>
    1 ≤ L ∧ (∀ m, m + 1 < L → edge (c m) (c (m + 1))) ∧ edge (c (L - 1)) (c 0)
  have hex : ∃ L : ℕ, ∃ c : ℕ → V, IsCycle L c := by
    let nxt : V → V := fun v => Classical.choose (hall v)
    have hnxt : ∀ v, edge v (nxt v) := fun v => Classical.choose_spec (hall v)
    obtain ⟨p₀, hp₀⟩ := hP
    let f : ℕ → V := fun n => nxt^[n] (Sum.inl ⟨p₀, hp₀⟩)
    have hcard : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
      rw [Fintype.card_fin]; omega
    obtain ⟨i, j, hij, hfeq⟩ :=
      Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card V + 1) => f k.val) hcard
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    have hcyc : ∀ a b : ℕ, a < b → f a = f b → IsCycle (b - a) (fun m => f (a + m)) := by
      intro a b hab hfab
      refine ⟨by omega, fun m _ => ?_, ?_⟩
      · have h1 : f (a + (m + 1)) = nxt (f (a + m)) := by
          change nxt^[a + (m + 1)] _ = nxt (nxt^[a + m] _)
          rw [show a + (m + 1) = (a + m) + 1 by omega, Function.iterate_succ_apply']
        change edge (f (a + m)) (f (a + (m + 1)))
        rw [h1]
        exact hnxt _
      · change edge (f (a + (b - a - 1))) (f (a + 0))
        rw [show a + (b - a - 1) = b - 1 by omega, add_zero]
        have heq := hnxt (f (b - 1))
        have hf1 : nxt (f (b - 1)) = f b := by
          change nxt (nxt^[b - 1] _) = nxt^[b] _
          rw [← Function.iterate_succ_apply' nxt (b - 1) _, show (b - 1).succ = b by omega]
        rw [hf1, ← hfab] at heq
        exact heq
    rcases lt_or_gt_of_ne hne with hij' | hji'
    · exact ⟨j.val - i.val, _, hcyc i.val j.val hij' hfeq⟩
    · exact ⟨i.val - j.val, _, hcyc j.val i.val hji' hfeq.symm⟩
  let L := Nat.find hex
  obtain ⟨c, hL1, hcstep, hclast⟩ := Nat.find_spec hex
  have hmin : ∀ L' < L, ¬ ∃ c' : ℕ → V, IsCycle L' c' := fun L' hL' => Nat.find_min hex hL'
  let isL : V → Bool := fun v => match v with | Sum.inl _ => true | Sum.inr _ => false
  have hedge_isL : ∀ u v, edge u v → isL u ≠ isL v := by
    intro u v huv
    rcases u with p | q <;> rcases v with p' | q'
    · exact False.elim huv
    · simp [isL]
    · simp [isL]
    · exact False.elim huv
  have hc_alt : ∀ m, m < L → (isL (c m) = isL (c 0) ↔ m % 2 = 0) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      have hne := hedge_isL _ _ (hcstep m (by omega))
      have ihm := ih (by omega)
      cases hcm : isL (c m) <;> cases hcm1 : isL (c (m + 1)) <;> cases hc0 : isL (c 0) <;>
        simp_all <;> omega
  have hL_even : L % 2 = 0 := by
    have hne := hedge_isL _ _ hclast
    have h1 := hc_alt (L - 1) (by omega)
    have hmod : (L - 1) % 2 ≠ 0 := fun h => hne (h1.mpr h)
    omega
  change ∀ m, m + 1 < L → edge (c m) (c (m + 1)) at hcstep
  change edge (c (L - 1)) (c 0) at hclast
  have hL_ne2 : L ≠ 2 := by
    intro h2
    have e01 : edge (c 0) (c 1) := hcstep 0 (by omega)
    have e10 : edge (c 1) (c 0) := by rw [h2] at hclast; exact hclast
    rcases h0 : c 0 with p | q <;> rcases h1 : c 1 with p' | q' <;> rw [h0, h1] at e01 e10
    · exact False.elim e01
    · exact absurd e01 e10
    · exact absurd e10 e01
    · exact False.elim e01
  have hL_ne4 : L ≠ 4 := by
    intro h4
    have e01 : edge (c 0) (c 1) := hcstep 0 (by omega)
    have e12 : edge (c 1) (c 2) := hcstep 1 (by omega)
    have e23 : edge (c 2) (c 3) := hcstep 2 (by omega)
    have e30 : edge (c 3) (c 0) := by rw [h4] at hclast; exact hclast
    rcases h0 : c 0 with p₀ | q₀ <;> rcases h1 : c 1 with p₁ | q₁ <;>
      rcases h2 : c 2 with p₂ | q₂ <;> rcases h3 : c 3 with p₃ | q₃
    all_goals rw [h0, h1] at e01; rw [h1, h2] at e12; rw [h2, h3] at e23; rw [h3, h0] at e30
    all_goals first | exact False.elim e01 | exact False.elim e12 | exact False.elim e23 |
      exact False.elim e30 | exact no_rect _ _ _ _ ⟨e01, e12, e23, e30⟩ |
      exact no_rect _ _ _ _ ⟨e12, e23, e30, e01⟩
  have h6 : 6 ≤ L := by omega
  have h03 : edge (c 0) (c 3) ∨ edge (c 3) (c 0) := by
    have hne3 : isL (c 3) ≠ isL (c 0) := fun h => by
      have := (hc_alt 3 (by omega)).mp h; omega
    rcases h0 : c 0 with p₀ | q₀ <;> rcases h3 : c 3 with p₃ | q₃
    · exact absurd (by simp [isL, h0, h3]) hne3
    · exact Classical.em _
    · exact (Classical.em _).symm
    · exact absurd (by simp [isL, h0, h3]) hne3
  rcases h03 with hfor | hback
  · refine hmin (L - 2) (by omega) ⟨fun m => if m = 0 then c 0 else c (m + 2), by omega, ?_, ?_⟩
    · intro m hm
      by_cases hm0 : m = 0
      · subst hm0; simpa using hfor
      · have hm1 : m + 1 ≠ 0 := by omega
        simp only [hm0, hm1, ite_false]
        exact hcstep (m + 2) (by omega)
    · have hne0 : L - 2 - 1 ≠ 0 := by omega
      simp only [hne0, ite_false, ite_true]
      rw [show L - 2 - 1 + 2 = L - 1 by omega]
      exact hclast
  · refine hmin 4 (by omega) ⟨c, by omega, fun m hm => hcstep m (by omega), hback⟩

private theorem tournament_core :
    ∀ (n : ℕ) (G : Type*) [AddCommGroup G] [Fintype G]
      (P Q : Finset G), Fintype.card G = n →
      P.Nonempty → Q.Nonempty → (0 : G) ∉ P → (0 : G) ∉ Q →
      (∀ x ∈ P, -x ∉ P) → (∀ x ∈ Q, -x ∉ Q) →
      (∀ x ∈ P, x ∉ Q) → (∀ x ∈ P, -x ∉ Q) →
      (∀ x ∈ P, ∀ y ∈ Q, (x + y ∈ P ∨ x + y ∈ Q) ∧ (x - y ∈ P ∨ y - x ∈ Q)) →
      AddSubgroup.closure (P : Set G) ≠ ⊤ ∨ AddSubgroup.closure (Q : Set G) ≠ ⊤ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro G _ _ P Q hn hP hQ h0P h0Q hPP hQQ hPQ hPnQ hsum
    classical
    by_contra hcon
    push Not at hcon
    obtain ⟨hclosP, hclosQ⟩ := hcon
    have hstep : ∀ (P Q : Finset G),
        P.Nonempty → Q.Nonempty → (0 : G) ∉ P → (0 : G) ∉ Q →
        (∀ x ∈ P, -x ∉ P) → (∀ x ∈ Q, -x ∉ Q) →
        (∀ x ∈ P, x ∉ Q) → (∀ x ∈ P, -x ∉ Q) →
        (∀ x ∈ P, ∀ y ∈ Q, (x + y ∈ P ∨ x + y ∈ Q) ∧ (x - y ∈ P ∨ y - x ∈ Q)) →
        AddSubgroup.closure (P : Set G) = ⊤ → AddSubgroup.closure (Q : Set G) = ⊤ →
        ∀ q₀ ∈ Q, (∀ p ∈ P, p + q₀ ∈ P) → False := by
      intro P Q hP hQ h0P h0Q hPP hQQ hPQ hPnQ hsum hclosP hclosQ q₀ hq₀Q hq₀
      let H : AddSubgroup G :=
        { carrier := {x : G | ∀ p ∈ P, p + x ∈ P}
          zero_mem' := fun p hp => by simpa using hp
          add_mem' := fun {x y} hx hy p hp => by rw [← add_assoc]; exact hy _ (hx p hp)
          neg_mem' := by
            intro x hx p hp
            have him : P.image (· + x) ⊆ P := by
              intro z hz; obtain ⟨p', hp', rfl⟩ := Finset.mem_image.mp hz; exact hx p' hp'
            have heq := Finset.eq_of_subset_of_card_le him
              (by rw [Finset.card_image_of_injective _ (add_left_injective x)])
            rw [← heq] at hp
            obtain ⟨p', hp', hpx⟩ := Finset.mem_image.mp hp
            rwa [show p + -x = p' by rw [← hpx]; abel] }
      have hq₀H : q₀ ∈ H := hq₀
      have hq₀0 : q₀ ≠ 0 := fun h => h0Q (h ▸ hq₀Q)
      have hHtop : H ≠ ⊤ := by
        intro hH
        obtain ⟨p₀, hp₀⟩ := hP
        have hmem : -p₀ ∈ H := hH ▸ AddSubgroup.mem_top _
        have h0 := hmem p₀ hp₀
        rw [add_neg_cancel] at h0
        exact h0P h0
      let Q₀ : Finset G := Q.filter (fun y => y ∉ H)
      have hQ₀ne : Q₀.Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hsub : (Q : Set G) ⊆ H := by
          intro y hy
          by_contra hyH
          have : y ∈ Q₀ := Finset.mem_filter.mpr ⟨Finset.mem_coe.mp hy, hyH⟩
          rw [hne] at this
          exact Finset.notMem_empty _ this
        have := (AddSubgroup.closure_le H).mpr hsub
        rw [hclosQ] at this
        exact hHtop (top_le_iff.mp this)
      have hQ₀_inv : ∀ y ∈ Q₀, ∀ h ∈ H, y + h ∈ Q₀ := by
        intro y hy h hh
        obtain ⟨hyQ, hyH⟩ := Finset.mem_filter.mp hy
        have hnot : ∃ p ∈ P, p + y ∉ P := by
          by_contra hall; push Not at hall; exact hyH hall
        obtain ⟨p, hpP, hpy⟩ := hnot
        have hpyhQ : p + (y + h) ∈ Q := by
          have h1 := hh p hpP
          rcases (hsum (p + h) h1 y hyQ).1 with hP' | hQ'
          · exfalso
            have h3 := (H.neg_mem hh) (p + h + y) hP'
            rw [show p + h + y + -h = p + y by abel] at h3
            exact hpy h3
          · rwa [show p + (y + h) = p + h + y by abel]
        have hyhQ : y + h ∈ Q := by
          rcases (hsum p hpP (p + (y + h)) hpyhQ).2 with hP' | hQ'
          · exfalso
            rw [show p - (p + (y + h)) = -(y + h) by abel] at hP'
            have h1 := hh (-(y + h)) hP'
            rw [show -(y + h) + h = -y by abel] at h1
            exact hPnQ (-y) h1 (by simpa using hyQ)
          · rwa [show p + (y + h) - p = y + h by abel] at hQ'
        have hyhH : y + h ∉ H := fun hm => hyH (by
          have := H.sub_mem hm hh; simpa using this)
        exact Finset.mem_filter.mpr ⟨hyhQ, hyhH⟩
      let π := QuotientAddGroup.mk' H
      have hsurj : Function.Surjective π := QuotientAddGroup.mk'_surjective H
      have : Finite (G ⧸ H) := Finite.of_surjective π hsurj
      have : Fintype (G ⧸ H) := Fintype.ofFinite _
      have hπ_zero : ∀ x : G, π x = 0 ↔ x ∈ H := fun x => by
        change (x : G ⧸ H) = 0 ↔ x ∈ H
        simp only [QuotientAddGroup.eq_zero_iff, iff_self]
      let P' : Finset (G ⧸ H) := P.image π
      let Q' : Finset (G ⧸ H) := Q₀.image π
      have hcard : Fintype.card (G ⧸ H) < n := by
        rw [← hn]
        exact card_quot_lt π hsurj (by rw [map_zero, (hπ_zero q₀).mpr hq₀H]) hq₀0
      have hclos_gen : ∀ (S : Finset G) (S' : Finset (G ⧸ H)),
          AddSubgroup.closure (S : Set G) = ⊤ →
          (∀ x ∈ S, π x ∈ AddSubgroup.closure (S' : Set (G ⧸ H))) →
          AddSubgroup.closure (S' : Set (G ⧸ H)) = ⊤ := by
        intro S S' hS hmem
        rw [eq_top_iff]
        rintro z -
        obtain ⟨x, rfl⟩ := hsurj z
        have hx : x ∈ AddSubgroup.closure (S : Set G) := hS ▸ AddSubgroup.mem_top _
        induction hx using AddSubgroup.closure_induction with
        | mem x hxS => exact hmem x hxS
        | zero => rw [map_zero]; exact (AddSubgroup.closure _).zero_mem
        | add x y _ _ hx hy => rw [map_add]; exact (AddSubgroup.closure _).add_mem hx hy
        | neg x _ hx => rw [map_neg]; exact (AddSubgroup.closure _).neg_mem hx
      have hih := ih (Fintype.card (G ⧸ H)) hcard (G ⧸ H)
        P' Q' rfl (hP.image π) (hQ₀ne.image π) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · have hclosP' := hclos_gen P P' hclosP fun x hx =>
          AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx))
        have hclosQ' := hclos_gen Q Q' hclosQ fun x hxQ => by
          by_cases hxH : x ∈ H
          · rw [(hπ_zero x).mpr hxH]; exact (AddSubgroup.closure _).zero_mem
          · exact AddSubgroup.subset_closure
              (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hxQ, hxH⟩)))
        exact hih.elim (fun h => h hclosP') (fun h => h hclosQ')
      · intro h0; obtain ⟨p, hp, hpi⟩ := Finset.mem_image.mp h0
        have := (H.neg_mem ((hπ_zero p).mp hpi)) p hp
        rw [add_neg_cancel] at this; exact h0P this
      · intro h0; obtain ⟨y, hy, hyi⟩ := Finset.mem_image.mp h0
        exact (Finset.mem_filter.mp hy).2 ((hπ_zero y).mp hyi)
      · rintro _ hx hx'
        obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨p₂, hp₂, hp21⟩ := Finset.mem_image.mp hx'
        have hmem : p₁ + p₂ ∈ H := by
          rw [← hπ_zero, map_add, show π p₂ = -π p₁ from hp21, add_neg_cancel]
        have h1 := (H.neg_mem hmem) p₁ hp₁
        rw [show p₁ + -(p₁ + p₂) = -p₂ by abel] at h1; exact hPP p₂ hp₂ h1
      · rintro _ hx hx'
        obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨q₂, hq₂, hq21⟩ := Finset.mem_image.mp hx'
        have hmem : q₁ + q₂ ∈ H := by
          rw [← hπ_zero, map_add, show π q₂ = -π q₁ from hq21, add_neg_cancel]
        have h1 := hQ₀_inv q₁ hq₁ (-(q₁ + q₂)) (H.neg_mem hmem)
        rw [show q₁ + -(q₁ + q₂) = -q₂ by abel] at h1
        exact hQQ q₂ (Finset.mem_filter.mp hq₂).1 (Finset.mem_filter.mp h1).1
      · rintro _ hx hx'
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y, hy, hyp⟩ := Finset.mem_image.mp hx'
        have hmem : y - p ∈ H := by rw [← hπ_zero, map_sub, hyp, sub_self]
        have hp' := (Finset.mem_filter.mp (hQ₀_inv y hy (-(y - p)) (H.neg_mem hmem))).1
        rw [show y + -(y - p) = p by abel] at hp'; exact hPQ p hp hp'
      · rintro _ hx hx'
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y, hy, hyp⟩ := Finset.mem_image.mp hx'
        have hmem : p + y ∈ H := by
          rw [← hπ_zero, map_add, show π y = -π p from hyp, add_neg_cancel]
        have hp' := (Finset.mem_filter.mp (hQ₀_inv y hy (-(p + y)) (H.neg_mem hmem))).1
        rw [show y + -(p + y) = -p by abel] at hp'; exact hPnQ p hp hp'
      · rintro _ hx _ hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨y, hy₀, rfl⟩ := Finset.mem_image.mp hy
        have hyQ := (Finset.mem_filter.mp hy₀).1
        constructor
        · rw [← map_add]
          rcases (hsum p hp y hyQ).1 with h1 | h1
          · exact Or.inl (Finset.mem_image_of_mem _ h1)
          · right; refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1, fun hm => ?_⟩)
            have h2 := (Finset.mem_filter.mp (hQ₀_inv y hy₀ (-(p + y)) (H.neg_mem hm))).1
            rw [show y + -(p + y) = -p by abel] at h2; exact hPnQ p hp h2
        · rw [← map_sub, ← map_sub]
          rcases (hsum p hp y hyQ).2 with h1 | h1
          · exact Or.inl (Finset.mem_image_of_mem _ h1)
          · right; refine Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1, fun hm => ?_⟩)
            have h2 := (Finset.mem_filter.mp (hQ₀_inv y hy₀ (-(y - p)) (H.neg_mem hm))).1
            rw [show y + -(y - p) = p by abel] at h2; exact hPQ p hp h2
    rcases tournament_sink_of_no_rect hP hPP hQQ hPQ hsum with ⟨q₀, hq₀Q, hq₀⟩ | ⟨p₀, hp₀P, hp₀⟩
    · exact hstep P Q hP hQ h0P h0Q hPP hQQ hPQ hPnQ hsum hclosP hclosQ q₀ hq₀Q hq₀
    · have hQP : ∀ y ∈ Q, y ∉ P := fun y hy hyP => hPQ y hyP hy
      have hQnP : ∀ y ∈ Q, -y ∉ P := fun y hy hyP => hPnQ (-y) hyP (by simpa using hy)
      have hsum' : ∀ y ∈ Q, ∀ x ∈ P, (y + x ∈ Q ∨ y + x ∈ P) ∧ (y - x ∈ Q ∨ x - y ∈ P) :=
        fun y hy x hx => by
          rw [add_comm y x]
          exact ⟨(hsum x hx y hy).1.symm, (hsum x hx y hy).2.symm⟩
      exact hstep Q P hQ hP h0Q h0P hQQ hPP hQP hQnP hsum' hclosQ hclosP p₀ hp₀P
        (fun q hq => by rw [add_comm]; exact hp₀ q hq)

/-- `lem:tournament`: if nonempty subsets `P, Q` of a finite abelian group have `P, -P, Q, -Q`
pairwise disjoint, avoid `0`, and satisfy `η P + θ Q ⊆ η P ∪ θ Q` for `η, θ ∈ {1, -1}`, then
at least one of `P, Q` generates a proper subgroup. -/
theorem tournament {G : Type*} [AddCommGroup G] [Finite G]
    {P Q : Finset G} (hP : P.Nonempty) (hQ : Q.Nonempty)
    (h0P : (0 : G) ∉ P) (h0Q : (0 : G) ∉ Q)
    (hPP : ∀ x ∈ P, -x ∉ P) (hQQ : ∀ x ∈ Q, -x ∉ Q)
    (hPQ : ∀ x ∈ P, x ∉ Q) (hPnQ : ∀ x ∈ P, -x ∉ Q)
    (hsum : ∀ x ∈ P, ∀ y ∈ Q, (x + y ∈ P ∨ x + y ∈ Q) ∧ (x - y ∈ P ∨ y - x ∈ Q)) :
    AddSubgroup.closure (P : Set G) ≠ ⊤ ∨ AddSubgroup.closure (Q : Set G) ≠ ⊤ := by
  classical
  have : Fintype G := Fintype.ofFinite G
  exact tournament_core (Fintype.card G) G P Q rfl hP hQ h0P h0Q hPP hQQ hPQ hPnQ hsum

end Tournament

/-! ### `eq:pair`, `eq:triple`, and `eq:signed` -/

private theorem twoBlockEq_of_eqThroughThree {N : ℕ} {F G : Finset ℕ}
    (h3 : EqThroughThree N F G) : TwoBlockEq N F G := by
  intro p q hp hq hpq
  refine h3 {p, q} ⟨?_, ?_, ?_⟩
  · intro r hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    omega
  · simpa using hpq
  · simp

/-- `eq:pair`: agreement through three parts implies `c_i + c_{-i} = f_i + f_{-i}` on `ℤ/N`. -/
theorem eq_pair_of_eqThroughThree {N : ℕ} {F G : Finset ℕ}
    (h3 : EqThroughThree N F G) (hF : IsCutSet N F) (hG : IsCutSet N G) :
    ∀ i : ZMod N, cutInd N F i + cutInd N F (-i) = cutInd N G i + cutInd N G (-i) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hFe : F = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := Finset.mem_Ioo.mp (hF hx); omega
    have hGe : G = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
      have := Finset.mem_Ioo.mp (hG hx); omega
    subst hFe; subst hGe
    intro _; rfl
  · exact tau_eq_of_twoBlockEq hN hF hG (twoBlockEq_of_eqThroughThree h3)

/-- `eq:triple`: for a positive labeled triple `x : Fin 3 → ℕ` summing to `N` and two cut sets
with equal two-block inventories, `μ_λ (I_F(λ) - I_G(λ))` equals both
`∑_{i ≠ j} (c_{x_i} c_{-x_j} - f_{x_i} f_{-x_j})` and `-∑_{i ≠ j} a_{x_i} b_{x_j}`. -/
theorem eq_triple_of_twoBlockEq {N : ℕ} {F G : Finset ℕ}
    (hF : IsCutSet N F) (hG : IsCutSet N G) (h2 : TwoBlockEq N F G)
    {x : Fin 3 → ℕ} (hx : ∀ i, 0 < x i) (hsum : ∑ i, x i = N) :
    let lam := sortParts x
    let a := fun t : ZMod N => cutInd N F t - cutInd N G t
    let b := fun t : ZMod N => cutInd N F t - cutInd N G (-t)
    (kappa lam : ℤ) * ((mult N F lam : ℤ) - mult N G lam) =
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (cutInd N F (x i : ZMod N) * cutInd N F (-(x j : ZMod N)) -
          cutInd N G (x i : ZMod N) * cutInd N G (-(x j : ZMod N))) ∧
    (kappa lam : ℤ) * ((mult N F lam : ℤ) - mult N G lam) =
      -∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i, a (x i : ZMod N) * b (x j : ZMod N) := by
  have hN : 0 < N := by
    rw [← hsum, Fin.sum_univ_three]
    have h0 := hx 0
    omega
  have hdiff := labeled_diff_eq hN hF hG x hx hsum
  have hKF := K_three_eq hF hx hsum
  have hKG := K_three_eq hG hx hsum
  have htau := tau_eq_of_twoBlockEq hN hF hG h2
  have h3d := three_difference hF hG htau hx hsum
  have hsum1 :
      ∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (cutInd N F (x i : ZMod N) * cutInd N F (-(x j : ZMod N)) -
          cutInd N G (x i : ZMod N) * cutInd N G (-(x j : ZMod N))) =
      (K F x : ℤ) - K G x := by
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [hKF, hKG, Fin.sum_univ_three, he0, he1, he2,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    unfold lab
    ring
  have hsum2 :
      -∑ i : Fin 3, ∑ j ∈ Finset.univ.erase i,
        (cutInd N F (x i : ZMod N) - cutInd N G (x i : ZMod N)) *
        (cutInd N F (x j : ZMod N) - cutInd N G (-(x j : ZMod N))) =
      (K F x : ℤ) - K G x := by
    have he0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
    have he1 : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
    have he2 : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
    rw [h3d, Fin.sum_univ_three, he0, he1, he2,
      Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    unfold triangleSum uFun vFun lab
    ring
  exact ⟨hdiff.symm.trans hsum1.symm, hdiff.symm.trans hsum2.symm⟩

/-- `eq:signed`: agreement through three parts implies `a_x b_y = a_x b_{x+y} + a_{x+y} b_y`
whenever `a_x b_y ≠ 0`. -/
theorem eq_signed_of_eqThroughThree {N : ℕ} {F G : Finset ℕ}
    (h3 : EqThroughThree N F G) (hF : IsCutSet N F) (hG : IsCutSet N G) :
    ∀ x y : ZMod N,
      let a := fun t => cutInd N F t - cutInd N G t
      let b := fun t => cutInd N F t - cutInd N G (-t)
      a x * b y ≠ 0 → a x * b y = a x * b (x + y) + a (x + y) * b y := by
  intro x y a b hxy
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hFe : F = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      have := Finset.mem_Ioo.mp (hF hz); omega
    have hGe : G = ∅ := Finset.eq_empty_of_forall_notMem fun z hz => by
      have := Finset.mem_Ioo.mp (hG hz); omega
    subst hFe; subst hGe
    exfalso; apply hxy; simp [a]
  · have h2 := twoBlockEq_of_eqThroughThree h3
    have hfe := (eqThroughThree_iff_fe hN hF hG h2).mp h3
    have htau := tau_eq_of_twoBlockEq hN hF hG h2
    have hdisj : ∀ t : ZMod N, uFun N F G t * vFun N F G t = 0 := uFun_mul_vFun htau
    have hax : a x ≠ 0 := fun h => hxy (by simp [h])
    have hby : b y ≠ 0 := fun h => hxy (by simp [h])
    have hbx : b x = 0 := by
      have h := hdisj x
      change b x * a x = 0 at h
      exact (mul_eq_zero.mp h).resolve_right hax
    have hay : a y = 0 := by
      have h := hdisj y
      change b y * a y = 0 at h
      exact (mul_eq_zero.mp h).resolve_left hby
    have hfe_xy := hfe x y
    change b x * a y + a x * b y = b (x + y) * (a x + a y) + a (x + y) * (b x + b y) at hfe_xy
    rw [hbx, hay] at hfe_xy
    linarith

/-! ### Orientation alignment and `prop:profile` -/

/-- Reversal reflects each proper cut position. -/
theorem cutBit_revCuts {N i : ℕ} (hi0 : 0 < i) (hiN : i < N) {S : Finset ℕ}
    (hS : IsCutSet N S) : cutBit (revCuts N S) i = cutBit S (N - i) := by
  unfold cutBit
  have hmem : i ∈ revCuts N S ↔ N - i ∈ S := by
    simp only [revCuts, Finset.mem_image]
    constructor
    · rintro ⟨y, hy, hyi⟩
      have := Finset.mem_Ioo.mp (hS hy)
      rwa [show N - i = y by omega]
    · intro h
      exact ⟨N - i, h, by omega⟩
  simp [hmem]

private theorem cutInd_revCuts {N : ℕ} (hN : 0 < N) {S : Finset ℕ} (hS : IsCutSet N S)
    (x : ZMod N) : cutInd N (revCuts N S) x = cutInd N S (-x) := by
  have : NeZero N := ⟨hN.ne'⟩
  have hlt := ZMod.val_lt x
  have hx : x = ((x.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val x).symm
  rw [hx, cutInd_natCast hlt, cutInd_neg_natCast hS hlt]
  by_cases h0 : x.val = 0
  · have hn : N ∉ S := fun h => by have := Finset.mem_Ioo.mp (hS h); omega
    have h0' : (0 : ℕ) ∉ revCuts N S := fun h => by
      have := Finset.mem_Ioo.mp (revCuts_isCutSet hS h); omega
    simp [h0, hn, h0']
  · have hmem : x.val ∈ revCuts N S ↔ N - x.val ∈ S := by
      simp only [revCuts, Finset.mem_image]
      constructor
      · rintro ⟨y, hy, hyx⟩
        have := Finset.mem_Ioo.mp (hS hy)
        rwa [show N - x.val = y by omega]
      · intro h
        exact ⟨N - x.val, h, by omega⟩
    simp [hmem]

private theorem eq_of_cutBit_eq {N : ℕ} {S T : Finset ℕ} (hS : IsCutSet N S) (hT : IsCutSet N T)
    (h : ∀ i, 0 < i → i < N → cutBit S i = cutBit T i) : S = T := by
  ext x
  by_cases hx : 0 < x ∧ x < N
  · have hbit := h x hx.1 hx.2
    unfold cutBit at hbit
    constructor
    · intro hxS
      by_contra hxT
      rw [ite_eq_left hxS, ite_eq_right hxT] at hbit
      omega
    · intro hxT
      by_contra hxS
      rw [ite_eq_right hxS, ite_eq_left hxT] at hbit
      omega
  · constructor
    · intro hxS
      exact absurd (Finset.mem_Ioo.mp (hS hxS)) hx
    · intro hxT
      exact absurd (Finset.mem_Ioo.mp (hT hxT)) hx

private theorem exists_first_asym {N : ℕ} (_hN : 0 < N) {F G : Finset ℕ}
    (hF : IsCutSet N F) (hG : IsCutSet N G) (hGF : G ≠ F) (h3 : EqThroughThree N F G) :
    ∃ i₀ : ℕ, IsLeast {i : ℕ | i < N ∧ cutBit F i ≠ cutBit F (N - i)} i₀ ∧
      0 < i₀ ∧ i₀ < N := by
  classical
  have hex : ∃ i : ℕ, i < N ∧ cutBit F i ≠ cutBit F (N - i) := by
    by_contra hcon
    push Not at hcon
    apply hGF
    symm
    refine eq_of_cutBit_eq hF hG fun i _ hiN => ?_
    have hsym := hcon i hiN
    have hpair := eq_pair_of_eqThroughThree h3 hF hG (i : ZMod N)
    rw [← cutBit_eq_cutInd hiN F, ← cutBit_eq_cutInd hiN G,
      cutInd_neg_natCast hF hiN, cutInd_neg_natCast hG hiN] at hpair
    change cutBit F i + cutBit F (N - i) = cutBit G i + cutBit G (N - i) at hpair
    have hf1 := cutBit_eq_zero_or_one F i
    have hf2 := cutBit_eq_zero_or_one F (N - i)
    have hg1 := cutBit_eq_zero_or_one G i
    have hg2 := cutBit_eq_zero_or_one G (N - i)
    omega
  let i₀ := Nat.find hex
  have hspec : i₀ < N ∧ cutBit F i₀ ≠ cutBit F (N - i₀) := Nat.find_spec hex
  have hi₀0 : 0 < i₀ := by
    by_contra h0
    have hz : i₀ = 0 := by omega
    rw [hz] at hspec
    have h0F : (0 : ℕ) ∉ F := fun h => by have := Finset.mem_Ioo.mp (hF h); omega
    have hNF : N ∉ F := fun h => by have := Finset.mem_Ioo.mp (hF h); omega
    exact hspec.2 (by simp [cutBit, h0F, hNF])
  exact ⟨i₀, ⟨hspec, fun j hj => Nat.find_min' hex hj⟩, hi₀0, hspec.1⟩

/-- `exists_aligned_reading`: there exists a unique `G' ∈ {G, revCuts N G}` agreeing with `F` at
the first index `i < N` where `cutBit F i ≠ cutBit F (N - i)`. -/
theorem exists_aligned_reading {N : ℕ} (hN : 0 < N) {F G : Finset ℕ}
    (hF : IsCutSet N F) (hG : IsCutSet N G) (hGF : G ≠ F) (_hGFrev : G ≠ revCuts N F)
    (h3 : EqThroughThree N F G) :
    ∃! G' : Finset ℕ, (G' = G ∨ G' = revCuts N G) ∧
      ∃ i₀ : ℕ, IsLeast {i : ℕ | i < N ∧ cutBit F i ≠ cutBit F (N - i)} i₀ ∧
        cutBit G' i₀ = cutBit F i₀ := by
  obtain ⟨i₀, hi₀, hi₀0, hi₀N⟩ := exists_first_asym hN hF hG hGF h3
  have hpair := eq_pair_of_eqThroughThree h3 hF hG (i₀ : ZMod N)
  rw [← cutBit_eq_cutInd hi₀N F, ← cutBit_eq_cutInd hi₀N G,
    cutInd_neg_natCast hF hi₀N, cutInd_neg_natCast hG hi₀N] at hpair
  change cutBit F i₀ + cutBit F (N - i₀) = cutBit G i₀ + cutBit G (N - i₀) at hpair
  have hrevG := cutBit_revCuts hi₀0 hi₀N hG
  have hFne := hi₀.1.2
  have hf1 := cutBit_eq_zero_or_one F i₀
  have hf2 := cutBit_eq_zero_or_one F (N - i₀)
  have hg1 := cutBit_eq_zero_or_one G i₀
  have hg2 := cutBit_eq_zero_or_one G (N - i₀)
  have hcases : (cutBit G i₀ = cutBit F i₀ ∧ cutBit (revCuts N G) i₀ ≠ cutBit F i₀) ∨
      (cutBit G i₀ ≠ cutBit F i₀ ∧ cutBit (revCuts N G) i₀ = cutBit F i₀) := by
    rw [hrevG]
    by_cases hGF0 : cutBit G i₀ = cutBit F i₀
    · exact Or.inl ⟨hGF0, by omega⟩
    · exact Or.inr ⟨hGF0, by omega⟩
  rcases hcases with ⟨hGG, hrevne⟩ | ⟨hGne, hrevGeq⟩
  · refine ⟨G, ⟨Or.inl rfl, i₀, hi₀, hGG⟩, ?_⟩
    rintro H' ⟨rfl | rfl, j₀, hj₀, hH'⟩
    · rfl
    · have hjeq : j₀ = i₀ := le_antisymm (hj₀.2 hi₀.1) (hi₀.2 hj₀.1)
      rw [hjeq] at hH'
      exact absurd hH' hrevne
  · refine ⟨revCuts N G, ⟨Or.inr rfl, i₀, hi₀, hrevGeq⟩, ?_⟩
    rintro H' ⟨rfl | rfl, j₀, hj₀, hH'⟩
    · have hjeq : j₀ = i₀ := le_antisymm (hj₀.2 hi₀.1) (hi₀.2 hj₀.1)
      rw [hjeq] at hH'
      exact absurd hH' hGne
    · rfl

private theorem eqThroughThree_revCuts {N : ℕ} (hN : 0 < N) {F G : Finset ℕ}
    (hG : IsCutSet N G) (h3 : EqThroughThree N F G) :
    EqThroughThree N F (revCuts N G) := by
  have hmult : ∀ lam : Multiset ℕ, mult N (revCuts N G) lam = mult N G lam :=
    (ribbon_eq_iff_mult_eq hN (revCuts_isCutSet hG) hG).mp (ribbon_revCuts hN hG)
  intro lam hlam
  rw [h3 lam hlam, hmult lam]

private theorem zmod_subgroup_eq (N : ℕ) [NeZero N] (S : AddSubgroup (ZMod N)) :
    ∃ d : ℕ, d ∣ N ∧ ∀ x : ZMod N, x ∈ S ↔ d ∣ x.val := by
  set S' : AddSubgroup ℤ := S.comap (Int.castAddHom (ZMod N))
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic S'
  have hmem : ∀ z : ℤ, z ∈ S' ↔ a ∣ z := by
    intro z
    rw [ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp [mul_comm]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨n, by simp [mul_comm]⟩
  refine ⟨a.natAbs, ?_, ?_⟩
  · have hN : (N : ℤ) ∈ S' := by
      rw [AddSubgroup.mem_comap]
      simp
    exact Int.natAbs_dvd_natAbs.mpr ((hmem N).mp hN)
  · intro x
    have hx : x ∈ S ↔ ((x.val : ℤ)) ∈ S' := by
      rw [AddSubgroup.mem_comap]
      simp
    rw [hx, hmem, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

private theorem closure_preimage_eq_top {G : Type*} [AddCommGroup G] (K : AddSubgroup G)
    (S : Set G) (h : AddSubgroup.closure S = K) :
    AddSubgroup.closure (((↑) : K → G) ⁻¹' S) = ⊤ := by
  have hK : ∀ z ∈ AddSubgroup.closure S, z ∈ K := fun z hz => h ▸ hz
  have key : ∀ x ∈ AddSubgroup.closure S, ∀ hxK : x ∈ K,
      (⟨x, hxK⟩ : K) ∈ AddSubgroup.closure (((↑) : K → G) ⁻¹' S) := by
    intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hxS => exact fun _ => AddSubgroup.subset_closure hxS
    | zero => exact fun _ => (AddSubgroup.closure _).zero_mem
    | add x y hx hy ihx ihy =>
      exact fun _ =>
        (AddSubgroup.closure (((↑) : K → G) ⁻¹' S)).add_mem (ihx (hK x hx)) (ihy (hK y hy))
    | neg x _ ih =>
      exact fun _ => (AddSubgroup.closure (((↑) : K → G) ⁻¹' S)).neg_mem (ih (hK _ ‹_›))
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  exact key x (h ▸ hx) hx

private theorem exists_least_period {p : ℕ} (hp0 : 0 < p) (B0 : ZMod p → ℤ) (hzero : B0 0 = 0)
    (hodd : ∀ x, B0 (-x) = -B0 x) (hne : ∃ x, B0 x ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p ∧ 3 ≤ d ∧ (∀ x : ZMod p, B0 (x + (d : ZMod p)) = B0 x) ∧
      (∀ q : ℕ, 0 < q → (∀ x : ZMod p, B0 (x + (q : ZMod p)) = B0 x) → d ≤ q) := by
  classical
  have : NeZero p := ⟨hp0.ne'⟩
  let S : Set ℕ := {q : ℕ | 0 < q ∧ ∀ x : ZMod p, B0 (x + (q : ZMod p)) = B0 x}
  have hpS : p ∈ S := ⟨hp0, fun x => by simp⟩
  have hex : ∃ n, n ∈ S := ⟨p, hpS⟩
  have hdS : Nat.find hex ∈ S := Nat.find_spec hex
  have hmin : ∀ m ∈ S, Nat.find hex ≤ m := fun m hm => Nat.find_min' hex hm
  set d := Nat.find hex
  have hper : ∀ x : ZMod p, B0 (x + (d : ZMod p)) = B0 x := hdS.2
  have hpermul : ∀ c : ℕ, ∀ x : ZMod p, B0 (x + ((d * c : ℕ) : ZMod p)) = B0 x := by
    intro c
    induction c with
    | zero => intro x; simp
    | succ c ih =>
      intro x
      have : x + ((d * (c + 1) : ℕ) : ZMod p) = (x + ((d * c : ℕ) : ZMod p)) + (d : ZMod p) := by
        push_cast; ring
      rw [this, hper, ih]
  refine ⟨d, hdS.1, ?_, ?_, hper, fun q hq0 hqper => hmin q ⟨hq0, hqper⟩⟩
  · by_contra hnd
    have hr : p % d ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
    have hrS : p % d ∈ S := by
      refine ⟨Nat.pos_of_ne_zero hr, fun x => ?_⟩
      have e : x + ((p % d : ℕ) : ZMod p) + ((d * (p / d) : ℕ) : ZMod p) = x := by
        have : ((d * (p / d) + p % d : ℕ) : ZMod p) = 0 := by
          rw [Nat.div_add_mod]; exact ZMod.natCast_self p
        push_cast at this ⊢
        linear_combination this
      calc B0 (x + ((p % d : ℕ) : ZMod p))
          = B0 (x + ((p % d : ℕ) : ZMod p) + ((d * (p / d) : ℕ) : ZMod p)) :=
            (hpermul _ _).symm
        _ = B0 x := by rw [e]
    have := hmin _ hrS
    have := Nat.mod_lt p hdS.1
    omega
  · have hd0 := hdS.1
    by_contra h3
    push Not at h3
    have h2 : ∀ x : ZMod p, B0 (x + 2) = B0 x := by
      intro x
      have : d = 1 ∨ d = 2 := by omega
      rcases this with h1 | h1
      · have e : x + 2 = (x + 1) + 1 := by ring
        have h1' : ∀ y : ZMod p, B0 (y + 1) = B0 y := by
          intro y; have := hper y; rw [h1] at this; simpa using this
        rw [e, h1', h1']
      · have := hper x; rw [h1] at this; simpa using this
    have hB1 : B0 1 = 0 := by
      have e1 := h2 (-1)
      have e2 : (-1 : ZMod p) + 2 = 1 := by ring
      rw [e2, hodd] at e1
      omega
    have hall : ∀ n : ℕ, B0 (n : ZMod p) = 0 ∧ B0 ((n + 1 : ℕ) : ZMod p) = 0 := by
      intro n
      induction n with
      | zero => exact ⟨by simpa using hzero, by simpa using hB1⟩
      | succ n ih =>
        refine ⟨ih.2, ?_⟩
        have : ((n + 1 + 1 : ℕ) : ZMod p) = (n : ZMod p) + 2 := by push_cast; ring
        rw [this, h2]
        exact ih.1
    obtain ⟨y, hy⟩ := hne
    apply hy
    have : y = ((y.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val y).symm
    rw [this]
    exact (hall _).1

private theorem ab_props {N : ℕ} {F H : Finset ℕ}
    (hpair : ∀ i : ZMod N, cutInd N F i + cutInd N F (-i) = cutInd N H i + cutInd N H (-i)) :
    (∀ t, (cutInd N F (-t) - cutInd N H (-t)) = -(cutInd N F t - cutInd N H t)) ∧
    (∀ t, (cutInd N F (-t) - cutInd N H (- -t)) = -(cutInd N F t - cutInd N H (-t))) ∧
    (∀ t, (cutInd N F t - cutInd N H t) = -1 ∨
      (cutInd N F t - cutInd N H t) = 0 ∨ (cutInd N F t - cutInd N H t) = 1) ∧
    (∀ t, (cutInd N F t - cutInd N H (-t)) = -1 ∨
      (cutInd N F t - cutInd N H (-t)) = 0 ∨ (cutInd N F t - cutInd N H (-t)) = 1) ∧
    (∀ t, (cutInd N F t - cutInd N H t) * (cutInd N F t - cutInd N H (-t)) = 0) := by
  refine ⟨fun t => by have := hpair t; linarith,
    fun t => by have := hpair t; rw [neg_neg]; linarith,
    fun t => by
      rcases cutInd_eq_zero_or_one (S := F) t with h1 | h1 <;>
      rcases cutInd_eq_zero_or_one (S := H) t with h2 | h2 <;> simp [h1, h2],
    fun t => by
      rcases cutInd_eq_zero_or_one (S := F) t with h1 | h1 <;>
      rcases cutInd_eq_zero_or_one (S := H) (-t) with h2 | h2 <;> simp [h1, h2],
    fun t => ?_⟩
  have := hpair t
  rcases cutInd_eq_zero_or_one (S := F) t with h1 | h1 <;>
  rcases cutInd_eq_zero_or_one (S := F) (-t) with h2 | h2 <;>
  rcases cutInd_eq_zero_or_one (S := H) t with h3' | h3' <;>
  rcases cutInd_eq_zero_or_one (S := H) (-t) with h4 | h4 <;>
  simp [h1, h2, h3', h4] at this ⊢

private theorem profile_of_gcd_lt {N : ℕ} [NeZero N] (hN : 0 < N) {F H : Finset ℕ}
    (hF : IsCutSet N F) (hH : IsCutSet N H) (h3 : EqThroughThree N F H)
    {p q : ℕ} (hpN : p ∣ N) (hqN : q ∣ N)
    (hp_spec : ∀ x : ZMod N,
      x ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
        cutInd N F t - cutInd N H t = 1 : Finset (ZMod N)) : Set (ZMod N)) ↔ p ∣ x.val)
    (hq_spec : ∀ x : ZMod N,
      x ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
        cutInd N F t - cutInd N H (-t) = 1 : Finset (ZMod N)) : Set (ZMod N)) ↔ q ∣ x.val)
    (hqp : q < p) (hAne : ∃ x : ZMod N, cutInd N F x - cutInd N H x ≠ 0) :
    ∃ (d m : ℕ) (γ : ZMod d → ℤ), ProfileData N d m p F H γ := by
  let a : ZMod N → ℤ := fun t => cutInd N F t - cutInd N H t
  let b : ZMod N → ℤ := fun t => cutInd N F t - cutInd N H (-t)
  let P : Finset (ZMod N) := Finset.univ.filter fun t => a t = 1
  let Q : Finset (ZMod N) := Finset.univ.filter fun t => b t = 1
  have hpair := eq_pair_of_eqThroughThree h3 hF hH
  have hsign : ∀ x y : ZMod N, a x * b y ≠ 0 →
      a x * b y = a x * b (x + y) + a (x + y) * b y :=
    eq_signed_of_eqThroughThree h3 hF hH
  have ha_odd : ∀ t, a (-t) = -a t := (ab_props hpair).1
  have hb_odd : ∀ t, b (-t) = -b t := (ab_props hpair).2.1
  have ha_vals : ∀ t, a t = -1 ∨ a t = 0 ∨ a t = 1 := (ab_props hpair).2.2.1
  have hb_vals : ∀ t, b t = -1 ∨ b t = 0 ∨ b t = 1 := (ab_props hpair).2.2.2.1
  have hdisj : ∀ t, a t * b t = 0 := (ab_props hpair).2.2.2.2
  have hp_pos : 0 < p := Nat.pos_of_dvd_of_pos hpN hN
  have hq_pos : 0 < q := Nat.pos_of_dvd_of_pos hqN hN
  have hdvd_gen : ∀ {f : ZMod N → ℤ} {d' : ℕ}, (∀ t, f (-t) = -f t) →
      (∀ t, f t = -1 ∨ f t = 0 ∨ f t = 1) →
      (∀ x, x ∈ AddSubgroup.closure ((Finset.univ.filter fun t => f t = 1 : Finset (ZMod N)) :
        Set (ZMod N)) ↔ d' ∣ x.val) →
      ∀ x, f x ≠ 0 → d' ∣ x.val := by
    intro f d' hfodd hfvals hfspec x hx
    rw [← hfspec]
    rcases hfvals x with h | h | h
    · have hm : -x ∈ Finset.univ.filter fun t => f t = 1 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hfodd, h]; ring⟩
      simpa using (AddSubgroup.closure _).neg_mem
        (AddSubgroup.subset_closure (Finset.mem_coe.mpr hm))
    · exact absurd h hx
    · exact AddSubgroup.subset_closure (Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
  have ha_dvd : ∀ x : ZMod N, a x ≠ 0 → p ∣ x.val := hdvd_gen ha_odd ha_vals hp_spec
  have hb_dvd : ∀ y : ZMod N, b y ≠ 0 → q ∣ y.val := hdvd_gen hb_odd hb_vals hq_spec
  have hp_le : p ≤ N := Nat.le_of_dvd hN hpN
  have hthree_Np : 3 ≤ N / p := by
    obtain ⟨x, hx⟩ := hAne
    have hx0 : x ≠ 0 := by rintro rfl; apply hx; simp [cutInd_zero hF, cutInd_zero hH]
    have : NeZero x := ⟨hx0⟩
    have hxv0 : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0))
    have hxN := ZMod.val_lt x
    obtain ⟨c, hcx⟩ := ha_dvd x hx
    obtain ⟨k, hk⟩ := hpN
    rw [show N / p = k by rw [hk]; exact Nat.mul_div_cancel_left k hp_pos]
    have hc0 : 0 < c := by
      rcases Nat.eq_zero_or_pos c with rfl | h'
      · rw [mul_zero] at hcx; omega
      · exact h'
    have hck : c < k := by
      by_contra hh; push Not at hh; have := Nat.mul_le_mul_left p hh; omega
    by_contra h3k; push Not at h3k
    have hc1 : c = 1 := by omega
    have hk2 : k = 2 := by omega
    subst hc1 hk2
    have hneg : -x = x := by
      apply ZMod.val_injective
      rw [ZMod.val_neg_of_ne_zero x]
      omega
    have h1 := ha_odd x
    rw [hneg] at h1
    dsimp only [a] at h1
    omega
  have hp_eq :
      p = Nat.gcd N (((Finset.Ioo 0 N).filter (fun i => cutBit F i ≠ cutBit H i)).gcd id) := by
    let S := (Finset.Ioo 0 N).filter (fun i => cutBit F i ≠ cutBit H i)
    let g := Nat.gcd N (S.gcd id)
    refine Nat.dvd_antisymm ?_ ?_
    · refine Nat.dvd_gcd hpN (Finset.dvd_gcd fun i hi => ?_)
      obtain ⟨hiIoo, hne⟩ := Finset.mem_filter.mp hi
      obtain ⟨hi0, hiN⟩ := Finset.mem_Ioo.mp hiIoo
      have ha_ne : a (i : ZMod N) ≠ 0 := by
        dsimp only [a]
        rw [← cutBit_eq_cutInd hiN F, ← cutBit_eq_cutInd hiN H]
        exact sub_ne_zero.mpr hne
      have hd := ha_dvd (i : ZMod N) ha_ne
      rwa [ZMod.val_natCast_of_lt hiN] at hd
    · have hgN : g ∣ N := Nat.gcd_dvd_left N (S.gcd id)
      let K : AddSubgroup (ZMod N) :=
        { carrier := {x : ZMod N | g ∣ x.val}
          zero_mem' := by simp
          add_mem' := by
            intro x y hx hy
            change g ∣ (x + y).val
            rw [ZMod.val_add]
            exact (Nat.dvd_mod_iff hgN).mpr (Nat.dvd_add hx hy)
          neg_mem' := by
            intro x hx
            change g ∣ (-x).val
            by_cases hx0 : x = 0
            · subst hx0; simp
            · have : NeZero x := ⟨hx0⟩
              rw [ZMod.val_neg_of_ne_zero x]
              exact Nat.dvd_sub hgN hx }
      have hle : AddSubgroup.closure (P : Set (ZMod N)) ≤ K := by
        rw [AddSubgroup.closure_le]
        intro x hxP
        have hax : a x = 1 := (Finset.mem_filter.mp hxP).2
        have hx0 : x ≠ 0 := by
          rintro rfl; simp [a, cutInd_zero hF, cutInd_zero hH] at hax
        have hxv0 : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
        have hxvN := ZMod.val_lt x
        have hxS : x.val ∈ S := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hxv0, hxvN⟩, ?_⟩
          have hx' : x = ((x.val : ℕ) : ZMod N) := (ZMod.natCast_zmod_val x).symm
          rw [cutBit_eq_cutInd hxvN F, cutBit_eq_cutInd hxvN H, ← hx']
          intro heq
          dsimp only [a] at hax
          rw [heq, sub_self] at hax
          omega
        exact (Nat.gcd_dvd_right N (S.gcd id)).trans (Finset.gcd_dvd (f := id) hxS)
      have hpmem : (p : ZMod N) ∈ AddSubgroup.closure (P : Set (ZMod N)) := by
        rw [hp_spec, ZMod.val_natCast]
        exact (Nat.dvd_mod_iff hpN).mpr dvd_rfl
      have hgp : g ∣ (p : ZMod N).val := hle hpmem
      rw [ZMod.val_natCast] at hgp
      exact (Nat.dvd_mod_iff hgN).mp hgp
  have hdvd_add : ∀ {u : ZMod N}, p ∣ u.val → ∀ x : ZMod N, p ∣ (x + u).val ↔ p ∣ x.val := by
    intro u hu x
    constructor
    · intro hxu
      rw [ZMod.val_add] at hxu
      have hsum' := (Nat.dvd_mod_iff hpN).mp hxu
      exact (Nat.dvd_add_left hu).mp hsum'
    · intro hx
      rw [ZMod.val_add]
      exact (Nat.dvd_mod_iff hpN).mpr (Nat.dvd_add hx hu)
  have hb_step : ∀ {s x : ZMod N}, a s ≠ 0 → ¬ p ∣ x.val → b (x + s) = b x := by
    intro s x hs hx
    have hps := ha_dvd s hs
    have hpxs : ¬ p ∣ (x + s).val := fun hm => hx ((hdvd_add hps x).mp hm)
    by_cases hbx : b x = 0
    · by_contra hne
      have hbxs : b (x + s) ≠ 0 := fun h0 => hne (by rw [h0, hbx])
      have hns : a (-s) ≠ 0 := by rw [ha_odd]; exact neg_ne_zero.mpr hs
      have hrule := hsign (-s) (x + s) (mul_ne_zero hns hbxs)
      have hzero : a ((-s) + (x + s)) = 0 := by
        rw [show (-s) + (x + s) = x by abel]
        by_contra hne'; exact hx (ha_dvd x hne')
      rw [hzero, zero_mul, add_zero, show (-s) + (x + s) = x by abel] at hrule
      have := mul_left_cancel₀ hns hrule
      exact hbxs (this.trans hbx)
    · have hrule := hsign s x (mul_ne_zero hs hbx)
      have hzero : a (s + x) = 0 := by
        by_contra hne'
        exact hpxs (by rw [add_comm]; exact ha_dvd (s + x) hne')
      rw [hzero, zero_mul, add_zero, add_comm s x] at hrule
      exact (mul_left_cancel₀ hs hrule).symm
  have hb_inv : ∀ u : ZMod N, p ∣ u.val → ∀ x : ZMod N, ¬ p ∣ x.val → b (x + u) = b x := by
    intro u hu
    refine AddSubgroup.closure_induction
      (p := fun u _ => ∀ x : ZMod N, ¬ p ∣ x.val → b (x + u) = b x) ?_ ?_ ?_ ?_
      ((hp_spec u).mpr hu)
    · intro s hs x hx
      have hs1 : a s = 1 := (Finset.mem_filter.mp hs).2
      exact hb_step (by rw [hs1]; exact one_ne_zero) hx
    · intro x _; simp
    · intro u₁ u₂ hu₁ _ ih₁ ih₂ x hx
      have h1 := (hp_spec u₁).mp hu₁
      have hxu : ¬ p ∣ (x + u₁).val := fun hm => hx ((hdvd_add h1 x).mp hm)
      rw [← add_assoc, ih₂ _ hxu, ih₁ x hx]
    · intro u hu ih x hx
      have h1 := (hp_spec u).mp hu
      have h1n : p ∣ (-u).val := by
        by_cases hu0 : u = 0
        · subst hu0; simp
        · have : NeZero u := ⟨hu0⟩
          rw [ZMod.val_neg_of_ne_zero u]
          exact Nat.dvd_sub hpN h1
      have hxu : ¬ p ∣ (x + (-u)).val := fun hm => hx ((hdvd_add h1n x).mp hm)
      have := ih (x + (-u)) hxu
      rw [show x + -u + u = x by abel] at this
      exact this.symm
  have hb_off_ne : ∃ y : ZMod N, ¬ p ∣ y.val ∧ b y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hle : AddSubgroup.closure (Q : Set (ZMod N)) ≤ AddSubgroup.closure (P : Set (ZMod N)) := by
      rw [AddSubgroup.closure_le]
      intro y hyQ
      change y ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
        cutInd N F t - cutInd N H t = 1 : Finset (ZMod N)) : Set (ZMod N))
      rw [hp_spec]
      by_contra hnp
      have h1 : b y = 1 := (Finset.mem_filter.mp hyQ).2
      have h0 := hcon y hnp
      omega
    have hqmem : (q : ZMod N) ∈ AddSubgroup.closure (Q : Set (ZMod N)) := by
      rw [hq_spec, ZMod.val_natCast]
      exact (Nat.dvd_mod_iff hqN).mpr dvd_rfl
    have hpg : p ∣ (q : ZMod N).val := (hp_spec _).mp (hle hqmem)
    rw [ZMod.val_natCast] at hpg
    have hpq : p ∣ q := (Nat.dvd_mod_iff hpN).mp hpg
    have := Nat.le_of_dvd hq_pos hpq
    omega
  have : NeZero p := ⟨hp_pos.ne'⟩
  let B0 : ZMod p → ℤ := fun y => if y.val = 0 then 0 else b (y.val : ZMod N)
  have hB0_zero : B0 0 = 0 := by simp [B0]
  have hB0_natCast : ∀ i : ℕ, ¬ p ∣ i → B0 (i : ZMod p) = b (i : ZMod N) := by
    intro i hpi
    have hmod : i % p ≠ 0 := fun h0 => hpi (Nat.dvd_of_mod_eq_zero h0)
    have hv : (i : ZMod p).val = i % p := ZMod.val_natCast p i
    have hi_eq : (i : ZMod N) = ((i % p : ℕ) : ZMod N) + ((p * (i / p) : ℕ) : ZMod N) := by
      have := (Nat.div_add_mod i p).symm
      calc (i : ZMod N) = ((p * (i / p) + i % p : ℕ) : ZMod N) := by rw [← this]
        _ = ((i % p : ℕ) : ZMod N) + ((p * (i / p) : ℕ) : ZMod N) := by push_cast; ring
    have hpu : p ∣ ((p * (i / p) : ℕ) : ZMod N).val := by
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff hpN).mpr (dvd_mul_right p _)
    have hnp_mod : ¬ p ∣ ((i % p : ℕ) : ZMod N).val := by
      have hlt : i % p < N := lt_of_lt_of_le (Nat.mod_lt i hp_pos) hp_le
      rw [ZMod.val_natCast_of_lt hlt]
      intro hd
      exact hmod (Nat.eq_zero_of_dvd_of_lt hd (Nat.mod_lt i hp_pos))
    dsimp only [B0]
    rw [hv, ite_eq_right hmod, hi_eq, hb_inv _ hpu _ hnp_mod]
  have hB0_odd : ∀ y : ZMod p, B0 (-y) = -B0 y := by
    intro y
    by_cases hy : y = 0
    · subst hy; simp [hB0_zero]
    · have : NeZero y := ⟨hy⟩
      have hy0 : y.val ≠ 0 := fun h0 => hy ((ZMod.val_eq_zero y).mp h0)
      have hyp : y.val < p := ZMod.val_lt y
      have hny : (-y).val = p - y.val := ZMod.val_neg_of_ne_zero y
      have hnp1 : ¬ p ∣ (p - y.val) := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
      have hnp2 : ¬ p ∣ y.val := fun hd => hy0 (Nat.eq_zero_of_dvd_of_lt hd hyp)
      rw [show (-y : ZMod p) = ((p - y.val : ℕ) : ZMod p) by
        rw [← ZMod.natCast_zmod_val (-y), hny], hB0_natCast (p - y.val) hnp1]
      conv_rhs => rw [(ZMod.natCast_zmod_val y).symm, hB0_natCast y.val hnp2]
      have hp_cast : ((p - y.val : ℕ) : ZMod N) = -(y.val : ZMod N) + (p : ZMod N) := by
        rw [Nat.cast_sub hyp.le]; ring
      have hpu : p ∣ (p : ZMod N).val := by
        rw [ZMod.val_natCast]; exact (Nat.dvd_mod_iff hpN).mpr dvd_rfl
      have hnyN : ¬ p ∣ (-(y.val : ZMod N)).val := by
        have hyn0 : (y.val : ZMod N) ≠ 0 := fun h0 => hy0 (by
          have := congrArg ZMod.val h0
          rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hyp hp_le), ZMod.val_zero] at this)
        have : NeZero (y.val : ZMod N) := ⟨hyn0⟩
        rw [ZMod.val_neg_of_ne_zero (y.val : ZMod N),
          ZMod.val_natCast_of_lt (lt_of_lt_of_le hyp hp_le)]
        intro hd
        have hsub := Nat.dvd_sub hpN hd
        rw [Nat.sub_sub_self (by omega)] at hsub
        exact hnp2 hsub
      rw [hp_cast, hb_inv (p : ZMod N) hpu (-(y.val : ZMod N)) hnyN, hb_odd]
  have hB0_ne : ∃ y : ZMod p, B0 y ≠ 0 := by
    obtain ⟨y, hpy, hby⟩ := hb_off_ne
    refine ⟨(y.val : ZMod p), ?_⟩
    rw [hB0_natCast y.val hpy, ZMod.natCast_zmod_val]
    exact hby
  obtain ⟨d, hd_pos, hd_dvd_p, hthree_d, hB0_per, hd_min⟩ :=
    exists_least_period hp_pos B0 hB0_zero hB0_odd hB0_ne
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hd_dvd_N : d ∣ N := hd_dvd_p.trans hpN
  let m := N / d
  have hm_eq : N = d * m := (Nat.mul_div_cancel' hd_dvd_N).symm
  have hthree_m : 3 ≤ m := by
    have h1 : 3 * p ≤ N := (Nat.mul_le_mul_right p hthree_Np).trans_eq (Nat.div_mul_cancel hpN)
    have h2 : d ≤ p := Nat.le_of_dvd hp_pos hd_dvd_p
    exact Nat.le_of_mul_le_mul_left
      (by calc d * 3 = 3 * d := mul_comm d 3
        _ ≤ 3 * p := Nat.mul_le_mul_left 3 h2
        _ ≤ N := h1
        _ = d * m := hm_eq) hd_pos
  have hB0_permul : ∀ c : ℕ, ∀ y : ZMod p, B0 (y + ((d * c : ℕ) : ZMod p)) = B0 y := by
    intro c
    induction c with
    | zero => intro y; simp
    | succ c ih =>
      intro y
      rw [show y + ((d * (c + 1) : ℕ) : ZMod p) = (y + ((d * c : ℕ) : ZMod p)) + (d : ZMod p) by
        push_cast; ring, hB0_per, ih]
  let γ : ZMod d → ℤ := fun x => B0 (x.val : ZMod p)
  have hγ_natCast : ∀ i : ℕ, γ (i : ZMod d) = B0 (i : ZMod p) := fun i => by
    dsimp only [γ]; rw [ZMod.val_natCast]
    have hi : (i : ZMod p) = ((i % d : ℕ) : ZMod p) + ((d * (i / d) : ℕ) : ZMod p) := by
      have := (Nat.div_add_mod i d).symm
      calc (i : ZMod p) = ((d * (i / d) + i % d : ℕ) : ZMod p) := by rw [← this]
        _ = ((i % d : ℕ) : ZMod p) + ((d * (i / d) : ℕ) : ZMod p) := by push_cast; ring
    rw [hi, hB0_permul]
  have hγ_zero : γ 0 = 0 := by simp [γ, hB0_zero]
  have hγ_odd : ∀ x : ZMod d, γ (-x) = -γ x := fun x => by
    by_cases hx : x = 0
    · subst hx; simp [hγ_zero]
    · have : NeZero x := ⟨hx⟩; have hxd : x.val < d := ZMod.val_lt x
      dsimp only [γ]
      rw [ZMod.val_neg_of_ne_zero x,
        show ((d - x.val : ℕ) : ZMod p) = -(x.val : ZMod p) + (d : ZMod p) by
          rw [Nat.cast_sub hxd.le]; ring, hB0_per, hB0_odd]
  have hγ_ne : ∃ x : ZMod d, γ x ≠ 0 := by
    obtain ⟨y, hy⟩ := hB0_ne
    exact ⟨(y.val : ZMod d), by rwa [hγ_natCast, ZMod.natCast_zmod_val]⟩
  have hγ_vals : ∀ x : ZMod d, γ x = -1 ∨ γ x = 0 ∨ γ x = 1 := fun x => by
    dsimp only [γ, B0]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact hb_vals _
  have hγ_least : ∀ q' : ℕ, 0 < q' → (∀ x : ZMod d, γ (x + (q' : ZMod d)) = γ x) → d ≤ q' := by
    intro q' hq0 hqper
    refine hd_min q' hq0 fun y => ?_
    rw [(ZMod.natCast_zmod_val y).symm, show ((y.val : ℕ) : ZMod p) + (q' : ZMod p) =
      ((y.val + q' : ℕ) : ZMod p) by push_cast; ring, ← hγ_natCast (y.val + q'),
      ← hγ_natCast y.val]
    push_cast; exact hqper (y.val : ZMod d)
  have hoff_eq : ∀ i, i < N → ¬ p ∣ i → cutBit F i = cutBit H i := fun i hiN hpi => by
    by_contra hne; apply hpi
    have hane : a (i : ZMod N) ≠ 0 := by
      dsimp only [a]; rw [← cutBit_eq_cutInd hiN F, ← cutBit_eq_cutInd hiN H]
      exact sub_ne_zero.mpr hne
    have := ha_dvd (i : ZMod N) hane; rwa [ZMod.val_natCast_of_lt hiN] at this
  have hoff_diff : ∀ i, i < N → ¬ p ∣ i → cutBit F i - cutBit F (N - i) = γ (i : ZMod d) := by
    intro i hiN hpi
    have hi0 : 0 < i := Nat.pos_of_ne_zero fun h0 => hpi (h0 ▸ dvd_zero p)
    have hnp_ni : ¬ p ∣ (N - i) := fun hd => hpi (by
      have := Nat.dvd_sub hpN hd; rwa [Nat.sub_sub_self hiN.le] at this)
    rw [hoff_eq (N - i) (by omega) hnp_ni, cutBit_eq_cutInd hiN F,
      cutBit_eq_cutInd (by omega : N - i < N) H, ← neg_natCast_eq hiN.le,
      hγ_natCast, hB0_natCast i hpi]
  exact ⟨d, m, γ, ⟨hm_eq, hd_dvd_p, hpN, hthree_d, hthree_m, hthree_Np, hF, hH, hp_eq,
    hγ_zero, hγ_odd, hγ_ne, hγ_vals, hγ_least, hpair, hsign, hoff_eq, hoff_diff⟩⟩

private theorem gcdData_of_eqThroughThree {N : ℕ} [NeZero N] (hN : 0 < N) {F H : Finset ℕ}
    (hF : IsCutSet N F) (hH : IsCutSet N H) (hHF : H ≠ F) (hHFrev : H ≠ revCuts N F)
    (h3 : EqThroughThree N F H) :
    ∃ p q : ℕ, p ∣ N ∧ q ∣ N ∧ p ≠ q ∧ (1 < p ∨ 1 < q) ∧
      (∀ x : ZMod N,
        x ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
          cutInd N F t - cutInd N H t = 1 : Finset (ZMod N)) : Set (ZMod N)) ↔ p ∣ x.val) ∧
      (∀ x : ZMod N,
        x ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
          cutInd N F t - cutInd N H (-t) = 1 : Finset (ZMod N)) : Set (ZMod N)) ↔ q ∣ x.val) := by
  classical
  let a : ZMod N → ℤ := fun t => cutInd N F t - cutInd N H t
  let b : ZMod N → ℤ := fun t => cutInd N F t - cutInd N H (-t)
  let P : Finset (ZMod N) := Finset.univ.filter fun t => a t = 1
  let Q : Finset (ZMod N) := Finset.univ.filter fun t => b t = 1
  have hpair := eq_pair_of_eqThroughThree h3 hF hH
  have hsign : ∀ x y : ZMod N, a x * b y ≠ 0 →
      a x * b y = a x * b (x + y) + a (x + y) * b y :=
    eq_signed_of_eqThroughThree h3 hF hH
  have ha_odd : ∀ t, a (-t) = -a t := (ab_props hpair).1
  have hb_odd : ∀ t, b (-t) = -b t := (ab_props hpair).2.1
  have ha_vals : ∀ t, a t = -1 ∨ a t = 0 ∨ a t = 1 := (ab_props hpair).2.2.1
  have hb_vals : ∀ t, b t = -1 ∨ b t = 0 ∨ b t = 1 := (ab_props hpair).2.2.2.1
  have hdisj : ∀ t, a t * b t = 0 := (ab_props hpair).2.2.2.2
  have hAne : ∃ t, a t ≠ 0 := by
    by_contra hcon; push Not at hcon; apply hHF; symm
    refine eq_of_cutBit_eq hF hH fun i _ hiN => ?_
    have := hcon (i : ZMod N)
    dsimp only [a] at this
    rw [← cutBit_eq_cutInd hiN F, ← cutBit_eq_cutInd hiN H] at this
    omega
  have hBne : ∃ t, b t ≠ 0 := by
    by_contra hcon; push Not at hcon
    have hFeq : F = revCuts N H := by
      refine eq_of_cutBit_eq hF (revCuts_isCutSet hH) fun i hi0 hiN => ?_
      have := hcon (i : ZMod N)
      dsimp only [b] at this
      rw [← cutBit_eq_cutInd hiN F, cutInd_neg_natCast hH hiN] at this
      change cutBit F i - cutBit H (N - i) = 0 at this
      rw [← cutBit_revCuts hi0 hiN hH] at this
      omega
    apply hHFrev
    rw [hFeq, revCuts_revCuts hH]
  have hPne : P.Nonempty := by
    obtain ⟨t, ht⟩ := hAne
    rcases ha_vals t with h | h | h
    · exact ⟨-t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [ha_odd, h]; ring⟩⟩
    · exact absurd h ht
    · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have hQne : Q.Nonempty := by
    obtain ⟨t, ht⟩ := hBne
    rcases hb_vals t with h | h | h
    · exact ⟨-t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb_odd, h]; ring⟩⟩
    · exact absurd h ht
    · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  have ha0 : a 0 = 0 := by have := ha_odd 0; rw [neg_zero] at this; omega
  have hb0 : b 0 = 0 := by have := hb_odd 0; rw [neg_zero] at this; omega
  have h0P : (0 : ZMod N) ∉ P := fun h => by
    have h1 := (Finset.mem_filter.mp h).2; rw [ha0] at h1; omega
  have h0Q : (0 : ZMod N) ∉ Q := fun h => by
    have h1 := (Finset.mem_filter.mp h).2; rw [hb0] at h1; omega
  have hPP : ∀ x ∈ P, -x ∉ P := fun x hx hnx => by
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hnx).2
    rw [ha_odd, h1] at h2; omega
  have hQQ : ∀ x ∈ Q, -x ∉ Q := fun x hx hnx => by
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hnx).2
    rw [hb_odd, h1] at h2; omega
  have hPQ : ∀ x ∈ P, x ∉ Q := fun x hx hxq => by
    have := hdisj x
    rw [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hxq).2] at this; omega
  have hPnQ : ∀ x ∈ P, -x ∉ Q := fun x hx hnxq => by
    have h2 := (Finset.mem_filter.mp hnxq).2
    have := hdisj x
    rw [hb_odd] at h2
    rw [(Finset.mem_filter.mp hx).2] at this; omega
  have hsum : ∀ x ∈ P, ∀ y ∈ Q, (x + y ∈ P ∨ x + y ∈ Q) ∧ (x - y ∈ P ∨ y - x ∈ Q) := by
    intro x hx y hy
    have hax : a x = 1 := (Finset.mem_filter.mp hx).2
    have hby : b y = 1 := (Finset.mem_filter.mp hy).2
    constructor
    · have h1 := hsign x y (by rw [hax, hby]; decide)
      rw [hax, hby] at h1
      have hd := hdisj (x + y)
      rcases ha_vals (x + y) with ha1 | ha1 | ha1 <;>
        rcases hb_vals (x + y) with hb1 | hb1 | hb1 <;>
        simp only [ha1, hb1] at h1 hd <;> try simp at hd <;> try omega
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb1⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩)
    · have hbny : b (-y) = -1 := by rw [hb_odd, hby]
      have h1 := hsign x (-y) (by rw [hax, hbny]; decide)
      rw [hax, hbny, ← sub_eq_add_neg] at h1
      have hd := hdisj (x - y)
      rcases ha_vals (x - y) with ha1 | ha1 | ha1 <;>
        rcases hb_vals (x - y) with hb1 | hb1 | hb1 <;>
        simp only [ha1, hb1] at h1 hd <;> try simp at hd <;> try omega
      · right; refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [show y - x = -(x - y) by abel, hb_odd, hb1]; norm_num
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1⟩)
  obtain ⟨p, hpN, hp_spec⟩ := zmod_subgroup_eq N (AddSubgroup.closure (P : Set (ZMod N)))
  obtain ⟨q, hqN, hq_spec⟩ := zmod_subgroup_eq N (AddSubgroup.closure (Q : Set (ZMod N)))
  have hne_top := tournament hPne hQne h0P h0Q hPP hQQ hPQ hPnQ hsum
  have h1lt : 1 < p ∨ 1 < q := by
    have hp0 := Nat.pos_of_dvd_of_pos hpN hN
    have hq0 := Nat.pos_of_dvd_of_pos hqN hN
    rcases hne_top with h1 | h1
    · left
      by_contra hle; have hp1 : p = 1 := by omega
      apply h1; rw [eq_top_iff]; intro x _; rw [hp_spec, hp1]; exact one_dvd _
    · right
      by_contra hle; have hq1 : q = 1 := by omega
      apply h1; rw [eq_top_iff]; intro x _; rw [hq_spec, hq1]; exact one_dvd _
  have hpq_ne : p ≠ q := by
    rintro rfl
    let K := AddSubgroup.closure (P : Set (ZMod N))
    have hKeq : K = AddSubgroup.closure (Q : Set (ZMod N)) := by
      ext x; rw [hp_spec, hq_spec]
    let PK : Finset K := Finset.univ.filter fun x : K => (x : ZMod N) ∈ P
    let QK : Finset K := Finset.univ.filter fun x : K => (x : ZMod N) ∈ Q
    have hPK_clos : AddSubgroup.closure (PK : Set K) = ⊤ := by
      have e : (PK : Set K) = ((↑) : K → ZMod N) ⁻¹' (P : Set (ZMod N)) := by
        ext x; simp [PK]
      rw [e]
      exact closure_preimage_eq_top K (P : Set (ZMod N)) rfl
    have hQK_clos : AddSubgroup.closure (QK : Set K) = ⊤ := by
      have e : (QK : Set K) = ((↑) : K → ZMod N) ⁻¹' (Q : Set (ZMod N)) := by
        ext x; simp [QK]
      rw [e]
      exact closure_preimage_eq_top K (Q : Set (ZMod N)) hKeq.symm
    have hPKne : PK.Nonempty := by
      obtain ⟨x, hx⟩ := hPne
      have hxK : x ∈ K := AddSubgroup.subset_closure (Finset.mem_coe.mpr hx)
      exact ⟨⟨x, hxK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    have hQKne : QK.Nonempty := by
      obtain ⟨y, hy⟩ := hQne
      have hyK : y ∈ K := hKeq ▸ AddSubgroup.subset_closure (Finset.mem_coe.mpr hy)
      exact ⟨⟨y, hyK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩⟩
    rcases tournament hPKne hQKne
        (fun h => h0P (Finset.mem_filter.mp h).2)
        (fun h => h0Q (Finset.mem_filter.mp h).2)
        (fun x hx hnx => hPP x.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hnx).2)
        (fun x hx hnx => hQQ x.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hnx).2)
        (fun x hx hxq => hPQ x.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hxq).2)
        (fun x hx hnxq => hPnQ x.1 (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hnxq).2)
        (fun x hx y hy => by
          obtain ⟨hadd, hsub⟩ :=
            hsum x.1 (Finset.mem_filter.mp hx).2 y.1 (Finset.mem_filter.mp hy).2
          refine ⟨?_, ?_⟩
          · rcases hadd with h1 | h1
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
          · rcases hsub with h1 | h1
            · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
            · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)) with h1 | h1
    · exact h1 hPK_clos
    · exact h1 hQK_clos
  exact ⟨p, q, hpN, hqN, hpq_ne, h1lt, hp_spec, hq_spec⟩

/-- `prop:profile` (`eq:profile`): for distinct non-reversed cut sets `F, G` of weight `N > 0`
agreeing through three parts, the aligned reading `G' ∈ {G, revCuts N G}` and divisors `d, m, p`
with odd least-periodic `γ : ZMod d → ℤ` satisfy `ProfileData N d m p F G' γ`. -/
theorem exists_profile {N : ℕ} (hN : 0 < N) {F G : Finset ℕ}
    (hF : IsCutSet N F) (hG : IsCutSet N G) (hGF : G ≠ F) (hGFrev : G ≠ revCuts N F)
    (h3 : EqThroughThree N F G) :
    ∃ (G' : Finset ℕ) (d m p : ℕ) (γ : ZMod d → ℤ),
      (G' = G ∨ G' = revCuts N G) ∧
      ProfileData N d m p F G' γ ∧
      (∃ i₀ : ℕ, IsLeast {i : ℕ | i < N ∧ cutBit F i ≠ cutBit F (N - i)} i₀ ∧
        cutBit G' i₀ = cutBit F i₀ ∧
        ∀ H' : Finset ℕ, (H' = G ∨ H' = revCuts N G) → cutBit H' i₀ = cutBit F i₀ → H' = G') := by
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨p, q, hpN, hqN, hpq_ne, _, hp_spec, hq_spec⟩ :=
    gcdData_of_eqThroughThree hN hF hG hGF hGFrev h3
  have hG'_exist : ∃ (G' : Finset ℕ) (d m p' : ℕ) (γ : ZMod d → ℤ),
      (G' = G ∨ G' = revCuts N G) ∧ ProfileData N d m p' F G' γ := by
    by_cases hqp : q < p
    · have hAne : ∃ x : ZMod N, cutInd N F x - cutInd N G x ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hGF; symm
        refine eq_of_cutBit_eq hF hG fun i _ hiN => ?_
        have := hcon (i : ZMod N)
        rw [← cutBit_eq_cutInd hiN F, ← cutBit_eq_cutInd hiN G] at this
        omega
      obtain ⟨d, m, γ, hprof⟩ := profile_of_gcd_lt hN hF hG h3 hpN hqN hp_spec hq_spec hqp hAne
      exact ⟨G, d, m, p, γ, Or.inl rfl, hprof⟩
    · have hpq : p < q := lt_of_le_of_ne (not_lt.mp hqp) hpq_ne
      have hGrev := revCuts_isCutSet hG
      have h3rev := eqThroughThree_revCuts hN hG h3
      have hAne : ∃ x : ZMod N, cutInd N F x - cutInd N (revCuts N G) x ≠ 0 := by
        by_contra hcon; push Not at hcon; apply hGFrev
        have hFeq : F = revCuts N G := by
          refine eq_of_cutBit_eq hF hGrev fun i _ hiN => ?_
          have := hcon (i : ZMod N)
          rw [← cutBit_eq_cutInd hiN F, ← cutBit_eq_cutInd hiN (revCuts N G)] at this
          omega
        rw [hFeq, revCuts_revCuts hG]
      have hp_rev : ∀ x : ZMod N,
          x ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
            cutInd N F t - cutInd N (revCuts N G) t = 1 : Finset (ZMod N)) : Set (ZMod N)) ↔
          q ∣ x.val := by
        simpa [cutInd_revCuts hN hG] using hq_spec
      have hq_rev : ∀ x : ZMod N,
          x ∈ AddSubgroup.closure ((Finset.univ.filter fun t : ZMod N =>
            cutInd N F t - cutInd N (revCuts N G) (-t) = 1 : Finset (ZMod N)) : Set (ZMod N)) ↔
          p ∣ x.val := by
        simpa [cutInd_revCuts hN hG] using hp_spec
      obtain ⟨d, m, γ, hprof⟩ :=
        profile_of_gcd_lt hN hF hGrev h3rev hqN hpN hp_rev hq_rev hpq hAne
      exact ⟨revCuts N G, d, m, q, γ, Or.inr rfl, hprof⟩
  obtain ⟨G', d, m, p', γ, hG'or, hprof⟩ := hG'_exist
  obtain ⟨G₀, ⟨hG₀or, i₀, hi₀, hG₀agree⟩, hG₀uniq⟩ :=
    exists_aligned_reading hN hF hG hGF hGFrev h3
  have : NeZero d := ⟨(by have := hprof.three_d; omega : d ≠ 0)⟩
  obtain ⟨x, hxγ⟩ := hprof.γ_ne
  have hx0 : x ≠ 0 := by rintro rfl; exact hxγ hprof.γ_zero
  have hxv0 : 0 < x.val := Nat.pos_of_ne_zero fun h0 => hx0 ((ZMod.val_eq_zero x).mp h0)
  have hxvd : x.val < d := ZMod.val_lt x
  have hdp : d ≤ p' :=
    Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hprof.p_dvd_N hN) hprof.d_dvd_p
  have hpN : p' ≤ N := Nat.le_of_dvd hN hprof.p_dvd_N
  have hxN : x.val < N := lt_of_lt_of_le hxvd (le_trans hdp hpN)
  have hxnp : ¬ p' ∣ x.val := fun hd => by have := Nat.le_of_dvd hxv0 hd; omega
  have hxdiff := hprof.off_p_diff x.val hxN hxnp
  rw [show ((x.val : ℕ) : ZMod d) = x from ZMod.natCast_zmod_val x] at hxdiff
  have hasym_x : cutBit F x.val ≠ cutBit F (N - x.val) := by
    intro heq; rw [heq, sub_self] at hxdiff; exact hxγ hxdiff.symm
  have hi₀_le : i₀ ≤ x.val := hi₀.2 ⟨hxN, hasym_x⟩
  have hi₀0 : 0 < i₀ := by
    by_contra h0
    have hz : i₀ = 0 := by omega
    have h0F : (0 : ℕ) ∉ F := fun h => by have := Finset.mem_Ioo.mp (hF h); omega
    have hNF : N ∉ F := fun h => by have := Finset.mem_Ioo.mp (hF h); omega
    have := hi₀.1.2
    rw [hz] at this
    exact this (by simp [cutBit, h0F, hNF])
  have hi₀np : ¬ p' ∣ i₀ := fun hd => by
    have := Nat.le_of_dvd hi₀0 hd; omega
  have hG'agree : cutBit G' i₀ = cutBit F i₀ :=
    (hprof.off_p_eq i₀ hi₀.1.1 hi₀np).symm
  have hG'eq : G' = G₀ := hG₀uniq G' ⟨hG'or, i₀, hi₀, hG'agree⟩
  refine ⟨G', d, m, p', γ, hG'or, hprof, i₀, hi₀, hG'agree, ?_⟩
  intro H' hH'or hH'agree
  have hH'eq : H' = G₀ := hG₀uniq H' ⟨hH'or, i₀, hi₀, hH'agree⟩
  exact hH'eq.trans hG'eq.symm

/-! ### `eq:choice`: triple choices for neutral targets -/

/-- `eq:choice`: every neutral residue `0 < r < d` admits a prescribed triple `(u, v, r')` with
`r' ∈ {r, d - r}` and `IsTripleChoice d γ u v r'`. -/
theorem exists_triple_choice {N d m p : ℕ} {F G' : Finset ℕ} {γ : ZMod d → ℤ}
    (h : ProfileData N d m p F G' γ) {r : ℕ} (hr0 : 0 < r) (hrd : r < d)
    (hγr : γ (r : ZMod d) = 0) :
    ∃ r' u v : ℕ, (r' = r ∨ r' = d - r) ∧ IsTripleChoice d γ u v r' := by
  have hd_pos : 0 < d := by omega
  have : NeZero d := ⟨hd_pos.ne'⟩
  have hex : ∃ v₀ : ZMod d, γ v₀ ≠ 0 ∧ γ v₀ ≠ γ (v₀ - (r : ZMod d)) := by
    by_contra hcon
    push Not at hcon
    have hper : ∀ x : ZMod d, γ (x + (r : ZMod d)) = γ x := by
      intro x
      by_cases hx0 : γ x = 0
      · by_contra hne
        have h1 := hcon (x + (r : ZMod d)) (fun h0 => hne (by rw [h0, hx0]))
        rw [add_sub_cancel_right] at h1
        exact hne h1
      · have h1 := hcon (-x) (by rw [h.γ_odd]; exact neg_ne_zero.mpr hx0)
        have h2 : (-x) - (r : ZMod d) = -(x + (r : ZMod d)) := by ring
        rw [h2, h.γ_odd, h.γ_odd] at h1
        omega
    have hle := h.γ_least_period r hr0 hper
    omega
  obtain ⟨v₀, hv₀ne, hv₀diff⟩ := hex
  let u₀ : ZMod d := (r : ZMod d) - v₀
  have hu₀_ne : u₀ ≠ 0 := by
    intro hu0
    have hv_eq : v₀ = (r : ZMod d) := by linear_combination -hu0
    rw [hv_eq, hγr] at hv₀ne
    exact hv₀ne rfl
  have hv₀_ne : v₀ ≠ 0 := by
    rintro rfl
    exact hv₀ne h.γ_zero
  have hγu₀ : γ u₀ = 0 ∨ γ u₀ = γ v₀ := by
    have hu_neg : u₀ = -(v₀ - (r : ZMod d)) := by ring
    rw [hu_neg, h.γ_odd]
    rcases h.γ_vals v₀ with h1 | h1 | h1 <;>
    rcases h.γ_vals (v₀ - (r : ZMod d)) with h2 | h2 | h2 <;>
    simp [h1, h2] at hv₀ne hv₀diff ⊢
  have hu_pos : 0 < u₀.val := Nat.pos_of_ne_zero fun h0 => hu₀_ne ((ZMod.val_eq_zero u₀).mp h0)
  have hv_pos : 0 < v₀.val := Nat.pos_of_ne_zero fun h0 => hv₀_ne ((ZMod.val_eq_zero v₀).mp h0)
  have hu_lt : u₀.val < d := ZMod.val_lt u₀
  have hv_lt : v₀.val < d := ZMod.val_lt v₀
  have hz : ((u₀.val + v₀.val : ℕ) : ZMod d) = (r : ZMod d) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    simp [u₀]
  have hsum_cases : u₀.val + v₀.val = r ∨ u₀.val + v₀.val = r + d := by
    by_cases hlt : u₀.val + v₀.val < d
    · left
      have hv := congrArg ZMod.val hz
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hrd] at hv
    · right
      have hsub : ((u₀.val + v₀.val - d : ℕ) : ZMod d) = (r : ZMod d) := by
        rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero, hz]
      have hv := congrArg ZMod.val hsub
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hrd] at hv
      omega
  rcases hsum_cases with hsum | hsum
  · refine ⟨r, u₀.val, v₀.val, Or.inl rfl, hu_pos, hv_pos, hsum, hrd, ?_, ?_⟩
    · rwa [ZMod.natCast_zmod_val]
    · rwa [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  · refine ⟨d - r, d - u₀.val, d - v₀.val, Or.inr rfl,
      by omega, by omega, by omega, by omega, ?_, ?_⟩
    · have hc : ((d - v₀.val : ℕ) : ZMod d) = -v₀ := by
        rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hc, h.γ_odd]
      exact neg_ne_zero.mpr hv₀ne
    · have hcv : ((d - v₀.val : ℕ) : ZMod d) = -v₀ := by
        rw [Nat.cast_sub hv_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      have hcu : ((d - u₀.val : ℕ) : ZMod d) = -u₀ := by
        rw [Nat.cast_sub hu_lt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcu, hcv, h.γ_odd, h.γ_odd]
      rcases hγu₀ with h0 | heq
      · left; rw [h0, neg_zero]
      · right; rw [heq]

end SkewRibbonTensor
