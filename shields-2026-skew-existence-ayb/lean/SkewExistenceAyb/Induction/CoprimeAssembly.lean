/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.CoprimeRest

/-!
# `subsec:relocation`: the exclusion of `g = 1`, assembled

`MixedCoprimeStatement` from the cited companion statements and two named cases: both marks mixed
on different labels, and one ordinary pitch three against a mixed pitch two at span nine.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words Finset

/-- The two variable slots lie on the label `l`. -/
def MixedOn (C : Diagram) (f : ℕ) (l : Label) : Prop :=
  ∃ a b, diagramVariesSet C f = {(l, a), (l, b)}

/-- **One mark ordinary, one mixed**: the pitches are not coprime, except possibly pitches three
and two at span nine. -/
theorem not_coprime_ordinary_mixed (hMC : MixedCommonOuterStatement) {E C : Diagram}
    (hE : IsConnectedSkew E) (hC : IsConnectedSkew C) (hs : span C = span E) {s t : ℕ}
    (hoE : IsOrientedWord E hE s) (hoC : IsOrientedWord C hC t) (hord : OrdinarySlots E s)
    {m : Label} (hmix : MixedOn C t m) {x y : Label × ℕ} (h1 : losses E C ⊆ {x})
    (h2 : losses C E ⊆ {y}) (hd : 2 * Nat.dist x.2 y.2 < span E)
    (hex : ¬ (s = 3 ∧ t = 2 ∧ span E = 9)) : ¬ Nat.Coprime s t := by
  intro hco
  have hs3 := three_le_of_ordinary hE hoE hord
  have ht2 : 2 ≤ t := hoC.1
  obtain ⟨v1, v2, d⟩ := exists_pitchData hE hoE hord
  obtain ⟨w1, w2, dC⟩ := exists_pitchData_mixed hMC hC hoC ⟨m, hmix⟩
  have h3t : 3 * t ≤ span E := hs ▸ dC.three
  -- the fixed label of the mixed mark
  set l := m.swap with hl
  have lm : l ≠ m := by rw [hl]; cases m <;> simp [Label.swap]
  have nv : ∀ r', (l, r') ∉ diagramVariesSet C t := by
    intro r' h
    obtain ⟨a, b, hab⟩ := hmix
    rw [hab, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lm h
  -- the ordinary slot on that label
  obtain ⟨a, b, hab⟩ := hord
  have varies : ∀ v, v = v1 ∨ v = v2 → v ∈ diagramVariesSet E s := by
    intro v hv
    have vs : v.2 < s := by
      rcases hv with h | h <;> rw [h]
      exacts [d.lt1, d.lt2]
    obtain ⟨i1, a1, -, -, -, m1, -, u1, -⟩ := d.two v hv 1 (Or.inr rfl)
    obtain ⟨i0, a0, -, -, -, m0, -, u0, -⟩ := d.two v hv 0 (Or.inl rfl)
    refine mem_variesSet.mpr ⟨vs, ?_⟩
    by_contra hc
    have const := not_varies_iff.mp hc i1 i0 a1 a0 m1 m0
    have e : SkewRestorationClock.Words.support (wordX E) (wordY E) v.1 i1
        = SkewRestorationClock.Words.support (wordX E) (wordY E) v.1 i0 := by
      cases hv1 : v.1 <;> rw [hv1] at const <;> simp only [word] at const <;>
        simp only [SkewRestorationClock.Words.support, const]
    exact one_ne_zero (u1.symm.trans (e.trans u0))
  have v12 : ({v1, v2} : Finset (Label × ℕ)) = diagramVariesSet E s := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
    · rw [mem_insert, mem_singleton] at hv
      exact varies v hv
    · rw [card_pair d.ne, hab]; exact card_le_two
  obtain ⟨r, rm, ru⟩ : ∃ r, (l, r) ∈ diagramVariesSet E s ∧
      ∀ r', (l, r') ∈ diagramVariesSet E s → r' = r := by
    rcases hlc : l with - | -
    · exact ⟨a, by rw [hab]; simp, fun r' h => by rw [hab] at h; simpa using h⟩
    · exact ⟨b, by rw [hab]; simp, fun r' h => by rw [hab] at h; simpa using h⟩
  have hrv : (l, r) = v1 ∨ (l, r) = v2 := by
    rw [← v12, mem_insert, mem_singleton] at rm
    exact rm
  have hr : ∀ v, v = v1 ∨ v = v2 → v.1 = l → v = (l, r) := by
    intro v hv hvl
    have m' := varies v hv
    have e : v = (l, v.2) := Prod.ext hvl rfl
    rw [e] at m' ⊢
    rw [ru _ m']
  have rs : r < s := (mem_variesSet.mp rm).1
  -- the disagreements on that label
  have err : ∀ k ≤ span E, SkewRestorationClock.Words.support (wordX E) (wordY E) l k
        ≠ SkewRestorationClock.Words.support (wordX C) (wordY C) l k →
      (l, k) = x ∨ (l, k) = y := by
    intro k hk hne
    have a' := support_binary (closedWord_wordX_wordY hE) l hk
    have b' := support_binary (closedWord_wordX_wordY hC) l (hs.symm ▸ hk)
    rcases a' with a' | a'
    · exact Or.inr (mem_singleton.mp (h2 (mem_losses.mpr ⟨by omega, by omega, a'⟩)))
    · exact Or.inl (mem_singleton.mp (h1 (mem_losses.mpr ⟨by omega, a', by omega⟩)))
  by_cases both : x.1 = l ∧ y.1 = l
  swap
  · obtain ⟨z, hz⟩ : ∃ z, ∀ k ≤ span E,
        SkewRestorationClock.Words.support (wordX E) (wordY E) l k
          ≠ SkewRestorationClock.Words.support (wordX C) (wordY C) l k → k = z := by
      by_cases hx : x.1 = l
      · refine ⟨x.2, fun k hk hne => ?_⟩
        rcases err k hk hne with h | h
        · exact congrArg Prod.snd h
        · exact absurd ⟨hx, (congrArg Prod.fst h).symm⟩ both
      · refine ⟨y.2, fun k hk hne => ?_⟩
        rcases err k hk hne with h | h
        · exact absurd (congrArg Prod.fst h).symm hx
        · exact congrArg Prod.snd h
    exact not_coprime_of_ordinary_mixed hE hC hs hs3 ht2 d h3t hr hrv nv hz hco
  -- both disagreements on the fixed label
  have st : s ≠ t := fun h => by
    rw [h, Nat.coprime_self] at hco
    omega
  rcases Nat.lt_or_ge t s with hts | hts
  · rcases Nat.lt_or_ge t 3 with t3 | t3
    swap
    · exact not_coprime_of_ordinary_above hE hC hs t3 hts d hr hrv nv h1 h2 hco
    have t2 : t = 2 := by omega
    subst t2
    have full := d.full hrv
    have per : ∀ k ≤ span E, SkewRestorationClock.Words.support (wordX C) (wordY C) l (k % 2)
        = SkewRestorationClock.Words.support (wordX C) (wordY C) l k := by
      intro k hk
      have const := not_varies_iff.mp fun hc => nv (k % 2)
        (mem_variesSet.mpr ⟨Nat.mod_lt _ two_pos, hc⟩)
      have := const (k % 2) k ((Nat.mod_le _ _).trans (hs ▸ hk)) (hs ▸ hk) (Nat.mod_mod _ _) rfl
      cases hl' : l <;> rw [hl'] at this <;> simp only [word] at this <;>
        simp only [SkewRestorationClock.Words.support, this]
    have sodd : s % 2 = 1 := Nat.odd_iff.mp (Nat.coprime_two_right.mp hco)
    refine false_of_alternating (s := s) (L := span E) (h := r) (p := x.2) (q := y.2) hs3 sodd rs
      full (fun h => hex ⟨h.1, rfl, h.2⟩)
      (a := fun k => SkewRestorationClock.Words.support (wordX E) (wordY E) l k)
      (b := fun k => SkewRestorationClock.Words.support (wordX C) (wordY C) l (k % 2))
      (fun k hk => support_binary (closedWord_wordX_wordY hE) l hk)
      (fun k => support_binary (closedWord_wordX_wordY hC) l (by
        have := Nat.mod_lt k two_pos; omega))
      (fun k hk hne => ?_) (fun k => by simp only [Nat.add_mod_right]) ⟨span E, ?_⟩
      (fun k hk e1 e2 => ?_) (fun k hk e1 e2 => ?_)
    · have nv1 : (l, k % s) ∉ diagramVariesSet E s := fun h => hne (ru _ h)
      have const := not_varies_iff.mp fun hc => nv1
        (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
      have := const k (k % s) hk ((Nat.mod_le _ _).trans hk) rfl (Nat.mod_mod _ _)
      cases hl' : l <;> rw [hl'] at this <;> simp only [word] at this <;>
        simp only [SkewRestorationClock.Words.support, this]
    · have c0 : SkewRestorationClock.Words.support (wordX C) (wordY C) l 0 = 1 := by
        cases hl' : l <;> simp [SkewRestorationClock.Words.support, wordX_zero, wordY_zero]
      have cN : SkewRestorationClock.Words.support (wordX C) (wordY C) l (span E) = 0 := by
        have c := (closedWord_wordX_wordY hC).cap_span
        rw [← hs]
        cases hl' : l <;> simp [SkewRestorationClock.Words.support, c.1, c.2]
      change SkewRestorationClock.Words.support (wordX C) (wordY C) l (span E % 2)
        ≠ SkewRestorationClock.Words.support (wordX C) (wordY C) l (0 % 2)
      rw [per _ le_rfl, cN, Nat.zero_mod, c0]
      exact zero_ne_one
    · rw [per k hk] at e2
      have : (l, k) ∈ losses E C := mem_losses.mpr ⟨by omega, e1, e2⟩
      exact congrArg Prod.snd (mem_singleton.mp (h1 this))
    · rw [per k hk] at e2
      have : (l, k) ∈ losses C E := mem_losses.mpr ⟨by omega, e2, e1⟩
      exact congrArg Prod.snd (mem_singleton.mp (h2 this))
  · have hst : s < t := by omega
    have per : ∀ k ≤ span E, SkewRestorationClock.Words.support (wordX C) (wordY C) l (k % t)
        = SkewRestorationClock.Words.support (wordX C) (wordY C) l k := by
      intro k hk
      have const := not_varies_iff.mp fun hc => nv (k % t)
        (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
      have := const (k % t) k ((Nat.mod_le _ _).trans (hs ▸ hk)) (hs ▸ hk) (Nat.mod_mod _ _) rfl
      cases hl' : l <;> rw [hl'] at this <;> simp only [word] at this <;>
        simp only [SkewRestorationClock.Words.support, this]
    have perE : ∀ k ≤ span E, k % s ≠ r →
        SkewRestorationClock.Words.support (wordX E) (wordY E) l k
          = SkewRestorationClock.Words.support (wordX E) (wordY E) l (k % s) := by
      intro k hk hne
      have nv1 : (l, k % s) ∉ diagramVariesSet E s := fun h => hne (ru _ h)
      have const := not_varies_iff.mp fun hc => nv1
        (mem_variesSet.mpr ⟨Nat.mod_lt _ (by omega), hc⟩)
      have := const k (k % s) hk ((Nat.mod_le _ _).trans hk) rfl (Nat.mod_mod _ _)
      cases hl' : l <;> rw [hl'] at this <;> simp only [word] at this <;>
        simp only [SkewRestorationClock.Words.support, this]
    obtain ⟨z, hz⟩ := fixed_const_of_below (L := span E) (p := x.2) (q := y.2) hs3 hst hco rs h3t
      (a := fun k => SkewRestorationClock.Words.support (wordX E) (wordY E) l k)
      (b := fun k => SkewRestorationClock.Words.support (wordX C) (wordY C) l (k % t))
      (fun k hk => support_binary (closedWord_wordX_wordY hE) l hk)
      (fun k => support_binary (closedWord_wordX_wordY hC) l (by
        have := Nat.mod_lt k (show 0 < t by omega); omega))
      perE (fun k => by simp only [Nat.add_mod_right])
      (fun k hk e1 e2 => by
        rw [per k hk] at e2
        have : (l, k) ∈ losses E C := mem_losses.mpr ⟨by omega, e1, e2⟩
        exact congrArg Prod.snd (mem_singleton.mp (h1 this)))
      (fun k hk e1 e2 => by
        rw [per k hk] at e2
        have : (l, k) ∈ losses C E := mem_losses.mpr ⟨by omega, e2, e1⟩
        exact congrArg Prod.snd (mem_singleton.mp (h2 this)))
      hd
    refine not_constant_fixed hE hoE ⟨a, b, hab⟩ l z fun i hi hv => ?_
    have hne : i % s ≠ r := fun h => hv (h ▸ rm)
    change SkewRestorationClock.Words.support (wordX E) (wordY E) l i = z
    rw [perE i hi hne]
    exact hz _ (Nat.mod_lt _ (by omega)) hne

/-- Both marks mixed, on different labels: the pitches are not coprime.  Not proved. -/
def OppositeMixedStatement : Prop :=
  ∀ (C C' : Diagram) (hC : IsConnectedSkew C) (hC' : IsConnectedSkew C') (f e : ℕ),
    span C' = span C → IsOrientedWord C hC f → IsOrientedWord C' hC' e →
    ∀ l l' : Label, l ≠ l' → MixedOn C f l → MixedOn C' e l' → ∀ x y : Label × ℕ,
      losses C C' = {x} → losses C' C = {y} → 2 * Nat.dist x.2 y.2 < span C → ¬ Nat.Coprime f e

/-- One ordinary pitch three against a mixed pitch two at span nine.  Not proved. -/
def NineStatement : Prop :=
  ∀ (E C : Diagram) (hE : IsConnectedSkew E) (hC : IsConnectedSkew C), span E = 9 →
    span C = 9 → IsOrientedWord E hE 3 → IsOrientedWord C hC 2 → OrdinarySlots E 3 →
    ∀ m, MixedOn C 2 m → ∀ x y : Label × ℕ, losses E C = {x} → losses C E = {y} →
      2 * Nat.dist x.2 y.2 < 9 → False

/-- **`MixedCoprimeStatement`**, from the common outer and the two remaining cases. -/
theorem mixedCoprime_of (hMC : MixedCommonOuterStatement) (hop : OppositeMixedStatement)
    (h9 : NineStatement) (N : ℕ) : MixedCoprimeStatement N := by
  intro _ C C' hC hC' f e hs _ ho ho' hnot x y h1 h2 hd
  have hf : 2 ≤ f := ho.1
  have he : 2 ≤ e := ho'.1
  have gpos : 0 < Nat.gcd f e := Nat.gcd_pos_of_pos_left _ (by omega)
  suffices ¬ Nat.Coprime f e by
    have : Nat.gcd f e ≠ 1 := fun h => this (Nat.coprime_iff_gcd_eq_one.mpr h)
    omega
  have mixed : ∀ (E : Diagram) (hE : IsConnectedSkew E) (p : ℕ), IsOrientedWord E hE p →
      ¬ OrdinarySlots E p → ∃ l, MixedOn E p l := by
    intro E hE p h hn
    rcases ordinary_or_mixed hE h with h' | ⟨l, a, b, h'⟩
    · exact absurd h' hn
    · exact ⟨l, a, b, h'⟩
  by_cases o : OrdinarySlots C f
  · obtain ⟨m, hm⟩ := mixed C' hC' e ho' fun o' => hnot ⟨o, o'⟩
    by_cases ex : f = 3 ∧ e = 2 ∧ span C = 9
    · obtain ⟨rfl, rfl, h9'⟩ := ex
      exact (h9 C C' hC hC' h9' (hs.trans h9') ho ho' o m hm x y h1 h2 (h9' ▸ hd)).elim
    exact not_coprime_ordinary_mixed hMC hC hC' hs ho ho' o hm h1.le h2.le hd ex
  obtain ⟨m, hm⟩ := mixed C hC f ho o
  by_cases o' : OrdinarySlots C' e
  · have hd' : 2 * Nat.dist y.2 x.2 < span C' := by rw [Nat.dist_comm, hs]; exact hd
    intro hco
    by_cases ex : e = 3 ∧ f = 2 ∧ span C' = 9
    · obtain ⟨rfl, rfl, h9'⟩ := ex
      exact h9 C' C hC' hC h9' (hs ▸ h9') ho' ho o' m hm y x h2 h1 (h9' ▸ hd')
    exact not_coprime_ordinary_mixed hMC hC' hC hs.symm ho' ho o' hm h2.le h1.le hd' ex
      (Nat.Coprime.symm hco)
  obtain ⟨m', hm'⟩ := mixed C' hC' e ho' o'
  by_cases same : m = m'
  swap
  · exact hop C C' hC hC' f e hs ho ho' m m' same hm hm' x y h1 h2 hd
  subst same
  obtain ⟨v1, v2, d⟩ := exists_pitchData_mixed hMC hC ho ⟨m, hm⟩
  obtain ⟨w1, w2, d'⟩ := exists_pitchData_mixed hMC hC' ho' ⟨m, hm'⟩
  have other : ∀ (E : Diagram) (p : ℕ), MixedOn E p m →
      ∀ r, (m.swap, r) ∉ diagramVariesSet E p := by
    rintro E p ⟨a, b, hab⟩ r h
    rw [hab, mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq] at h
    have : m.swap ≠ m := by cases m <;> simp [Label.swap]
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact this h
  exact not_coprime_of_same_label hC hC' hs hf he d.three (hs ▸ d'.three) (other C f hm)
    (other C' e hm') h1.le h2.le

end SkewExistenceAyb.Induction
