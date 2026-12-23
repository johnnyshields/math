/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.UnitShift

/-!
# The two undecided positions of a cut at `a = C + 3`

When the cut is `a = C + 3`, the two prefix forests agree below `s = a - 2`, all their labels are
at most `s + 1`, and they have equal rank and equal weight.  The flags at `s` and `s + 1` are then
either the same, or one forest has a unit at `s` and the other a unit at `s + 1`: "Equal rank,
determinant and determinant weight either fix their flags or leave one scalar unit shifted between
these two positions."
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response SkewGluing Polynomial

/-- The sum over a bounded set splits off its top element. -/
theorem sum_split_top (A : Finset ℤ) (s : ℤ) (f : ℤ → ℤ) (h : ∀ x ∈ A, x ≤ s) :
    A.sum f = (A.filter (· < s)).sum f + if s ∈ A then f s else 0 := by
  classical
  by_cases hs : s ∈ A
  · rw [if_pos hs]
    have : A = insert s (A.filter (· < s)) := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro hx
        rcases lt_or_eq_of_le (h x hx) with hlt | heq
        · exact Or.inr ⟨hx, hlt⟩
        · exact Or.inl heq
      · rintro (rfl | ⟨hx, -⟩)
        · exact hs
        · exact hx
    conv_lhs => rw [this]
    rw [Finset.sum_insert (by simp)]
    ring
  · rw [if_neg hs, add_zero]
    congr 1
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro hx
      exact ⟨hx, lt_of_le_of_ne (h x hx) (fun e => hs (e ▸ hx))⟩
    · exact And.left

/-- Cardinality and sum of a set bounded by `s + 1`, split at the two top positions. -/
theorem split_top_two (A : Finset ℤ) (s : ℤ) (h : ∀ x ∈ A, x ≤ s + 1) :
    (A.card : ℤ) = (A.filter (· < s)).card + (if s ∈ A then 1 else 0) +
        (if s + 1 ∈ A then 1 else 0) ∧
      A.sum id = (A.filter (· < s)).sum id + (if s ∈ A then s else 0) +
        (if s + 1 ∈ A then s + 1 else 0) := by
  classical
  have hA1 : ∀ x ∈ A.filter (· < s + 1), x ≤ s := fun x hx => by
    have := (Finset.mem_filter.mp hx).2; omega
  have e1 : (A.filter (· < s + 1)).filter (· < s) = A.filter (· < s) := by
    ext x; simp only [Finset.mem_filter]; constructor
    · rintro ⟨⟨hx, -⟩, h2⟩; exact ⟨hx, h2⟩
    · rintro ⟨hx, h2⟩; exact ⟨⟨hx, by omega⟩, h2⟩
  have e2 : s ∈ A.filter (· < s + 1) ↔ s ∈ A := by
    simp only [Finset.mem_filter]; constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, by omega⟩
  have c1 := sum_split_top A (s + 1) (fun _ => (1 : ℤ)) h
  have c2 := sum_split_top (A.filter (· < s + 1)) s (fun _ => (1 : ℤ)) hA1
  have s1 := sum_split_top A (s + 1) id h
  have s2 := sum_split_top (A.filter (· < s + 1)) s id hA1
  rw [e1] at c2 s2
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, e2, id] at c1 c2 s1 s2
  constructor
  · linarith
  · have e3 : A.sum id = ∑ x ∈ A, x := rfl
    have e4 : (A.filter (· < s)).sum id = ∑ x ∈ A.filter (· < s), x := rfl
    rw [e3, e4]
    linarith


/-- The finite case analysis of the flags at the two top positions. -/
theorem flag_cases (s a b c d a' b' c' d' : ℤ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (hc : 0 ≤ c ∧ c ≤ 1) (hd : 0 ≤ d ∧ d ≤ 1) (ha' : 0 ≤ a' ∧ a' ≤ 1) (hb' : 0 ≤ b' ∧ b' ≤ 1)
    (hc' : 0 ≤ c' ∧ c' ≤ 1) (hd' : 0 ≤ d' ∧ d' ≤ 1) (hf : d ≤ b) (hf' : d' ≤ b')
    (hrow : a + b = a' + b') (hcol : c + d = c' + d')
    (hw : s * (a - c) + (s + 1) * (b - d) = s * (a' - c') + (s + 1) * (b' - d')) :
    (a = a' ∧ b = b' ∧ c = c' ∧ d = d') ∨
      (a = 1 ∧ c = 1 ∧ b = 0 ∧ d = 0 ∧ a' = 0 ∧ c' = 0 ∧ b' = 1 ∧ d' = 1) ∨
      (a = 0 ∧ c = 0 ∧ b = 1 ∧ d = 1 ∧ a' = 1 ∧ c' = 1 ∧ b' = 0 ∧ d' = 0) := by
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  obtain ⟨hc0, hc1⟩ := hc
  obtain ⟨hd0, hd1⟩ := hd
  obtain ⟨ha0', ha1'⟩ := ha'
  obtain ⟨hb0', hb1'⟩ := hb'
  obtain ⟨hc0', hc1'⟩ := hc'
  obtain ⟨hd0', hd1'⟩ := hd'
  interval_cases a <;> interval_cases b <;> interval_cases c <;> interval_cases d <;>
    interval_cases a' <;> interval_cases b' <;> interval_cases c' <;> interval_cases d' <;>
    omega


/-- **The flags at the two top positions.**  Two weak prefix forests of equal rank with labels at
most `s + 1`, agreeing below `s` and of equal weight, either have the same labels, or one has a
unit at `s` and nothing at `s + 1` while the other has a unit at `s + 1` and nothing at `s`. -/
theorem prefix_flags {p : ℕ} {s : ℤ} {Ip Cp Ip' Cp' : Fin p → ℤ} (hIa : StrictAnti Ip)
    (hCa : StrictAnti Cp) (hIb : StrictAnti Ip') (hCb : StrictAnti Cp')
    (hlea : ∀ i, Cp i ≤ Ip i) (hleb : ∀ i, Cp' i ≤ Ip' i)
    (bIa : ∀ i, Ip i ≤ s + 1) (bCa : ∀ i, Cp i ≤ s + 1) (bIb : ∀ i, Ip' i ≤ s + 1)
    (bCb : ∀ i, Cp' i ≤ s + 1)
    (hlowR : ∀ u : ℤ, u < s → ((∃ i, Ip i = u) ↔ ∃ i, Ip' i = u))
    (hlowC : ∀ u : ℤ, u < s → ((∃ i, Cp i = u) ↔ ∃ i, Cp' i = u))
    (hw : ∑ i, Ip i - ∑ i, Cp i = ∑ i, Ip' i - ∑ i, Cp' i) :
    (∀ u : ℤ, ((∃ i, Ip i = u) ↔ ∃ i, Ip' i = u) ∧ ((∃ i, Cp i = u) ↔ ∃ i, Cp' i = u)) ∨
    ((∃ i, Ip i = s) ∧ (∃ i, Cp i = s) ∧ (¬ ∃ i, Ip i = s + 1) ∧ (¬ ∃ i, Cp i = s + 1) ∧
      (¬ ∃ i, Ip' i = s) ∧ (¬ ∃ i, Cp' i = s) ∧ (∃ i, Ip' i = s + 1) ∧ ∃ i, Cp' i = s + 1) ∨
    ((∃ i, Ip' i = s) ∧ (∃ i, Cp' i = s) ∧ (¬ ∃ i, Ip' i = s + 1) ∧ (¬ ∃ i, Cp' i = s + 1) ∧
      (¬ ∃ i, Ip i = s) ∧ (¬ ∃ i, Cp i = s) ∧ (∃ i, Ip i = s + 1) ∧ ∃ i, Cp i = s + 1) := by
  classical
  obtain ⟨A, hA⟩ : ∃ A : Finset ℤ, A = Finset.univ.image Ip := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℤ, B = Finset.univ.image Cp := ⟨_, rfl⟩
  obtain ⟨A', hA'⟩ : ∃ A : Finset ℤ, A = Finset.univ.image Ip' := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ B : Finset ℤ, B = Finset.univ.image Cp' := ⟨_, rfl⟩
  have mA : ∀ u, u ∈ A ↔ ∃ i, Ip i = u := fun u => by rw [hA]; simp
  have mB : ∀ u, u ∈ B ↔ ∃ i, Cp i = u := fun u => by rw [hB]; simp
  have mA' : ∀ u, u ∈ A' ↔ ∃ i, Ip' i = u := fun u => by rw [hA']; simp
  have mB' : ∀ u, u ∈ B' ↔ ∃ i, Cp' i = u := fun u => by rw [hB']; simp
  have sp := split_top_two A s (fun x hx => by
    obtain ⟨i, rfl⟩ := (mA x).mp hx; exact bIa i)
  have sq := split_top_two B s (fun x hx => by
    obtain ⟨i, rfl⟩ := (mB x).mp hx; exact bCa i)
  have sp' := split_top_two A' s (fun x hx => by
    obtain ⟨i, rfl⟩ := (mA' x).mp hx; exact bIb i)
  have sq' := split_top_two B' s (fun x hx => by
    obtain ⟨i, rfl⟩ := (mB' x).mp hx; exact bCb i)
  have eqA : A.filter (· < s) = A'.filter (· < s) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxs⟩; exact ⟨(mA' x).mpr ((hlowR x hxs).mp ((mA x).mp hx)), hxs⟩
    · rintro ⟨hx, hxs⟩; exact ⟨(mA x).mpr ((hlowR x hxs).mpr ((mA' x).mp hx)), hxs⟩
  have eqB : B.filter (· < s) = B'.filter (· < s) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hx, hxs⟩; exact ⟨(mB' x).mpr ((hlowC x hxs).mp ((mB x).mp hx)), hxs⟩
    · rintro ⟨hx, hxs⟩; exact ⟨(mB x).mpr ((hlowC x hxs).mpr ((mB' x).mp hx)), hxs⟩
  have cA : (A.card : ℤ) = p := by
    rw [hA, Finset.card_image_of_injective _ hIa.injective]; simp
  have cB : (B.card : ℤ) = p := by
    rw [hB, Finset.card_image_of_injective _ hCa.injective]; simp
  have cA' : (A'.card : ℤ) = p := by
    rw [hA', Finset.card_image_of_injective _ hIb.injective]; simp
  have cB' : (B'.card : ℤ) = p := by
    rw [hB', Finset.card_image_of_injective _ hCb.injective]; simp
  have sA : ∑ i, Ip i = A.sum id := by
    rw [hA, Finset.sum_image (fun a _ b _ h => hIa.injective h)]; simp
  have sB : ∑ i, Cp i = B.sum id := by
    rw [hB, Finset.sum_image (fun a _ b _ h => hCa.injective h)]; simp
  have sA' : ∑ i, Ip' i = A'.sum id := by
    rw [hA', Finset.sum_image (fun a _ b _ h => hIb.injective h)]; simp
  have sB' : ∑ i, Cp' i = B'.sum id := by
    rw [hB', Finset.sum_image (fun a _ b _ h => hCb.injective h)]; simp
  rw [sA, sB, sA', sB'] at hw
  rw [eqA] at sp
  rw [eqB] at sq
  obtain ⟨sp1, sp2⟩ := sp
  obtain ⟨sq1, sq2⟩ := sq
  obtain ⟨sp1', sp2'⟩ := sp'
  obtain ⟨sq1', sq2'⟩ := sq'
  have feas : ∀ {q : ℕ} (I C : Fin q → ℤ), (∀ i, C i ≤ I i) → (∀ i, I i ≤ s + 1) →
      ((∃ j, C j = s + 1) → ∃ i, I i = s + 1) := by
    rintro q I C hle hI ⟨j, hj⟩
    exact ⟨j, le_antisymm (hI j) (hj ▸ hle j)⟩
  have fa : s + 1 ∈ B → s + 1 ∈ A := fun h => (mA _).mpr (feas Ip Cp hlea bIa ((mB _).mp h))
  have fa' : s + 1 ∈ B' → s + 1 ∈ A' := fun h =>
    (mA' _).mpr (feas Ip' Cp' hleb bIb ((mB' _).mp h))
  have im : ∀ (P : Prop) [Decidable P], (if P then s else 0) = s * (if P then (1 : ℤ) else 0) := by
    intro P _; split_ifs <;> simp
  have im1 : ∀ (P : Prop) [Decidable P], (if P then s + 1 else 0) = (s + 1) * (if P then (1 : ℤ) else 0) := by
    intro P _; split_ifs <;> simp
  rw [im (s ∈ A), im1 (s + 1 ∈ A)] at sp2
  rw [im (s ∈ B), im1 (s + 1 ∈ B)] at sq2
  rw [im (s ∈ A'), im1 (s + 1 ∈ A')] at sp2'
  rw [im (s ∈ B'), im1 (s + 1 ∈ B')] at sq2'
  have key := flag_cases s (if s ∈ A then 1 else 0) (if s + 1 ∈ A then 1 else 0)
    (if s ∈ B then 1 else 0) (if s + 1 ∈ B then 1 else 0) (if s ∈ A' then 1 else 0)
    (if s + 1 ∈ A' then 1 else 0) (if s ∈ B' then 1 else 0) (if s + 1 ∈ B' then 1 else 0)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by split_ifs <;> omega) (by split_ifs <;> omega)
    (by
      by_cases h : s + 1 ∈ B
      · simp [h, fa h]
      · simp only [h, if_false]; split_ifs <;> omega)
    (by
      by_cases h : s + 1 ∈ B'
      · simp [h, fa' h]
      · simp only [h, if_false]; split_ifs <;> omega)
    (by linarith) (by linarith)
    (by linarith)
  have one_mem : ∀ (X : Finset ℤ) (u : ℤ), (if u ∈ X then (1 : ℤ) else 0) = 1 → u ∈ X := by
    intro X u h; by_contra hn; simp [hn] at h
  have zero_nmem : ∀ (X : Finset ℤ) (u : ℤ), (if u ∈ X then (1 : ℤ) else 0) = 0 → u ∉ X := by
    intro X u h hm; simp [hm] at h
  have iff_of_eq : ∀ (X Y : Finset ℤ) (u : ℤ),
      (if u ∈ X then (1 : ℤ) else 0) = (if u ∈ Y then (1 : ℤ) else 0) → (u ∈ X ↔ u ∈ Y) := by
    intro X Y u h
    by_cases hx : u ∈ X
    · by_cases hy : u ∈ Y
      · exact ⟨fun _ => hy, fun _ => hx⟩
      · rw [if_pos hx, if_neg hy] at h; exact absurd h (by norm_num)
    · by_cases hy : u ∈ Y
      · rw [if_neg hx, if_pos hy] at h; exact absurd h (by norm_num)
      · exact ⟨fun h' => absurd h' hx, fun h' => absurd h' hy⟩
  rcases key with ⟨e1, e2, e3, e4⟩ | ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ |
      ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩
  · left
    intro u
    rcases lt_trichotomy u s with hu | rfl | hu
    · exact ⟨hlowR u hu, hlowC u hu⟩
    · refine ⟨?_, ?_⟩
      · rw [← mA, ← mA']; exact iff_of_eq _ _ _ e1
      · rw [← mB, ← mB']; exact iff_of_eq _ _ _ e3
    · by_cases hu1 : u = s + 1
      · subst hu1
        refine ⟨?_, ?_⟩
        · rw [← mA, ← mA']; exact iff_of_eq _ _ _ e2
        · rw [← mB, ← mB']; exact iff_of_eq _ _ _ e4
      · have hgt : s + 1 < u := by omega
        refine ⟨⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩, ⟨fun ⟨i, hi⟩ => ?_, fun ⟨i, hi⟩ => ?_⟩⟩
        · have := bIa i; omega
        · have := bIb i; omega
        · have := bCa i; omega
        · have := bCb i; omega
  · right; left
    exact ⟨(mA _).mp (one_mem _ _ e1), (mB _).mp (one_mem _ _ e2),
      fun h => zero_nmem _ _ e3 ((mA _).mpr h), fun h => zero_nmem _ _ e4 ((mB _).mpr h),
      fun h => zero_nmem _ _ e5 ((mA' _).mpr h), fun h => zero_nmem _ _ e6 ((mB' _).mpr h),
      (mA' _).mp (one_mem _ _ e7), (mB' _).mp (one_mem _ _ e8)⟩
  · right; right
    exact ⟨(mA' _).mp (one_mem _ _ e5), (mB' _).mp (one_mem _ _ e6),
      fun h => zero_nmem _ _ e7 ((mA' _).mpr h), fun h => zero_nmem _ _ e8 ((mB' _).mpr h),
      fun h => zero_nmem _ _ e1 ((mA _).mpr h), fun h => zero_nmem _ _ e2 ((mB _).mpr h),
      (mA _).mp (one_mem _ _ e3), (mB _).mp (one_mem _ _ e4)⟩

end SkewRestorationBash
