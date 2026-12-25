/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Coefficient.Opening

/-!
# The first coefficient for words of different spans

`lem:first-coefficient` of `shields-2026-skew-existence-ayb.tex` for two connected words of any
spans whose first different items open at `l` after the same prefix.  Each word is cut after its
item at `l` and padded by vacancies to a common span; neither the inputs at indices through the
item nor the two items change.
-/

namespace SkewExistenceAyb.Coefficient

open SkewGluing SkewRestorationClock.Words

/-- The item of `A` at the opening `l` ends at `e`: a neutral letter for `e = l`, and a positive
item `[l, e]` otherwise. -/
def ItemEnd (A : Diagram) (l e : ℕ) : Prop :=
  IsCut A e ∧ (e = l ∨ IsPositiveItem (wordX A) (wordY A) l e)

theorem ItemEnd.le {A : Diagram} {l e : ℕ} (h : ItemEnd A l e) : l ≤ e := by
  rcases h.2 with h | h
  · exact h.ge
  · exact h.lt.le

/-- After a cut at `c` a word continues with vacancies to any larger span, with the same inputs
through `c`. -/
theorem exists_padding {A : Diagram} (hA : IsConnectedSkew A) {c M : ℕ} (hc : IsCut A c)
    (hM : c < M) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = M ∧
      (∀ k ≤ c, wordX P k = wordX A k ∧ wordY P k = wordY A k) ∧
      (∀ i ≤ c, uA hP i = uA hA i) := by
  have hcw := closedWord_wordX_wordY hA
  have hcN := hc.1
  set X' : ℕ → ℤ := fun k => if k ≤ c then wordX A k else if k < M then 0 else 1 with hX'
  set Y' : ℕ → ℤ := fun k => if k ≤ c then wordY A k else 0 with hY'
  have hh : ∀ k ≤ c, wordHeight X' Y' k = wordHeight (wordX A) (wordY A) k := by
    intro k hk
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    simp only [hX', hY', ite_eq_left (show i ≤ c by omega)]
  have flat : ∀ k, c ≤ k → k < M → wordHeight X' Y' k = 1 := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro _; rw [hh c le_rfl]; exact hc.2
    | succ k hk ih =>
      intro hkM
      rw [wordHeight_succ, ih (by omega)]
      simp only [hX', hY', ite_eq_right (show ¬ k + 1 ≤ c by omega), ite_eq_left hkM]
      norm_num
  have hend : wordHeight X' Y' M = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    rw [wordHeight_succ, flat m (by omega) (by omega)]
    simp only [hX', hY', ite_eq_right (show ¬ m + 1 ≤ c by omega),
      ite_eq_right (lt_irrefl (m + 1))]
    norm_num
  have hword : ClosedWord M X' Y' := by
    refine ⟨by omega, ?_, ?_, fun k h1 h2 => ?_, fun k hk => ?_, hend⟩
    · simpa [hX', hY'] using hcw.cap_zero
    · simp only [hX', hY', ite_eq_right (show ¬ M ≤ c by omega), ite_eq_right (lt_irrefl M)]
      exact ⟨trivial, trivial⟩
    · simp only [hX', hY']
      by_cases hk : k ≤ c
      · simp only [ite_eq_left hk]
        exact hcw.binary k h1 (by omega)
      · simp only [ite_eq_right hk, ite_eq_left h2]
        exact ⟨Or.inl trivial, Or.inl trivial⟩
    · by_cases hkc : k ≤ c
      · rw [hh k hkc]
        exact hcw.height_pos k (by omega)
      · rw [flat k (by omega) hk]
        exact one_pos
  obtain ⟨P, hP, hspan, hw, -⟩ := exists_connectedSkew_of_closedWord hword
  have hwords : ∀ k ≤ c, wordX P k = wordX A k ∧ wordY P k = wordY A k := by
    intro k hk
    have := hw k (by omega)
    simpa only [hX', hY', ite_eq_left hk] using this
  have hcP : IsCut P c := by
    refine ⟨by omega, ?_⟩
    have e : heightB P c = heightB A c := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [(hwords i (by omega)).1, (hwords i (by omega)).2]
    rw [e]; exact hc.2
  refine ⟨P, hP, hspan, hwords, fun i hi => ?_⟩
  obtain ⟨Q, hQ, hQs, hQw, hQu⟩ := exists_prefix hA hc
  obtain ⟨R, hR, hRs, hRw, hRu⟩ := exists_prefix hP hcP
  have : uA hR = uA hQ := by
    refine uA_congr hR hQ (hRs.trans hQs.symm) fun k hk => ?_
    rcases Nat.lt_or_ge k (c + 1) with h | h
    · rw [(hQw k (by omega)).1, (hQw k (by omega)).2, (hRw k (by omega)).1,
        (hRw k (by omega)).2, (hwords k (by omega)).1, (hwords k (by omega)).2]
      exact ⟨rfl, rfl⟩
    · have hk' : k = c + 1 := by omega
      have e1 := (closedWord_wordX_wordY hR).cap_span
      have e2 := (closedWord_wordX_wordY hQ).cap_span
      rw [hRs] at e1
      rw [hQs] at e2
      rw [hk', e1.1, e1.2, e2.1, e2.2]
      exact ⟨rfl, rfl⟩
  rw [← hRu i hi, ← hQu i hi, this]

/-- **`lem:first-coefficient`, words of any spans.**  Two connected words with a cut before `l`,
equal letters below `l` and different items at `l`: the inputs agree below `l`, the difference at
`l` has a simple zero or pole in its highest letter `h_a`, `a ≥ l`, and its Gauss valuation is
zero at every prime.  The index `a` in each case is given by `neutral_pair`, `item_neutral`,
`class_change` and `same_class`, which do not involve the spans. -/
theorem first_coefficient_spans {A B : Diagram} (hA : IsConnectedSkew A)
    (hB : IsConnectedSkew B) {l eA eB : ℕ} (hl : 1 ≤ l) (hcut : IsCut A (l - 1))
    (hw : ∀ k < l, wordX B k = wordX A k ∧ wordY B k = wordY A k)
    (endA : ItemEnd A l eA) (endB : ItemEnd B l eB)
    (differ : eA ≠ eB ∨ ∃ k, l ≤ k ∧ k ≤ eA ∧ ¬ (wordX B k = wordX A k ∧ wordY B k = wordY A k)) :
    (∀ i < l, uA hA i = uA hB i) ∧
      (∃ a : ℕ+, l ≤ a ∧ HighestLetter a (uA hB l - uA hA l) ∧
        (SimpleZero a (uA hB l - uA hA l) ∨ SimplePole a (uA hB l - uA hA l))) ∧
      GaussUnit (uA hB l - uA hA l) := by
  have leA := endA.le
  have leB := endB.le
  set M := max eA eB + 1 with hM
  obtain ⟨A', hA', hsA, hwA, huA⟩ := exists_padding hA endA.1 (M := M) (by omega)
  obtain ⟨B', hB', hsB, hwB, huB⟩ := exists_padding hB endB.1 (M := M) (by omega)
  have height : ∀ (E F : Diagram) (k : ℕ),
      (∀ i ≤ k, wordX F i = wordX E i ∧ wordY F i = wordY E i) → heightB F k = heightB E k := by
    intro E F k h
    unfold heightB wordHeight
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    rw [(h i (by omega)).1, (h i (by omega)).2]
  -- a common cut after the opening does not fall inside either item
  have past : ∀ {E : Diagram} {e c : ℕ}, ItemEnd E l e → l ≤ c → heightB E c = 1 → e ≤ c := by
    intro E e c he hlc hc
    by_contra h
    rcases he.2 with h1 | h1
    · omega
    · have := h1.above c hlc (by omega)
      change 1 < heightB E c at this
      omega
  -- the two items cannot agree through both ends
  have items : ∀ c, eA ≤ c → eB ≤ c →
      ¬ ∀ k ≤ c, wordX B' k = wordX A' k ∧ wordY B' k = wordY A' k := by
    intro c hcA hcB hag
    have same : ∀ k, k ≤ eA → k ≤ eB → wordX B k = wordX A k ∧ wordY B k = wordY A k := by
      intro k h1 h2
      have := hag k (by omega)
      rwa [(hwB k h2).1, (hwB k h2).2, (hwA k h1).1, (hwA k h1).2] at this
    have e1 : eA ≤ eB := by
      refine past endA leB ?_
      have h1 : heightB A' eB = heightB A eB ∨ eA < eB := by
        rcases Nat.lt_or_ge eA eB with h | h
        · exact Or.inr h
        · exact Or.inl (height A A' eB fun i hi => hwA i (by omega))
      rcases h1 with h1 | h1
      · have h2 : heightB B' eB = heightB B eB := height B B' eB fun i hi => hwB i hi
        have h3 : heightB B' eB = heightB A' eB := height A' B' eB fun i hi => hag i (by omega)
        rw [← h1, ← h3, h2]
        exact endB.1.2
      · have h2 : heightB B eA = heightB A eA :=
          height A B eA fun i hi => same i hi (by omega)
        have h3 : eB ≤ eA := past endB leA (h2.trans endA.1.2)
        omega
    have e2 : eB ≤ eA := by
      have h2 : heightB B' eA = heightB A' eA := height A' B' eA fun i hi => hag i (by omega)
      have h3 : heightB A' eA = heightB A eA := height A A' eA fun i hi => hwA i hi
      have h4 : heightB B' eA = heightB B eA := height B B' eA fun i hi => hwB i (by omega)
      exact past endB leA (by rw [← h4, h2, h3]; exact endA.1.2)
    rcases differ with h | ⟨k, -, hk, h⟩
    · omega
    · exact h (same k hk (by omega))
  have hw' : ∀ k < l, wordX B' k = wordX A' k ∧ wordY B' k = wordY A' k := by
    intro k hk
    rw [(hwB k (by omega)).1, (hwB k (by omega)).2, (hwA k (by omega)).1,
      (hwA k (by omega)).2]
    exact hw k hk
  have hne : ¬ IsTranslate A' B' := fun ht =>
    items M (by omega) (by omega) fun k hk => words_of_isTranslate hA' ht (hsA.symm ▸ hk)
  obtain ⟨l', hl1, hl', hcut', hw'', hu', ⟨a, ha, hhigh, hsimple⟩, hgauss⟩ :=
    first_coefficient hA' hB' hsA hsB hne
  -- the inputs of the padded words agree below `l`
  have low : ∀ i < l, uA hA' i = uA hB' i := by
    have cA : IsCut A' (l - 1) := by
      refine ⟨by omega, ?_⟩
      rw [height A A' (l - 1) fun i hi => hwA i (by omega)]
      exact hcut.2
    have cB : IsCut B' (l - 1) := by
      refine ⟨by omega, ?_⟩
      rw [height A' B' (l - 1) fun i hi => hw' i (by omega)]
      exact cA.2
    intro i hi
    obtain ⟨P, hP, hPs, hPw, hPu⟩ := exists_prefix hA' cA
    obtain ⟨Q, hQ, hQs, hQw, hQu⟩ := exists_prefix hB' cB
    have : uA hP = uA hQ := by
      refine uA_congr hP hQ (hPs.trans hQs.symm) fun k hk => ?_
      rcases Nat.lt_or_ge k l with h | h
      · rw [(hQw k (by omega)).1, (hQw k (by omega)).2, (hPw k (by omega)).1,
          (hPw k (by omega)).2]
        exact hw' k h
      · have hk' : k = l - 1 + 1 := by omega
        have e1 := (closedWord_wordX_wordY hP).cap_span
        have e2 := (closedWord_wordX_wordY hQ).cap_span
        rw [hPs] at e1
        rw [hQs] at e2
        rw [hk', e1.1, e1.2, e2.1, e2.2]
        exact ⟨rfl, rfl⟩
    rw [← hPu i (by omega), ← hQu i (by omega), this]
  have h1 : l ≤ l' := by
    by_contra h
    exact hgauss.ne_zero (by rw [low l' (by omega), sub_self])
  have h2 : l' = l := by
    refine le_antisymm ?_ h1
    by_contra h
    have c1 : heightB A' (l' - 1) = 1 := hcut'.2
    have c2 : heightB B' (l' - 1) = 1 := by
      rw [height A' B' (l' - 1) fun i hi => hw'' i (by omega)]
      exact c1
    have low' : ∀ {E E' : Diagram} {e : ℕ}, ItemEnd E l e →
        (∀ k ≤ e, wordX E' k = wordX E k ∧ wordY E' k = wordY E k) →
        heightB E' (l' - 1) = 1 → e ≤ l' - 1 := by
      intro E E' e he hE hc
      by_contra h'
      have h3 : heightB E (l' - 1) = 1 := by
        rw [← height E E' (l' - 1) fun i hi => hE i (by omega)]
        exact hc
      have := past he (by omega) h3
      omega
    exact items (l' - 1) (low' endA hwA c1) (low' endB hwB c2) fun k hk => hw'' k (by omega)
  subst h2
  rw [huA l' leA, huB l' leB] at hhigh hsimple hgauss
  refine ⟨fun i hi => ?_, ⟨a, ha, hhigh, hsimple⟩, hgauss⟩
  rw [← huA i (by omega), ← huB i (by omega)]
  exact hu' i hi

end SkewExistenceAyb.Coefficient
