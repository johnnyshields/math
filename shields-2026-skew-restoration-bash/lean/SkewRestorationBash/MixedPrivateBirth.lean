/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.List.GetD
import Mathlib.Algebra.Polynomial.Coeff
import SkewRestorationBash.MixedPrivateSuffix

/-!
# The mixed source window cutoff

The count in `rs:mixed-private` is the number of actual occurrences of one chosen span and
whole.  An index of zero is the genuine constant of an inward coframe, not a component at
zero.  Positive indices refer to actual placed starts.  These lemmas prove the source
cutoff, including scalar units; the analytic bridge from an original pole coefficient to
such a finite split is kept as the explicit `MixedCoefficientOccurrenceCut` interface.
-/

namespace SkewRestorationBash

/-- Start at a positive occurrence index, with the coframe constant at index zero.
The default is never read by the cutoff lemmas: they require both indices to be in range. -/
def mixedBirthAt (xs : List ℤ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => xs.getD j 0

/-- Reflection of the closed components of span `B` in a band with endpoint sum `E + B`.
The reflected least column is `E - a`, and the physical occurrence order is reversed. -/
def mixedBirthReflect (E : ℤ) (xs : List ℤ) : List ℤ :=
  xs.reverse.map (fun a => E - a)

@[simp] theorem mixed_birth_reflect_length (E : ℤ) (xs : List ℤ) :
    (mixedBirthReflect E xs).length = xs.length := by
  simp [mixedBirthReflect]

private theorem getD_mono_of_pairwise {xs : List ℤ} (h : xs.Pairwise (· ≤ ·))
    {i j : ℕ} (hij : i ≤ j) (hj : j < xs.length) : xs.getD i 0 ≤ xs.getD j 0 := by
  have hi : i < xs.length := lt_of_le_of_lt hij hj
  rw [List.getD_eq_get xs 0 ⟨i, hi⟩, List.getD_eq_get xs 0 ⟨j, hj⟩]
  exact h.rel_get_of_le (show (⟨i, hi⟩ : Fin xs.length) ≤ ⟨j, hj⟩ from hij)

private theorem mixed_birth_at_append_left (xs ys : List ℤ) {j : ℕ}
    (h : j ≤ xs.length) : mixedBirthAt (xs ++ ys) j = mixedBirthAt xs j := by
  cases j with
  | zero => rfl
  | succ j =>
    exact List.getD_append xs ys 0 j (by omega)

private theorem mixed_birth_at_append_right (xs ys : List ℤ) {j : ℕ}
    (h : xs.length < j) : mixedBirthAt (xs ++ ys) j = mixedBirthAt ys (j - xs.length) := by
  obtain ⟨k, hk⟩ : ∃ k, j = xs.length + (k + 1) := ⟨j - xs.length - 1, by omega⟩
  rw [hk, Nat.add_sub_cancel_left]
  have he : xs.length + (k + 1) = (xs.length + k) + 1 := by omega
  rw [he]
  change (xs ++ ys).getD (xs.length + k) 0 = ys.getD k 0
  rw [List.getD_append_right xs ys 0 _ (by omega), Nat.add_sub_cancel_left]

private theorem mixed_birth_at_mem {xs : List ℤ} {j : ℕ} (hj : 0 < j) (hj' : j ≤ xs.length) :
    mixedBirthAt xs j ∈ xs := by
  cases j with
  | zero => omega
  | succ j =>
    have h : j < xs.length := by omega
    change xs.getD j 0 ∈ xs
    rw [List.getD_eq_getElem xs 0 h]
    exact List.getElem_mem h

private theorem mixed_birth_at_nonneg {xs : List ℤ} {j : ℕ} (hj : j ≤ xs.length)
    (h : ∀ a ∈ xs, 0 ≤ a) : 0 ≤ mixedBirthAt xs j := by
  by_cases hj0 : j = 0
  · subst j
    exact le_rfl
  · exact h _ (mixed_birth_at_mem (Nat.pos_of_ne_zero hj0) hj)

/-- The `j`th positive start in a reflected list is `E - x[m-j]` in zero-based notation. -/
theorem mixed_birth_at_reflect (E : ℤ) (xs : List ℤ) {j : ℕ}
    (hj : 0 < j) (hj' : j ≤ xs.length) :
    mixedBirthAt (mixedBirthReflect E xs) j = E - xs.getD (xs.length - j) 0 := by
  cases j with
  | zero => omega
  | succ j =>
    have hjx : j < xs.length := by omega
    have hmap : j < (mixedBirthReflect E xs).length := by simpa using hjx
    have hmap' : (mixedBirthReflect E xs).getD j 0 = (mixedBirthReflect E xs).getD j E := by
      rw [List.getD_eq_getElem (mixedBirthReflect E xs) 0 hmap,
        List.getD_eq_getElem (mixedBirthReflect E xs) E hmap]
    change (mixedBirthReflect E xs).getD j 0 = E - xs.getD (xs.length - (j + 1)) 0
    rw [hmap']
    have hm : (mixedBirthReflect E xs).getD j E = E - xs.reverse.getD j 0 := by
      simpa only [sub_zero, mixedBirthReflect] using List.getD_map xs.reverse 0 (fun a => E - a)
    rw [hm, List.getD_reverse j hjx]
    have he : xs.length - 1 - j = xs.length - (j + 1) := by omega
    rw [he]

/-- Two physical first-private inputs: exceeding the native count forces their start sum
at or beyond `p+w-B`.  This has no positivity assumption on `B`. -/
theorem mixed_two_private_split (p w B : ℤ) {xs : List ℤ} (hs : xs.Pairwise (· ≤ ·))
    {i j : ℕ} (hi : i ≤ xs.length) (hj : j ≤ xs.length) (hsum : xs.length < i + j) :
    p + w - B ≤ mixedBirthAt xs i + mixedBirthAt (mixedBirthReflect (p + w - B) xs) j := by
  have hi0 : 0 < i := by omega
  have hj0 : 0 < j := by omega
  rw [mixed_birth_at_reflect _ _ hj0 hj]
  have hpos : xs.length - j ≤ i - 1 := by omega
  have hib : i - 1 < xs.length := by omega
  have hmono := getD_mono_of_pairwise hs hpos hib
  have hei : mixedBirthAt xs i = xs.getD (i - 1) 0 := by
    cases i with
    | zero => omega
    | succ _ => rfl
  rw [hei]
  omega

/-- The positioned marked/cap term.  The cap either lost the actual initial zero or
prepended actual earlier starts (the empty prepend includes literal identity). -/
theorem mixed_marked_cap_split (p w B : ℤ) {zs cs : List ℤ}
    (hordered : zs.Pairwise (· ≤ ·))
    (hsuffix : zs = 0 :: cs ∨ ∃ earlier : List ℤ, cs = earlier ++ zs)
    {j l : ℕ} (hj : 0 < j) (hj' : j ≤ zs.length) (hl : l ≤ cs.length)
    (hover : cs.length < j + l) :
    p + w - B ≤ mixedBirthAt (mixedBirthReflect (p + w - B) zs) j + mixedBirthAt cs l := by
  rw [mixed_birth_at_reflect _ _ hj hj']
  rcases hsuffix with he | ⟨early, he⟩
  · have hlen : zs.length = cs.length + 1 := by simp [he]
    by_cases hl0 : l = 0
    · have hjLast : j = zs.length := by omega
      have hidx : zs.length - j = 0 := by omega
      rw [hidx, he, hl0]
      simp [mixedBirthAt]
    · have hget : mixedBirthAt cs l = zs.getD l 0 := by
        rw [he]
        cases l with
        | zero => omega
        | succ _ => rfl
      rw [hget]
      have hmono := getD_mono_of_pairwise hordered (i := zs.length - j) (j := l)
        (by omega) (by omega)
      omega
  · have hlen : cs.length = early.length + zs.length := by simp [he]
    have hafter : early.length < l := by omega
    have hget : mixedBirthAt cs l = zs.getD (l - early.length - 1) 0 := by
      rw [he, mixed_birth_at_append_right _ _ hafter]
      generalize hidx : l - early.length = i
      cases i with
      | zero => omega
      | succ _ => rfl
    rw [hget]
    have hmono := getD_mono_of_pairwise hordered (i := zs.length - j)
      (j := l - early.length - 1) (by omega) (by omega)
    omega

/-- With no cap occurrence on the other input, the only excessive split is deletion of
its initial `0` and selection of the last reflected marked occurrence.  It reaches exactly
`p+w-B`, rather than passing the cutoff. -/
theorem mixed_marked_zero_cap_split (p w B : ℤ) {zs cs : List ℤ}
    (hsuffix : zs = 0 :: cs ∨ ∃ earlier : List ℤ, cs = earlier ++ zs)
    {j : ℕ} (hj : j ≤ zs.length) (hover : cs.length < j) :
    zs = 0 :: cs ∧ j = zs.length ∧
      mixedBirthAt (mixedBirthReflect (p + w - B) zs) j = p + w - B := by
  rcases hsuffix with he | ⟨early, he⟩
  · have hlen : zs.length = cs.length + 1 := by simp [he]
    have hjLast : j = zs.length := by omega
    refine ⟨he, hjLast, ?_⟩
    rw [mixed_birth_at_reflect _ _ (by omega) hj, show zs.length - j = 0 by omega, he]
    simp
  · have hlen : cs.length = early.length + zs.length := by simp [he]
    omega

/-- The geometric suffix follows from the actual operation even when the initial column
is absent, in which case no first-component deletion or shortening takes place. -/
theorem MixedCapSurgery.sorted_birth_suffix {X Y A C : Finset ℤ} {u w B : ℤ}
    (h : MixedCapSurgery X Y u A C) (hw : 0 ≤ w)
    (hX : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hY : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w)
    (hsquare : X.card = Y.card) (hhead : ∀ k, 0 ≤ SkewRibbonPeriod.height X Y k)
    (hcap : ∀ k, 0 ≤ SkewRibbonPeriod.height A C k)
    (accept : Finset ℤ → Finset ℤ → Prop) :
    let zs := (mixedPositionedStarts X Y w B accept).sort
    let cs := (mixedPositionedStarts A C w B accept).sort
    zs = 0 :: cs ∨ ∃ early : List ℤ, cs = early ++ zs := by
  by_cases hz : 0 ∈ Y
  · obtain ⟨_, _, hs⟩ := h.exists_suffix hw hX hY hsquare hhead hcap hz
    rcases hs.sorted_start_suffix (w := w) (B := B) (fun k hk => (hY k hk).1) accept with
      he | ⟨early, he, _⟩
    · exact Or.inl he
    · exact Or.inr ⟨early, he⟩
  · obtain ⟨_, hA, hC⟩ := h.eq_of_no_initial_column hz
    change (mixedPositionedStarts X Y w B accept).sort =
        0 :: (mixedPositionedStarts A C w B accept).sort ∨
      ∃ early : List ℤ, (mixedPositionedStarts A C w B accept).sort =
        early ++ (mixedPositionedStarts X Y w B accept).sort
    exact Or.inr ⟨[], by rw [hA, hC, List.nil_append]⟩

/-- Starts read from the actual flags lie on the band with their entire component;
the last row, rather than the coordinate of the start alone, pays the upper bound. -/
theorem mixed_sorted_component_starts_fit {X Y : Finset ℤ} {w B : ℤ}
    (accept : Finset ℤ → Finset ℤ → Prop) (hX : ∀ i ∈ X, i ≤ w) :
    ∀ a ∈ (mixedPositionedStarts X Y w B accept).sort, 0 ≤ a ∧ a + B ≤ w := by
  classical
  intro a ha
  have hmem := (Finset.mem_sort _).mp ha
  simp only [mixedPositionedStarts, Finset.mem_filter, Finset.mem_Icc] at hmem
  exact ⟨hmem.1.1, hX _ hmem.2.1.last_row⟩

/-- Reflection carries both flags and both zero cuts of a complete placed component.
Its least column becomes `N-b`, also when `a=b` is a genuine unit. -/
theorem PlacedWeakComponent.reflect_birth {X Y : Finset ℤ} {a b : ℤ}
    (h : PlacedWeakComponent X Y a b) (hsquare : X.card = Y.card) (N : ℤ) :
    PlacedWeakComponent (mixedReflectFlags N Y) (mixedReflectFlags N X) (N - b) (N - a) := by
  have hab := h.ordered
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
  · apply mem_mixedReflectFlags.mpr
    simpa only [sub_sub_cancel] using h.last_row
  · apply mem_mixedReflectFlags.mpr
    simpa only [sub_sub_cancel] using h.first_col
  · rw [height_mixed_reflect hsquare, show N - 1 - (N - b - 1) = b by omega]
    exact h.after_zero
  · rw [height_mixed_reflect hsquare, show N - 1 - (N - a) = a - 1 by omega]
    exact h.before_zero
  · intro k hk hk'
    rw [height_mixed_reflect hsquare]
    exact h.interior_pos _ (by omega) (by omega)

/-- The actual sorted cap suffix from the physical surgery directly supplies the marked
convolution inequality.  `accept` classifies complete placed flags for the one chosen whole. -/
theorem MixedCapSuffix.marked_birth_bound {X Y A C : Finset ℤ} {u b w B : ℤ}
    (h : MixedCapSuffix X Y A C u b) (hY : ∀ k ∈ Y, 0 ≤ k)
    (accept : Finset ℤ → Finset ℤ → Prop) (p : ℤ) :
    let zs := (mixedPositionedStarts X Y w B accept).sort
    let cs := (mixedPositionedStarts A C w B accept).sort
    ∀ j l, 0 < j → j ≤ zs.length → l ≤ cs.length → cs.length < j + l →
      p + w - B ≤ mixedBirthAt (mixedBirthReflect (p + w - B) zs) j + mixedBirthAt cs l := by
  intro zs cs j l hj hj' hl hover
  have hsuffix : zs = 0 :: cs ∨ ∃ early : List ℤ, cs = early ++ zs := by
    rcases h.sorted_start_suffix (w := w) (B := B) hY accept with he | ⟨early, he, _⟩
    · exact Or.inl he
    · exact Or.inr ⟨early, he⟩
  have hordered : zs.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  exact mixed_marked_cap_split p w B hordered hsuffix hj hj' hl hover

/-- For width zero the occurrence is a real singleton square: both row and column flags
are present, and the charges on its two sides are zero.  Thus `B = 0` in the cutoff does not
include vacancies or diagonal entries of a positive component. -/
theorem mixed_unit_start_iff {X Y : Finset ℤ} {w a : ℤ} :
    a ∈ mixedPositionedStarts X Y w 0 (fun _ _ => True) ↔
      (0 ≤ a ∧ a ≤ w) ∧ a ∈ X ∧ a ∈ Y ∧
        SkewRibbonPeriod.height X Y (a - 1) = 0 ∧ SkewRibbonPeriod.height X Y a = 0 := by
  classical
  simp only [mixedPositionedStarts, Finset.mem_filter, Finset.mem_Icc, add_zero, and_true]
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨ha, h.last_row, h.first_col, h.before_zero, h.after_zero⟩
  · rintro ⟨ha, hx, hy, hb, he⟩
    exact ⟨ha, le_rfl, hy, hx, hb, he, fun _ hk hk' => (not_lt_of_ge hk hk').elim⟩

/-- If no component of the chosen whole occurs in the marked band, the marked input
can add no rank to a split: its positive index set is empty. -/
theorem mixed_no_marked_occurrence (E : ℤ) {zs : List ℤ} (hz : zs = []) {j : ℕ}
    (hj : j ≤ (mixedBirthReflect E zs).length) : j = 0 := by
  rw [mixed_birth_reflect_length, hz, List.length_nil] at hj
  omega

private theorem reflect_membership {E a : ℤ} {xs : List ℤ} (h : a ∈ mixedBirthReflect E xs) :
    ∃ x ∈ xs, a = E - x := by
  unfold mixedBirthReflect at h
  obtain ⟨x, hx, he⟩ := List.mem_map.mp h
  exact ⟨x, List.mem_reverse.mp hx, he.symm⟩

/-- Source windows for one chosen actual whole.  The two initial cap lists are independent;
only their total multiplicity will enter.  Each marked list is the reflection of the
opposite zero/live head.  The unobserved later list starts at least at the second private band. -/
structure MixedSourceBirthWindows (p w B : ℤ) where
  capMinus : List ℤ
  capPlus : List ℤ
  privateMinus : List ℤ
  headMinus : List ℤ
  headPlus : List ℤ
  laterMinus : List ℤ
  laterPlus : List ℤ
  private_sorted : privateMinus.Pairwise (· ≤ ·)
  head_minus_sorted : headMinus.Pairwise (· ≤ ·)
  head_plus_sorted : headPlus.Pairwise (· ≤ ·)
  cap_minus_suffix : headMinus = 0 :: capMinus ∨ ∃ early : List ℤ, capMinus = early ++ headMinus
  cap_plus_suffix : headPlus = 0 :: capPlus ∨ ∃ early : List ℤ, capPlus = early ++ headPlus
  cap_minus_nonneg : ∀ a ∈ capMinus, 0 ≤ a
  cap_plus_nonneg : ∀ a ∈ capPlus, 0 ≤ a
  private_seats : ∀ a ∈ privateMinus, w ≤ a ∧ a + B ≤ p - 1
  head_minus_seats : ∀ a ∈ headMinus, a + B ≤ w
  head_plus_seats : ∀ a ∈ headPlus, a + B ≤ w
  later_minus_bound : ∀ a ∈ laterMinus, p + w ≤ a
  later_plus_bound : ∀ a ∈ laterPlus, p + w ≤ a

/-- Occurrences in the original inward minus read, with no collapsed or missing first window. -/
def MixedSourceBirthWindows.minus {p w B : ℤ} (W : MixedSourceBirthWindows p w B) : List ℤ :=
  W.capMinus ++ (W.privateMinus ++ (mixedBirthReflect (p + w - B) W.headPlus ++ W.laterMinus))

/-- Occurrences in the original inward plus read, with the physical reflected private list. -/
def MixedSourceBirthWindows.plus {p w B : ℤ} (W : MixedSourceBirthWindows p w B) : List ℤ :=
  W.capPlus ++ (mixedBirthReflect (p + w - B) W.privateMinus ++
    (mixedBirthReflect (p + w - B) W.headMinus ++ W.laterPlus))

private theorem mixed_window_split (p w B : ℤ)
    {c v m rest : List ℤ} {i : ℤ} {j : ℕ} (hj : j ≤ (c ++ (v ++ (m ++ rest))).length)
    (hc : ∀ a ∈ c, 0 ≤ a) (hv : ∀ a ∈ v, w ≤ a) (hm : ∀ a ∈ m, p ≤ a)
    (hr : ∀ a ∈ rest, p + w ≤ a) (hw : 0 ≤ w) (hp : w < p) (hB : 0 ≤ B)
    (hx : 0 ≤ i) :
    let d := mixedBirthAt (c ++ (v ++ (m ++ rest))) j
    0 ≤ d ∧ (d + i < p + w - B →
      (j ≤ c.length ∧ d = mixedBirthAt c j) ∨
      (∃ k, 0 < k ∧ k ≤ v.length ∧ j = c.length + k ∧ d = mixedBirthAt v k) ∨
      (∃ k, 0 < k ∧ k ≤ m.length ∧ j = c.length + v.length + k ∧ d = mixedBirthAt m k)) := by
  let xs := c ++ (v ++ (m ++ rest))
  have hPart : ∀ a ∈ xs, 0 ≤ a := by
    intro a ha
    simp only [xs, List.mem_append] at ha
    rcases ha with ha | ha | ha | ha
    · exact hc a ha
    · exact hw.trans (hv a ha)
    · exact le_trans (by omega) (hm a ha)
    · exact le_trans (by omega) (hr a ha)
  refine ⟨mixed_birth_at_nonneg hj hPart, ?_⟩
  intro hbelow
  by_cases hjc : j ≤ c.length
  · exact Or.inl ⟨hjc, mixed_birth_at_append_left _ _ hjc⟩
  · let k := j - c.length
    have hk : j = c.length + k := by dsimp [k]; omega
    have hkpos : 0 < k := by dsimp [k]; omega
    have he : mixedBirthAt xs j = mixedBirthAt (v ++ (m ++ rest)) k :=
      mixed_birth_at_append_right _ _ (by omega)
    by_cases hkv : k ≤ v.length
    · exact Or.inr (Or.inl ⟨k, hkpos, hkv, hk,
        he.trans (mixed_birth_at_append_left _ _ hkv)⟩)
    · let l := k - v.length
      have hl : k = v.length + l := by dsimp [l]; omega
      have hlpos : 0 < l := by dsimp [l]; omega
      have he' : mixedBirthAt xs j = mixedBirthAt (m ++ rest) l :=
        he.trans (mixed_birth_at_append_right _ _ (by omega))
      by_cases hlm : l ≤ m.length
      · exact Or.inr (Or.inr ⟨l, hlpos, hlm, by omega,
          he'.trans (mixed_birth_at_append_left _ _ hlm)⟩)
      · let t := l - m.length
        have htpos : 0 < t := by dsimp [t]; omega
        have htb : t ≤ rest.length := by dsimp [t]; simp only [List.length_append] at hj; omega
        have he'' : mixedBirthAt xs j = mixedBirthAt rest t :=
          he'.trans (mixed_birth_at_append_right _ _ (by omega))
        have hlater := hr _ (mixed_birth_at_mem htpos htb)
        change mixedBirthAt xs j + i < p + w - B at hbelow
        rw [he''] at hbelow
        omega

/-- Every excessive multiplicity split of the original two inward lists has degree at
least `p+w-B`.  The proof distinguishes two first-private inputs and the reflected
first-marked/true-cap case.  A later input, or a marked input paired with a private
or marked input, is already beyond the cutoff by its physical window. -/
theorem MixedSourceBirthWindows.split_cutoff {p w B : ℤ} (W : MixedSourceBirthWindows p w B)
    (hw : 0 ≤ w) (hp : w < p) (hB : 0 ≤ B)
    {i j : ℕ} (hi : i ≤ W.minus.length) (hj : j ≤ W.plus.length)
    (hover : W.capMinus.length + W.capPlus.length + W.privateMinus.length < i + j) :
    p + w - B ≤ mixedBirthAt W.minus i + mixedBirthAt W.plus j := by
  let C := p + w - B
  have hv₁ : ∀ a ∈ W.privateMinus, w ≤ a := fun a ha => (W.private_seats a ha).1
  have hv₂ : ∀ a ∈ mixedBirthReflect C W.privateMinus, w ≤ a := by
    intro a ha
    obtain ⟨b, hb, he⟩ := reflect_membership ha
    have hseat := (W.private_seats b hb).2
    dsimp [C] at he
    omega
  have hm₁ : ∀ a ∈ mixedBirthReflect C W.headPlus, p ≤ a := by
    intro a ha
    obtain ⟨b, hb, he⟩ := reflect_membership ha
    have hseat := W.head_plus_seats b hb
    dsimp [C] at he
    omega
  have hm₂ : ∀ a ∈ mixedBirthReflect C W.headMinus, p ≤ a := by
    intro a ha
    obtain ⟨b, hb, he⟩ := reflect_membership ha
    have hseat := W.head_minus_seats b hb
    dsimp [C] at he
    omega
  have hn₁ : 0 ≤ mixedBirthAt W.minus i :=
    (mixed_window_split p w B (i := 0) hi W.cap_minus_nonneg hv₁ hm₁ W.later_minus_bound
      hw hp hB le_rfl).1
  have hn₂ : 0 ≤ mixedBirthAt W.plus j :=
    (mixed_window_split p w B (i := 0) hj W.cap_plus_nonneg hv₂ hm₂ W.later_plus_bound
      hw hp hB le_rfl).1
  by_contra hnot
  have hlt : mixedBirthAt W.minus i + mixedBirthAt W.plus j < p + w - B := by omega
  have hminus := (mixed_window_split p w B hi W.cap_minus_nonneg hv₁ hm₁ W.later_minus_bound
    hw hp hB hn₂).2 hlt
  have hplus := (mixed_window_split p w B hj W.cap_plus_nonneg hv₂ hm₂ W.later_plus_bound
    hw hp hB hn₁).2 (by
      change mixedBirthAt W.plus j + mixedBirthAt W.minus i < p + w - B
      omega)
  change
    (i ≤ W.capMinus.length ∧ mixedBirthAt W.minus i = mixedBirthAt W.capMinus i) ∨
      (∃ k, 0 < k ∧ k ≤ W.privateMinus.length ∧ i = W.capMinus.length + k ∧
        mixedBirthAt W.minus i = mixedBirthAt W.privateMinus k) ∨
      (∃ k, 0 < k ∧ k ≤ (mixedBirthReflect C W.headPlus).length ∧
        i = W.capMinus.length + W.privateMinus.length + k ∧
        mixedBirthAt W.minus i = mixedBirthAt (mixedBirthReflect C W.headPlus) k) at hminus
  change
    (j ≤ W.capPlus.length ∧ mixedBirthAt W.plus j = mixedBirthAt W.capPlus j) ∨
      (∃ k, 0 < k ∧ k ≤ (mixedBirthReflect C W.privateMinus).length ∧ j = W.capPlus.length + k ∧
        mixedBirthAt W.plus j = mixedBirthAt (mixedBirthReflect C W.privateMinus) k) ∨
      (∃ k, 0 < k ∧ k ≤ (mixedBirthReflect C W.headMinus).length ∧
        j = W.capPlus.length + (mixedBirthReflect C W.privateMinus).length + k ∧
        mixedBirthAt W.plus j = mixedBirthAt (mixedBirthReflect C W.headMinus) k) at hplus
  rcases hminus with ⟨hiC, hdi⟩ | ⟨a, ha, hab, hi', hdi⟩ | ⟨a, ha, hab, hi', hdi⟩
  · rcases hplus with ⟨hjC, _⟩ | ⟨b, _, hbb, hj', _⟩ | ⟨b, hb, hbb, hj', hdj⟩
    · omega
    · rw [mixed_birth_reflect_length] at hbb
      omega
    · rw [mixed_birth_reflect_length] at hbb hj'
      have hm := mixed_marked_cap_split p w B W.head_minus_sorted W.cap_minus_suffix
        hb hbb hiC (by omega)
      rw [hdi, hdj] at hlt
      dsimp [C] at hlt
      omega
  · rcases hplus with ⟨hjC, _⟩ | ⟨b, _, hbb, hj', hdj⟩ | ⟨b, hb, hbb, _, hdj⟩
    · omega
    · rw [mixed_birth_reflect_length] at hbb
      have hh := mixed_two_private_split p w B W.private_sorted hab hbb (by omega)
      rw [hdi, hdj] at hlt
      dsimp [C] at hlt
      omega
    · have hh₁ := hv₁ _ (mixed_birth_at_mem ha hab)
      have hh₂ := hm₂ _ (mixed_birth_at_mem hb hbb)
      rw [hdi, hdj] at hlt
      omega
  · rcases hplus with ⟨hjC, hdj⟩ | ⟨b, hb, hbb, _, hdj⟩ | ⟨b, hb, hbb, _, hdj⟩
    · rw [mixed_birth_reflect_length] at hab
      have hm := mixed_marked_cap_split p w B W.head_plus_sorted W.cap_plus_suffix
        ha hab hjC (by omega)
      rw [hdi, hdj] at hlt
      dsimp [C] at hlt
      omega
    · have hh₁ := hm₁ _ (mixed_birth_at_mem ha hab)
      have hh₂ := hv₂ _ (mixed_birth_at_mem hb hbb)
      rw [hdi, hdj] at hlt
      omega
    · have hh₁ := hm₁ _ (mixed_birth_at_mem ha hab)
      have hh₂ := hm₂ _ (mixed_birth_at_mem hb hbb)
      rw [hdi, hdj] at hlt
      omega

/-- The remaining single-coframe interface in `rs:coframe-birth`: the order of one actual
coefficient cannot exceed its number of reached physical starts.  The coframe constant is
the case of order zero.  `poleOrder` is zero on regular values, including zero. -/
def MixedCoefficientOccurrenceCut {K : Type*} [Semiring K] (poleOrder : K → ℕ)
    (g : Polynomial K) (xs : List ℤ) : Prop :=
  ∀ d : ℕ, poleOrder (g.coeff d) ≤ xs.length ∧
    mixedBirthAt xs (poleOrder (g.coeff d)) ≤ (d : ℤ)

/-- Source whole-product coefficient cutoff from the two actual single-coframe upper
receipts.  This uses only the upper valuation laws; no claim about a noncancelling birth
(needed on the mate side of `rs:product-birth`) is made. -/
theorem mixed_source_product_pole_cutoff {K : Type*} [Semiring K] {p w B : ℤ}
    (W : MixedSourceBirthWindows p w B) (hw : 0 ≤ w) (hp : w < p) (hB : 0 ≤ B)
    (poleOrder : K → ℕ) (hzero : poleOrder 0 = 0)
    (hadd : ∀ x y, poleOrder (x + y) ≤ max (poleOrder x) (poleOrder y))
    (hmul : ∀ x y, poleOrder (x * y) ≤ poleOrder x + poleOrder y)
    (L R : Polynomial K) (hL : MixedCoefficientOccurrenceCut poleOrder L W.minus)
    (hR : MixedCoefficientOccurrenceCut poleOrder R W.plus)
    {d : ℕ} (hd : (d : ℤ) < p + w - B) :
    poleOrder ((L * R).coeff d) ≤ W.capMinus.length + W.capPlus.length + W.privateMinus.length := by
  classical
  let n := W.capMinus.length + W.capPlus.length + W.privateMinus.length
  have hs (s : Finset (ℕ × ℕ)) (f : ℕ × ℕ → K) (h : ∀ x ∈ s, poleOrder (f x) ≤ n) :
      poleOrder (s.sum f) ≤ n := by
    induction s using Finset.induction_on with
    | empty => simp [hzero]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      apply (hadd _ _).trans
      exact max_le (h a (Finset.mem_insert_self _ _))
        (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))
  rw [Polynomial.coeff_mul]
  apply hs
  intro x hx
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  obtain ⟨hLi, hLd⟩ := hL x.1
  obtain ⟨hRj, hRd⟩ := hR x.2
  apply (hmul _ _).trans
  by_contra hn
  have hcut := W.split_cutoff hw hp hB hLi hRj (by exact lt_of_not_ge hn)
  omega

end SkewRestorationBash
