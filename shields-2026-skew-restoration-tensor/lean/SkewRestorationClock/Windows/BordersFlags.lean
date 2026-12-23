/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Windows/BordersFlags.lean (border matching and window readout)
import SkewRestorationClock.Windows.BordersLocal
import SkewRestorationClock.Windows.BordersTop
import SkewRestorationClock.Windows.BordersRel
import SkewRestorationClock.Ribbon.Components

/-!
# The occurrences of a prime as positive components of the proper board

Formalizes `shields-2026-skew-restoration-clock.tex`, «Whole components and the two end windows»
(`eq:borders`): "In one reading take all its occurrences in order of opening, at fine positions
`a_1 < ⋯ < a_r` with closes `b_i = a_i + s`.  Put `a_0 = 0`, `b_{r+1} = N`."

The proper board is the flag pair `(Pr, Pc)` of its rows and columns, below `N`.  `OccFlags` says
that `[a (i+1), e i]`, `i < r`, are positive components (`Ribbon.IsPosComp`) of the pair, in
increasing order of opening, and `a 0 = 0`, `e r = N`.  The eliminated block `Q` is the proper
board without the closing rows `e i` and the opening columns `a (i+1)`, `i < r`.
`OccFlags.borderData` is the `BorderData` of `Q`: the balances of `Q` at the openings and closings
come from the balance of the proper board at the starts and ends of components.

Sorry-free.
-/

namespace SkewRestorationClock.Windows

open SkewGluing Finset SkewRestorationClock.Ribbon

section Height

theorem below_succ (S : Finset ℕ) (k : ℕ) :
    (below S (k + 1)).card = (below S k).card + (if k ∈ S then 1 else 0) := by
  by_cases h : k ∈ S
  · have : below S (k + 1) = insert k (below S k) := by
      ext x
      simp only [below, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
        · exact Or.inr ⟨hx, h'⟩
        · exact Or.inl rfl
      · rintro (rfl | ⟨hx, hlt⟩)
        · exact ⟨h, Nat.lt_succ_self _⟩
        · exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
    rw [this, Finset.card_insert_of_notMem]
    · simp [h]
    · intro hm
      exact lt_irrefl _ (Finset.mem_filter.1 hm).2
  · have : below S (k + 1) = below S k := by
      ext x
      simp only [below, Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hlt with h' | rfl
        · exact ⟨hx, h'⟩
        · exact absurd hx h
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, Nat.lt_succ_of_lt hlt⟩
    rw [this]
    simp [h]

/-- The weak height before `k` is the difference of the numbers of columns and rows below `k`. -/
theorem hAt_eq (Pr Pc : Finset ℕ) (k : ℕ) :
    hAt (Pr, Pc) k = ((below Pc k).card : ℤ) - (below Pr k).card := by
  induction k with
  | zero => simp [hAt, below]
  | succ k ih =>
    rw [hAt_succ, ih, below_succ, below_succ]
    simp only [step]
    push_cast
    ring

theorem bal_iff_hAt (Pr Pc : Finset ℕ) (k : ℕ) : Bal Pr Pc k ↔ hAt (Pr, Pc) k = 0 := by
  rw [hAt_eq]
  unfold Bal
  omega

end Height

/-- The occurrences of a prime in the proper board `(Pr, Pc)` of span `N`, `r` of them. -/
structure OccFlags (Pr Pc : Finset ℕ) (N r : ℕ) (a e : ℕ → ℕ) : Prop where
  N_pos : 0 < N
  rows_lt : ∀ x ∈ Pr, x < N
  cols_pos : ∀ x ∈ Pc, 0 < x
  cols_lt : ∀ x ∈ Pc, x < N
  card : Pr.card = Pc.card
  comp : ∀ i, i < r → IsPosComp (Pr, Pc) (a (i + 1)) (e i)
  a_inc : ∀ i, i + 1 < r → a (i + 1) < a (i + 2)
  a_zero : a 0 = 0
  e_last : e r = N

namespace OccFlags

variable {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ} (D : OccFlags Pr Pc N r a e)

include D

theorem a_mem {i : ℕ} (hi : i < r) : a (i + 1) ∈ Pc ∧ a (i + 1) ∉ Pr := by
  have hc := D.comp i hi
  have h2 := hc.2.2.1 (a (i + 1)) le_rfl hc.1
  rw [hAt_succ, hc.2.1] at h2
  have hs := step_le_one (Pr, Pc) (a (i + 1))
  have : step (Pr, Pc) (a (i + 1)) = 1 := by omega
  simp only [step] at this
  constructor
  · by_contra h
    by_cases hm : a (i + 1) ∈ Pr <;> simp [h, hm] at this
  · intro h
    by_cases hm : a (i + 1) ∈ Pc <;> simp [h, hm] at this

theorem a_lt {i j : ℕ} (h : i < j) (hj : j ≤ r) : a i < a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have h1 : a j < a (j + 1) := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · rw [D.a_zero]
        exact D.cols_pos _ (D.a_mem (i := 0) (by omega)).1
      · have := D.a_inc (j - 1) (by omega)
        have e1 : j - 1 + 1 = j := by omega
        have e2 : j - 1 + 2 = j + 1 := by omega
        rwa [e1, e2] at this
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h2 | rfl
    · exact lt_trans (ih h2 (by omega)) h1
    · exact h1

theorem e_mem {i : ℕ} (hi : i < r) : e i ∈ Pr ∧ e i ∉ Pc := by
  have hc := D.comp i hi
  have hlt := hc.1
  have hpos := hc.2.2.1 (e i - 1) (by omega) (by omega)
  have hb : e i - 1 + 1 = e i := by omega
  rw [hb] at hpos
  have h0 := hc.2.2.2
  rw [hAt_succ] at h0
  have hs := step_le_one (Pr, Pc) (e i)
  have : step (Pr, Pc) (e i) = -1 := by omega
  simp only [step] at this
  constructor
  · by_contra h; by_cases hm : e i ∈ Pc <;> simp [h, hm] at this
  · intro h
    by_cases hm : e i ∈ Pr <;> simp [h, hm] at this

theorem a_le {i j : ℕ} (h : i ≤ j) (hj : j ≤ r) : a i ≤ a j := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (D.a_lt h hj).le
  · exact le_rfl

theorem e_lt_a {i : ℕ} (hi : i + 2 ≤ r) : e i < a (i + 2) := by
  by_contra hcon
  have hle : a (i + 2) ≤ e i := not_lt.1 hcon
  have hc := D.comp i (by omega)
  have hlt : a (i + 1) < a (i + 2) := D.a_lt (by omega) hi
  have hpos := hc.2.2.1 (a (i + 2) - 1) (by omega) (by omega)
  have hb : a (i + 2) - 1 + 1 = a (i + 2) := by omega
  rw [hb] at hpos
  have h0 : hAt (Pr, Pc) (a (i + 2)) = 0 := (D.comp (i + 1) (by omega)).2.1
  omega

theorem e_lt {i j : ℕ} (h : i < j) (hj : j ≤ r) : e i < e j := by
  rcases Nat.lt_or_ge j r with hjr | hjr
  · have h1 : e i < a (i + 2) := D.e_lt_a (by omega)
    have h2 : a (i + 2) ≤ a (j + 1) := D.a_le (by omega) (by omega)
    have h3 : a (j + 1) < e j := (D.comp j hjr).1
    omega
  · have hjr' : j = r := by omega
    subst hjr'
    rw [D.e_last]
    exact D.rows_lt _ (D.e_mem (i := i) (by omega)).1

end OccFlags

/-- The eliminated rows and columns. -/
def OccFlags.Qr (Pr : Finset ℕ) (r : ℕ) (e : ℕ → ℕ) : Finset ℕ := Pr \ (range r).image e

/-- The eliminated columns. -/
def OccFlags.Qc (Pc : Finset ℕ) (r : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  Pc \ (range r).image fun j => a (j + 1)

namespace OccFlags

theorem card_below_sdiff {S E : Finset ℕ} (hE : E ⊆ S) (t : ℕ) :
    (below (S \ E) t).card + (below E t).card = (below S t).card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [below, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro (⟨⟨h1, _⟩, h3⟩ | ⟨h1, h3⟩)
      · exact ⟨h1, h3⟩
      · exact ⟨hE h1, h3⟩
    · rintro ⟨h1, h3⟩
      by_cases hx : x ∈ E
      · exact Or.inr ⟨hx, h3⟩
      · exact Or.inl ⟨⟨h1, hx⟩, h3⟩
  · rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [below, Finset.mem_filter, Finset.mem_sdiff] at h1 h2
    exact h1.1.2 h2.1


theorem below_self {S : Finset ℕ} {t : ℕ} (h : ∀ x ∈ S, x < t) : below S t = S := by
  ext x
  simp only [below, Finset.mem_filter, and_iff_left_iff_imp]
  exact h x

variable {Pr Pc : Finset ℕ} {N r : ℕ} {a e : ℕ → ℕ} (D : OccFlags Pr Pc N r a e)

include D

theorem E_subset : (range r).image e ⊆ Pr := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact (D.e_mem (Finset.mem_range.1 hj)).1

theorem A_subset : (range r).image (fun j => a (j + 1)) ⊆ Pc := by
  intro x hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
  exact (D.a_mem (Finset.mem_range.1 hj)).1

omit D in
theorem card_below_image {g : ℕ → ℕ} (hg : ∀ i j, i < r → j < r → g i = g j → i = j) (t : ℕ) :
    (below ((range r).image g) t).card = ((range r).filter fun j => g j < t).card := by
  have : below ((range r).image g) t = ((range r).filter fun j => g j < t).image g := by
    ext x
    simp only [below, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, ht⟩
      exact ⟨j, ⟨hj, ht⟩, rfl⟩
    · rintro ⟨j, ⟨hj, ht⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, ht⟩
  rw [this, Finset.card_image_of_injOn]
  intro i hi j hj hij
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact hg i j hi.1 hj.1 hij

theorem e_inj : ∀ i j, i < r → j < r → e i = e j → i = j := by
  intro i j hi hj h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := D.e_lt h' (by omega); omega
  · have := D.e_lt h' (by omega); omega

theorem a_inj : ∀ i j, i < r → j < r → a (i + 1) = a (j + 1) → i = j := by
  intro i j hi hj h
  by_contra hne
  rcases lt_or_gt_of_ne hne with h' | h'
  · have := D.a_lt (i := i + 1) (j := j + 1) (by omega) (by omega); omega
  · have := D.a_lt (i := j + 1) (j := i + 1) (by omega) (by omega); omega

theorem bal_of {t : ℕ} (h0 : hAt (Pr, Pc) t = 0)
    (hc : ((range r).filter fun j => e j < t).card =
      ((range r).filter fun j => a (j + 1) < t).card) :
    Bal (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) t := by
  have h1 := card_below_sdiff (E_subset D) t
  have h2 := card_below_sdiff (A_subset D) t
  rw [card_below_image (g := e) (e_inj D)] at h1
  rw [card_below_image (g := fun j => a (j + 1)) (a_inj D)] at h2
  have hb := (bal_iff_hAt Pr Pc t).2 h0
  unfold Bal at hb ⊢
  unfold OccFlags.Qr OccFlags.Qc
  omega

theorem hAt_N : hAt (Pr, Pc) (N + 1) = 0 := by
  rw [hAt_eq, below_self (fun x hx => by have := D.cols_lt x hx; omega),
    below_self (fun x hx => by have := D.rows_lt x hx; omega), D.card]
  simp

theorem hAt_a {i : ℕ} (hi : i ≤ r) : hAt (Pr, Pc) (a i) = 0 := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [D.a_zero]; simp [hAt]
  · have := (D.comp (i - 1) (by omega)).2.1
    rwa [Nat.sub_add_cancel hi0] at this

theorem hAt_e {i : ℕ} (hi : i ≤ r) : hAt (Pr, Pc) (e i + 1) = 0 := by
  rcases Nat.lt_or_ge i r with h | h
  · exact (D.comp i h).2.2.2
  · have : i = r := by omega
    subst this
    rw [D.e_last]; exact D.hAt_N

theorem bal_a {i : ℕ} (hi : i ≤ r) : Bal (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) (a i) := by
  refine D.bal_of (D.hAt_a hi) ?_
  have h1 : ((range r).filter fun j => e j < a i) = (range r).filter fun j => j + 2 ≤ i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      by_contra hc
      have h2 : a i ≤ a (j + 1) := D.a_le (by omega) (by omega)
      have h3 : a (j + 1) < e j := (D.comp j hj).1
      omega
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      have := D.e_lt_a (i := j) (by omega)
      have := D.a_le h hi
      omega
  have h2 : ((range r).filter fun j => a (j + 1) < a i) = (range r).filter fun j => j + 2 ≤ i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      by_contra hc
      have := D.a_le (i := i) (j := j + 1) (by omega) (by omega)
      omega
    · rintro ⟨hj, h⟩
      exact ⟨hj, D.a_lt (by omega) hi⟩
  rw [h1, h2]

theorem bal_e {i : ℕ} (hi : i ≤ r) :
    Bal (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) (e i + 1) := by
  refine D.bal_of (D.hAt_e hi) ?_
  have h1 : ((range r).filter fun j => e j < e i + 1) = (range r).filter fun j => j ≤ i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      by_contra hc
      have := D.e_lt (i := i) (j := j) (by omega) (by omega)
      omega
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      rcases lt_or_eq_of_le h with h | rfl
      · have := D.e_lt h hi; omega
      · omega
  have h2 : ((range r).filter fun j => a (j + 1) < e i + 1) = (range r).filter fun j => j ≤ i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      by_contra hc
      have h3 : e i < a (i + 2) := D.e_lt_a (by omega)
      have h4 : a (i + 2) ≤ a (j + 1) := D.a_le (by omega) (by omega)
      omega
    · rintro ⟨hj, h⟩
      refine ⟨hj, ?_⟩
      rcases Nat.lt_or_ge i r with hir | hir
      · have h3 : a (j + 1) ≤ a (i + 1) := D.a_le (by omega) (by omega)
        have h4 : a (i + 1) < e i := (D.comp i hir).1
        omega
      · have := D.cols_lt _ (D.a_mem (i := j) hj).1
        have : e i = N := by have : i = r := by omega
                             subst this; exact D.e_last
        omega
  rw [h1, h2]

theorem card_Q : (OccFlags.Qr Pr r e).card = (OccFlags.Qc Pc r a).card := by
  have h := D.bal_e (i := r) le_rfl
  unfold Bal at h
  rw [D.e_last, below_self, below_self] at h
  · exact h
  · intro x hx
    have := D.cols_lt x (Finset.mem_sdiff.1 hx).1
    omega
  · intro x hx
    have := D.rows_lt x (Finset.mem_sdiff.1 hx).1
    omega

/-- **The `BorderData` of the eliminated block of a proper board with occurrences.** -/
theorem borderData : BorderData toep (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) r a e where
  lower := fun ρ c h => toep_lower ρ c h
  card_eq := D.card_Q
  a_mono := fun i hi => D.a_lt (by omega) (by omega)
  e_mono := fun i hi => D.e_lt (by omega) (by omega)
  open_lt := fun i hi => (D.comp i hi).1
  next_gt := fun i hi => D.e_lt_a hi
  zero_lt := by
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [D.a_zero, D.e_last]; exact D.N_pos
    · have h1 := (D.comp 0 hr).1
      rw [D.a_zero]; omega
  a_not_mem := fun i hi hm => by
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [D.a_zero] at hm
      exact absurd (D.cols_pos _ (Finset.mem_sdiff.1 hm).1) (lt_irrefl _)
    · have := (Finset.mem_sdiff.1 hm).2
      exact this (Finset.mem_image.2 ⟨i - 1, Finset.mem_range.2 (by omega), by
        simp [Nat.sub_add_cancel hi0]⟩)
  e_not_mem := fun i hi hm => by
    rcases Nat.lt_or_ge i r with h | h
    · exact (Finset.mem_sdiff.1 hm).2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 h, rfl⟩)
    · have : i = r := by omega
      subst this
      rw [D.e_last] at hm
      have := D.rows_lt _ (Finset.mem_sdiff.1 hm).1
      omega
  bal_a := fun i hi => D.bal_a hi
  bal_e := fun i hi => D.bal_e hi

theorem rowsB_eq : rowsB (OccFlags.Qr Pr r e) e r = Pr := by
  unfold rowsB OccFlags.Qr
  exact Finset.sdiff_union_of_subset (E_subset D)

theorem colsB_eq : colsB (OccFlags.Qc Pc r a) a r = Pc := by
  unfold colsB OccFlags.Qc
  exact Finset.sdiff_union_of_subset (A_subset D)

theorem window_rows {i : ℕ} (hi : i < r) :
    window (insert (e i) (OccFlags.Qr Pr r e)) (a (i + 1)) (e i + 1) =
      window Pr (a (i + 1)) (e i + 1) := by
  have hlt := (D.comp i hi).1
  ext x
  simp only [window, above, Finset.mem_filter, Finset.mem_insert, OccFlags.Qr, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx | ⟨hx, _⟩, h1⟩, h2⟩
    · subst hx; exact ⟨⟨(D.e_mem hi).1, h1⟩, h2⟩
    · exact ⟨⟨hx, h1⟩, h2⟩
  · rintro ⟨⟨hx, h1⟩, h2⟩
    refine ⟨⟨?_, h1⟩, h2⟩
    by_cases hE : ∃ j, j < r ∧ e j = x
    · obtain ⟨j, hj, rfl⟩ := hE
      left
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : j = i => hne (by rw [h])) with h | h
      · have := D.e_lt_a (i := j) (by omega)
        have := D.a_le (i := j + 2) (j := i + 1) (by omega) (by omega)
        omega
      · have := D.e_lt h (by omega)
        omega
    · right; exact ⟨hx, hE⟩

theorem window_cols {i : ℕ} (hi : i < r) :
    window (insert (a (i + 1)) (OccFlags.Qc Pc r a)) (a (i + 1)) (e i + 1) =
      window Pc (a (i + 1)) (e i + 1) := by
  have hlt := (D.comp i hi).1
  ext x
  simp only [window, above, Finset.mem_filter, Finset.mem_insert, OccFlags.Qc, Finset.mem_sdiff,
    Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨⟨hx | ⟨hx, _⟩, h1⟩, h2⟩
    · subst hx; exact ⟨⟨(D.a_mem hi).1, h1⟩, h2⟩
    · exact ⟨⟨hx, h1⟩, h2⟩
  · rintro ⟨⟨hx, h1⟩, h2⟩
    refine ⟨⟨?_, h1⟩, h2⟩
    by_cases hE : ∃ j, j < r ∧ a (j + 1) = x
    · obtain ⟨j, hj, rfl⟩ := hE
      left
      by_contra hne
      rcases lt_or_gt_of_ne (fun h : j = i => hne (by rw [h])) with h | h
      · have := D.a_lt (i := j + 1) (j := i + 1) (by omega) (by omega)
        omega
      · have h3 := D.e_lt_a (i := i) (by omega)
        have h4 := D.a_le (i := i + 2) (j := j + 1) (by omega) (by omega)
        omega
    · right; exact ⟨hx, hE⟩

/-- **The `MateData` of a proper board with occurrences of the prime `f` of span `s`.**  The
occurrence blocks (the minors of the proper board on `[a (i+1), e i]`) are divisible by `f`, `Q` has
a minor prime to `f`, and so have the windows of `Q`. -/
noncomputable def mateData {f : Lambda} {s : ℕ} (hr : 0 < r)
    (he : ∀ i, i < r → e i = a (i + 1) + s)
    (hocc : ∀ i, i < r → bd toep (window Pr (a (i + 1)) (e i + 1))
      (window Pc (a (i + 1)) (e i + 1)) ∈ Ideal.span {f})
    (hq : bd toep (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) ∉ Ideal.span {f})
    (hin : ∀ i, i ≤ r → innerMinor toep (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) a e i ∉
      Ideal.span {f}) : MateData f s where
  Qr := OccFlags.Qr Pr r e
  Qc := OccFlags.Qc Pc r a
  r := r
  a := a
  e := e
  data := D.borderData
  e_eq := he
  s_lt := fun i hi => by
    rcases Nat.lt_or_ge i r with h | h
    · have := he i h
      have := D.a_lt (i := i) (j := i + 1) (by omega) (by omega)
      omega
    · have : i = r := by omega
      subst this
      have h1 := he (i - 1) (by omega)
      have h2 : e (i - 1) < e i := D.e_lt (by omega) le_rfl
      have h3 : a i = a (i - 1 + 1) := by rw [Nat.sub_add_cancel hr]
      omega
  occ := fun i hi => by rw [D.window_rows hi, D.window_cols hi]; exact hocc i hi
  q_ne := hq
  inner_ne := hin

theorem properMinor_mateData {f : Lambda} {s : ℕ} (hr : 0 < r)
    (he : ∀ i, i < r → e i = a (i + 1) + s)
    (hocc : ∀ i, i < r → bd toep (window Pr (a (i + 1)) (e i + 1))
      (window Pc (a (i + 1)) (e i + 1)) ∈ Ideal.span {f})
    (hq : bd toep (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) ∉ Ideal.span {f})
    (hin : ∀ i, i ≤ r → innerMinor toep (OccFlags.Qr Pr r e) (OccFlags.Qc Pc r a) a e i ∉
      Ideal.span {f}) :
    (D.mateData hr he hocc hq hin).properMinor = bd toep Pr Pc := by
  unfold MateData.properMinor
  change bd toep (rowsB (OccFlags.Qr Pr r e) e r) (colsB (OccFlags.Qc Pc r a) a r) = _
  rw [D.rowsB_eq, D.colsB_eq]

end OccFlags



end SkewRestorationClock.Windows
