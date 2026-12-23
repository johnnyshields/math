/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/MinorProduct.lean (dependency closure of the cell admission)
import SkewRestorationClock.Grid.FlagsMinor

/-!
# The sorted minor is the product of the minors of the positive components

Formalizes the factorization behind `shields-2026-skew-restoration-clock.tex`, «Whole components
and the two end windows» (`eq:borders`): "the eliminated squares are the selected proper parts and
intervening whole blocks and units".

For a pair of flags `(S, T)` (rows `S`, columns `T`) with nonnegative weak height ending at zero
(`ValidFlags`), `compsOf S T` is the finite set of the positive components `(A, B)` and
`bd_toep_eq_prod_comps` says
`bd toep S T = ∏ C ∈ compsOf S T, bd toep (window S C.1 (C.2 + 1)) (window T C.1 (C.2 + 1))`.
The doubled flags contribute the unit `bd toep {x} {x} = 1`.  The proof peels the first flag as in
`exists_comp_of_dvd`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon
  SkewRestorationClock.Windows Finset

/-- The start of a positive component is a column flag and its end a row flag. -/
theorem isPosComp_mem {S T : Finset ℕ} {A B : ℕ} (h : IsPosComp (S, T) A B) : A ∈ T ∧ B ∈ S := by
  obtain ⟨hAB, hA0, hpos, hB0⟩ := h
  constructor
  · have h1 := hpos A le_rfl hAB
    rw [hAt_succ, hA0] at h1
    by_contra hA
    have e : step (S, T) A = (if A ∈ T then 1 else 0) - (if A ∈ S then 1 else 0) := rfl
    rw [e] at h1
    simp only [hA, ↓reduceIte] at h1
    split_ifs at h1 <;> omega
  · have h1 := hpos (B - 1) (by omega) (by omega)
    rw [show B - 1 + 1 = B by omega] at h1
    rw [hAt_succ] at hB0
    by_contra hB
    have e : step (S, T) B = (if B ∈ T then 1 else 0) - (if B ∈ S then 1 else 0) := rfl
    rw [e] at hB0
    simp only [hB, ↓reduceIte] at hB0
    split_ifs at hB0 <;> omega

open Classical in
/-- The positive components of a pair of flags, as a finite set. -/
noncomputable def compsOf (S T : Finset ℕ) : Finset (ℕ × ℕ) :=
  (T ×ˢ S).filter fun C => IsPosComp (S, T) C.1 C.2

theorem mem_compsOf {S T : Finset ℕ} {C : ℕ × ℕ} : C ∈ compsOf S T ↔ IsPosComp (S, T) C.1 C.2 := by
  classical
  unfold compsOf
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨isPosComp_mem h, h⟩

/-- A positive component starting above a zero of the height is a positive component of the tail
flags. -/
theorem isPosComp_to_above {S T : Finset ℕ} {t : ℕ} (ht : hAt (S, T) t = 0) {A B : ℕ}
    (hA : t ≤ A) (h : IsPosComp (S, T) A B) : IsPosComp (above S t, above T t) A B := by
  obtain ⟨hAB, hA0, hpos, hB0⟩ := h
  refine ⟨hAB, ?_, fun j hj1 hj2 => ?_, ?_⟩
  · rw [hAt_above ht hA]; exact hA0
  · rw [hAt_above ht (by omega)]; exact hpos j hj1 hj2
  · rw [hAt_above ht (by omega)]; exact hB0

/-- **The sorted minor is the product of the minors of the positive components.** -/
theorem bd_toep_eq_prod_comps :
    ∀ k (S T : Finset ℕ), S.card + T.card = k → ValidFlags S T →
      bd toep S T = ∏ C ∈ compsOf S T,
        bd toep (window S C.1 (C.2 + 1)) (window T C.1 (C.2 + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S T hk hv
  classical
  have hcard := hv.card_eq
  by_cases hS0 : S = ∅
  · subst hS0
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (by simpa using hcard.symm)
    subst hT0
    have : compsOf ∅ ∅ = ∅ := by
      ext C; rw [mem_compsOf]; simp only [Finset.notMem_empty, iff_false]
      intro h; exact absurd (isPosComp_mem h).1 (by simp)
    rw [this, bd_empty, Finset.prod_empty]
  have hne : (S ∪ T).Nonempty := by
    obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.2 hS0
    exact ⟨y, Finset.mem_union_left _ hy⟩
  set x := (S ∪ T).min' hne with hxdef
  have hxS : ∀ y ∈ S, x ≤ y := fun y hy => Finset.min'_le _ _ (Finset.mem_union_left _ hy)
  have hxT : ∀ y ∈ T, x ≤ y := fun y hy => Finset.min'_le _ _ (Finset.mem_union_right _ hy)
  have hx : x ∈ S ∨ x ∈ T := Finset.mem_union.1 (Finset.min'_mem _ hne)
  have h0 : hAt (S, T) x = 0 := hAt_eq_zero_of_le hxS hxT
  have hstep : hAt (S, T) (x + 1) = (if x ∈ T then 1 else 0) - (if x ∈ S then 1 else 0) := by
    rw [hAt_succ, h0]; simp [step]
  obtain ⟨hnn, N, hSN, hTN, hNz⟩ := hv
  have hxN : x < N := by
    rcases hx with h | h
    · exact hSN x h
    · exact hTN x h
  have hmin : ∀ N', (∀ y ∈ S, y < N') → (∀ y ∈ T, y < N') → x < N' := by
    intro N' h1 h2
    rcases hx with h | h
    · exact h1 x h
    · exact h2 x h
  have hv' : ValidFlags S T := ⟨hnn, N, hSN, hTN, hNz⟩
  -- no component starts before `x`
  have hbefore : ∀ A B, IsPosComp (S, T) A B → x ≤ A := by
    intro A B h
    by_contra hlt
    have h1 := h.2.2.1 A le_rfl h.1
    rw [hAt_eq_zero_of_le (d := A + 1) (fun y hy => by have := hxS y hy; omega)
      (fun y hy => by have := hxT y hy; omega)] at h1
    exact lt_irrefl _ h1
  by_cases hdbl : x ∈ S ∧ x ∈ T
  · have h1 : hAt (S, T) (x + 1) = 0 := by rw [hstep]; simp [hdbl.1, hdbl.2]
    have hcut := bd_cut_ba toep (fun ρ c hlt => toep_lower ρ c hlt) S T (x + 1) hcard
      (bal_of_hAt_flags h1)
    have e1 : below S (x + 1) = {x} := by
      ext y; simp only [below, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hy'⟩; have := hxS y hy; omega
      · rintro rfl; exact ⟨hdbl.1, by omega⟩
    have e2 : below T (x + 1) = {x} := by
      ext y; simp only [below, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, hy'⟩; have := hxT y hy; omega
      · rintro rfl; exact ⟨hdbl.2, by omega⟩
    rw [hcut, e1, e2, bd_toep_single, one_mul]
    have hv2 : ValidFlags (above S (x + 1)) (above T (x + 1)) :=
      hv'.above h1 (fun N' h1' h2' _ => by have := hmin N' h1' h2'; omega)
    have hlt : (above S (x + 1)).card + (above T (x + 1)).card < k := by
      have hxs : (above S (x + 1)).card < S.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub hdbl.1
        simp [above] at this
      have hxt : (above T (x + 1)).card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    rw [ih _ hlt _ _ rfl hv2]
    have hset : compsOf S T = compsOf (above S (x + 1)) (above T (x + 1)) := by
      ext C
      rw [mem_compsOf, mem_compsOf]
      constructor
      · intro h
        have hAx : x + 1 ≤ C.1 := by
          have := hbefore C.1 C.2 h
          rcases Nat.eq_or_lt_of_le this with he | hl
          · exfalso
            have h2 := h.2.2.1 C.1 le_rfl h.1
            rw [← he, h1] at h2
            exact lt_irrefl _ h2
          · omega
        exact isPosComp_to_above h1 hAx h
      · intro h
        exact (isPosComp_of_above h1 h).1
    rw [hset]
    refine Finset.prod_congr rfl fun C hC => ?_
    rw [mem_compsOf] at hC
    obtain ⟨-, hw1, hw2⟩ := isPosComp_of_above h1 hC
    rw [hw1, hw2]
  · have hxT' : x ∈ T := by
      by_contra hxt
      have hxs : x ∈ S := hx.resolve_right hxt
      have := hnn (x + 1)
      rw [hstep] at this
      simp [hxs, hxt] at this
    have hxS' : x ∉ S := fun h' => hdbl ⟨h', hxT'⟩
    have h1 : hAt (S, T) (x + 1) = 1 := by rw [hstep]; simp [hxT', hxS']
    have hex : ∃ d, x < d ∧ hAt (S, T) d = 0 := ⟨N, hxN, hNz⟩
    set B1 := Nat.find hex with hB1
    have hB1spec : x < B1 ∧ hAt (S, T) B1 = 0 := Nat.find_spec hex
    have hB1min : ∀ d, x < d → d < B1 → hAt (S, T) d ≠ 0 := fun d h1' h2' h3 =>
      Nat.find_min hex h2' ⟨h1', h3⟩
    have hB1x : x + 2 ≤ B1 := by
      by_contra hlt
      have : B1 = x + 1 := by omega
      rw [this] at hB1spec; rw [h1] at hB1spec; exact absurd hB1spec.2 (by norm_num)
    have hpos : ∀ d, x < d → d < B1 → 0 < hAt (S, T) d := fun d h1' h2' =>
      lt_of_le_of_ne (hnn d) (hB1min d h1' h2').symm
    have hcomp : IsPosComp (S, T) x (B1 - 1) := by
      refine ⟨by omega, h0, fun j hj1 hj2 => hpos (j + 1) (by omega) (by omega), ?_⟩
      rw [show B1 - 1 + 1 = B1 by omega]; exact hB1spec.2
    have hcut := bd_cut3 toep (fun ρ c hlt => toep_lower ρ c hlt) S T (t₁ := x) (t₂ := B1)
      (by omega) hcard (bal_of_hAt_flags h0) (bal_of_hAt_flags hB1spec.2)
    have e1 : below S x = ∅ := Finset.filter_eq_empty_iff.2 fun y hy => not_lt.2 (hxS y hy)
    have e2 : below T x = ∅ := Finset.filter_eq_empty_iff.2 fun y hy => not_lt.2 (hxT y hy)
    rw [hcut, e1, e2, bd_empty, one_mul]
    have hv2 : ValidFlags (above S B1) (above T B1) :=
      hv'.above hB1spec.2 (fun N' h1' h2' hN' => Nat.find_min' hex ⟨hmin N' h1' h2', hN'⟩)
    have hlt : (above S B1).card + (above T B1).card < k := by
      have hxs : (above S B1).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
      have hxt : (above T B1).card < T.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub hxT'
        simp [above] at this; omega
      omega
    have ihB := ih _ hlt _ _ rfl hv2
    have hset : compsOf S T = insert (x, B1 - 1) (compsOf (above S B1) (above T B1)) := by
      ext C
      rw [Finset.mem_insert, mem_compsOf, mem_compsOf]
      constructor
      · intro h
        have hAx := hbefore C.1 C.2 h
        rcases Nat.lt_or_ge C.1 B1 with hlt1 | hge
        · left
          rcases Nat.eq_or_lt_of_le hAx with he | hl
          · have hCA : C.1 = x := he.symm
            have hB : C.2 = B1 - 1 := by
              have hz := h.2.2.2
              have hge' : B1 ≤ C.2 + 1 := by
                by_contra hlt2
                have := hB1min (C.2 + 1) (by have := h.1; omega) (by omega)
                exact this hz
              by_contra hne
              have hlt3 : B1 - 1 < C.2 := by omega
              have := h.2.2.1 (B1 - 1) (by omega) hlt3
              rw [show B1 - 1 + 1 = B1 by omega, hB1spec.2] at this
              exact lt_irrefl _ this
            exact Prod.ext hCA hB
          · exfalso
            have := hpos C.1 hl hlt1
            rw [h.2.1] at this
            exact lt_irrefl _ this
        · right
          exact isPosComp_to_above hB1spec.2 hge h
      · rintro (rfl | h)
        · exact hcomp
        · exact (isPosComp_of_above hB1spec.2 h).1
    have hnot : (x, B1 - 1) ∉ compsOf (above S B1) (above T B1) := by
      rw [mem_compsOf]
      intro h
      have hAt' : B1 ≤ x := by
        by_contra hlt
        have h1' := h.2.2.1 x le_rfl h.1
        rw [hAt_above_le (by omega)] at h1'
        exact lt_irrefl _ h1'
      omega
    rw [hset, Finset.prod_insert hnot, ihB, show B1 - 1 + 1 = B1 by omega]
    congr 1
    refine Finset.prod_congr rfl fun C hC => ?_
    rw [mem_compsOf] at hC
    obtain ⟨-, hw1, hw2⟩ := isPosComp_of_above hB1spec.2 hC
    rw [hw1, hw2]

end SkewRestorationClock.Grid
