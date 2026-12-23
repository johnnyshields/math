/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/FlagsMinor.lean (prime occurrences)
import SkewRestorationClock.Grid.ComponentLocalization
import SkewRestorationClock.Windows.BordersCuts
import SkewRestorationClock.Windows.BordersTop

/-!
# A prime dividing a minor divides the minor of a positive component

Formalizes the factorization behind the nondivisibility conditions `q_ne`, `inner_ne` of
`Windows.ProfileOcc` (`shields-2026-skew-restoration-clock.tex`, «Whole components and the two end
windows», `eq:borders`).  For a pair of flags `(S, T)` (rows `S`, columns `T`) with nonnegative weak
height ending at zero, the sorted minor `bd toep S T` is the product of the minors of the positive
components (and units at the doubled flags).

* `ValidFlags`: nonnegative weak height, vanishing after the last flag;
* `exists_comp_of_dvd`: if a prime `f` divides `bd toep S T` then it divides the minor of some
  positive component of `(S, T)`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  Finset

/-- Flags with nonnegative weak height that vanishes after the last flag. -/
def ValidFlags (S T : Finset ℕ) : Prop :=
  (∀ d, 0 ≤ hAt (S, T) d) ∧ ∃ N, (∀ x ∈ S, x < N) ∧ (∀ x ∈ T, x < N) ∧ hAt (S, T) N = 0

theorem ValidFlags.card_eq {S T : Finset ℕ} (h : ValidFlags S T) : S.card = T.card := by
  obtain ⟨-, N, hS, hT, hN⟩ := h
  rw [hAt_eq_card] at hN
  have h1 : (S.filter fun x => x < N) = S := Finset.filter_true_of_mem hS
  have h2 : (T.filter fun x => x < N) = T := Finset.filter_true_of_mem hT
  dsimp only at hN
  rw [h1, h2] at hN
  omega

/-- The weak height is zero when all flags are at least `d`. -/
theorem hAt_eq_zero_of_le {S T : Finset ℕ} {d : ℕ} (hS : ∀ x ∈ S, d ≤ x) (hT : ∀ x ∈ T, d ≤ x) :
    hAt (S, T) d = 0 := by
  rw [hAt_eq_card]
  have h1 : (S.filter fun x => x < d) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx => not_lt.2 (hS x hx)
  have h2 : (T.filter fun x => x < d) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun x hx => not_lt.2 (hT x hx)
  dsimp only
  rw [h1, h2]; simp

/-- The tail flags above a zero of the height have the same height. -/
theorem hAt_above {S T : Finset ℕ} {t : ℕ} (ht : hAt (S, T) t = 0) {d : ℕ} (hd : t ≤ d) :
    hAt (above S t, above T t) d = hAt (S, T) d := by
  rw [hAt_eq_card] at ht ⊢
  rw [hAt_eq_card (S, T) d]
  dsimp only at ht ⊢
  have e : ∀ U : Finset ℕ, ((above U t).filter fun x => x < d).card + (U.filter fun x => x < t).card =
      (U.filter fun x => x < d).card := by
    intro U
    have : (U.filter fun x => x < d) = (U.filter fun x => x < t) ∪ ((above U t).filter fun x => x < d) := by
      ext x; simp only [above, Finset.mem_union, Finset.mem_filter]
      by_cases hx : x ∈ U <;> simp [hx] <;> omega
    rw [this, Finset.card_union_of_disjoint]
    · ring
    · rw [Finset.disjoint_left]; intro x hx hx'; simp only [above, Finset.mem_filter] at hx hx'; omega
  have := e S; have := e T
  omega

theorem hAt_above_le {S T : Finset ℕ} {t d : ℕ} (hd : d ≤ t) :
    hAt (above S t, above T t) d = 0 :=
  hAt_eq_zero_of_le (fun x hx => hd.trans (Finset.mem_filter.1 hx).2)
    (fun x hx => hd.trans (Finset.mem_filter.1 hx).2)

theorem ValidFlags.above {S T : Finset ℕ} (h : ValidFlags S T) {t : ℕ} (ht : hAt (S, T) t = 0)
    (htN : ∀ N, (∀ x ∈ S, x < N) → (∀ x ∈ T, x < N) → hAt (S, T) N = 0 → t ≤ N) :
    ValidFlags (above S t) (above T t) := by
  obtain ⟨h0, N, hS, hT, hN⟩ := h
  refine ⟨fun d => ?_, N, fun x hx => hS x (Finset.mem_filter.1 hx).1,
    fun x hx => hT x (Finset.mem_filter.1 hx).1, ?_⟩
  · by_cases hd : t ≤ d
    · rw [hAt_above ht hd]; exact h0 d
    · rw [hAt_above_le (by omega)]
  · rw [hAt_above ht (htN N hS hT hN), hN]

/-- Balance of two finsets of positions from the vanishing of the height. -/
theorem bal_of_hAt_flags {S T : Finset ℕ} {t : ℕ} (ht : hAt (S, T) t = 0) : Bal S T t := by
  rw [hAt_eq_card] at ht
  dsimp only at ht
  unfold Bal below
  omega

theorem bd_toep_single (x : ℕ) : bd toep ({x} : Finset ℕ) {x} = 1 := by
  rw [bd_eq_det toep (S := {x}) (T := {x}) (n := 1) (by simp) (by simp)]
  have : toep (({x} : Finset ℕ).orderEmbOfFin (by simp : ({x} : Finset ℕ).card = 1) 0)
      (({x} : Finset ℕ).orderEmbOfFin (by simp : ({x} : Finset ℕ).card = 1) 0) = 1 := by
    have h := Finset.orderEmbOfFin_singleton x 0
    rw [h]; simp [toep]
  simpa [Matrix.det_unique] using this

/-- A positive component of the tail flags is a positive component of the original flags. -/
theorem isPosComp_of_above {S T : Finset ℕ} {t : ℕ} (ht : hAt (S, T) t = 0) {A B : ℕ}
    (h : IsPosComp (above S t, above T t) A B) :
    IsPosComp (S, T) A B ∧ window (above S t) A (B + 1) = window S A (B + 1) ∧
      window (above T t) A (B + 1) = window T A (B + 1) := by
  obtain ⟨hAB, hA0, hpos, hB0⟩ := h
  have hAt' : t ≤ A := by
    by_contra hlt
    have h1 := hpos A le_rfl hAB
    rw [hAt_above_le (by omega)] at h1
    exact lt_irrefl _ h1
  refine ⟨⟨hAB, ?_, fun j hj1 hj2 => ?_, ?_⟩, ?_, ?_⟩
  · rw [← hAt_above ht hAt']; exact hA0
  · have := hpos j hj1 hj2
    rwa [hAt_above ht (by omega)] at this
  · rw [← hAt_above ht (by omega)]; exact hB0
  · ext x; simp only [window, above, Finset.mem_filter]; constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩
  · ext x; simp only [window, above, Finset.mem_filter]; constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩; exact ⟨⟨h1, h3⟩, h4⟩
    · rintro ⟨⟨h1, h3⟩, h4⟩; exact ⟨⟨⟨h1, by omega⟩, h3⟩, h4⟩

/-- **A prime dividing the sorted minor divides the minor of a positive component.** -/
theorem exists_comp_of_dvd {f : Lambda} (hf : Prime f) :
    ∀ k (S T : Finset ℕ), S.card + T.card = k → ValidFlags S T → f ∣ bd toep S T →
      ∃ A B, IsPosComp (S, T) A B ∧ f ∣ bd toep (window S A (B + 1)) (window T A (B + 1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S T hk hv hd
  classical
  have hcard := hv.card_eq
  by_cases hS0 : S = ∅
  · exfalso
    subst hS0
    have hT0 : T = ∅ := Finset.card_eq_zero.1 (by simpa using hcard.symm)
    subst hT0
    rw [bd_empty] at hd
    exact hf.not_unit (isUnit_of_dvd_one hd)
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
  by_cases hdbl : x ∈ S ∧ x ∈ T
  · -- a doubled flag: a unit factor
    have h1 : hAt (S, T) (x + 1) = 0 := by rw [hstep]; simp [hdbl.1, hdbl.2]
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
    rw [hcut, e1, e2, bd_toep_single, one_mul] at hd
    have hv2 : ValidFlags (above S (x + 1)) (above T (x + 1)) :=
      hv'.above h1 (fun N' h1' h2' _ => by have := hmin N' h1' h2'; omega)
    have hlt : (above S (x + 1)).card + (above T (x + 1)).card < k := by
      have hxs : (above S (x + 1)).card < S.card := by
        refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub hdbl.1
        simp [above] at this
      have hxt : (above T (x + 1)).card ≤ T.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    obtain ⟨A, B, hAB, hdv⟩ := ih _ hlt _ _ rfl hv2 hd
    obtain ⟨hAB', hw1, hw2⟩ := isPosComp_of_above h1 hAB
    exact ⟨A, B, hAB', by rw [← hw1, ← hw2]; exact hdv⟩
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
    have hB1le : B1 ≤ N := Nat.find_min' hex ⟨hxN, hNz⟩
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
    rw [hcut, e1, e2, bd_empty, one_mul] at hd
    rcases hf.dvd_or_dvd hd with hd1 | hd2
    · exact ⟨x, B1 - 1, hcomp, by rw [show B1 - 1 + 1 = B1 by omega]; exact hd1⟩
    · have hv2 : ValidFlags (above S B1) (above T B1) :=
        hv'.above hB1spec.2 (fun N' h1' h2' hN' => Nat.find_min' hex ⟨hmin N' h1' h2', hN'⟩)
      have hlt : (above S B1).card + (above T B1).card < k := by
        have hxs : (above S B1).card ≤ S.card := Finset.card_le_card (Finset.filter_subset _ _)
        have hxt : (above T B1).card < T.card := by
          refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
          have := hsub hxT'
          simp [above] at this; omega
        omega
      obtain ⟨A, B, hAB, hdv⟩ := ih _ hlt _ _ rfl hv2 hd2
      obtain ⟨hAB', hw1, hw2⟩ := isPosComp_of_above hB1spec.2 hAB
      exact ⟨A, B, hAB', by rw [← hw1, ← hw2]; exact hdv⟩

end SkewRestorationClock.Grid
