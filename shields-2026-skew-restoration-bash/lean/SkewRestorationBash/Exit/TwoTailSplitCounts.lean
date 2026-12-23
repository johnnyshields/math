/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitReader

/-!
# The flag-count splits of a split-zero source pin

The forward source pin board has the rows `fullRows W \ {s}` and the columns `fullCols W \ {t}`.
Their counts agree before the end of the first component, and the counts of the turned pin board
agree before the reflected last component, because the prefix heights vanish at the end of the
first component and before the start of the last one.

The paper (`subsec:uniform-entering-edge-e46`): "Since \(Z\) is split, these are different
components with disjoint closed intervals."

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction

/-- A count of positions below a bound is a prefix count of the position list. -/
theorem card_fin_filter_eq_prefix {w : ℕ} (X : Finset ℤ) (hX : ∀ x ∈ X, 0 ≤ x ∧ x ≤ w)
    (P : Fin (w + 1) → Prop) [DecidablePred P] (hP : ∀ x : Fin (w + 1), P x ↔ (x.val : ℤ) ∈ X)
    (b : ℤ) (hb : 0 ≤ b) :
    (Finset.univ.filter (fun x : Fin (w + 1) => x.val < b.toNat + 1 ∧ P x)).card =
      (X.filter (· ≤ b)).card := by
  refine Finset.card_bij (fun x _ => (x.val : ℤ)) (fun x hx => ?_) (fun x _ y _ h => ?_)
    (fun z hz => ?_)
  · obtain ⟨hlt, hp⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨(hP x).mp hp, ?_⟩
    omega
  · exact Fin.ext (by exact_mod_cast h)
  · obtain ⟨hz, hzb⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0, hw⟩ := hX z hz
    have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h0
    refine ⟨⟨z.toNat, by omega⟩, ?_, hzn⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hP _).mpr (by simpa [hzn] using hz)⟩
    change z.toNat < b.toNat + 1
    omega

/-- A count of reflected positions at least `a` is a suffix count of the position list. -/
theorem card_fin_filter_eq_suffix {w : ℕ} (Y : Finset ℤ) (hY : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ w)
    (P : Fin (w + 1) → Prop) [DecidablePred P]
    (hP : ∀ x : Fin (w + 1), P x ↔ ((w : ℤ) - x.val) ∈ Y) (a : ℤ) (ha0 : 0 ≤ a)
    (haw : a ≤ w) :
    (Finset.univ.filter (fun x : Fin (w + 1) => x.val < w + 1 - a.toNat ∧ P x)).card =
      (Y.filter (a ≤ ·)).card := by
  refine Finset.card_bij (fun x _ => (w : ℤ) - x.val) (fun x hx => ?_) (fun x _ y _ h => ?_)
    (fun z hz => ?_)
  · obtain ⟨hlt, hp⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_filter.mpr ⟨(hP x).mp hp, ?_⟩
    omega
  · apply Fin.ext
    have : (x.val : ℤ) = y.val := by omega
    exact_mod_cast this
  · obtain ⟨hz, hza⟩ := Finset.mem_filter.mp hz
    obtain ⟨h0, hw⟩ := hY z hz
    have hxn : (((w : ℤ) - z).toNat : ℕ) = (w : ℤ) - z := Int.toNat_of_nonneg (by omega)
    refine ⟨⟨((w : ℤ) - z).toNat, by omega⟩, ?_, by simp [hxn]⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, (hP _).mpr (by simpa [hxn] using hz)⟩
    change ((w : ℤ) - z).toNat < w + 1 - a.toNat
    omega

/-- The count of a suffix is the total minus the count of the prefix before it. -/
theorem card_suffix_eq_sub_prefix (Y : Finset ℤ) (a : ℤ) :
    ((Y.filter (a ≤ ·)).card : ℤ) = Y.card - (Y.filter (· ≤ a - 1)).card := by
  have h := Finset.card_filter_add_card_filter_not (s := Y) (fun z => a ≤ z)
  have h2 : Y.filter (fun z => ¬ a ≤ z) = Y.filter (· ≤ a - 1) := by
    ext z
    simp only [Finset.mem_filter]
    constructor <;> rintro ⟨hz, h⟩ <;> refine ⟨hz, ?_⟩ <;> omega
  rw [h2] at h
  omega

/-- **The flag-count splits of the source pin boards of a split-zero source.** -/
theorem tts_split_counts {χ : Chart} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hI : SkewRibbonPeriod.interior χ.D = ∅) (hph : χ.ω.IsPhases s t) (ht : 0 < t)
    (hs0 : s < χ.ω.widthZ) (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t)
    (hz0 : ∀ j : ℕ, 0 < j → j < span χ.D → ordinarySourceLiveBit χ.D j = false)
    (hM : 2 ≤ span χ.D)
    (hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < s ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      ((Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
          x.val < b.toNat + 1 ∧
            Xw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
        (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
          x.val < b.toNat + 1 ∧
            Yw (χ.ω.compose χ.D) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) ∧
      ((Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
          x.val < χ.ω.width + 1 - a.toNat ∧
            Xw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card =
        (Finset.univ.filter (fun x : Fin (χ.ω.width + 1) =>
          x.val < χ.ω.width + 1 - a.toNat ∧
            Yw (rotate (χ.ω.compose χ.D)) ((1 * χ.ω.period.toNat + x.val : ℕ) : ℤ) = 1)).card) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hF : IsConnectedSkew (χ.ω.compose χ.D) := isConnectedSkew_of_isSourceMinimal hχ
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  obtain ⟨hts, bb, aa, hfirst, hlast, hba, haw⟩ := ordinary_split_zero_components hWc hsI htC hnon
  have hs' : s ∈ ordinaryFullRows χ.ω.W := Finset.mem_insert_of_mem hsI
  have ht' : t ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_of_mem htC
  have hb0 : 0 ≤ bb := hfirst.ordered
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hbs : bb < s ∧ t ≤ bb := by
    have h1 := ordinary_flag_height_pos hWc hb0 (by omega : bb < (span χ.ω.W : ℤ))
    have h2 := hfirst.after_zero
    rw [ordinary_deleted_height hs' ht'] at h2
    split_ifs at h2 <;> omega
  set X : Finset ℤ := (ordinaryFullRows χ.ω.W).erase s with hXdef
  set Y : Finset ℤ := (ordinaryFullCols χ.ω.W).erase t with hYdef
  have hXb : ∀ x ∈ X, 0 ≤ x ∧ x ≤ χ.ω.width := fun x hx => by
    have := (mem_fullRows_iff hWc x).mp (Finset.mem_of_mem_erase hx)
    exact ⟨by omega, by omega⟩
  have hYb : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ χ.ω.width := fun y hy => by
    have := (mem_fullCols_iff hWc y).mp (Finset.mem_of_mem_erase hy)
    exact ⟨this.1, by omega⟩
  have hsrc := fun j hj hjM k hk => tts_source_zero_pin_words_gen hχ hW hHH hI hph hj hjM
    (hz0 j hj hjM) k hk
  have hpinX : ∀ j, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
      (Xw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔ (k : ℤ) ∈ X) := by
    intro j hj hjM k hk
    rw [(hsrc j hj hjM k hk).1, hXdef, Finset.mem_erase, mem_fullRows_iff hWc]
    have hsw1 : Xw χ.ω.W s = 1 := ((mem_fullRows_iff hWc s).mp hs').2.2
    by_cases hks : (k : ℤ) = s
    · rw [ite_eq_left hks, hks, hsw1]
      simp
    · rw [ite_eq_right hks, sub_zero]
      constructor
      · intro h
        refine ⟨hks, ?_, by change (k : ℤ) ≤ (χ.ω.width : ℤ); exact_mod_cast hk, h⟩
        by_contra hlt
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.cast_zero, Xw_zero] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hpinY : ∀ j, 0 < j → j < span χ.D → ∀ k : ℕ, k ≤ χ.ω.width →
      (Yw (χ.ω.compose χ.D) ((j * χ.ω.period.toNat + k : ℕ) : ℤ) = 1 ↔ (k : ℤ) ∈ Y) := by
    intro j hj hjM k hk
    rw [(hsrc j hj hjM k hk).2, hYdef, Finset.mem_erase, mem_fullCols_iff hWc]
    have htw1 : Yw χ.ω.W t = 1 := ((mem_fullCols_iff hWc t).mp ht').2.2
    by_cases hkt : (k : ℤ) = t
    · rw [ite_eq_left hkt, hkt, htw1]
      simp
    · rw [ite_eq_right hkt, sub_zero]
      constructor
      · intro h
        refine ⟨hkt, by positivity, ?_, h⟩
        by_contra hge
        have hkw : (k : ℤ) = (span χ.ω.W : ℤ) := by
          have hk' : (k : ℤ) ≤ (χ.ω.width : ℤ) := by exact_mod_cast hk
          omega
        have hz := Yw_span (P := χ.ω.W) (span_pos hWc)
        rw [hkw, hz] at h
        exact absurd h (by norm_num)
      · rintro ⟨-, -, -, h⟩; exact h
  have hspZ : (span (χ.ω.compose χ.D) : ℤ) = ((span χ.D * χ.ω.period.toNat + χ.ω.width : ℕ) : ℤ) :=
    by rw [hspF]
  have hcardX := hfirst.after_zero
  refine ⟨bb, aa, hfirst, hlast, hbs.2, hbs.1, hba, haw, ?_, ?_⟩
  · rw [card_fin_filter_eq_prefix X hXb _ (fun x => hpinX 1 one_pos (by omega) x.val
      (by have := x.isLt; omega)) bb hb0,
      card_fin_filter_eq_prefix Y hYb _ (fun x => hpinY 1 one_pos (by omega) x.val
      (by have := x.isLt; omega)) bb hb0]
    unfold SkewRibbonPeriod.height at hcardX
    omega
  · have hrefl := fun (x : Fin (χ.ω.width + 1)) =>
      reflect_pin_words hF hspF (j := span χ.D - 1) (j' := 1) (x := x.val) (by omega)
        (by have := x.isLt; omega)
    have hrv : ∀ x : Fin (χ.ω.width + 1), (((χ.ω.width - x.val : ℕ)) : ℤ) =
        (χ.ω.width : ℤ) - x.val := fun x => Nat.cast_sub (by have := x.isLt; omega)
    rw [card_fin_filter_eq_suffix Y hYb _ (fun x => by
        rw [(hrefl x).1, hpinY (span χ.D - 1) (by omega) (by omega) _ (by omega), hrv]) aa
        (by omega) (by omega),
      card_fin_filter_eq_suffix X hXb _ (fun x => by
        rw [(hrefl x).2, hpinX (span χ.D - 1) (by omega) (by omega) _ (by omega), hrv]) aa
        (by omega) (by omega)]
    have h1 := hlast.before_zero
    have h2 := hlast.after_zero
    have e1 : Y.filter (· ≤ (span χ.ω.W : ℤ)) = Y :=
      Finset.filter_true_of_mem fun y hy => by have := hYb y hy; omega
    have e2 : X.filter (· ≤ (span χ.ω.W : ℤ)) = X :=
      Finset.filter_true_of_mem fun y hy => by have := hXb y hy; omega
    unfold SkewRibbonPeriod.height at h1 h2
    rw [e1, e2] at h2
    have c1 := card_suffix_eq_sub_prefix Y aa
    have c2 := card_suffix_eq_sub_prefix X aa
    have : ((Y.filter (aa ≤ ·)).card : ℤ) = (X.filter (aa ≤ ·)).card := by omega
    exact_mod_cast this

end SkewRestorationBash

