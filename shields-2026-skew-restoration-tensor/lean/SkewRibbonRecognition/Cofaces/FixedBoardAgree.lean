-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/FixedBoardAgree.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/FixedBoardAgree.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/FixedBoardAgree.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.JtBlockAgree
import SkewRibbonRecognition.Cofaces.FixedSystem
import SkewRibbonRecognition.Cofaces.NativeResponse

/-!
# The fixed-word boards do not involve the top letter

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:zero-matrix`): at a mixed landing the fixed rows
`X_J ∪ (r + B₋)` and the unknown columns `{r + s} ∪ (Y_J ∖ n) ∪ (r + C₋)` have the same number of
entries at or above `r`, so the decreasing board splits into a high and a low part at the same
position.  It is block triangular and its determinant depends only on the letters below `r`,
in particular not on `h_{N_J}`, `N_J = r + v ≥ r`.

* `decEnum_lt_card_iff`: the entries of a decreasing enumeration at or above `θ` come first.
* `fixed_hi_count`: the two lists have equally many entries at or above `r`.
* `fixed_det_agree`: two letter functions agreeing below `r` give the same fixed-word determinant.

Sorry-free.
-/

namespace SkewRibbonRecognition

open SkewGluing Comparison

/-- **The entries of a decreasing enumeration at or above `θ` come first.** -/
theorem decEnum_lt_card_iff (S : Finset ℤ) {m : ℕ} (hS : S.card = m) (θ : ℤ) (i : Fin m) :
    θ ≤ decEnum S hS i ↔ i.val < (S.filter fun x => θ ≤ x).card := by
  classical
  set T : Finset (Fin m) := Finset.univ.filter fun j => θ ≤ decEnum S hS j with hT
  have hanti := decEnum_strictAnti S hS
  have hcard : (S.filter fun x => θ ≤ x).card = T.card := by
    have himg : T.image (decEnum S hS) = S.filter fun x => θ ≤ x := by
      ext y
      simp only [hT, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨decEnum_mem S hS j, hj⟩
      · rintro ⟨hy, hθ⟩
        obtain ⟨j, rfl⟩ := exists_decEnum S hS hy
        exact ⟨j, hθ, rfl⟩
    rw [← himg, Finset.card_image_of_injective _ hanti.injective]
  rw [hcard]
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ T := by
      intro j hj
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi.trans (hanti.antitone (Finset.mem_Iic.mp hj))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this
    omega
  · intro hi
    by_contra hni
    have hsub : T ⊆ Finset.Iio i := by
      intro j hj
      simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      exact hni (hj.trans (hanti.antitone (not_lt.mp hji)))
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this
    omega

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- **The fixed rows and columns have equally many entries at or above `r`.** -/
theorem fixed_hi_count {n : ℤ} (hn : n ∈ betaY μ.E) (hnr : n < μ.period) :
    cnt (fixedRows μ) μ.period = cnt (fixedCols μ s n) μ.period := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨-, -, hYrs, -⟩ := mixed_slots hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set r := μ.period
  set v : ℤ := (μ.width : ℤ)
  set N : ℤ := (span μ.E : ℤ)
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ N ∧ Xw μ.E x = 1 := mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < N ∧ Yw μ.E y = 1 := mem_betaY_iff_Yw hJ
  have hrsY : r + s ∉ (betaY μ.E).erase n := fun h => by
    have := ((hY _).mp (Finset.mem_of_mem_erase h)).2.2; omega
  have hd1 : Disjoint (betaX μ.E) ((privX μ).image (r + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (hX _).mp hx; have := (Finset.mem_filter.mp hy).2; omega
  have hd2 : Disjoint (insert (r + s) ((betaY μ.E).erase n)) ((privY μ).image (r + ·)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx'
    have := (Finset.mem_filter.mp hy).2
    rcases Finset.mem_insert.mp hx with h | h
    · omega
    · have := (hY _).mp (Finset.mem_of_mem_erase h); omega
  have hrows : cnt (fixedRows μ) r = cnt (betaX μ.E) r + cnt (privX μ) (r - r) := by
    unfold fixedRows; rw [cnt_union hd1, cnt_shift]
  have hcols : cnt (fixedCols μ s n) r = cnt ((betaY μ.E).erase n) r +
      (if r ≤ r + s then 1 else 0) + cnt (privY μ) (r - r) := by
    unfold fixedCols; rw [cnt_union hd2, cnt_shift, cnt_insert hrsY]
  have hpx : cnt (privX μ) (r - r) = (privX μ).card := by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
      have := (Finset.mem_filter.mp hx).2; omega
  have hpy : cnt (privY μ) (r - r) = (privY μ).card := by
    unfold cnt; congr 1; exact Finset.filter_true_of_mem fun x hx => by
      have := (Finset.mem_filter.mp hx).2; omega
  have hcardp : (privY μ).card = (privX μ).card := by
    have hmid := legal_mid_card hl
    have eX : (privX μ).card = ((Finset.Ioo (μ.width : ℤ) r).filter fun i => Xw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privX, Finset.mem_filter, Finset.mem_Ioo, hX]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    have eY : (privY μ).card = ((Finset.Ioo (μ.width : ℤ) r).filter fun i => Yw μ.E i = 1).card := by
      congr 1; ext x
      simp only [privY, Finset.mem_filter, Finset.mem_Ioo, hY]
      constructor
      · rintro ⟨⟨-, -, h⟩, h1, h2⟩; exact ⟨⟨h1, h2⟩, h⟩
      · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨by omega, by omega, h⟩, h1, h2⟩
    rw [← eX, ← eY] at hmid; exact_mod_cast hmid
  -- the tail count at `θ = 0`
  have hk := tail_count hJ (r := r) (θ := 0) le_rfl (by omega) (by omega)
  have hh1 : hwd μ.E (r - 1) = 1 := (mixed_heights hl).2.1
  have hh0 : hwd μ.E (0 - 1) = 0 := by unfold hwd; simp
  rw [hh1, hh0] at hk
  have hXlt : ((betaX μ.E).filter (· < r)).filter (fun x => 0 ≤ x) = (betaX μ.E).filter (· < r) :=
    Finset.filter_true_of_mem fun x hx => by have := (hX x).mp (Finset.mem_filter.mp hx).1; omega
  have hYlt : ((betaY μ.E).filter (· < r)).filter (fun x => 0 ≤ x) = (betaY μ.E).filter (· < r) :=
    Finset.filter_true_of_mem fun x hx => by have := (hY x).mp (Finset.mem_filter.mp hx).1; omega
  rw [hXlt, hYlt] at hk
  have hcX := Finset.card_filter_add_card_filter_not (s := betaX μ.E) (fun x => x < r)
  have hcY := Finset.card_filter_add_card_filter_not (s := betaY μ.E) (fun x => x < r)
  have hcc := card_betaX_eq_betaY μ.E
  have heY := card_filter_erase (betaY μ.E) hn r
  have hnr' : ¬ r ≤ n := by omega
  rw [if_neg hnr'] at heY
  have e1 : cnt (betaX μ.E) r = ((betaX μ.E).filter fun x => ¬ x < r).card := by
    unfold cnt; congr 1; ext x; simp
  have e2 : cnt (betaY μ.E) r = ((betaY μ.E).filter fun x => ¬ x < r).card := by
    unfold cnt; congr 1; ext x; simp
  have e3 : cnt ((betaY μ.E).erase n) r = cnt (betaY μ.E) r := by
    unfold cnt; omega
  rw [hrows, hcols, hpx, hpy, if_pos (show r ≤ r + s by omega)]
  omega

/-- **The fixed-word determinant depends only on the letters below `r`.**  In particular it is the
same for two letter functions agreeing below `r`, such as two alphabets differing only in the top
letter `h_{N_J}`. -/
theorem fixed_det_agree {K : Type*} [CommRing K] (h h' : ℤ → K) (hneg : ∀ m < 0, h m = 0)
    (hneg' : ∀ m < 0, h' m = 0) (hag : ∀ m < μ.period, h m = h' m) {n : ℤ}
    (hn : n ∈ betaY μ.E) (hnr : n < μ.period)
    (hcard : (fixedCols μ s n).card = (fixedRows μ).card) :
    (jtK h (decEnum (fixedRows μ) rfl) (decEnum (fixedCols μ s n) hcard)).det =
      (jtK h' (decEnum (fixedRows μ) rfl) (decEnum (fixedCols μ s n) hcard)).det := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hX : ∀ x, x ∈ betaX μ.E ↔ 1 ≤ x ∧ x ≤ (span μ.E : ℤ) ∧ Xw μ.E x = 1 :=
    mem_betaX_iff_Xw hJ
  have hY : ∀ y, y ∈ betaY μ.E ↔ 0 ≤ y ∧ y < (span μ.E : ℤ) ∧ Yw μ.E y = 1 :=
    mem_betaY_iff_Yw hJ
  have hRb : ∀ x ∈ fixedRows μ, x < 2 * μ.period := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · have := (hX x).mp h; omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := (Finset.mem_filter.mp hy).2; omega
  have hCb : ∀ x ∈ fixedCols μ s n, 0 ≤ x := fun x hx => by
    rcases Finset.mem_union.mp hx with h | h
    · rcases Finset.mem_insert.mp h with h | h
      · have := mixed_phases hl hc hph; omega
      · have := (hY x).mp (Finset.mem_of_mem_erase h); omega
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
      have := (Finset.mem_filter.mp hy).2; omega
  have hp := fixed_hi_count hl hc hph hn hnr
  unfold cnt at hp
  refine det_jtK_eq_of_agree h h' hneg hneg' μ.period hag _ _
    ((fixedRows μ).filter fun x => μ.period ≤ x).card ?_ ?_
  · intro i j hi hj
    have h1 := (decEnum_lt_card_iff (fixedRows μ) rfl μ.period i)
    have h2 := (decEnum_lt_card_iff (fixedCols μ s n) hcard μ.period j)
    rw [← hp] at h2
    have : ¬ μ.period ≤ decEnum (fixedRows μ) rfl i := fun h => by
      have := h1.mp h; omega
    have := h2.mpr hj
    omega
  · intro i j hij
    have h1 := (decEnum_lt_card_iff (fixedRows μ) rfl μ.period i)
    have h2 := (decEnum_lt_card_iff (fixedCols μ s n) hcard μ.period j)
    rw [← hp] at h2
    have hb1 := hRb _ (decEnum_mem (fixedRows μ) rfl i)
    have hb2 := hCb _ (decEnum_mem (fixedCols μ s n) hcard j)
    by_cases hi : i.val < ((fixedRows μ).filter fun x => μ.period ≤ x).card
    · have := h1.mpr hi
      have := h2.mpr (hij.mp hi)
      omega
    · have : ¬ μ.period ≤ decEnum (fixedRows μ) rfl i := fun h => hi (h1.mp h)
      omega

end Actual

end SkewRibbonRecognition
