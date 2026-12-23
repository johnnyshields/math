/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/ComponentLocalization.lean (prime occurrences)
import SkewRestorationClock.Windows.BordersWinWeak
import SkewRestorationClock.Windows.BordersLocality
import SkewRestorationClock.Grid.BorderForward
import SkewRestorationClock.Domino.Cut
import SkewRestorationClock.Operators.HeadBlocks

/-!
# The upper entries of the projection of the proper board lie in positive components

Formalizes the component localization behind `shields-2026-skew-restoration-clock.tex`,
«Calibration on the pitch grid» (`lem:private-return`, proof): "the components of span at least
`p` are the large ones".  For a profile `P` with proper board `L = properPaddedInverse P`:

* `isCut_projOpOf`: a cut of `L` at `d` (no entry from an input at or after `d` to an output
  before `d`) is a cut of `P = M_{1/U} L M_V`, since both multipliers are lower triangular;
* `isCut_of_hAt`: the cut of `L` at every `d` where the weak height of the flags `(profRows P,
  profCols P)` vanishes;
* `exists_posComp_of_noCut`: positions `a < b` with nonvanishing height on `(a, b]` lie in a
  positive component `[A, B]`;
* `posComp_of_projOp_ne_zero`: a nonzero upper entry `(a, b)` of `projOp (span P) L jtSeries` lies
  in the window `[A, B]` of a positive component of `(profRows P, profCols P)`.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Ribbon SkewRestorationClock.Windows
  PowerSeries Finset

section Cut

variable {K : Type*} [Field K] {m : ℕ}

/-- **The multipliers preserve a cut.** -/
theorem isCut_projOpOf {L : Matrix (Fin (m + 1)) (Fin (m + 1)) K} {d : ℕ} (hL : IsCut L d)
    (H U : K⟦X⟧) : IsCut (projOpOf L H U) d := by
  intro k l hk hl
  unfold Operators.ext
  by_cases h : k < m + 1 ∧ l < m + 1
  · simp only [h, and_self, ↓reduceDIte]
    unfold projOpOf
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : (c : ℕ) ≤ k
    · by_cases h2 : l ≤ (j : ℕ)
      · have := hL c j (by omega) (by omega)
        rw [Operators.ext_fin] at this
        rw [this]; simp
      · have : mulMat m (H * U) j ⟨l, h.2⟩ = 0 := by
          rw [mulMat_apply]; exact ite_eq_right_iff.mpr fun h' => absurd h' (by simpa using h2)
        rw [this, mul_zero]
    · have : mulMat m U⁻¹ ⟨k, h.1⟩ c = 0 := by
        rw [mulMat_apply]; exact ite_eq_right_iff.mpr fun h' => absurd h' (by simpa using h1)
      rw [this, zero_mul, zero_mul]
  · rw [dif_neg h]

end Cut

section Flags

/-- The weak height is the difference of the numbers of columns and rows before `d`. -/
theorem hAt_eq_card (F : Flags) (d : ℕ) :
    hAt F d = ((F.2.filter fun x => x < d).card : ℤ) - ((F.1.filter fun x => x < d).card : ℤ) := by
  classical
  unfold hAt step
  rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have e : ∀ T : Finset ℕ, (Finset.range d).filter (fun j => j ∈ T) = T.filter fun x => x < d := by
    intro T; ext x; simp [and_comm]
  rw [e, e]

end Flags

section Profile

variable {n : ℕ} (P : Profile n)

/-- The counts of positions below `d` of a finset of `Fin (M + 1)` and of its position set agree. -/
theorem card_filter_posSet {M : ℕ} (S : Finset (Fin (M + 1))) (T : Finset ℕ)
    (h : ∀ c, c ∈ posSet S ↔ c ∈ T) (d : ℕ) :
    (S.filter fun i : Fin (M + 1) => (i : ℕ) < d).card = (T.filter fun x => x < d).card := by
  refine Finset.card_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
    exact Finset.mem_filter.2 ⟨(h _).1 ⟨i.2, hi1⟩, hi2⟩
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro c hc
    obtain ⟨hc1, hc2⟩ := Finset.mem_filter.1 hc
    obtain ⟨hlt, hmem⟩ := (h c).2 hc1
    exact ⟨⟨c, hlt⟩, Finset.mem_filter.2 ⟨hmem, hc2⟩, rfl⟩

theorem hAt_profile (d : ℕ) :
    hAt (profRows P, profCols P) d =
      (((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) =>
          (i : ℕ) < d).card : ℤ) -
        (((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
          (i : ℕ) < d).card : ℤ) := by
  rw [hAt_eq_card, card_filter_posSet _ _ (mem_posSet_properCol P) d,
    card_filter_posSet _ _ (mem_posSet_properRow P) d]

/-- **The proper board has a cut at every position of vanishing weak height.** -/
theorem isCut_of_hAt {d : ℕ} (hd : hAt (profRows P, profCols P) d = 0) :
    IsCut (Prof.properPaddedInverse P) d := by
  intro k l hk hl
  unfold Operators.ext
  by_cases h : k < Prof.span P + 1 ∧ l < Prof.span P + 1
  · rw [dif_pos h]
    obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
    have hL := Prof.isPaddedInverse_properPaddedInverse P
    by_cases hc : (⟨k, h.1⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properCol P)
    · by_cases hb : (⟨l, h.2⟩ : Fin (Prof.span P + 1)) ∈ Finset.univ.image (Prof.properRow P)
      · refine Domino.padded_inverse_cut hL (p := q) ?_ ?_ hc (by simp; omega) hb (by simp; omega)
        · intro i c hic
          rw [mulMat_apply]
          exact ite_eq_right_iff.mpr fun h' => absurd h' (by omega)
        · rw [hAt_profile] at hd
          have : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) =>
              (i : ℕ) < q + 1).card = ((Finset.univ.image (Prof.properCol P)).filter
              fun i : Fin (Prof.span P + 1) => (i : ℕ) < q + 1).card := by omega
          convert this.symm.symm using 2 <;>
            · ext i; simp [Nat.lt_succ_iff]
      · exact hL.col_eq_zero _ _ hb
    · exact hL.row_eq_zero _ hc _
  · rw [dif_neg h]

/-- **The weak height of the flags of a profile is nonnegative**: the weak pairing sends each
selected column to a row at or after it. -/
theorem hAt_profile_nonneg (d : ℕ) : 0 ≤ hAt (profRows P, profCols P) d := by
  classical
  rw [hAt_profile]
  obtain ⟨e, -, hweak⟩ := exists_sorted_weak_pairing (Prof.isPaddedInverse_properPaddedInverse P)
  have : ((Finset.univ.image (Prof.properRow P)).filter fun i : Fin (Prof.span P + 1) => (i : ℕ) < d).card ≤
      ((Finset.univ.image (Prof.properCol P)).filter fun i : Fin (Prof.span P + 1) => (i : ℕ) < d).card := by
    refine Finset.card_le_card_of_injOn
      (fun i => if h : i ∈ Finset.univ.image (Prof.properRow P) then ((e.symm ⟨i, h⟩ : Finset.univ.image (Prof.properCol P)) : Fin (Prof.span P + 1)) else i) ?_ ?_
    · intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_filter.1 hi
      simp only [Finset.mem_coe, dif_pos hi1]
      refine Finset.mem_filter.2 ⟨(e.symm ⟨i, hi1⟩).2, ?_⟩
      have h1 := hweak (e.symm ⟨i, hi1⟩)
      simp only [Equiv.apply_symm_apply] at h1
      exact lt_of_le_of_lt h1 hi2
    · intro i hi j hj hij
      obtain ⟨hi1, -⟩ := Finset.mem_filter.1 hi
      obtain ⟨hj1, -⟩ := Finset.mem_filter.1 hj
      simp only [dif_pos hi1, dif_pos hj1] at hij
      have := e.symm.injective (Subtype.ext hij)
      exact congrArg Subtype.val this
  omega

/-- The weak height vanishes after the last position. -/
theorem hAt_profile_end : hAt (profRows P, profCols P) (Prof.span P + 1) = 0 := by
  rw [hAt_eq_card]
  have h1 : ((profCols P).filter fun x => x < Prof.span P + 1) = profCols P :=
    Finset.filter_true_of_mem fun x hx => by have := cols_lt_span P hx; omega
  have h2 : ((profRows P).filter fun x => x < Prof.span P + 1) = profRows P :=
    Finset.filter_true_of_mem fun x hx => by have := rows_lt_span P hx; omega
  simp only [h1, h2, profCols_card, profRows_card]
  simp

/-- The positions `≤ q` of the reflection of `S` are the reflections of the positions `≥ M - q`. -/
theorem card_map_rev_filter {M : ℕ} (S : Finset (Fin (M + 1))) {q : ℕ} (hq : q ≤ M) :
    ((S.map Fin.revPerm.toEmbedding).filter fun i : Fin (M + 1) => (i : ℕ) ≤ q).card =
      S.card - (S.filter fun i : Fin (M + 1) => (i : ℕ) < M - q).card := by
  classical
  rw [Finset.filter_map, Finset.card_map]
  have h1 := Finset.card_filter_add_card_filter_not (s := S) (fun i : Fin (M + 1) => (i : ℕ) < M - q)
  have h2 : (S.filter ((fun i : Fin (M + 1) => (i : ℕ) ≤ q) ∘ Fin.revPerm.toEmbedding)) =
      S.filter (fun i : Fin (M + 1) => ¬ (i : ℕ) < M - q) := by
    refine Finset.filter_congr fun i _ => ?_
    simp only [Function.comp, Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev]
    have := i.2
    omega
  rw [h2]
  omega

/-- **The turned board has a cut wherever the weak height vanishes at the reflected position.** -/
theorem isCut_antiT_of_hAt {d : ℕ} (hd1 : 1 ≤ d) (hdm : d ≤ Prof.span P + 1)
    (hz : hAt (profRows P, profCols P) (Prof.span P + 1 - d) = 0) :
    IsCut (antiT (Prof.properPaddedInverse P)) d := by
  intro k l hk hl
  unfold Operators.ext
  by_cases h : k < Prof.span P + 1 ∧ l < Prof.span P + 1
  · rw [dif_pos h]
    obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
    have hL := (Prof.isPaddedInverse_properPaddedInverse P).antiT
    by_cases hc : (⟨k, h.1⟩ : Fin (Prof.span P + 1)) ∈
        (Finset.univ.image (Prof.properRow P)).map Fin.revPerm.toEmbedding
    · by_cases hb : (⟨l, h.2⟩ : Fin (Prof.span P + 1)) ∈
          (Finset.univ.image (Prof.properCol P)).map Fin.revPerm.toEmbedding
      · refine Domino.padded_inverse_cut hL (p := q) ?_ ?_ hc (by simp; omega) hb (by simp; omega)
        · intro i c hic
          rw [antiT_apply, mulMat_apply]
          exact ite_eq_right_iff.mpr fun h' => absurd h' (by
            simp only [Fin.val_rev]; have := i.2; have := c.2; omega)
        · have hq : q ≤ Prof.span P := by omega
          rw [card_map_rev_filter _ hq, card_map_rev_filter _ hq]
          rw [hAt_profile, show Prof.span P + 1 - (q + 1) = Prof.span P - q by omega] at hz
          have hcr : (Finset.univ.image (Prof.properRow P)).card = n := by
            rw [Finset.card_image_of_injective _ (Prof.properRow_injective P)]; simp
          have hcc : (Finset.univ.image (Prof.properCol P)).card = n := by
            rw [Finset.card_image_of_injective _ (Prof.properCol_injective P)]; simp
          rw [hcr, hcc]
          omega
      · exact hL.col_eq_zero _ _ hb
    · exact hL.row_eq_zero _ hc _
  · rw [dif_neg h]

/-- **Positions with nonvanishing height between them lie in one positive component.** -/
theorem exists_posComp_of_noCut {a b : ℕ} (hab : a < b) (hb : b ≤ Prof.span P)
    (hne : ∀ d, a < d → d ≤ b → hAt (profRows P, profCols P) d ≠ 0) :
    ∃ A B, IsPosComp (profRows P, profCols P) A B ∧ A ≤ a ∧ b ≤ B := by
  classical
  set F := (profRows P, profCols P) with hF
  have hpos : ∀ d, a < d → d ≤ b → 0 < hAt F d := fun d h1 h2 =>
    lt_of_le_of_ne (hAt_profile_nonneg P d) (hne d h1 h2).symm
  have h00 : hAt F 0 = 0 := by simp [hAt]
  have hA0 : hAt F (Nat.findGreatest (fun d => hAt F d = 0) a) = 0 :=
    Nat.findGreatest_spec (P := fun d => hAt F d = 0) (Nat.zero_le a) h00
  have hAle : Nat.findGreatest (fun d => hAt F d = 0) a ≤ a := Nat.findGreatest_le a
  have hAgt : ∀ d, Nat.findGreatest (fun d => hAt F d = 0) a < d → d ≤ a → hAt F d ≠ 0 :=
    fun d h1 h2 => Nat.findGreatest_is_greatest h1 h2
  set A := Nat.findGreatest (fun d => hAt F d = 0) a with hAdef
  have hex : ∃ d, b < d ∧ hAt F d = 0 := ⟨Prof.span P + 1, by omega, hAt_profile_end P⟩
  set B1 := Nat.find hex with hB1
  have hB1spec : b < B1 ∧ hAt F B1 = 0 := Nat.find_spec hex
  have hmin : ∀ d, b < d → d < B1 → hAt F d ≠ 0 := fun d h1 h2 h3 =>
    Nat.find_min hex h2 ⟨h1, h3⟩
  have hposAll : ∀ d, A < d → d < B1 → 0 < hAt F d := by
    intro d h1 h2
    by_cases hda : d ≤ a
    · exact lt_of_le_of_ne (hAt_profile_nonneg P d) (hAgt d h1 hda).symm
    · by_cases hdb : d ≤ b
      · exact hpos d (by omega) hdb
      · exact lt_of_le_of_ne (hAt_profile_nonneg P d) (hmin d (by omega) h2).symm
  refine ⟨A, B1 - 1, ⟨by omega, hA0, fun j h1 h2 => ?_, ?_⟩, hAle, by omega⟩
  · exact hposAll (j + 1) (by omega) (by omega)
  · rw [show B1 - 1 + 1 = B1 by omega]; exact hB1spec.2

/-- **A nonzero upper entry of the projection of the proper board lies in a positive component.** -/
theorem posComp_of_projOp_ne_zero (a₀ b₀ : Fin (Prof.span P + 1)) (hab : (a₀ : ℕ) < b₀)
    (hne : projOp (Prof.span P) (Prof.properPaddedInverse P) jtSeries a₀ b₀ ≠ 0) :
    ∃ A B, IsPosComp (profRows P, profCols P) A B ∧ A ≤ (a₀ : ℕ) ∧ (b₀ : ℕ) ≤ B := by
  refine exists_posComp_of_noCut P hab (by have := b₀.2; omega) fun d h1 h2 hd0 => hne ?_
  have hc := isCut_projOpOf (isCut_of_hAt P hd0) jtSeries
    (unitU (Prof.span P) (Prof.properPaddedInverse P) jtSeries)
  have := hc a₀ b₀ (by omega) (by omega)
  rwa [Operators.ext_fin] at this

/-- **The same for the turned reading**: a nonzero upper entry `(a, b)` of
`projOp (span P) (antiT L) jtSeries` lies in the reflection `[m - B, m - A]` of the window of a
positive component `[A, B]`. -/
theorem posComp_of_projOp_antiT_ne_zero (a₀ b₀ : Fin (Prof.span P + 1)) (hab : (a₀ : ℕ) < b₀)
    (hne : projOp (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries a₀ b₀ ≠ 0) :
    ∃ A B, IsPosComp (profRows P, profCols P) A B ∧ Prof.span P - (b₀ : ℕ) ≥ A ∧
      Prof.span P - (a₀ : ℕ) ≤ B := by
  have hb := b₀.2
  obtain ⟨A, B, hAB, h1, h2⟩ := exists_posComp_of_noCut P (a := Prof.span P - (b₀ : ℕ))
    (b := Prof.span P - (a₀ : ℕ)) (by omega) (by omega) (fun d' hd1 hd2 hd0 => by
      refine hne ?_
      have hc := isCut_projOpOf (isCut_antiT_of_hAt P (d := Prof.span P + 1 - d') (by omega)
        (by omega) (by rw [show Prof.span P + 1 - (Prof.span P + 1 - d') = d' by omega]; exact hd0))
        jtSeries (unitU (Prof.span P) (antiT (Prof.properPaddedInverse P)) jtSeries)
      have := hc a₀ b₀ (by omega) (by omega)
      rwa [Operators.ext_fin] at this)
  exact ⟨A, B, hAB, h1, h2⟩

end Profile

end SkewRestorationClock.Grid
