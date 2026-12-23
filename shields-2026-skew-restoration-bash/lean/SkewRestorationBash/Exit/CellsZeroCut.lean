/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.CellsTableBoards

/-!
# The zero cut from the nonspanning zero table

A zero table that loses its column at zero, loses its last row, or has an interior position at
which its column-minus-row prefix sum vanishes has a zero cut or a missing extreme flag.
-/

open scoped Matrix
namespace SkewRestorationBash

open SkewGluing MarkedInner
open SkewCoframeRigidity.Coframe (CohField)

theorem flag_filter_card {w : ℕ} (S : Finset (Fin (w + 1))) (f : ℤ → ℤ)
    (hS : ∀ i : Fin (w + 1), i ∈ S ↔ f (i.val : ℤ) = 1)
    (hf : ∀ x : ℤ, 0 ≤ x → x ≤ (w : ℤ) → f x = 0 ∨ f x = 1) {c : ℤ} (hc0 : 0 ≤ c)
    (hcw : c ≤ (w : ℤ)) :
    ((S.filter fun i => (i.val : ℤ) ≤ c).card : ℤ) = ∑ x ∈ Finset.Icc (0 : ℤ) c, f x := by
  have himg : (S.filter fun i => (i.val : ℤ) ≤ c).image (fun i : Fin (w + 1) => (i.val : ℤ)) =
      (Finset.Icc (0 : ℤ) c).filter fun x => f x = 1 := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi, hic⟩, rfl⟩
      exact ⟨⟨Int.natCast_nonneg _, hic⟩, (hS i).mp hi⟩
    · rintro ⟨⟨h0, h1⟩, hx⟩
      refine ⟨⟨x.toNat, by omega⟩, ⟨?_, ?_⟩, ?_⟩
      · rw [hS]; simpa [Int.toNat_of_nonneg h0] using hx
      · simp [Int.toNat_of_nonneg h0, h1]
      · simp [Int.toNat_of_nonneg h0]
  have hcard := congrArg Finset.card himg
  rw [Finset.card_image_of_injective _ (fun a b h => Fin.ext (by exact_mod_cast h))] at hcard
  rw [hcard, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx' := Finset.mem_Icc.mp hx
  rcases hf x hx'.1 (by omega) with h | h <;> simp [h]

/-- The zero table of `ω` is nonspanning: it loses its column at zero, loses its last row, or has an
interior position at which its column-minus-row prefix sum vanishes. -/
def NonspanningZero (ω : MarkedInner) (s t : ℤ) : Prop :=
  nativeGridColWord ω s t 0 0 0 ≠ 1 ∨ nativeGridRowWord ω s t ω.widthZ 0 0 ≠ 1 ∨
    ∃ c : ℤ, 0 ≤ c ∧ c < ω.widthZ ∧ tableSum ω s t 0 0 c = 0

theorem zero_cut_of_nonspanning {ω : MarkedInner} (hω : ω.IsLegalNonempty) {s t : ℤ}
    (hph : ω.IsPhases s t) (hne : (ω.case = .c ∨ ω.case = .d) → s ≠ t) {w : ℕ}
    (hw : ω.width = w) (N : H8NativeRead w) (hZ : NativeZeroTable ω s t N)
    (hns : NonspanningZero ω s t) :
    (0 : Fin (w + 1)) ∉ N.zero.cols ∨ Fin.last w ∉ N.zero.rows ∨ N.zero.HasZeroCut := by
  subst hw
  have hwz : ω.widthZ = (ω.width : ℤ) := rfl
  rcases hns with h1 | h2 | ⟨c, hc0, hcw, hc⟩
  · left
    intro h
    exact h1 (by simpa using (hZ 0).2.mp h)
  · right; left
    intro h
    have h2' : nativeGridRowWord ω s t (ω.width : ℤ) 0 0 ≠ 1 := h2
    exact h2' (by simpa using (hZ (Fin.last ω.width)).1.mp h)
  · right; right
    have hf := fun x (h0 : 0 ≤ x) (h1 : x ≤ (ω.width : ℤ)) =>
      (native_words_bit hω s t 0 (Or.inl rfl) h0 h1).1
    have hg := fun x (h0 : 0 ≤ x) (h1 : x ≤ (ω.width : ℤ)) =>
      (native_words_bit hω s t 0 (Or.inl rfl) h0 h1).2
    have hRow (c : ℤ) (h0 : 0 ≤ c) (h1 : c ≤ (ω.width : ℤ)) :=
      flag_filter_card N.zero.rows (fun x => nativeGridRowWord ω s t x 0 0)
        (fun i => (hZ i).1) hf h0 h1
    have hCol (c : ℤ) (h0 : 0 ≤ c) (h1 : c ≤ (ω.width : ℤ)) :=
      flag_filter_card N.zero.cols (fun x => nativeGridColWord ω s t x 0 0)
        (fun i => (hZ i).2) hg h0 h1
    have htot := (tableSum_ports_nonneg hω hph hne 0 (Or.inl rfl) ω.widthZ
      (Int.natCast_nonneg _) le_rfl).2 rfl
    have hall (S : Finset (Fin (ω.width + 1))) :
        S.filter (fun i => (i.val : ℤ) ≤ (ω.width : ℤ)) = S := by
      apply Finset.filter_true_of_mem; intro i _; have := i.isLt; omega
    have hsq : N.zero.rows.card = N.zero.cols.card := by
      have h1 := hRow (ω.width : ℤ) (Int.natCast_nonneg _) le_rfl
      have h2 := hCol (ω.width : ℤ) (Int.natCast_nonneg _) le_rfl
      rw [hall] at h1 h2
      rw [hwz] at htot
      unfold tableSum at htot
      rw [Finset.sum_sub_distrib] at htot
      have : (N.zero.cols.card : ℤ) = N.zero.rows.card := by
        rw [h1, h2]; omega
      exact_mod_cast this.symm
    have hcw' : c + 1 ≤ ω.widthZ := by omega
    refine OrdinaryGapBoard.hasZeroCut_of_prefix_counts N.zero (L := (c + 1).toNat)
      (by omega) (by omega) hsq ?_
    have e (S : Finset (Fin (ω.width + 1))) :
        S.filter (fun i => i.val < (c + 1).toNat) = S.filter (fun i => (i.val : ℤ) ≤ c) := by
      apply Finset.filter_congr; intro i _; omega
    rw [e, e]
    have h1 := hRow c hc0 (by omega)
    have h2 := hCol c hc0 (by omega)
    unfold tableSum at hc
    rw [Finset.sum_sub_distrib] at hc
    have : ((N.zero.rows.filter fun i => (i.val : ℤ) ≤ c).card : ℤ) =
        ((N.zero.cols.filter fun i => (i.val : ℤ) ≤ c).card : ℤ) := by
      rw [h1, h2]; omega
    exact_mod_cast this

end SkewRestorationBash
