-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosIndep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosIndep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosIndep.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosChart
import SkewRibbonRecognition.Completion.AlgIndepCountInv

/-!
# The coordinates of the positive finer are algebraically independent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": at the raw cutoff `N = r (L + 1) - 1` the coordinates `g_{c,j}` (`c ∈ C₀`) and
`q_{d,j}` (`d ∈ [0, r) ∖ B₀`), with the single relation `q_{0,0} = P(0)` removed, number
`|C₀| (L + 1) + (r - |B₀|)(L + 1) - 1 = N`; every letter `h_n` is a polynomial in them and in
`P(0)⁻¹`, so independence of the letters `h_1, …, h_N` gives independence of the coordinates
(`posCoords_independent`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Set

section pos

variable {K : Type} [Field K] [Algebra ℚ K] (r L : ℕ) (C B0 : Finset ℕ)

/-- The residues carrying the free coordinates `q`: `D₀ = [0, r) ∖ B₀`. -/
def posD (r : ℕ) (B0 : Finset ℕ) : Finset ℕ := Finset.range r \ B0

/-- The coordinate index: `g_{c,j}` on the left, `q_{d,j}` on the right, with `q_{0,0}` removed. -/
abbrev PosIdx (r L : ℕ) (C B0 : Finset ℕ) : Type :=
  {p : (C ⊕ posD r B0) × Fin (L + 1) //
    ∀ h : 0 ∈ posD r B0, p ≠ (Sum.inr ⟨0, h⟩, 0)}

/-- The coordinate family of the positive chart. -/
def posCoords (g q : ℕ → ℕ → K) : PosIdx r L C B0 → K := fun p =>
  Sum.elim (fun c => g c.1 p.1.2) (fun d => q d.1 p.1.2) p.1.1

/-- The constant coefficient `P(0) = [t = 0] - [0 ∈ C₀] g_{0,0}` of `P`. -/
def posPi (t : ℕ) (g : ℕ → ℕ → K) : K :=
  (if t = 0 then 1 else 0) - (if 0 ∈ C then g 0 0 else 0)

theorem posS_decomp (t : ℕ) (g : ℕ → ℕ → K) (h : ℕ → K) (n : ℕ) :
    posS r t C h g n = posPi C t g * h n +
      ((Hl h ((n : ℤ) - t) - (if t = 0 then h n else 0)) -
        ∑ c ∈ C, ∑ j ∈ range (n / r + 1),
          if c + j * r ≤ n ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (n - (c + j * r)) else 0) := by
  classical
  unfold posS posPi
  have e1 : ∀ c ∈ C, ∀ j ∈ range (n / r + 1),
      (if c + j * r ≤ n then g c j * h (n - (c + j * r)) else 0) =
      (if c = 0 ∧ j = 0 then g c j * h n else 0) +
        (if c + j * r ≤ n ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (n - (c + j * r)) else 0) := by
    intro c _ j _
    by_cases hcj : c = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := hcj
      simp
    · by_cases hle : c + j * r ≤ n
      · simp [hcj, hle]
      · simp [hcj, hle]
  rw [Finset.sum_congr rfl fun c hc => Finset.sum_congr rfl (e1 c hc)]
  simp only [Finset.sum_add_distrib]
  have e2 : ∑ c ∈ C, ∑ j ∈ range (n / r + 1), (if c = 0 ∧ j = 0 then g c j * h n else 0) =
      if 0 ∈ C then g 0 0 * h n else 0 := by
    have : ∀ c ∈ C, ∑ j ∈ range (n / r + 1), (if c = 0 ∧ j = 0 then g c j * h n else 0) =
        if c = 0 then g 0 0 * h n else 0 := by
      intro c _
      by_cases hc : c = 0
      · subst hc
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · intro hh; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) hh
      · simp [hc]
    rw [Finset.sum_congr rfl this]
    by_cases h0 : 0 ∈ C
    · simp [h0]
    · rw [if_neg h0]
      refine Finset.sum_eq_zero fun c hc => ?_
      have : c ≠ 0 := fun h' => h0 (h' ▸ hc)
      simp [this]
  rw [e2]
  generalize (∑ c ∈ C, ∑ j ∈ range (n / r + 1),
    if c + j * r ≤ n ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (n - (c + j * r)) else 0) = S'
  have hHl : Hl h ((n : ℤ) - ((0 : ℕ) : ℤ)) = h n := by simp [Hl]
  by_cases ht : t = 0
  · subst ht
    rw [hHl]
    by_cases h0 : 0 ∈ C
    · simp only [h0, if_true, ite_true]; ring
    · simp only [h0, if_false, ite_true, ite_false]; ring
  · by_cases h0 : 0 ∈ C
    · simp only [ht, h0, if_true, if_false]; ring
    · simp only [ht, h0, if_false]; ring

theorem posLetter_mem {t : ℕ} (hr : 0 < r) {h : ℕ → K} {g q : ℕ → ℕ → K}
    (hrec : ChartRecurrenceP r L t C B0 h g q) (h0 : h 0 = 1)
    (hπ : posPi C t g ≠ 0) :
    ∀ n, n ≤ r * (L + 1) - 1 →
      h n ∈ Algebra.adjoin ℚ (Set.range (posCoords r L C B0 g q) ∪ {(posPi C t g)⁻¹}) := by
  classical
  set A : Subalgebra ℚ K :=
    Algebra.adjoin ℚ (Set.range (posCoords r L C B0 g q) ∪ {(posPi C t g)⁻¹}) with hA
  have hgA : ∀ c ∈ C, ∀ j ≤ L, g c j ∈ A := by
    intro c hc j hj
    exact Algebra.subset_adjoin (Or.inl ⟨⟨(Sum.inl ⟨c, hc⟩, ⟨j, by omega⟩), fun _ => by simp⟩, rfl⟩)
  have hqA : ∀ d, d ∈ posD r B0 → ∀ j ≤ L, (d ≠ 0 ∨ j ≠ 0) → q d j ∈ A := by
    intro d hd j hj hne
    refine Algebra.subset_adjoin (Or.inl ⟨⟨(Sum.inr ⟨d, hd⟩, ⟨j, by omega⟩), fun h' => ?_⟩, rfl⟩)
    intro heq
    simp only [Prod.mk.injEq, Sum.inr.injEq, Subtype.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    have : j = 0 := by simpa using congrArg Fin.val h2
    rcases hne with hne | hne
    · exact hne h1
    · exact hne this
  have hπA : posPi C t g ∈ A := by
    unfold posPi
    refine A.sub_mem ?_ ?_
    · split_ifs
      · exact A.one_mem
      · exact A.zero_mem
    · split_ifs with h0C
      · exact hgA 0 h0C 0 (Nat.zero_le _)
      · exact A.zero_mem
  have huA : (posPi C t g)⁻¹ ∈ A := Algebra.subset_adjoin (Or.inr rfl)
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [h0]; exact A.one_mem
    have hnL : n / r ≤ L := by
      have : 0 < r * (L + 1) := by positivity
      have : n < r * (L + 1) := by omega
      have := (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact this)
      omega
    have hrn := hrec n hn
    rw [posS_decomp] at hrn
    have hX : ((Hl h ((n : ℤ) - t) - (if t = 0 then h n else 0)) -
        ∑ c ∈ C, ∑ j ∈ range (n / r + 1),
          if c + j * r ≤ n ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (n - (c + j * r)) else 0) ∈ A := by
      refine A.sub_mem ?_ (A.sum_mem fun c hc => A.sum_mem fun j hj => ?_)
      · by_cases ht : t = 0
        · subst ht
          have : Hl h ((n : ℤ) - ((0 : ℕ) : ℤ)) = h n := by simp [Hl]
          rw [this]; simp only [if_true, sub_self]; exact A.zero_mem
        · simp only [ht, if_false, sub_zero]
          unfold Hl
          split_ifs with hneg
          · exact A.zero_mem
          · exact ih _ (by omega) (by omega)
      · split_ifs with hcond
        · exact A.mul_mem (hgA c hc j (by have := Finset.mem_range.mp hj; omega))
            (ih _ (by
              have : 0 < c + j * r := by
                by_contra hz
                exact hcond.2 ⟨by omega, by
                  have : j * r = 0 := by omega
                  rcases Nat.mul_eq_zero.mp this with h' | h'
                  · exact h'
                  · omega⟩
              omega) (by omega))
        · exact A.zero_mem
    have hQ : (if n % r ∈ B0 then (0 : K) else q (n % r) (n / r)) ∈ A := by
      split_ifs with hb
      · exact A.zero_mem
      · refine hqA _ ?_ _ hnL ?_
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hr), hb⟩
        · by_contra hcon
          push_neg at hcon
          have : n = 0 := by
            have := Nat.mod_add_div n r
            rw [hcon.1, hcon.2] at this; omega
          omega
    have hh : h n = (posPi C t g)⁻¹ * ((if n % r ∈ B0 then (0 : K) else q (n % r) (n / r)) -
        ((Hl h ((n : ℤ) - t) - (if t = 0 then h n else 0)) -
          ∑ c ∈ C, ∑ j ∈ range (n / r + 1),
            if c + j * r ≤ n ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (n - (c + j * r)) else 0)) := by
      have h3 : posPi C t g * h n = (if n % r ∈ B0 then (0 : K) else q (n % r) (n / r)) -
          ((Hl h ((n : ℤ) - t) - (if t = 0 then h n else 0)) -
            ∑ c ∈ C, ∑ j ∈ range (n / r + 1),
              if c + j * r ≤ n ∧ ¬ (c = 0 ∧ j = 0) then g c j * h (n - (c + j * r)) else 0) := by
        rw [← hrn]; ring
      rw [← h3, ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
    rw [hh]
    exact A.mul_mem huA (A.sub_mem hQ hX)

theorem posPi_mem {t : ℕ} (g q : ℕ → ℕ → K) (hC : ∀ c ∈ C, c < r) :
    posPi C t g ∈ Algebra.adjoin ℚ (Set.range (posCoords r L C B0 g q)) := by
  classical
  unfold posPi
  set A : Subalgebra ℚ K := Algebra.adjoin ℚ (Set.range (posCoords r L C B0 g q)) with hA
  refine A.sub_mem ?_ ?_
  · split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  · split_ifs with h0C
    · exact Algebra.subset_adjoin ⟨⟨(Sum.inl ⟨0, h0C⟩, ⟨0, Nat.succ_pos _⟩),
        fun _ => by simp⟩, rfl⟩
    · exact A.zero_mem

set_option maxHeartbeats 1600000 in
/-- **The coordinates of the positive chart are algebraically independent.** -/
theorem posCoords_independent {t : ℕ} (hr : 0 < r) {h : ℕ → K} {g q : ℕ → ℕ → K}
    (hB0 : ∀ b ∈ B0, 0 < b ∧ b < r) (hC : ∀ c ∈ C, c < r) (hcard : C.card = B0.card)
    (hrec : ChartRecurrenceP r L t C B0 h g q) (h0 : h 0 = 1) (hπ : posPi C t g ≠ 0)
    (hy : AlgebraicIndependent ℚ (fun k : Fin (r * (L + 1) - 1) => h ((k : ℕ) + 1))) :
    AlgebraicIndependent ℚ (posCoords r L C B0 g q) := by
  classical
  haveI : Finite (PosIdx r L C B0) := inferInstance
  refine algebraicIndependent_of_adjoin_count_inv (F := ℚ) (posCoords r L C B0 g q)
    (fun k : Fin (r * (L + 1) - 1) => h ((k : ℕ) + 1)) hy (posPi C t g)⁻¹ (posPi C t g)
    (posPi_mem r L C B0 g q hC) (inv_mul_cancel₀ hπ) (fun k => ?_) ?_
  · exact posLetter_mem r L C B0 hr hrec h0 hπ _ (by have := k.2; omega)
  · have hD : (posD r B0).card = r - B0.card := by
      unfold posD
      rw [Finset.card_sdiff_of_subset (fun b hb => Finset.mem_range.mpr (hB0 b hb).2),
        Finset.card_range]
    have h0D : 0 ∈ posD r B0 := by
      unfold posD
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hr, fun hb => by have := hB0 0 hb; omega⟩
    have htot : Fintype.card ((C ⊕ posD r B0) × Fin (L + 1)) = r * (L + 1) := by
      simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
      rw [hD, hcard]
      have : B0.card ≤ r := by
        have := Finset.card_le_card (fun b hb => Finset.mem_range.mpr (hB0 b hb).2 : B0 ⊆ range r)
        simpa using this
      have : (B0.card + (r - B0.card)) = r := by omega
      rw [this, Nat.mul_comm]
    have hlt : Fintype.card (PosIdx r L C B0) < Fintype.card ((C ⊕ posD r B0) × Fin (L + 1)) :=
      Fintype.card_subtype_lt (x := (Sum.inr ⟨0, h0D⟩, 0)) (fun hp => hp h0D rfl)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
    omega

end pos

end SkewRibbonRecognition
