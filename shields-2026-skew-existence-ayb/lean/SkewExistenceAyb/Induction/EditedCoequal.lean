/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Induction.Terminal
import SkewGluing.OlsonHarris.Plan.Assemble

/-!
# `app:edits`: the edited diagrams are coequal

`s_C = s_D` for the first two of the four edited words, and hence `s_{C'} = s_{D'}`: from the
terminal identity, the edited determinants and irreducibility.

**Differs from the paper's route.**  The quotients of proper determinants are not factored over
nested cuts: each proper determinant involved avoids the letter `h_L`, `L` the span of `C`, which
occurs in the irreducible `s_C`.
-/

namespace SkewExistenceAyb.Induction

open SkewGluing SkewRestorationClock.Words MvPolynomial

/-- The entry `S_{A,a}[i]`: the input for the label `Y`, the output for the label `X`. -/
noncomputable def signal {A : Diagram} (hA : IsConnectedSkew A) : Label → ℕ → HField
  | .Y => uA hA
  | .X => vA hA

/-- **The prefix through a cut**: a connected diagram with the words of `A` up to `c` and a
terminal cap, with the same entries up to `c`. -/
theorem exists_prefix {A : Diagram} (hA : IsConnectedSkew A) {c : ℕ} (hc : c < span A)
    (h1 : heightB A c = 1) :
    ∃ (P : Diagram) (hP : IsConnectedSkew P), span P = c + 1 ∧
      (∀ l, ∀ i ≤ c, signal hP l i = signal hA l i) ∧
      boundaryY P = (boundaryY A).filter (· ≤ c) ∧
      boundaryX P \ {span P} = (boundaryX A).filter (· ≤ c) := by
  have cw := closedWord_wordX_wordY hA
  set X' : ℕ → ℤ := fun k => if k = c + 1 then 1 else wordX A k with hX'
  set Y' : ℕ → ℤ := fun k => if k = c + 1 then 0 else wordY A k with hY'
  have height : ∀ k ≤ c, wordHeight X' Y' k = wordHeight (wordX A) (wordY A) k := by
    intro k hk
    refine Finset.sum_congr rfl fun i hi => ?_
    have : i ≠ c + 1 := by have := Finset.mem_range.mp hi; omega
    simp only [hX', hY', ite_eq_right this]
  have hend : wordHeight X' Y' (c + 1) = 0 := by
    have : wordHeight X' Y' (c + 1) = wordHeight X' Y' c + (Y' (c + 1) - X' (c + 1)) := by
      unfold wordHeight
      rw [Finset.sum_range_succ]
    have h1' : wordHeight (wordX A) (wordY A) c = 1 := h1
    rw [this, height c le_rfl, h1']
    simp [hX', hY']
  have cw' : ClosedWord (c + 1) X' Y' := by
    refine ⟨by omega, ?_, by simp [hX', hY'], ?_, ?_, hend⟩
    · simp only [hX', hY', ite_eq_right (show 0 ≠ c + 1 by omega)]
      exact cw.cap_zero
    · intro k hk1 hk2
      simp only [hX', hY', ite_eq_right (show k ≠ c + 1 by omega)]
      exact cw.binary_le (by omega)
    · intro k hk
      rw [height k (by omega)]
      exact cw.height_pos k (by omega)
  obtain ⟨P, hP, hsP, hwP, -⟩ := exists_connectedSkew_of_closedWord cw'
  have low : ∀ k ≤ c, wordX P k = wordX A k ∧ wordY P k = wordY A k := by
    intro k hk
    have := hwP k (by omega)
    simpa only [hX', hY', ite_eq_right (show k ≠ c + 1 by omega)] using this
  have hcP : c < span P := by omega
  have hP1 : heightB P c = 1 := by
    have e : heightB P c = heightB A c := by
      unfold heightB wordHeight
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [(low i (by omega)).1, (low i (by omega)).2]
    rw [e, h1]
  have hu : ∀ k ≤ c, uA hP k = uA hA k :=
    uA_eq_of_cut hA hP hc hcP h1 low
  refine ⟨P, hP, hsP, fun l i hi => ?_, ?_, ?_⟩
  · cases l
    · simp only [signal, vA, heat]
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [hu j (by omega)]
    · exact hu i hi
  · ext k
    simp only [boundaryY, Finset.mem_filter, Finset.mem_range, hsP]
    constructor
    · rintro ⟨hk, hy⟩
      have hkc : k ≤ c := by
        by_contra hcon
        have : k = c + 1 := by omega
        rw [(hwP k (by omega)).2] at hy
        simp [hY', this] at hy
      rw [(low k hkc).2] at hy
      exact ⟨⟨by omega, hy⟩, hkc⟩
    · rintro ⟨⟨-, hy⟩, hkc⟩
      exact ⟨by omega, (low k hkc).2.trans hy⟩
  · ext k
    simp only [boundaryX, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range,
      Finset.mem_singleton, hsP]
    constructor
    · rintro ⟨⟨hk, hx⟩, hne⟩
      have hkc : k ≤ c := by omega
      rw [(low k hkc).1] at hx
      exact ⟨⟨by omega, hx⟩, hkc⟩
    · rintro ⟨⟨-, hx⟩, hkc⟩
      exact ⟨⟨by omega, (low k hkc).1.trans hx⟩, by omega⟩

theorem wordHeight_remove {X Y : ℕ → ℤ} {l : Label} {w : ℕ}
    (hbit : SkewRestorationClock.Words.support X Y l w = 1)
    (k : ℕ) : wordHeight (removeX X l w) (removeY Y l w) k
      = wordHeight X Y k - if w ≤ k then 1 else 0 := by
  have charge : ∀ i, removeY Y l w i - removeX X l w i
      = (Y i - X i) - if i = w then 1 else 0 := by
    intro i
    unfold removeX removeY
    by_cases hi : i = w
    · subst hi
      cases l <;> simp only [SkewRestorationClock.Words.support] at hbit <;>
        simp only [true_and, reduceCtorEq, ite_true, ite_false] <;> omega
    · simp [hi]
  unfold wordHeight
  simp only [charge, Finset.sum_sub_distrib]
  rw [Finset.sum_ite_eq' (Finset.range (k + 1)) w fun _ => (1 : ℤ)]
  simp only [Finset.mem_range, Nat.lt_succ_iff]

/-- The data of a removal: `C` carries the words of `A` up to `c` with the bit `(l, i)` removed. -/
def IsRemoval (A C : Diagram) (l : Label) (i c : ℕ) : Prop :=
  span C = c ∧ ∀ k ≤ c, wordX C k = removeX (wordX A) l i k ∧ wordY C k = removeY (wordY A) l i k

theorem IsRemoval.boundaryY {A C : Diagram} {l : Label} {i c : ℕ} (h : IsRemoval A C l i c)
    (hc : c < span A) :
    boundaryY C = ((boundaryY A).filter (· ≤ c)).filter fun k => ¬ (k = i ∧ l = .Y) := by
  ext k
  simp only [SkewExistenceAyb.boundaryY, Finset.mem_filter, Finset.mem_range, h.1]
  have e : k ≤ c → (wordY C k = 1 ↔ wordY A k = 1 ∧ ¬ (k = i ∧ l = .Y)) := by
    intro hk
    rw [(h.2 k hk).2]
    unfold removeY
    split
    · next hh => simp [hh]
    · next hh => exact (and_iff_left hh).symm
  constructor
  · rintro ⟨hk, hy⟩
    obtain ⟨h1, h2⟩ := (e (by omega)).mp hy
    exact ⟨⟨⟨by omega, h1⟩, by omega⟩, h2⟩
  · rintro ⟨⟨⟨-, h1⟩, hk⟩, h2⟩
    exact ⟨by omega, (e hk).mpr ⟨h1, h2⟩⟩

theorem IsRemoval.boundaryX {A C : Diagram} {l : Label} {i c : ℕ} (h : IsRemoval A C l i c)
    (hc : c < span A) (hi : i ≤ c) :
    SkewExistenceAyb.boundaryX C = if l = .X
      then insert i ((SkewExistenceAyb.boundaryX A).filter (· ≤ c))
      else (SkewExistenceAyb.boundaryX A).filter (· ≤ c) := by
  have e : ∀ k ≤ c, (wordX C k = 1 ↔ wordX A k = 1 ∨ (k = i ∧ l = .X)) := by
    intro k hk
    rw [(h.2 k hk).1]
    unfold removeX
    split
    · next hh => simp [hh]
    · next hh => exact (or_iff_left hh).symm
  ext k
  split
  · next hl =>
    simp only [SkewExistenceAyb.boundaryX, Finset.mem_filter, Finset.mem_range, h.1,
      Finset.mem_insert]
    constructor
    · rintro ⟨hk, hx⟩
      rcases (e k (by omega)).mp hx with h1 | ⟨h1, -⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, by omega⟩
      · exact Or.inl h1
    · rintro (rfl | ⟨⟨-, h1⟩, hk⟩)
      · exact ⟨by omega, (e k hi).mpr (Or.inr ⟨rfl, hl⟩)⟩
      · exact ⟨by omega, (e k hk).mpr (Or.inl h1)⟩
  · next hl =>
    simp only [SkewExistenceAyb.boundaryX, Finset.mem_filter, Finset.mem_range, h.1]
    constructor
    · rintro ⟨hk, hx⟩
      rcases (e k (by omega)).mp hx with h1 | ⟨-, h1⟩
      · exact ⟨⟨by omega, h1⟩, by omega⟩
      · exact absurd h1 hl
    · rintro ⟨⟨-, h1⟩, hk⟩
      exact ⟨by omega, (e k hk).mpr (Or.inl h1)⟩

/-- **An entry at a removed date is an edited determinant**: with `C` the removal through the cut
`c`, `S_{A,l}[i] K = +- s_C` for a nonzero `K` in the letters below `c`. -/
theorem signal_mul_eq {A C : Diagram} (hA : IsConnectedSkew A) (hC : IsConnectedSkew C)
    {l : Label} {i c : ℕ} (hr : IsRemoval A C l i c) (hi0 : 0 < i) (hic : i ≤ c)
    (hc : c < span A) (h1 : heightB A c
        = 1) (hbit : SkewRestorationClock.Words.support (wordX A) (wordY A) l i = 1) :
    ∃ (K : Lambda) (ε : HField), K ≠ 0 ∧ K ∈ supported ℚ (lettersBelow c) ∧ (ε = 1 ∨ ε = -1) ∧
      signal hA l i * algebraMap Lambda HField K
        = ε * algebraMap Lambda HField (cellSchur C) := by
  obtain ⟨P, hP, hsP, hsig, hY, hX⟩ := exists_prefix hA hc h1
  obtain ⟨S⟩ := nonempty_seats hP
  have hK : S.properDet ∈ supported ℚ (lettersBelow c) := by
    have bound : ∀ a b, (S.properX a : ℤ) - S.properY b < c := by
      intro a b
      have h1 : S.properX a < c + 1 := by
        have : S.x a.castSucc < S.x (Fin.last S.rows) := S.x_mono (Fin.castSucc_lt_last a)
        rw [S.x_last, hsP] at this
        exact this
      have h2 : 0 < S.properY b := S.y_succ_pos b
      omega
    unfold Seats.properDet
    rw [jtDet, Matrix.det_apply]
    refine sum_mem fun σ _ => ?_
    rw [Units.smul_def]
    exact zsmul_mem (prod_mem fun a _ => hh_mem_supported (bound _ _)) _
  have hsupp : i ∈ boundaryY A ∨ l = .X := by
    cases l
    · exact Or.inr rfl
    · refine Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩)
      exact hbit
  have main : ∃ ε : HField, (ε = 1 ∨ ε = -1) ∧
      signal hP l i * algebraMap Lambda HField S.properDet
        = ε * algebraMap Lambda HField (cellSchur C) := by
    cases l
    · have hx : SkewExistenceAyb.boundaryX C = insert i (boundaryX P \ {span P}) := by
        rw [hr.boundaryX hc hic, ite_eq_left rfl, hX]
      have hy : SkewExistenceAyb.boundaryY C = boundaryY P := by
        rw [hr.boundaryY hc, hY, Finset.filter_true_of_mem fun k _ => by simp]
      have hi : i ∉ boundaryX P := by
        intro hm
        have hm' : i ∈ boundaryX P \ {span P} :=
          Finset.mem_sdiff.mpr ⟨hm, by rw [Finset.mem_singleton]; omega⟩
        rw [hX] at hm'
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hm').1).2
        simp only [SkewRestorationClock.Words.support] at hbit
        omega
      exact vA_mul_properDet hP hC S hi hx hy
    · have hx : SkewExistenceAyb.boundaryX C = boundaryX P \ {span P} := by
        rw [hr.boundaryX hc hic, ite_eq_right (by simp), hX]
      have hy : SkewExistenceAyb.boundaryY C = boundaryY P \ {i} := by
        rw [hr.boundaryY hc, hY, Finset.sdiff_singleton_eq_erase, ← Finset.filter_ne']
        exact Finset.filter_congr fun k _ => by simp
      have hi : i ∈ boundaryY P := by
        rw [hY]
        exact Finset.mem_filter.mpr ⟨hsupp.resolve_right (by simp), hic⟩
      exact uA_mul_properDet hP hC S hi hi0 hx hy
  obtain ⟨ε, hε, h⟩ := main
  exact ⟨S.properDet, ε, S.properDet_ne_zero, hK, hε, by rw [← hsig l i hic]; exact h⟩

/-! ### Irreducibility -/

/-- A polynomial in the letters below `L` which the Schur function of a connected diagram of span
`L` divides is zero. -/
theorem eq_zero_of_cellSchur_dvd {C : Diagram} (hC : IsConnectedSkew C) {L : ℕ}
    (hL : span C = L) {q : Lambda} (hq : q ∈ supported ℚ (lettersBelow L))
    (h : cellSchur C ∣ q) : q = 0 := by
  by_contra hq0
  obtain ⟨S⟩ := nonempty_seats hC
  obtain ⟨r, hr⟩ := h
  have h0 : cellSchur C ≠ 0 := Plan.cellSchur_ne_zero_of_connected hC
  have hr0 : r ≠ 0 := fun e => hq0 (by rw [hr, e, mul_zero])
  have hd := degreeOf_eq_zero_of_mem_supported (L := lastLetter hC) hL hq
  rw [hr, degreeOf_mul_eq h0 hr0] at hd
  refine S.pderiv_cellSchur_ne_zero hC (pderiv_eq_zero_of_notMem_vars fun hm => ?_)
  have h1 : degreeOf (lastLetter hC) (cellSchur C) = 0 := by omega
  rw [degreeOf_def, Multiset.count_eq_zero] at h1
  rw [vars_def, Multiset.mem_toFinset] at hm
  exact h1 hm

/-- A connected Schur function dividing another is equal to it. -/
theorem cellSchur_eq_of_dvd {C D : Diagram} (hC : IsConnectedSkew C) (hD : IsConnectedSkew D)
    (h : cellSchur C ∣ cellSchur D) : cellSchur C = cellSchur D := by
  have irr : ∀ {E : Diagram}, IsConnectedSkew E → Irreducible (cellSchur E) := by
    intro E hE
    rw [cellSchur_of_isConnectedSkew hE]
    exact barekatIrreducibility _ _
  obtain ⟨u, hu⟩ := (irr hC).associated_of_dvd (irr hD) h
  obtain ⟨a, ha, e⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  rw [e, mul_comm] at hu
  obtain ⟨S⟩ := nonempty_seats hC
  obtain ⟨T⟩ := nonempty_seats hD
  have cS : (cellSchur C).coeff (sortedExp S.x S.y) = 1 := S.coeff_sorted
  have cT : (cellSchur D).coeff (sortedExp T.x T.y) = 1 := T.coeff_sorted
  have a0 : a ≠ 0 := ha.ne_zero
  have h1 : (cellSchur D).coeff (sortedExp S.x S.y) = a := by
    rw [← hu, coeff_C_mul, cS, mul_one]
  have h2 : (cellSchur C).coeff (sortedExp T.x T.y) ≠ 0 := by
    intro h0
    rw [← hu, coeff_C_mul, h0, mul_zero] at cT
    exact zero_ne_one cT
  have m1 := sqWeight_min_jtDet T.x_mono T.y_mono T.sorted_le
    (d := sortedExp S.x S.y) (by rw [← T.schur_eq, h1]; exact a0)
  have m2 := sqWeight_min_jtDet S.x_mono S.y_mono S.sorted_le
    (d := sortedExp T.x T.y) (by rw [← S.schur_eq]; exact h2)
  have ed : sortedExp S.x S.y = sortedExp T.x T.y := m1.2 (le_antisymm m2.1 m1.1)
  have : a = 1 := by rw [← h1, ed, cT]
  rw [← hu, this, map_one, one_mul]

end SkewExistenceAyb.Induction
