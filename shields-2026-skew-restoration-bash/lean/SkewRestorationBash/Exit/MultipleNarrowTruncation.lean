/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.MultipleCapPositions
import SkewRestorationBash.GridAll
import SkewRestorationBash.Exit.MultipleWordSolution
import SkewRestorationBash.Exit.MultipleWindowPositions

/-!
# The truncation data of `Rational.grid_unknowns_general_der₀`

`Rational.grid_unknowns_general_der₀` takes a profile on `Fin (D + 1)` with its truncation at `d + 1 = M p`:
a flag system on `Fin (d + 1)` with both inverse laws, containing the rows of the profile below the
cut, containing every column of the profile that lies in `[0, d]`, and with no column at `0`.  For
a profile with a square cut at `d + 1` all of that is the window of `residueWindowOfCuts` at start
`0`: its labels are the rows below the cut, the columns of those labels are below the cut too, and
its own inverse is the window's sub-inverse (`child_receipt`).
-/

namespace SkewRestorationBash

open SkewGluing SkewCornerDescent.Matrix

/-- **The truncation data of a window at start `0`.**  The window's labels are the rows below the
cut, its own inverse is the sub-inverse, and its columns are all columns of the profile in
`[0, d]`. -/
theorem window_truncation_data {X : CornerGluing.Diagram} {hX : CornerGluing.IsConnectedSkew X}
    {c : SelectedCoordinate X hX} {D d : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] {r s : J ↪ Fin (d + 1)}
    (W : ResidueChildWindow c (D + 1) (d + 1) I J r s) (h0 : W.start = 0)
    (hzero : (0 : Fin (D + 1)) ∉ Set.range W.cols) :
    (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)).submatrix r s * W.childInverse = 1 ∧
    W.childInverse * (Shields.toeplitzLower (residuePhysicalLetters c) (d + 1)).submatrix r s = 1 ∧
    (∀ j, ∃ i, (W.rows i).val = (r j).val) ∧
    (∀ i, (W.cols i).val ≤ d → ∃ j, (s j).val = (W.cols i).val) ∧
    (0 : Fin (d + 1)) ∉ Set.range s := by
  obtain ⟨hA1, hA2, -⟩ := W.child_receipt
  refine ⟨hA1, hA2, ?_, ?_, ?_⟩
  · intro j
    refine ⟨W.index j, ?_⟩
    have := congrArg Fin.val (W.row_at j)
    change W.start + (r j).val = (W.rows (W.index j)).val at this
    omega
  · intro i hi
    have hc1 : (W.rows i).val < W.start + (d + 1) ↔ (W.cols i).val < W.start + (d + 1) := W.last_cut i
    have hin : W.start ≤ (W.rows i).val ∧ (W.rows i).val < W.start + (d + 1) := by
      constructor
      · omega
      · exact hc1.mpr (by omega)
    obtain ⟨j, rfl⟩ := (W.index_range i).mp hin
    refine ⟨j, ?_⟩
    have := congrArg Fin.val (W.col_at j)
    change W.start + (s j).val = (W.cols (W.index j)).val at this
    omega
  · rintro ⟨j, hj⟩
    apply hzero
    refine ⟨W.index j, ?_⟩
    apply Fin.ext
    have := congrArg Fin.val (W.col_at j)
    change W.start + (s j).val = (W.cols (W.index j)).val at this
    have hj' : (s j).val = 0 := by simpa using congrArg Fin.val hj
    simp only [Fin.val_zero]
    omega

/-- **Retained positions of a profile whose words are periodic.**  The grid-or-residue support of the
retained columns below `M p`, and the recurrence of the initial rows, as statements about the
positions of the profile (not about an embedding). -/
theorem retained_positions_of_periodic_words {n p M : ℕ} (hp : 0 < p) (P : CornerGluing.Profile n)
    (HX HY : Set ℤ)
    (hslotX : ∀ r : ℕ, (r : ℤ) ∈ HX → r < p → Xw P.cells (r : ℤ) = 0)
    (hslotY : ∀ r : ℕ, (r : ℤ) ∈ HY → r < p → Yw P.cells (r : ℤ) = 1)
    (hperX : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HX →
      Xw P.cells (k : ℤ) = Xw P.cells ((k % p : ℕ) : ℤ))
    (hperY : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HY →
      Yw P.cells (k : ℤ) = Yw P.cells ((k % p : ℕ) : ℤ))
    (hMs : M * p < CornerGluing.span P.cells) :
    (∀ k : ℕ, (k : ℤ) ∈ Set.range (fun i : Fin n => P.zeta i.castSucc) → k < M * p →
      k % p = 0 ∨ k % p ∈ ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw P.cells (i : ℤ) = 1)) ∧
    (∀ j, j < M → ∀ i ∈ ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Xw P.cells (i : ℤ) = 1),
      ((j * p + i : ℕ) : ℤ) ∈ Set.range (fun x : Fin n => P.xi x.succ)) := by
  have hbd (i : Fin n) :
      (0 < P.zeta i.castSucc ∧ P.zeta i.castSucc < (CornerGluing.span P.cells : ℤ)) := by
    have htop : (CornerGluing.span P.cells : ℤ) = P.xi 0 := by
      rw [P.span_cells_eq_topVar, CornerGluing.Profile.topVar_coe]
    have hx := P.xi_strictAnti (Fin.succ_pos i)
    rw [← htop] at hx
    have hy := P.zeta_strictAnti (Fin.castSucc_lt_last i)
    rw [P.zeta_last] at hy
    exact ⟨hy, (P.zeta_le_xi_succ i).trans_lt hx⟩
  constructor
  · intro k hk hkM
    obtain ⟨i, hi⟩ := hk
    change P.zeta i.castSucc = (k : ℤ) at hi
    have hb := hbd i
    rw [hi] at hb
    have hflag := (original_profile_proper_flag_words P (k := (k : ℤ)) hb.1 hb.2).2.mp ⟨i, hi⟩
    by_cases h0 : k % p = 0
    · exact Or.inl h0
    · right
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hp),
        Nat.pos_of_ne_zero h0, ?_⟩
      by_cases hs : ((k % p : ℕ) : ℤ) ∈ HY
      · exact hslotY _ hs (Nat.mod_lt _ hp)
      · have hk0 : 0 < k := by have : (0 : ℤ) < k := hb.1; exact_mod_cast this
        rw [← hperY k hk0 hkM (Nat.pos_of_ne_zero h0) hs]
        exact hflag
  · intro j hj i hi
    obtain ⟨hi1, hi2, hiX⟩ := (by simpa [Finset.mem_filter, Finset.mem_range] using hi :
      i < p ∧ 1 ≤ i ∧ Xw P.cells (i : ℤ) = 1)
    have hjM : j * p + i < M * p := by nlinarith
    have hk0 : (0 : ℤ) < ((j * p + i : ℕ) : ℤ) := by
      have : 0 < j * p + i := by omega
      exact_mod_cast this
    have hk1 : ((j * p + i : ℕ) : ℤ) < (CornerGluing.span P.cells : ℤ) := by
      exact_mod_cast lt_trans hjM hMs
    have hmod : (j * p + i) % p = i := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi1]
    have hnot : ((i : ℕ) : ℤ) ∉ HX := fun h => by
      have := hslotX i h hi1; omega
    have hX : Xw P.cells (((j * p + i : ℕ)) : ℤ) = 1 := by
      have := hperX (j * p + i) (by omega) hjM (by rw [hmod]; omega) (by rw [hmod]; exact hnot)
      rw [this, hmod]; exact hiX
    exact (original_profile_proper_flag_words P hk0 hk1).1.mpr hX

/-- **`hI`, `hC`, `hcol`, `hrow` of the narrow probe for a window at start `0`.** -/
theorem narrow_flags_of_periodic_words {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} {c : SelectedCoordinate X hX} {n d p M : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] {r s : J ↪ Fin (d + 1)}
    (hp : 0 < p) (hdM : d + 1 = M * p) (Qc : CornerGluing.Profile n)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n) J r s) (h0 : W.start = 0)
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (HX HY : Set ℤ)
    (hslotX : ∀ r : ℕ, (r : ℤ) ∈ HX → r < p → Xw Qc.cells (r : ℤ) = 0)
    (hslotY : ∀ r : ℕ, (r : ℤ) ∈ HY → r < p → Yw Qc.cells (r : ℤ) = 1)
    (hperX : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HX →
      Xw Qc.cells (k : ℤ) = Xw Qc.cells ((k % p : ℕ) : ℤ))
    (hperY : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HY →
      Yw Qc.cells (k : ℤ) = Yw Qc.cells ((k % p : ℕ) : ℤ))
    (hMs : M * p < CornerGluing.span Qc.cells) :
    (∀ i ∈ ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Xw Qc.cells (i : ℤ) = 1), i < p) ∧
    (∀ c' ∈ ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw Qc.cells (i : ℤ) = 1),
      1 ≤ c' ∧ c' < p) ∧
    (∀ k : Fin (d + 1), k ∈ Set.range s → k.val < M * p → k.val % p = 0 ∨ k.val % p ∈
      ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw Qc.cells (i : ℤ) = 1)) ∧
    (∀ j, j < M → ∀ i ∈ ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Xw Qc.cells (i : ℤ) = 1),
      ∃ rr, (r rr).val = j * p + i) := by
  obtain ⟨hc, hr⟩ := retained_positions_of_periodic_words hp Qc HX HY hslotX hslotY hperX hperY hMs
  refine ⟨fun i hi => Finset.mem_range.mp (Finset.mem_filter.mp hi).1,
    fun c' hc' => ⟨(Finset.mem_filter.mp hc').2.1, Finset.mem_range.mp (Finset.mem_filter.mp hc').1⟩,
    ?_, ?_⟩
  · intro k hk hkM
    have h1 := (window_col_positions Qc W hWc k).mp hk
    rw [h0, zero_add] at h1
    exact hc k.val h1 hkM
  · intro j hj i hi
    have hip : i < p := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hlt : j * p + i < d + 1 := by rw [hdM]; nlinarith
    have h1 := hr j hj i hi
    have := (window_row_positions Qc W hWr ⟨j * p + i, hlt⟩).mpr (by
      rw [h0, zero_add]; exact h1)
    obtain ⟨rr, hrr⟩ := this
    exact ⟨rr, by simpa using congrArg Fin.val hrr⟩

/-- **The same flag data for prescribed residue sets.**  If the residue sets `I₀`, `C₀` (for
instance the native `probeRowResidues` and `probeColResidues`, the latter including the column
slots) agree with the flags of the profile's first period, the conclusions hold for them. -/
theorem narrow_flags_of_residue_sets {X : CornerGluing.Diagram}
    {hX : CornerGluing.IsConnectedSkew X} {c : SelectedCoordinate X hX} {n d p M : ℕ}
    {J : Type*} [Fintype J] [DecidableEq J] {r s : J ↪ Fin (d + 1)}
    (hp : 0 < p) (hdM : d + 1 = M * p) (Qc : CornerGluing.Profile n)
    (W : ResidueChildWindow c ((Qc.topVar : ℕ) + 1) (d + 1) (Fin n) J r s) (h0 : W.start = 0)
    (hWr : W.rows = (Fin.succEmb n).trans (residueProbeRows Qc))
    (hWc : W.cols = Fin.castSuccEmb.trans (residueProbeCols Qc))
    (HX HY : Set ℤ)
    (hslotX : ∀ r : ℕ, (r : ℤ) ∈ HX → r < p → Xw Qc.cells (r : ℤ) = 0)
    (hslotY : ∀ r : ℕ, (r : ℤ) ∈ HY → r < p → Yw Qc.cells (r : ℤ) = 1)
    (hperX : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HX →
      Xw Qc.cells (k : ℤ) = Xw Qc.cells ((k % p : ℕ) : ℤ))
    (hperY : ∀ k : ℕ, 0 < k → k < M * p → 0 < k % p → ((k % p : ℕ) : ℤ) ∉ HY →
      Yw Qc.cells (k : ℤ) = Yw Qc.cells ((k % p : ℕ) : ℤ))
    (hMs : M * p < CornerGluing.span Qc.cells) (I₀ C₀ : Finset ℕ)
    (hI₀ : ∀ i, 1 ≤ i → i < p → (i ∈ I₀ ↔ Xw Qc.cells (i : ℤ) = 1))
    (hC₀ : ∀ i, 1 ≤ i → i < p → (i ∈ C₀ ↔ Yw Qc.cells (i : ℤ) = 1))
    (hI₀p : ∀ i ∈ I₀, 1 ≤ i ∧ i < p) (hC₀p : ∀ i ∈ C₀, 1 ≤ i ∧ i < p) :
    (∀ k : Fin (d + 1), k ∈ Set.range s → k.val < M * p → k.val % p = 0 ∨ k.val % p ∈ C₀) ∧
    (∀ j, j < M → ∀ i ∈ I₀, ∃ rr, (r rr).val = j * p + i) := by
  obtain ⟨-, -, h3, h4⟩ := narrow_flags_of_periodic_words hp hdM Qc W h0 hWr hWc HX HY hslotX
    hslotY hperX hperY hMs
  have eI : ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Xw Qc.cells (i : ℤ) = 1) = I₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h1, h2⟩; exact (hI₀ i h1 hi).mpr h2
    · intro hi; have := hI₀p i hi
      exact ⟨this.2, this.1, (hI₀ i this.1 this.2).mp hi⟩
  have eC : ((Finset.range p).filter fun i : ℕ => 1 ≤ i ∧ Yw Qc.cells (i : ℤ) = 1) = C₀ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h1, h2⟩; exact (hC₀ i h1 hi).mpr h2
    · intro hi; have := hC₀p i hi
      exact ⟨this.2, this.1, (hC₀ i this.1 this.2).mp hi⟩
  rw [eC] at h3
  rw [eI] at h4
  exact ⟨h3, h4⟩

end SkewRestorationBash
