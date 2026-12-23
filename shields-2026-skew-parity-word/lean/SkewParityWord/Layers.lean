/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewParityWord.Intervals
import SkewParityWord.Layers.Disp
import SkewParityWord.Layers.Rows

/-!
# Run sizes and maximizing deletions: the layers

Formalizes `shields-2026-skew-parity-word.tex`, «Run sizes and maximizing deletions»
(`sec:batches`), the opening paragraph (the greedy layers) and `prop:rank-cut` with
`eq:rank-cut`.

The layers are `A_j = {i : d_i ≥ j}`, `FlagPair.layerStarts`; the word of the full layers of
lengths `1, …, k` is `FlagPair.gamma`; the shortened target is `FlagPair.cutTarget`; and `σ_k`
is `sigmaWord`.

Sorry-free.
-/

namespace SkewParityWord

open Finset

variable {N r : ℕ}

namespace FlagPair

/-- The layer `A_j = {i : d_i ≥ j}`: the starts of the intervals of length `j`. -/
noncomputable def layerStarts (F : FlagPair N r) (j : ℕ) : Finset ℕ :=
  (range (N + 1)).filter fun i ↦ j ≤ F.disp i

/-- The word `γ_k` of the full layers of lengths `1, …, k`: layer `a` contributes `|A_a|` letters,
`O` for odd `a` and `E` for even `a`. -/
noncomputable def gamma (F : FlagPair N r) (k : ℕ) : List Letter :=
  (List.range k).flatMap fun a ↦
    List.replicate (F.layerStarts (a + 1)).card (if a % 2 = 0 then Letter.O else Letter.E)

/-- The target `B^{(k)}` of the shortened frame `[0, N - k]`: the particles `2 i + e_i` for
`0 ≤ i ≤ N - k`, with `e_i = (d_i - k)_+` (truncated subtraction on `ℕ`). -/
noncomputable def cutTarget (F : FlagPair N r) (k : ℕ) : Finset ℕ :=
  (range (N - k + 1)).image fun i ↦ 2 * i + (F.disp i - k)

theorem ideal_eq_idealOfDisp {N r : ℕ} (F : FlagPair N r) :
    F.ideal = idealOfDisp N F.disp := rfl

theorem ideal_isIvlIdeal (F : FlagPair N r) : IsIvlIdeal F.ideal :=
  ⟨F.ideal_isLowerIdeal, fun _ ha ↦ (mem_idealOfDisp.1 ha).2.1⟩

theorem card_layerOf_ideal (F : FlagPair N r) {j : ℕ} (hj : 0 < j) :
    (layerOf F.ideal j).card = (F.layerStarts j).card := by
  apply Finset.card_nbij' (fun a ↦ a.1) (fun i ↦ (i, j))
  · intro a ha
    rw [Finset.mem_coe, mem_layerOf, mem_ideal] at ha
    simp only [Finset.mem_coe, layerStarts, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro i hi
    simp only [Finset.mem_coe, layerStarts, Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_coe, mem_layerOf, mem_ideal]
    exact ⟨⟨show i ≤ N by omega, show 1 ≤ j by omega, show j ≤ F.disp i from hi.2⟩, rfl⟩
  · intro a ha
    rw [Finset.mem_coe, mem_layerOf] at ha
    exact Prod.ext rfl ha.2.symm
  · intro i _
    rfl

theorem gamma_eq_layerWord (F : FlagPair N r) (k : ℕ) : F.gamma k = layerWord F.ideal k := by
  unfold gamma layerWord
  apply List.flatMap_congr
  intro a _
  rw [card_layerOf_ideal F (by omega)]

theorem prod_factorial_layers (F : FlagPair N r) (k : ℕ) :
    ∏ a ∈ range k, (layerOf F.ideal (a + 1)).card.factorial =
      ∏ a ∈ range k, (F.layerStarts (a + 1)).card.factorial :=
  Finset.prod_congr rfl fun a _ ↦ by rw [card_layerOf_ideal F (by omega)]

/-- The `k`-shift of the ideal is the ideal of the displacements `e_i = (d_i - k)_+` on
`[0, N - k]`. -/
theorem shiftN_ideal (F : FlagPair N r) (k : ℕ) :
    shiftN k F.ideal = idealOfDisp (N - k) fun i ↦ F.disp i - k := by
  ext a
  rw [mem_shiftN, mem_ideal, mem_idealOfDisp]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have hb := F.disp_le h1
    refine ⟨by omega, h0, by omega⟩
  · rintro ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    exact ⟨h2, by omega, by omega, by omega⟩

/-- The displacements `e_i = (d_i - k)_+` satisfy the hypotheses of the flag-pair construction. -/
theorem cut_conditions (F : FlagPair N r) {k : ℕ} (hk : k ≤ N) :
    (∀ i < N - k, F.disp i - k ≤ F.disp (i + 1) - k + 1) ∧ F.disp (N - k) - k ≤ 1 := by
  constructor
  · intro i hi
    have := F.disp_le_succ (show i < N by omega)
    omega
  · have := F.disp_le (show N - k ≤ N by omega)
    omega

end FlagPair

/-- The `k`-shift of the ideal of a flag pair is an ideal of the shortened frame `[0, N - k]`. -/
theorem FlagPair.frameIdeal_shiftN (F : FlagPair N r) (k : ℕ) :
    FrameIdeal (N - k) (shiftN k F.ideal) := by
  refine ⟨(F.ideal_isIvlIdeal.shiftN k).1, fun a ha ↦ ?_⟩
  rw [mem_shiftN, FlagPair.mem_ideal] at ha
  obtain ⟨h0, h1, h2, h3⟩ := ha
  dsimp only at h1 h2 h3
  have := F.disp_le h1
  refine ⟨h0, ?_⟩
  omega

theorem FlagPair.stateOfIdeal_shiftN (F : FlagPair N r) (k : ℕ) :
    stateOfIdeal (N - k) (shiftN k F.ideal) = F.cutTarget k := by
  unfold stateOfIdeal FlagPair.cutTarget
  refine Finset.image_congr fun i hi ↦ ?_
  simp only [Finset.coe_range, Set.mem_Iio] at hi
  rw [F.shiftN_ideal k, card_filter_start_idealOfDisp (fun i ↦ F.disp i - k) (by omega)]

/-- `prop:rank-cut`, first sentence: the shortened target `B^{(k)}` is a weak state.  The paper
takes `0 ≤ k ≤ N`; the statement holds for every `k`.

**Differs from the paper's route.**  The paper reads weakness off the displacements `e_i` directly;
here the shifted ideal is shown to be an ideal of the shortened frame, so the converse of the height
inequalities (`exists_flagPair_of_frameIdeal`) supplies the flag pair. -/
theorem FlagPair.cutTarget_weak (F : FlagPair N r) (k : ℕ) :
    ∃ (r' : ℕ) (G : FlagPair (N - k) r'), G.target = F.cutTarget k := by
  obtain ⟨r', G, hG, -⟩ := exists_flagPair_of_frameIdeal (F.frameIdeal_shiftN k)
  exact ⟨r', G, by rw [hG, F.stateOfIdeal_shiftN]⟩

/-- `prop:rank-cut`, `eq:rank-cut`: for every word `w`,
`C_B(γ_k w) = (∏_{a=1}^k |A_a|!) C_{B^{(k)}}(σ_k w)`.  The paper takes `0 ≤ k ≤ N`; the identity
holds for every `k`. -/
theorem FlagPair.rank_cut (F : FlagPair N r) (k : ℕ) (w : List Letter) :
    F.C (F.gamma k ++ w) =
      (∏ a ∈ range k, (F.layerStarts (a + 1)).card.factorial) *
        histCount (sigmaWord k w) (ground (N - k)) (F.cutTarget k) := by
  obtain ⟨r', G, hG, hGi⟩ := exists_flagPair_of_frameIdeal (F.frameIdeal_shiftN k)
  rw [F.stateOfIdeal_shiftN] at hG
  have h1 : F.C (F.gamma k ++ w) =
      ((linExts F.ideal).filter fun L ↦ parityWord L = layerWord F.ideal k ++ w).card := by
    rw [F.C_eq_card_linExts, F.gamma_eq_layerWord]
  have h2 : histCount (sigmaWord k w) (ground (N - k)) (F.cutTarget k) = G.C (sigmaWord k w) := by
    rw [FlagPair.C, hG]
  rw [h1, card_filter_linExts_layerWord F.ideal_isIvlIdeal k w, prod_factorial_layers, h2,
    G.C_eq_card_linExts, hGi]

/-! ## The greedy blocks -/

/-- A word `u` is an **admissible prefix** of `F` when it begins the word of some complete
history, that is, `C_B(u w) ≠ 0` for some `w`. -/
def FlagPair.IsPrefix (F : FlagPair N r) (u : List Letter) : Prop := ∃ w, F.C (u ++ w) ≠ 0

theorem FlagPair.C_ne_zero_iff (F : FlagPair N r) (w : List Letter) :
    F.C w ≠ 0 ↔ ∃ L ∈ linExts F.ideal, parityWord L = w := by
  classical
  rw [F.C_eq_card_linExts, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨L, hL⟩
    rw [Finset.mem_filter] at hL
    exact ⟨L, hL⟩
  · rintro ⟨L, hL⟩
    exact ⟨L, Finset.mem_filter.2 hL⟩

theorem FlagPair.gamma_succ (F : FlagPair N r) (k : ℕ) :
    F.gamma (k + 1) =
      F.gamma k ++ List.replicate (F.layerStarts (k + 1)).card (layerColor (k + 1)) := by
  rw [F.gamma_eq_layerWord, F.gamma_eq_layerWord, layerWord_succ_right,
    F.card_layerOf_ideal (by omega)]

/-- The greedy block after the full layers `1, …, k`: the layer of length `k + 1` is one block of
`|A_{k+1}|` letters of its color that begins a word of some complete history, and no longer run
of that color does.  Every admissible prefix extends to a full history by definition of
`IsPrefix`. -/
theorem FlagPair.greedy_block (F : FlagPair N r) (k : ℕ) :
    F.IsPrefix (F.gamma (k + 1)) ∧
      ∀ m, F.IsPrefix (F.gamma k ++ List.replicate m (layerColor (k + 1))) →
        m ≤ (F.layerStarts (k + 1)).card := by
  constructor
  · obtain ⟨w, L, hL, hw⟩ := exists_prefix_layerWord F.ideal_isIvlIdeal (k + 1)
    refine ⟨w, (F.C_ne_zero_iff _).2 ⟨L, hL, ?_⟩⟩
    rw [F.gamma_eq_layerWord, hw]
  · rintro m ⟨w, hw⟩
    obtain ⟨L, hL, hLw⟩ := (F.C_ne_zero_iff _).1 hw
    rw [F.gamma_eq_layerWord, List.append_assoc] at hLw
    have := le_card_layer_of_prefix F.ideal_isIvlIdeal k m w hL hLw
    rwa [F.card_layerOf_ideal (by omega)] at this


/-! ## The shortened state: displacements, row count and area -/

/-- A weak flag pair whose target is `{2 i + e_i}` has displacements `e_i`. -/
theorem FlagPair.disp_eq_of_target {e : ℕ → ℕ} (he : ∀ i < N, e i ≤ e (i + 1) + 1)
    (G : FlagPair N r) (h : G.target = (range (N + 1)).image fun i ↦ 2 * i + e i)
    (i : ℕ) (hi : i ≤ N) : G.disp i = e i := by
  have hc : Cfg N fun i ↦ 2 * i + e i := fun i hi ↦ by
    have := he i hi
    change 2 * i + e i < 2 * (i + 1) + e (i + 1)
    omega
  have h2 : st N (fun i ↦ 2 * i + G.disp i) = st N fun i ↦ 2 * i + e i := by
    unfold st
    rw [← G.target_eq_image_disp, h]
  have := (st_eq_iff G.cfg_disp hc).1 h2 i hi
  omega

theorem FlagPair.disp_cut (F : FlagPair N r) {k : ℕ} (hk : k ≤ N) {r₁ : ℕ}
    (G : FlagPair (N - k) r₁) (hG : G.target = F.cutTarget k) (i : ℕ) (hi : i ≤ N - k) :
    G.disp i = F.disp i - k :=
  FlagPair.disp_eq_of_target (e := fun i ↦ F.disp i - k) (F.cut_conditions hk).1 G hG i hi

/-- `prop:rank-cut`, the area of the state at the cut: `∑ ⌊e_i / 2⌋`, the number of even-length
intervals. -/
theorem FlagPair.cut_area (F : FlagPair N r) {k : ℕ} (hk : k ≤ N) {r₁ : ℕ}
    (G : FlagPair (N - k) r₁) (hG : G.target = F.cutTarget k) :
    G.area = ∑ i ∈ range (N - k + 1), (F.disp i - k) / 2 := by
  rw [G.area_eq]
  exact Finset.sum_congr rfl fun i hi ↦
    by rw [F.disp_cut hk G hG i (by simp only [Finset.mem_range] at hi; omega)]

/-- At `k = N` the shortened frame is `[0, 0]` and the state has area zero.

**No consumer here:** states the area-zero case `k = N` of the last sentence of `prop:rank-cut`;
nothing builds on it. -/
theorem FlagPair.cut_area_last (F : FlagPair N r) {r₁ : ℕ}
    (G : FlagPair (N - N) r₁) (hG : G.target = F.cutTarget N) : G.area = 0 := by
  rw [F.cut_area le_rfl G hG]
  simp only [Nat.sub_self, zero_add, Finset.range_one, Finset.sum_singleton]
  have := F.disp_le (i := 0) (Nat.zero_le _)
  omega

/-- `prop:rank-cut`, last sentence: passing from `k` to `k + 1` strictly decreases the occupied
area whenever the state at `k < N` has positive area. -/
theorem FlagPair.cut_area_lt (F : FlagPair N r) {k : ℕ} (hk : k < N) {r₁ r₂ : ℕ}
    (G : FlagPair (N - k) r₁) (G' : FlagPair (N - (k + 1)) r₂)
    (hG : G.target = F.cutTarget k) (hG' : G'.target = F.cutTarget (k + 1))
    (hpos : 0 < G.area) : G'.area < G.area := by
  rw [F.cut_area hk.le G hG] at hpos ⊢
  rw [F.cut_area hk G' hG']
  obtain ⟨hcond1, hcond2⟩ := F.cut_conditions hk.le
  set M := N - (k + 1) with hM
  have hN : N - k = M + 1 := by omega
  have hsplit : ∑ i ∈ range (N - k + 1), (F.disp i - k) / 2 =
      ∑ i ∈ range (M + 1), (F.disp i - k) / 2 + (F.disp (M + 1) - k) / 2 := by
    rw [hN, Finset.sum_range_succ]
  have hlast : (F.disp (M + 1) - k) / 2 = 0 := by
    have := hcond2
    rw [hN] at this
    omega
  rw [hsplit, hlast, add_zero] at hpos ⊢
  -- termwise comparison
  have hle : ∀ i ∈ range (M + 1), (F.disp i - (k + 1)) / 2 ≤ (F.disp i - k) / 2 := by
    intro i _
    omega
  -- an index with `e_i = 2`
  obtain ⟨j, hj, hjpos⟩ : ∃ j ∈ range (M + 1), 0 < (F.disp j - k) / 2 := by
    by_contra hcon
    have : ∑ i ∈ range (M + 1), (F.disp i - k) / 2 = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        by_contra h
        exact hcon ⟨i, hi, Nat.pos_of_ne_zero h⟩
    omega
  have hne : ((range (M + 1)).filter fun i ↦ 2 ≤ F.disp i - k).Nonempty :=
    ⟨j, Finset.mem_filter.2 ⟨hj, by omega⟩⟩
  obtain ⟨i, hi, himax⟩ := Finset.exists_max_image _ id hne
  simp only [Finset.mem_filter, Finset.mem_range] at hi himax
  have hi2 : F.disp i - k = 2 := by
    have h2 := hcond1 i (by omega)
    have h3 : F.disp (i + 1) - k ≤ 1 := by
      by_cases h4 : i + 1 ≤ M
      · by_contra hcon
        have := himax (i + 1) ⟨by omega, by omega⟩
        simp only [id] at this
        omega
      · have : i + 1 = N - k := by omega
        rw [this]
        exact hcond2
    omega
  refine Finset.sum_lt_sum hle ⟨i, by simpa using hi.1, ?_⟩
  omega

end SkewParityWord
