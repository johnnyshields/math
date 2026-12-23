-- TODO-COPIED: skew-area-induction/lean/SkewPeriodComparison/FusedEndEdges.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-period-comparison/lean/SkewPeriodComparison/FusedEndEdges.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewPeriodComparison/FusedEndEdges.lean (dependency closure of the cell admission)
import SkewPeriodComparison.FusedWindowAssembly
import SkewPeriodComparison.AlmostBorder
import SkewGluing.AntitransposeMixed
import SkewGluing.Lines.Mates
import SkewGluing.OrdinaryFold.Antitranspose
import SkewRibbonPeriod.Aligned.RibbonImage.Composite
import SkewGluing.Aligned.CaseD.Empty

/-!
# End edges in strict fusion comparisons

The source splice count in `lem:end-spread` transfers to the candidate's boundary positions.
-/

namespace SkewPeriodComparison.FusedEndEdges

open Finset FusionWindows FusedAtomBridge FusedWindowTransfer FusedWindowAssembly

private abbrev letter (w : List ℕ) (i : ℕ) : ℕ := w.getD (i % w.length) 0
private abbrev total (w : List ℕ) : ℕ := ∑ i ∈ range w.length, w.getD i 0

/-- Number of horizontal end edges, counted by position. -/
def endFusions (b : ℕ) (F : Finset ℕ) : ℕ :=
  (if 1 ∈ F then 1 else 0) + if b - 1 ∈ F then 1 else 0

private def sourceStarts (A b : ℕ) (F : Finset ℕ) : Finset ℕ :=
  (range (A + 1)).filter fun x => (x ≠ 0 ∨ b - 1 ∉ F) ∧ (x ≠ A ∨ 1 ∉ F)

private theorem sourceStarts_card {A b : ℕ} (hA : 0 < A) (F : Finset ℕ) :
    (sourceStarts A b F).card = A + 1 - endFusions b F := by
  let l : Finset ℕ := if b - 1 ∈ F then {0} else ∅
  let r : Finset ℕ := if 1 ∈ F then {A} else ∅
  have hset : sourceStarts A b F = range (A + 1) \ (l ∪ r) := by
    ext x
    simp only [sourceStarts, mem_filter, mem_sdiff, mem_union]
    by_cases hl : b - 1 ∈ F <;> by_cases hr : 1 ∈ F <;> simp [l, r, hl, hr]
  have hdisj : Disjoint l r := by
    by_cases hl : b - 1 ∈ F <;> by_cases hr : 1 ∈ F <;>
      simp [l, r, hl, hr, hA.ne]
  have hsub : l ∪ r ⊆ range (A + 1) := by
    refine union_subset ?_ ?_
    · by_cases h : b - 1 ∈ F <;> simp [l, h]
    · by_cases h : 1 ∈ F <;> simp [r, h]
  rw [hset, card_sdiff_of_subset hsub, card_range, card_union_of_disjoint hdisj]
  by_cases hl : b - 1 ∈ F <;> by_cases hr : 1 ∈ F <;> simp [l, r, endFusions, hl, hr]

private theorem source_pos_bounds {A b : ℕ} (hA : 0 < A) (hb : 1 ≤ b)
    {F : Finset ℕ} (hF : F ⊆ Ioo 0 b) :
    (b - 1) * A + A = b * A ∧ F.card ≤ (b - 1) * A := by
  have h1 : (b - 1).succ = b := by omega
  have hf : F.card ≤ b - 1 := by simpa using card_le_card hF
  exact ⟨by rw [← Nat.succ_mul, h1], hf.trans (Nat.le_mul_of_pos_right _ hA)⟩

private theorem source_window_at {A b x : ℕ} {F : Finset ℕ}
    (hA : 0 < A) (hb : 1 ≤ b) (hF : F ⊆ Ioo 0 b) (hx : x ∈ sourceStarts A b F) :
    IsWindow A b F (b * A - F.card - A) x ((b - 1) * A + x) := by
  let Q := (b - 1) * A
  have hN : Q + A = b * A := (source_pos_bounds hA hb hF).1
  have hxf := mem_filter.mp hx
  have hxA : x ≤ A := Nat.lt_succ_iff.mp (mem_range.mp hxf.1)
  have hY : Q + x ≤ b * A := by omega
  have hlinks (k : ℕ) (hk : k ∈ F) : x < k * A ∧ k * A < Q + x := by
    have hk' := mem_Ioo.mp (hF hk)
    have h₁ : A ≤ k * A := Nat.le_mul_of_pos_left _ hk'.1
    have h₂ : k * A ≤ Q := Nat.mul_le_mul_right _ (by omega)
    refine ⟨?_, ?_⟩
    · by_contra h
      have hxe : x = A := by omega
      have hke : k = 1 := (mul_left_injective₀ hA.ne') (by
        change k * A = 1 * A
        rw [one_mul]
        omega)
      exact (hxf.2.2.resolve_left (not_not_intro hxe)) (hke ▸ hk)
    · by_contra h
      have hxe : x = 0 := by omega
      have hke : k = b - 1 := (mul_left_injective₀ hA.ne') (by change k * A = Q; omega)
      exact (hxf.2.1.resolve_left (not_not_intro hxe)) (hke ▸ hk)
  refine ⟨⟨by omega, fun k hk he => (hlinks k hk).1.ne' he⟩,
    ⟨hY, fun k hk he => (hlinks k hk).2.ne he⟩, by omega, ?_⟩
  have h₁ := atoms_le_of_junctions (F := F) (S := F) (c := b) subset_rfl hA
    (x := x) (y := Q + x) fun k hk => ⟨(hlinks k hk).1.le, (hlinks k hk).2⟩
  have h₂ := length_eq (F := F) (A := A) (c := b) (x := x) (y := Q + x)
  have h₃ := noncut_card_le (F := F) (A := A) (c := b) (x := x) hY
  have hQ : F.card ≤ Q := (source_pos_bounds hA hb hF).2
  change atomsIn A b F x (Q + x) = b * A - F.card - A
  omega

private theorem source_start_of_window {A b x y : ℕ} {F : Finset ℕ} (hA : 0 < A)
    (hb : 1 ≤ b) (hF : F ⊆ Ioo 0 b) (hw : IsWindow A b F (b * A - F.card - A) x y)
    (hxy : y = (b - 1) * A + x) : x ∈ sourceStarts A b F := by
  have hN := (source_pos_bounds hA hb hF).1
  have hy := hw.2.1.1
  refine mem_filter.mpr ⟨mem_range.mpr (by omega), ?_, ?_⟩
  · by_cases hx : x = 0
    · exact Or.inr fun hf => hw.2.1.2 _ hf (by omega)
    · exact Or.inl hx
  · by_cases hx : x = A
    · exact Or.inr fun hf => hw.1.2 1 hf (by rw [one_mul, hx])
    · exact Or.inl hx

private theorem source_max_and_starts (w : List ℕ) {b : ℕ} {F : Finset ℕ}
    (hA : 0 < w.length) (hb : 1 ≤ b) (hF : F ⊆ Ioo 0 b)
    (hpos : ∀ z, 0 < letter w z) (hstart : (sourceStarts w.length b F).Nonempty) :
    windowMax (fun i => w.getD i 0) w.length b F (b * w.length - F.card - w.length) =
        (b - 1) * total w ∧
      maximizingWindows w b F (b * w.length - F.card - w.length) =
        (sourceStarts w.length b F).image fun x => (x, (b - 1) * w.length + x) := by
  let A := w.length
  let e := fun i => w.getD i 0
  let Q := (b - 1) * A
  let j := b * A - F.card - A
  obtain ⟨hN, hQ⟩ := source_pos_bounds hA hb hF
  have hlen (x y : ℕ) (hw : IsWindow A b F j x y) : y ≤ x + Q := by
    have h₁ := window_length_le_add hw
    have h₂ := hw.2.2.1
    change Q + A = b * A at hN
    change F.card ≤ Q at hQ
    dsimp [j] at h₁
    omega
  have hspan (x : ℕ) : span e A x (x + Q) = (b - 1) * total w :=
    span_mul_period e hA x (b - 1)
  have hmax : windowMax e A b F j = (b - 1) * total w := by
    refine le_antisymm (windowMax_le e fun x y hw => ?_) ?_
    · rw [← hspan x]
      exact span_mono e le_rfl (hlen x y hw)
    · obtain ⟨x, hx⟩ := hstart
      rw [← hspan x, Nat.add_comm x Q]
      exact le_windowMax e (source_window_at hA hb hF hx)
  refine ⟨hmax, ?_⟩
  ext ⟨x, y⟩
  rw [mem_maximizingWindows, mem_image]
  constructor
  · rintro ⟨hw, hs⟩
    change IsWindow A b F j x y at hw
    change span e A x y = windowMax e A b F j at hs
    have he : y = Q + x := by
      by_contra hn
      have hy := hlen x y hw
      have hle : y + 1 ≤ x + Q := by omega
      have hstep := span_add (A := A) e hw.2.2.1 (Nat.le_succ y)
      have hbound : span e A x y.succ ≤ span e A x (x + Q) := span_mono e le_rfl hle
      rw [span_one, hs, hmax] at hstep
      rw [hspan] at hbound
      have hp : 0 < e (y % A) := hpos y
      omega
    exact ⟨x, source_start_of_window hA hb hF hw he, Prod.ext rfl he.symm⟩
  · rintro ⟨z, hz, h⟩
    have h₁ : z = x := congrArg Prod.fst h
    have h₂ : Q + z = y := congrArg Prod.snd h
    subst x y
    refine ⟨source_window_at hA hb hF hz, ?_⟩
    change span e A z (Q + z) = windowMax e A b F j
    rw [Nat.add_comm Q z, hspan, hmax]

private theorem source_omission (w : List ℕ) {b x : ℕ} {F : Finset ℕ}
    (hA : 0 < w.length) (hb : 1 ≤ b) (hF : F ⊆ Ioo 0 b)
    (hx : x ∈ sourceStarts w.length b F) :
    cutInventory w b F x ((b - 1) * w.length + x) + entryInventory w 0 w.length =
      cutInventory w b F 0 (b * w.length) := by
  let A := w.length
  let Q := (b - 1) * A
  let N := b * A
  let y := Q + x
  have hw := source_window_at hA hb hF hx
  have hxA : x ≤ A := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hx).1)
  have hN : Q + A = N := (source_pos_bounds hA hb hF).1
  have hyN : y ≤ N := hw.2.1.1
  have hl := cutInventory_no_fusion w b F (x := 0) (y := x) (fun z _ hz => by
    by_cases h : z = x
    · simpa only [h] using hw.1
    · exact isCut_low hF (by omega) (hz.trans hw.1.1))
  have hr := cutInventory_no_fusion w b F (x := y) (y := N) (fun z hz hzN => by
    by_cases h : z = y
    · simpa only [h] using hw.2.1
    · have hq : Q ≤ y := Nat.le_add_right _ _
      have hzq : Q < z := by omega
      have hcut : N < z + A := by rw [← hN]; exact Nat.add_lt_add_right hzq _
      exact isCut_high hF hcut hzN)
  have hshift : entryInventory w y N = entryInventory w x A := by
    change entryInventory w (Q + x) N = _
    rw [← hN, add_comm Q x, add_comm Q A]
    change (∑ z ∈ Ico (x + Q) (A + Q), Finsupp.single (letter w z).toPNat' 1) =
      ∑ z ∈ Ico x A, Finsupp.single (letter w z).toPNat' 1
    rw [← sum_Ico_add']
    exact sum_congr rfl fun z _ => by simp only [letter, Q, A, Nat.add_mul_mod_self_right]
  rw [cutInventory_add w b F (Nat.zero_le x) (hw.2.2.1.trans hyN),
    cutInventory_add w b F hw.2.2.1 hyN, hl, hr, hshift,
    entryInventory_add w (Nat.zero_le x) hxA]
  abel

/-- When at least one source end is unfused, the selected multiplicity is exactly the number
of splices omitting one copy's inventory. The full maximum has span `(b - 1) * total w`. -/
theorem source_selected_count {w : List ℕ} {b μ : ℕ} {F : Finset ℕ} {v : ℕ+ →₀ ℕ}
    (hA : 0 < w.length) (hb : 1 ≤ b) (hF : F ⊆ Ioo 0 b) (hpos : ∀ z, 0 < letter w z)
    (hend : 1 ∉ F ∨ b - 1 ∉ F)
    (hs : IsSelectedWindow w b F (b * w.length - F.card - w.length) v μ) :
    μ = w.length + 1 - endFusions b F ∧
      windowMax (fun i => w.getD i 0) w.length b F (b * w.length - F.card - w.length) =
        (b - 1) * total w := by
  have hstarts : (sourceStarts w.length b F).Nonempty := by
    rcases hend with h | h
    · exact ⟨w.length, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inl hA.ne', Or.inr h⟩⟩
    · exact ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), Or.inr h, Or.inl hA.ne⟩⟩
  obtain ⟨hmax, hset⟩ := source_max_and_starts w hA hb hF hpos hstarts
  have heq (p : ℕ × ℕ) (hp : p ∈ maximizingWindows w b F (b * w.length - F.card - w.length)) :
      virtualSpanCount w b F (b * w.length - F.card - w.length) p.1 + entryInventory w 0 w.length =
        cutInventory w b F 0 (b * w.length) := by
    have hw := (mem_maximizingWindows.mp hp).1
    rw [hset] at hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    rw [virtualSpanCount_eq_cutInventory hw]
    exact source_omission w hA hb hF hx
  obtain ⟨p₀, hp₀, hv⟩ := hs.1
  have huni p hp := (add_right_cancel ((heq p hp).trans (heq p₀ hp₀).symm)).trans hv
  refine ⟨?_, hmax⟩
  rw [hs.2.2, selectedWindowCount_eq_maxCount huni]
  change (maximizingWindows w b F _).card = _
  rw [hset, card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h), sourceStarts_card hA]

theorem content_add (w : List ℕ) {x y : ℕ} (h : x ≤ y) :
    virtualContent w y = virtualContent w x + span (fun i => w.getD i 0) w.length x y :=
  span_add _ (Nat.zero_le _) h

theorem content_block (w : List ℕ) (hA : 0 < w.length) (k i : ℕ) (hi : i ≤ w.length) :
    virtualContent w (k * w.length + i) =
      k * total w + AlmostBorder.prefixSum (fun z => w.getD z 0) i := by
  let e := fun z => w.getD z 0
  let B := w.length
  have hP : virtualContent w i = AlmostBorder.prefixSum e i := by
    unfold virtualContent span AlmostBorder.prefixSum
    rw [Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun z hz => ?_
    rw [Nat.mod_eq_of_lt ((mem_range.mp hz).trans_le hi)]
  have h1 : virtualContent w (k * B) = k * total w := by
    simpa only [virtualContent, Nat.zero_add] using span_mul_period e hA 0 k
  have h2 : span e B (k * B) (k * B + i) = virtualContent w i := by
    simpa only [virtualContent, Nat.zero_add, Nat.add_comm i (k * B)] using
      span_shift (A := B) e 0 i k
  rw [content_add w (x := k * B) (Nat.le_add_right _ _), h1, h2, hP]

theorem strictMono_content (w : List ℕ) (hpos : ∀ z, 0 < letter w z) :
    StrictMono (virtualContent w) := by
  apply strictMono_nat_of_lt_succ
  intro z
  have hs := content_add w (x := z) (Nat.le_succ z)
  rw [span_one] at hs
  have hp : 0 < w.getD (z % w.length) 0 := hpos z
  change virtualContent w z < virtualContent w z.succ
  omega

theorem cut_rank_le {B c z : ℕ} {H : Finset ℕ} (hB : 0 < B) (hH : H ⊆ Ioo 0 c)
    (hz : IsCut B c H z) : atomsIn B c H 0 z ≤ c * B - H.card := by
  have h := atomsIn_add (A := B) (c := c) (F := H) (Nat.zero_le z) hz.1
  rw [atomsIn_total hB hH] at h
  omega

noncomputable def boundaryAt (w : List ℕ) (c : ℕ) (H : Finset ℕ) (i : ℕ) : ℕ :=
  virtualContent w (indexCut w.length c H i)

theorem indexCut_top {B c : ℕ} {H : Finset ℕ} (hB : 0 < B) (hH : H ⊆ Ioo 0 c) :
    c * B - H.card < (virtualCuts B c H).length ∧ indexCut B c H (c * B - H.card) = c * B := by
  simpa only [atomsIn_total hB hH] using indexCut_rank (isCut_top hB hH)

theorem boundary_top {w : List ℕ} {c : ℕ} {H : Finset ℕ}
    (hB : 0 < w.length) (hH : H ⊆ Ioo 0 c) :
    boundaryAt w c H (c * w.length - H.card) = c * total w := by
  rw [boundaryAt, (indexCut_top hB hH).2, ← Nat.add_zero (c * w.length),
    content_block w hB c 0 (Nat.zero_le _)]
  simp [AlmostBorder.prefixSum]

theorem boundary_zero {w : List ℕ} {c : ℕ} {H : Finset ℕ}
    (hB : 0 < w.length) (hH : H ⊆ Ioo 0 c) : boundaryAt w c H 0 = 0 := by
  have hz := (indexCut_rank (isCut_zero hB hH)).2
  rw [show atomsIn w.length c H 0 0 = 0 by simp [atomsIn]] at hz
  rw [boundaryAt, hz]
  simp [virtualContent, span]

private theorem boundary_step {w : List ℕ} {c i : ℕ} {H : Finset ℕ}
    (hB : 0 < w.length) (hH : H ⊆ Ioo 0 c) (hpos : ∀ z, 0 < letter w z)
    (hi : i < c * w.length - H.card) : boundaryAt w c H i < boundaryAt w c H (i + 1) :=
  strictMono_content w hpos (indexCut_lt (Nat.lt_succ_self _)
    ((Nat.succ_le_of_lt hi).trans_lt (indexCut_top hB hH).1))

private theorem content_boundary_iff {w : List ℕ} {c x : ℕ} {H : Finset ℕ}
    (hB : 0 < w.length) (hH : H ⊆ Ioo 0 c) :
    (∃ i ≤ c * w.length - H.card, boundaryAt w c H i = x) ↔
      ∃ z, IsCut w.length c H z ∧ virtualContent w z = x := by
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨indexCut w.length c H i, indexCut_isCut (hi.trans_lt (indexCut_top hB hH).1), rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨atomsIn w.length c H 0 z, cut_rank_le hB hH hz, ?_⟩
    rw [boundaryAt, (indexCut_rank hz).2]

private theorem boundary_residue {w : List ℕ} {σ : ℕ} [NeZero σ] (hσ : total w = σ)
    (hB : 0 < w.length) (z : ℕ) :
    (virtualContent w z : ZMod σ) =
      (AlmostBorder.prefixSum (fun i => w.getD i 0) (z % w.length) : ZMod σ) := by
  nth_rw 1 [← Nat.div_add_mod' z w.length]
  rw [content_block _ hB _ _ (Nat.mod_lt _ hB).le, hσ]
  simp

private theorem boundary_mem_residues {w : List ℕ} {c σ : ℕ} [NeZero σ] {H : Finset ℕ}
    (hσ : total w = σ) (hB : 0 < w.length) (i : ℕ) :
    (boundaryAt w c H i : ZMod σ) ∈
      AlmostBorder.boundaryResidues (fun j => w.getD j 0) w.length σ := by
  let z := indexCut w.length c H i
  change (virtualContent w z : ZMod σ) ∈ _
  rw [boundary_residue hσ hB z, AlmostBorder.boundaryResidues]
  exact mem_image.mpr ⟨z % w.length, mem_range.mpr (Nat.mod_lt _ hB), rfl⟩

private theorem exists_content_of_nonzero_residue {w : List ℕ} {c σ x : ℕ} [NeZero σ]
    {H : Finset ℕ} (hB : 0 < w.length) (hH : H ⊆ Ioo 0 c) (hσ : total w = σ)
    (hpos : ∀ z, 0 < letter w z) (hx : x ≤ c * σ)
    (hS : (x : ZMod σ) ∈ AlmostBorder.boundaryResidues (fun j => w.getD j 0) w.length σ)
    (h0 : (x : ZMod σ) ≠ 0) : ∃ i ≤ c * w.length - H.card, boundaryAt w c H i = x := by
  let P := AlmostBorder.prefixSum (fun j => w.getD j 0)
  obtain ⟨i, hi, he⟩ := mem_image.mp hS
  have hiB : i < w.length := mem_range.mp hi
  have hP : P i < σ := by
    have hstep : ∀ k < w.length, P k < P (k + 1) := by
      intro k hk
      unfold P
      rw [AlmostBorder.prefixSum_succ]
      have hp := hpos k
      rw [letter, Nat.mod_eq_of_lt hk] at hp
      omega
    have he := AlmostBorder.lt_of_step_lt hstep hiB (le_refl w.length)
    change P i < total w at he
    rwa [hσ] at he
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact h0 (by simpa [AlmostBorder.prefixSum] using he.symm)
  have hxlt : x < c * σ := lt_of_le_of_ne hx fun he => h0 (by rw [he]; simp)
  have hrem : x % σ = P i := by
    have hv := congrArg ZMod.val he
    change ((P i : ℕ) : ZMod σ).val = (x : ZMod σ).val at hv
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hP] at hv
    exact hv.symm
  let k := x / σ
  have hk : k < c := Nat.div_lt_of_lt_mul (by simpa only [Nat.mul_comm] using hxlt)
  have ht := Nat.mul_le_mul_right w.length (Nat.succ_le_of_lt hk)
  rw [Nat.succ_mul] at ht
  apply (content_boundary_iff hB hH).mpr
  refine ⟨k * w.length + i, ⟨by omega, ?_⟩, ?_⟩
  · intro j _ hj
    have h := congrArg (fun z : ℕ => z % w.length) hj
    rw [Nat.mul_add_mod_of_lt hiB] at h
    exact hi0 (by simpa using h.symm)
  · rw [content_block _ hB _ _ hiB.le, hσ]
    change k * σ + P i = x
    rw [← hrem]
    exact Nat.div_add_mod' _ _

private noncomputable def goodSplices (w : List ℕ) (c : ℕ) (H : Finset ℕ) (R p : ℕ) :
    Finset ℕ := (range (R + 1)).filter fun i =>
      boundaryAt w c H i + (c * total w -
        boundaryAt w c H (c * w.length - H.card - R + i)) = p

private theorem maximizers_card_le_splices {w : List ℕ} {c R p : ℕ} {H : Finset ℕ}
    (hB : 0 < w.length) (hH : H ⊆ Ioo 0 c) (hp : p ≤ c * total w)
    (_hR : R ≤ c * w.length - H.card)
    (hM : windowMax (fun i => w.getD i 0) w.length c H (c * w.length - H.card - R) =
      c * total w - p) :
    (maximizingWindows w c H (c * w.length - H.card - R)).card ≤
      (goodSplices w c H R p).card := by
  let B := w.length
  let n := c * B - H.card
  let rank := fun x => atomsIn B c H 0 x
  have hranks (q : ℕ × ℕ) (hq : q ∈ maximizingWindows w c H (n - R)) :
      rank q.1 ≤ R ∧ rank q.2 = n - R + rank q.1 ∧
        IsCut B c H q.1 ∧ IsCut B c H q.2 := by
    have hw := (mem_maximizingWindows.mp hq).1
    have h := atomsIn_add (A := B) (c := c) (F := H) (Nat.zero_le q.1) hw.2.2.1
    have hj := hw.2.2.2
    have hz : rank q.2 ≤ n := cut_rank_le hB hH hw.2.1
    change rank q.2 = rank q.1 + atomsIn B c H q.1 q.2 at h
    change atomsIn B c H q.1 q.2 = n - R at hj
    exact ⟨by omega, by omega, hw.1, hw.2.1⟩
  refine card_le_card_of_injOn (fun q : ℕ × ℕ => rank q.1) ?_ ?_
  · intro q hq
    obtain ⟨hi, hrank, hx, hy⟩ := hranks q hq
    obtain ⟨hw, hs⟩ := mem_maximizingWindows.mp hq
    have hcontent := content_add w hw.2.2.1
    rw [hs, hM] at hcontent
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hi), ?_⟩
    change boundaryAt w c H (rank q.1) + (c * total w -
      boundaryAt w c H (n - R + rank q.1)) = p
    rw [← hrank]
    unfold boundaryAt
    rw [(indexCut_rank hx).2, (indexCut_rank hy).2]
    have hle : virtualContent w q.1 ≤ p := by
      have ht := content_add w hy.1
      have htop : virtualContent w (c * B) = c * total w := by
        rw [← Nat.add_zero (c * B), content_block _ hB _ _ (Nat.zero_le _)]
        simp [AlmostBorder.prefixSum]
      omega
    omega
  · intro q₁ h₁ q₂ h₂ he
    obtain ⟨-, e₁, hx₁, hy₁⟩ := hranks q₁ h₁
    obtain ⟨-, e₂, hx₂, hy₂⟩ := hranks q₂ h₂
    have he' : rank q₁.2 = rank q₂.2 :=
      e₁.trans ((congrArg (n - R + ·) he).trans e₂.symm)
    exact Prod.ext
      (((indexCut_rank hx₁).2.symm.trans (congrArg (indexCut B c H) he)).trans
        (indexCut_rank hx₂).2)
      (((indexCut_rank hy₁).2.symm.trans (congrArg (indexCut B c H) he')).trans
        (indexCut_rank hy₂).2)

private theorem selected_card_le {w : List ℕ} {c R : ℕ} {H : Finset ℕ}
    {v : ℕ+ →₀ ℕ} {μ : ℕ} (hs : IsSelectedWindow w c H R v μ) :
    μ ≤ (maximizingWindows w c H R).card := by
  rw [hs.2.2]
  unfold selectedWindowCount
  exact card_le_card (filter_subset _ _)

private theorem splice_shift {W : ℕ → ℕ} {n R T p : ℕ}
    (hstep : ∀ i < n, W i < W (i + 1)) (h0 : W 0 = 0) (hn : W n = T)
    (hR : R ≤ n) (hp : p ≤ T)
    (hall : ∀ i ≤ R, W i + (T - W (n - R + i)) = p) :
    W R = p ∧ W (n - R) = T - p ∧
      (∀ x ≤ p, (∃ i ≤ n, W i = x) ↔ ∃ i ≤ n, W i = x + (T - p)) := by
  have hle {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) : W i ≤ W j ↔ i ≤ j :=
    AlmostBorder.le_iff_of_step_lt hstep hi hj
  have hshift (i : ℕ) (hi : i ≤ R) : W (n - R + i) = W i + (T - p) := by
    have h := hall i hi
    have h' : W (n - R + i) ≤ T := by rw [← hn]; exact (hle (by omega) le_rfl).mpr (by omega)
    omega
  have hR' : W R = p := by
    have h := hall R le_rfl
    rwa [show n - R + R = n by omega, hn, Nat.sub_self, Nat.add_zero] at h
  have hstart : W (n - R) = T - p := by simpa only [Nat.add_zero, h0, Nat.zero_add] using hshift 0 (Nat.zero_le _)
  refine ⟨hR', hstart, ?_⟩
  intro x hx
  constructor
  · rintro ⟨i, hi, he⟩
    have hiR : i ≤ R := (hle hi hR).mp (by rw [he, hR']; exact hx)
    exact ⟨n - R + i, by omega, (hshift i hiR).trans (congrArg (· + (T - p)) he)⟩
  · rintro ⟨i, hi, he⟩
    have hii : n - R ≤ i := (hle (Nat.sub_le _ _) hi).mp (by rw [hstart, he]; omega)
    let j := i - (n - R)
    have hji : n - R + j = i := by dsimp [j]; omega
    have hj : j ≤ R := by omega
    have hj' := hshift j hj
    rw [hji, he] at hj'
    exact ⟨j, hj.trans hR, (Nat.add_right_cancel hj').symm⟩

private theorem all_splices_contradict_diameter {u : List ℕ} {a b A g : ℕ}
    {H : Finset ℕ} (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hB : 0 < u.length) (hg : 0 < g) (hH : H ⊆ Ioo 0 a) (hHne : H.Nonempty)
    (hσ : total u = b * g) (hpos : ∀ z, 0 < letter u z)
    (hR : A ≤ a * u.length - H.card) (hAB : b * A < a * u.length)
    (hdiam : a - (A + u.length) / u.length ≤ H.max' hHne - H.min' hHne)
    (hall : A + 1 ≤ (goodSplices u a H A (a * g)).card) : False := by
  let B := u.length
  let σ := b * g
  let p := a * g
  let n := a * B - H.card
  let T := a * σ
  let d := T - p
  let W := boundaryAt u a H
  have hb₀ : 0 < b := by omega
  have hσ₀ : 0 < σ := Nat.mul_pos hb₀ hg
  have : NeZero σ := ⟨hσ₀.ne'⟩
  have hp : p ≤ T := by
    dsimp [p, T, σ]
    rw [← Nat.mul_assoc, Nat.mul_comm a b, Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ hb₀
  have hWn : W n = T := (boundary_top hB hH).trans (congrArg (a * ·) hσ)
  have hfilter : goodSplices u a H A p = range (A + 1) := by
    apply eq_of_subset_of_card_le (filter_subset _ _)
    rw [card_range]
    exact hall
  have hg' (i : ℕ) (hi : i ≤ A) : W i + (T - W (n - A + i)) = p := by
    have hm : i ∈ goodSplices u a H A p := by rw [hfilter]; exact mem_range.mpr (by omega)
    have h := (mem_filter.mp hm).2
    simpa only [hσ] using h
  obtain ⟨hWA, hWs, htrans⟩ :=
    splice_shift (W := W) (n := n) (R := A) (T := T) (p := p)
      (fun i hi => boundary_step (i := i) hB hH hpos hi) (boundary_zero hB hH) hWn hR hp hg'
  let q := a / b
  let r := a % b
  let θ := r * g
  have hr₀ : 0 < r := by
    by_contra h
    have h' : a % b = 0 := by change ¬0 < a % b at h; omega
    have hbb := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mod_eq_zero h') hcop
    rw [Nat.coprime_self] at hbb
    omega
  have hrb : r < b := Nat.mod_lt a hb₀
  have hθ₀ : 0 < θ := Nat.mul_pos hr₀ hg
  have hθσ : θ < σ := Nat.mul_lt_mul_of_pos_right hrb hg
  have hphase : q * σ + θ = p := by
    have h := Nat.div_add_mod' a b
    change q * b + r = a at h
    calc
      _ = (q * b + r) * g := by dsimp [σ, θ]; ring
      _ = _ := by rw [h]
  have hq : q ≤ a := Nat.div_le_self _ _
  have hdθ : d + θ = (a - q) * σ := by
    have h := Nat.sub_mul a q σ
    change (a - q) * σ = T - q * σ at h
    rw [h]
    change T - p + θ = T - q * σ
    omega
  have hpCast : (p : ZMod σ) = θ := by
    rw [← hphase, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add]
  have hpNZ : (p : ZMod σ) ≠ 0 := by
    rw [hpCast]
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hθσ, ZMod.val_zero] at hv
    omega
  have hdNZ : (d : ZMod σ) ≠ 0 := by
    intro h
    apply hpNZ
    have hsum : ((d + p : ℕ) : ZMod σ) = 0 := by
      rw [show d + p = T by dsimp [d]; omega]
      simp [T]
    simpa only [Nat.cast_add, h, zero_add] using hsum
  have hS₁ : (d : ZMod σ) ∈ AlmostBorder.boundaryResidues (fun i => u.getD i 0) B σ := by
    change ((T - p : ℕ) : ZMod σ) ∈ _
    rw [← hWs]
    exact boundary_mem_residues hσ hB _
  have hS₂ : (p : ZMod σ) ∈ AlmostBorder.boundaryResidues (fun i => u.getD i 0) B σ := by
    rw [← hWA]
    exact boundary_mem_residues hσ hB _
  have exclude (j : ℕ) (hh : ∃ i ≤ n, W i = j * σ) : j ∉ H := by
    obtain ⟨z, hz, hze⟩ := (content_boundary_iff hB hH).mp hh
    have htop : virtualContent u (j * B) = j * σ := by
      have hσ' : total u = σ := hσ
      rw [← Nat.add_zero (j * B), content_block _ hB _ _ (Nat.zero_le _), hσ']
      simp [AlmostBorder.prefixSum]
    have he := (strictMono_content u hpos).injective (hze.trans htop.symm)
    exact fun hj => hz.2 j hj he.symm
  have early (j : ℕ) (hj : j ≤ q) : j ∉ H := by
    have hxp : j * σ ≤ p := (Nat.mul_le_mul_right σ hj).trans (by omega)
    have hxT : j * σ + d ≤ T := by change j * σ + (T - p) ≤ T; omega
    have he : ((j * σ + d : ℕ) : ZMod σ) = (d : ZMod σ) := by simp [Nat.cast_add, Nat.cast_mul]
    have hx := exists_content_of_nonzero_residue hB hH hσ hpos hxT
      (by rwa [he]) (by rwa [he])
    exact exclude j ((htrans _ hxp).mpr hx)
  have late (j : ℕ) (hj : a - q ≤ j) (hj' : j ≤ a) : j ∉ H := by
    let x := (j - (a - q)) * σ + θ
    have hxd : x + d = j * σ := by
      dsimp [x]
      calc
        _ = (j - (a - q)) * σ + (d + θ) := by ac_rfl
        _ = _ := by rw [hdθ, ← Nat.add_mul, Nat.sub_add_cancel hj]
    have hxp : x ≤ p := by
      have := Nat.mul_le_mul_right σ hj'
      change j * σ ≤ T at this
      have hd : d + p = T := by dsimp [d]; omega
      omega
    have he : (x : ZMod σ) = (p : ZMod σ) := by
      rw [hpCast]
      simp [x, Nat.cast_add, Nat.cast_mul]
    have hx := exists_content_of_nonzero_residue hB hH hσ hpos (hxp.trans hp)
      (by rwa [he]) (by rwa [he])
    have ht := (htrans x hxp).mp hx
    rw [hxd] at ht
    exact exclude j ht
  have hmin : q < H.min' hHne := lt_of_not_ge fun h => early _ h (H.min'_mem hHne)
  have hmax : H.max' hHne < a - q := lt_of_not_ge fun h =>
    late _ h (mem_Ioo.mp (hH (H.max'_mem hHne))).2.le (H.max'_mem hHne)
  have hsmall : A < (q + 1) * B := by
    by_contra h
    have h₁ := Nat.mul_le_mul_left b (Nat.le_of_not_gt h)
    have h₂ : a < (q + 1) * b := by
      have hd := Nat.div_add_mod' a b
      change q * b + r = a at hd
      rw [Nat.add_mul, one_mul]
      omega
    have h₃ := Nat.mul_lt_mul_of_pos_right h₂ hB
    have hcomm : b * ((q + 1) * B) = (q + 1) * b * B := by ring
    rw [hcomm] at h₁
    exact (h₁.trans_lt hAB).not_ge h₃.le
  have hj₀ : (A + B) / B ≤ q + 1 := by
    rw [Nat.add_div_right A hB]
    have hdiv := (Nat.div_lt_iff_lt_mul hB).mpr hsmall
    omega
  change a - (A + B) / B ≤ H.max' hHne - H.min' hHne at hdiam
  have hminmax := H.min'_le_max' hHne
  have hjm : (A + B) / B ≤ H.min' hHne := hj₀.trans hmin
  have hma : H.max' hHne < a := hmax.trans_le (Nat.sub_le _ _)
  have hja : (A + B) / B ≤ a := hjm.trans (hminmax.trans hma.le)
  have ham : a ≤ H.max' hHne := calc
    a = a - (A + B) / B + (A + B) / B := (Nat.sub_add_cancel hja).symm
    _ ≤ H.max' hHne - H.min' hHne + H.min' hHne := Nat.add_le_add hdiam hjm
    _ = H.max' hHne := Nat.sub_add_cancel hminmax
  exact hma.not_ge ham

/-- Word data of one orientation of a primitive comparison. The count data retain the
selected span-count vector, rather than assuming equality of all maximizing counts. -/
structure Comparison (w u : List ℕ) (a b g : ℕ) (F H : Finset ℕ) : Prop where
  source_pos : 0 < w.length
  candidate_pos : 0 < u.length
  scale_pos : 0 < g
  source_internal : F ⊆ Ioo 0 b
  candidate_internal : H ⊆ Ioo 0 a
  source_total : total w = a * g
  candidate_total : total u = b * g
  source_letters : ∀ z, 0 < letter w z
  candidate_letters : ∀ z, 0 < letter u z
  same_count : b * w.length - F.card = a * u.length - H.card
  same_max : ∀ j, windowMax (fun i => w.getD i 0) w.length b F j =
    windowMax (fun i => u.getD i 0) u.length a H j
  same_selected : ∀ j, 0 < j → j ≤ b * w.length - F.card →
    ∃ v μ, IsSelectedWindow w b F j v μ ∧ IsSelectedWindow u a H j v μ

private theorem Comparison.virtual_length_lt {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (h : Comparison w u a b g F H) (hlt : F.card < H.card) : b * w.length < a * u.length := by
  have hF : F.card ≤ b - 1 := by simpa using card_le_card h.source_internal
  have hH : H.card ≤ a - 1 := by simpa using card_le_card h.candidate_internal
  have hb := Nat.le_mul_of_pos_right b h.source_pos
  have ha := Nat.le_mul_of_pos_right a h.candidate_pos
  have he := h.same_count
  omega

private theorem candidate_tail_splices {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (hb : 2 ≤ b) (h : Comparison w u a b g F H) (hend : 1 ∉ F ∨ b - 1 ∉ F) :
    w.length < a * u.length - H.card ∧
      w.length + 1 - endFusions b F ≤ (goodSplices u a H w.length (a * g)).card := by
  have hFlt : F.card < b - 1 := by
    have hne : F ≠ Ioo 0 b := by
      intro he
      rcases hend with hh | hh
      · exact hh (he.symm ▸ mem_Ioo.mpr (by omega))
      · exact hh (he.symm ▸ mem_Ioo.mpr (by omega))
    simpa using card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨h.source_internal, hne⟩)
  have hdouble := (source_pos_bounds h.source_pos (by omega) h.source_internal).1
  have hmul := Nat.le_mul_of_pos_right (b - 1) h.source_pos
  have hsrc : w.length < b * w.length - F.card := by omega
  have hn := h.same_count
  have hR : w.length < a * u.length - H.card := hsrc.trans_eq hn
  obtain ⟨v, μ, hs, hu⟩ := h.same_selected (b * w.length - F.card - w.length)
    (Nat.sub_pos_of_lt hsrc) (Nat.sub_le _ _)
  have hu' : IsSelectedWindow u a H (a * u.length - H.card - w.length) v μ := by
    rwa [← hn]
  obtain ⟨hμ, hmax⟩ := source_selected_count h.source_pos (by omega) h.source_internal
    h.source_letters hend hs
  have hspan : (b - 1) * (a * g) + a * g = a * (b * g) := by
    have he : (b - 1).succ = b := by omega
    rw [← Nat.succ_mul, he]
    ring
  have hM : windowMax (fun i => u.getD i 0) u.length a H (a * u.length - H.card - w.length) =
      a * total u - a * g := by
    rw [← hn, ← h.same_max, hmax, h.source_total, h.candidate_total]
    omega
  have hp : a * g ≤ a * total u := by rw [h.candidate_total]; omega
  have hbound := maximizers_card_le_splices h.candidate_pos h.candidate_internal hp hR.le hM
  exact ⟨hR, hμ ▸ (selected_card_le hu').trans hbound⟩

/-- Strict inequality in one orientation rules out both source ends being vertical. -/
theorem source_end_not_both_vertical {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (hlt : F.card < H.card) : 1 ∈ F ∨ b - 1 ∈ F := by
  by_contra hno
  have hno₁ : 1 ∉ F := fun hx => hno (Or.inl hx)
  have hno₂ : b - 1 ∉ F := fun hx => hno (Or.inr hx)
  obtain ⟨hR, hcount⟩ := candidate_tail_splices hb h (Or.inl hno₁)
  have hHne : H.Nonempty := card_pos.mp (by omega)
  have hd := end_spread_diameter hab hb h.source_pos h.candidate_pos h.scale_pos h.source_internal
    h.candidate_internal hHne h.source_total h.candidate_total h.same_count hlt (h.same_max _).ge
  apply all_splices_contradict_diameter hab hb hcop h.candidate_pos h.scale_pos
    h.candidate_internal hHne h.candidate_total h.candidate_letters hR.le (h.virtual_length_lt hlt) hd
  simpa [endFusions, hno₁, hno₂] using hcount

/-- Strict comparison in both orientations forces the source's two ends to have opposite
edge kinds. Here complements encode the second orientation without identifying its atom count. -/
theorem source_opposite_end_edges {w u w' u' : List ℕ} {a b g g' : ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (h' : Comparison w' u' a b g' (Ioo 0 b \ F) (Ioo 0 a \ H))
    (hlt : F.card < H.card) (hlt' : (Ioo 0 b \ F).card < (Ioo 0 a \ H).card) :
    (1 ∈ F ∧ b - 1 ∉ F) ∨ (1 ∉ F ∧ b - 1 ∈ F) := by
  have h₁ := source_end_not_both_vertical hab hb hcop h hlt
  have h₂ := source_end_not_both_vertical hab hb hcop h' hlt'
  rcases h₂ with hh | hh
  · exact Or.inr ⟨(mem_sdiff.mp hh).2, h₁.resolve_left (mem_sdiff.mp hh).2⟩
  · exact Or.inl ⟨h₁.resolve_right (mem_sdiff.mp hh).2, (mem_sdiff.mp hh).2⟩

private theorem candidate_atom_divisibility {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (hb : 2 ≤ b) (hab2 : 2 * b < a) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (hend : (1 ∈ F ∧ b - 1 ∉ F) ∨ (1 ∉ F ∧ b - 1 ∈ F)) : b ∣ u.length := by
  let σ := b * g
  let p := a * g
  let n := a * u.length - H.card
  let R := w.length
  let W := boundaryAt u a H
  have hσ₀ : 0 < σ := Nat.mul_pos (by omega) h.scale_pos
  have : NeZero σ := ⟨hσ₀.ne'⟩
  have hε : endFusions b F = 1 := by
    rcases hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> simp [endFusions, h₁, h₂]
  have hnot : 1 ∉ F ∨ b - 1 ∉ F := hend.elim (fun hh => Or.inr hh.2) (fun hh => Or.inl hh.1)
  obtain ⟨hR, hcount⟩ := candidate_tail_splices hb h hnot
  have hgood : R ≤ (goodSplices u a H R p).card := by simpa [R, p, hε] using hcount
  have hWn : W n = a * σ := (boundary_top h.candidate_pos h.candidate_internal).trans
    (congrArg (a * ·) h.candidate_total)
  have hstep : ∀ k < n, W k < W (k + 1) :=
    fun _ hk => boundary_step h.candidate_pos h.candidate_internal h.candidate_letters hk
  have hB : 2 ≤ u.length := by
    by_contra hB
    have hB₁ : u.length = 1 := by have := h.candidate_pos; omega
    have hallzero (i : ℕ) : (W i : ZMod σ) = 0 := by
      have hm := boundary_mem_residues (c := a) (H := H) h.candidate_total h.candidate_pos i
      rw [hB₁, AlmostBorder.boundaryResidues] at hm
      simpa [AlmostBorder.prefixSum] using hm
    obtain ⟨i, hi⟩ : (goodSplices u a H R p).Nonempty :=
      card_pos.mp (h.source_pos.trans_le hgood)
    have hiR : i ≤ R := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hi).1)
    have hs := (mem_filter.mp hi).2
    have hs' : W i + (a * σ - W (n - R + i)) = p := by
      simpa only [h.candidate_total] using hs
    have hle : W (n - R + i) ≤ a * σ := by
      rw [← hWn]
      have hbnd : n - R + i ≤ n := by omega
      exact (AlmostBorder.le_iff_of_step_lt hstep hbnd le_rfl).mpr hbnd
    have hp0 : (p : ZMod σ) = 0 := by
      rw [← hs', Nat.cast_add, Nat.cast_sub hle, hallzero, hallzero]
      simp
    have hv := congrArg ZMod.val hp0
    simp only [ZMod.val_natCast, ZMod.val_zero] at hv
    change (a * g : ℕ) % (b * g) = 0 at hv
    rw [Nat.mul_mod_mul_right] at hv
    have hrem : a % b = 0 := (Nat.mul_eq_zero.mp hv).resolve_right h.scale_pos.ne'
    have hbb := Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mod_eq_zero hrem) hcop
    rw [Nat.coprime_self] at hbb
    omega
  have hu (i : ℕ) (hi : i < u.length) : 0 < u.getD i 0 := by
    simpa only [letter, Nat.mod_eq_of_lt hi] using h.candidate_letters i
  have hratio : b * p = a * σ := by dsimp [p, σ]; ring
  obtain ⟨k, hk, -⟩ := AlmostBorder.almost_border (p := p) (R := R) (fun i => u.getD i 0) W
    hB hu h.candidate_total hab2 hcop hratio hstep
    (boundary_zero h.candidate_pos h.candidate_internal) hWn
    (fun i _ => boundary_mem_residues h.candidate_total h.candidate_pos i)
    (fun x hx hs hnz => exists_content_of_nonzero_residue h.candidate_pos h.candidate_internal
      h.candidate_total h.candidate_letters hx hs hnz)
    h.source_pos hR.le (by simpa only [goodSplices, h.candidate_total] using hgood)
  exact ⟨k, hk⟩

/-- In the strict comparison with opposite source end edges, the horizontal-count gap is
divisible by the smaller outer size (`lem:almost-border`). -/
theorem fusion_gap_dvd {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (hb : 2 ≤ b) (hab2 : 2 * b < a) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (hlt : F.card < H.card) (hend : (1 ∈ F ∧ b - 1 ∉ F) ∨ (1 ∉ F ∧ b - 1 ∈ F)) :
    b ∣ H.card - F.card := by
  obtain ⟨k, hk⟩ := candidate_atom_divisibility hb hab2 hcop h hend
  have hF := (source_pos_bounds h.source_pos (by omega) h.source_internal).2
  have hH := (source_pos_bounds h.candidate_pos (by omega) h.candidate_internal).2
  have hFA : F.card ≤ b * w.length := hF.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have hHA : H.card ≤ a * u.length := hH.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have he := h.same_count
  have hdiff : H.card - F.card = a * u.length - b * w.length := by omega
  rw [hdiff, hk, show a * (b * k) = b * (a * k) by ring, ← Nat.mul_sub_left_distrib]
  exact dvd_mul_right _ _

private theorem Comparison.strict_fusions {w u : List ℕ} {a b g : ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (hh : 0 < H.card) : F.card < H.card := by
  have hle := (fusion_average_of_eq hab hb hcop h.source_pos h.candidate_pos h.scale_pos
    h.source_internal h.candidate_internal h.source_total h.candidate_total h.same_count hh
    (fun j => (h.same_max j).symm)).1
  refine lt_of_le_of_ne hle fun hfh => ?_
  exact equal_fusions_selected hab hb hcop h.source_pos h.candidate_pos h.scale_pos
    h.source_internal h.candidate_internal h.source_total h.candidate_total
    h.source_letters h.candidate_letters h.same_count hh hfh h.same_max h.same_selected

/-- The nonlinear-outer branch of `thm:nonparallel-lcm` from atom data in both orientations.
It suffices that the candidate has an edge of each kind. -/
theorem nonparallel_nonlinear {w u w' u' : List ℕ} {a b g g' : ℕ} {F H : Finset ℕ}
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b) (h : Comparison w u a b g F H)
    (h' : Comparison w' u' a b g' (Ioo 0 b \ F) (Ioo 0 a \ H))
    (hh : 0 < H.card) (hh' : 0 < (Ioo 0 a \ H).card) : False := by
  have hlt := Comparison.strict_fusions hab hb hcop h hh
  have hlt' := Comparison.strict_fusions hab hb hcop h' hh'
  have hends := source_opposite_end_edges hab hb hcop h h' hlt hlt'
  have hends' : (1 ∈ Ioo 0 b \ F ∧ b - 1 ∉ Ioo 0 b \ F) ∨
      (1 ∉ Ioo 0 b \ F ∧ b - 1 ∈ Ioo 0 b \ F) := by
    have h₁ : 1 ∈ Ioo 0 b := mem_Ioo.mpr (by omega)
    have h₂ : b - 1 ∈ Ioo 0 b := mem_Ioo.mpr (by omega)
    rcases hends with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
    · exact Or.inr ⟨fun hm => (mem_sdiff.mp hm).2 h₃, mem_sdiff.mpr ⟨h₂, h₄⟩⟩
    · exact Or.inl ⟨mem_sdiff.mpr ⟨h₁, h₃⟩, fun hm => (mem_sdiff.mp hm).2 h₄⟩
  have hab2 := end_spread_two_mul_lt hab hb hcop
    h.source_pos h.candidate_pos h.scale_pos h'.source_pos h'.candidate_pos h'.scale_pos
    h.source_internal h.candidate_internal h.source_total h.candidate_total
    h'.source_total h'.candidate_total h.same_count hlt h'.same_count hlt'
    (h.same_max _).ge (h'.same_max _).ge
  have hd := Nat.dvd_add (fusion_gap_dvd hb hab2 hcop h hlt hends)
    (fusion_gap_dvd hb hab2 hcop h' hlt' hends')
  have hFc : F.card ≤ b - 1 := by simpa using card_le_card h.source_internal
  have hHc : H.card ≤ a - 1 := by simpa using card_le_card h.candidate_internal
  have hsum : H.card - F.card + ((Ioo 0 a \ H).card - (Ioo 0 b \ F).card) = a - b := by
    have hFc' : (Ioo 0 b \ F).card = b - 1 - F.card := by
      rw [card_sdiff_of_subset h.source_internal]; simp
    have hHc' : (Ioo 0 a \ H).card = a - 1 - H.card := by
      rw [card_sdiff_of_subset h.candidate_internal]; simp
    rw [hFc', hHc'] at hlt' ⊢
    omega
  rw [hsum] at hd
  have ha := Nat.dvd_add hd (dvd_refl b)
  rw [Nat.sub_add_cancel hab.le] at ha
  have hbb := Nat.Coprime.coprime_dvd_left ha hcop
  rw [Nat.coprime_self] at hbb
  omega

private theorem total_eq_sum (w : List ℕ) : total w = w.sum := by
  induction w with
  | nil => simp [total]
  | cons x w ih =>
    unfold total at ih ⊢
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih, List.sum_cons]
    exact add_comm _ _

private theorem spanWord_letter_pos (X : SkewClassInflation.ConnectedProfile)
    (L : List SkewClassInflation.ConnectedProfile) (z : ℕ) :
    0 < letter (spanWord X L) z := by
  have hi := Nat.mod_lt z (show 0 < (spanWord X L).length by simp [spanWord])
  have hm : letter (spanWord X L) z ∈ spanWord X L := by
    rw [letter, List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [spanWord, List.mem_reverse, List.mem_map] at hm
  obtain ⟨Y, -, hY⟩ := hm
  exact (atomSpan_pos Y).trans_eq hY

/-- Actual legal empty ribbon compositions yield the word data for the comparison. -/
theorem comparison_of_cellSchur_eq {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram}
    {a b g : ℕ} (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.GaugeExample.IsRibbon D) (hC : SkewGluing.GaugeExample.IsRibbon C)
    (hb : SkewGluing.span D = b) (ha : SkewGluing.span C = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (he : SkewGluing.cellSchur (ω.compose D) = SkewGluing.cellSchur (η.compose C)) :
    ∃ w u, Comparison w u a b g (horizontalEdges D) (horizontalEdges C) := by
  obtain ⟨X, L, hX, hin⟩ := AtomInventory.exists_atom_word (diagramProfile ω.E)
  obtain ⟨U, M, hU', hin'⟩ := AtomInventory.exists_atom_word (diagramProfile η.E)
  obtain ⟨hn, hM, hSel⟩ := window_data_of_cellSchur_eq hω hη hD hC he X U L M hX hU' hin hin'
  rw [ha, hb] at hn hM hSel
  have hA : 0 < (spanWord X L).length := by simp [spanWord]
  have hB : 0 < (spanWord U M).length := by simp [spanWord]
  have hd : total (spanWord X L) = a * g :=
    (total_eq_sum _).trans ((spanWord_profile hω.1.1.1 X L hX hin).1.trans hE)
  have hc : total (spanWord U M) = b * g :=
    (total_eq_sum _).trans ((spanWord_profile hη.1.1.1 U M hU' hin').1.trans hU)
  have hg : 0 < g := by
    have ht : 0 < total (spanWord X L) := by
      refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨0, mem_range.mpr hA, ?_⟩
      simpa only [letter, Nat.zero_mod] using spanWord_letter_pos X L 0
    rw [hd] at ht
    exact Nat.pos_of_mul_pos_left ht
  exact ⟨spanWord X L, spanWord U M, hA, hB, hg,
    hb ▸ horizontalEdges_subset D, ha ▸ horizontalEdges_subset C,
    hd, hc, spanWord_letter_pos X L, spanWord_letter_pos U M, hn, hM, hSel⟩

open SkewGluing in
private theorem ribbon_diag_eq {R : Diagram} (hR : GaugeExample.IsRibbon R) {t : ℤ}
    (ht : t ∈ contents R) : diagLo R t = diagHi R t := by
  have he := SkewRibbonPeriod.IsRibbon.content_injOn hR (diagLo_mem ht) (diagHi_mem ht)
    (by simp [content])
  exact congrArg Prod.fst he

open SkewGluing in
private theorem ribbon_antitransposed {D : Diagram} (hD : GaugeExample.IsRibbon D) :
    GaugeExample.IsRibbon (antitranspose D) := by
  apply SkewRibbonPeriod.isRibbon_of_card_eq_span (isConnectedSkew_antitranspose hD.1)
  rw [card_antitranspose, span_antitranspose, SkewRibbonPeriod.IsRibbon.card_eq_span hD]

open SkewGluing in
private theorem empty_compose_antitransposed {E D : Diagram} (hE : IsConnectedSkew E)
    (hD : IsConnectedSkew D) :
    antitranspose ((emptyMarkH E).compose D) =
      (emptyMarkH (antitranspose E)).compose (antitranspose D) := by
  rw [MarkedInner.antitranspose_compose_of_isLegal (emptyMarkH_isLegal hE) hD, emptyMarkH_anti hE]
  have he := compose_emptyMarks_antitranspose (D := antitranspose D)
    (isConnectedSkew_antitranspose hD).2.1 (antitranspose E)
  rw [antitranspose_antitranspose] at he
  exact he.symm

open SkewGluing in
private theorem ribbon_anti_word {R : Diagram} (hR : GaugeExample.IsRibbon R)
    {k : ℕ} (hk₀ : 0 < k) (hk : k < SkewGluing.span R) :
    wordA (antitranspose R) k = 1 - wordA R k := by
  let t : ℤ := minContent R + k
  have hs := isConnectedSkew_iff_diagonal.mp hR.1
  have hs' := span_eq_of_isConnectedSkew hR.1
  have ht : t ∈ contents R := hs.mem_contents_iff.mpr (by dsimp [t]; constructor <;> omega)
  have ht' : t - 1 ∈ contents R := hs.mem_contents_iff.mpr
    (by dsimp [t]; constructor <;> omega)
  have he : wordB R k = wordA R k := by
    change diagHi R (t - 1) - diagHi R t = diagLo R (t - 1) - diagLo R t
    rw [ribbon_diag_eq hR ht', ribbon_diag_eq hR ht]
  rw [ordFold_wordA_antitranspose hR.1 (by exact_mod_cast hk₀) (by exact_mod_cast hk), he]

open SkewGluing in
private theorem ribbon_cut_bit {R : SkewGluing.Diagram} (hR : SkewGluing.GaugeExample.IsRibbon R)
    {k : ℕ} (hk₀ : 0 < k) (hk : k < SkewGluing.span R) :
    (k ∈ SkewRibbonPeriod.ribbonCuts R ↔ SkewGluing.wordA R k = 1) ∧
      (SkewGluing.wordA R k = 0 ∨ SkewGluing.wordA R k = 1) := by
  let t : ℤ := minContent R + k
  have hs := isConnectedSkew_iff_diagonal.mp hR.1
  have hs' := span_eq_of_isConnectedSkew hR.1
  have ht : t ∈ contents R := hs.mem_contents_iff.mpr (by dsimp [t]; constructor <;> omega)
  have ht' : t - 1 ∈ contents R := hs.mem_contents_iff.mpr
    (by dsimp [t]; constructor <;> omega)
  have hheight : height R t = 1 := by
    change diagHi R t - diagLo R t + 1 = 1
    rw [ribbon_diag_eq hR ht, sub_self, zero_add]
  have hcut : k ∈ SkewRibbonPeriod.ribbonCuts R ↔ InteriorCut R k := by
    rw [SkewRibbonPeriod.mem_ribbonCuts, SkewRibbonPeriod.IsRibbon.card_eq_span hR]
    exact and_assoc
  refine ⟨?_, ?_⟩
  · rw [hcut, interiorCut_iff_word hR.1]
    change height R (minContent R + (k : ℤ)) = 1 at hheight
    simp only [hk₀, hk, true_and, hheight, and_true]
  · change SkewGluing.bitA R t = 0 ∨ SkewGluing.bitA R t = 1
    simpa using (hs.2.2.2.1 t ht ht').1

/-- Whole antitransposition exchanges horizontal and vertical junctions of a ribbon,
at the same normalized content coordinates. -/
theorem horizontalEdges_antitranspose {D : SkewGluing.Diagram}
    (hD : SkewGluing.GaugeExample.IsRibbon D) :
    horizontalEdges (SkewGluing.antitranspose D) = Ioo 0 (SkewGluing.span D) \ horizontalEdges D := by
  have hD' := ribbon_antitransposed hD
  ext k
  unfold horizontalEdges
  rw [SkewGluing.span_antitranspose]
  by_cases hk : k ∈ Ioo 0 (SkewGluing.span D)
  · obtain ⟨hk₀, hk'⟩ := mem_Ioo.mp hk
    obtain ⟨hbit, h01⟩ := ribbon_cut_bit hD hk₀ hk'
    have hk'' : k < SkewGluing.span (SkewGluing.antitranspose D) := by
      simpa only [SkewGluing.span_antitranspose] using hk'
    have hbit' := (ribbon_cut_bit hD' hk₀ hk'').1
    have hword := ribbon_anti_word hD hk₀ hk'
    simp only [mem_sdiff, hk, true_and, hbit, hbit', hword]
    omega
  · simp only [mem_sdiff, hk, false_and]

/-- Actual empty ribbon compositions in the nonlinear branch of `thm:nonparallel-lcm`
cannot be Schur-equal. It suffices that the candidate ribbon has both edge kinds. -/
theorem nonparallel_nonlinear_cellSchur_ne
    {ω η : SkewGluing.MarkedInner} {D C : SkewGluing.Diagram} {a b g : ℕ}
    (hω : ω.IsLegalEmpty) (hη : η.IsLegalEmpty)
    (hD : SkewGluing.GaugeExample.IsRibbon D) (hC : SkewGluing.GaugeExample.IsRibbon C)
    (hab : b < a) (hb : 2 ≤ b) (hcop : Nat.Coprime a b)
    (hDb : D.card = b) (hCa : C.card = a)
    (hE : SkewGluing.span ω.E = a * g) (hU : SkewGluing.span η.E = b * g)
    (hh : 0 < (horizontalEdges C).card) (hh' : (horizontalEdges C).card < a - 1) :
    SkewGluing.cellSchur (ω.compose D) ≠ SkewGluing.cellSchur (η.compose C) := by
  intro he
  let D' := SkewGluing.antitranspose D
  let C' := SkewGluing.antitranspose C
  let ω' := SkewGluing.emptyMarkH (SkewGluing.antitranspose ω.E)
  let η' := SkewGluing.emptyMarkH (SkewGluing.antitranspose η.E)
  have hDb' : SkewGluing.span D = b := (SkewRibbonPeriod.IsRibbon.card_eq_span hD).symm.trans hDb
  have hCa' : SkewGluing.span C = a := (SkewRibbonPeriod.IsRibbon.card_eq_span hC).symm.trans hCa
  obtain ⟨w, u, h⟩ := comparison_of_cellSchur_eq hω hη hD hC hDb' hCa' hE hU he
  have hω' : ω'.IsLegalEmpty := SkewGluing.MarkedInner.emptyH_legalEmpty
    (SkewGluing.isConnectedSkew_antitranspose hω.1.1.1)
  have hη' : η'.IsLegalEmpty := SkewGluing.MarkedInner.emptyH_legalEmpty
    (SkewGluing.isConnectedSkew_antitranspose hη.1.1.1)
  have hD' : SkewGluing.GaugeExample.IsRibbon D' := ribbon_antitransposed hD
  have hC' : SkewGluing.GaugeExample.IsRibbon C' := ribbon_antitransposed hC
  have hD'' : SkewGluing.span D' = b := (SkewGluing.span_antitranspose).trans hDb'
  have hC'' : SkewGluing.span C' = a := (SkewGluing.span_antitranspose).trans hCa'
  have hE' : SkewGluing.span ω'.E = a * g := (SkewGluing.span_antitranspose).trans hE
  have hU' : SkewGluing.span η'.E = b * g := (SkewGluing.span_antitranspose).trans hU
  have hcomp : SkewGluing.antitranspose (ω.compose D) = ω'.compose D' := by
    have hωH := SkewGluing.MarkedInner.eq_emptyMarkH hω.isEmptyMark
    conv_lhs => rw [hωH]
    exact empty_compose_antitransposed hω.1.1.1 hD.1
  have hcomp' : SkewGluing.antitranspose (η.compose C) = η'.compose C' := by
    have hηH := SkewGluing.MarkedInner.eq_emptyMarkH hη.isEmptyMark
    conv_lhs => rw [hηH]
    exact empty_compose_antitransposed hη.1.1.1 hC.1
  have he' : SkewGluing.cellSchur (ω'.compose D') = SkewGluing.cellSchur (η'.compose C') := by
    rw [← hcomp, ← hcomp', SkewGluing.cellSchur_antitranspose, SkewGluing.cellSchur_antitranspose, he]
  obtain ⟨w', u', h'⟩ := comparison_of_cellSchur_eq hω' hη' hD' hC' hD'' hC'' hE' hU' he'
  change Comparison w' u' a b g (horizontalEdges (SkewGluing.antitranspose D))
    (horizontalEdges (SkewGluing.antitranspose C)) at h'
  rw [horizontalEdges_antitranspose hD, horizontalEdges_antitranspose hC, hDb', hCa'] at h'
  refine nonparallel_nonlinear hab hb hcop h h' hh ?_
  rw [card_sdiff_of_subset h.candidate_internal]
  simpa only [Nat.card_Ioo, Nat.sub_zero] using Nat.sub_pos_of_lt hh'

end SkewPeriodComparison.FusedEndEdges
