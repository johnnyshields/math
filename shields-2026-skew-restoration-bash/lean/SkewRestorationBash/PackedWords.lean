/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Packing
import SkewGluing.Decoder.Util
import SkewRibbonPeriod.Reduction.BandComponents
import SkewRibbonPeriod.Reduction.HeightChain

/-!
# The positioned packed children and their private cuts

Formalizes `a22discrete:packed-positions` using actual components of the southeast
interior. Low components in the gaps need not belong to the list of high children.
For `a22discrete:actual-central-cuts`, the input is the pair of literal cap-prefix
word identities obtained by synchronization and the flag atlas. The output gives both
physical square cuts and the three full weak charges, without dropping lower crossings.
-/

open scoped BigOperators

namespace SkewRestorationBash

open SkewGluing
open SkewRibbonPeriod (interior)

/-- The charge of a closed band of proper flag coordinates. The closed words retain
both flags at a common coordinate, even though their net charge there is zero. -/
def properBandCharge (Y : Diagram) (a b : ℤ) : ℤ :=
  ∑ j ∈ Finset.Icc a b, (Yw Y j - Xw Y j)

/-- An increasing enumeration of the actual phased high components has the native
positions. The index `i = 0` corresponds to the first actual child in the paper. -/
theorem packed_child_positions {H : Diagram} (hH : IsConnectedSkew H)
    {p w : ℤ} (hp : 0 < p) (hw : 0 ≤ w) (_hwp : w < p) (r : ℕ)
    (hN : (span H : ℤ) = (2 * (r : ℤ) + 3) * p + w)
    (C : ℕ → Diagram) (a : ℕ → ℤ)
    (hC : ∀ i ≤ r, C i ∈ edgeComponents (interior H))
    (hS : ∀ i ≤ r, (span (C i) : ℤ) = p + w)
    (hphase : ∀ i ≤ r, minContent (C i) = minContent H + a i * p)
    (horder : ∀ i < r, minContent (C i) < minContent (C (i + 1))) :
    ∀ i ≤ r, minContent (C i) - minContent H = (2 * (i : ℤ) + 1) * p ∧
      maxContent (C i) + 1 - minContent H = (2 * (i : ℤ) + 2) * p + w := by
  have hI : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  have hc : ∀ i ≤ r, IsConnectedSkew (C i) :=
    fun i hi => isConnectedSkew_component hI (hC i hi)
  have hmax : ∀ i ≤ r, maxContent (C i) + 1 = minContent H + a i * p + (p + w) := by
    intro i hi
    have h := span_eq_of_isConnectedSkew (hc i hi)
    rw [hS i hi, hphase i hi] at h
    omega
  have hleft : 1 ≤ a 0 := by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem (hc 0 (Nat.zero_le r)).2.1)
    have hstrict := (CornerGluing.interior_content_strict hH
      (component_subset (hC 0 (Nat.zero_le r)) hx)).1
    change minContent H < content x at hstrict
    rw [hxc, hphase 0 (Nat.zero_le r)] at hstrict
    by_contra hn
    have hh := mul_nonpos_of_nonpos_of_nonneg (show a 0 ≤ 0 by omega) hp.le
    omega
  have hright : 1 ≤ (2 * (r : ℤ) + 3) - a r - 1 := by
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (maxContent_mem (hc r le_rfl).2.1)
    have hstrict := (CornerGluing.interior_content_strict hH
      (component_subset (hC r le_rfl) hx)).2
    change content x < maxContent H at hstrict
    have hs := span_eq_of_isConnectedSkew hH
    rw [hN] at hs
    rw [hxc] at hstrict
    by_contra hn
    have hmul : (2 * (r : ℤ) + 3) * p ≤ a r * p + p := calc
      _ ≤ (a r + 1) * p :=
        mul_le_mul_of_nonneg_right (show 2 * (r : ℤ) + 3 ≤ a r + 1 by omega) hp.le
      _ = a r * p + p := by ring
    have hh := hmax r le_rfl
    omega
  have hsep : ∀ i < r, 1 ≤ a (i + 1) - a i - 1 := by
    intro i hi
    have hi' : i ≤ r := hi.le
    have hj : i + 1 ≤ r := Nat.succ_le_of_lt hi
    obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (minContent_mem (hc (i + 1) hj).2.1)
    have hne : C i ≠ C (i + 1) := fun h => (ne_of_lt (horder i hi)) (congrArg minContent h)
    have hdis : maxContent (C i) + 2 ≤ minContent (C (i + 1)) := by
      by_cases hm : minContent (C (i + 1)) ≤ maxContent (C i)
      · have hem : minContent (C (i + 1)) ∈ contents (C i) :=
          (isConnectedSkew_iff_diagonal.mp (hc i hi')).mem_contents_iff.mpr
            ⟨(horder i hi).le, hm⟩
        obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp hem
        rcases Plan.two_le_content_of_components hI (hC i hi') (hC (i + 1) hj) hne hx hy
          with hd | hd <;> omega
      · obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (maxContent_mem (hc i hi').2.1)
        rcases Plan.two_le_content_of_components hI (hC i hi') (hC (i + 1) hj) hne hx hy
          with hd | hd <;> omega
    rw [hphase (i + 1) hj] at hdis
    by_contra hn
    have hh := mul_le_mul_of_nonneg_right (show a (i + 1) ≤ a i + 1 by omega) hp.le
    rw [add_mul, one_mul] at hh
    have he := hmax i hi'
    omega
  have hbudget : (2 * (r : ℤ) + 3) - (∑ i ∈ Finset.range (r + 1), (1 : ℤ)) =
      (r : ℤ) + 2 := by
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add,
      Nat.cast_one]
    omega
  obtain ⟨hfirst, _, hstep⟩ :=
    component_gaps_eq_one_of_packed a (fun _ => 1) r (2 * (r : ℤ) + 3)
      hleft hright hsep hbudget
  have ha : ∀ i ≤ r, a i = 2 * (i : ℤ) + 1 := by
    intro i
    induction i with
    | zero => intro _; simpa using hfirst
    | succ i ih =>
      intro hi
      have e := hstep i (Nat.lt_of_succ_le hi)
      have e' := ih (Nat.le_of_succ_le hi)
      omega
  intro i hi
  rw [hphase i hi, ha i hi]
  constructor
  · ring
  · have hh := hmax i hi
    rw [ha i hi] at hh
    linear_combination hh

/-- Two original packed pure-cell inventories align at both endpoints, not only in span.
This comparison does not identify the flags inside their high intervals. -/
theorem packed_child_intervals_match {F H : Diagram} {p w : ℤ} {r : ℕ}
    {C B : ℕ → Diagram}
    (hF : ∀ i ≤ r, minContent (C i) - minContent F = (2 * (i : ℤ) + 1) * p ∧
      maxContent (C i) + 1 - minContent F = (2 * (i : ℤ) + 2) * p + w)
    (hH : ∀ i ≤ r, minContent (B i) - minContent H = (2 * (i : ℤ) + 1) * p ∧
      maxContent (B i) + 1 - minContent H = (2 * (i : ℤ) + 2) * p + w) :
    ∀ i ≤ r, Finset.Icc (minContent (C i) - minContent F) (maxContent (C i) + 1 - minContent F) =
      Finset.Icc (minContent (B i) - minContent H) (maxContent (B i) + 1 - minContent H) := by
  intro i hi
  rw [(hF i hi).1, (hF i hi).2, (hH i hi).1, (hH i hi).2]

/-- Each outside neighbor of an actual strict component is a true square cut of the
parent's proper board. The cut charge is one in the full words, which include column zero. -/
theorem proper_cut_charges_at_component {H C : Diagram} (hH : IsConnectedSkew H)
    (hC : C ∈ edgeComponents (interior H)) :
    hwd H (minContent C - minContent H - 1) = 1 ∧
      hwd H (maxContent C + 1 - minContent H) = 1 := by
  have hI : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  have hc := isConnectedSkew_component hI hC
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem hc.2.1)
  obtain ⟨y, hy, hyc⟩ := Finset.mem_image.mp (maxContent_mem hc.2.1)
  have hl := (CornerGluing.interior_content_strict hH (component_subset hC hx)).1
  have hr := (CornerGluing.interior_content_strict hH (component_subset hC hy)).2
  change minContent H < content x at hl
  change content y < maxContent H at hr
  have hends : minContent C ≤ maxContent C :=
    minContent_le (content_mem_contents hx) |>.trans (le_maxContent (content_mem_contents hx))
  have hs := span_eq_of_isConnectedSkew hH
  have key (k : ℤ) (hk0 : 0 ≤ k) (hk1 : k < span H)
      (hn : ∀ z ∈ interior H, content z ≠ minContent H + k) : hwd H k = 1 := by
    rw [hwd_eq_height hH hk0 hk1]
    have hmem : minContent H + k ∈ contents H :=
      (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr ⟨by omega, by omega⟩
    have hpos := diagLo_le_diagHi hmem
    have hn2 : ¬ 2 ≤ height H (minContent H + k) := by
      intro h2
      obtain ⟨z, hz, hzc⟩ := SkewRibbonPeriod.exists_interior_of_height hH.1 hmem h2
      exact hn z hz hzc
    unfold height at hn2 ⊢
    omega
  constructor
  · apply key _ (by omega) (by omega)
    intro z hz hzc
    obtain ⟨B, hB, hzB⟩ : ∃ B ∈ edgeComponents (interior H), z ∈ B := by
      classical
      have hm : z ∈ (edgeComponents (interior H)).biUnion id := by
        rw [biUnion_edgeComponents]; exact hz
      simpa only [Finset.mem_biUnion, id_eq] using hm
    by_cases hb : B = C
    · have hm := minContent_le (content_mem_contents (hb ▸ hzB))
      omega
    · rcases Plan.two_le_content_of_components hI hB hC hb hzB hx with he | he <;> omega
  · apply key _ (by omega) (by omega)
    intro z hz hzc
    obtain ⟨B, hB, hzB⟩ : ∃ B ∈ edgeComponents (interior H), z ∈ B := by
      classical
      have hm : z ∈ (edgeComponents (interior H)).biUnion id := by
        rw [biUnion_edgeComponents]; exact hz
      simpa only [Finset.mem_biUnion, id_eq] using hm
    by_cases hb : B = C
    · have hm := le_maxContent (content_mem_contents (hb ▸ hzB))
      omega
    · rcases Plan.two_le_content_of_components hI hB hC hb hzB hy with he | he <;> omega

/-- The open gap between two consecutive positioned actual children is a square weak
board, with the two endpoints excluded. Its number of seats is `p - w - 1`, even when
empty. The actual full cap and child words are not identified by this charge test. -/
theorem packed_gap_cut_words {H C B : Diagram} (hH : IsConnectedSkew H)
    (hC : C ∈ edgeComponents (interior H)) (hB : B ∈ edgeComponents (interior H))
    {l p w : ℤ} (hwp : w < p)
    (hleft : maxContent C + 1 - minContent H = l + w)
    (hright : minContent B - minContent H = l + p) :
    hwd H (l + w) = 1 ∧ hwd H (l + p - 1) = 1 ∧
      properBandCharge H (l + w + 1) (l + p - 1) = 0 ∧
      (((Finset.Ioo (l + w) (l + p)).card : ℕ) : ℤ) = p - w - 1 := by
  have hcutL := (proper_cut_charges_at_component hH hC).2
  have hcutR := (proper_cut_charges_at_component hH hB).1
  rw [hleft] at hcutL
  rw [show minContent B - minContent H - 1 = l + p - 1 by omega] at hcutR
  have hc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hC
  obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (maxContent_mem hc.2.1)
  have h0 := (CornerGluing.interior_content_strict hH (component_subset hC hx)).1
  change minContent H < content x at h0
  refine ⟨hcutL, hcutR, ?_, ?_⟩
  · unfold properBandCharge
    rw [← hwd_sub H (k₁ := l + w) (k₂ := l + p - 1) (by omega) (by omega),
      hcutR, hcutL, sub_self]
  · rw [Int.card_Ioo]
    omega

/-- The actual endcaps touch the first and last high components at the native
one-period margins in their respective directed readings. -/
theorem packed_endcap_cut_words {H C B : Diagram} (hH : IsConnectedSkew H)
    (hC : C ∈ edgeComponents (interior H)) (hB : B ∈ edgeComponents (interior H))
    {p : ℤ} (hp : 0 < p)
    (hfirst : minContent C - minContent H = p)
    (hlast : maxContent B + 1 - minContent H = (span H : ℤ) - p) :
    hwd H (p - 1) = 1 ∧ hwd (rotate H) (p - 1) = 1 := by
  have hlo := (proper_cut_charges_at_component hH hC).1
  have hhi := (proper_cut_charges_at_component hH hB).2
  rw [show minContent C - minContent H - 1 = p - 1 by omega] at hlo
  rw [hlast] at hhi
  have hlt : p - 1 < (span H : ℤ) := by
    have hc := isConnectedSkew_component (CornerGluing.IsSkew.interior hH.1) hC
    obtain ⟨x, hx, hxc⟩ := Finset.mem_image.mp (minContent_mem hc.2.1)
    have hs := span_eq_of_isConnectedSkew hH
    have hr := (CornerGluing.interior_content_strict hH (component_subset hC hx)).2
    change content x < maxContent H at hr
    omega
  refine ⟨hlo, ?_⟩
  rw [hwd_eq_height (isConnectedSkew_rotate hH) (by omega) (by rwa [span_rotate]),
    SkewRibbonPeriod.height_rotate_at hH]
  rw [show (span H : ℤ) - 1 - (p - 1) = (span H : ℤ) - p by omega]
  exact (hwd_eq_height hH (by omega) (by omega)).symm.trans hhi

private theorem height_eq_of_prefix_words {Y B : Diagram} {k : ℤ}
    (h : ∀ i, 0 ≤ i → i ≤ k → Xw Y i = Xw B i ∧ Yw Y i = Yw B i) :
    hwd Y k = hwd B k := by
  unfold hwd
  apply Finset.sum_congr rfl
  intro i hi
  have hh := Finset.mem_Icc.mp hi
  rw [(h i hh.1 hh.2).1, (h i hh.1 hh.2).2]

/-- `a22discrete:actual-central-cuts`, from the literal prefix receipts of synchronization.
The two unit heights certify the cuts after `w` and before `p`. The proper central interval
is `[w+1,p-1]`; the other two intervals contain all remaining proper flags. -/
theorem child_central_cut_words {Y H : Diagram} (hY : IsConnectedSkew Y)
    {p w : ℤ} (hw : 0 ≤ w) (hwp : w < p) (hS : (span Y : ℤ) = p + w)
    (hcap : hwd H (p - 1) = 1) (hcap' : hwd (rotate H) (p - 1) = 1)
    (hlo : ∀ i : ℤ, 0 ≤ i → i < p → Xw Y i = Xw H i ∧ Yw Y i = Yw H i)
    (hhi : ∀ i : ℤ, 0 ≤ i → i < p →
      Xw (rotate Y) i = Xw (rotate H) i ∧ Yw (rotate Y) i = Yw (rotate H) i) :
    hwd Y w = 1 ∧ hwd Y (p - 1) = 1 ∧ properBandCharge Y 1 w = 0 ∧
      properBandCharge Y (w + 1) (p - 1) = 0 ∧
      properBandCharge Y p ((span Y : ℤ) - 1) = 0 := by
  have hLo : hwd Y (p - 1) = 1 :=
    (height_eq_of_prefix_words fun i hi hj => hlo i hi (by omega)).trans hcap
  have hHi : hwd (rotate Y) (p - 1) = 1 :=
    (height_eq_of_prefix_words fun i hi hj => hhi i hi (by omega)).trans hcap'
  rw [hwd_eq_height (isConnectedSkew_rotate hY) (by omega) (by rw [span_rotate]; omega),
    SkewRibbonPeriod.height_rotate_at hY,
    show (span Y : ℤ) - 1 - (p - 1) = w by omega] at hHi
  have hW : hwd Y w = 1 := (hwd_eq_height hY hw (by omega)).trans hHi
  have hEnd : hwd Y ((span Y : ℤ) - 1) = 1 := by
    have hlast := hwd_succ Y (k := (span Y : ℤ) - 1) (by omega)
    have hpos := span_pos hY
    rw [show (span Y : ℤ) - 1 + 1 = (span Y : ℤ) by omega, hwd_span hY,
      Xw_span hpos, Yw_span hpos] at hlast
    omega
  refine ⟨hW, hLo, ?_, ?_, ?_⟩
  · unfold properBandCharge
    simpa only [zero_add, hW, hwd_zero, sub_self] using
      (hwd_sub Y (k₁ := 0) (k₂ := w) le_rfl hw).symm
  · unfold properBandCharge
    rw [← hwd_sub Y hw (show w ≤ p - 1 by omega), hLo, hW, sub_self]
  · unfold properBandCharge
    simpa only [sub_add_cancel, hLo, hEnd, sub_self] using
      (hwd_sub Y (show 0 ≤ p - 1 by omega)
        (show p - 1 ≤ (span Y : ℤ) - 1 by omega)).symm

/-- At each of the two actual cuts, an earlier matrix row and a later matrix column
have strictly negative index. This does not suppress the opposite crossing. -/
theorem proper_cut_upper_entry_zero {R : Type*} [Zero R] (h : ℤ → R)
    (hneg : ∀ k < 0, h k = 0) {row col cut : ℤ}
    (hr : row ≤ cut) (hc : cut < col) : h (row - col) = 0 :=
  hneg _ (by omega)

/-- Transfer the two entire labeled central words through the actual gap coordinates.
The hypothesis is a literal central return on the open gap, not merely equality of its charge
or its determinant. Both endpoint flags stay outside the recovered word. -/
theorem native_words_on_packed_gap {H Y : Diagram} {l p w k : ℤ}
    (hnative : ∀ q : ℤ, w < q → q < p →
      Xw H (l + q) = Xw Y q ∧ Yw H (l + q) = Yw Y q)
    (hl : l + w < k) (hr : k < l + p) :
    Xw H k = Xw Y (k - l) ∧ Yw H k = Yw Y (k - l) := by
  simpa only [show l + (k - l) = k by omega] using hnative (k - l) (by omega) (by omega)

end SkewRestorationBash
