/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import SkewRestorationBash.MixedFlagReturn

/-!
# The unchanged physical suffix after mixed cap surgery

The cap changes in `rs:mixed-private` are on actual weak row and column flags.  The
prefix-height test finds the first complete weak component and proves that every
later component, with both of its flag lists, survives literally.  Singleton
components are real paired flags and are not discarded.  The positioned prime
readout does not formalize coframe pole birth.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod (height indicator)

/-- A complete placed weak component.  Its two bounding prefix charges are zero,
and it has no internal square cut.  If `a = b`, its two actual flags at
that coordinate form a genuine scalar unit. -/
structure PlacedWeakComponent (X Y : Finset ℤ) (a b : ℤ) : Prop where
  ordered : a ≤ b
  first_col : a ∈ Y
  last_row : b ∈ X
  before_zero : height X Y (a - 1) = 0
  after_zero : height X Y b = 0
  interior_pos : ∀ k, a ≤ k → k < b → 0 < height X Y k

/-- The actual flags of the closed component interval, in its own content frame. -/
def localComponentFlags (S : Finset ℤ) (a b : ℤ) : Finset ℤ :=
  (S.filter (fun i => a ≤ i ∧ i ≤ b)).image (fun i => i - a)

private theorem mem_localComponentFlags {S : Finset ℤ} {a b i : ℤ} :
    i ∈ localComponentFlags S a b ↔ a + i ∈ S ∧ 0 ≤ i ∧ i ≤ b - a := by
  simp only [localComponentFlags, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨j, ⟨hj, hlow, hhigh⟩, he⟩
    have he' : a + i = j := by omega
    exact ⟨he'.symm ▸ hj, by omega, by omega⟩
  · rintro ⟨hi, hlow, hhigh⟩
    exact ⟨a + i, ⟨hi, by omega, by omega⟩, by omega⟩

private theorem local_prefix_card (S : Finset ℤ) {a b k : ℤ} (hk : 0 ≤ k)
    (hkb : k ≤ b - a) :
    ((localComponentFlags S a b).filter (· ≤ k)).card + (S.filter (· ≤ a - 1)).card =
      (S.filter (· ≤ a + k)).card := by
  have hinj : Function.Injective (fun i : ℤ => i - a) := by
    intro i j he
    change i - a = j - a at he
    omega
  rw [localComponentFlags, Finset.filter_image, Finset.card_image_of_injective _ hinj]
  have he : ((S.filter (fun i => a ≤ i ∧ i ≤ b)).filter (fun i => i - a ≤ k)) =
      (S.filter (· ≤ a + k)).filter (fun i => ¬ i ≤ a - 1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, hlo, hhi⟩, hk'⟩
      exact ⟨⟨hi, by omega⟩, by omega⟩
    · rintro ⟨⟨hi, hk'⟩, hprev⟩
      exact ⟨⟨hi, by omega, by omega⟩, by omega⟩
  have he' : ((S.filter (· ≤ a + k)).filter (· ≤ a - 1)) = S.filter (· ≤ a - 1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hi, _⟩, hprev⟩
      exact ⟨hi, hprev⟩
    · rintro ⟨hi, hprev⟩
      exact ⟨⟨hi, by omega⟩, hprev⟩
  rw [he, ← he', add_comm]
  exact Finset.card_filter_add_card_filter_not _

private theorem local_component_height {X Y : Finset ℤ} {a b k : ℤ}
    (h : PlacedWeakComponent X Y a b) (hk : 0 ≤ k) (hkb : k ≤ b - a) :
    height (localComponentFlags X a b) (localComponentFlags Y a b) k = height X Y (a + k) := by
  have hx := local_prefix_card X hk hkb
  have hy := local_prefix_card Y hk hkb
  have hz := h.before_zero
  unfold height at hz ⊢
  omega

/-- A positive complete block gives the standard closed profile on its actual
flag slices. A width-zero block is handled as a singleton paired flag instead. -/
theorem PlacedWeakComponent.positive_profile {X Y : Finset ℤ} {a b : ℤ}
    (h : PlacedWeakComponent X Y a b) (hab : a < b) :
    MixedMarkedFlagProfile (localComponentFlags X a b) (localComponentFlags Y a b) (b - a) := by
  have hfirst := SkewRibbonPeriod.height_step X Y a
  have hp := h.interior_pos a le_rfl hab
  have haX : a ∉ X := by
    intro ha
    simp only [h.before_zero, indicator, ite_eq_left h.first_col, ite_eq_left ha,
      sub_self, sub_zero] at hfirst
    omega
  simp only [h.before_zero, indicator, ite_eq_left h.first_col, ite_eq_right haX,
    sub_zero] at hfirst
  have hlast := SkewRibbonPeriod.height_step X Y b
  have hprev := h.interior_pos (b - 1) (by omega) (by omega)
  have hbY : b ∉ Y := by
    intro hb
    simp only [h.after_zero, indicator, ite_eq_left h.last_row, ite_eq_left hb,
      sub_self, zero_sub] at hlast
    omega
  simp only [h.after_zero, indicator, ite_eq_left h.last_row, ite_eq_right hbY, zero_sub] at hlast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hc := local_component_height h (k := b - a) (by omega) le_rfl
    rw [show a + (b - a) = b by omega, h.after_zero] at hc
    have hx : (localComponentFlags X a b).filter (· ≤ b - a) = localComponentFlags X a b :=
      Finset.filter_eq_self.mpr fun _ hi => (mem_localComponentFlags.mp hi).2.2
    have hy : (localComponentFlags Y a b).filter (· ≤ b - a) = localComponentFlags Y a b :=
      Finset.filter_eq_self.mpr fun _ hi => (mem_localComponentFlags.mp hi).2.2
    unfold height at hc
    rw [hx, hy] at hc
    omega
  · exact fun _ hi => (mem_localComponentFlags.mp hi).2
  · exact fun _ hi => (mem_localComponentFlags.mp hi).2
  · refine ⟨fun hm => haX ?_, mem_localComponentFlags.mpr ⟨by simpa using h.first_col,
      le_rfl, by omega⟩⟩
    simpa using (mem_localComponentFlags.mp hm).1
  · have hsum : a + (b - a) = b := by omega
    refine ⟨mem_localComponentFlags.mpr ⟨by simpa only [hsum] using h.last_row, by omega,
      le_rfl⟩, fun hm => hbY ?_⟩
    simpa only [hsum] using (mem_localComponentFlags.mp hm).1
  · intro k hk hkb
    rw [local_component_height h hk hkb.le]
    exact h.interior_pos _ (by omega) (by omega)
  · rw [local_component_height h le_rfl (by omega), add_zero]
    exact hfirst
  · rw [local_component_height h (by omega) (by omega),
      show a + (b - a - 1) = b - 1 by omega]
    omega

/-- Literal cap operations in a directed mixed frame.  The identity is the
zero-contact case of the rank-preserving frame. -/
inductive MixedCapSurgery (X Y : Finset ℤ) : ℤ → Finset ℤ → Finset ℤ → Prop where
  | delete {u : ℤ} (hu : 0 ≤ u) (hRow : u ∈ X) (hZero : 0 ∈ Y) :
      MixedCapSurgery X Y u (X.erase u) (Y.erase 0)
  | replace {u : ℤ} (hu : 0 < u) (hFresh : u ∉ Y) (hZero : 0 ∈ Y) :
      MixedCapSurgery X Y u X (insert u (Y.erase 0))
  | identity (hZero : 0 ∉ Y) : MixedCapSurgery X Y 0 X Y

/-- The deficient rank consumer supplies an actual deletion, not an anonymous height change. -/
theorem MixedCapDeletes.surgery {X Y A C : Finset ℤ} (h : MixedCapDeletes X Y A C)
    (hX : ∀ i ∈ X, 0 ≤ i) : ∃ u, MixedCapSurgery X Y u A C := by
  obtain ⟨u, hu, hA⟩ := h.row_erased
  rw [hA, h.cols_eq]
  exact ⟨u, .delete (hX u hu) hu h.zero_mem⟩

/-- The rank-preserving consumer supplies the literal replacement or identity. -/
theorem MixedCapKeepsRows.surgery {X Y A C : Finset ℤ} (h : MixedCapKeepsRows X Y A C) :
    ∃ u, MixedCapSurgery X Y u A C := by
  rw [h.rows_eq]
  rcases h.cols_eq with ⟨hz, hc⟩ | ⟨hz, u, _, hpos, hFresh, hc⟩
  · rw [hc]
    exact ⟨0, .identity hz⟩
  · rw [hc]
    exact ⟨u, .replace hpos hFresh hz⟩

private theorem prefix_card_erase {S : Finset ℤ} {u : ℤ} (hu : u ∈ S) (k : ℤ) :
    (((S.erase u).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card - (if u ≤ k then 1 else 0) := by
  rw [Finset.filter_erase]
  by_cases hk : u ≤ k
  · have hm : u ∈ S.filter (· ≤ k) := Finset.mem_filter.mpr ⟨hu, hk⟩
    rw [Finset.card_erase_of_mem hm, ite_eq_left hk]
    have hc := Finset.card_pos.mpr ⟨u, hm⟩
    omega
  · have hm : u ∉ S.filter (· ≤ k) := fun h => hk (Finset.mem_filter.mp h).2
    rw [Finset.erase_eq_of_notMem hm, ite_eq_right hk, sub_zero]

private theorem prefix_card_insert {S : Finset ℤ} {u : ℤ} (hu : u ∉ S) (k : ℤ) :
    (((insert u S).filter (· ≤ k)).card : ℤ) =
      (S.filter (· ≤ k)).card + (if u ≤ k then 1 else 0) := by
  rw [Finset.filter_insert]
  by_cases hk : u ≤ k
  · rw [ite_eq_left hk, Finset.card_insert_of_notMem
      (fun hm => hu (Finset.mem_filter.mp hm).1), Nat.cast_add, Nat.cast_one, ite_eq_left hk]
  · rw [ite_eq_right hk, ite_eq_right hk, add_zero]

/-- The actual cap decreases the source prefix charge by one precisely on `[0,u)`. -/
theorem MixedCapSurgery.height_eq {X Y A C : Finset ℤ} {u : ℤ}
    (h : MixedCapSurgery X Y u A C) (k : ℤ) :
    height A C k = height X Y k - (if 0 ≤ k ∧ k < u then 1 else 0) := by
  cases h with
  | delete hu hr hz =>
    unfold height
    rw [prefix_card_erase hz, prefix_card_erase hr]
    split_ifs <;> omega
  | replace hu hFresh hz =>
    unfold height
    rw [prefix_card_insert (fun hm => hFresh (Finset.mem_of_mem_erase hm)), prefix_card_erase hz]
    split_ifs <;> omega
  | identity =>
    split_ifs <;> omega

/-- No real zero-charge cut precedes the changed contact of a feasible cap. -/
theorem MixedCapSurgery.no_cut_before {X Y A C : Finset ℤ} {u k : ℤ}
    (h : MixedCapSurgery X Y u A C) (hweak : 0 ≤ height A C k)
    (hk : 0 ≤ k) (hku : k < u) : 0 < height X Y k := by
  rw [h.height_eq, ite_eq_left ⟨hk, hku⟩] at hweak
  omega

/-- Both literal membership words are unchanged strictly after the contact. -/
theorem MixedCapSurgery.later_flags {X Y A C : Finset ℤ} {u k : ℤ}
    (h : MixedCapSurgery X Y u A C) (hk : u < k) :
    (k ∈ A ↔ k ∈ X) ∧ (k ∈ C ↔ k ∈ Y) := by
  cases h with
  | delete hv _ _ =>
    have hu' : k ≠ u := by omega
    have hz : k ≠ 0 := by omega
    simp [Finset.mem_erase, hu', hz]
  | replace hv _ _ =>
    have hu' : k ≠ u := by omega
    have hz : k ≠ 0 := by omega
    simp [Finset.mem_erase, hu', hz]
  | identity => simp

/-- With no initial column, the only possible mixed surgery is the literal identity. -/
theorem MixedCapSurgery.eq_of_no_initial_column {X Y A C : Finset ℤ} {u : ℤ}
    (h : MixedCapSurgery X Y u A C) (hz : 0 ∉ Y) : u = 0 ∧ A = X ∧ C = Y := by
  cases h with
  | delete _ _ h0 => exact (hz h0).elim
  | replace _ _ h0 => exact (hz h0).elim
  | identity => exact ⟨rfl, rfl, rfl⟩

private theorem height_before_zero {X Y : Finset ℤ}
    (hx : ∀ i ∈ X, 0 ≤ i) (hy : ∀ i ∈ Y, 0 ≤ i) : height X Y (-1) = 0 := by
  have hX : X.filter (· ≤ (-1 : ℤ)) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
    have := hx i hi
    omega
  have hY : Y.filter (· ≤ (-1 : ℤ)) = ∅ := Finset.filter_eq_empty_iff.mpr fun i hi => by
    have := hy i hi
    omega
  simp [height, hX, hY]

private theorem initial_unit_component {X Y : Finset ℤ} (hX : ∀ i ∈ X, 0 ≤ i)
    (hY : ∀ i ∈ Y, 0 ≤ i) (hx : 0 ∈ X) (hy : 0 ∈ Y) : PlacedWeakComponent X Y 0 0 := by
  have hb : height X Y (0 - 1) = 0 := height_before_zero hX hY
  have hstep := SkewRibbonPeriod.height_step X Y 0
  simp only [indicator, ite_eq_left hx, ite_eq_left hy, hb, sub_self, sub_zero] at hstep
  exact ⟨le_rfl, hy, hx, hb, hstep, fun _ hk hk' => (not_lt_of_ge hk hk').elim⟩

/-- Deleting a proven initial unit has no height effect, even though the genuine
row and column flags both disappear. -/
theorem mixed_delete_initial_unit {X Y : Finset ℤ} (hX : ∀ i ∈ X, 0 ≤ i)
    (hY : ∀ i ∈ Y, 0 ≤ i) (hx : 0 ∈ X) (hy : 0 ∈ Y) :
    PlacedWeakComponent X Y 0 0 ∧ (0 : ℤ) ∉ X.erase 0 ∧ (0 : ℤ) ∉ Y.erase 0 ∧
      ∀ k, height (X.erase 0) (Y.erase 0) k = height X Y k := by
  exact ⟨initial_unit_component hX hY hx hy, by simp, by simp,
    SkewRibbonPeriod.height_erase_common X Y hx hy⟩

/-- Moving the initial column while retaining an initial unit's row is infeasible. -/
theorem mixed_replace_initial_unit_not_feasible {X Y : Finset ℤ} {u : ℤ}
    (hX : ∀ i ∈ X, 0 ≤ i) (hY : ∀ i ∈ Y, 0 ≤ i) (hx : 0 ∈ X) (hy : 0 ∈ Y)
    (hu : 0 < u) (hFresh : u ∉ Y) : height X (insert u (Y.erase 0)) 0 = -1 := by
  have h := (MixedCapSurgery.replace (X := X) hu hFresh hy).height_eq 0
  rw [(initial_unit_component hX hY hx hy).after_zero, ite_eq_left ⟨le_rfl, hu⟩] at h
  exact h

/-- With a real initial column, the least nonnegative zero prefix is the actual first
component endpoint, including the isolated-unit case. -/
theorem exists_first_placed_weak_component {X Y : Finset ℤ} {w : ℤ} (hw : 0 ≤ w)
    (hX : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hY : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w)
    (hsquare : X.card = Y.card) (hweak : ∀ k, 0 ≤ height X Y k) (hz : 0 ∈ Y) :
    ∃ b ≤ w, PlacedWeakComponent X Y 0 b := by
  let S := (Finset.Icc (0 : ℤ) w).filter fun k => height X Y k = 0
  have hwend : height X Y w = 0 := by
    have hx : X.filter (· ≤ w) = X := Finset.filter_eq_self.mpr fun i hi => (hX i hi).2
    have hy : Y.filter (· ≤ w) = Y := Finset.filter_eq_self.mpr fun i hi => (hY i hi).2
    simp only [height, hx, hy, hsquare, sub_self]
  have hwmem : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hw, le_rfl⟩, hwend⟩
  let b := S.min' ⟨w, hwmem⟩
  have hbmem : b ∈ S := Finset.min'_mem _ _
  have hb := Finset.mem_Icc.mp (Finset.mem_filter.mp hbmem).1
  have hbz := (Finset.mem_filter.mp hbmem).2
  have hpos : ∀ k, 0 ≤ k → k < b → 0 < height X Y k := by
    intro k hk hkb
    have hnon := hweak k
    by_contra hn
    have hzero : height X Y k = 0 := by omega
    have hm : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk, hkb.le.trans hb.2⟩, hzero⟩
    exact (not_le_of_gt hkb) (Finset.min'_le S k hm)
  have hbefore : height X Y (0 - 1) = 0 :=
    height_before_zero (fun i hi => (hX i hi).1) (fun i hi => (hY i hi).1)
  have hrow : b ∈ X := by
    by_contra hn
    have hstep := SkewRibbonPeriod.height_step X Y b
    simp only [hbz, indicator, ite_eq_right hn, sub_zero] at hstep
    by_cases hb0 : b = 0
    · rw [hb0, hbefore, ite_eq_left hz] at hstep
      omega
    · have hprev := hpos (b - 1) (by omega) (by omega)
      split_ifs at hstep <;> omega
  exact ⟨b, hb.2, hb.1, hz, hrow, hbefore, hbz, hpos⟩

/-- The actual first-component cut is preserved; both complete flag words and
all prefix heights past it are unchanged. -/
structure MixedCapSuffix (X Y A C : Finset ℤ) (u b : ℤ) : Prop where
  first : PlacedWeakComponent X Y 0 b
  contact_in_first : u ≤ b
  cap_zero : height A C b = 0
  later_flags : ∀ k, b < k → (k ∈ A ↔ k ∈ X) ∧ (k ∈ C ↔ k ∈ Y)
  later_heights : ∀ k, b ≤ k → height A C k = height X Y k
  cap_pos_col : ∀ k ∈ C, 0 < k

/-- A nonidentity cap is confined to the genuine first source component.  It is
not assumed that the contact lies in that component. -/
theorem MixedCapSurgery.suffix_of_first {X Y A C : Finset ℤ} {u b : ℤ}
    (h : MixedCapSurgery X Y u A C) (hfirst : PlacedWeakComponent X Y 0 b)
    (hY : ∀ k ∈ Y, 0 ≤ k) (hweak : ∀ k, 0 ≤ height A C k) :
    MixedCapSuffix X Y A C u b := by
  have hu : u ≤ b := by
    by_contra hnu
    exact (ne_of_gt (h.no_cut_before (hweak b) hfirst.ordered (by omega))) hfirst.after_zero
  have hsame : ∀ k, b ≤ k → height A C k = height X Y k := by
    intro k hk
    rw [h.height_eq, ite_eq_right (fun hlt => (not_lt_of_ge (hu.trans hk)) hlt.2), sub_zero]
  refine ⟨hfirst, hu, (hsame b le_rfl).trans hfirst.after_zero,
    fun k hk => h.later_flags (hu.trans_lt hk), hsame, ?_⟩
  intro k hk
  cases h with
  | delete _ _ _ =>
    exact lt_of_le_of_ne (hY k (Finset.mem_of_mem_erase hk)) (Ne.symm (Finset.mem_erase.mp hk).1)
  | replace hpos _ _ =>
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact hpos
    · exact lt_of_le_of_ne (hY k (Finset.mem_of_mem_erase hk))
        (Ne.symm (Finset.mem_erase.mp hk).1)
  | identity hz => exact lt_of_le_of_ne (hY k hk) (fun he => hz (he ▸ hk))

/-- An actual deletion or replacement with the real initial column earns its
first component and unchanged suffix, using feasibility alone. -/
theorem MixedCapSurgery.exists_suffix {X Y A C : Finset ℤ} {u w : ℤ}
    (h : MixedCapSurgery X Y u A C) (hw : 0 ≤ w)
    (hX : ∀ i ∈ X, 0 ≤ i ∧ i ≤ w) (hY : ∀ i ∈ Y, 0 ≤ i ∧ i ≤ w)
    (hsquare : X.card = Y.card) (hsource : ∀ k, 0 ≤ height X Y k)
    (hcap : ∀ k, 0 ≤ height A C k) (hz : 0 ∈ Y) :
    ∃ b ≤ w, MixedCapSuffix X Y A C u b := by
  obtain ⟨b, hb, hfirst⟩ := exists_first_placed_weak_component hw hX hY hsquare hsource hz
  exact ⟨b, hb, h.suffix_of_first hfirst (fun k hk => (hY k hk).1) hcap⟩

/-- No later component is replaced by a determinant-equivalent component: the
claim is an equivalence about two actual placed weak components. -/
theorem MixedCapSuffix.later_component_iff {X Y A C : Finset ℤ} {u b a e : ℤ}
    (h : MixedCapSuffix X Y A C u b) (ha : b < a) :
    PlacedWeakComponent A C a e ↔ PlacedWeakComponent X Y a e := by
  constructor
  · intro hC
    exact ⟨hC.ordered, (h.later_flags a ha).2.mp hC.first_col,
      (h.later_flags e (ha.trans_le hC.ordered)).1.mp hC.last_row,
      (h.later_heights (a - 1) (by omega)).symm.trans hC.before_zero,
      (h.later_heights e (ha.le.trans hC.ordered)).symm.trans hC.after_zero,
      fun k hk hke => (h.later_heights k (ha.le.trans hk)) ▸ hC.interior_pos k hk hke⟩
  · intro hC
    exact ⟨hC.ordered, (h.later_flags a ha).2.mpr hC.first_col,
      (h.later_flags e (ha.trans_le hC.ordered)).1.mpr hC.last_row,
      (h.later_heights (a - 1) (by omega)).trans hC.before_zero,
      (h.later_heights e (ha.le.trans hC.ordered)).trans hC.after_zero,
      fun k hk hke => (h.later_heights k (ha.le.trans hk)).symm ▸ hC.interior_pos k hk hke⟩

/-- Both original flag lists agree on any complete closed interval in the suffix. -/
theorem MixedCapSuffix.later_component_flags {X Y A C : Finset ℤ} {u b a e : ℤ}
    (h : MixedCapSuffix X Y A C u b) (ha : b < a) :
    A.filter (fun i => a ≤ i ∧ i ≤ e) = X.filter (fun i => a ≤ i ∧ i ≤ e) ∧
      C.filter (fun i => a ≤ i ∧ i ≤ e) = Y.filter (fun i => a ≤ i ∧ i ≤ e) := by
  constructor <;> ext i <;> simp only [Finset.mem_filter]
  · by_cases hai : a ≤ i
    · rw [(h.later_flags i (ha.trans_le hai)).1]
    · simp [hai]
  · by_cases hai : a ≤ i
    · rw [(h.later_flags i (ha.trans_le hai)).2]
    · simp [hai]

/-- Every surviving or new piece of the initial component starts strictly after
zero and ends no later than the original cut.  In particular a positive piece has
strictly smaller span, and if the original span was zero nothing survives here. -/
theorem MixedCapSuffix.earlier_component_shorter {X Y A C : Finset ℤ} {u b a e : ℤ}
    (h : MixedCapSuffix X Y A C u b) (ha : a ≤ b)
    (hC : PlacedWeakComponent A C a e) : 0 < a ∧ e ≤ b ∧ e - a < b := by
  have ha0 := h.cap_pos_col a hC.first_col
  have he : e ≤ b := by
    by_contra hn
    have hp := hC.interior_pos b ha (by omega)
    rw [h.cap_zero] at hp
    omega
  exact ⟨ha0, he, by omega⟩

private theorem first_component_unique_left {X Y : Finset ℤ} {a b e : ℤ}
    (hfirst : PlacedWeakComponent X Y 0 b) (hY : ∀ k ∈ Y, 0 ≤ k)
    (ha : a ≤ b) (hC : PlacedWeakComponent X Y a e) : a = 0 ∧ e = b := by
  have ha0 := hY a hC.first_col
  have haz : a = 0 := by
    by_contra hne
    have hp := hfirst.interior_pos (a - 1) (by omega) (by omega)
    rw [hC.before_zero] at hp
    omega
  subst a
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy e b with h | h | h
  · exact ((ne_of_gt (hfirst.interior_pos e hC.ordered h)) hC.after_zero).elim
  · exact h
  · exact ((ne_of_gt (hC.interior_pos b hfirst.ordered h)) hfirst.after_zero).elim

/-- Actual positions of a chosen span-and-whole class.  `accept` reads the two
complete placed flag lists, so equality of its inputs in the suffix is literal.
For span zero the same definition counts the genuine units. -/
noncomputable def mixedPositionedStarts (X Y : Finset ℤ) (w B : ℤ)
    (accept : Finset ℤ → Finset ℤ → Prop) : Finset ℤ := by
  classical
  exact (Finset.Icc 0 w).filter fun a => PlacedWeakComponent X Y a (a + B) ∧
    accept (X.filter (fun i => a ≤ i ∧ i ≤ a + B)) (Y.filter (fun i => a ≤ i ∧ i ≤ a + B))

private theorem mem_mixedPositionedStarts {X Y : Finset ℤ} {w B a : ℤ}
    {accept : Finset ℤ → Finset ℤ → Prop} : a ∈ mixedPositionedStarts X Y w B accept ↔
      (0 ≤ a ∧ a ≤ w) ∧ PlacedWeakComponent X Y a (a + B) ∧
        accept (X.filter (fun i => a ≤ i ∧ i ≤ a + B)) (Y.filter (fun i => a ≤ i ∧ i ≤ a + B)) := by
  classical
  simp only [mixedPositionedStarts, Finset.mem_filter, Finset.mem_Icc]

/-- A fixed physical whole has the same ordered set of later starts.  On the
changed side only one of two things occurs: its actual first start `0` is
removed, or some new strictly earlier positions are prepended.  This describes
the real positioned suffix, before any analytic pole comparison. -/
theorem MixedCapSuffix.positioned_start_suffix {X Y A C : Finset ℤ} {u b w B : ℤ}
    (h : MixedCapSuffix X Y A C u b) (hY : ∀ k ∈ Y, 0 ≤ k)
    (accept : Finset ℤ → Finset ℤ → Prop) :
    let S := mixedPositionedStarts X Y w B accept
    let T := mixedPositionedStarts A C w B accept
    let tail := S.filter (fun a => b < a)
    (T.filter (fun a => b < a) = tail) ∧
      ((0 ∈ S ∧ S = insert 0 tail ∧ T = tail) ∨
       (0 ∉ S ∧ S = tail ∧ T = T.filter (· ≤ b) ∪ tail ∧
         ∀ a ∈ T.filter (· ≤ b), a + B ≤ b ∧ 0 < a)) := by
  classical
  let S := mixedPositionedStarts X Y w B accept
  let T := mixedPositionedStarts A C w B accept
  let tail := S.filter (fun a => b < a)
  change T.filter (fun a => b < a) = tail ∧
    ((0 ∈ S ∧ S = insert 0 tail ∧ T = tail) ∨
      (0 ∉ S ∧ S = tail ∧ T = T.filter (· ≤ b) ∪ tail ∧
        ∀ a ∈ T.filter (· ≤ b), a + B ≤ b ∧ 0 < a))
  have ht : T.filter (fun a => b < a) = tail := by
    ext a
    change (a ∈ T.filter (fun a => b < a)) ↔ a ∈ S.filter (fun a => b < a)
    simp only [Finset.mem_filter]
    by_cases ha : b < a
    · have hf := h.later_component_flags (e := a + B) ha
      dsimp only [S, T]
      simp only [ha, and_true, mem_mixedPositionedStarts, hf.1, hf.2, h.later_component_iff ha]
    · simp [ha]
  have hSourceEarly (a : ℤ) (hm : a ∈ S) (ha : a ≤ b) : a = 0 ∧ B = b := by
    obtain ⟨ha0, he⟩ :=
      first_component_unique_left h.first hY ha (mem_mixedPositionedStarts.mp hm).2.1
    exact ⟨ha0, by omega⟩
  have hCapEarly (a : ℤ) (hm : a ∈ T) (ha : a ≤ b) : 0 < a ∧ a + B ≤ b ∧ B < b := by
    obtain ⟨ha0, he, hs⟩ := h.earlier_component_shorter (e := a + B) ha
      (mem_mixedPositionedStarts.mp hm).2.1
    exact ⟨ha0, he, by omega⟩
  refine ⟨ht, ?_⟩
  by_cases hz : 0 ∈ S
  · have hBb := (hSourceEarly 0 hz h.first.ordered).2
    have hS : S = insert 0 tail := by
      ext a
      simp only [tail, Finset.mem_insert, Finset.mem_filter]
      constructor
      · intro ha
        by_cases hb' : b < a
        · exact Or.inr ⟨ha, hb'⟩
        · exact Or.inl (hSourceEarly a ha (le_of_not_gt hb')).1
      · rintro (rfl | ha)
        · exact hz
        · exact ha.1
    have hT : T = T.filter (fun a => b < a) := by
      symm
      apply Finset.filter_eq_self.mpr
      intro a ha
      by_contra hb'
      have hh := (hCapEarly a ha (le_of_not_gt hb')).2.2
      omega
    exact Or.inl ⟨hz, hS, hT.trans ht⟩
  · have hS : S = tail := (Finset.filter_eq_self.mpr fun a ha => by
      by_contra hb'
      exact hz ((hSourceEarly a ha (le_of_not_gt hb')).1 ▸ ha)).symm
    have hT : T = T.filter (· ≤ b) ∪ tail := by
      rw [← ht]
      ext a
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases ha : a ≤ b
      · have hb' : ¬ b < a := not_lt_of_ge ha
        simp [ha, hb']
      · simp [ha, lt_of_not_ge ha]
    exact Or.inr ⟨hz, hS, hT, fun a ha => by
      obtain ⟨ha0, he, _⟩ := hCapEarly a (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp ha).2
      exact ⟨he, ha0⟩⟩

private theorem sort_union_of_separated {S T : Finset ℤ}
    (h : ∀ a ∈ S, ∀ b ∈ T, a < b) : (S ∪ T).sort = S.sort ++ T.sort := by
  have cross : ∀ a ∈ S.sort, ∀ b ∈ T.sort, a < b := fun a ha b hb =>
    h a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb)
  have hd : (S.sort ++ T.sort).Nodup :=
    (S.sort_nodup _).append (T.sort_nodup _) (List.disjoint_iff_ne.mpr
      (fun a ha b hb => (cross a ha b hb).ne))
  have hpair : (S.sort ++ T.sort).Pairwise (· ≤ ·) :=
    List.pairwise_append.mpr ⟨S.pairwise_sort _, T.pairwise_sort _,
      fun a ha b hb => (cross a ha b hb).le⟩
  have hsort := (List.toFinset_sort (· ≤ ·) hd).mpr hpair
  simpa [List.toFinset_append] using hsort

/-- The increasing list of actual starts loses its first `0`, or gains a list of actual
strictly earlier starts.  This is the ordered suffix used by the source convolution. -/
theorem MixedCapSuffix.sorted_start_suffix {X Y A C : Finset ℤ} {u b w B : ℤ}
    (h : MixedCapSuffix X Y A C u b) (hY : ∀ k ∈ Y, 0 ≤ k)
    (accept : Finset ℤ → Finset ℤ → Prop) :
    let S := mixedPositionedStarts X Y w B accept
    let T := mixedPositionedStarts A C w B accept
    S.sort = 0 :: T.sort ∨
      ∃ earlier : List ℤ, T.sort = earlier ++ S.sort ∧
        ∀ a ∈ earlier, 0 < a ∧ a + B ≤ b := by
  let S := mixedPositionedStarts X Y w B accept
  let T := mixedPositionedStarts A C w B accept
  let tail := S.filter (fun a => b < a)
  change S.sort = 0 :: T.sort ∨
    ∃ earlier : List ℤ, T.sort = earlier ++ S.sort ∧ ∀ a ∈ earlier, 0 < a ∧ a + B ≤ b
  have hstarts := h.positioned_start_suffix (w := w) (B := B) hY accept
  change _ ∧ ((0 ∈ S ∧ S = insert 0 tail ∧ T = tail) ∨
    (0 ∉ S ∧ S = tail ∧ T = T.filter (· ≤ b) ∪ tail ∧
      ∀ a ∈ T.filter (· ≤ b), a + B ≤ b ∧ 0 < a)) at hstarts
  rcases hstarts.2 with ⟨_, hs, ht⟩ | ⟨_, hs, ht, hearly⟩
  · left
    have hset : insert 0 tail = ({0} : Finset ℤ) ∪ tail := by ext; simp
    rw [hs, ht, hset, sort_union_of_separated, Finset.sort_singleton, List.singleton_append]
    intro a ha c hc
    have ha0 : a = 0 := Finset.mem_singleton.mp ha
    have hc' := (Finset.mem_filter.mp hc).2
    have hb := h.first.ordered
    omega
  · right
    refine ⟨(T.filter (· ≤ b)).sort, ?_, ?_⟩
    · have hsorted := sort_union_of_separated (S := T.filter (· ≤ b)) (T := tail)
        (fun a ha c hc => (Finset.mem_filter.mp ha).2.trans_lt (Finset.mem_filter.mp hc).2)
      calc
        T.sort = (T.filter (· ≤ b) ∪ tail).sort := congrArg (fun S : Finset ℤ => S.sort) ht
        _ = (T.filter (· ≤ b)).sort ++ tail.sort := hsorted
        _ = (T.filter (· ≤ b)).sort ++ S.sort := by rw [hs]
    · intro a ha
      obtain ⟨he, ha0⟩ := hearly a ((Finset.mem_sort _).mp ha)
      exact ⟨ha0, he⟩

end SkewRestorationBash
