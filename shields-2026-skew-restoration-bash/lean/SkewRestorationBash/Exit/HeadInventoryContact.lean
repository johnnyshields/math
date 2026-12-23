/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.HeadInventoryGlobal
import SkewRestorationBash.PackedWords

/-!
# A cut-free run after a true cut is a component

`hi:head-inventory`, confinement.  If the height of the closed words is one just before a
position \(g\) (a true square cut) and at least two at each of the next \(L\) positions, the
interior of \(H\) has a component that begins at \(g\) and has span at least \(L\).  A band with a
contact \(q\) keeps its height at least one before \(q\), so it produces such a run.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod (interior)

/-- A run of positions of height at least two, starting just after a true cut, is covered by one
component of the interior that begins at the run. -/
theorem head_of_cut_run {H : Diagram} (hH : IsConnectedSkew H) {g L : ℕ} (hL : 0 < L)
    (hg : 1 ≤ g) (hfit : g + L ≤ span H) (hcut : hwd H ((g : ℤ) - 1) = 1)
    (hrun : ∀ x < L, 2 ≤ hwd H ((g + x : ℕ) : ℤ)) :
    ∃ C ∈ edgeComponents (interior H), minContent C = minContent H + g ∧ L ≤ span C := by
  classical
  have hI : IsSkew (interior H) := CornerGluing.IsSkew.interior hH.1
  have hsH := span_eq_of_isConnectedSkew hH
  have hmemH : ∀ k : ℤ, 0 ≤ k → k < span H → minContent H + k ∈ contents H := fun k h0 h1 =>
    (isConnectedSkew_iff_diagonal.mp hH).mem_contents_iff.mpr ⟨by omega, by omega⟩
  -- an interior cell at the start of the run
  have h0 := hrun 0 hL
  rw [Nat.add_zero, hwd_eq_height hH (by positivity) (by omega)] at h0
  obtain ⟨z, hz, hzc⟩ := SkewRibbonPeriod.exists_interior_of_height hH.1
    (hmemH g (by positivity) (by omega)) h0
  obtain ⟨C, hC, hzC⟩ : ∃ C ∈ edgeComponents (interior H), z ∈ C := by
    have hm : z ∈ (edgeComponents (interior H)).biUnion id := by
      rw [biUnion_edgeComponents]; exact hz
    simpa only [Finset.mem_biUnion, id_eq] using hm
  have hCc := isConnectedSkew_component hI hC
  have hCs := span_eq_of_isConnectedSkew hCc
  have hcz : content z ∈ contents C := content_mem_contents hzC
  have hlo := minContent_le hcz
  have hhi := le_maxContent hcz
  -- every content of the component has height at least two
  have hht : ∀ c : ℤ, minContent C ≤ c → c ≤ maxContent C → 2 ≤ SkewGluing.height H c := by
    intro c h1 h2
    have hcC : c ∈ contents C := (isConnectedSkew_iff_diagonal.mp hCc).mem_contents_iff.mpr ⟨h1, h2⟩
    obtain ⟨i, hi⟩ := mem_contents_iff.mp hcC
    have hiI : (i, i + c) ∈ interior H := component_subset hC hi
    have := SkewRibbonPeriod.two_le_height_of_interior hiI
    simpa [content] using this
  have hcuts := proper_cut_charges_at_component hH hC
  have hzc' : content z = minContent H + g := hzc
  have hminC : minContent C = minContent H + g := by
    refine le_antisymm (by omega) ?_
    by_contra hlt
    have hlt' : minContent C ≤ minContent H + ((g : ℤ) - 1) := by omega
    have h2 := hht (minContent H + ((g : ℤ) - 1)) hlt' (by omega)
    rw [← hwd_eq_height hH (by omega) (by omega), hcut] at h2
    omega
  have hmaxC : minContent H + (g : ℤ) + L - 1 ≤ maxContent C := by
    by_contra hlt
    have hx : 1 ≤ maxContent C + 1 - minContent H - g := by omega
    have h2 := hrun (maxContent C + 1 - minContent H - g).toNat (by omega)
    have e : (((g + (maxContent C + 1 - minContent H - g).toNat : ℕ)) : ℤ) =
        maxContent C + 1 - minContent H := by omega
    rw [e, hcuts.2] at h2
    omega
  refine ⟨C, hC, hminC, ?_⟩
  have : (L : ℤ) ≤ (span C : ℤ) := by omega
  exact_mod_cast this

theorem hwd_neg_one (P : Diagram) : hwd P (-1) = 0 := by
  simp [hwd]

theorem card_filter_succ' (S : Finset ℕ) (x : ℕ) :
    (S.filter (· ≤ x + 1)).card = (S.filter (· ≤ x)).card + (if x + 1 ∈ S then 1 else 0) := by
  classical
  by_cases h : x + 1 ∈ S
  · have e : S.filter (· ≤ x + 1) = insert (x + 1) (S.filter (· ≤ x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hy, hle⟩
        rcases Nat.lt_or_ge y (x + 1) with h' | h'
        · exact Or.inr ⟨hy, by omega⟩
        · exact Or.inl (by omega)
      · rintro (rfl | ⟨hy, hle⟩)
        · exact ⟨h, le_rfl⟩
        · exact ⟨hy, by omega⟩
    rw [e, Finset.card_insert_of_notMem (by simp)]
    simp [h]
  · have e : S.filter (· ≤ x + 1) = S.filter (· ≤ x) := by
      ext y
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hy, hle⟩
        refine ⟨hy, ?_⟩
        rcases Nat.lt_or_ge y (x + 1) with h' | h'
        · omega
        · have : y = x + 1 := by omega
          subst this; exact absurd hy h
      · rintro ⟨hy, hle⟩
        exact ⟨hy, by omega⟩
    simp [e, h]

theorem height_succ' (I C : Finset ℕ) (x : ℕ) :
    PeriodBand.height I C (x + 1) = PeriodBand.height I C x +
      (if x + 1 ∈ C then 1 else 0) - (if x + 1 ∈ I then 1 else 0) := by
  classical
  unfold PeriodBand.height
  rw [card_filter_succ' C x, card_filter_succ' I x]
  push_cast
  split_ifs <;> simp <;> ring

theorem height_zero' (I C : Finset ℕ) :
    PeriodBand.height I C 0 = (if 0 ∈ C then 1 else 0) - (if 0 ∈ I then 1 else 0) := by
  classical
  unfold PeriodBand.height
  have hf : ∀ S : Finset ℕ, (S.filter (· ≤ 0)).card = if 0 ∈ S then 1 else 0 := by
    intro S
    by_cases h : 0 ∈ S
    · have : S.filter (· ≤ 0) = {0} := by
        ext y; simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hy⟩; omega
        · rintro rfl; exact ⟨h, le_rfl⟩
      rw [this, if_pos h]; rfl
    · have : S.filter (· ≤ 0) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hy hle; have : y = 0 := by omega
        subst this; exact h hy
      rw [this, if_neg h]; rfl
  rw [hf C, hf I]
  split_ifs <;> simp

theorem hwd_step {H : Diagram} (hH : IsConnectedSkew H) {k : ℤ} (hk : 0 ≤ k)
    (hk' : k + 1 ≤ span H) :
    hwd H (k + 1) = hwd H k + (if Yw H (k + 1) = 1 then 1 else 0) -
      (if Xw H (k + 1) = 1 then 1 else 0) := by
  rw [hwd_succ H hk]
  rcases Yw_bit hH (by omega) hk' with hy | hy <;> rcases Xw_bit hH (by omega) hk' with hx | hx <;>
    simp [hy, hx] <;> ring

theorem mem_bandRows {p : ℕ} {H : Diagram} {m x : ℕ} :
    x ∈ (bandFlags p H m).1 ↔ x < p ∧ Xw H ((m : ℤ) * p + x) = 1 := by
  classical
  unfold bandFlags
  simp [Finset.mem_filter, Finset.mem_range]

theorem mem_bandCols {p : ℕ} {H : Diagram} {m x : ℕ} :
    x ∈ (bandFlags p H m).2 ↔ x < p ∧ Yw H ((m : ℤ) * p + x) = 1 := by
  classical
  unfold bandFlags
  simp [Finset.mem_filter, Finset.mem_range]

/-- The prefix height of the closed words inside the `m`-th period is the height of its band flags
on top of the height just before the period. -/
theorem hwd_band_window {H : Diagram} (hH : IsConnectedSkew H) {p m : ℕ}
    (hsp : (m + 1) * p ≤ span H) :
    ∀ x < p, hwd H ((m : ℤ) * p + x) = hwd H ((m : ℤ) * p - 1) +
      PeriodBand.height (bandFlags p H m).1 (bandFlags p H m).2 x := by
  intro x
  induction x with
  | zero =>
    intro hx
    have hmp : (m : ℤ) * p + 1 ≤ span H := by
      have : (m + 1) * p ≤ span H := hsp
      have h2 : ((m + 1) * p : ℕ) = m * p + p := by ring
      have : m * p + p ≤ span H := by omega
      have hp : 1 ≤ p := hx
      exact_mod_cast (by omega : m * p + 1 ≤ span H)
    have hmp0 : (m : ℤ) * p ≤ span H := by omega
    simp only [Nat.cast_zero, add_zero]
    rw [height_zero']
    have hC : (0 ∈ (bandFlags p H m).2) ↔ Yw H ((m : ℤ) * p) = 1 := by
      rw [mem_bandCols]; simp [hx]
    have hI : (0 ∈ (bandFlags p H m).1) ↔ Xw H ((m : ℤ) * p) = 1 := by
      rw [mem_bandRows]; simp [hx]
    rw [if_congr hC rfl rfl, if_congr hI rfl rfl]
    by_cases hm0 : (m : ℤ) * p = 0
    · rw [hm0]
      simp [hwd_zero, hwd_neg_one, Yw_zero, Xw_zero]
    · have hpos : 1 ≤ (m : ℤ) * p := by
        have : 0 ≤ (m : ℤ) * p := by positivity
        omega
      have := hwd_step hH (k := (m : ℤ) * p - 1) (by omega) (by omega)
      rw [sub_add_cancel] at this
      linarith
  | succ x ih =>
    intro hx
    have ih' := ih (by omega)
    have hmp : (m : ℤ) * p + x + 1 ≤ span H := by
      have : (m + 1) * p ≤ span H := hsp
      have h2 : ((m + 1) * p : ℕ) = m * p + p := by ring
      exact_mod_cast (by omega : m * p + (x + 1) ≤ span H)
    have hstep := hwd_step hH (k := (m : ℤ) * p + x) (by positivity) hmp
    have e : (m : ℤ) * p + ((x + 1 : ℕ) : ℤ) = ((m : ℤ) * p + x) + 1 := by push_cast; ring
    have hC : (x + 1 ∈ (bandFlags p H m).2) ↔ Yw H (((m : ℤ) * p + x) + 1) = 1 := by
      rw [mem_bandCols, e]; simp [hx]
    have hI : (x + 1 ∈ (bandFlags p H m).1) ↔ Xw H (((m : ℤ) * p + x) + 1) = 1 := by
      rw [mem_bandRows, e]; simp [hx]
    rw [e, hstep, ih', height_succ', if_congr hC rfl rfl, if_congr hI rfl rfl]
    ring

theorem height_top_eq {p : ℕ} {I C : Finset ℕ} (hp : 0 < p) (hI : I ⊆ Finset.range p)
    (hC : C ⊆ Finset.range p) :
    PeriodBand.height I C (p - 1) = (C.card : ℤ) - I.card := by
  classical
  unfold PeriodBand.height
  have key : ∀ S : Finset ℕ, S ⊆ Finset.range p → S.filter (· ≤ p - 1) = S := fun S hS =>
    Finset.filter_true_of_mem fun y hy => by
      have := Finset.mem_range.mp (hS hy); omega
  rw [key C hC, key I hI]

/-- Before every grid of an admitted sequence the closed words have a true cut. -/
theorem hwd_grid_cut {H : Diagram} (hH : IsConnectedSkew H) {p J : ℕ} (hp : 0 < p)
    (hadm : BandsAdmitted p H J) (hsp : J * p ≤ span H) :
    ∀ m, 1 ≤ m → m ≤ J → hwd H ((m : ℤ) * p - 1) = 1 := by
  classical
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ hmJ
    have hfit : ∀ k, k + 1 ≤ J → (k + 1) * p ≤ span H := fun k hk =>
      le_trans (Nat.mul_le_mul_right p hk) hsp
    have hstep := hwd_band_window hH (p := p) (m := m) (hfit m (by omega)) (p - 1) (by omega)
    have e : (((m + 1 : ℕ) : ℤ) * p - 1) = (m : ℤ) * p + ((p - 1 : ℕ) : ℤ) := by
      have : ((p - 1 : ℕ) : ℤ) = (p : ℤ) - 1 := by omega
      rw [this]; push_cast; ring
    rw [e, hstep, height_top_eq hp (bandFlags_rows_subset p H m) (bandFlags_cols_subset p H m)]
    by_cases hm0 : m = 0
    · subst hm0
      simp only [Nat.cast_zero, zero_mul, zero_sub, hwd_neg_one]
      have h0C : 0 ∈ (bandFlags p H 0).2 := by
        rw [mem_bandCols]; simp [hp, Yw_zero]
      have h0I : 0 ∉ (bandFlags p H 0).1 := by
        rw [mem_bandRows]; simp [Xw_zero]
      have hcardC : (baselineBoard p H).2.card + 1 = (bandFlags p H 0).2.card := by
        unfold baselineBoard
        simp only
        rw [Finset.card_erase_of_mem h0C]
        have : 0 < (bandFlags p H 0).2.card := Finset.card_pos.mpr ⟨0, h0C⟩
        omega
      have hcardI : (baselineBoard p H).1.card = (bandFlags p H 0).1.card := by
        unfold baselineBoard
        simp only
        rw [Finset.erase_eq_of_notMem h0I]
      have := hadm.1.1
      omega
    · have hmem := hadm.2 m (by omega) (by omega)
      have hcard := bandSpectrum_card (baselineBoard_subset p H).1 (baselineBoard_subset p H).2
        hadm.1.1 hmem
      rw [ih (by omega) (by omega)]
      have : ((bandFlags p H m).2.card : ℤ) = (bandFlags p H m).1.card := by exact_mod_cast hcard
      omega

theorem filter_insert_zero_card {S : Finset ℕ} (h0 : 0 ∉ S) (x : ℕ) :
    ((insert 0 S).filter (· ≤ x)).card = (S.filter (· ≤ x)).card + 1 := by
  classical
  have : (insert 0 S).filter (· ≤ x) = insert 0 (S.filter (· ≤ x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, hle⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hle⟩
    · rintro (rfl | ⟨hy, hle⟩)
      · exact ⟨Or.inl rfl, Nat.zero_le _⟩
      · exact ⟨Or.inr hy, hle⟩
  rw [this, Finset.card_insert_of_notMem]
  simp [h0]

theorem filter_erase_lt {S : Finset ℕ} {q x : ℕ} (hxq : x < q) :
    (S.erase q).filter (· ≤ x) = S.filter (· ≤ x) := by
  classical
  ext y
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hy⟩, hle⟩; exact ⟨hy, hle⟩
  · rintro ⟨hy, hle⟩; exact ⟨⟨by omega, hy⟩, hle⟩

theorem filter_insert_lt {S : Finset ℕ} {q x : ℕ} (hxq : x < q) :
    (insert q S).filter (· ≤ x) = S.filter (· ≤ x) := by
  classical
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hy, hle⟩
    · omega
    · exact ⟨hy, hle⟩
  · rintro ⟨hy, hle⟩; exact ⟨Or.inr hy, hle⟩

/-- A band with contact `q` keeps height at least one before `q`. -/
theorem spectrum_height_before_contact {p : ℕ} {I C : Finset ℕ}
    (hI : I ⊆ Finset.Icc 1 (p - 1)) (hC : C ⊆ Finset.Icc 1 (p - 1))
    (hbase : ∀ x < p, 0 ≤ PeriodBand.height I C x) {b : Finset ℕ × Finset ℕ} {q : ℕ}
    (hb : (∃ _ : q ∈ C, b = (I, insert 0 (C.erase q))) ∨
      (∃ _ : q ∉ I, b = (insert q I, insert 0 C))) {x : ℕ} (hxq : x < q) (hxp : x < p) :
    1 ≤ PeriodBand.height b.1 b.2 x := by
  classical
  have h0C : 0 ∉ C := fun h => by have := Finset.mem_Icc.mp (hC h); omega
  have hb0 := hbase x hxp
  unfold PeriodBand.height at hb0 ⊢
  rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · have h0 : 0 ∉ C.erase q := fun h => h0C (Finset.mem_of_mem_erase h)
    simp only
    rw [filter_insert_zero_card h0, filter_erase_lt hxq]
    push_cast; omega
  · simp only
    rw [filter_insert_zero_card h0C, filter_insert_lt hxq]
    push_cast; omega

/-- **Every actual contact is at most `w`** (`hi:head-inventory`, confinement).  The preceding
bands of `H` are admitted, the grids lie inside the span, and native heads end within the overlap
(`hnative`: every current head at a grid after the first has span at most `w`).  Then each band
label is a confined candidate: a contact `q > w` would keep the height at least two before `q`
after a true cut, giving a current head of span at least `q`. -/
theorem contacts_confined (ω : MarkedInner) {H : Diagram} (hH : IsConnectedSkew H) {J w : ℕ}
    (hw : w < ω.period.toNat) (hpd : ((ω.period.toNat : ℕ) : ℤ) = ω.period)
    (hadm : BandsAdmitted ω.period.toNat H J) (hsp : J * ω.period.toNat ≤ span H)
    (hnative : ∀ m, 1 ≤ m → m < J → ∀ Y ∈ currentHeads ω H m, span Y ≤ w) :
    ∀ m, 1 ≤ m → m < J →
      bandFlags ω.period.toNat H m ∈
        confinedLabels w (baselineBoard ω.period.toNat H).1 (baselineBoard ω.period.toNat H).2 := by
  classical
  intro m hm1 hmJ
  set p := ω.period.toNat with hpdef
  have hp : 0 < p := by omega
  have hmem := hadm.2 m hm1 hmJ
  have hIsub := (baselineBoard_subset p H).1
  have hCsub := (baselineBoard_subset p H).2
  have hbase := hadm.1.2.1
  have hcut := hwd_grid_cut hH hp hadm hsp m hm1 hmJ.le
  have hfit : (m + 1) * p ≤ span H := le_trans (Nat.mul_le_mul_right p hmJ) hsp
  have hwin := hwd_band_window hH (p := p) (m := m) hfit
  -- a contact above `w` would give a long current head
  have key : ∀ q : ℕ, q < p → w < q →
      (∀ x < q, 1 ≤ PeriodBand.height (bandFlags p H m).1 (bandFlags p H m).2 x) → False := by
    intro q hqp hwq hrun
    obtain ⟨Cc, hCc, hmin, hspan⟩ := head_of_cut_run hH (g := m * p) (L := q) (by omega)
      (by have := Nat.mul_pos (show 0 < m by omega) hp; omega)
      (by
        have : m * p + q ≤ (m + 1) * p := by rw [Nat.add_mul]; omega
        omega)
      (by exact_mod_cast hcut) (by
        intro x hx
        have h1 := hwin x (by omega)
        have h2 := hrun x hx
        have e : (((m * p + x : ℕ)) : ℤ) = (m : ℤ) * p + x := by push_cast; ring
        rw [e, h1, hcut]; omega)
    have hhead : Cc ∈ currentHeads ω H m := by
      rw [mem_currentHeads]
      refine ⟨hCc, ?_⟩
      rw [hmin, ← hpd]; push_cast; ring
    have := hnative m hm1 hmJ Cc hhead
    omega
  unfold confinedLabels
  rcases hmem with (hb | ⟨q, hq, hbq⟩) | ⟨q, hq, hqI, hbq⟩
  · rw [Set.mem_singleton_iff] at hb
    rw [hb]; exact Finset.mem_insert_self _ _
  · refine Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨q, ?_, hbq.symm⟩))
    have hq1 := (Finset.mem_Icc.mp (hCsub hq)).1
    have hqp := (Finset.mem_Icc.mp (hCsub hq)).2
    refine Finset.mem_inter.mpr ⟨hq, Finset.mem_Icc.mpr ⟨hq1, ?_⟩⟩
    by_contra hwq
    exact key q (by omega) (by omega) fun x hx => by
      rw [hbq]
      exact spectrum_height_before_contact hIsub hCsub hbase (Or.inl ⟨hq, rfl⟩) hx (by omega)
  · refine Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨q, ?_, hbq.symm⟩))
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, ?_⟩, hqI⟩
    by_contra hwq
    exact key q hq (by omega) fun x hx => by
      rw [hbq]
      exact spectrum_height_before_contact hIsub hCsub hbase (Or.inr ⟨hqI, rfl⟩) hx (by omega)

theorem bandFlags_zero_cols {p : ℕ} (hp : 0 < p) (H : Diagram) :
    (bandFlags p H 0).2 = insert 0 (baselineBoard p H).2 := by
  classical
  have h0C : 0 ∈ (bandFlags p H 0).2 := by
    rw [mem_bandCols]; simp [hp, Yw_zero]
  unfold baselineBoard
  simp only
  exact (Finset.insert_erase h0C).symm

theorem bandFlags_zero_rows {p : ℕ} (H : Diagram) :
    (bandFlags p H 0).1 = (baselineBoard p H).1 := by
  classical
  have h0I : 0 ∉ (bandFlags p H 0).1 := by
    rw [mem_bandRows]; simp [Xw_zero]
  unfold baselineBoard
  simp only
  exact (Finset.erase_eq_of_notMem h0I).symm

/-- **Baseline height zero at `w` from the true cut.**  If the closed words have the cut height one
at `w`, the baseline board has height zero at `w`. -/
theorem baseline_height_zero_of_cut {H : Diagram} (hH : IsConnectedSkew H) {p w : ℕ}
    (hw : w < p) (hsp : p ≤ span H) (hcut : hwd H (w : ℤ) = 1) :
    PeriodBand.height (baselineBoard p H).1 (baselineBoard p H).2 w = 0 := by
  classical
  have hp : 0 < p := by omega
  have hwin := hwd_band_window hH (p := p) (m := 0) (by simpa using hsp) w hw
  simp only [Nat.cast_zero, zero_mul, zero_add, zero_sub, hwd_neg_one] at hwin
  rw [hcut, bandFlags_zero_cols hp, bandFlags_zero_rows] at hwin
  have h0 : 0 ∉ (baselineBoard p H).2 := fun h => by
    have := Finset.mem_Icc.mp ((baselineBoard_subset p H).2 h); omega
  unfold PeriodBand.height at hwin ⊢
  rw [filter_insert_zero_card h0] at hwin
  push_cast at hwin
  omega

/-- **The confined candidates, from the chart.**  With the true cut at `w` and `w < p`, the baseline
has `w + 2` confined candidate labels. -/
theorem confinedLabels_card_of_cut {H : Diagram} (hH : IsConnectedSkew H) {p w : ℕ}
    (hw : w < p) (hsp : p ≤ span H) (hcut : hwd H (w : ℤ) = 1) :
    (confinedLabels w (baselineBoard p H).1 (baselineBoard p H).2).card = w + 2 :=
  confinedLabels_card (fun x hx => (Finset.mem_Icc.mp ((baselineBoard_subset p H).1 hx)).1)
    (fun x hx => (Finset.mem_Icc.mp ((baselineBoard_subset p H).2 hx)).1)
    (baseline_height_zero_of_cut hH hw hsp hcut)

/-- The greatest span of the current heads at a grid bounds the span of each of them. -/
theorem span_le_of_greatest {ω : MarkedInner} {H Y : Diagram} {j w : ℕ}
    (hY : Y ∈ currentHeads ω H j) (h : bothEndsSpan ω H j ≤ w) : span Y ≤ w :=
  le_trans (span_le_greatestHeadSpan hY) (le_trans (le_max_left _ _) h)

/-- **Every actual contact is at most `w`, from the native heads of the source.**  This is the
paper's reasoning: the source (native) current heads at the grids `0, …, J`, in both directed
readings, end within the overlap (`hnativeF`, the standing overlap hypothesis); the global head
inventory transfers the bound on the greatest span from the source to `H`; and a contact `q > w`
would create a current head of `H` of span at least `q`. -/
theorem contacts_confined_of_source (ω : MarkedInner) {F H : Diagram} (hF : IsConnectedSkew F)
    (hH : IsConnectedSkew H) (hS : cellSchur F = cellSchur H) {J w : ℕ}
    (hw : w < ω.period.toNat) (hpd : ((ω.period.toNat : ℕ) : ℤ) = ω.period)
    (hadm : Admitted ω J F H) (hsp : J * ω.period.toNat ≤ span H)
    (hnativeF : ∀ j ≤ J, (∀ Y ∈ currentHeads ω F j, span Y ≤ w) ∧
      ∀ Y ∈ currentHeads ω.rotate (rotate F) j, span Y ≤ w) :
    ∀ m, 1 ≤ m → m < J →
      bandFlags ω.period.toNat H m ∈
        confinedLabels w (baselineBoard ω.period.toNat H).1 (baselineBoard ω.period.toNat H).2 := by
  classical
  have hspanF : globalHeadSpan ω F J ≤ w := by
    unfold globalHeadSpan
    refine Finset.sup_le fun j hj => ?_
    have hjJ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    obtain ⟨h1, h2⟩ := hnativeF j hjJ
    unfold bothEndsSpan greatestHeadSpan
    exact max_le (Finset.sup_le h1) (Finset.sup_le h2)
  have hspanH : globalHeadSpan ω H J ≤ w :=
    ((globalHeadInventory ω J hF hH hS hadm).1 ▸ hspanF)
  refine contacts_confined ω hH hw hpd hadm.2.1 hsp ?_
  intro m hm1 hmJ Y hY
  have hle : bothEndsSpan ω H m ≤ globalHeadSpan ω H J := by
    unfold globalHeadSpan
    exact Finset.le_sup (f := bothEndsSpan ω H) (Finset.mem_range.mpr (by omega))
  exact span_le_of_greatest hY (le_trans hle hspanH)

end SkewRestorationBash
