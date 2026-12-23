/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitCounts

/-!
# The reader start of the turned cap of a split-zero source

The turned true cap of a two-tail source is the reflection of the forward cap: its rows are the
reflected columns of the mark without the contact column, and its columns are the reflected rows.
Its prefix heights from the reflected start `w - b` of the first end component of the native zero
board are the prefix heights of the zero board, so the turned cap has a reader start at `w - b`.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewRibbonPeriod.Response (flagI flagC)

/-- A reflected count: a prefix of a position list is a suffix of its reflection. -/
theorem card_reflect_prefix (A B : Finset ℤ) (w : ℤ) (h : ∀ z, z ∈ A ↔ w - z ∈ B) (m : ℤ) :
    (A.filter (· ≤ m)).card = (B.filter (w - m ≤ ·)).card := by
  refine Finset.card_bij (fun z _ => w - z) (fun z hz => ?_) (fun x _ y _ hxy => by omega)
    (fun y hy => ?_)
  · obtain ⟨hz, hzm⟩ := Finset.mem_filter.mp hz
    exact Finset.mem_filter.mpr ⟨(h z).mp hz, by omega⟩
  · obtain ⟨hy, hym⟩ := Finset.mem_filter.mp hy
    refine ⟨w - y, Finset.mem_filter.mpr ⟨(h (w - y)).mpr (by simpa using hy), by omega⟩, by omega⟩

/-- Erasing either of two elements that satisfy the filter gives the same count. -/
theorem card_erase_filter_eq (S : Finset ℤ) (p : ℤ → Prop) [DecidablePred p] {a b : ℤ} (ha : a ∈ S)
    (hb : b ∈ S) (hpa : p a) (hpb : p b) :
    ((S.erase a).filter p).card = ((S.erase b).filter p).card := by
  rw [Finset.filter_erase, Finset.filter_erase, Finset.card_erase_of_mem
    (Finset.mem_filter.mpr ⟨ha, hpa⟩), Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hb, hpb⟩)]

/-- **The turned cap of a split-zero source has a reader start at the reflected first end
component.** -/
theorem tts_split_readerStart_turned {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width)
    (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < s ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      ∃ c : Fin (χ.ω.width + 1), (c.val : ℤ) = (χ.ω.width : ℤ) - b ∧
        BlockCorner.ReaderStart B c := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  have hWr : IsConnectedSkew (rotate χ.ω.W) := isConnectedSkew_rotate hWc
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  obtain ⟨hts, bb, aa, hfirst, hlast, hba, haw⟩ := ordinary_split_zero_components hWc hsI htC hnon
  have hs' : s ∈ ordinaryFullRows χ.ω.W := Finset.mem_insert_of_mem hsI
  have ht' : t ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_of_mem htC
  have hb0 : 0 ≤ bb := hfirst.ordered
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have hbs : bb < s ∧ t ≤ bb := by
    have h1 := ordinary_flag_height_pos hWc hb0 (by omega : bb < (span χ.ω.W : ℤ))
    have h2 := hfirst.after_zero
    rw [ordinary_deleted_height hs' ht'] at h2
    split_ifs at h2 <;> omega
  set X : Finset ℤ := (ordinaryFullRows χ.ω.W).erase s with hXdef
  set Y : Finset ℤ := (ordinaryFullCols χ.ω.W).erase t with hYdef
  have hXb : ∀ x ∈ X, 0 ≤ x ∧ x ≤ χ.ω.width := fun x hx => by
    have := (mem_fullRows_iff hWc x).mp (Finset.mem_of_mem_erase hx)
    exact ⟨by omega, by omega⟩
  have hYb : ∀ y ∈ Y, 0 ≤ y ∧ y ≤ χ.ω.width := fun y hy => by
    have := (mem_fullCols_iff hWc y).mp (Finset.mem_of_mem_erase hy)
    exact ⟨this.1, by omega⟩
  obtain ⟨a_s, b_t, ha, hb, hAo, hBo, hAc, hBc⟩ := two_tail_source_cap_flags hω hHH hp2 hD hph ht
    hNF A B
  let Cc : OneTailClosedFlags (rotate χ.ω.W) χ.ω.width :=
    OneTailClosedFlags.ofSpan (rotate χ.ω.W) hWr span_rotate
  have hCr : ∀ x : Fin (χ.ω.width + 1), x ∈ Cc.rows ↔
      1 ≤ (x.val : ℤ) ∧ Xw (rotate χ.ω.W) (x.val : ℤ) = 1 :=
    ofSpan_rows_mem (w := χ.ω.width) hWr span_rotate
  have hCc : ∀ x : Fin (χ.ω.width + 1), x ∈ Cc.cols ↔ (x.val : ℤ) < χ.ω.width ∧
      Yw (rotate χ.ω.W) (x.val : ℤ) = 1 := ofSpan_cols_mem (w := χ.ω.width) hWr span_rotate
  have hrotX : ∀ x : Fin (χ.ω.width + 1), Xw (rotate χ.ω.W) (x.val : ℤ) =
      Yw χ.ω.W ((χ.ω.width : ℤ) - x.val) := by
    intro x
    have hxl := x.isLt
    have := (terminal_closed_words_rotate hWc (x := (χ.ω.width : ℤ) - x.val) (by omega)
      (by omega)).1
    have e : (span χ.ω.W : ℤ) - ((χ.ω.width : ℤ) - x.val) = x.val := by
      rw [hwspan]; ring
    rw [e] at this
    exact this
  have hrotY : ∀ x : Fin (χ.ω.width + 1), Yw (rotate χ.ω.W) (x.val : ℤ) =
      Xw χ.ω.W ((χ.ω.width : ℤ) - x.val) := by
    intro x
    have hxl := x.isLt
    have := (terminal_closed_words_rotate hWc (x := (χ.ω.width : ℤ) - x.val) (by omega)
      (by omega)).2
    have e : (span χ.ω.W : ℤ) - ((χ.ω.width : ℤ) - x.val) = x.val := by
      rw [hwspan]; ring
    rw [e] at this
    exact this
  obtain ⟨haA, hrA, hcA⟩ := hBo
  dsimp only [OneTailActualCap.physicalBoard] at hrA hcA
  have hBrows : ∀ x : Fin (χ.ω.width + 1), x ∈ B.rows ↔
      x ≠ b_t ∧ 1 ≤ (x.val : ℤ) ∧ Yw χ.ω.W ((χ.ω.width : ℤ) - x.val) = 1 := by
    intro x
    have hr : B.rows = Cc.rows.erase b_t := hrA
    rw [hr, Finset.mem_erase, hCr x, hrotX x]
  have hBcols : ∀ x : Fin (χ.ω.width + 1), x ∈ B.cols ↔
      x ≠ 0 ∧ (x.val : ℤ) < χ.ω.width ∧ Xw χ.ω.W ((χ.ω.width : ℤ) - x.val) = 1 := by
    intro x
    have hc : B.cols = Cc.cols.erase 0 := hcA
    rw [hc, Finset.mem_erase, hCc x, hrotY x]
  set Xi : Finset ℤ := (B.rows.map Fin.valEmbedding).image (fun x : ℕ => (x : ℤ)) with hXi
  set Yi : Finset ℤ := (B.cols.map Fin.valEmbedding).image (fun x : ℕ => (x : ℤ)) with hYi
  set R : Finset ℤ := (ordinaryFullRows χ.ω.W).erase (χ.ω.width : ℤ) with hRdef
  have hbtv : (b_t.val : ℤ) = (χ.ω.width : ℤ) - t := hb
  have hXiR : ∀ z : ℤ, z ∈ Xi ↔ (χ.ω.width : ℤ) - z ∈ Y := by
    intro z
    rw [hXi, hYdef, Finset.mem_image, Finset.mem_erase, mem_fullCols_iff hWc]
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hxb, h1, h2⟩ := (hBrows x).mp hx
      have hxl := x.isLt
      refine ⟨?_, by omega, by omega, h2⟩
      intro h
      apply hxb
      apply Fin.ext
      omega
    · rintro ⟨hne, h0, hlt, hy⟩
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hlt' : z.toNat < χ.ω.width + 1 := by omega
      refine ⟨z.toNat, ⟨⟨z.toNat, hlt'⟩, ?_, rfl⟩, hzn⟩
      rw [hBrows]
      refine ⟨?_, by simp only [hzn]; omega, by simp only [hzn]; exact hy⟩
      intro h
      have h1 : ((⟨z.toNat, hlt'⟩ : Fin (χ.ω.width + 1)).val : ℤ) = (b_t.val : ℤ) := by rw [h]
      simp only [hzn] at h1
      omega
  have hYiR : ∀ z : ℤ, z ∈ Yi ↔ (χ.ω.width : ℤ) - z ∈ R := by
    intro z
    rw [hYi, hRdef, Finset.mem_image, Finset.mem_erase, mem_fullRows_iff hWc]
    simp only [Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hx0, h1, h2⟩ := (hBcols x).mp hx
      have hxl := x.isLt
      refine ⟨?_, by omega, by omega, h2⟩
      intro h
      apply hx0
      apply Fin.ext
      simp only [Fin.val_zero]
      omega
    · rintro ⟨hne, h1, h2, hy⟩
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hlt' : z.toNat < χ.ω.width + 1 := by omega
      refine ⟨z.toNat, ⟨⟨z.toNat, hlt'⟩, ?_, rfl⟩, hzn⟩
      rw [hBcols]
      refine ⟨?_, by simp only [hzn]; omega, by simp only [hzn]; exact hy⟩
      intro h
      have h1' : ((⟨z.toNat, hlt'⟩ : Fin (χ.ω.width + 1)).val : ℤ) =
          ((0 : Fin (χ.ω.width + 1)).val : ℤ) := by rw [h]
      simp only [hzn, Fin.val_zero, Nat.cast_zero] at h1'
      omega
  have hcardAB : (B.rows.map Fin.valEmbedding).card = (B.cols.map Fin.valEmbedding).card := by
    rw [Finset.card_map, Finset.card_map]
    exact B.physicalBoard.card_rows_eq_card_cols
  have hbalh : ∀ k : ℕ, LastComponent.bal (B.rows.map Fin.valEmbedding)
      (B.cols.map Fin.valEmbedding) k = SkewRibbonPeriod.height Xi Yi ((k : ℤ) - 1) := fun k =>
    bal_eq_height _ _ _ _ rfl rfl hcardAB k
  -- the sizes of the two position lists agree
  have hsz : (X.card : ℤ) = Y.card := by
    have h2 := hlast.after_zero
    have e1 : Y.filter (· ≤ (span χ.ω.W : ℤ)) = Y :=
      Finset.filter_true_of_mem fun y hy => by have := hYb y hy; omega
    have e2 : X.filter (· ≤ (span χ.ω.W : ℤ)) = X :=
      Finset.filter_true_of_mem fun y hy => by have := hXb y hy; omega
    unfold SkewRibbonPeriod.height at h2
    rw [e1, e2] at h2
    omega
  -- the prefix heights of the turned cap are those of the zero board
  have hheight : ∀ u : ℤ, 1 ≤ u → u ≤ bb + 1 →
      SkewRibbonPeriod.height Xi Yi ((χ.ω.width : ℤ) - u) =
        SkewRibbonPeriod.height X Y (u - 1) := by
    intro u hu1 hu2
    have hwr : (χ.ω.width : ℤ) ∈ ordinaryFullRows χ.ω.W := by
      rw [mem_fullRows_iff hWc]
      refine ⟨by have := span_pos hWc; omega, by omega, ?_⟩
      exact Xw_span (P := χ.ω.W) (span_pos hWc)
    have hcR : (R.filter (u ≤ ·)).card = (X.filter (u ≤ ·)).card :=
      card_erase_filter_eq (ordinaryFullRows χ.ω.W) (fun z => u ≤ z) hwr hs' (by omega) (by omega)
    have e1 := card_reflect_prefix Yi R (χ.ω.width : ℤ) hYiR ((χ.ω.width : ℤ) - u)
    have e2 := card_reflect_prefix Xi Y (χ.ω.width : ℤ) hXiR ((χ.ω.width : ℤ) - u)
    have e3 : (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - u) = u := by ring
    rw [e3] at e1 e2
    unfold SkewRibbonPeriod.height
    rw [e1, e2, hcR]
    have c1 := card_suffix_eq_sub_prefix X u
    have c2 := card_suffix_eq_sub_prefix Y u
    omega
  have haN : 0 ≤ (χ.ω.width : ℤ) - bb := by omega
  have hcn : (((χ.ω.width : ℤ) - bb).toNat : ℤ) = (χ.ω.width : ℤ) - bb := Int.toNat_of_nonneg haN
  have hcFin : ((χ.ω.width : ℤ) - bb).toNat < χ.ω.width + 1 := by omega
  refine ⟨bb, aa, hfirst, hlast, hbs.2, hbs.1, hba, haw, ⟨((χ.ω.width : ℤ) - bb).toNat, hcFin⟩,
    hcn, ?_⟩
  have hblast : bb ∈ ordinaryFullRows χ.ω.W := Finset.mem_of_mem_erase hfirst.last_row
  obtain ⟨hl1, hl2, hl3⟩ := (mem_fullRows_iff hWc bb).mp hblast
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 < ((χ.ω.width : ℤ) - bb).toNat
    omega
  · change ((χ.ω.width : ℤ) - bb).toNat < χ.ω.width
    omega
  · rw [hBcols]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · change ((((χ.ω.width : ℤ) - bb).toNat : ℕ) : ℤ) < χ.ω.width
      rw [hcn]; omega
    · change Xw χ.ω.W ((χ.ω.width : ℤ) - ((((χ.ω.width : ℤ) - bb).toNat : ℕ) : ℤ)) = 1
      rw [hcn]
      simpa using hl3
  · rw [hBrows]
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have h1 : ((Fin.last χ.ω.width).val : ℤ) = (b_t.val : ℤ) := by rw [h]
      have hl : (Fin.last χ.ω.width).val = χ.ω.width := rfl
      rw [hl] at h1
      omega
    · change 1 ≤ ((χ.ω.width : ℕ) : ℤ)
      have := span_pos hWc
      omega
    · change Yw χ.ω.W ((χ.ω.width : ℤ) - ((χ.ω.width : ℕ) : ℤ)) = 1
      simp [Yw_zero]
  · rw [hbalh]
    have := hheight (bb + 1) (by omega) le_rfl
    have e : ((((χ.ω.width : ℤ) - bb).toNat : ℕ) : ℤ) - 1 = (χ.ω.width : ℤ) - (bb + 1) := by
      rw [hcn]; ring
    rw [e, this]
    have h0 := hfirst.after_zero
    simpa using h0
  · intro k hk1 hk2
    rw [hbalh]
    have hk1' : (χ.ω.width : ℤ) - bb < (k : ℤ) := by
      change ((χ.ω.width : ℤ) - bb).toNat < k at hk1
      omega
    have e := hheight ((χ.ω.width : ℤ) - ((k : ℤ) - 1)) (by omega) (by omega)
    have e2 : (χ.ω.width : ℤ) - ((χ.ω.width : ℤ) - ((k : ℤ) - 1)) = (k : ℤ) - 1 := by ring
    rw [e2] at e
    rw [e]
    exact hfirst.interior_pos _ (by omega) (by omega)

end SkewRestorationBash
