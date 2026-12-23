/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TwoTailSplitReader
import SkewRestorationBash.Exit.TwoTailSplitTurned
import SkewRestorationBash.Exit.TwoTailSplitCuts
import SkewRestorationBash.LeastCrossing
import SkewRestorationBash.CommonCut
import SkewRestorationBash.Exit.RibbonLiveWindowFlags

/-!
# Square cuts of an actual cap from its prefix balance

An actual cap of a diagram has a physical square cut before `L ≤ w + 1` exactly when its rows and
columns have equal counts below `L`, that is, when its prefix balance `LastComponent.bal` at `L`
vanishes.  The two position lists of the normalized profile are co-monotone, so the set of indices
whose row position is below `L` and the set whose column position is below `L` are both final
segments of the index order, and two final segments of the same size coincide.

Sorry-free.
-/

namespace SkewRestorationBash

open SkewGluing SkewAreaInduction
open SkewCoframeRigidity.Coframe (rowPos colPos)
open SkewRibbonPeriod.Response (flagI flagC)

section MateCut

variable {w : ℕ}

/-- Two co-monotone upper sets of one size coincide. -/
private theorem upper_sets_eq {n : ℕ} (P Q : Finset (Fin n)) (hP : ∀ i j, i ∈ P → i ≤ j → j ∈ P)
    (hQ : ∀ i j, i ∈ Q → i ≤ j → j ∈ Q) (hc : P.card = Q.card) : P = Q := by
  classical
  have key : ∀ P Q : Finset (Fin n), (∀ i j, i ∈ P → i ≤ j → j ∈ P) →
      (∀ i j, i ∈ Q → i ≤ j → j ∈ Q) → P.card ≤ Q.card → P ⊆ Q := by
    intro P Q hP hQ hle i hi
    by_contra hiQ
    have hsub : Q ⊆ P.erase i := by
      intro j hj
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · rintro rfl; exact hiQ hj
      · by_contra hjP
        have : j < i := by
          rcases lt_trichotomy j i with h | h | h
          · exact h
          · subst h; exact absurd hi hjP
          · exact absurd (hP i j hi h.le) hjP
        exact hiQ (hQ j i hj this.le)
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hi] at this
    have := Finset.card_pos.mpr ⟨i, hi⟩
    omega
  exact Finset.Subset.antisymm (key P Q hP hQ hc.le) (key Q P hQ hP hc.ge)

/-- The row positions of an actual cap are the row positions of the seats before the cut. -/
theorem OneTailActualCap.rows_val_eq_image {D : Diagram} (A : OneTailActualCap D w) :
    A.rows.map Fin.valEmbedding =
      (Finset.univ.filter (fun i : Fin (cellProfile D).1 =>
        rowPos (profileBetaDiagram (cellProfile D).2) i < w + 1)).image
        (rowPos (profileBetaDiagram (cellProfile D).2)) := by
  classical
  ext x
  simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    let i := A.rowEquiv.symm ⟨y, hy⟩
    have e := A.row_position i
    have hi : A.rowEquiv i = ⟨y, hy⟩ := A.rowEquiv.apply_symm_apply _
    rw [hi] at e
    exact ⟨i.val, i.property, e.symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(A.rowEquiv ⟨i, hi⟩).val, (A.rowEquiv ⟨i, hi⟩).property, ?_⟩
    exact A.row_position ⟨i, hi⟩

/-- The column positions of an actual cap are the column positions of the seats before the cut. -/
theorem OneTailActualCap.cols_val_eq_image {D : Diagram} (A : OneTailActualCap D w) :
    A.cols.map Fin.valEmbedding =
      (Finset.univ.filter (fun i : Fin (cellProfile D).1 =>
        rowPos (profileBetaDiagram (cellProfile D).2) i < w + 1)).image
        (colPos (profileBetaDiagram (cellProfile D).2)) := by
  classical
  ext x
  simp only [Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, hy, rfl⟩
    let i := A.colEquiv.symm ⟨y, hy⟩
    have e := A.col_position i
    have hi : A.colEquiv i = ⟨y, hy⟩ := A.colEquiv.apply_symm_apply _
    rw [hi] at e
    exact ⟨i.val, i.property, e.symm⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(A.colEquiv ⟨i, hi⟩).val, (A.colEquiv ⟨i, hi⟩).property, ?_⟩
    exact A.col_position ⟨i, hi⟩

/-- **A vanishing prefix balance is a physical square cut.**  If the actual cap of `D` has equal
numbers of rows and columns below `L ≤ w + 1`, and `D` has a physical square cut before
`w + 1`, then `D` has a physical square cut before `L`. -/
theorem physical_cut_of_bal {D : Diagram} (A : OneTailActualCap D w)
    (hc : HasPhysicalSquareCutBefore D (w + 1)) {L : ℕ} (hL : L ≤ w + 1)
    (hb : LastComponent.bal (A.rows.map Fin.valEmbedding) (A.cols.map Fin.valEmbedding) L = 0) :
    HasPhysicalSquareCutBefore D L := by
  classical
  let Bt := profileBetaDiagram (cellProfile D).2
  have hcut : ∀ i, rowPos Bt i < w + 1 ↔ colPos Bt i < w + 1 := hc
  let P : Finset (Fin (cellProfile D).1) := Finset.univ.filter fun i => rowPos Bt i < L
  let Q : Finset (Fin (cellProfile D).1) := Finset.univ.filter fun i => colPos Bt i < L
  have hcard : A.rows.card = A.cols.card := by
    have h1 := Fintype.card_congr A.rowEquiv
    have h2 := Fintype.card_congr A.colEquiv
    simp only [Fintype.card_coe] at h1 h2
    omega
  have hrow : (A.rows.map Fin.valEmbedding).filter (fun x => x < L) = P.image (rowPos Bt) := by
    rw [A.rows_val_eq_image, Finset.filter_image]
    congr 1
    ext i
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨Nat.lt_of_lt_of_le h hL, h⟩
  have hcol : (A.cols.map Fin.valEmbedding).filter (fun x => x < L) = Q.image (colPos Bt) := by
    rw [A.cols_val_eq_image, Finset.filter_image]
    congr 1
    ext i
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨(hcut i).mpr (Nat.lt_of_lt_of_le h hL), h⟩
  have hPQ : P.card = Q.card := by
    have hS := Finset.card_filter_add_card_filter_not
      (s := A.rows.map Fin.valEmbedding) (fun x => x < L)
    have hT := Finset.card_filter_add_card_filter_not
      (s := A.cols.map Fin.valEmbedding) (fun x => x < L)
    unfold LastComponent.bal at hb
    simp only [not_lt, Finset.card_map] at hS hT
    rw [hrow, Finset.card_image_of_injective _ (SkewCoframeRigidity.Coframe.rowPos_injective Bt)]
      at hS
    rw [hcol, Finset.card_image_of_injective _ (SkewCoframeRigidity.Coframe.colPos_injective Bt)]
      at hT
    omega
  have hPup : ∀ i j, i ∈ P → i ≤ j → j ∈ P := by
    intro i j hi hij
    simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hij.eq_or_lt with rfl | h
    · exact hi
    · have := (rowPos_lt_iff Bt j i).mpr h
      omega
  have hQup : ∀ i j, i ∈ Q → i ≤ j → j ∈ Q := by
    intro i j hi hij
    simp only [Q, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rcases hij.eq_or_lt with rfl | h
    · exact hi
    · have := (colPos_lt_iff Bt j i).mpr h
      omega
  have hEq := upper_sets_eq P Q hPup hQup hPQ
  intro i
  have := Finset.ext_iff.mp hEq i
  simpa only [P, Q, Finset.mem_filter, Finset.mem_univ, true_and] using this

set_option maxHeartbeats 1600000 in
-- The proof opens the cap flags of both readings in one context.
/-- **The forward source cap has a physical square cut after the first end component.**  The
first end component `[0, b]` of the native zero board ends where the forward cap is balanced: the
column replacement `0 ↦ t` of the cap lies inside it, so the cap has the prefix heights of the
zero board from `b` on. -/
theorem tts_split_forward_cut {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width)
    (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1)) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (b.toNat + 1) := by
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hD : IsConnectedSkew χ.D := hχ.1.1
  have hp2 : 2 ≤ χ.ω.period := by
    rw [← hω.1.period_toNat_cast]
    exact_mod_cast hχ.1.two_le_period
  have hWc : IsConnectedSkew χ.ω.W := hω.nonemptyMark.2.1
  obtain ⟨hsI, htC⟩ := tts_contacts_mem_flags hχ hW hHH hph ht hs0
  obtain ⟨hts, bb, aa, hfirst, hlast, hba, haw⟩ := ordinary_split_zero_components hWc hsI htC hnon
  have hs' : s ∈ ordinaryFullRows χ.ω.W := Finset.mem_insert_of_mem hsI
  have ht' : t ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_of_mem htC
  have h0' : (0 : ℤ) ∈ ordinaryFullCols χ.ω.W := Finset.mem_insert_self _ _
  have hb0 : 0 ≤ bb := hfirst.ordered
  have hwspan : (span χ.ω.W : ℤ) = (χ.ω.width : ℤ) := rfl
  have htb : t ≤ bb := by
    have h1 := ordinary_flag_height_pos hWc hb0 (by omega : bb < (span χ.ω.W : ℤ))
    have h2 := hfirst.after_zero
    rw [ordinary_deleted_height hs' ht'] at h2
    split_ifs at h2 <;> omega
  obtain ⟨a_s, b_t, ha, hb, hAo, hBo, hAc, hBc⟩ := two_tail_source_cap_flags hω hHH hp2 hD hph ht
    hNF A B
  let Cc : OneTailClosedFlags χ.ω.W χ.ω.width := OneTailClosedFlags.ofSpan χ.ω.W hWc rfl
  have hCr : ∀ x : Fin (χ.ω.width + 1), x ∈ Cc.rows ↔ 1 ≤ (x.val : ℤ) ∧ Xw χ.ω.W (x.val : ℤ) = 1 :=
    ofSpan_rows_mem (w := χ.ω.width) hWc rfl
  have hCc : ∀ x : Fin (χ.ω.width + 1), x ∈ Cc.cols ↔ (x.val : ℤ) < χ.ω.width ∧
      Yw χ.ω.W (x.val : ℤ) = 1 := ofSpan_cols_mem (w := χ.ω.width) hWc rfl
  obtain ⟨haA, hrA, hcA⟩ := hAo
  dsimp only [OneTailActualCap.physicalBoard] at hrA hcA
  have hArows : ∀ x : Fin (χ.ω.width + 1), x ∈ A.rows ↔
      x ≠ a_s ∧ 1 ≤ (x.val : ℤ) ∧ Xw χ.ω.W (x.val : ℤ) = 1 := by
    intro x
    have hr : A.rows = Cc.rows.erase a_s := hrA
    rw [hr, Finset.mem_erase, hCr x]
  have hAcols : ∀ x : Fin (χ.ω.width + 1), x ∈ A.cols ↔
      x ≠ 0 ∧ (x.val : ℤ) < χ.ω.width ∧ Yw χ.ω.W (x.val : ℤ) = 1 := by
    intro x
    have hc : A.cols = Cc.cols.erase 0 := hcA
    rw [hc, Finset.mem_erase, hCc x]
  have hXimg : (A.rows.map Fin.valEmbedding).image (fun x : ℕ => (x : ℤ)) =
      (ordinaryFullRows χ.ω.W).erase s := by
    ext z
    simp only [Finset.mem_image, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_erase]
    constructor
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hxa, h1, h2⟩ := (hArows x).mp hx
      have hxl := x.isLt
      refine ⟨?_, (mem_fullRows_iff hWc _).mpr ⟨h1, by omega, h2⟩⟩
      intro h
      apply hxa
      apply Fin.ext
      have : (a_s.val : ℤ) = s := ha
      omega
    · rintro ⟨hzs, hz⟩
      obtain ⟨h1, h2, h3⟩ := (mem_fullRows_iff hWc z).mp hz
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg (by omega)
      have hlt : z.toNat < χ.ω.width + 1 := by omega
      refine ⟨z.toNat, ⟨⟨z.toNat, hlt⟩, ?_, rfl⟩, hzn⟩
      rw [hArows]
      refine ⟨?_, by simpa [hzn] using h1, by simpa [hzn] using h3⟩
      intro h
      apply hzs
      have : (a_s.val : ℤ) = s := ha
      have : ((⟨z.toNat, hlt⟩ : Fin (χ.ω.width + 1)).val : ℤ) = a_s.val := by rw [h]
      simp only [hzn] at this
      omega
  have hYimg : (A.cols.map Fin.valEmbedding).image (fun x : ℕ => (x : ℤ)) =
      (ordinaryFullCols χ.ω.W).erase 0 := by
    ext z
    simp only [Finset.mem_image, Finset.mem_map, Fin.valEmbedding_apply, Finset.mem_erase]
    constructor
    · rintro ⟨n, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨hx0, h1, h2⟩ := (hAcols x).mp hx
      refine ⟨?_, (mem_fullCols_iff hWc _).mpr ⟨by positivity, h1, h2⟩⟩
      intro h
      apply hx0
      apply Fin.ext
      simpa using h
    · rintro ⟨hz0, hz⟩
      obtain ⟨h1, h2, h3⟩ := (mem_fullCols_iff hWc z).mp hz
      have hzn : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg h1
      have hlt : z.toNat < χ.ω.width + 1 := by omega
      refine ⟨z.toNat, ⟨⟨z.toNat, hlt⟩, ?_, rfl⟩, hzn⟩
      rw [hAcols]
      refine ⟨?_, by rw [hzn]; exact h2.trans_eq hwspan, by simpa [hzn] using h3⟩
      intro h
      apply hz0
      have : ((⟨z.toNat, hlt⟩ : Fin (χ.ω.width + 1)).val : ℤ) =
          ((0 : Fin (χ.ω.width + 1)).val : ℤ) := by rw [h]
      simp only [hzn, Fin.val_zero, Nat.cast_zero] at this
      exact this
  have hcardAB : (A.rows.map Fin.valEmbedding).card = (A.cols.map Fin.valEmbedding).card := by
    rw [Finset.card_map, Finset.card_map]
    exact A.physicalBoard.card_rows_eq_card_cols
  have hbalh : ∀ k : ℕ, LastComponent.bal (A.rows.map Fin.valEmbedding)
      (A.cols.map Fin.valEmbedding) k =
      SkewRibbonPeriod.height ((ordinaryFullRows χ.ω.W).erase s)
        ((ordinaryFullCols χ.ω.W).erase 0) ((k : ℤ) - 1) := fun k =>
    bal_eq_height _ _ _ _ hXimg.symm hYimg.symm hcardAB k
  have hb0 : 0 ≤ bb := hfirst.ordered
  refine ⟨bb, aa, hfirst, hlast, htb, hba, haw, ?_⟩
  refine physical_cut_of_bal A hcut (by omega) ?_
  rw [hbalh]
  have e := height_swap_zero hs' ht' h0' (k := bb) htb hb0
  have hn : (((bb.toNat + 1 : ℕ) : ℤ)) - 1 = bb := by omega
  rw [hn, e]
  exact hfirst.after_zero

set_option maxHeartbeats 1600000 in
-- The proof opens the cap flags of both readings in one context.
/-- **The turned source cap has a physical square cut after the reflected last end component.**
The last end component `[a, w]` of the native zero board reflects to the first end component
`[0, w - a]` of the turned zero board.  The column replacement of the turned cap lies at the
reflected `s`, which is at or beyond `w - a`, so the turned cap has the prefix heights of the zero
board there. -/
theorem tts_split_turned_cut {χ : Chart} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (A : OneTailActualCap (χ.ω.compose χ.D) χ.ω.width)
    (B : OneTailActualCap (rotate (χ.ω.compose χ.D)) χ.ω.width)
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D))
        (((χ.ω.width : ℤ) - a).toNat + 1) := by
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
  have haS : aa ≤ s := by
    have h1 := ordinary_flag_height_pos hWc (by omega : 0 ≤ aa - 1)
      (by omega : aa - 1 < (span χ.ω.W : ℤ))
    have h2 := hlast.before_zero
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
  have hheight : ∀ u : ℤ, 1 ≤ u → u ≤ s →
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
  refine ⟨bb, aa, hfirst, hlast, hbs.2, hba, haw, ?_⟩
  refine physical_cut_of_bal B hcutr (by omega) ?_
  rw [hbalh]
  have e := hheight aa (by omega) haS
  have hn : ((((χ.ω.width : ℤ) - aa).toNat + 1 : ℕ) : ℤ) - 1 = (χ.ω.width : ℤ) - aa := by omega
  rw [hn, e]
  exact hlast.before_zero

/-- **The mate has the end-component cut in both readings when the two end spans agree.**  If the
first end component of the native zero board is `[0, b]` and the last is `[w - b, w]`, then the
source and the connected mate of the same whole have a physical square cut before `b + 1` in both
readings. -/
theorem tts_split_mate_cuts {χ : Chart} {H : Diagram} {N : ℕ} {s t : ℤ}
    (hχ : χ.IsSourceMinimal (χ.ω.compose χ.D)) (hW : χ.ω.W.Nonempty) (hHH : χ.ω.case = .a)
    (hph : χ.ω.IsPhases s t) (ht : 0 < t) (hs0 : s < χ.ω.widthZ)
    (hnon : ¬ OrdinaryZeroSpans χ.ω.W s t) (hNF : span (χ.ω.compose χ.D) = N + 1)
    (hF : IsConnectedSkew (χ.ω.compose χ.D)) (hH : IsConnectedSkew H)
    (hs : cellSchur (χ.ω.compose χ.D) = cellSchur H)
    (hcut : HasPhysicalSquareCutBefore (χ.ω.compose χ.D) (χ.ω.width + 1))
    (hcutr : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (χ.ω.width + 1)) :
    ∃ b a : ℤ,
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        0 b ∧
      PlacedWeakComponent ((ordinaryFullRows χ.ω.W).erase s) ((ordinaryFullCols χ.ω.W).erase t)
        a (span χ.ω.W : ℤ) ∧ t ≤ b ∧ b < a ∧ a < (span χ.ω.W : ℤ) ∧
      (a = (χ.ω.width : ℤ) - b →
        HasPhysicalSquareCutBefore H (b.toNat + 1) ∧
          HasPhysicalSquareCutBefore (rotate H) (b.toNat + 1)) := by
  classical
  have hω : χ.ω.IsLegalNonempty := ⟨hχ.1.2.2.2, hW⟩
  have hspF : span (χ.ω.compose χ.D) = span χ.D * χ.ω.period.toNat + χ.ω.width := by
    have h := MarkedInner.span_compose hχ.1.1 hω.1
    rw [← hω.1.period_toNat_cast] at h
    exact_mod_cast h
  let A := OneTailActualCap.ofCut (χ.ω.compose χ.D) χ.ω.width hcut
  let B := OneTailActualCap.ofCut (rotate (χ.ω.compose χ.D)) χ.ω.width hcutr
  obtain ⟨b₁, a₁, hf₁, hl₁, htb, hba, haw, hc₁⟩ :=
    tts_split_forward_cut hχ hW hHH hph ht hs0 hnon hNF A B hcut
  obtain ⟨b₂, a₂, hf₂, hl₂, -, -, -, hc₂⟩ :=
    tts_split_turned_cut hχ hW hHH hph ht hs0 hnon hNF A B hcutr
  have e1 : b₂ = b₁ := placedWeak_last_unique hf₂ hf₁
  have e2 : a₂ = a₁ := placedWeak_first_unique hl₂ hl₁
  subst e1 e2
  refine ⟨b₂, a₂, hf₂, hl₂, htb, hba, haw, fun hab => ?_⟩
  have hw : (χ.ω.width : ℤ) = (span χ.ω.W : ℤ) := rfl
  have hb0 : 0 ≤ b₂ := hf₂.ordered
  have hc₂' : HasPhysicalSquareCutBefore (rotate (χ.ω.compose χ.D)) (b₂.toNat + 1) := by
    have e : ((χ.ω.width : ℤ) - a₂).toNat = b₂.toNat := by omega
    rwa [e] at hc₂
  have hL : b₂.toNat + 1 ≤ span (χ.ω.compose χ.D) := by
    have := Nat.zero_le (span χ.D * χ.ω.period.toNat)
    omega
  exact paired_physical_square_cut_of_whole hF hH hs hL hc₁ hc₂'

end MateCut

end SkewRestorationBash
