/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-coframe-rigidity/lean/SkewCoframeRigidity/LastCut/Main.lean (the cited common cut window of the coframe paper)
import SkewCoframeRigidity.LastCut.Specification

/-!
# The last common cut

Formalizes `shields-2026-skew-coframe-rigidity.tex`, «The first differing coframe coefficient»
(`sec:fixed-caps`, `sc:last-common-cut`, `sc:last-cut-difference`).

For distinct normalized connected diagrams `A, B` of the same span, with `k₀` the first differing
flag position and `c < k₀` the last position before it at which the common height is one, the
first nonzero coefficient of `U_B - U_A` sits at the smaller `b` of the two first proper columns
after `c`: `ord_z (U_B / U_A - 1) = b`, and `c = b - 1`.

Sorry-free.
-/

namespace SkewCoframeRigidity.LastCut

open SkewCofactorIndependence SkewCoframeRigidity.RowCap SkewCoframeRigidity.Coframe

/-- The data of a common prefix of two diagrams at a position `c`: the first `v` proper rows and
columns of `A` and `B` are exactly those at most `c`, and they coincide. -/
structure PrefixData {n m : ℕ} (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1)) (c : ℤ)
    (v : ℕ) : Prop where
  v_le_n : v ≤ n
  v_le_m : v ≤ m
  colsA : ∀ l, l < n → (properCol A l ≤ c ↔ l < v)
  rowsA : ∀ l, l < n → (properRow A l ≤ c ↔ l < v)
  colsB : ∀ l, l < m → (properCol B l ≤ c ↔ l < v)
  rowsB : ∀ l, l < m → (properRow B l ≤ c ↔ l < v)
  agree_x : ∀ l, l < v → properRow A l = properRow B l
  agree_y : ∀ l, l < v → properCol A l = properCol B l

theorem PrefixData.symm {n m : ℕ} {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c : ℤ}
    {v : ℕ} (h : PrefixData A B c v) : PrefixData B A c v where
  v_le_n := h.v_le_m
  v_le_m := h.v_le_n
  colsA := h.colsB
  rowsA := h.rowsB
  colsB := h.colsA
  rowsB := h.rowsA
  agree_x l hl := (h.agree_x l hl).symm
  agree_y l hl := (h.agree_y l hl).symm

section Prefix

variable {n m : ℕ} (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))

/-- Two diagrams whose flags agree at all labels up to `c` and with height one at `c` share a
prefix of proper rows and columns. -/
theorem prefix_data (hA : A.Connected) (hB : B.Connected) (hNA : A.Normalized)
    (hNB : B.Normalized) (hM : A.row 0 = B.row 0) {c : ℕ} (hcM : (c : ℤ) < A.row 0)
    (hagree : ∀ k : ℕ, k ≤ c → (HasRow A k ↔ HasRow B k) ∧ (HasCol A k ↔ HasCol B k))
    (hhA : height A c = 1) : ∃ v, PrefixData A B c v := by
  have xA := (properArr A hA hNA).x_lt
  have yA := (properArr A hA hNA).y_lt
  have xB := (properArr B hB hNB).x_lt
  have yB := (properArr B hB hNB).y_lt
  have yposA := (properArr A hA hNA).y_pos
  have yposB := (properArr B hB hNB).y_pos
  have fA := (properArr A hA hNA).feas
  have fB := (properArr B hB hNB).feas
  have hcM' : (c : ℤ) < B.row 0 := hM ▸ hcM
  -- label sets
  have hsetC : ∀ q : ℤ, q ≤ c →
      ((∃ l, l < n ∧ properCol A l = q) ↔ (∃ l, l < m ∧ properCol B l = q)) := by
    intro q hq
    by_cases hq0 : q ≤ 0
    · constructor
      · rintro ⟨l, hl, rfl⟩; have := yposA l hl; simp only [properArr] at this; omega
      · rintro ⟨l, hl, rfl⟩; have := yposB l hl; simp only [properArr] at this; omega
    · have hqn : ((q.toNat : ℕ) : ℤ) = q := by omega
      have h1 := (hagree q.toNat (by omega)).2
      rw [hqn] at h1
      rw [hasCol_iff A hNA, hasCol_iff B hNB] at h1
      constructor
      · intro h; rcases h1.mp (Or.inr h) with h' | h'
        · omega
        · exact h'
      · intro h; rcases h1.mpr (Or.inr h) with h' | h'
        · omega
        · exact h'
  have hsetR : ∀ q : ℤ, q ≤ c →
      ((∃ l, l < n ∧ properRow A l = q) ↔ (∃ l, l < m ∧ properRow B l = q)) := by
    intro q hq
    by_cases hq0 : q ≤ 0
    · constructor
      · rintro ⟨l, hl, rfl⟩
        have := yposA l hl; have := fA l hl; simp only [properArr] at *; omega
      · rintro ⟨l, hl, rfl⟩
        have := yposB l hl; have := fB l hl; simp only [properArr] at *; omega
    · have hqn : ((q.toNat : ℕ) : ℤ) = q := by omega
      have h1 := (hagree q.toNat (by omega)).1
      rw [hqn] at h1
      rw [hasRow_iff A, hasRow_iff B] at h1
      constructor
      · intro h; rcases h1.mp (Or.inr h) with h' | h'
        · omega
        · exact h'
      · intro h; rcases h1.mpr (Or.inr h) with h' | h'
        · omega
        · exact h'
  obtain ⟨hcc, hag_c⟩ := agree_of_sets (f := properCol A) (f' := properCol B) yA yB hsetC
  obtain ⟨hcr, hag_r⟩ := agree_of_sets (f := properRow A) (f' := properRow B) xA xB hsetR
  have hh := height_eq A hNA (k := (c : ℤ)) (by positivity) hcM
  have hcnt : cntCol A c = cntRow A c := by omega
  have hvc : cnt (properCol A) n c = cntCol A c := rfl
  have hvr : cnt (properRow A) n c = cntRow A c := rfl
  refine ⟨cntCol A c, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact cnt_le _ _ _
  · rw [← hvc, hcc]; exact cnt_le _ _ _
  · intro l hl
    exact lt_cnt_iff yA (c : ℤ) hl
  · intro l hl
    have h1 := lt_cnt_iff xA (c : ℤ) hl
    have h2 : ((Finset.range n).filter fun l => (properArr A hA hNA).x l ≤ (c : ℤ)).card =
        cntCol A c := hcnt.symm
    rw [h2] at h1
    exact h1
  · intro l hl
    have h1 := lt_cnt_iff yB (c : ℤ) hl
    have h2 : ((Finset.range m).filter fun l => (properArr B hB hNB).y l ≤ (c : ℤ)).card =
        cntCol A c := hcc.symm.trans hvc
    rw [h2] at h1
    exact h1
  · intro l hl
    have h1 := lt_cnt_iff xB (c : ℤ) hl
    have h2 : ((Finset.range m).filter fun l => (properArr B hB hNB).x l ≤ (c : ℤ)).card =
        cntCol A c := (hcr.symm.trans hvr).trans hcnt.symm
    rw [h2] at h1
    exact h1
  · intro l hl
    exact hag_r l (by rw [hvr, ← hcnt]; exact hl)
  · intro l hl
    exact hag_c l (by rw [hvc]; exact hl)

end Prefix


section FirstColumn

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- The first proper column after `c` is the `v`-th proper column, where `v` columns lie at most
`c`; it is `⊤` when all `n` proper columns do. -/
lemma firstColAfter_eq (c : ℕ) {v : ℕ} (hv : v ≤ n)
    (hy : ∀ i j, i < j → j < n → properCol D i < properCol D j)
    (hc : ∀ l, l < n → (properCol D l ≤ c ↔ l < v)) :
    firstColAfter D c = if v < n then (((properCol D v).toNat : ℕ) : ℕ∞) else ⊤ := by
  unfold firstColAfter
  by_cases hvn : v < n
  · rw [ite_eq_left hvn]
    apply le_antisymm
    · have hlt : (c : ℤ) < properCol D v := by
        by_contra hle
        exact absurd ((hc v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
      have := Finset.inf_le (f := fun j : Fin n =>
        if (c : ℤ) < D.col j.castSucc then (((D.col j.castSucc).toNat : ℕ) : ℕ∞) else ⊤)
        (Finset.mem_univ (Fin.rev ⟨v, hvn⟩))
      beta_reduce at this
      have e : D.col (Fin.rev ⟨v, hvn⟩).castSucc = properCol D v := (properCol_fin D ⟨v, hvn⟩).symm
      rw [e, ite_eq_left hlt] at this
      exact this
    · apply Finset.le_inf
      intro j _
      split_ifs with hj
      · have hl := (Fin.rev j).isLt
        have e : properCol D (Fin.rev j).val = D.col j.castSucc := by
          rw [properCol_fin D (Fin.rev j), Fin.rev_rev]
        have h1 : ¬ (Fin.rev j).val < v := by
          intro hlt
          have := (hc _ hl).mpr hlt
          rw [e] at this
          omega
        have h2 : properCol D v ≤ properCol D (Fin.rev j).val := by
          rcases eq_or_lt_of_le (not_lt.mp h1) with h | h
          · rw [h]
          · exact (hy v _ h hl).le
        rw [e] at h2
        exact_mod_cast Int.toNat_le_toNat h2
      · exact le_top
  · rw [ite_eq_right hvn]
    apply top_unique
    apply Finset.le_inf
    intro j _
    split_ifs with hj
    · exfalso
      have hl := (Fin.rev j).isLt
      have e : properCol D (Fin.rev j).val = D.col j.castSucc := by
        rw [properCol_fin D (Fin.rev j), Fin.rev_rev]
      have := (hc _ hl).mpr (by omega)
      rw [e] at this
      omega
    · exact le_rfl

end FirstColumn


section Coefficients

variable {n m : ℕ} {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c : ℕ} {v : ℕ}

/-- The prefix `v` is a cut of the proper array of `A`. -/
lemma PrefixData.cut_left (P : PrefixData A B c v) (hA : A.Connected) (hNA : A.Normalized) :
    (properArr A hA hNA).toBlk.Cut v := by
  intro i j hi hj hjn
  have h1 : properRow A i ≤ c := (P.rowsA i (by have := P.v_le_n; omega)).mpr hi
  have h2 : ¬ properCol A j ≤ c := fun h => absurd ((P.colsA j hjn).mp h) (by omega)
  change properRow A i < properCol A j
  omega

lemma PrefixData.cut_right (P : PrefixData A B c v) (hB : B.Connected) (hNB : B.Normalized) :
    (properArr B hB hNB).toBlk.Cut v := P.symm.cut_left hB hNB

/-- The coefficients of the two physical coframes agree at the positions below `b`, when `b` is at
most the first proper column of either diagram after `c`. -/
theorem PrefixData.coeff_below (P : PrefixData A B c v) (hA : A.Connected) (hB : B.Connected)
    (hNA : A.Normalized) (hNB : B.Normalized) (b : ℕ)
    (hbA : ∀ l, l < n → (c : ℤ) < properCol A l → (b : ℤ) ≤ properCol A l)
    (hbB : ∀ l, l < m → (c : ℤ) < properCol B l → (b : ℤ) ≤ properCol B l) :
    ∀ k, k < b → (physCoframe A).coeff k = (physCoframe B).coeff k := by
  intro k hk
  by_cases hkc : k ≤ c
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [physCoframe_coeff_zero, physCoframe_coeff_zero]
    · by_cases hcolA : ∃ l, l < n ∧ properCol A l = k
      · obtain ⟨l, hl, hlk⟩ := hcolA
        have hlv : l < v := (P.colsA l hl).mp (by omega)
        have hlm : l < m := lt_of_lt_of_le hlv P.v_le_m
        have hBl : properCol B l = k := by rw [← P.agree_y l hlv]; exact hlk
        have e1 := physCoframe_coeff_col A hNA hl
        have e2 := physCoframe_coeff_col B hNB hlm
        rw [hlk, Int.toNat_natCast] at e1
        rw [hBl, Int.toNat_natCast] at e2
        rw [e1, e2]
        exact Blk.prefix_eq (A := (properArr A hA hNA).toBlk) (B := (properArr B hB hNB).toBlk)
          P.v_le_n P.v_le_m (P.cut_left hA hNA) (P.cut_right hB hNB)
          (fun i hi => P.agree_x i hi) (fun i hi => P.agree_y i hi)
          (properArr_solves A hA hNA) (properArr_solves B hB hNB) hlv
      · have hcolB : ¬ ∃ l, l < m ∧ properCol B l = k := by
          rintro ⟨l, hl, hlk⟩
          have hlv : l < v := (P.colsB l hl).mp (by omega)
          exact hcolA ⟨l, lt_of_lt_of_le hlv P.v_le_n, by rw [P.agree_y l hlv]; exact hlk⟩
        rw [physCoframe_coeff_of_not_col A hNA hk0 (fun l hl h => hcolA ⟨l, hl, h⟩),
          physCoframe_coeff_of_not_col B hNB hk0 (fun l hl h => hcolB ⟨l, hl, h⟩)]
  · have hk0 : 0 < k := by omega
    rw [physCoframe_coeff_of_not_col A hNA hk0 (fun l hl h => by
        have := hbA l hl (by omega); omega),
      physCoframe_coeff_of_not_col B hNB hk0 (fun l hl h => by
        have := hbB l hl (by omega); omega)]

end Coefficients


section BlockEnd

variable {n : ℕ} (D : BetaDiagram (n + 1))

/-- At the last row `w - 1` before a cut `w`, the boundary height is one. -/
lemma height_block_end (hD : D.Connected) (hN : D.Normalized) {w : ℕ} (hw0 : 0 < w) (hwn : w ≤ n)
    (hcut : (properArr D hD hN).toBlk.Cut w) : height D (properRow D (w - 1)) = 1 := by
  have xs := (properArr D hD hN).x_lt
  have ys := (properArr D hD hN).y_lt
  have fe := (properArr D hD hN).feas
  have hrow : cntRow D (properRow D (w - 1)) = w := by
    unfold cntRow
    have : (Finset.range n).filter (fun l => properRow D l ≤ properRow D (w - 1)) =
        Finset.range w := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hl, hle⟩
        by_contra hge
        have : properRow D (w - 1) < properRow D l := xs (w - 1) l (by omega) hl
        omega
      · intro hl
        refine ⟨by omega, ?_⟩
        rcases eq_or_lt_of_le (show l ≤ w - 1 by omega) with h | h
        · rw [h]
        · exact (xs l (w - 1) h (by omega)).le
    rw [this, Finset.card_range]
  have hcol : cntCol D (properRow D (w - 1)) = w := by
    unfold cntCol
    have : (Finset.range n).filter (fun l => properCol D l ≤ properRow D (w - 1)) =
        Finset.range w := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hl, hle⟩
        by_contra hge
        have := hcut (w - 1) l (by omega) (by omega) hl
        change properRow D (w - 1) < properCol D l at this
        omega
      · intro hl
        refine ⟨by omega, ?_⟩
        have h1 := fe l (by omega)
        change properCol D l ≤ properRow D l at h1
        rcases eq_or_lt_of_le (show l ≤ w - 1 by omega) with h | h
        · rw [h] at h1 ⊢; exact h1
        · have h3 : properRow D l < properRow D (w - 1) := xs l (w - 1) h (by omega)
          omega
    rw [this, Finset.card_range]
  have h0 : (0 : ℤ) ≤ properRow D (w - 1) := (properRow_pos D hD hN (by omega)).le
  rw [height_eq D hN h0 (properRow_lt_top D (by omega)), hrow, hcol]
  ring

end BlockEnd


section ForkSection

variable {n m : ℕ} {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c v : ℕ}

/-- When the next proper columns after the prefix coincide, the strict components that start there
give a fork (without distinctness). -/
theorem PrefixData.forkBase (P : PrefixData A B c v) (hA : A.Connected) (hB : B.Connected)
    (hNA : A.Normalized) (hNB : B.Normalized) (hvn : v < n) (hvm : v < m)
    (hy : properCol A v = properCol B v) :
    ∃ E E' : Component, ForkBase (properArr A hA hNA) (properArr B hB hNB) v (properCol A v)
      E E' := by
  obtain ⟨E, hE1, hE2, hE3⟩ := exists_block (properArr A hA hNA) hvn
  obtain ⟨E', hE1', hE2', hE3'⟩ := exists_block (properArr B hB hNB) hvm
  refine ⟨E, E', ?_⟩
  have hcv : (c : ℤ) < properCol A v := by
    by_contra hle
    exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
  exact
    { size_le := hE1
      size_le' := hE1'
      agree_x := fun i hi => P.agree_x i hi
      agree_y := fun i hi => P.agree_y i hi
      rows_lt := fun i hi => by
        have := (P.rowsA i (by have := P.v_le_n; omega)).mpr hi
        change properRow A i < properCol A v
        omega
      cut := hE2
      cut' := hE2'
      block_x := fun l hl => (hE3 l hl).1
      block_y := fun l hl => (hE3 l hl).2
      block_x' := fun l hl => by
        have := (hE3' l hl).1
        change properRow B (v + l) = properCol A v + _
        rw [hy]; exact this
      block_y' := fun l hl => by
        have := (hE3' l hl).2
        change properCol B (v + l) = properCol A v + _
        rw [hy]; exact this }


/-- The two strict components that start at a common first column are distinct: otherwise their
common end would be a position of height one after `c` and before the first difference. -/
theorem blocks_distinct (hA : A.Connected) (hB : B.Connected) (hNA : A.Normalized)
    (hNB : B.Normalized) (hM : A.row 0 = B.row 0) {k₀ : ℕ} (hk₀ : IsFirstDiff A B k₀)
    (hc : IsLastCut A B k₀ c) (P : PrefixData A B c v) {E E' : Component}
    (F : ForkBase (properArr A hA hNA) (properArr B hB hNB) v (properCol A v) E E')
    (hvn : v < n) : ¬ E.Same E' := by
  intro hsame
  obtain ⟨hsz, hblk⟩ := Component.same_blk hsame
  have hwn : v + (E.size + 1) ≤ n := F.size_le
  have hwm : v + (E.size + 1) ≤ m := by have := F.size_le'; omega
  have hcutA : (properArr A hA hNA).toBlk.Cut (v + (E.size + 1)) := F.cut
  have hcutB : (properArr B hB hNB).toBlk.Cut (v + (E.size + 1)) := by
    have h := F.cut'
    rwa [show v + (E'.size + 1) = v + (E.size + 1) by omega] at h
  generalize hw : v + (E.size + 1) = w at hwn hwm hcutA hcutB
  have hvw : v < w := by omega
  have xsA := (properArr A hA hNA).x_lt
  have xsB := (properArr B hB hNB).x_lt
  -- the two arrays agree on the first `w` entries
  have eqrows : ∀ l, l < w → properRow A l = properRow B l ∧ properCol A l = properCol B l := by
    intro l hl
    by_cases hlv : l < v
    · exact ⟨P.agree_x l hlv, P.agree_y l hlv⟩
    · have hl' : l - v < E.size + 1 := by omega
      have hlv' : v + (l - v) = l := by omega
      have e1 : properRow A (v + (l - v)) = properCol A v + E.blk.x (l - v) := F.block_x (l - v) hl'
      have e2 : properRow B (v + (l - v)) = properCol A v + E'.blk.x (l - v) :=
        F.block_x' (l - v) (by omega)
      have e3 : properCol A (v + (l - v)) = properCol A v + E.blk.y (l - v) := F.block_y (l - v) hl'
      have e4 : properCol B (v + (l - v)) = properCol A v + E'.blk.y (l - v) :=
        F.block_y' (l - v) (by omega)
      have e5 := (hblk (l - v) hl').1
      have e6 := (hblk (l - v) hl').2
      rw [hlv'] at e1 e2 e3 e4
      exact ⟨by omega, by omega⟩
  have hesame : properRow A (w - 1) = properRow B (w - 1) := (eqrows (w - 1) (by omega)).1
  have hhA : height A (properRow A (w - 1)) = 1 :=
    height_block_end A hA hNA (by omega) hwn hcutA
  have hhB : height B (properRow A (w - 1)) = 1 := by
    rw [hesame]; exact height_block_end B hB hNB (by omega) hwm hcutB
  have hcv : (c : ℤ) < properCol A v := by
    by_contra hle
    exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
  have hce : (c : ℤ) < properRow A (w - 1) := by
    have h1 := (properArr A hA hNA).feas v hvn
    change properCol A v ≤ properRow A v at h1
    rcases eq_or_lt_of_le (show v ≤ w - 1 by omega) with h | h
    · rw [← h]; omega
    · have : properRow A v < properRow A (w - 1) := xsA v (w - 1) h (by omega)
      omega
  have hpos : 0 < properRow A (w - 1) := by omega
  -- the flags agree up to the end of the block
  have hagree_e : ∀ k : ℕ, (k : ℤ) ≤ properRow A (w - 1) →
      (HasRow A k ↔ HasRow B k) ∧ (HasCol A k ↔ HasCol B k) := by
    intro k hk
    have hktop : (k : ℤ) < A.row 0 := lt_of_le_of_lt hk (properRow_lt_top A (by omega))
    constructor
    · rw [hasRow_iff A, hasRow_iff B]
      constructor
      · rintro (h | ⟨l, hl, hlk⟩)
        · omega
        · have hlw : l < w := by
            by_contra hge
            have : properRow A (w - 1) < properRow A l := xsA (w - 1) l (by omega) hl
            omega
          exact Or.inr ⟨l, by omega, by rw [← (eqrows l hlw).1]; exact hlk⟩
      · rintro (h | ⟨l, hl, hlk⟩)
        · omega
        · have hlw : l < w := by
            by_contra hge
            have : properRow B (w - 1) < properRow B l := xsB (w - 1) l (by omega) hl
            omega
          exact Or.inr ⟨l, by omega, by rw [(eqrows l hlw).1]; exact hlk⟩
    · rw [hasCol_iff A hNA, hasCol_iff B hNB]
      constructor
      · rintro (h | ⟨l, hl, hlk⟩)
        · exact Or.inl h
        · have hlw : l < w := by
            by_contra hge
            have : properRow A (w - 1) < properCol A l := hcutA (w - 1) l (by omega) (by omega) hl
            omega
          exact Or.inr ⟨l, by omega, by rw [← (eqrows l hlw).2]; exact hlk⟩
      · rintro (h | ⟨l, hl, hlk⟩)
        · exact Or.inl h
        · have hlw : l < w := by
            by_contra hge
            have : properRow B (w - 1) < properCol B l := hcutB (w - 1) l (by omega) (by omega) hl
            omega
          exact Or.inr ⟨l, by omega, by rw [(eqrows l hlw).2]; exact hlk⟩
  have hek : (properRow A (w - 1)).toNat < k₀ := by
    by_contra hge
    have h1 := hagree_e k₀ (by omega)
    rcases hk₀.1 with h | h
    · exact h h1.1
    · exact h h1.2
  have hcast : (((properRow A (w - 1)).toNat : ℕ) : ℤ) = properRow A (w - 1) := by omega
  exact hc.2.2 (properRow A (w - 1)).toNat (by omega) hek
    ⟨by rw [hcast]; exact hhA, by rw [hcast]; exact hhB⟩


/-- If the first proper column of `A` after `c` precedes every later column of `B`, the
coefficients of the coframes differ at it.

**Differs from the paper's route.** The paper concludes `[U_A]_b ≠ 0` from `sc:atlas`, which is
stated for the coherent coframe; here the physical coefficient is nonzero by the sorted-diagonal
Cramer numerator (`Arr.Solves.ne_zero`), so no passage from coherent to physical letters is
needed. -/
theorem PrefixData.coeff_ne_left (P : PrefixData A B c v) (hA : A.Connected)
    (hNA : A.Normalized) (hNB : B.Normalized) (hvn : v < n)
    (hB' : ∀ l, l < m → (c : ℤ) < properCol B l → properCol A v < properCol B l) :
    (physCoframe A).coeff (properCol A v).toNat ≠ (physCoframe B).coeff (properCol A v).toNat := by
  have hcv : (c : ℤ) < properCol A v := by
    by_contra hle
    exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
  rw [physCoframe_coeff_col A hNA hvn,
    physCoframe_coeff_of_not_col B hNB (by omega) (fun l hl h => by
      have := hB' l hl (by omega)
      omega)]
  exact (Arr.Solves.ne_zero (A := properArr A hA hNA) (properArr_solves A hA hNA) ⟨v, hvn⟩)

/-- At a fork of two diagrams the coefficients of the coframes differ at the common first column. -/
theorem PrefixData.coeff_ne_fork (_P : PrefixData A B c v) (hA : A.Connected) (hB : B.Connected)
    (hNA : A.Normalized) (hNB : B.Normalized) (hvn : v < n) (hvm : v < m)
    (hy : properCol A v = properCol B v) {E E' : Component}
    (F : Fork (properArr A hA hNA) (properArr B hB hNB) v (properCol A v) E E') :
    (physCoframe A).coeff (properCol A v).toNat ≠ (physCoframe B).coeff (properCol A v).toNat := by
  rw [physCoframe_coeff_col A hNA hvn, hy, physCoframe_coeff_col B hNB hvm]
  exact (F.coeff (properArr_solves A hA hNA) (properArr_solves B hB hNB)).2


/-- One side of the comparison: the first proper column of `A` after `c` precedes every later
column of `B`.  Below it the coefficients agree, and at it they differ. -/
theorem PrefixData.side (P : PrefixData A B c v) (hA : A.Connected) (hB : B.Connected)
    (hNA : A.Normalized) (hNB : B.Normalized) (hvn : v < n)
    (hB' : ∀ l, l < m → (c : ℤ) < properCol B l → properCol A v < properCol B l) :
    (∀ k, k < (properCol A v).toNat → (physCoframe A).coeff k = (physCoframe B).coeff k) ∧
      (physCoframe A).coeff (properCol A v).toNat ≠
        (physCoframe B).coeff (properCol A v).toNat := by
  have hcv : (c : ℤ) < properCol A v := by
    by_contra hle
    exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
  refine ⟨?_, P.coeff_ne_left hA hNA hNB hvn hB'⟩
  apply P.coeff_below hA hB hNA hNB
  · intro l hl hcl
    have hlv : ¬ l < v := fun h => by have := (P.colsA l hl).mpr h; omega
    have h1 : properCol A v ≤ properCol A l := by
      rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
      · rw [h]
      · exact (((properArr A hA hNA).y_lt v l h hl)).le
    omega
  · intro l hl hcl
    have := hB' l hl hcl
    omega


/-- The first differing coefficient (`sc:last-cut-difference`):
`[U_A - U_B]_b = -∑_{i=0}^{v} [U_A]_{y_i} (R_{b - y_i}(E) - R_{b - y_i}(E'))`, where `b` is the
common first column after the prefix, `y_0 = 0, y_1, …, y_v` are the prefix columns, and `E, E'` are
the strict components of `A, B` that start at `b`.  This is the identity `sc:last-cut-difference`
stated on the coefficients of the physical coframes; `last_common_cut` consumes the same identity
on solution lists (`ForkBase.coeff_sub`), so this statement has no consumer of its own. -/
theorem PrefixData.last_cut_difference (P : PrefixData A B c v) (hA : A.Connected)
    (hB : B.Connected) (hNA : A.Normalized) (hNB : B.Normalized) (hvn : v < n) (hvm : v < m)
    (hy : properCol A v = properCol B v) {E E' : Component}
    (F : ForkBase (properArr A hA hNA) (properArr B hB hNB) v (properCol A v) E E') :
    (physCoframe A).coeff (properCol A v).toNat - (physCoframe B).coeff (properCol A v).toNat =
      -∑ i ∈ Finset.range (v + 1), (physCoframe A).coeff (ypred (properCol A) i).toNat *
        (E.ratio (properCol A v - ypred (properCol A) i) -
          E'.ratio (properCol A v - ypred (properCol A) i)) := by
  have h := F.coeff_sub (properArr_solves A hA hNA) (properArr_solves B hB hNB)
  rw [physCoframe_coeff_col A hNA hvn, hy, physCoframe_coeff_col B hNB hvm, ← hy]
  refine h.trans ?_
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < v + 1 := Finset.mem_range.mp hi
  congr 1
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · simp [Blk.gpred, ypred, physCoframe_coeff_zero]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hjn : j < n := by have := P.v_le_n; omega
    have e : ypred (properCol A) (j + 1) = properCol A j := by simp [ypred]
    rw [e, physCoframe_coeff_col A hNA hjn]
    simp [Blk.gpred]

end ForkSection


section Order

open Polynomial

/-- If two polynomials with constant term one first differ at degree `b`, the first nonzero degree
of `V / U - 1` is `b`. -/
lemma order_ratio_sub_one (U V : K[X]) (hU : U.coeff 0 = 1) (b : ℕ)
    (h1 : ∀ k, k < b → U.coeff k = V.coeff k) (h2 : U.coeff b ≠ V.coeff b) :
    PowerSeries.order ((V : PowerSeries K) * (U : PowerSeries K)⁻¹ - 1) = (b : ℕ∞) := by
  have hc : PowerSeries.constantCoeff (U : PowerSeries K) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hU]
  have hmul : (U : PowerSeries K) * (U : PowerSeries K)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by rw [hc]; exact one_ne_zero)
  have e : (V : PowerSeries K) * (U : PowerSeries K)⁻¹ - 1 =
      ((V : PowerSeries K) - (U : PowerSeries K)) * (U : PowerSeries K)⁻¹ := by
    rw [sub_mul, hmul]
  have hinv : PowerSeries.order (U : PowerSeries K)⁻¹ = 0 := by
    have : PowerSeries.constantCoeff (U : PowerSeries K)⁻¹ ≠ 0 := by
      rw [PowerSeries.constantCoeff_inv, hc]; simp
    have h := (PowerSeries.order_eq_nat (φ := (U : PowerSeries K)⁻¹) (n := 0)).mpr
      ⟨by rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply], fun i hi => absurd hi (by omega)⟩
    exact_mod_cast h
  rw [e, PowerSeries.order_mul, hinv, add_zero]
  apply PowerSeries.order_eq_nat.mpr
  constructor
  · rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe]
    exact sub_ne_zero.mpr (Ne.symm h2)
  · intro i hi
    rw [map_sub, Polynomial.coeff_coe, Polynomial.coeff_coe, h1 i hi, sub_self]

end Order


section Theorem

variable {n m : ℕ}

/-- Flags of two diagrams with the same span cannot differ at a label of at least the span. -/
lemma flagsDiffer_lt (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hM : A.row 0 = B.row 0) {k : ℤ} (h : FlagsDiffer A B k) : k < A.row 0 := by
  by_contra hk
  push Not at hk
  have hrow : ∀ (D : BetaDiagram (n + 1)) (i : Fin (n + 1)), D.row i ≤ D.row 0 :=
    fun D i => D.row_strictAnti.antitone (Fin.zero_le i)
  have hrowB : ∀ i : Fin (m + 1), B.row i ≤ B.row 0 :=
    fun i => B.row_strictAnti.antitone (Fin.zero_le i)
  have hcolA : ∀ i, A.col i < A.row 0 := fun i => (A.row_nonempty i).trans_le (hrow A i)
  have hcolB : ∀ i, B.col i < B.row 0 := fun i => (B.row_nonempty i).trans_le (hrowB i)
  rcases h with h | h
  · apply h
    constructor
    · rintro ⟨i, hi⟩
      have := hrow A i
      exact ⟨0, by omega⟩
    · rintro ⟨i, hi⟩
      have := hrowB i
      exact ⟨0, by omega⟩
  · apply h
    constructor
    · rintro ⟨i, hi⟩
      have := hcolA i
      omega
    · rintro ⟨i, hi⟩
      have := hcolB i
      omega


section Window

variable {n m : ℕ} {A : BetaDiagram (n + 1)} {B : BetaDiagram (m + 1)} {c v : ℕ}

/-- A proper row of `A` above `c` is at least the first proper column of `A` after `c`. -/
lemma PrefixData.row_bound (P : PrefixData A B c v) (hA : A.Connected) (hNA : A.Normalized)
    {b : ℕ} (hbA : ∀ l, l < n → (c : ℤ) < properCol A l → (b : ℤ) ≤ properCol A l) :
    ∀ l, l < n → (c : ℤ) < properRow A l → (b : ℤ) ≤ properRow A l := by
  intro l hl hr
  have hlv : ¬ l < v := fun h => by have := (P.rowsA l hl).mpr h; omega
  have hc : (c : ℤ) < properCol A l := by
    by_contra hle
    exact hlv ((P.colsA l hl).mp (not_lt.mp hle))
  have h1 := hbA l hl hc
  have h2 := (properArr A hA hNA).feas l hl
  change properCol A l ≤ properRow A l at h2
  omega

/-- In the window `(c, b)` a normalized diagram has no flags, and its height stays one. -/
lemma window_empty (D : BetaDiagram (n + 1)) (hN : D.Normalized) {b : ℕ}
    (hcol : ∀ l, l < n → (c : ℤ) < properCol D l → (b : ℤ) ≤ properCol D l)
    (hrow : ∀ l, l < n → (c : ℤ) < properRow D l → (b : ℤ) ≤ properRow D l)
    (hcb : c + 1 < b) (htop : ((c : ℤ) + 1) < D.row 0) (hh : height D c = 1) :
    ¬ HasRow D ((c : ℤ) + 1) ∧ ¬ HasCol D ((c : ℤ) + 1) ∧ height D ((c : ℤ) + 1) = 1 := by
  have hctop : (c : ℤ) < D.row 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hasRow_iff D]
    rintro (h | ⟨l, hl, hlk⟩)
    · omega
    · have := hrow l hl (by omega)
      omega
  · rw [hasCol_iff D hN]
    rintro (h | ⟨l, hl, hlk⟩)
    · omega
    · have := hcol l hl (by omega)
      omega
  · have e1 := height_eq D hN (k := (c : ℤ)) (by positivity) hctop
    have e2 := height_eq D hN (k := (c : ℤ) + 1) (by positivity) htop
    have hc1 : cntCol D ((c : ℤ) + 1) = cntCol D c := by
      unfold cntCol
      congr 1
      apply Finset.filter_congr
      intro l hl
      have hl' := Finset.mem_range.mp hl
      constructor
      · intro h
        by_contra hnot
        have := hcol l hl' (by omega)
        omega
      · intro h; omega
    have hr1 : cntRow D ((c : ℤ) + 1) = cntRow D c := by
      unfold cntRow
      congr 1
      apply Finset.filter_congr
      intro l hl
      have hl' := Finset.mem_range.mp hl
      constructor
      · intro h
        by_contra hnot
        have := hrow l hl' (by omega)
        omega
      · intro h; omega
    rw [e2, hc1, hr1, ← e1]
    exact hh

/-- The first proper column after the last common cut is at most `c + 1`: otherwise the position
`c + 1` has no flags and height one on both sides, contradicting the maximality of `c`. -/
theorem PrefixData.le_succ (P : PrefixData A B c v) (hA : A.Connected) (hB : B.Connected)
    (hNA : A.Normalized) (hNB : B.Normalized) (hM : A.row 0 = B.row 0) {k₀ : ℕ}
    (hk₀ : IsFirstDiff A B k₀) (hc : IsLastCut A B k₀ c) (hk0M : (k₀ : ℤ) < A.row 0) {b : ℕ}
    (hbA : ∀ l, l < n → (c : ℤ) < properCol A l → (b : ℤ) ≤ properCol A l)
    (hbB : ∀ l, l < m → (c : ℤ) < properCol B l → (b : ℤ) ≤ properCol B l) :
    b ≤ c + 1 := by
  by_contra hlt
  push Not at hlt
  have htopA : ((c : ℤ) + 1) < A.row 0 := by have := hc.1; omega
  have htopB : ((c : ℤ) + 1) < B.row 0 := by rw [← hM]; exact htopA
  obtain ⟨a1, a2, a3⟩ := window_empty A hNA hbA (P.row_bound hA hNA hbA) hlt htopA hc.2.1.1
  obtain ⟨b1, b2, b3⟩ := window_empty B hNB hbB (P.symm.row_bound hB hNB hbB) hlt htopB
    hc.2.1.2
  have hk1 : c + 1 < k₀ := by
    by_contra hge
    have hk : k₀ = c + 1 := by have := hc.1; omega
    have := hk₀.1
    rw [hk] at this
    push_cast at this
    rcases this with h | h
    · exact h ⟨fun x => (a1 x).elim, fun x => (b1 x).elim⟩
    · exact h ⟨fun x => (a2 x).elim, fun x => (b2 x).elim⟩
  exact hc.2.2 (c + 1) (by omega) hk1 ⟨by simpa using a3, by simpa using b3⟩

end Window

/-- **Last common cut** (`sc:last-common-cut`).  Let `A, B` be normalized connected
diagrams of the same span, `k₀` their first differing flag position and `c < k₀` the last position
before it at which the common height is one.  If `b` is the smaller of the two first proper
columns after `c` (`⊤` when a diagram has none), then `b` is finite, `ord_z (U_B / U_A - 1) = b`
and `c = b - 1` (stated as `cutColumn A B c = c + 1`).

The cut is exposed through `IsFirstDiff`, `IsLastCut`, `cutColumn` and their characterizations
(`exists_isFirstDiff`, `exists_isLastCut`, `cutColumn_spec`).

Equal span cannot be dropped: the rows of lengths two and three (`X = {2}` and `X = {3}`, `Y = {0}`)
have `k₀ = 2`, `c = 1` and no proper column, so `cutColumn = ⊤`.  Connectedness cannot be dropped
from the last conjunct: `X = {3, 1}`, `Y = {2, 0}` against the row of length three has `k₀ = 1`,
`c = 0` and first proper column `2 ≠ c + 1`.  The two diagrams may have different row counts. -/
theorem last_common_cut (A : BetaDiagram (n + 1)) (B : BetaDiagram (m + 1))
    (hA : A.Connected) (hB : B.Connected) (hNA : A.Normalized) (hNB : B.Normalized)
    (hspan : span A = span B) {k₀ c : ℕ} (hk₀ : IsFirstDiff A B k₀) (hc : IsLastCut A B k₀ c) :
    cutColumn A B c ≠ ⊤ ∧
      PowerSeries.order ((physCoframe B : PowerSeries K) * (physCoframe A : PowerSeries K)⁻¹ - 1) =
        cutColumn A B c ∧ cutColumn A B c = ((c + 1 : ℕ) : ℕ∞) := by
  classical
  have hM : A.row 0 = B.row 0 := by
    have h1 := span_cast A
    have h2 := span_cast B
    have h3 := A.largestLabel_pos
    have h4 := B.largestLabel_pos
    simp only [BetaDiagram.largestLabel, normalized_last hNA, normalized_last hNB,
      sub_zero] at h1 h2
    rw [hspan] at h1
    omega
  have hk0M : (k₀ : ℤ) < A.row 0 := flagsDiffer_lt A B hM hk₀.1
  have hcM : (c : ℤ) < A.row 0 := by have := hc.1; omega
  have hagree : ∀ k : ℕ, k ≤ c → (HasRow A k ↔ HasRow B k) ∧ (HasCol A k ↔ HasCol B k) := by
    intro k hk
    have := hk₀.2 k (by have := hc.1; omega)
    unfold FlagsDiffer at this
    push Not at this
    exact this
  obtain ⟨v, P⟩ := prefix_data A B hA hB hNA hNB hM hcM hagree hc.2.1.1
  have yA := (properArr A hA hNA).y_lt
  have yB := (properArr B hB hNB).y_lt
  have hfA := firstColAfter_eq A c P.v_le_n yA P.colsA
  have hfB := firstColAfter_eq B c P.v_le_m yB P.colsB
  have yposA := (properArr A hA hNA).y_pos
  have yposB := (properArr B hB hNB).y_pos
  suffices key : ∃ b : ℕ, cutColumn A B c = (b : ℕ∞) ∧
      (∀ k, k < b → (physCoframe A).coeff k = (physCoframe B).coeff k) ∧
      (physCoframe A).coeff b ≠ (physCoframe B).coeff b by
    obtain ⟨b, hb, h1, h2⟩ := key
    refine ⟨by rw [hb]; exact ENat.natCast_ne_top b, ?_, ?_⟩
    · rw [hb]
      exact order_ratio_sub_one _ _ (physCoframe_coeff_zero A) b h1 h2
    · obtain ⟨hbA, hbB, hex⟩ := cutColumn_spec hb
      have hcb : c < b := by
        rcases hex with ⟨l, -, hl, he⟩ | ⟨l, -, hl, he⟩ <;> omega
      have := P.le_succ hA hB hNA hNB hM hk₀ hc hk0M hbA hbB
      rw [hb]
      have : c + 1 = b := by omega
      rw [this]
  have hmin : ∀ (a b : ℤ), a < b → min (((a.toNat : ℕ) : ℕ∞)) (((b.toNat : ℕ) : ℕ∞)) =
      ((a.toNat : ℕ) : ℕ∞) := by
    intro a b hab
    exact min_eq_left (by exact_mod_cast Int.toNat_le_toNat hab.le)
  by_cases hvn : v < n
  · have hcA : (c : ℤ) < properCol A v := by
      by_contra hle
      exact absurd ((P.colsA v hvn).mp (not_lt.mp hle)) (lt_irrefl v)
    by_cases hvm : v < m
    · have hcB : (c : ℤ) < properCol B v := by
        by_contra hle
        exact absurd ((P.colsB v hvm).mp (not_lt.mp hle)) (lt_irrefl v)
      rcases lt_trichotomy (properCol A v) (properCol B v) with hlt | heq | hgt
      · obtain ⟨h1, h2⟩ := P.side hA hB hNA hNB hvn (fun l hl hcl => by
          have hlv : ¬ l < v := fun h => by have := (P.colsB l hl).mpr h; omega
          have : properCol B v ≤ properCol B l := by
            rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
            · rw [h]
            · exact (yB v l h hl).le
          omega)
        refine ⟨_, ?_, h1, h2⟩
        rw [cutColumn, hfA, hfB, ite_eq_left hvn, ite_eq_left hvm]
        exact hmin _ _ hlt
      · obtain ⟨E, E', hF⟩ := P.forkBase hA hB hNA hNB hvn hvm heq
        have hne := blocks_distinct hA hB hNA hNB hM hk₀ hc P hF hvn
        refine ⟨(properCol A v).toNat, ?_, ?_, P.coeff_ne_fork hA hB hNA hNB hvn hvm heq
          { toForkBase := hF, ne := hne }⟩
        · rw [cutColumn, hfA, hfB, ite_eq_left hvn, ite_eq_left hvm, heq]
          exact min_self _
        · apply P.coeff_below hA hB hNA hNB
          · intro l hl hcl
            have hlv : ¬ l < v := fun h => by have := (P.colsA l hl).mpr h; omega
            have h1 : properCol A v ≤ properCol A l := by
              rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
              · rw [h]
              · exact (yA v l h hl).le
            omega
          · intro l hl hcl
            have hlv : ¬ l < v := fun h => by have := (P.colsB l hl).mpr h; omega
            have h1 : properCol B v ≤ properCol B l := by
              rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
              · rw [h]
              · exact (yB v l h hl).le
            omega
      · obtain ⟨h1, h2⟩ := P.symm.side hB hA hNB hNA hvm (fun l hl hcl => by
          have hlv : ¬ l < v := fun h => by have := (P.colsA l hl).mpr h; omega
          have : properCol A v ≤ properCol A l := by
            rcases eq_or_lt_of_le (show v ≤ l by omega) with h | h
            · rw [h]
            · exact (yA v l h hl).le
          omega)
        refine ⟨_, ?_, fun k hk => (h1 k hk).symm, h2.symm⟩
        rw [cutColumn, hfA, hfB, ite_eq_left hvn, ite_eq_left hvm, min_comm]
        exact hmin _ _ hgt
    · obtain ⟨h1, h2⟩ := P.side hA hB hNA hNB hvn (fun l hl hcl => by
        have := (P.colsB l hl).mpr (by omega)
        omega)
      refine ⟨_, ?_, h1, h2⟩
      rw [cutColumn, hfA, hfB, ite_eq_left hvn, ite_eq_right hvm]
      exact min_top_right _
  · by_cases hvm : v < m
    · obtain ⟨h1, h2⟩ := P.symm.side hB hA hNB hNA hvm (fun l hl hcl => by
        have := (P.colsA l hl).mpr (by omega)
        omega)
      refine ⟨_, ?_, fun k hk => (h1 k hk).symm, h2.symm⟩
      rw [cutColumn, hfA, hfB, ite_eq_right hvn, ite_eq_left hvm]
      exact min_top_left _
    · exfalso
      have hnv : n = v := le_antisymm (by omega) P.v_le_n
      have hmv : m = v := le_antisymm (by omega) P.v_le_m
      have hrows : ∀ k : ℤ, HasRow A k ↔ HasRow B k := by
        intro k
        rw [hasRow_iff A, hasRow_iff B, hM]
        constructor
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [← P.agree_x l (by omega)]; exact hlk⟩
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [P.agree_x l (by omega)]; exact hlk⟩
      have hcols : ∀ k : ℤ, HasCol A k ↔ HasCol B k := by
        intro k
        rw [hasCol_iff A hNA, hasCol_iff B hNB]
        constructor
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [← P.agree_y l (by omega)]; exact hlk⟩
        · rintro (h | ⟨l, hl, hlk⟩)
          · exact Or.inl h
          · exact Or.inr ⟨l, by omega, by rw [P.agree_y l (by omega)]; exact hlk⟩
      rcases hk₀.1 with h | h
      · exact h (hrows _)
      · exact h (hcols _)

end Theorem

end SkewCoframeRigidity.LastCut
