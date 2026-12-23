/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.RibbonLiveWindowNative
import SkewRestorationBash.Exit.RibbonLiveWindowOrder
import SkewRestorationBash.OrdinarySeatGeometry
import SkewRestorationBash.Exit.RibbonLiveWindowBeta

/-!
# Order of the whole proper flags

Row and column positions of a beta diagram are both strictly decreasing in the index, so the
paired lists are co-monotone, and for a connected diagram each column position is at most the
row position of the same index.
-/

namespace SkewRestorationBash

open SkewCoframeRigidity.Coframe (rowPos colPos rowPos_cast colPos_cast rowPos_sub_colPos)
open SkewCofactorIndependence SkewGluing

variable {n : ℕ}

theorem rowPos_lt_iff (D : BetaDiagram (n + 1)) (i j : Fin n) :
    rowPos D i < rowPos D j ↔ j < i := by
  have hi := rowPos_cast D i
  have hj := rowPos_cast D j
  constructor
  · intro h
    by_contra hn
    have : i ≤ j := not_lt.mp hn
    have h2 : D.row j.succ ≤ D.row i.succ :=
      D.row_strictAnti.antitone (Fin.succ_le_succ_iff.mpr this)
    omega
  · intro h
    have h2 : D.row i.succ < D.row j.succ := D.row_strictAnti (Fin.succ_lt_succ_iff.mpr h)
    omega

theorem colPos_lt_iff (D : BetaDiagram (n + 1)) (i j : Fin n) :
    colPos D i < colPos D j ↔ j < i := by
  have hi := colPos_cast D i
  have hj := colPos_cast D j
  constructor
  · intro h
    by_contra hn
    have : i ≤ j := not_lt.mp hn
    have h2 : D.col j.castSucc ≤ D.col i.castSucc :=
      D.col_strictAnti.antitone (Fin.castSucc_le_castSucc_iff.mpr this)
    omega
  · intro h
    have h2 : D.col i.castSucc < D.col j.castSucc :=
      D.col_strictAnti (Fin.castSucc_lt_castSucc_iff.mpr h)
    omega

/-- The paired position lists of a beta diagram are co-monotone. -/
theorem rowPos_lt_iff_colPos_lt (D : BetaDiagram (n + 1)) (i j : Fin n) :
    rowPos D i < rowPos D j ↔ colPos D i < colPos D j :=
  (rowPos_lt_iff D i j).trans (colPos_lt_iff D i j).symm

/-- For a connected diagram a column position is at most the row position of its index. -/
theorem colPos_le_rowPos (D : BetaDiagram (n + 1)) (hD : D.Connected) (i : Fin n) :
    colPos D i ≤ rowPos D i := by
  have he := hD.2 i.castSucc (by simp)
  change D.col i.castSucc ≤ D.row i.succ at he
  have hr := rowPos_sub_colPos D i i
  omega

section Beta

variable {k : ℕ}

/-- The descending beta diagram of ascending paired positions. -/
def liveBeta (R C : Fin k → ℕ) (hR : StrictMono R) (hC : StrictMono C)
    (hlt : ∀ j, C j < R j) : BetaDiagram k where
  row i := (R (Fin.rev i) : ℤ)
  col i := (C (Fin.rev i) : ℤ)
  row_strictAnti := fun a b hab => by
    have : R (Fin.rev b) < R (Fin.rev a) := hR (Fin.rev_lt_rev.mpr hab)
    simpa using this
  col_strictAnti := fun a b hab => by
    have : C (Fin.rev b) < C (Fin.rev a) := hC (Fin.rev_lt_rev.mpr hab)
    simpa using this
  row_nonempty := fun i => by exact_mod_cast hlt (Fin.rev i)

/-- The beta diagram of the window flags is connected when there is no interior cut. -/
theorem liveBeta_connected {w : ℕ} (R C : Fin k → ℕ) (hR : StrictMono R) (hC : StrictMono C)
    (hle : ∀ i, C i ≤ R i) (hw : ∀ i, R i ≤ w) (hw0 : 0 < w) (hk : 0 < k)
    (hno : ∀ L, 0 < L → L ≤ w → ¬ PairCut R C L) :
    (liveBeta R C hR hC (strict_overlap_of_no_cut hR hC hle hw hw0 hno).1).Connected := by
  refine ⟨hk, fun i hi => ?_⟩
  have hov := (strict_overlap_of_no_cut hR hC hle hw hw0 hno).2
  have := hov (Fin.rev ⟨i.val + 1, hi⟩) (Fin.rev i) (by
    simp only [Fin.val_rev]; omega)
  simpa [liveBeta] using this

end Beta

section Window

variable {n : ℕ}

/-- The window flags of a cut window are co-monotone and each column is at most its row. -/
theorem window_order_of_positions (D : Diagram) (hD : (cellProfile D).2.xi 0 = ((n + 1 : ℕ) : ℤ))
    {t d : ℕ} (s : Finset (Fin (cellProfile D).1)) (r c : ↥s ↪ Fin d)
    (hrv : ∀ i, t + (r i).val = (wholeProperRows (cellProfile D).2 hD i.val).val)
    (hcv : ∀ i, t + (c i).val = (wholeProperCols (cellProfile D).2 hD i.val).val) :
    (∀ i j, (r i).val < (r j).val ↔ (c i).val < (c j).val) ∧ (∀ i, (c i).val ≤ (r i).val) := by
  have hB := SkewAreaInduction.profileBetaDiagram_connected (cellProfile D).2
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · have h1 := (link'_embedding_positions D hD i.val).1
    have h2 := (link'_embedding_positions D hD j.val).1
    have h3 := (link'_embedding_positions D hD i.val).2
    have h4 := (link'_embedding_positions D hD j.val).2
    have := rowPos_lt_iff_colPos_lt (SkewAreaInduction.profileBetaDiagram (cellProfile D).2)
      i.val j.val
    have e1 := hrv i; have e2 := hrv j; have e3 := hcv i; have e4 := hcv j
    constructor <;> intro h <;> omega
  · have h1 := (link'_embedding_positions D hD i.val).1
    have h3 := (link'_embedding_positions D hD i.val).2
    have := colPos_le_rowPos (SkewAreaInduction.profileBetaDiagram (cellProfile D).2) hB i.val
    have e1 := hrv i; have e3 := hcv i
    omega

/-- A cut of the sorted lists is a cut of the window flags. -/
theorem squareCut_of_pairCut {s : Type*} [Fintype s] {m : ℕ} (σ : Fin (Fintype.card s) ≃ s)
    (r c : s → Fin m) (L : ℕ)
    (h : PairCut (fun j => (r (σ j)).val) (fun j => (c (σ j)).val) L) :
    HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := fun i => by
  obtain ⟨j, rfl⟩ := σ.surjective i
  exact h j

/-- A cut of sorted lists on any index type of the right cardinality is a cut of the window. -/
theorem squareCut_of_pairCut' {s : Type*} {k m : ℕ} (σ : Fin k ≃ s)
    (r c : s → Fin m) (L : ℕ)
    (h : PairCut (fun j => (r (σ j)).val) (fun j => (c (σ j)).val) L) :
    HasSquareCutBefore (fun i => (r i).val) (fun i => (c i).val) L := fun i => by
  obtain ⟨j, rfl⟩ := σ.surjective i
  exact h j

/-- The beta diagram of a live window: a connected beta diagram whose row and column entries are
the descending window flag positions. -/
theorem liveWindowBeta_exists {s : Type*} [Fintype s] [DecidableEq s] {w : ℕ}
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s SkewCoframeRigidity.Coframe.CohField)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (top bot : s)
    (hbot : c bot = 0) (htop : r top = Fin.last w) (hcorner : V bot top ≠ 0)
    (hord : ∀ i j, (r i).val < (r j).val ↔ (c i).val < (c j).val)
    (hle : ∀ i, (c i).val ≤ (r i).val) (hw0 : 0 < w) :
    ∃ (σ : Fin (Fintype.card s) ≃ s) (U : BetaDiagram (Fintype.card s)), U.Connected ∧
      (∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ)) ∧
      (∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) := by
  obtain ⟨σ, hR, hC⟩ := exists_sorted (fun i => (r i).val) (fun i => (c i).val)
    (fun a b h => r.injective (Fin.ext h)) hord
  have hno : ∀ L, 0 < L → L ≤ w →
      ¬ PairCut (fun j => (r (σ j)).val) (fun j => (c (σ j)).val) L := fun L h0 h1 hc =>
    no_square_cut_of_live_corner r c V hVA top bot hbot htop hcorner L h0 h1
      (squareCut_of_pairCut σ r c L hc)
  have hle' : ∀ j, (c (σ j)).val ≤ (r (σ j)).val := fun j => hle _
  have hw : ∀ j, (r (σ j)).val ≤ w := fun j => Nat.lt_succ_iff.mp (r (σ j)).isLt
  have hk : 0 < Fintype.card s := Fintype.card_pos_iff.mpr ⟨top⟩
  refine ⟨σ, liveBeta (fun j => (r (σ j)).val) (fun j => (c (σ j)).val) hR hC
    (strict_overlap_of_no_cut hR hC hle' hw hw0 hno).1,
    liveBeta_connected _ _ hR hC hle' hw hw0 hk hno, fun i => rfl, fun i => rfl⟩

/-- The live window beta diagram on `m + 1` indices, with the equivalence recorded. -/
theorem liveWindowBeta_exists' {s : Type*} [Fintype s] [DecidableEq s] {w m : ℕ}
    (hm : Fintype.card s = m + 1)
    (r c : s ↪ Fin (w + 1)) (V : Matrix s s SkewCoframeRigidity.Coframe.CohField)
    (hVA : V * (physicalRawMatrix (w + 1)).submatrix r c = 1) (top bot : s)
    (hbot : c bot = 0) (htop : r top = Fin.last w) (hcorner : V bot top ≠ 0)
    (hord : ∀ i j, (r i).val < (r j).val ↔ (c i).val < (c j).val)
    (hle : ∀ i, (c i).val ≤ (r i).val) (hw0 : 0 < w) :
    ∃ (σ : Fin (m + 1) ≃ s) (U : BetaDiagram (m + 1)), U.Connected ∧
      (∀ i, U.row i = ((r (σ (Fin.rev i))).val : ℤ)) ∧
      (∀ i, U.col i = ((c (σ (Fin.rev i))).val : ℤ)) ∧
      StrictMono (fun j => (r (σ j)).val) ∧ StrictMono (fun j => (c (σ j)).val) := by
  obtain ⟨σ, hR, hC⟩ := exists_sorted' hm (fun i => (r i).val) (fun i => (c i).val)
    (fun a b h => r.injective (Fin.ext h)) hord
  have hno : ∀ L, 0 < L → L ≤ w →
      ¬ PairCut (fun j => (r (σ j)).val) (fun j => (c (σ j)).val) L := fun L h0 h1 hc =>
    no_square_cut_of_live_corner r c V hVA top bot hbot htop hcorner L h0 h1
      (squareCut_of_pairCut' σ r c L hc)
  have hle' : ∀ j, (c (σ j)).val ≤ (r (σ j)).val := fun j => hle _
  have hw : ∀ j, (r (σ j)).val ≤ w := fun j => Nat.lt_succ_iff.mp (r (σ j)).isLt
  exact ⟨σ, liveBeta (fun j => (r (σ j)).val) (fun j => (c (σ j)).val) hR hC
    (strict_overlap_of_no_cut hR hC hle' hw hw0 hno).1,
    liveBeta_connected _ _ hR hC hle' hw hw0 (Nat.succ_pos m) hno, fun i => rfl, fun i => rfl,
    hR, hC⟩

end Window

end SkewRestorationBash
