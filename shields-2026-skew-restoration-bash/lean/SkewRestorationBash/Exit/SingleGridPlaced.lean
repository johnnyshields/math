/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.SingleGridLists
import SkewRestorationBash.Exit.SingleBoardDD
import SkewRestorationBash.LeastCrossing

/-!
# What a placed component says about the proper lists

A placed positive component of a normalized board fixes the proper row and column values in the
window between its two square cuts, and puts the same indices on both sides of each cut.
-/

namespace SkewRestorationBash

namespace HeadCoeff

open SkewGluing SkewAreaInduction SkewCofactorIndependence SkewCoframeRigidity Bridge

/-- `PlacedPositiveComponent` with the block `E` named. -/
def PlacedWith {n m : ℕ} (D : BetaDiagram (n + 1)) (q t : ℕ) (E : BetaDiagram (m + 1)) : Prop :=
  E.Connected ∧ IsNorm E ∧ t = q + Coframe.span E ∧
    HasSquareCutBefore (Coframe.rowPos D) (Coframe.colPos D) q ∧
    HasSquareCutBefore (Coframe.rowPos D) (Coframe.colPos D) (t + 1) ∧
    ∃ e : Fin (m + 1) ≃ {j : Fin n // q ≤ Coframe.colPos D j ∧ Coframe.colPos D j ≤ q + Coframe.span E},
      (∀ i, (Coframe.rowPos D (e i).val : ℤ) = q + E.row i) ∧
      (∀ i, (Coframe.colPos D (e i).val : ℤ) = q + E.col i)

theorem placedPositiveComponent_iff {n : ℕ} (D : BetaDiagram (n + 1)) (q t : ℕ) :
    PlacedPositiveComponent D q t ↔ ∃ (m : ℕ) (E : BetaDiagram (m + 1)), PlacedWith D q t E :=
  Iff.rfl

theorem placed_values {n m : ℕ} (D : BetaDiagram (n + 1)) (hDn : IsNorm D) (q t : ℕ)
    (E : BetaDiagram (m + 1)) (h : PlacedWith D q t E) :
    (∀ i : Fin n, (t : ℤ) < D.row i.succ ↔ (t : ℤ) < D.col i.castSucc) ∧
      (∀ i : Fin n, D.row i.succ < q ↔ D.col i.castSucc < q) ∧
      (∀ x : ℤ, q ≤ x → x ≤ t → ((∃ i : Fin n, D.row i.succ = x) ↔ ∃ j, x = q + E.row j)) ∧
      (∀ x : ℤ, q ≤ x → x ≤ t → ((∃ i : Fin n, D.col i.castSucc = x) ↔ ∃ j, x = q + E.col j)) := by
  obtain ⟨hc, hn, ht, hq, ht1, e, he1, he2⟩ := h
  have hR : ∀ i : Fin n, (Coframe.rowPos D i : ℤ) = D.row i.succ := fun i => (Coframe.row_succ_eq D hDn i).symm
  have hC : ∀ i : Fin n, (Coframe.colPos D i : ℤ) = D.col i.castSucc :=
    fun i => (Coframe.col_castSucc_eq D hDn i).symm
  have key : ∀ L : ℕ, HasSquareCutBefore (Coframe.rowPos D) (Coframe.colPos D) L →
      ∀ i : Fin n, D.row i.succ < (L : ℤ) ↔ D.col i.castSucc < (L : ℤ) := by
    intro L hL i
    have := hL i
    rw [← Nat.cast_lt (α := ℤ), hR i, ← Nat.cast_lt (α := ℤ), hC i] at this
    exact this
  have kq := key q hq
  have kt := key (t + 1) ht1
  push_cast at kt
  refine ⟨fun i => ?_, kq, ?_, ?_⟩
  · have := kt i
    constructor <;> intro h1 <;> by_contra h2 <;> push Not at h2
    · exact absurd (this.mpr (by omega)) (by omega)
    · exact absurd (this.mp (by omega)) (by omega)
  · intro x hxq hxt
    constructor
    · rintro ⟨i, hi⟩
      have h1 : ¬ D.row i.succ < (q : ℤ) := by omega
      have h2 : D.row i.succ < (t : ℤ) + 1 := by omega
      have h3 := (kq i).not.mp h1
      have h4 := (kt i).mp h2
      have hmem : q ≤ Coframe.colPos D i ∧ Coframe.colPos D i ≤ q + Coframe.span E := by
        have := hC i
        have := ht
        constructor <;> omega
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hmem⟩
      refine ⟨j, ?_⟩
      have := he1 j
      rw [hj] at this
      simp only at this
      rw [← hi, ← hR i]
      exact this
    · rintro ⟨j, rfl⟩
      exact ⟨(e j).val, by rw [← hR, he1]⟩
  · intro x hxq hxt
    constructor
    · rintro ⟨i, hi⟩
      have hmem : q ≤ Coframe.colPos D i ∧ Coframe.colPos D i ≤ q + Coframe.span E := by
        have := hC i
        have := ht
        constructor <;> omega
      obtain ⟨j, hj⟩ := e.surjective ⟨i, hmem⟩
      refine ⟨j, ?_⟩
      have := he2 j
      rw [hj] at this
      simp only at this
      rw [← hi, ← hC i]
      exact this
    · rintro ⟨j, rfl⟩
      exact ⟨(e j).val, by rw [← hC, he2]⟩

open Matrix in
theorem colSeq_nonneg {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) (t : ℕ) (ht : t < n + 1) :
    0 ≤ colSeq D t := by
  rw [colSeq_apply D t ht]
  have := D.col_strictAnti.antitone (show (⟨n - t, by omega⟩ : Fin (n + 1)) ≤ Fin.last n from
    Fin.le_last _)
  have h0 : D.col (Fin.last n) = 0 := hD
  omega

theorem rowSeq_nonneg {n : ℕ} (D : BetaDiagram (n + 1)) (hD : IsNorm D) (t : ℕ) (ht : t < n + 1) :
    0 ≤ rowSeq D t := by
  have := colSeq_lt_rowSeq D ht
  have := colSeq_nonneg D hD t ht
  omega

theorem rowSeq_mem_range {n : ℕ} (D : BetaDiagram (n + 1)) (x : ℤ) :
    (∃ j : Fin (n + 1), x = D.row j) ↔ ∃ j : Fin (n + 1), x = rowSeq D j := by
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨n - j.val, by omega⟩, ?_⟩
    rw [rowSeq_apply D _ (by omega)]
    congr 1; apply Fin.ext; simp; omega
  · rintro ⟨j, rfl⟩
    exact ⟨_, by rw [rowSeq_apply D _ j.isLt]⟩

theorem colSeq_mem_range {n : ℕ} (D : BetaDiagram (n + 1)) (x : ℤ) :
    (∃ j : Fin (n + 1), x = D.col j) ↔ ∃ j : Fin (n + 1), x = colSeq D j := by
  constructor
  · rintro ⟨j, rfl⟩
    refine ⟨⟨n - j.val, by omega⟩, ?_⟩
    rw [colSeq_apply D _ (by omega)]
    congr 1; apply Fin.ext; simp; omega
  · rintro ⟨j, rfl⟩
    exact ⟨_, by rw [colSeq_apply D _ j.isLt]⟩

open Matrix in
/-- **The grid end of a placed component.**  The proper lists of a normalized board in which a
connected component is placed between two square cuts, with the values below the first cut those of
a context board, form a `GridEnd`. -/
theorem GridEnd.of_placed {n k m : ℕ} (D : BetaDiagram (n + 1)) (hDn : IsNorm D) (q t : ℕ)
    (E : BetaDiagram (m + 1)) (hpl : PlacedWith D q t E) (K : BetaDiagram (k + 1)) (hK : IsNorm K)
    (hK0 : K.row 0 = q)
    (hctxR : ∀ x : ℤ, x < q → ((∃ i : Fin n, D.row i.succ = x) ↔ ∃ i : Fin k, x = rowSeq K i))
    (hctxC : ∀ x : ℤ, x < q →
      ((∃ i : Fin n, D.col i.castSucc = x) ↔ ∃ i : Fin k, x = colSeq K (i + 1)))
    (hCpos : ∀ j : Fin n, 0 < D.col j.castSucc)
    (hdet : (jtMatrix (fun i : Fin n => D.row i.succ) fun i : Fin n => D.col i.castSucc).det ≠ 0)
    (hκK : (jtMatrix (fun i : Fin k => rowSeq K (Fin.rev i : Fin k))
      fun i : Fin k => colSeq K ((Fin.rev i : Fin k) + 1)).det ≠ 0) :
    ∃ (p : ℕ) (h : p + (k + (m + 1)) = n),
      GridEnd (fun i : Fin (p + (k + (m + 1))) => D.row (Fin.cast h i).succ)
        (fun i : Fin (p + (k + (m + 1))) => D.col (Fin.cast h i).castSucc)
        (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
        (fun i : Fin (m + 1) => rowSeq E i) (fun j : Fin (m + 1) => colSeq E j) (K.row 0) := by
  have hc : E.Connected := hpl.1
  have hn : IsNorm E := hpl.2.1
  have ht : t = q + Coframe.span E := hpl.2.2.1
  obtain ⟨hcut, hcutq, hrowb, hcolb⟩ := placed_values D hDn q t E hpl
  have hK0' : K.row 0 = (q : ℤ) := hK0
  have hRK : StrictMono fun i : Fin k => rowSeq K i := fun a b hab =>
    rowSeq_lt K (Fin.lt_def.mp hab) (by omega)
  have hCK : StrictMono fun i : Fin k => colSeq K (i + 1) := fun a b hab =>
    colSeq_lt K (by have := Fin.lt_def.mp hab; omega) (by omega)
  have hRB : StrictMono fun i : Fin (m + 1) => rowSeq E i := fun a b hab =>
    rowSeq_lt E (Fin.lt_def.mp hab) b.isLt
  have hCB : StrictMono fun i : Fin (m + 1) => colSeq E i := fun a b hab =>
    colSeq_lt E (Fin.lt_def.mp hab) b.isLt
  have hrowtop : ∀ i : Fin k, rowSeq K i < K.row 0 := fun i => by
    have h1 := rowSeq_lt K (show (i : ℕ) < k by omega) (by omega)
    have h2 : rowSeq K k = K.row 0 := by
      rw [rowSeq_apply K k (by omega)]; congr 1; apply Fin.ext; simp
    omega
  have hcoltop : ∀ i : Fin k, colSeq K (i + 1) < K.row 0 := fun i => by
    have h1 := colSeq_lt_rowSeq K (show (i : ℕ) + 1 < k + 1 by omega)
    have h2 : rowSeq K ((i : ℕ) + 1) ≤ rowSeq K k := by
      rcases Nat.lt_or_ge ((i : ℕ) + 1) k with h | h
      · exact (rowSeq_lt K h (by omega)).le
      · have : (i : ℕ) + 1 = k := by omega
        rw [this]
    have h3 : rowSeq K k = K.row 0 := by
      rw [rowSeq_apply K k (by omega)]; congr 1; apply Fin.ext; simp
    omega
  have hI : StrictAnti fun i : Fin n => D.row i.succ :=
    D.row_strictAnti.comp_strictMono (Fin.strictMono_succ)
  have hC : StrictAnti fun i : Fin n => D.col i.castSucc :=
    D.col_strictAnti.comp_strictMono (Fin.strictMono_castSucc)
  have hrowle : ∀ j : Fin (m + 1), rowSeq E j ≤ (Coframe.span E : ℤ) := fun j => by
    rw [rowSeq_apply E j j.isLt, ← Coframe.row_zero_eq E hn]
    exact E.row_strictAnti.antitone (Fin.zero_le _)
  have hcolle : ∀ j : Fin (m + 1), colSeq E j ≤ (Coframe.span E : ℤ) := fun j => by
    have := colSeq_lt_rowSeq E j.isLt
    have := hrowle j
    omega
  have hqt : (q : ℤ) ≤ t := by omega
  have hrowRange : ∀ x : ℤ, (∃ i : Fin n, D.row i.succ = x ∧ x ≤ t) ↔
      x ∈ Set.range (fun i : Fin k => rowSeq K i) ∪
        Set.range fun j : Fin (m + 1) => K.row 0 + rowSeq E j := by
    intro x
    simp only [Set.mem_union, Set.mem_range]
    by_cases hx : x < q
    · have hnb : ¬ ∃ j : Fin (m + 1), K.row 0 + rowSeq E j = x := by
        rintro ⟨j, rfl⟩
        have := rowSeq_nonneg E hn j j.isLt
        omega
      have := hctxR x hx
      constructor
      · rintro ⟨i, hi, -⟩
        obtain ⟨i', hi'⟩ := this.mp ⟨i, hi⟩
        exact Or.inl ⟨i', hi'.symm⟩
      · rintro (⟨i, hi⟩ | h)
        · obtain ⟨i', hi'⟩ := this.mpr ⟨i, hi.symm⟩
          exact ⟨i', hi', by omega⟩
        · exact absurd h hnb
    · have hnk : ¬ ∃ i : Fin k, rowSeq K i = x := by
        rintro ⟨i, rfl⟩
        have := hrowtop i
        omega
      constructor
      · rintro ⟨i, hi, hxt⟩
        obtain ⟨j, hj⟩ := (hrowb x (by omega) hxt).mp ⟨i, hi⟩
        obtain ⟨j', hj'⟩ := (rowSeq_mem_range E (x - q)).mp ⟨j, by omega⟩
        exact Or.inr ⟨j', by omega⟩
      · rintro (h | ⟨j, hj⟩)
        · exact absurd h hnk
        · have := hrowle j
          have hxt : x ≤ t := by omega
          obtain ⟨j', hj'⟩ := (rowSeq_mem_range E (x - q)).mpr ⟨j, by omega⟩
          obtain ⟨i, hi⟩ := (hrowb x (by have := rowSeq_nonneg E hn j j.isLt; omega) hxt).mpr
            ⟨j', by omega⟩
          exact ⟨i, hi, hxt⟩
  have hcolRange : ∀ x : ℤ, (∃ i : Fin n, D.col i.castSucc = x ∧ x ≤ t) ↔
      x ∈ Set.range (fun i : Fin k => colSeq K (i + 1)) ∪
        Set.range fun j : Fin (m + 1) => K.row 0 + colSeq E j := by
    intro x
    simp only [Set.mem_union, Set.mem_range]
    by_cases hx : x < q
    · have hnb : ¬ ∃ j : Fin (m + 1), K.row 0 + colSeq E j = x := by
        rintro ⟨j, rfl⟩
        have := colSeq_nonneg E hn j j.isLt
        omega
      have := hctxC x hx
      constructor
      · rintro ⟨i, hi, -⟩
        obtain ⟨i', hi'⟩ := this.mp ⟨i, hi⟩
        exact Or.inl ⟨i', hi'.symm⟩
      · rintro (⟨i, hi⟩ | h)
        · obtain ⟨i', hi'⟩ := this.mpr ⟨i, hi.symm⟩
          exact ⟨i', hi', by omega⟩
        · exact absurd h hnb
    · have hnk : ¬ ∃ i : Fin k, colSeq K (i + 1) = x := by
        rintro ⟨i, rfl⟩
        have := hcoltop i
        omega
      constructor
      · rintro ⟨i, hi, hxt⟩
        obtain ⟨j, hj⟩ := (hcolb x (by omega) hxt).mp ⟨i, hi⟩
        obtain ⟨j', hj'⟩ := (colSeq_mem_range E (x - q)).mp ⟨j, by omega⟩
        exact Or.inr ⟨j', by omega⟩
      · rintro (h | ⟨j, hj⟩)
        · exact absurd h hnk
        · have := hcolle j
          have hxt : x ≤ t := by omega
          obtain ⟨j', hj'⟩ := (colSeq_mem_range E (x - q)).mpr ⟨j, by omega⟩
          obtain ⟨i, hi⟩ := (hcolb x (by have := colSeq_nonneg E hn j j.isLt; omega) hxt).mpr
            ⟨j', by omega⟩
          exact ⟨i, hi, hxt⟩
  obtain ⟨p, h, hGE⟩ := GridEnd.of_values (fun i : Fin n => D.row i.succ)
    (fun i : Fin n => D.col i.castSucc) hI hC (K.row 0) t
    (fun i : Fin k => rowSeq K i) (fun i : Fin k => colSeq K (i + 1))
    (fun i : Fin (m + 1) => rowSeq E i) (fun j : Fin (m + 1) => colSeq E j)
    hRK hCK hRB hCB hrowtop hcoltop (fun j => rowSeq_nonneg E hn j j.isLt)
    (fun j => colSeq_nonneg E hn j j.isLt)
    (fun i => colSeq_nonneg K hK (i + 1) (by omega)) hrowRange hcolRange hcut hCpos hdet hκK
  exact ⟨p, h, hGE⟩

end HeadCoeff

end SkewRestorationBash
