-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/RibbonCoarsening.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/RibbonCoarsening.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/CellCut/Saturation/Contraction/RibbonCoarsening.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.CellCut.Saturation.Coarsening
import SkewRibbonPeriod.CellCut.Saturation.Contraction.Contract
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Coarsenings of a ribbon

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Integral cuts with a cell-only proper
interior" (`app:cell-cut`, `thm:cell-cut`), the paragraph after `eq:vertex-count`: for any ribbon
`∂_{H_j} Q = 0` exactly when no contiguous row interval has weight `j`.

A ribbon with `n` rows is given by its row boundaries `P 0 < P 1 < ⋯ < P n`; row `k` has length
`P (k+1) - P k`.  Its Jacobi--Trudi determinant is the leading `n × n` determinant of the upper
Hessenberg array `a i j = h_{P (j+1) - P i}`, whose subdiagonal is `h_0 = 1`.  By
`leadDet_eq_sum_partitions` it is the signed sum over the coarsenings (the contiguous partitions
of the rows) of the product of `h` at the block weights.

Specializing every `h_m` to `-1` makes all coarsenings of a derivative carry one sign, so none
cancels: `∂_{H_j}` of the determinant specializes to `(-1)^{n+1}` times the total number of blocks
of weight `j` over all coarsenings.

Sorry-free.
-/

namespace SkewRibbonPeriod

open SkewJacobiNegative Finset MvPolynomial

/-- The upper Hessenberg array of the ribbon with row boundaries `P`. -/
noncomputable def ribbonArr (P : ℕ → ℤ) : ℕ → ℕ → CompleteRing :=
  fun i j => complete (P (j + 1) - P i)

/-- The determinant of the ribbon with row boundaries `P` and `n` rows. -/
noncomputable def ribbonDet (P : ℕ → ℤ) (n : ℕ) : CompleteRing := leadDet (ribbonArr P) n

/-- The block weights of a descending cut list, listed block by block. -/
def blockLens (P : ℕ → ℤ) : List ℕ → List ℤ
  | p :: q :: t => (P p - P q) :: blockLens P (q :: t)
  | _ => []

theorem ribbonArr_hessenberg {P : ℕ → ℤ} (hP : StrictMono P) :
    ∀ i j, j + 1 < i → ribbonArr P i j = 0 := by
  intro i j hij
  apply complete_of_neg
  have := hP hij
  omega

theorem blockWt_ribbonArr (P : ℕ → ℤ) {q p : ℕ} (hp : 0 < p) :
    blockWt (ribbonArr P) q p = complete (P p - P q) := by
  unfold blockWt ribbonArr
  rw [Finset.prod_eq_one]
  · rw [mul_one, Nat.sub_add_cancel hp]
  · intro k _
    simp [complete_zero]

theorem cutProd_ribbonArr (P : ℕ → ℤ) :
    ∀ l : List ℕ, (∀ p ∈ l.dropLast, 0 < p) →
      cutProd (ribbonArr P) l = ((blockLens P l).map complete).prod := by
  intro l
  induction l with
  | nil => intro _; simp [cutProd, blockLens]
  | cons p t ih =>
    intro h
    cases t with
    | nil => simp [cutProd, blockLens]
    | cons q t' =>
      rw [cutProd_cons_cons, blockLens, List.map_cons, List.prod_cons, blockWt_ribbonArr P
        (h p (by simp)), ih]
      intro x hx
      apply h
      simpa [List.dropLast_cons_of_ne_nil] using Or.inr hx

theorem cutList_pairwise {K : Finset ℕ} {n : ℕ} (hn : 0 < n) (hK : K ⊆ Finset.Ioo 0 n) :
    (cutList K n).Pairwise (· > ·) := by
  have hs : (K.sort (· ≥ ·)).Pairwise (· > ·) := by
    have h1 := Finset.pairwise_sort K (· ≥ ·)
    have h2 := Finset.sort_nodup K (· ≥ ·)
    exact (h1.and h2).imp fun ⟨a, b⟩ => lt_of_le_of_ne a (Ne.symm b)
  have hmem : ∀ x ∈ K.sort (· ≥ ·), 0 < x ∧ x < n := fun x hx => by
    have := Finset.mem_Ioo.mp (hK ((Finset.mem_sort _).mp hx))
    exact this
  unfold cutList
  rw [List.pairwise_cons]
  refine ⟨?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hmem x hx).2
    · rw [List.mem_singleton.mp hx]; exact hn
  · rw [List.pairwise_append]
    refine ⟨hs, by simp, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton.mp hb]
    exact (hmem a ha).1

theorem blockLens_pos {P : ℕ → ℤ} (hP : StrictMono P) :
    ∀ l : List ℕ, l.Pairwise (· > ·) → ∀ x ∈ blockLens P l, 0 < x := by
  intro l
  induction l with
  | nil => simp [blockLens]
  | cons p t ih =>
    intro h x hx
    cases t with
    | nil => simp [blockLens] at hx
    | cons q t' =>
      rw [blockLens, List.mem_cons] at hx
      rw [List.pairwise_cons] at h
      rcases hx with rfl | hx
      · have := hP (h.1 q (by simp))
        omega
      · exact ih h.2 x hx

theorem blockLens_length (P : ℕ → ℤ) : ∀ l : List ℕ, (blockLens P l).length = l.length - 1 := by
  intro l
  induction l with
  | nil => simp [blockLens]
  | cons p t ih =>
    cases t with
    | nil => simp [blockLens]
    | cons q t' => rw [blockLens, List.length_cons, ih]; simp

theorem cutList_dropLast_pos {K : Finset ℕ} {n : ℕ} (hn : 0 < n) (hK : K ⊆ Finset.Ioo 0 n) :
    ∀ p ∈ (cutList K n).dropLast, 0 < p := by
  intro p hp
  unfold cutList at hp
  rw [List.dropLast_cons_of_ne_nil (by simp), List.dropLast_concat] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hn
  · exact (Finset.mem_Ioo.mp (hK ((Finset.mem_sort _).mp hp))).1

theorem cutList_length (K : Finset ℕ) (n : ℕ) : (cutList K n).length = K.card + 2 := by
  unfold cutList
  simp [Finset.length_sort]

/-- The ribbon determinant as the signed sum over coarsenings. -/
theorem ribbonDet_eq_sum {P : ℕ → ℤ} (hP : StrictMono P) {n : ℕ} (hn : 1 ≤ n) :
    ribbonDet P n = ∑ K ∈ (Finset.Ioo 0 n).powerset, (-1 : CompleteRing) ^ (n - 1 - K.card) *
      ((blockLens P (cutList K n)).map complete).prod := by
  unfold ribbonDet
  rw [leadDet_eq_sum_partitions _ (ribbonArr_hessenberg hP) n hn]
  apply Finset.sum_congr rfl
  intro K hK
  rw [Finset.mem_powerset] at hK
  rw [cutProd_ribbonArr P _ (cutList_dropLast_pos (by omega) hK)]

theorem pderiv_complete (j : ℕ+) (a : ℤ) :
    pderiv j (complete a) = if a = (j : ℕ) then 1 else 0 := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [complete_of_neg h, map_zero, ite_eq_right (by have := j.pos; omega)]
  · rw [complete_zero, Derivation.map_one_eq_zero, ite_eq_right (by have := j.pos; omega)]
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    have hn : 0 < n := by omega
    rw [complete_toPNat n hn, pderiv_X, Pi.single_apply]
    by_cases hj : Nat.toPNat n hn = j
    · rw [if_pos hj, if_pos (by rw [← hj]; simp [Nat.toPNat])]
    · rw [if_neg hj, if_neg (fun e => hj (PNat.eq (by simp [Nat.toPNat]; omega)))]

/-- The specialization of every complete generator to `-1`. -/
noncomputable def evNeg : CompleteRing →ₐ[ℚ] ℚ := MvPolynomial.aeval fun _ => (-1 : ℚ)

theorem evNeg_complete_pos {a : ℤ} (h : 0 < a) : evNeg (complete a) = -1 := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
  rw [complete_toPNat n (by omega), evNeg, MvPolynomial.aeval_X]

theorem pderiv_prod_complete_eq_zero (j : ℕ+) :
    ∀ L : List ℤ, (j : ℤ) ∉ L → pderiv j ((L.map complete).prod) = 0 := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    rw [List.mem_cons, not_or] at h
    rw [List.map_cons, List.prod_cons, Derivation.leibniz, ih h.2, pderiv_complete,
      if_neg (fun e => h.1 e.symm)]
    simp

theorem evNeg_prod_pos :
    ∀ L : List ℤ, (∀ x ∈ L, 0 < x) → evNeg ((L.map complete).prod) = (-1) ^ L.length := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    rw [List.map_cons, List.prod_cons, map_mul, evNeg_complete_pos (h a (by simp)),
      ih (fun x hx => h x (by simp [hx])), List.length_cons, pow_succ]
    ring

theorem evNeg_pderiv_prod (j : ℕ+) :
    ∀ L : List ℤ, (∀ x ∈ L, 0 < x) →
      (-1 : ℚ) ^ L.length * evNeg (pderiv j ((L.map complete).prod)) = -(L.count (j : ℤ) : ℚ) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons a t ih =>
    intro h
    have ha : 0 < a := h a (by simp)
    have iht := ih (fun x hx => h x (by simp [hx]))
    have hD : pderiv j (((a :: t).map complete).prod) = complete a * pderiv j ((t.map complete).prod)
        + (t.map complete).prod * (if a = (j : ℕ) then 1 else 0) := by
      rw [List.map_cons, List.prod_cons, Derivation.leibniz, pderiv_complete]
      simp only [smul_eq_mul]
    rw [hD, map_add, map_mul, map_mul, evNeg_complete_pos ha,
      evNeg_prod_pos t (fun x hx => h x (by simp [hx])), List.length_cons, List.count_cons,
      pow_succ]
    have hsq : ((-1 : ℚ) ^ t.length) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]; simp
    by_cases hj : a = (j : ℕ)
    · rw [if_pos hj, map_one]
      have : (a == ((j : ℕ) : ℤ)) = true := by simpa using hj
      rw [this]
      push_cast
      simp only [if_true]
      linear_combination iht - hsq
    · rw [if_neg hj, map_zero]
      have : (a == ((j : ℕ) : ℤ)) = false := by simpa using hj
      rw [this]
      push_cast
      linear_combination iht

theorem mem_blockLens {P : ℕ → ℤ} {n : ℕ} :
    ∀ l : List ℕ, (∀ x ∈ l, x ≤ n) → l.Pairwise (· > ·) → ∀ y ∈ blockLens P l,
      ∃ p q, q < p ∧ p ≤ n ∧ y = P p - P q := by
  intro l
  induction l with
  | nil => simp [blockLens]
  | cons p t ih =>
    intro hn h y hy
    cases t with
    | nil => simp [blockLens] at hy
    | cons q t' =>
      rw [blockLens, List.mem_cons] at hy
      rw [List.pairwise_cons] at h
      rcases hy with rfl | hy
      · exact ⟨p, q, h.1 q (by simp), hn p (by simp), rfl⟩
      · exact ih (fun x hx => hn x (List.mem_cons_of_mem _ hx)) h.2 y hy

theorem mem_blockLens_of_adjacent (P : ℕ → ℤ) :
    ∀ (l1 l2 : List ℕ) (p q : ℕ), P p - P q ∈ blockLens P (l1 ++ p :: q :: l2) := by
  intro l1 l2 p q
  induction l1 with
  | nil => simp [blockLens]
  | cons x t ih =>
    cases t with
    | nil => simp [blockLens]
    | cons y t' =>
      rw [List.cons_append, List.cons_append, blockLens, List.mem_cons]
      exact Or.inr ih

theorem exists_adjacent : ∀ (l : List ℕ) (a b : ℕ), l.Pairwise (· > ·) → a < b → a ∈ l → b ∈ l →
    (∀ x ∈ l, ¬ (a < x ∧ x < b)) → ∃ l1 l2, l = l1 ++ b :: a :: l2 := by
  intro l
  induction l with
  | nil => intro a b _ _ ha; simp at ha
  | cons h t ih =>
    intro a b hp hab ha hb hbet
    rw [List.pairwise_cons] at hp
    by_cases hhb : h = b
    · subst hhb
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with e | e
        · omega
        · exact e
      cases t with
      | nil => simp at hat
      | cons c t' =>
        have hca : a ≤ c := by
          rcases List.mem_cons.mp hat with e | e
          · omega
          · have := (List.pairwise_cons.mp hp.2).1 a e; omega
        have hcb : c < h := hp.1 c (by simp)
        have : c = a := by
          by_contra hne
          exact hbet c (by simp) ⟨by omega, hcb⟩
        subst this
        exact ⟨[], t', rfl⟩
    · have hbt : b ∈ t := by
        rcases List.mem_cons.mp hb with e | e
        · exact absurd e.symm hhb
        · exact e
      have hat : a ∈ t := by
        rcases List.mem_cons.mp ha with e | e
        · have := hp.1 b hbt; omega
        · exact e
      obtain ⟨l1, l2, e⟩ := ih a b hp.2 hab hat hbt (fun x hx => hbet x (List.mem_cons_of_mem _ hx))
      exact ⟨h :: l1, l2, by rw [e]; rfl⟩

theorem mem_cutList {K : Finset ℕ} {n x : ℕ} :
    x ∈ cutList K n ↔ x = n ∨ x ∈ K ∨ x = 0 := by
  unfold cutList
  simp [Finset.mem_sort]

/-- Some coarsening carries a block of weight `y` exactly when some contiguous row interval has
weight `y`. -/
theorem exists_coarsening_block {P : ℕ → ℤ} {n : ℕ} (hn : 0 < n) (y : ℤ) :
    (∃ K ∈ (Finset.Ioo 0 n).powerset, y ∈ blockLens P (cutList K n)) ↔
      ∃ a b, a < b ∧ b ≤ n ∧ P b - P a = y := by
  constructor
  · rintro ⟨K, hK, hy⟩
    rw [Finset.mem_powerset] at hK
    obtain ⟨p, q, h1, h2, h3⟩ := mem_blockLens (P := P) (n := n) _ (fun x hx => by
        rcases mem_cutList.mp hx with rfl | hx | rfl
        · exact le_rfl
        · exact (Finset.mem_Ioo.mp (hK hx)).2.le
        · omega) (cutList_pairwise hn hK) y hy
    exact ⟨q, p, h1, h2, h3.symm⟩
  · rintro ⟨a, b, hab, hb, rfl⟩
    refine ⟨(({a, b} : Finset ℕ).filter fun x => 0 < x ∧ x < n), ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
      exact Finset.mem_Ioo.mpr hx.2
    · have hsub : (({a, b} : Finset ℕ).filter fun x => 0 < x ∧ x < n) ⊆ Finset.Ioo 0 n := by
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
        exact Finset.mem_Ioo.mpr hx.2
      obtain ⟨l1, l2, e⟩ := exists_adjacent (cutList (({a, b} : Finset ℕ).filter fun x =>
          0 < x ∧ x < n) n) a b (cutList_pairwise hn hsub) hab
        (by
          rw [mem_cutList]
          by_cases h0 : a = 0
          · exact Or.inr (Or.inr h0)
          · right; left
            simp only [Finset.mem_filter, Finset.mem_insert, true_or, true_and]
            omega)
        (by
          rw [mem_cutList]
          by_cases h0 : b = n
          · exact Or.inl h0
          · right; left
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, or_true,
              true_and]
            omega)
        (by
          intro x hx
          rcases mem_cutList.mp hx with rfl | hx | rfl
          · omega
          · simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx
            omega
          · omega)
      rw [e]
      exact mem_blockLens_of_adjacent P l1 l2 b a

theorem pderiv_ribbonDet_eq_sum {P : ℕ → ℤ} (hP : StrictMono P) {n : ℕ} (hn : 1 ≤ n) (j : ℕ+) :
    pderiv j (ribbonDet P n) = ∑ K ∈ (Finset.Ioo 0 n).powerset, (-1 : CompleteRing) ^ (n - 1 - K.card) *
      pderiv j ((blockLens P (cutList K n)).map complete).prod := by
  rw [ribbonDet_eq_sum hP hn, map_sum]
  apply Finset.sum_congr rfl
  intro K _
  rw [Derivation.leibniz]
  have : pderiv j ((-1 : CompleteRing) ^ (n - 1 - K.card)) = 0 := by
    have e : (-1 : CompleteRing) ^ (n - 1 - K.card) =
        algebraMap ℚ CompleteRing ((-1) ^ (n - 1 - K.card)) := by simp
    rw [e, Derivation.map_algebraMap]
  rw [this]
  simp

/-- **Ribbon derivative criterion.**  For a ribbon with row boundaries `P 0 < ⋯ < P n`,
`∂_{H_j} Q = 0` exactly when no contiguous row interval has weight `j`. -/
theorem pderiv_ribbonDet_eq_zero_iff {P : ℕ → ℤ} (hP : StrictMono P) {n : ℕ} (hn : 1 ≤ n)
    (j : ℕ+) :
    pderiv j (ribbonDet P n) = 0 ↔ ¬ ∃ a b, a < b ∧ b ≤ n ∧ P b - P a = (j : ℕ) := by
  constructor
  · intro h0 hex
    obtain ⟨K0, hK0, hy0⟩ := (exists_coarsening_block (P := P) (by omega) ((j : ℕ) : ℤ)).mpr hex
    have hev := congrArg evNeg (pderiv_ribbonDet_eq_sum hP hn j)
    rw [h0, map_zero, map_sum] at hev
    have hterm : ∀ K ∈ (Finset.Ioo 0 n).powerset,
        evNeg ((-1 : CompleteRing) ^ (n - 1 - K.card) *
          pderiv j ((blockLens P (cutList K n)).map complete).prod) =
        -(-1 : ℚ) ^ n * (((blockLens P (cutList K n)).count ((j : ℕ) : ℤ) : ℕ) : ℚ) := by
      intro K hK
      rw [Finset.mem_powerset] at hK
      have hcard : K.card ≤ n - 1 := by
        have := Finset.card_le_card hK
        simpa using this
      have hpos := blockLens_pos hP _ (cutList_pairwise (by omega) hK)
      have hm := evNeg_pderiv_prod j _ hpos
      rw [blockLens_length, cutList_length] at hm
      rw [map_mul, map_pow, map_neg, map_one]
      have hlen : K.card + 2 - 1 = K.card + 1 := by omega
      rw [hlen] at hm
      have hsq : ((-1 : ℚ) ^ (K.card + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; simp
      have hn' : (-1 : ℚ) ^ n = (-1) ^ (n - 1 - K.card) * (-1) ^ (K.card + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hn']
      generalize evNeg (pderiv j ((blockLens P (cutList K n)).map complete).prod) = e at hm ⊢
      generalize (((blockLens P (cutList K n)).count ((j : ℕ) : ℤ) : ℕ) : ℚ) = c at hm ⊢
      linear_combination ((-1 : ℚ) ^ (n - 1 - K.card) * (-1) ^ (K.card + 1)) * hm
        - ((-1) ^ (n - 1 - K.card) * e) * hsq
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hev
    have hcnt : 0 < ∑ K ∈ (Finset.Ioo 0 n).powerset,
        (((blockLens P (cutList K n)).count ((j : ℕ) : ℤ) : ℕ) : ℚ) := by
      apply Finset.sum_pos'
      · intro K _; positivity
      · exact ⟨K0, hK0, by exact_mod_cast List.count_pos_iff.mpr hy0⟩
    have hne : -(-1 : ℚ) ^ n ≠ 0 := by simp
    exact (mul_ne_zero hne hcnt.ne') hev.symm
  · intro hno
    rw [pderiv_ribbonDet_eq_sum hP hn]
    apply Finset.sum_eq_zero
    intro K hK
    rw [pderiv_prod_complete_eq_zero, mul_zero]
    intro hmem
    exact hno ((exists_coarsening_block (P := P) (by omega) ((j : ℕ) : ℤ)).mp ⟨K, hK, hmem⟩)

/-! ### The squared-row-cost uniqueness lemma -/

/-- The squared cost of a coarsening: the sum of the squared block weights. -/
def cost (P : ℕ → ℤ) (l : List ℕ) : ℤ := ((blockLens P l).map (· ^ 2)).sum

/-- The squared cost of the rows `a, …, b - 1`. -/
def rowCost (P : ℕ → ℤ) (a b : ℕ) : ℤ := ∑ k ∈ Finset.Ico a b, (P (k + 1) - P k) ^ 2

theorem rowCost_le {P : ℕ → ℤ} (hP : StrictMono P) {a b : ℕ} (hab : a ≤ b) :
    rowCost P a b ≤ (P b - P a) ^ 2 ∧ (a + 2 ≤ b → rowCost P a b < (P b - P a) ^ 2) := by
  induction b, hab using Nat.le_induction with
  | base => simp [rowCost]
  | succ b hab ih =>
    have hx : 0 < P (b + 1) - P b := by have := hP (show b < b + 1 by omega); omega
    have hy : 0 ≤ P b - P a := by have := hP.monotone hab; omega
    have hsum : rowCost P a (b + 1) = rowCost P a b + (P (b + 1) - P b) ^ 2 := by
      unfold rowCost; rw [Finset.sum_Ico_succ_top hab]
    rw [hsum]
    have e : (P (b + 1) - P a) ^ 2 = (P (b + 1) - P b) ^ 2 + (P b - P a) ^ 2 +
        2 * ((P (b + 1) - P b) * (P b - P a)) := by ring
    refine ⟨?_, fun h2 => ?_⟩
    · nlinarith [ih.1, mul_nonneg hx.le hy]
    · have hb : a < b := by omega
      have hy' : 0 < P b - P a := by have := hP hb; omega
      nlinarith [ih.1, mul_pos hx hy']

theorem cutList_insert {K : Finset ℕ} {i N : ℕ} (hK : ∀ k ∈ K, k < i) :
    cutList (insert i K) N = N :: cutList K i := by
  have hi : i ∉ K := fun h => lt_irrefl _ (hK i h)
  unfold cutList
  rw [Finset.sort_insert (r := (· ≥ ·)) (fun b hb => (hK b hb).le) hi]
  simp

theorem cost_cutList_insert (P : ℕ → ℤ) {K : Finset ℕ} {i N : ℕ} (hK : ∀ k ∈ K, k < i) :
    cost P (cutList (insert i K) N) = (P N - P i) ^ 2 + cost P (cutList K i) := by
  rw [cutList_insert hK]
  have : cutList K i = i :: (K.sort (· ≥ ·) ++ [0]) := rfl
  rw [this]
  simp [cost, blockLens]

theorem cost_cutList_empty (P : ℕ → ℤ) (N : ℕ) : cost P (cutList ∅ N) = (P N - P 0) ^ 2 := by
  simp [cutList, cost, blockLens]

theorem cost_full (P : ℕ → ℤ) :
    ∀ n : ℕ, 0 < n → cost P (cutList (Finset.Ioo 0 n) n) = rowCost P 0 n := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ n ih =>
    intro _
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · have : Finset.Ioo 0 1 = ∅ := by decide
      rw [this, cost_cutList_empty]
      simp [rowCost]
    · have hI : Finset.Ioo 0 (n + 1) = insert n (Finset.Ioo 0 n) := by
        ext x; simp only [Finset.mem_Ioo, Finset.mem_insert]; omega
      rw [hI, cost_cutList_insert P (fun k hk => (Finset.mem_Ioo.mp hk).2), ih hn]
      unfold rowCost
      rw [Finset.sum_Ico_succ_top (Nat.zero_le n)]
      ring

theorem cost_ge_rowCost {P : ℕ → ℤ} (hP : StrictMono P) :
    ∀ N : ℕ, 0 < N → ∀ K ⊆ Finset.Ioo 0 N, rowCost P 0 N ≤ cost P (cutList K N) ∧
      (cost P (cutList K N) = rowCost P 0 N → K = Finset.Ioo 0 N) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN K hK
    rcases K.eq_empty_or_nonempty with rfl | hne
    · rw [cost_cutList_empty]
      have hB := rowCost_le hP (Nat.zero_le N)
      refine ⟨hB.1, fun heq => ?_⟩
      have : N < 2 := by
        by_contra h
        have := hB.2 (by omega)
        omega
      have : N = 1 := by omega
      subst this
      decide
    · set i := K.max' hne with hi
      have hiK : i ∈ K := Finset.max'_mem K hne
      have hiI := Finset.mem_Ioo.mp (hK hiK)
      have hK' : K = insert i (K.erase i) := (Finset.insert_erase hiK).symm
      have hlt : ∀ k ∈ K.erase i, k < i := fun k hk =>
        lt_of_le_of_ne (Finset.le_max' K k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
      have hsub : K.erase i ⊆ Finset.Ioo 0 i := fun k hk =>
        Finset.mem_Ioo.mpr ⟨(Finset.mem_Ioo.mp (hK (Finset.mem_of_mem_erase hk))).1, hlt k hk⟩
      obtain ⟨ih1, ih2⟩ := ih i hiI.2 hiI.1 (K.erase i) hsub
      have hcost : cost P (cutList K N) = (P N - P i) ^ 2 + cost P (cutList (K.erase i) i) := by
        conv_lhs => rw [hK']
        exact cost_cutList_insert P hlt
      have hB := rowCost_le hP (show i ≤ N by omega)
      have hsplit : rowCost P 0 N = rowCost P 0 i + rowCost P i N := by
        unfold rowCost
        rw [Finset.sum_Ico_consecutive _ (Nat.zero_le i) hiI.2.le]
      refine ⟨by rw [hcost, hsplit]; linarith [hB.1], fun heq => ?_⟩
      have h1 : (P N - P i) ^ 2 = rowCost P i N := by
        rw [hcost, hsplit] at heq; linarith [hB.1]
      have h2 : cost P (cutList (K.erase i) i) = rowCost P 0 i := by
        rw [hcost, hsplit] at heq; linarith [hB.1]
      have hiN : i + 1 = N := by
        by_contra h
        have := hB.2 (by omega)
        omega
      have := ih2 h2
      rw [hK', this, ← hiN]
      ext x
      simp only [Finset.mem_insert, Finset.mem_Ioo]
      omega

/-- **Least squared row cost.**  Among the coarsenings of a ribbon, the squared cost is least
exactly at the trivial coarsening (every cut present), where it equals the sum of the squared row
lengths. -/
theorem cost_least {P : ℕ → ℤ} (hP : StrictMono P) {n : ℕ} (hn : 0 < n) {K : Finset ℕ}
    (hK : K ⊆ Finset.Ioo 0 n) :
    cost P (cutList (Finset.Ioo 0 n) n) ≤ cost P (cutList K n) ∧
      (cost P (cutList K n) = cost P (cutList (Finset.Ioo 0 n) n) → K = Finset.Ioo 0 n) := by
  have hfull := cost_ge_rowCost hP n hn (Finset.Ioo 0 n) (subset_refl _)
  have heq := cost_full P n hn
  rw [heq]
  exact cost_ge_rowCost hP n hn K hK

end SkewRibbonPeriod
