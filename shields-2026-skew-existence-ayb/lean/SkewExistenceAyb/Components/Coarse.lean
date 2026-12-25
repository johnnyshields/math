/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Enumerate
import SkewExistenceAyb.Components.Ribbons
import SkewExistenceAyb.Components.Sign

/-!
# Failures of coarser tableau statistics

`subsec:coarse-descent`.  The ribbons with rows `(k+1,k,k)` and `(k,k+1,k)` have the same
irreducible constituents and the same descent sets but different multiplicities
(`prop:equal-support`); and the exact tableau counts of the three further examples.

**Differs from the paper's route.**  The multiplicity in the two row products is counted on the
tableaux themselves, and the tableau numbers of the examples are computed by a layered count of
standard fillings instead of the determinant identity and the hook lengths.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {n k : ℕ} {D : Diagram}

/-! ### Descent counts are linear in the multiplicities -/

/-- `d_D(S) = ∑_ν c_D(ν) d_ν(S)`. -/
theorem descentCount_eq_sum_lrCoeff (hD : IsSkew D) (hn : D.card = n) {S : Finset ℕ}
    (hS : S ⊆ Ico 1 n) :
    (descentCount D S : ℤ) = ∑ ν, lrCoeff D n ν * descentCount (straight (n := n) ν) S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
  obtain ⟨m, γ, hγ, hc⟩ := exists_composition hS
  obtain ⟨β, -, hβ⟩ := exists_partition_of_composition γ hγ
  have expand : ∀ F : Diagram, IsSkew F → F.card = n →
      (kostka F γ : ℤ) = ∑ T ∈ S.powerset, (descentCount F T : ℤ) := fun F hF hFn => by
    rw [kostka_eq_sum_descentCount hF (hγ.trans hFn.symm), hc, Nat.cast_sum]
  have lin : (kostka D γ : ℤ) = ∑ ν, lrCoeff D n ν * kostka (straight (n := n) ν) γ := by
    rw [hβ D hD hn, kostka_eq_sum_lrCoeff D β]
    exact sum_congr rfl fun ν _ => by
      rw [hβ (straight ν) (isSkew_straight ν) (card_straight ν)]
  have e : ∑ ν, lrCoeff D n ν * (kostka (straight (n := n) ν) γ : ℤ)
      = ∑ T ∈ S.powerset, ∑ ν, lrCoeff D n ν * (descentCount (straight (n := n) ν) T : ℤ) := by
    rw [sum_comm]
    exact sum_congr rfl fun ν _ => by
      rw [expand (straight ν) (isSkew_straight ν) (card_straight ν), mul_sum]
  rw [expand D hD hn, e, ← add_sum_erase _ _ (mem_powerset_self S),
    ← add_sum_erase _ _ (mem_powerset_self S), ← ssubsets,
    sum_congr rfl fun T hT =>
      ih T (mem_ssubsets.1 hT) ((mem_ssubsets.1 hT).subset.trans hS)] at lin
  exact add_right_cancel lin

/-- Nonnegative multiplicities with the same support give the same descent sets. -/
theorem descentCount_ne_zero_iff_of_support {E : Diagram} (hD : IsSkew D) (hE : IsSkew E)
    (hn : D.card = n) (hm : E.card = n) (h : ∀ ν, lrCoeff D n ν ≠ 0 ↔ lrCoeff E n ν ≠ 0)
    (S : Finset ℕ) : descentCount D S ≠ 0 ↔ descentCount E S ≠ 0 := by
  by_cases hS : S ⊆ Ico 1 n
  swap
  · rw [descentCount_eq_zero (hn ▸ hS), descentCount_eq_zero (hm ▸ hS)]
  have hK : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have pos : ∀ F : Diagram, IsSkew F → F.card = n →
      (descentCount F S ≠ 0 ↔ ∃ ν, lrCoeff F n ν ≠ 0
        ∧ descentCount (straight (n := n) ν) S ≠ 0) := by
    intro F hF hFn
    have nn := (spechtMod_equiv_sum_straight (K := ℚ) hF hFn hK).1
    rw [← Nat.cast_ne_zero (R := ℤ), descentCount_eq_sum_lrCoeff hF hFn hS, Ne,
      sum_eq_zero_iff_of_nonneg fun ν _ => mul_nonneg (nn ν) (Int.natCast_nonneg _)]
    simp only [mem_univ, true_implies, not_forall, mul_eq_zero, not_or, Nat.cast_eq_zero]
  rw [pos D hD hn, pos E hE hm]
  exact exists_congr fun ν => and_congr_left' (h ν)

/-! ### Two-row and three-row tableaux -/

/-- A straight shape with the given row lengths, as a partition. -/
theorem exists_partition_rows {a b : ℕ} (hab : b ≤ a) (hn : a + b = n) (h2 : 2 ≤ n) :
    ∃ ν : n.Partition, part ν 0 = a ∧ part ν 1 = b ∧ ∀ i, 2 ≤ i → part ν i = 0 := by
  set δ : Fin n → ℕ := fun i => if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else 0 with hδ
  have anti : Antitone δ := by
    intro i j h
    have h' : (i : ℕ) ≤ j := h
    simp only [hδ]
    split_ifs <;> omega
  have sum : ∑ i, δ i = n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    have : ∀ i : Fin m, δ i.succ.succ = 0 := fun i => by
      simp [hδ]
    simp only [this, sum_const_zero, add_zero]
    simp [hδ]
    omega
  obtain ⟨ν, hν⟩ := exists_partition_of_antitone anti sum
  refine ⟨ν, ?_, ?_, fun i hi => ?_⟩
  · have := hν ⟨0, by omega⟩
    simpa [hδ] using this
  · have := hν ⟨1, by omega⟩
    simpa [hδ] using this
  · by_cases h : i < n
    · have := hν ⟨i, h⟩
      simp only [hδ] at this
      rw [this, ite_eq_right (by omega), ite_eq_right (by omega)]
    · exact part_of_le ν (not_lt.1 h)

/-- The cells of a straight shape with two rows. -/
theorem mem_straight_two {ν : n.Partition} {a b : ℕ} (h0 : part ν 0 = a) (h1 : part ν 1 = b)
    (h2 : ∀ i, 2 ≤ i → part ν i = 0) {x : ℤ × ℤ} :
    x ∈ straight ν ↔ 0 ≤ x.2 ∧ (x.1 = 0 ∧ x.2 < a ∨ x.1 = 1 ∧ x.2 < b) := by
  rw [mem_straight]
  constructor
  · rintro ⟨r, c, h⟩
    refine ⟨c, ?_⟩
    have : x.1.toNat < 2 := by
      by_contra hc
      rw [h2 _ (not_lt.1 hc)] at h
      omega
    rcases Nat.lt_or_ge x.1.toNat 1 with q | q
    · rw [show x.1.toNat = 0 by omega, h0] at h
      exact .inl ⟨by omega, by omega⟩
    · rw [show x.1.toNat = 1 by omega, h1] at h
      exact .inr ⟨by omega, by omega⟩
  · rintro ⟨c, ⟨r, h⟩ | ⟨r, h⟩⟩
    · refine ⟨by omega, c, ?_⟩
      rw [r, Int.toNat_zero, h0]
      omega
    · refine ⟨by omega, c, ?_⟩
      rw [r, Int.toNat_one, h1]
      omega

/-- The number of cells of one row in a range of columns. -/
theorem card_row_filter (F : Diagram) (r : ℤ) (lo hi : ℕ) (Q : F → Prop) [DecidablePred Q]
    (h : ∀ x : F, Q x ↔ x.1.1 = r ∧ (lo : ℤ) ≤ x.1.2 ∧ x.1.2 < hi)
    (mem : ∀ j : ℕ, lo ≤ j → j < hi → ((r, (j : ℤ)) : ℤ × ℤ) ∈ F) :
    #(univ.filter Q) = hi - lo := by
  rw [← Nat.card_Ico]
  refine card_bij (fun x _ => x.1.2.toNat) (fun x hx => ?_) (fun a ha b hb e => ?_)
    fun j hj => ?_
  · rw [mem_filter, h] at hx
    rw [mem_Ico]
    omega
  · rw [mem_filter, h] at ha hb
    exact Subtype.ext (Prod.ext (ha.2.1.trans hb.2.1.symm) (by omega))
  · rw [mem_Ico] at hj
    refine ⟨⟨_, mem j hj.1 hj.2⟩, ?_, by simp⟩
    rw [mem_filter, h]
    exact ⟨mem_univ _, rfl, by change (lo : ℤ) ≤ (j : ℤ); omega,
      by change (j : ℤ) < hi; omega⟩

/-- The rows of the two-letter filling with `p` cells of the first row carrying the second
letter. -/
theorem kostka_two_letters {ν : n.Partition} {a b p q : ℕ} (h0 : part ν 0 = a)
    (h1 : part ν 1 = b) (h2 : ∀ i, 2 ≤ i → part ν i = 0) (hab : b ≤ a) (hn : a + b = n)
    (hpq : p + q = n) : kostka (straight ν) ![p, q] = if b ≤ min p q then 1 else 0 := by
  have mem := fun x => mem_straight_two (x := x) h0 h1 h2
  have colstep : ∀ (T : straight ν → Fin 2), IsSemistandard (straight ν) (fun x => (T x : ℕ)) →
      ∀ x : straight ν, x.1.1 = 1 → T x = 1 ∧ ∀ y : straight ν, y.1.1 = 0 → y.1.2 = x.1.2 →
        T y = 0 := by
    intro T hT x hx
    have m := (mem x.1).1 x.2
    have up : ((0, x.1.2) : ℤ × ℤ) ∈ straight ν := (mem _).2 ⟨m.1, .inl ⟨rfl, by
      rcases m.2 with h | h
      · exact h.2
      · exact h.2.trans_le (by exact_mod_cast hab)⟩⟩
    have lt := (hT ⟨_, up⟩ x (show (0 : ℤ) ≤ x.1.1 by omega) le_rfl).2 rfl
      (show (0 : ℤ) < x.1.1 by omega)
    simp only at lt
    have := (T x).2
    refine ⟨Fin.ext (by simp; omega), fun y hy e => ?_⟩
    have : y = ⟨_, up⟩ := Subtype.ext (Prod.ext hy e)
    rw [this]
    exact Fin.ext (by simp; omega)
  split_ifs with hb
  swap
  · have : IsEmpty {T : SSYT (straight ν) 2 // ∀ i, content T.1 i = ![p, q] i} := by
      refine ⟨fun ⟨T, hT⟩ => hb ?_⟩
      have low : ∀ (r : ℤ) (i : Fin 2), (r = 0 ∧ i = 0) ∨ (r = 1 ∧ i = 1) →
          b ≤ ![p, q] i := by
        intro r i hr
        rw [← hT i]
        have sub : #(univ.filter fun x : straight ν => x.1.1 = r ∧ (0 : ℕ) ≤ x.1.2 ∧ x.1.2 < b)
            = b - 0 := card_row_filter _ r 0 b _ (fun _ => Iff.rfl) fun j _ hj => by
          refine (mem _).2 ⟨Int.natCast_nonneg _, ?_⟩
          rcases hr with ⟨rfl, -⟩ | ⟨rfl, -⟩
          · exact .inl ⟨rfl, by change (j : ℤ) < a; omega⟩
          · exact .inr ⟨rfl, by change (j : ℤ) < b; omega⟩
        rw [Nat.sub_zero] at sub
        rw [← sub]
        refine card_le_card fun x hx => ?_
        rw [mem_filter] at hx ⊢
        refine ⟨mem_univ _, ?_⟩
        rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have low' : ((1, x.1.2) : ℤ × ℤ) ∈ straight ν :=
            (mem _).2 ⟨by omega, .inr ⟨rfl, hx.2.2.2⟩⟩
          exact (colstep T.1 T.2 ⟨_, low'⟩ rfl).2 x hx.2.1 rfl
        · exact (colstep T.1 T.2 x hx.2.1).1
      have x := low 0 0 (.inl ⟨rfl, rfl⟩)
      have y := low 1 1 (.inr ⟨rfl, rfl⟩)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at x y
      omega
    exact Nat.card_of_isEmpty
  set f : straight ν → Fin 2 := fun x => if x.1.1 = 0 ∧ x.1.2 < p then 0 else 1 with hf
  have ss : IsSemistandard (straight ν) fun x => (f x : ℕ) := by
    intro x y r c
    have mx := (mem x.1).1 x.2
    have my := (mem y.1).1 y.2
    simp only [hf]
    have bp : (b : ℤ) ≤ p := by exact_mod_cast hb.trans (min_le_left _ _)
    refine ⟨?_, fun e l => ?_⟩
    · split_ifs with h h' <;> simp
      rcases mx.2 with q' | q' <;> omega
    · have : y.1.1 = 1 := by rcases my.2 with q' | q' <;> omega
      have : x.1.1 = 0 ∧ x.1.2 < p := by
        rcases my.2 with q' | q'
        · omega
        · exact ⟨by rcases mx.2 with s | s <;> omega, by omega⟩
      rw [ite_eq_left this, ite_eq_right (by omega)]
      simp
  have zero : content f 0 = p := by
    unfold content
    have : #(univ.filter fun x : straight ν => f x = 0) = p - 0 := by
      refine card_row_filter _ 0 0 p _ (fun x => ?_) fun j _ hj => ?_
      · have mx := (mem x.1).1 x.2
        simp only [hf]
        split_ifs with h
        · simp only [true_iff]
          exact ⟨h.1, mx.1, h.2⟩
        · simp only [one_ne_zero, false_iff]
          exact fun c => h ⟨c.1, c.2.2⟩
      · refine (mem _).2 ⟨Int.natCast_nonneg _, .inl ⟨rfl, ?_⟩⟩
        change (j : ℤ) < a
        have := hb.trans (min_le_right p q)
        omega
    simpa using this
  have one : content f 1 = q := by
    have total : content f 0 + content f 1 = n := by
      have h := card_eq_sum_card_fiberwise (s := (univ : Finset (straight ν))) (f := f)
        (t := univ) (fun _ _ => mem_univ _)
      rw [card_univ, Fintype.card_coe, card_straight, Fin.sum_univ_two] at h
      exact h.symm
    omega
  have cont : ∀ i, content f i = ![p, q] i := by
    intro i
    fin_cases i
    · exact zero
    · exact one
  refine Nat.card_eq_one_iff_exists.2 ⟨⟨⟨f, ss⟩, cont⟩, fun ⟨T, hT⟩ => ?_⟩
  refine Subtype.ext (Subtype.ext (eq_of_rowColor_eq T.2 ss (funext fun ⟨r, i⟩ => ?_)))
  -- the number of each letter in each row is forced
  have second : ∀ U : straight ν → Fin 2, IsSemistandard (straight ν) (fun x => (U x : ℕ)) →
      content U 0 = p → ∀ r i, rowColor U (r, i)
        = if r = 0 then (if i = 0 then p else a - p)
          else if r = 1 then (if i = 0 then 0 else b) else 0 := by
    intro U hU hp r i
    have zeroRow : ∀ x : straight ν, U x = 0 → x.1.1 = 0 := by
      intro x hx
      have mx := (mem x.1).1 x.2
      rcases mx.2 with h | h
      · exact h.1
      · have := (colstep U hU x h.1).1
        rw [hx] at this
        exact absurd this zero_ne_one
    have row0 : rowColor U (0, 0) = p := by
      rw [← hp]
      unfold rowColor content
      exact congrArg card (filter_congr fun x _ => ⟨And.right, fun h => ⟨zeroRow x h, h⟩⟩)
    have len : ∀ (r : ℤ) (l : ℕ), (∀ x : straight ν, x.1.1 = r ↔ x.1.1 = r ∧ (0 : ℕ) ≤ x.1.2 ∧
          x.1.2 < l) → (∀ j : ℕ, j < l → ((r, (j : ℤ)) : ℤ × ℤ) ∈ straight ν) →
        rowColor U (r, 0) + rowColor U (r, 1) = l := by
      intro r l h1' h2'
      have all : #(univ.filter fun x : straight ν => x.1.1 = r) = l - 0 :=
        card_row_filter _ r 0 l _ h1' fun j _ hj => h2' j hj
      rw [Nat.sub_zero] at all
      conv_rhs => rw [← all, card_eq_sum_card_fiberwise (f := U) (t := univ)
        (fun _ _ => mem_univ _), Fin.sum_univ_two]
      unfold rowColor
      simp only [filter_filter]
    have l0 := len 0 a (fun x => by
      have mx := (mem x.1).1 x.2
      constructor
      · intro h
        refine ⟨h, mx.1, ?_⟩
        rcases mx.2 with q' | q'
        · exact q'.2
        · omega
      · exact And.left) fun j hj => (mem _).2 ⟨Int.natCast_nonneg _, .inl ⟨rfl, by
        change (j : ℤ) < a; omega⟩⟩
    have l1 := len 1 b (fun x => by
      have mx := (mem x.1).1 x.2
      constructor
      · intro h
        refine ⟨h, mx.1, ?_⟩
        rcases mx.2 with q' | q'
        · omega
        · exact q'.2
      · exact And.left) fun j hj => (mem _).2 ⟨Int.natCast_nonneg _, .inr ⟨rfl, by
        change (j : ℤ) < b; omega⟩⟩
    have row10 : rowColor U (1, 0) = 0 := by
      unfold rowColor
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro x - ⟨h1', h2'⟩
      have := zeroRow x h2'
      simp only at h1'
      omega
    split_ifs with r0 i0 r1 i1
    · rw [r0, i0, row0]
    · rw [r0, show i = 1 by omega]
      omega
    · rw [r1, i1, row10]
    · rw [r1, show i = 1 by omega]
      omega
    · unfold rowColor
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro x - ⟨h1', -⟩
      have mx := (mem x.1).1 x.2
      simp only at h1'
      rcases mx.2 with q' | q' <;> omega
  rw [second T.1 T.2 (hT 0), second f ss zero]

/-- The tableaux of shape `(2k, k+1)` and content `(k+1, k, k)` number `k`. -/
theorem kostka_target {k : ℕ} (hk : 2 ≤ k) (hn : n = 3 * k + 1) {ν : n.Partition}
    (h0 : part ν 0 = 2 * k) (h1 : part ν 1 = k + 1) (h2 : ∀ i, 2 ≤ i → part ν i = 0) :
    kostka (straight ν) ![k + 1, k, k] = k := by
  subst hn
  have mem := fun x => mem_straight_two (x := x) h0 h1 h2
  set f : Fin k → straight ν → Fin 3 := fun t x =>
    if x.1.1 = 0 then
      (if x.1.2 < (k + 1 : ℕ) then 0 else if x.1.2 < (k + 1 + t : ℕ) then 1 else 2)
    else (if x.1.2 < (k - t : ℕ) then 1 else 2) with hf
  have ss : ∀ t, IsSemistandard (straight ν) fun x => (f t x : ℕ) := by
    intro t x y r c
    have mx := (mem x.1).1 x.2
    have my := (mem y.1).1 y.2
    have tk := t.2
    refine ⟨?_, fun e l => ?_⟩
    · rcases mx.2 with ⟨x0, x1⟩ | ⟨x0, x1⟩ <;> rcases my.2 with ⟨y0, y1⟩ | ⟨y0, y1⟩ <;>
        simp only [hf, x0, y0, one_ne_zero, ite_true, ite_false] <;> split_ifs <;> simp <;> omega
    · have x0 : x.1.1 = 0 := by
        rcases mx.2 with q | q <;> rcases my.2 with s | s <;> omega
      have y0 : y.1.1 = 1 := by rcases my.2 with s | s <;> omega
      have y1 : y.1.2 < (k + 1 : ℕ) := by rcases my.2 with s | s <;> omega
      have x1 : x.1.2 < (k + 1 : ℕ) := by omega
      simp only [hf, x0, y0, one_ne_zero, ite_true, ite_false, ite_eq_left x1]
      split_ifs <;> simp
  -- the letters of each row
  have row : ∀ (U : straight ν → Fin 3) (r : ℤ) (i : Fin 3) (lo hi : ℕ),
      (∀ x : straight ν, x.1.1 = r → (U x = i ↔ (lo : ℤ) ≤ x.1.2 ∧ x.1.2 < hi)) →
      (∀ j : ℕ, lo ≤ j → j < hi → ((r, (j : ℤ)) : ℤ × ℤ) ∈ straight ν) →
      rowColor U (r, i) = hi - lo := by
    intro U r i lo hi h m
    unfold rowColor
    refine card_row_filter _ r lo hi _ (fun x => ?_) m
    constructor
    · rintro ⟨a, b⟩
      exact ⟨a, (h x a).1 b⟩
    · rintro ⟨a, b⟩
      exact ⟨a, (h x a).2 b⟩
  have in0 : ∀ j : ℕ, j < 2 * k → ((0, (j : ℤ)) : ℤ × ℤ) ∈ straight ν := fun j hj =>
    (mem _).2 ⟨Int.natCast_nonneg _, .inl ⟨rfl, by change (j : ℤ) < (2 * k : ℕ); omega⟩⟩
  have in1 : ∀ j : ℕ, j < k + 1 → ((1, (j : ℤ)) : ℤ × ℤ) ∈ straight ν := fun j hj =>
    (mem _).2 ⟨Int.natCast_nonneg _, .inr ⟨rfl, by change (j : ℤ) < (k + 1 : ℕ); omega⟩⟩
  have len0 : ∀ x : straight ν, x.1.1 = 0 → 0 ≤ x.1.2 ∧ x.1.2 < (2 * k : ℕ) := fun x h => by
    have mx := (mem x.1).1 x.2
    exact ⟨mx.1, by rcases mx.2 with q | q <;> omega⟩
  have len1 : ∀ x : straight ν, x.1.1 = 1 → 0 ≤ x.1.2 ∧ x.1.2 < (k + 1 : ℕ) := fun x h => by
    have mx := (mem x.1).1 x.2
    exact ⟨mx.1, by rcases mx.2 with q | q <;> omega⟩
  have rows : ∀ (U : straight ν → Fin 3) (r : ℤ) (i : Fin 3), r ≠ 0 → r ≠ 1 →
      rowColor U (r, i) = 0 := by
    intro U r i a b
    unfold rowColor
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro x - ⟨h, -⟩
    have mx := (mem x.1).1 x.2
    simp only at h
    rcases mx.2 with q | q <;> omega
  have total : ∀ (U : straight ν → Fin 3) (i : Fin 3),
      content U i = rowColor U (0, i) + rowColor U (1, i) := by
    intro U i
    unfold content rowColor
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      have mx := (mem x.1).1 x.2
      simp only [mem_filter, mem_univ, true_and, mem_union]
      constructor
      · intro h
        rcases mx.2 with q | q
        · exact .inl ⟨q.1, h⟩
        · exact .inr ⟨q.1, h⟩
      · rintro (h | h) <;> exact h.2
    · refine disjoint_filter.2 fun x _ a b => ?_
      omega
  have val0 : ∀ (t : Fin k) (x : straight ν), x.1.1 = 0 → f t x
      = if x.1.2 < (k + 1 : ℕ) then 0 else if x.1.2 < (k + 1 + t : ℕ) then 1 else 2 :=
    fun t x h => by simp only [hf, h, ite_true]
  have val1 : ∀ (t : Fin k) (x : straight ν), x.1.1 = 1 → f t x
      = if x.1.2 < (k - t : ℕ) then 1 else 2 :=
    fun t x h => by simp only [hf, h, one_ne_zero, ite_false]
  have table : ∀ t : Fin k,
      rowColor (f t) (0, 0) = k + 1 ∧ rowColor (f t) (0, 1) = t ∧
      rowColor (f t) (0, 2) = k - 1 - t ∧ rowColor (f t) (1, 0) = 0 ∧
      rowColor (f t) (1, 1) = k - t ∧ rowColor (f t) (1, 2) = t + 1 := by
    intro t
    have tk := t.2
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [row (f t) 0 0 0 (k + 1) (fun x h => ?_) fun j _ hj => in0 j (by omega), Nat.sub_zero]
      have := len0 x h
      rw [val0 t x h]
      split_ifs with a b <;> simp <;> omega
    · rw [row (f t) 0 1 (k + 1) (k + 1 + t) (fun x h => ?_) fun j _ hj => in0 j (by omega)]
      · omega
      have := len0 x h
      rw [val0 t x h]
      split_ifs with a b <;> simp <;> omega
    · rw [row (f t) 0 2 (k + 1 + t) (2 * k) (fun x h => ?_) fun j _ hj => in0 j (by omega)]
      · omega
      have := len0 x h
      rw [val0 t x h]
      split_ifs with a b <;> simp <;> omega
    · rw [row (f t) 1 0 0 0 (fun x h => ?_) fun j _ hj => absurd hj (by omega)]
      rw [val1 t x h]
      split_ifs <;> simp <;> omega
    · rw [row (f t) 1 1 0 (k - t) (fun x h => ?_) fun j _ hj => in1 j (by omega), Nat.sub_zero]
      have := len1 x h
      rw [val1 t x h]
      split_ifs <;> simp <;> omega
    · rw [row (f t) 1 2 (k - t) (k + 1) (fun x h => ?_) fun j _ hj => in1 j (by omega)]
      · omega
      have := len1 x h
      rw [val1 t x h]
      split_ifs <;> simp <;> omega
  have cont : ∀ t i, content (f t) i = ![k + 1, k, k] i := by
    intro t i
    have tk := t.2
    obtain ⟨a, b, c, d, e, g⟩ := table t
    rw [total]
    fin_cases i <;> simp [a, b, c, d, e, g] <;> omega
  set F : Fin k → {T : SSYT (straight ν) 3 // ∀ i, content T.1 i = ![k + 1, k, k] i} :=
    fun t => ⟨⟨f t, ss t⟩, cont t⟩ with hF
  have inj : Function.Injective F := by
    intro s t h
    have e : f s = f t := congrArg (fun T => T.1.1) h
    have := (table s).2.1
    rw [e, (table t).2.1] at this
    exact Fin.ext this.symm
  have surj : Function.Surjective F := by
    rintro ⟨T, hT⟩
    have strict : ∀ x : straight ν, x.1.1 = 1 → (0 : ℕ) < (T.1 x : ℕ) := by
      intro x hx
      have mx := (mem x.1).1 x.2
      have up : ((0, x.1.2) : ℤ × ℤ) ∈ straight ν := (mem _).2 ⟨mx.1, .inl ⟨rfl, by
        have := len1 x hx
        omega⟩⟩
      have := (T.2 ⟨_, up⟩ x (show (0 : ℤ) ≤ x.1.1 by omega) le_rfl).2 rfl
        (show (0 : ℤ) < x.1.1 by omega)
      simp only at this
      omega
    have z1 : rowColor T.1 (1, 0) = 0 := by
      unfold rowColor
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro x - ⟨a, b⟩
      have := strict x a
      rw [b] at this
      exact lt_irrefl _ this
    have z0 : rowColor T.1 (0, 0) = k + 1 := by
      have h := total T.1 0
      rw [hT 0, z1, add_zero] at h
      exact h.symm
    have len : ∀ (r : ℤ) (l : ℕ), (∀ x : straight ν, x.1.1 = r → 0 ≤ x.1.2 ∧ x.1.2 < l) →
        (∀ j : ℕ, j < l → ((r, (j : ℤ)) : ℤ × ℤ) ∈ straight ν) →
        rowColor T.1 (r, 0) + rowColor T.1 (r, 1) + rowColor T.1 (r, 2) = l := by
      intro r l h1' h2'
      have all : #(univ.filter fun x : straight ν => x.1.1 = r) = l - 0 := by
        refine card_row_filter _ r 0 l _ (fun x => ?_) fun j _ hj => h2' j hj
        exact ⟨fun h => ⟨h, (h1' x h).1, (h1' x h).2⟩, And.left⟩
      rw [Nat.sub_zero] at all
      conv_rhs => rw [← all, card_eq_sum_card_fiberwise (f := T.1) (t := univ)
        (fun _ _ => mem_univ _), Fin.sum_univ_three]
      unfold rowColor
      simp only [filter_filter]
    have l0 := len 0 (2 * k) len0 in0
    have l1 := len 1 (k + 1) len1 in1
    have c1 := total T.1 1
    have c2 := total T.1 2
    rw [hT 1] at c1
    rw [hT 2] at c2
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at c1
    change k = _ at c2
    have tlt : rowColor T.1 (0, 1) < k := by omega
    set t : Fin k := ⟨rowColor T.1 (0, 1), tlt⟩ with ht
    refine ⟨t, Subtype.ext (Subtype.ext (eq_of_rowColor_eq (ss t) T.2
      (funext fun ⟨r, i⟩ => ?_)))⟩
    obtain ⟨a, b, c, d, e, g⟩ := table t
    have tv : (t : ℕ) = rowColor T.1 (0, 1) := rfl
    change rowColor (f t) (r, i) = rowColor T.1 (r, i)
    by_cases r0 : r = 0
    · subst r0
      fin_cases i
      · exact a.trans z0.symm
      · exact b.trans tv
      · change rowColor (f t) (0, 2) = rowColor T.1 (0, 2)
        omega
    by_cases r1 : r = 1
    · subst r1
      fin_cases i
      · exact d.trans z1.symm
      · change rowColor (f t) (1, 1) = rowColor T.1 (1, 1)
        omega
      · change rowColor (f t) (1, 2) = rowColor T.1 (1, 2)
        omega
    rw [rows _ r i r0 r1, rows _ r i r0 r1]
  rw [kostka, ← Nat.card_congr (Equiv.ofBijective F ⟨inj, surj⟩), Nat.card_eq_fintype_card,
    Fintype.card_fin]

end SkewExistenceAyb.Components
