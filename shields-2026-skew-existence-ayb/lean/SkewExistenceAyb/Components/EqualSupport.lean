/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewExistenceAyb.Components.Coarse

/-!
# Equal supports with different multiplicities

`prop:equal-support`: for `k ≥ 2` the ribbons with rows `(k+1,k,k)` and `(k,k+1,k)`, listed from
the top, have the same irreducible constituents and the same descent sets, but different
multiplicities.
-/

namespace SkewExistenceAyb.Components

open Finset SkewGluing

variable {n k : ℕ}

/-- The shape has at most two rows. -/
def TwoRows (ν : n.Partition) : Prop := ∀ i, 2 ≤ i → part ν i = 0

noncomputable instance (ν : n.Partition) : Decidable (TwoRows ν) := Classical.dec _

/-- The Kostka number of a two-letter content. -/
theorem kostka_two {ν : n.Partition} {p q : ℕ} (hpq : p + q = n) (h2n : 2 ≤ n) :
    kostka (straight ν) ![p, q]
      = if TwoRows ν ∧ part ν 1 ≤ min p q then 1 else 0 := by
  by_cases h : TwoRows ν
  · have sum : part ν 0 + part ν 1 = n := by
      have s := sum_range_part ν
      rw [← sum_subset (range_mono h2n)] at s
      · simpa [sum_range_succ] using s
      · intro i _ hi
        rw [mem_range] at hi
        exact h i (not_lt.1 hi)
    rw [kostka_two_letters (ν := ν) rfl rfl h (part_antitone ν (Nat.zero_le 1)) sum hpq]
    exact if_congr (and_iff_right (show TwoRows ν from h)).symm rfl rfl
  · rw [ite_eq_right fun c => h c.1]
    unfold TwoRows at h
    push Not at h
    obtain ⟨i, hi, hne⟩ := h
    have third : 0 < part ν 2 :=
      lt_of_lt_of_le (Nat.pos_of_ne_zero hne) (part_antitone ν hi)
    have : IsEmpty {T : SSYT (straight ν) 2 // ∀ i, content T.1 i = ![p, q] i} := by
      refine ⟨fun ⟨T, _⟩ => ?_⟩
      have mem : ∀ r : ℕ, r ≤ 2 → (((r : ℤ), 0) : ℤ × ℤ) ∈ straight ν := fun r hr => by
        refine mem_straight.2 ⟨Int.natCast_nonneg _, le_rfl, ?_⟩
        simpa using lt_of_lt_of_le third (part_antitone ν hr)
      have a := (T.2 ⟨_, mem 0 (by omega)⟩ ⟨_, mem 1 (by omega)⟩ (by simp) le_rfl).2 rfl
        (by simp)
      have b := (T.2 ⟨_, mem 1 (by omega)⟩ ⟨_, mem 2 le_rfl⟩ (by simp) le_rfl).2 rfl
        (by simp)
      have c := (T.1 ⟨_, mem 2 le_rfl⟩).2
      simp only at a b
      omega
    exact Nat.card_of_isEmpty

theorem cutSet_eq_of_list {m : ℕ} (γ : Fin m → ℕ) (S : Finset ℕ)
    (h : ∀ c, c ∈ cutSet γ ↔ c ∈ S) : cutSet γ = S := Finset.ext h

/-- The bottom-up cut sets of the ribbons with rows `(k+1,k,k)` and `(k,k+1,k)`. -/
def cutsA (k : ℕ) : Finset ℕ := {k, 2 * k}

/-- The second cut set. -/
def cutsB (k : ℕ) : Finset ℕ := {k, 2 * k + 1}

theorem rib_pair {a b : ℕ} (hab : a ≠ b) (ha : a ∈ Ico 1 n) (hb : b ∈ Ico 1 n)
    (ν : n.Partition) :
    lrCoeff (ribbonDiagram n {a, b}) n ν
      = lrCoeff (lineDiagram n {a, b}) n ν - lrCoeff (lineDiagram n {a}) n ν
        - lrCoeff (lineDiagram n {b}) n ν + lrCoeff (lineDiagram n ∅) n ν := by
  have sub : ∀ T : Finset ℕ, T ⊆ {a, b} → T ⊆ Ico 1 n := fun T hT x hx => by
    rcases mem_insert.1 (hT hx) with h | h
    · exact h ▸ ha
    · rw [mem_singleton.1 h]
      exact hb
  have pair : ∀ f : Finset ℕ → ℤ, ∑ T ∈ ({a, b} : Finset ℕ).powerset, f T
      = f ∅ + f {b} + (f {a} + f {a, b}) := by
    intro f
    rw [sum_powerset_insert (by simpa using hab)]
    have single : ∀ g : Finset ℕ → ℤ, ∑ T ∈ ({b} : Finset ℕ).powerset, g T = g ∅ + g {b} := by
      intro g
      rw [show ({b} : Finset ℕ) = insert b ∅ from rfl, sum_powerset_insert (notMem_empty _)]
      simp
    rw [single f, single fun T => f (insert a T)]
    rfl
  have one : ∀ c : ℕ, ({c} : Finset ℕ) ⊆ Ico 1 n → ∀ f : Finset ℕ → ℤ,
      ∑ T ∈ ({c} : Finset ℕ).powerset, f T = f ∅ + f {c} := by
    intro c _ f
    rw [show ({c} : Finset ℕ) = insert c ∅ from rfl, sum_powerset_insert (notMem_empty _)]
    simp
  have ea : ({a} : Finset ℕ) ⊆ Ico 1 n := sub _ (by simp)
  have eb : ({b} : Finset ℕ) ⊆ Ico 1 n := sub _ (by simp)
  rw [lrCoeff_line_eq_sum_ribbon (sub _ Subset.rfl), lrCoeff_line_eq_sum_ribbon ea,
    lrCoeff_line_eq_sum_ribbon eb, lrCoeff_line_eq_sum_ribbon (empty_subset _), pair,
    one a ea, one b eb, powerset_empty, sum_singleton]
  ring

/-- The partial sums of a composition with two or three parts. -/
theorem cutSet_two (p q : ℕ) (hp : 0 < p) (hq : 0 < q) : cutSet ![p, q] = {p} := by
  refine cutSet_eq_of_list _ _ fun c => ?_
  have e0 : psum ![p, q] 0 = 0 := psum_zero _
  have e1 : psum ![p, q] 1 = p := by simpa [e0] using psum_succ ![p, q] 0
  have e2 : psum ![p, q] 2 = p + q := by simpa [e1] using psum_succ ![p, q] 1
  simp only [cutSet, mem_filter, mem_image, mem_range, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h0, h1⟩
    interval_cases j <;> omega
  · rintro rfl
    exact ⟨⟨1, by omega, e1⟩, hp, by omega⟩

theorem cutSet_three (p q r : ℕ) (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) :
    cutSet ![p, q, r] = {p, p + q} := by
  refine cutSet_eq_of_list _ _ fun c => ?_
  have e0 : psum ![p, q, r] 0 = 0 := psum_zero _
  have e1 : psum ![p, q, r] 1 = p := by simpa [e0] using psum_succ ![p, q, r] 0
  have e2 : psum ![p, q, r] 2 = p + q := by simpa [e1] using psum_succ ![p, q, r] 1
  have e3 : psum ![p, q, r] 3 = p + q + r := by simpa [e2] using psum_succ ![p, q, r] 2
  simp only [cutSet, mem_filter, mem_image, mem_range, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mem_insert,
    mem_singleton]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, h0, h1⟩
    interval_cases j <;> omega
  · rintro (rfl | rfl)
    · exact ⟨⟨1, by omega, e1⟩, hp, by omega⟩
    · exact ⟨⟨2, by omega, e2⟩, by omega, by omega⟩

theorem lrCoeff_ribbons_aux (hk : 2 ≤ k) (hn : n = 3 * k + 1) (ν : n.Partition) :
    lrCoeff (ribbonDiagram n (cutsB k)) n ν
        = lrCoeff (ribbonDiagram n (cutsA k)) n ν
          + (if TwoRows ν ∧ part ν 1 = k + 1 then 1 else 0)
      ∧ (TwoRows ν ∧ part ν 1 = k + 1 → lrCoeff (ribbonDiagram n (cutsB k)) n ν = k) := by
  have h2n : 2 ≤ n := by omega
  have mem : ∀ a, 1 ≤ a → a < n → a ∈ Ico 1 n := fun a h1 h2 => mem_Ico.2 ⟨h1, h2⟩
  have line : ∀ (S : Finset ℕ) (hS : S ⊆ Ico 1 n) {m : ℕ} (γ : Fin m → ℕ), ∑ j, γ j = n →
      cutSet γ = S → lrCoeff (lineDiagram n S) n ν = kostka (straight ν) γ :=
    fun S hS m γ hγ hc => lrCoeff_line hS hγ hc ν
  have two : ∀ p q, 0 < p → 0 < q → p + q = n →
      lrCoeff (lineDiagram n {p}) n ν
        = ((if TwoRows ν ∧ part ν 1 ≤ min p q then 1 else 0 : ℕ) : ℤ) := by
    intro p q hp hq h
    rw [line {p} (by simpa using mem p (by omega) (by omega)) ![p, q]
      (by simp [Fin.sum_univ_two, h]) (cutSet_two p q hp hq), kostka_two h h2n]
  set X : ℤ := lrCoeff (lineDiagram n {k, 2 * k}) n ν with hX
  have perm : lrCoeff (lineDiagram n {k, 2 * k + 1}) n ν = X := by
    have hA : ({k, 2 * k} : Finset ℕ) ⊆ Ico 1 n := by
      intro x hx
      rcases mem_insert.1 hx with h | h
      · exact h ▸ mem k (by omega) (by omega)
      · rw [mem_singleton.1 h]
        exact mem _ (by omega) (by omega)
    have hB : ({k, 2 * k + 1} : Finset ℕ) ⊆ Ico 1 n := by
      intro x hx
      rcases mem_insert.1 hx with h | h
      · exact h ▸ mem k (by omega) (by omega)
      · rw [mem_singleton.1 h]
        exact mem _ (by omega) (by omega)
    have cA : cutSet ![k, k, k + 1] = {k, 2 * k} := by
      rw [cutSet_three _ _ _ (by omega) (by omega) (by omega), two_mul]
    have cB : cutSet ![k, k + 1, k] = {k, 2 * k + 1} := by
      rw [cutSet_three _ _ _ (by omega) (by omega) (by omega),
        show k + (k + 1) = 2 * k + 1 by omega]
    rw [hX, line _ hB ![k, k + 1, k] (by simp [Fin.sum_univ_three]; omega) cB,
      line _ hA ![k, k, k + 1] (by simp [Fin.sum_univ_three]; omega) cA]
    have : (![k, k + 1, k] : Fin 3 → ℕ) = ![k, k, k + 1] ∘ Equiv.swap 1 2 := by
      funext i
      fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
    rw [this, kostka_comp_perm (isSkew_straight ν)]
  have A := rib_pair (n := n) (a := k) (b := 2 * k) (by omega) (mem _ (by omega) (by omega))
    (mem _ (by omega) (by omega)) ν
  have B := rib_pair (n := n) (a := k) (b := 2 * k + 1) (by omega) (mem _ (by omega) (by omega))
    (mem _ (by omega) (by omega)) ν
  rw [show cutsA k = {k, 2 * k} from rfl, show cutsB k = {k, 2 * k + 1} from rfl, A, B, perm,
    two (2 * k) (k + 1) (by omega) (by omega) (by omega),
    two (2 * k + 1) k (by omega) (by omega) (by omega),
    two k (2 * k + 1) (by omega) (by omega) (by omega), ← hX]
  have m1 : min (2 * k) (k + 1) = k + 1 := by omega
  have m2 : min (2 * k + 1) k = k := by omega
  have m3 : min k (2 * k + 1) = k := by omega
  rw [m1, m2, m3]
  constructor
  · have : ((if TwoRows ν ∧ part ν 1 ≤ k + 1 then 1 else 0 : ℕ) : ℤ)
        = ((if TwoRows ν ∧ part ν 1 ≤ k then 1 else 0 : ℕ) : ℤ)
          + if TwoRows ν ∧ part ν 1 = k + 1 then 1 else 0 := by
      by_cases h : TwoRows ν
      · simp only [h, true_and]
        split_ifs <;> push_cast <;> omega
      · simp [h]
    rw [this]
    ring
  · rintro ⟨h, h1⟩
    have sum : part ν 0 + part ν 1 = n := by
      have s := sum_range_part ν
      rw [← sum_subset (range_mono h2n)] at s
      · simpa [sum_range_succ] using s
      · intro i _ hi
        rw [mem_range] at hi
        exact h i (not_lt.1 hi)
    have h0 : part ν 0 = 2 * k := by omega
    have empty : lrCoeff (lineDiagram n ∅) n ν = 0 := by
      have c : cutSet ![n, 0] = ∅ := by
        refine cutSet_eq_of_list _ _ fun c => ?_
        have e1 : psum ![n, 0] 1 = n := by simpa [psum_zero] using psum_succ ![n, 0] 0
        have e2 : psum ![n, 0] 2 = n := by simpa [e1] using psum_succ ![n, 0] 1
        simp only [cutSet, mem_filter, mem_image, mem_range, Fin.sum_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, notMem_empty, iff_false]
        rintro ⟨⟨j, hj, rfl⟩, a, b⟩
        interval_cases j
        · rw [psum_zero] at a
          exact lt_irrefl _ a
        · omega
        · omega
      rw [line ∅ (empty_subset _) ![n, 0] (by simp [Fin.sum_univ_two]) c,
        kostka_two (by omega) h2n, ite_eq_right (fun c => by have := c.2; omega),
        Nat.cast_zero]
    have target : X = k := by
      have hA : ({k, 2 * k} : Finset ℕ) ⊆ Ico 1 n := by
        intro x hx
        rcases mem_insert.1 hx with q | q
        · exact q ▸ mem k (by omega) (by omega)
        · rw [mem_singleton.1 q]
          exact mem _ (by omega) (by omega)
      have cA : cutSet ![k + 1, k, k] = {k + 1, 2 * k + 1} := by
        rw [cutSet_three _ _ _ (by omega) (by omega) (by omega),
          show k + 1 + k = 2 * k + 1 by omega]
      have eq : kostka (straight ν) ![k, k, k + 1] = kostka (straight ν) ![k + 1, k, k] := by
        have : (![k, k, k + 1] : Fin 3 → ℕ) = ![k + 1, k, k] ∘ Equiv.swap 0 2 := by
          funext i
          fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
        rw [this, kostka_comp_perm (isSkew_straight ν)]
      have c3 : cutSet ![k, k, k + 1] = {k, 2 * k} := by
        rw [cutSet_three _ _ _ (by omega) (by omega) (by omega), two_mul]
      rw [hX, line _ hA ![k, k, k + 1] (by simp [Fin.sum_univ_three]; omega) c3, eq,
        kostka_target hk hn h0 h1 h]
    have no : ¬ (TwoRows ν ∧ part ν 1 ≤ k) := fun c => by
      have := c.2
      omega
    rw [empty, target]
    simp [no]

/-- The multiplicities of the two ribbons: they differ exactly at `ν = (2k, k+1)`, where they are
`k - 1` and `k`. -/
theorem lrCoeff_ribbons (hk : 2 ≤ k) (ν : (3 * k + 1).Partition) :
    lrCoeff (ribbonDiagram (3 * k + 1) (cutsB k)) (3 * k + 1) ν
        = lrCoeff (ribbonDiagram (3 * k + 1) (cutsA k)) (3 * k + 1) ν
          + (if TwoRows ν ∧ part ν 1 = k + 1 then 1 else 0)
      ∧ (TwoRows ν ∧ part ν 1 = k + 1 →
          lrCoeff (ribbonDiagram (3 * k + 1) (cutsB k)) (3 * k + 1) ν = k) :=
  lrCoeff_ribbons_aux hk rfl ν

/-- **`prop:equal-support`**: the two ribbons have the same constituents and the same descent sets
but different multiplicities. -/
theorem equal_support (hk : 2 ≤ k) :
    (∀ ν, lrCoeff (ribbonDiagram (3 * k + 1) (cutsA k)) (3 * k + 1) ν ≠ 0
        ↔ lrCoeff (ribbonDiagram (3 * k + 1) (cutsB k)) (3 * k + 1) ν ≠ 0)
      ∧ (∀ S, descentCount (ribbonDiagram (3 * k + 1) (cutsA k)) S ≠ 0
        ↔ descentCount (ribbonDiagram (3 * k + 1) (cutsB k)) S ≠ 0)
      ∧ ∃ ν, lrCoeff (ribbonDiagram (3 * k + 1) (cutsA k)) (3 * k + 1) ν = k - 1
        ∧ lrCoeff (ribbonDiagram (3 * k + 1) (cutsB k)) (3 * k + 1) ν = k := by
  set n := 3 * k + 1 with hn
  have sub : ∀ a b : ℕ, 1 ≤ a → a < n → 1 ≤ b → b < n → ({a, b} : Finset ℕ) ⊆ Ico 1 n := by
    intro a b a1 a2 b1 b2 x hx
    rcases mem_insert.1 hx with h | h
    · exact h ▸ mem_Ico.2 ⟨a1, a2⟩
    · rw [mem_singleton.1 h]
      exact mem_Ico.2 ⟨b1, b2⟩
  have hA : cutsA k ⊆ Ico 1 n := sub _ _ (by omega) (by omega) (by omega) (by omega)
  have hB : cutsB k ⊆ Ico 1 n := sub _ _ (by omega) (by omega) (by omega) (by omega)
  have sA := isSkew_ribbonDiagram hA
  have sB := isSkew_ribbonDiagram hB
  have cA := card_ribbonDiagram (n := n) (cutsA k)
  have cB := card_ribbonDiagram (n := n) (cutsB k)
  have hK : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have nnA := (spechtMod_equiv_sum_straight (K := ℚ) sA cA hK).1
  have both : ∀ ν : n.Partition,
      lrCoeff (ribbonDiagram n (cutsB k)) n ν
          = lrCoeff (ribbonDiagram n (cutsA k)) n ν
            + (if TwoRows ν ∧ part ν 1 = k + 1 then 1 else 0)
        ∧ (TwoRows ν ∧ part ν 1 = k + 1 → lrCoeff (ribbonDiagram n (cutsB k)) n ν = k) :=
    fun ν => lrCoeff_ribbons hk ν
  have support : ∀ ν, lrCoeff (ribbonDiagram n (cutsA k)) n ν ≠ 0
      ↔ lrCoeff (ribbonDiagram n (cutsB k)) n ν ≠ 0 := by
    intro ν
    obtain ⟨d, t⟩ := both ν
    by_cases h : TwoRows ν ∧ part ν 1 = k + 1
    · have b := t h
      rw [ite_eq_left h] at d
      constructor <;> intro _ <;> omega
    · rw [ite_eq_right h, add_zero] at d
      rw [d]
  refine ⟨support, fun S => descentCount_ne_zero_iff_of_support sA sB cA cB support S, ?_⟩
  obtain ⟨ν, h0, h1, h2⟩ := exists_partition_rows (n := n) (a := 2 * k) (b := k + 1)
    (by omega) (by omega) (by omega)
  obtain ⟨d, t⟩ := both ν
  have h : TwoRows ν ∧ part ν 1 = k + 1 := ⟨h2, h1⟩
  have b := t h
  rw [ite_eq_left h] at d
  exact ⟨ν, by omega, b⟩

end SkewExistenceAyb.Components
