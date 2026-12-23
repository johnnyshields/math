/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRibbonPeriod.Aligned.Conormal.CapCut
import SkewRibbonPeriod.Aligned.Conormal.LowCut
import SkewRestorationBash.Exit.CutForestFormalReal

/-!
# Square cuts of proper weak forests are transported by a coframe product

A proper weak forest is recorded by its sorted row and column lists: rows and columns strictly
decreasing, each column at most its row, every column positive.  Its components are the blocks
`IsBlock I C s e`, and a square cut before `L` says every component whose first column is below
`L` has all its rows below `L` (`a14cut:paired`).  If a finite product of actual initial
coframes, with positive integer multiplicities as repetitions, agrees below degree `L` with a
product of references that all have square cuts before `L`, every actual forest has a square cut
before `L`.
-/

namespace SkewRestorationBash

open SkewRibbonPeriod SkewRibbonPeriod.Response

/-- A proper weak forest on `n` rows. -/
structure ProperForest (n : ℕ) where
  /-- The sorted rows. -/
  I : Fin n → ℤ
  /-- The sorted columns. -/
  C : Fin n → ℤ
  hI : StrictAnti I
  hC : StrictAnti C
  hle : ∀ i, C i ≤ I i
  hpos : ∀ j, 0 < C j

/-- A square cut before `L`: every component whose first column is below `L` has all rows
below `L`. -/
def ProperForest.SquareCutBefore {n : ℕ} (F : ProperForest n) (L : ℤ) : Prop :=
  ∀ s e, IsBlock F.I F.C s e → F.C e < L → F.I s < L

/-- A square cut before `L` is the lower cut at `L - 1`: the rows `≤ L - 1` are the columns
`≤ L - 1`. -/
theorem ProperForest.squareCutBefore_iff {n : ℕ} (F : ProperForest n) (L : ℤ) :
    F.SquareCutBefore L ↔ ∀ i, F.I i ≤ L - 1 ↔ F.C i ≤ L - 1 := by
  constructor
  · intro h
    exact lower_cut_of_no_straddle F.hI F.hC F.hle (c := L - 1) fun s e hb hce => by
      have := h s e hb (by omega)
      omega
  · intro hcut s e hb hCe
    have hdown : ∀ d : ℕ, ∀ k : Fin n, (k : ℕ) + d = e → (s : ℕ) ≤ k → F.I k ≤ L - 1 := by
      intro d
      induction d with
      | zero =>
        intro k hk _
        have : k = e := Fin.ext (by omega)
        subst this
        exact (hcut k).2 (by omega)
      | succ d ih =>
        intro k hk hsk
        have hk1 : (k : ℕ) + 1 < n := by have := e.2; omega
        have hnext := ih ⟨k + 1, hk1⟩ (by show (k : ℕ) + 1 + d = (e : ℕ); omega)
          (by show (s : ℕ) ≤ (k : ℕ) + 1; omega)
        have hlink : F.C k ≤ F.I ⟨k + 1, hk1⟩ := by
          have := hb.linked k hk1 hsk (by omega)
          simpa using this
        exact (hcut k).2 (by have hn : F.I ⟨k + 1, hk1⟩ ≤ L - 1 := hnext; omega)
    have hse := hb.le
    have := hdown ((e : ℕ) - s) s (by omega) le_rfl
    omega

section Products

variable {ι : Type*}

/-- A product of polynomials whose coefficients below `T` are fixed by `∂_{h_m}` has the same
property. -/
theorem coeff_prod_fixed [DecidableEq ι] (s : Finset ι) (A : ι → Polynomial LamK) (m : ℕ+)
    (T : ℕ) (h : ∀ k ∈ s, ∀ a < T, gradK m ((A k).coeff a) = 0) :
    ∀ t < T, gradK m ((∏ k ∈ s, A k).coeff t) = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro t _
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    intro t ht
    rw [Finset.prod_insert ha, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_eq_zero fun x hx => ?_
    have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    have h1 := h a (Finset.mem_insert_self a s) x.1 (by omega)
    have h2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk)) x.2 (by omega)
    simp only [Derivation.leibniz, smul_eq_mul, h1, h2, mul_zero, add_zero]

/-- The derivative of the degree-`t` coefficient of a product of coframes with constant term
one is the sum of the derivatives of the factors, when every lower coefficient is fixed. -/
theorem coeff_prod_sum [DecidableEq ι] (s : Finset ι) (A : ι → Polynomial LamK) (m : ℕ+) {t : ℕ}
    (ht : 0 < t) (hA0 : ∀ k ∈ s, (A k).coeff 0 = 1)
    (hlow : ∀ k ∈ s, ∀ a < t, gradK m ((A k).coeff a) = 0) :
    gradK m ((∏ k ∈ s, A k).coeff t) = ∑ k ∈ s, gradK m ((A k).coeff t) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one, Finset.sum_empty]
    rw [ite_eq_right (by omega)]
    simp
  | insert a s ha ih =>
    have hs0 : (∏ k ∈ s, A k).coeff 0 = 1 := by
      rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      exact Finset.prod_eq_one fun k hk => by
        rw [← Polynomial.coeff_zero_eq_eval_zero]; exact hA0 k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [gradK_coeff_mul_low m (hA0 a (Finset.mem_insert_self a s)) hs0 ht
      (hlow a (Finset.mem_insert_self a s))
      (fun b hb => coeff_prod_fixed s A m t
        (fun k hk => hlow k (Finset.mem_insert_of_mem hk)) b hb),
      ih (fun k hk => hA0 k (Finset.mem_insert_of_mem hk))
        (fun k hk => hlow k (Finset.mem_insert_of_mem hk))]

end Products

/-- **Transport of lower cuts by a coframe product** (`a14cut:paired` with positive integer
multiplicities, as repeated factors).  If a finite product of actual initial coframes agrees
through degree `c` with a finite product of references that all have the lower cut at `c`, every
actual forest has the lower cut at `c`. -/
theorem forest_family_cuts {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ι → ℕ} {n' : κ → ℕ}
    (F : ∀ k, ProperForest (n k)) (G : ∀ l, ProperForest (n' l)) {c N : ℤ}
    (hN : ∀ k i, (F k).I i < N)
    (hGcut : ∀ l i, (G l).I i ≤ c ↔ (G l).C i ≤ c)
    (hprod : ∀ t : ℕ, (t : ℤ) ≤ c →
      (∏ k, srcR (F k).I (F k).C).coeff t = (∏ l, srcR (G l).I (G l).C).coeff t) :
    ∀ k i, (F k).I i ≤ c ↔ (F k).C i ≤ c := by
  classical
  have : IsFormallyReal LamK := fractionField_mvPolynomial_isFormallyReal ℕ+
  let Str : ℤ → ℤ → Prop := fun m t => ∃ k s e, IsBlock (F k).I (F k).C s e ∧
    (F k).I s = m ∧ (F k).C e = t ∧ t ≤ c ∧ c < m
  have hno : ∀ m t, ¬ Str m t := by
    intro m0 t0 h0
    have hbdd : ∃ b : ℤ, ∀ z : ℤ, (∃ t, Str z t) → z ≤ b := by
      refine ⟨N, ?_⟩
      rintro z ⟨t, k, s, e, -, hs, -⟩
      have := hN k s
      omega
    obtain ⟨m, ⟨t1, hm1⟩, hmax⟩ := Int.exists_greatest_of_bdd hbdd ⟨m0, t0, h0⟩
    have hbdd' : ∃ b : ℤ, ∀ z : ℤ, Str m z → b ≤ z := by
      refine ⟨0, ?_⟩
      rintro z ⟨k, s, e, -, -, he, -⟩
      have := (F k).hpos e
      omega
    obtain ⟨t, ht1, htmin⟩ := Int.exists_least_of_bdd hbdd' ⟨t1, hm1⟩
    obtain ⟨k0, s0, e0, hb0, hs0, he0, htc, hcm⟩ := ht1
    have ht0 : 0 < t := by
      have := (F k0).hpos e0
      omega
    set mP : ℕ+ := ⟨m.toNat, by omega⟩ with hmPdef
    have hmP : (((mP : ℕ+) : ℕ) : ℤ) = m := by simp only [hmPdef, PNat.mk_coe]; omega
    set dP : ℕ+ := ⟨(m - t).toNat, by omega⟩ with hdPdef
    have hdP : (((dP : ℕ+) : ℕ) : ℤ) = ((mP : ℕ) : ℤ) - t := by
      simp only [hdPdef, PNat.mk_coe]; omega
    have hcm' : c < ((mP : ℕ) : ℤ) := by omega
    have hmaxk : ∀ k s e, IsBlock (F k).I (F k).C s e → (F k).C e ≤ c → c < (F k).I s →
        (F k).I s ≤ ((mP : ℕ) : ℤ) :=
      fun k s e hb h1 h2 => by
        rw [hmP]
        exact hmax _ ⟨(F k).C e, k, s, e, hb, rfl, rfl, h1, h2⟩
    have hmink : ∀ k s e, IsBlock (F k).I (F k).C s e → (F k).C e ≤ c →
        (F k).I s = ((mP : ℕ) : ℤ) → t ≤ (F k).C e :=
      fun k s e hb h1 h2 => htmin _ ⟨k, s, e, hb, by rw [h2, hmP], rfl, h1, hcm⟩
    let A : ι → Polynomial LamK := fun k => srcR (F k).I (F k).C
    let B : κ → Polynomial LamK := fun l => srcR (G l).I (G l).C
    have hlowk : ∀ k, ∀ a : ℕ, (a : ℤ) < t → gradK mP ((A k).coeff a) = 0 := fun k =>
      side_low (F k).hI (F k).hC (F k).hle (F k).hpos (hmaxk k) (hmink k) hcm' htc
    have hmovek := fun k => side_move (F k).hI (F k).hC (F k).hle (F k).hpos (hmaxk k) (hmink k)
      hcm' htc ht0
    let y : ι → LamK := fun k => gradK mP ((A k).coeff t.toNat)
    have hric : ∀ k, gradK dP (y k) = y k ^ 2 := by
      intro k
      by_cases hy : y k = 0
      · rw [hy]; simp
      · exact (hmovek k).1 hy dP hdP
    have hA0 : ∀ k, (A k).coeff 0 = 1 := fun k => srcR_coeff_zero (F k).hpos
    have htn : 0 < t.toNat := by omega
    have hsum : ∑ k, y k = 0 := by
      have h1 := coeff_prod_sum Finset.univ A mP htn (fun k _ => hA0 k)
        (fun k _ a ha => hlowk k a (by omega))
      have h2 : gradK mP ((∏ l, B l).coeff t.toNat) = 0 :=
        coeff_prod_fixed Finset.univ B mP (c.toNat + 1)
          (fun l _ a ha => gradK_srcR_coeff_low (G l).I (G l).C
            (jt_det_ne_zero (G l).hI (G l).hC (G l).hle) (fun j => (G l).hpos j |>.le)
            (hGcut l) hcm' (by omega)) t.toNat (by omega)
      rw [← hprod t.toNat (by omega)] at h2
      rw [h1] at h2
      exact h2
    have hsq : ∑ k, y k * y k = 0 := by
      have := congrArg (gradK dP) hsum
      rw [map_sum, map_zero] at this
      simpa only [hric, sq] using this
    have hy0 : ∀ k, y k = 0 := by
      intro k
      have h1 := Finset.add_sum_erase Finset.univ (fun i => y i * y i) (Finset.mem_univ k)
      rw [hsq] at h1
      have h2 : y k * y k = 0 :=
        IsFormallyReal.eq_zero_of_add_right (IsSumSq.mul_self _)
          (IsSumSq.sum fun i _ => IsSumSq.mul_self _) h1
      exact IsReduced.eq_zero _ ⟨2, by rw [sq]; exact h2⟩
    exact (hmovek k0).2 ⟨s0, e0, hb0, by rw [hs0, hmP], he0⟩ (hy0 k0)
  intro k
  exact lower_cut_of_no_straddle (F k).hI (F k).hC (F k).hle (c := c) fun s e hb hce => by
    by_contra h
    exact hno _ _ ⟨k, s, e, hb, rfl, rfl, hce, not_le.mp h⟩

/-- The rows of a proper forest are bounded above. -/
theorem ProperForest.exists_bound {n : ℕ} (F : ProperForest n) : ∃ N : ℤ, ∀ i, F.I i < N :=
  ⟨1 + ∑ i, |F.I i|, fun i => by
    have h1 : |F.I i| ≤ ∑ j, |F.I j| :=
      Finset.single_le_sum (f := fun j => |F.I j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 := le_abs_self (F.I i)
    omega⟩

/-- **`a14cut:paired`.**  Let `C₋, C₊` be proper weak forests with square cuts before `L`, and
`G₋, G₊` proper weak forests with `G₋ G₊ = C₋ C₊` modulo `z^L` for their initial coframes.  Then
`G₋` and `G₊` have square cuts before `L`.

**Differs from the paper's route.**  The paper clears denominators in the top-monic logarithmic derivative of the
product.  Here, at the greatest straddling top and the least bottom, each actual factor has response
`y` with the corner Riccati identity `∂y = y²`; the product forces `∑ y = 0`, hence `∑ y² = 0`, and
formal reality of the fraction field of a polynomial ring finishes.  The paper keeps its route
because it is elementary and the top-response lemma it uses is cited elsewhere. -/
theorem paired_square_cut {n₁ n₂ m₁ m₂ : ℕ} (G₁ : ProperForest n₁) (G₂ : ProperForest n₂)
    (C₁ : ProperForest m₁) (C₂ : ProperForest m₂) (L : ℕ)
    (hC₁ : C₁.SquareCutBefore L) (hC₂ : C₂.SquareCutBefore L)
    (hprod : ∀ t < L, (srcR G₁.I G₁.C * srcR G₂.I G₂.C).coeff t =
      (srcR C₁.I C₁.C * srcR C₂.I C₂.C).coeff t) :
    G₁.SquareCutBefore L ∧ G₂.SquareCutBefore L := by
  obtain ⟨N₁, hN₁⟩ := G₁.exists_bound
  obtain ⟨N₂, hN₂⟩ := G₂.exists_bound
  let F : ∀ b : Bool, ProperForest (Bool.rec n₁ n₂ b) := fun b => Bool.rec G₁ G₂ b
  let G : ∀ b : Bool, ProperForest (Bool.rec m₁ m₂ b) := fun b => Bool.rec C₁ C₂ b
  have hcut := forest_family_cuts F G (c := (L : ℤ) - 1) (N := max N₁ N₂)
    (fun k i => by
      cases k
      · exact lt_of_lt_of_le (hN₁ i) (le_max_left _ _)
      · exact lt_of_lt_of_le (hN₂ i) (le_max_right _ _))
    (fun l i => by
      cases l
      · exact (C₁.squareCutBefore_iff L).mp hC₁ i
      · exact (C₂.squareCutBefore_iff L).mp hC₂ i)
    (fun t ht => by
      have h := hprod t (by omega)
      simp only [Fintype.prod_bool]
      show (srcR G₂.I G₂.C * srcR G₁.I G₁.C).coeff t =
        (srcR C₂.I C₂.C * srcR C₁.I C₁.C).coeff t
      rw [mul_comm (srcR G₂.I G₂.C), mul_comm (srcR C₂.I C₂.C)]
      exact h)
  exact ⟨(G₁.squareCutBefore_iff L).mpr (hcut false), (G₂.squareCutBefore_iff L).mpr (hcut true)⟩

end SkewRestorationBash
