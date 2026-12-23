-- TODO-COPIED: skew-area-induction/lean/SkewMarkedFactor/MomentCuts.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-marked-factor/lean/SkewMarkedFactor/MomentCuts.lean
/-
Copyright (c) 2026 John Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: John Shields
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating moment cuts

«Discrete interiors at a common period» (`sec:discrete`, `lem:moment-paths`) of
`shields-2026-skew-marked-factor.tex`.
-/

namespace SkewMarkedFactor

open scoped BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The alternating cut sum, computed by deciding whether to use the first available cut. -/
def momentCut (m : ℕ → K) (a b : ℕ) : List ℕ → K
  | [] => m (b - a)
  | c :: cs => momentCut m a b cs - m (c - a) * momentCut m c b cs

/-- Normalized beta moments, via the consecutive-moment recurrence. -/
def fractionalMoment (x : K) : ℕ → K
  | 0 => 1
  | n + 1 => fractionalMoment x n * ((n : K) + 1 - x) / ((n : K) + 2)

/-- Product form of the beta moments: the numerator is the rising product starting at `1-x`,
and the denominator is the product of `2, …, n+1`. -/
theorem fractionalMoment_product (x : K) (n : ℕ) :
    fractionalMoment x n = ∏ j ∈ Finset.range n, ((j : K) + 1 - x) / ((j : K) + 2) := by
  induction n with
  | zero => simp [fractionalMoment]
  | succ n ih =>
    rw [fractionalMoment, Finset.prod_range_succ, ← ih, mul_div_assoc]

/-- Every normalized moment is positive for `x < 1`. -/
theorem fractionalMoment_pos {x : K} (hx : x < 1) (n : ℕ) :
    0 < fractionalMoment x n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    rw [fractionalMoment]
    exact div_pos (mul_pos ih (by have := Nat.cast_nonneg (α := K) n; linarith)) (by positivity)

/-- For a fixed positive shift, the ratio of shifted moments increases with the base index. -/
theorem fractionalMoment_ratio {x : K} (hx₀ : 0 < x) (hx₁ : x < 1) (r : ℕ) :
    StrictMono (fun n => fractionalMoment x (n + r + 1) / fractionalMoment x n) := by
  apply strictMono_nat_of_lt_succ
  intro n
  let A := fractionalMoment x (n + r + 1)
  let B := fractionalMoment x n
  have hA : 0 < A := fractionalMoment_pos hx₁ _
  have hB : 0 < B := fractionalMoment_pos hx₁ _
  have hn : (0 : K) ≤ n := Nat.cast_nonneg _
  have hr : (0 : K) ≤ r := Nat.cast_nonneg _
  have hN : (0 : K) < (n : K) + 1 - x := by linarith
  have hD : (0 : K) < (n : K) + 2 := by linarith
  have ht : (0 : K) < (n : K) + r + 1 + 2 := by linarith
  have hs : ((n : K) + 1 - x) / ((n : K) + 2) <
      ((n : K) + r + 1 + 1 - x) / ((n : K) + r + 1 + 2) := by
    apply (div_lt_div_iff₀ hD ht).2
    nlinarith [mul_pos (show 0 < (r : K) + 1 by linarith) (show 0 < x + 1 by linarith)]
  have he : n + 1 + r + 1 = (n + r + 1) + 1 := by omega
  change A / B < fractionalMoment x (n + 1 + r + 1) / fractionalMoment x (n + 1)
  rw [he, fractionalMoment, fractionalMoment]
  change A / B < (A * (((n + r + 1 : ℕ) : K) + 1 - x) / _) / (B * _ / _)
  push_cast
  rw [mul_div_assoc B, mul_div_assoc A]
  apply (div_lt_div_iff₀ hB (mul_pos hB (div_pos hN hD))).2
  nlinarith [mul_lt_mul_of_pos_left hs (mul_pos hA hB)]

/-- **Differs from the paper's route.** Strictly increasing shifted moment ratios give cut
positivity directly, without constructing orthogonal polynomials or paths. At each cut the
comparison remainder is a nonnegative multiple of the positive suffix cut sum. -/
theorem fractional_moment_cut_pos {x : K} (hx₀ : 0 < x) (hx₁ : x < 1)
    (cuts : List ℕ) (hs : cuts.Pairwise (· < ·)) :
    (∀ a b, a < b → (∀ c ∈ cuts, a < c ∧ c < b) →
      0 < momentCut (fractionalMoment x) a b cuts) ∧
    (∀ a c b, a ≤ c → c < b → (∀ d ∈ cuts, c < d ∧ d < b) →
      fractionalMoment x (b - a) / fractionalMoment x (b - c) *
        momentCut (fractionalMoment x) c b cuts ≤ momentCut (fractionalMoment x) a b cuts) := by
  let m := fractionalMoment x
  have hm (n : ℕ) : 0 < m n := fractionalMoment_pos hx₁ n
  have hratio {a c d b : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d < b) :
      m (d - a) / m (d - c) ≤ m (b - a) / m (b - c) := by
    rcases eq_or_lt_of_le hac with rfl | hac
    · simp [(hm _).ne']
    · let r := c - a - 1
      have he₁ : d - a = d - c + r + 1 := by dsimp [r]; omega
      have he₂ : b - a = b - c + r + 1 := by dsimp [r]; omega
      rw [he₁, he₂]
      exact ((fractionalMoment_ratio hx₀ hx₁ r) (show d - c < b - c by omega)).le
  have hratio' {a c b : ℕ} (hac : a < c) (hcb : c < b) :
      m (c - a) < m (b - a) / m (b - c) := by
    let r := c - a - 1
    have he₁ : c - a = 0 + r + 1 := by dsimp [r]; omega
    have he₂ : b - a = b - c + r + 1 := by dsimp [r]; omega
    rw [he₁, he₂]
    have e := (fractionalMoment_ratio hx₀ hx₁ r) (show 0 < b - c by omega)
    change m (0 + r + 1) / m 0 < _ at e
    rw [show m 0 = 1 from rfl, div_one] at e
    exact e
  induction cuts with
  | nil =>
    refine ⟨fun a b _ _ => hm _, fun a c b _ _ _ => ?_⟩
    change m (b - a) / m (b - c) * m (b - c) ≤ m (b - a)
    rw [div_mul_cancel₀ _ (hm (b - c)).ne']
  | cons d cuts ih =>
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.mp hs
    obtain ⟨ih₁, ih₂⟩ := ih hs₂
    constructor
    · intro a b hab hcuts
      obtain ⟨had, hdb⟩ := hcuts d (by simp)
      have htail : ∀ e ∈ cuts, d < e ∧ e < b := fun e he =>
        ⟨hs₁ e he, (hcuts e (List.mem_cons_of_mem _ he)).2⟩
      have hpos := ih₁ d b hdb htail
      have hcmp := ih₂ a d b had.le hdb htail
      have hlt := mul_lt_mul_of_pos_right (hratio' had hdb) hpos
      exact sub_pos.mpr (hlt.trans_le hcmp)
    · intro a c b hac hcb hcuts
      obtain ⟨hcd, hdb⟩ := hcuts d (by simp)
      have hbound := ih₂ a c b hac hcb (fun e he => hcuts e (List.mem_cons_of_mem _ he))
      have hpos := ih₁ d b hdb fun e he =>
        ⟨hs₁ e he, (hcuts e (List.mem_cons_of_mem _ he)).2⟩
      have hcoef := (div_le_iff₀ (hm (d - c))).mp (hratio hac hcd.le hdb)
      have hmul := mul_le_mul_of_nonneg_right hcoef hpos.le
      change m (b - a) / m (b - c) *
          (momentCut m c b cuts - m (d - c) * momentCut m d b cuts) ≤
        momentCut m a b cuts - m (d - a) * momentCut m d b cuts
      linarith only [hbound, hmul, mul_assoc (m (b - a) / m (b - c)) (m (d - c))
        (momentCut m d b cuts)]

/-- Signed product for the consecutive blocks determined by a specified list of cuts. -/
def signedMomentBlocks (m : ℕ → K) (a b : ℕ) : List ℕ → K
  | [] => m (b - a)
  | c :: cs => -m (c - a) * signedMomentBlocks m c b cs

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The recursion sums exactly once over each subset of available cut positions. -/
theorem momentCut_eq_sublists_sum (m : ℕ → K) (a b : ℕ) (cuts : List ℕ) :
    momentCut m a b cuts =
      (cuts.sublists.map (signedMomentBlocks m a b)).sum := by
  induction cuts generalizing a with
  | nil => simp [momentCut, signedMomentBlocks]
  | cons c cuts ih =>
    simp only [List.sublists_cons, List.bind_eq_flatMap, List.map_flatMap, List.map_cons,
      List.map_nil, momentCut, signedMomentBlocks]
    rw [ih a, ih c]
    induction cuts.sublists with
    | nil => simp
    | cons l ls ih' =>
      simp only [List.map_cons, List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil]
      rw [← ih']
      ring

private def momentWeight (n : ℕ) : K := (n : K) * ((n : K) + 1)

private theorem momentWeight_nonneg (n : ℕ) : 0 ≤ momentWeight (K := K) n := by
  unfold momentWeight
  positivity

private theorem momentWeight_pos {n : ℕ} (h : 0 < n) : 0 < momentWeight (K := K) n := by
  unfold momentWeight
  exact mul_pos (by exact_mod_cast h) (by positivity)

private theorem momentWeight_ratio_mono {a c d b : ℕ} (hac : a ≤ c) (hcd : c ≤ d)
    (hdb : d ≤ b) :
    momentWeight (K := K) (d - a) ≤
      momentWeight (b - a) - momentWeight (b - c) + momentWeight (d - c) := by
  unfold momentWeight
  push_cast [Nat.cast_sub (hac.trans hcd), Nat.cast_sub (hac.trans (hcd.trans hdb)),
    Nat.cast_sub (hcd.trans hdb), Nat.cast_sub hcd]
  have h1 : (a : K) ≤ c := by exact_mod_cast hac
  have h2 : (d : K) ≤ b := by exact_mod_cast hdb
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]

/-- Alternating moment cut sum with one block weighted by its quadratic length. -/
def quadraticMomentCut (m : ℕ → K) (a b : ℕ) : List ℕ → K
  | [] => m (b - a) * momentWeight (b - a)
  | d :: ds => quadraticMomentCut m a b ds -
    m (d - a) * (quadraticMomentCut m d b ds + momentWeight (d - a) * momentCut m d b ds)

/-- The same ratio comparison proves positivity of the quadratically weighted sum.
The quadratic weights respect the ratio ordering by `momentWeight_ratio_mono`. -/
theorem fractional_quadratic_moment_cut_pos {x : K} (hx₀ : 0 < x) (hx₁ : x < 1)
    (cuts : List ℕ) (hs : cuts.Pairwise (· < ·)) :
    (∀ a b, a < b → (∀ c ∈ cuts, a < c ∧ c < b) →
      0 < quadraticMomentCut (fractionalMoment x) a b cuts) ∧
    (∀ a c b, a ≤ c → c < b → (∀ d ∈ cuts, c < d ∧ d < b) →
      fractionalMoment x (b - a) / fractionalMoment x (b - c) *
        (quadraticMomentCut (fractionalMoment x) c b cuts +
          (momentWeight (b - a) - momentWeight (b - c)) *
            momentCut (fractionalMoment x) c b cuts) ≤
        quadraticMomentCut (fractionalMoment x) a b cuts) := by
  let m := fractionalMoment x
  have hm (n : ℕ) : 0 < m n := fractionalMoment_pos hx₁ n
  have hratio {a c d b : ℕ} (hac : a ≤ c) (hcd : c ≤ d) (hdb : d < b) :
      m (d - a) ≤ m (b - a) / m (b - c) * m (d - c) := by
    apply (div_le_iff₀ (hm _)).mp
    rcases eq_or_lt_of_le hac with rfl | hac
    · simp [(hm _).ne']
    · let r := c - a - 1
      rw [show d - a = d - c + r + 1 by dsimp [r]; omega,
        show b - a = b - c + r + 1 by dsimp [r]; omega]
      exact ((fractionalMoment_ratio hx₀ hx₁ r) (show d - c < b - c by omega)).le
  have hratio' {a d b : ℕ} (had : a < d) (hdb : d < b) :
      m (d - a) < m (b - a) / m (b - d) := by
    let r := d - a - 1
    rw [show d - a = 0 + r + 1 by dsimp [r]; omega,
      show b - a = b - d + r + 1 by dsimp [r]; omega]
    have e := (fractionalMoment_ratio hx₀ hx₁ r) (show 0 < b - d by omega)
    change m (0 + r + 1) / m 0 < _ at e
    rw [show m 0 = 1 from rfl, div_one] at e
    exact e
  induction cuts with
  | nil =>
    refine ⟨fun a b hab _ => mul_pos (hm _) (momentWeight_pos (by omega)), ?_⟩
    intro a c b _ _ _
    change m (b - a) / m (b - c) *
      (m (b - c) * momentWeight (b - c) +
        (momentWeight (b - a) - momentWeight (b - c)) * m (b - c)) ≤
      m (b - a) * momentWeight (b - a)
    rw [show m (b - c) * momentWeight (b - c) +
        (momentWeight (b - a) - momentWeight (b - c)) * m (b - c) =
      m (b - c) * momentWeight (b - a) by ring, ← mul_assoc,
      div_mul_cancel₀ _ (hm _).ne']
  | cons d cuts ih =>
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.mp hs
    obtain ⟨ih₁, ih₂⟩ := ih hs₂
    have hordinary := (fractional_moment_cut_pos hx₀ hx₁ cuts hs₂).1
    constructor
    · intro a b hab hcuts
      obtain ⟨had, hdb⟩ := hcuts d (by simp)
      have htail : ∀ e ∈ cuts, d < e ∧ e < b := fun e he =>
        ⟨hs₁ e he, (hcuts e (List.mem_cons_of_mem _ he)).2⟩
      have hM := hordinary d b hdb htail
      have hG := ih₁ d b hdb htail
      have hbound := ih₂ a d b had.le hdb htail
      have hw : momentWeight (K := K) (d - a) ≤
          momentWeight (b - a) - momentWeight (b - d) := by
        simpa only [Nat.sub_self, momentWeight, Nat.cast_zero, zero_mul, add_zero] using
          momentWeight_ratio_mono (K := K) had.le le_rfl hdb.le
      have hpos : 0 < quadraticMomentCut m d b cuts +
          momentWeight (d - a) * momentCut m d b cuts :=
        add_pos_of_pos_of_nonneg hG (mul_nonneg (momentWeight_nonneg _) hM.le)
      have he := mul_lt_mul_of_pos_right (hratio' had hdb) hpos
      have hinc := mul_le_mul_of_nonneg_left (add_le_add
        (show quadraticMomentCut m d b cuts ≤ quadraticMomentCut m d b cuts from le_rfl)
        (mul_le_mul_of_nonneg_right hw hM.le))
        (div_nonneg (hm (b - a)).le (hm (b - d)).le)
      exact sub_pos.mpr ((he.trans_le hinc).trans_le hbound)
    · intro a c b hac hcb hcuts
      obtain ⟨hcd, hdb⟩ := hcuts d (by simp)
      have htail : ∀ e ∈ cuts, d < e ∧ e < b := fun e he =>
        ⟨hs₁ e he, (hcuts e (List.mem_cons_of_mem _ he)).2⟩
      have hM := hordinary d b hdb htail
      have hG := ih₁ d b hdb htail
      have hbound := ih₂ a c b hac hcb (fun e he => hcuts e (List.mem_cons_of_mem _ he))
      let R := m (b - a) / m (b - c)
      let W : K := momentWeight (b - a) - momentWeight (b - c)
      let G := quadraticMomentCut m d b cuts
      let M := momentCut m d b cuts
      have hle : m (d - a) * (G + momentWeight (d - a) * M) ≤
          R * m (d - c) * (G + (W + momentWeight (d - c)) * M) :=
        mul_le_mul (hratio hac hcd.le hdb)
          (add_le_add (show G ≤ G from le_rfl) (mul_le_mul_of_nonneg_right
            (momentWeight_ratio_mono hac hcd.le hdb.le) hM.le))
          (add_nonneg hG.le (mul_nonneg (momentWeight_nonneg _) hM.le))
          (mul_nonneg (div_nonneg (hm _).le (hm _).le) (hm _).le)
      change R * (quadraticMomentCut m c b cuts -
        m (d - c) * (G + momentWeight (d - c) * M) +
        W * (momentCut m c b cuts - m (d - c) * M)) ≤
        quadraticMomentCut m a b cuts - m (d - a) * (G + momentWeight (d - a) * M)
      change R * (quadraticMomentCut m c b cuts + W * momentCut m c b cuts) ≤
        quadraticMomentCut m a b cuts at hbound
      linarith only [hbound, hle, show R * (quadraticMomentCut m c b cuts -
        m (d - c) * (G + momentWeight (d - c) * M) +
        W * (momentCut m c b cuts - m (d - c) * M)) =
          R * (quadraticMomentCut m c b cuts + W * momentCut m c b cuts) -
          R * m (d - c) * (G + (W + momentWeight (d - c)) * M) by ring]

private def cutBlockWeight (a b : ℕ) : List ℕ → K
  | [] => momentWeight (b - a)
  | d :: ds => momentWeight (d - a) + cutBlockWeight d b ds

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The quadratic recursion gives exactly the sum weighted by the sum of the block weights. -/
theorem quadraticMomentCut_eq_sublists_sum (m : ℕ → K) (a b : ℕ) (cuts : List ℕ) :
    quadraticMomentCut m a b cuts =
      (cuts.sublists.map (fun ds => signedMomentBlocks m a b ds * cutBlockWeight a b ds)).sum := by
  induction cuts generalizing a with
  | nil => simp [quadraticMomentCut, signedMomentBlocks, cutBlockWeight]
  | cons d cuts ih =>
    simp only [List.sublists_cons, List.bind_eq_flatMap, List.map_flatMap, List.map_cons,
      List.map_nil, quadraticMomentCut, signedMomentBlocks, cutBlockWeight]
    rw [ih a, ih d, momentCut_eq_sublists_sum]
    induction cuts.sublists with
    | nil => simp
    | cons l ls ih' =>
      simp only [List.map_cons, List.flatMap_cons, List.sum_append, List.sum_cons, List.sum_nil]
      rw [← ih']
      ring

end SkewMarkedFactor

