-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SelfEmptyChartIndep.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SelfEmptyChartIndep.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SelfEmptyChartIndep.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.AlgIndepCount

/-!
# The coordinates of the empty finer are algebraically independent

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The empty finer"
(`rt:self-empty-coordinates`): at a complete finite raw cutoff `r(L+1) - 1` the coefficients
`φ_1, …, φ_L`, `g_{c,j}` and `q_{d,j}` (`0 ≤ j ≤ L`) are rational coordinates, their number is
`r(L+1) - 1`, and they are therefore algebraically independent.

Let `h_0 = 1, h_1, …, h_N`, `N = r(L+1) - 1`, and write `H P = Q` with `P = 1 - ∑ g_{c,j} z^{c+jr}`
(`c ∈ C`) and `Q = 1 + ∑_{j ≥ 1} φ_j z^{jr} + ∑_{d ∈ D} ∑_j q_{d,j} z^{d+jr}`, to degree `N`
(`ChartRecurrence`).  Since `P` has constant term `1`, every `h_n` is a polynomial in the
coordinates (`letter_mem_adjoin`).  With `|C| + |D| = r - 1` the number of coordinates is `N`, so
independence of the letters `h_1, …, h_N` gives independence of the coordinates
(`chart_algebraicIndependent`), and the `g, q` are independent over `ℚ[φ]`
(`chart_gq_independent`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Set

section chart

variable {K : Type} [CommRing K] [Algebra ℚ K] (r L : ℕ) (C D : Finset ℕ)

/-- The right side `Q_n`, the coefficient of `z^n` in `Q`, `n ≥ 1`. -/
def chartQ (φ : ℕ → K) (q : ℕ → ℕ → K) (n : ℕ) : K :=
  if r ∣ n then φ (n / r) else ∑ d ∈ D, if n % r = d then q d (n / r) else 0

/-- The coefficient of `z^n` in `H P = Q`, solved for `h_n`: `P` has constant term `1`. -/
def ChartRecurrence (h φ : ℕ → K) (g q : ℕ → ℕ → K) : Prop :=
  ∀ n, 1 ≤ n → n ≤ r * (L + 1) - 1 →
    h n = chartQ r D φ q n + ∑ c ∈ C, ∑ j ∈ range (n / r + 1),
      if c + j * r ≤ n then g c j * h (n - (c + j * r)) else 0

/-- The coordinate family: `g, q` (indexed by `C ⊕ D` and the levels) on the left, `φ_1, …, φ_L`
on the right. -/
def chartCoords (φ : ℕ → K) (g q : ℕ → ℕ → K) :
    (((C ⊕ D) × Fin (L + 1)) ⊕ Fin L) → K :=
  Sum.elim (fun p => Sum.elim (fun c => g c.1 p.2) (fun d => q d.1 p.2) p.1) (fun k => φ (k + 1))

variable {r L C D}

theorem letter_mem_adjoin {h φ : ℕ → K} {g q : ℕ → ℕ → K} (hr : 0 < r)
    (hC : ∀ c ∈ C, 0 < c) (hrec : ChartRecurrence r L C D h φ g q) (h0 : h 0 = 1) :
    ∀ n, n ≤ r * (L + 1) - 1 → h n ∈ Algebra.adjoin ℚ (Set.range (chartCoords L C D φ g q)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [h0]; exact Subalgebra.one_mem _
    have hnL : n / r ≤ L := by
      have : n < r * (L + 1) := by omega
      have := (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact this)
      omega
    rw [hrec n hpos hn]
    refine Subalgebra.add_mem _ ?_ (Subalgebra.sum_mem _ fun c hc => Subalgebra.sum_mem _ fun j hj => ?_)
    · unfold chartQ
      split_ifs with hd
      · have hq : 1 ≤ n / r := by
          obtain ⟨t, ht⟩ := hd
          rw [ht, Nat.mul_div_cancel_left t hr]
          rcases Nat.eq_zero_or_pos t with rfl | h'
          · omega
          · exact h'
        exact Algebra.subset_adjoin ⟨Sum.inr ⟨n / r - 1, by omega⟩, by simp [chartCoords]; congr 1; omega⟩
      · refine Subalgebra.sum_mem _ fun d hd' => ?_
        split_ifs with hnd
        · exact Algebra.subset_adjoin ⟨Sum.inl (Sum.inr ⟨d, hd'⟩, ⟨n / r, by omega⟩), by
            simp [chartCoords]⟩
        · exact Subalgebra.zero_mem _
    · split_ifs with hle
      · have hc0 := hC c hc
        have hjl : j ≤ n / r := by
          have := Finset.mem_range.mp hj
          omega
        refine Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨Sum.inl (Sum.inl ⟨c, hc⟩, ⟨j, by omega⟩),
          by simp [chartCoords]⟩) (ih _ (by omega) (by omega))
      · exact Subalgebra.zero_mem _

/-- **The coordinates are algebraically independent.**  If the letters `h_1, …, h_N` are
algebraically independent, `N = r (L + 1) - 1 = L + (|C| + |D|)(L + 1)`, then so are the coordinates
`g, q, φ_1, …, φ_L`. -/
theorem chart_algebraicIndependent [IsDomain K] {h φ : ℕ → K} {g q : ℕ → ℕ → K} (hr : 0 < r)
    (hC : ∀ c ∈ C, 0 < c) (hcd : C.card + D.card + 1 = r) (hrec : ChartRecurrence r L C D h φ g q)
    (h0 : h 0 = 1)
    (hy : AlgebraicIndependent ℚ (fun k : Fin (r * (L + 1) - 1) => h (k + 1))) :
    AlgebraicIndependent ℚ (chartCoords L C D φ g q) := by
  refine algebraicIndependent_of_adjoin_count _ _ hy
    (fun k => letter_mem_adjoin hr hC hrec h0 _ (by omega)) ?_
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe]
  have : r * (L + 1) - 1 = (C.card + D.card) * (L + 1) + L := by
    rw [← hcd]; ring_nf; omega
  omega

/-- **The `g, q` are independent over `ℚ[φ]`.** -/
theorem chart_gq_independent [IsDomain K] {h φ : ℕ → K} {g q : ℕ → ℕ → K} (hr : 0 < r)
    (hC : ∀ c ∈ C, 0 < c) (hcd : C.card + D.card + 1 = r) (hrec : ChartRecurrence r L C D h φ g q)
    (h0 : h 0 = 1)
    (hy : AlgebraicIndependent ℚ (fun k : Fin (r * (L + 1) - 1) => h (k + 1))) :
    AlgebraicIndependent (Algebra.adjoin ℚ (Set.range fun k : Fin L => φ (k + 1)))
      (fun p : (C ⊕ D) × Fin (L + 1) => Sum.elim (fun c : C => g c.1 p.2) (fun d : D => q d.1 p.2) p.1) :=
  ((AlgebraicIndependent.sumElim_iff).mp (chart_algebraicIndependent hr hC hcd hrec h0 hy)).2

/-- The residual `h_n - ∑ g h`, the coefficient of `z^n` in `H P`. -/
def chartR (r : ℕ) (C : Finset ℕ) (h : ℕ → K) (g : ℕ → ℕ → K) (n : ℕ) : K :=
  h n - ∑ c ∈ C, ∑ j ∈ range (n / r + 1), if c + j * r ≤ n then g c j * h (n - (c + j * r)) else 0

/-- The native low block: `K₀ x` at the row `i`, `∑_c [c ≤ i] h_{i-c} x_c`. -/
def chartLow (C : Finset ℕ) (h : ℕ → K) (x : ℕ → K) (i : ℕ) : K :=
  ∑ c ∈ C, (if c ≤ i then h (i - c) else 0) * x c

theorem chartR_update {r : ℕ} (hr : 0 < r) {C : Finset ℕ} {h : ℕ → K} {g : ℕ → ℕ → K}
    {x : ℕ → K} {m i : ℕ} (hi : i < r) (hg : ∀ c l, m ≤ l → g c l = 0) :
    chartR r C h (fun c l => if l = m then x c else g c l) (i + m * r) =
      chartR r C h g (i + m * r) - chartLow C h x i := by
  have hdiv : (i + m * r) / r = m := by
    rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hi]; ring
  unfold chartR chartLow
  rw [hdiv]
  have e1 : ∀ c ∈ C, ∑ l ∈ range m,
      (if c + l * r ≤ i + m * r then
        (fun c l => if l = m then x c else g c l) c l * h (i + m * r - (c + l * r))
      else 0) = ∑ l ∈ range m,
      (if c + l * r ≤ i + m * r then g c l * h (i + m * r - (c + l * r)) else 0) := by
    intro c _
    refine Finset.sum_congr rfl fun l hl => ?_
    have : l ≠ m := by have := Finset.mem_range.mp hl; omega
    simp [this]
  have e2 : ∀ c ∈ C, (if c + m * r ≤ i + m * r then
        (fun c l => if l = m then x c else g c l) c (m) *
          h (i + m * r - (c + m * r)) else 0) =
      (if c ≤ i then h (i - c) else 0) * x c := by
    intro c _
    by_cases hc : c ≤ i
    · have h1 : c + m * r ≤ i + m * r := by omega
      have h2 : i + m * r - (c + m * r) = i - c := by omega
      rw [if_pos h1, if_pos hc, h2]; simp [mul_comm]
    · have h1 : ¬ c + m * r ≤ i + m * r := by omega
      rw [if_neg h1, if_neg hc, zero_mul]
  have e3 : ∀ c ∈ C, (if c + m * r ≤ i + m * r then
        g c (m) * h (i + m * r - (c + m * r)) else 0) = 0 := by
    intro c _
    rw [hg c (m) (by omega)]; simp
  have e4 : ∀ c ∈ C, ∑ l ∈ range (m + 1),
      (if c + l * r ≤ i + m * r then
        (fun c l => if l = m then x c else g c l) c l * h (i + m * r - (c + l * r))
      else 0) = (∑ l ∈ range (m + 1),
      (if c + l * r ≤ i + m * r then g c l * h (i + m * r - (c + l * r)) else 0)) +
        (if c ≤ i then h (i - c) else 0) * x c := by
    intro c hc
    rw [Finset.sum_range_succ, Finset.sum_range_succ (n := m), e1 c hc, e2 c hc, e3 c hc]
    ring
  rw [Finset.sum_congr rfl e4, Finset.sum_add_distrib]
  ring

theorem chartR_congr {r : ℕ} {C : Finset ℕ} {h : ℕ → K} {g g' : ℕ → ℕ → K} {n m : ℕ}
    (hn : n / r < m) (hgg : ∀ c l, l < m → g' c l = g c l) :
    chartR r C h g' n = chartR r C h g n := by
  unfold chartR
  congr 1
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun l hl => ?_
  have : l < m := by have := Finset.mem_range.mp hl; omega
  rw [hgg c l this]

/-- **The native row equations, solved level by level.**  If the low block is onto, there are
coefficients `g_{c,j}` with `[z^{i+jr}] H P = 0` for every `i ∈ I` and every level `j < m`. -/
theorem exists_chartG {r : ℕ} (hr : 0 < r) {I C : Finset ℕ} {h : ℕ → K} (hI : ∀ i ∈ I, i < r)
    (hsol : ∀ b : ℕ → K, ∃ x : ℕ → K, ∀ i ∈ I, chartLow C h x i = b i) (m : ℕ) :
    ∃ g : ℕ → ℕ → K, (∀ c l, m ≤ l → g c l = 0) ∧
      ∀ j < m, ∀ i ∈ I, chartR r C h g (i + j * r) = 0 := by
  induction m with
  | zero => exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨g, hg0, hg⟩ := ih
    obtain ⟨x, hx⟩ := hsol (fun i => chartR r C h g (i + m * r))
    refine ⟨fun c l => if l = m then x c else g c l, ?_, ?_⟩
    · intro c l hl
      have : l ≠ m := by omega
      simp [this, hg0 c l (by omega)]
    · intro j hj i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjm | rfl
      · have hdiv : (i + j * r) / r = j := by
          rw [Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt (hI i hi)]; ring
        rw [chartR_congr (g := g) (m := m) (by omega) (fun c l hl => by simp [show l ≠ m by omega]),
          hg j hjm i hi]
      · rw [chartR_update hr (hI i hi) hg0, ← hx i hi]; ring

/-- **The chart exists.**  With `I ⊔ D = [1, r)` and the low block onto, the coordinates `g`, `φ`,
`q` exist with `H P = Q` to degree `r (L + 1) - 1`: the native row equations at the rows of `I`,
and `Φ_j`, `q_{d,j}` as the remaining coefficients of `H P`. -/
theorem exists_chart {r : ℕ} (hr : 0 < r) {I C D : Finset ℕ} {h : ℕ → K}
    (hI : ∀ i ∈ I, i < r) (hpart : ∀ m, 0 < m → m < r → m ∈ I ∨ m ∈ D) (hdisj : Disjoint I D)
    (hsol : ∀ b : ℕ → K, ∃ x : ℕ → K, ∀ i ∈ I, chartLow C h x i = b i) (L : ℕ) :
    ∃ (g : ℕ → ℕ → K) (φ : ℕ → K) (q : ℕ → ℕ → K), ChartRecurrence r L C D h φ g q := by
  obtain ⟨g, -, hg⟩ := exists_chartG hr hI hsol (L + 1)
  refine ⟨g, fun j => chartR r C h g (j * r), fun d j => chartR r C h g (d + j * r), ?_⟩
  intro n hn1 hn
  have hnL : n / r < L + 1 := by
    have : n < r * (L + 1) := by omega
    exact (Nat.div_lt_iff_lt_mul hr).mpr (by rw [Nat.mul_comm]; exact this)
  suffices hR : chartR r C h g n = chartQ r D (fun j => chartR r C h g (j * r))
      (fun d j => chartR r C h g (d + j * r)) n by
    rw [chartR] at hR
    linear_combination hR
  unfold chartQ
  by_cases hd : r ∣ n
  · rw [if_pos hd]
    obtain ⟨t, rfl⟩ := hd
    rw [Nat.mul_div_cancel_left t hr, Nat.mul_comm]
  · rw [if_neg hd]
    have hmod : 0 < n % r := Nat.pos_of_ne_zero fun h0 => hd (Nat.dvd_of_mod_eq_zero h0)
    have hmod' : n % r < r := Nat.mod_lt _ hr
    have hn' : n = n % r + (n / r) * r := by
      have := Nat.mod_add_div n r; rw [Nat.mul_comm (n / r) r]; omega
    rcases hpart _ hmod hmod' with hi | hdm
    · rw [Finset.sum_eq_zero fun d hd' => if_neg (fun h' => Finset.disjoint_left.mp hdisj hi
        (by rw [h']; exact hd'))]
      conv_lhs => rw [hn']
      exact hg (n / r) hnL _ hi
    · rw [Finset.sum_eq_single (n % r)]
      · rw [if_pos rfl]
        conv_lhs => rw [hn']
      · intro d _ hne; rw [if_neg (fun h' => hne h'.symm)]
      · intro h'; exact absurd hdm h'

end chart

end SkewRibbonRecognition
