-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Geometry/Arithmetic.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Geometry/Arithmetic.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Geometry/Arithmetic.lean (dependency closure of the cell admission)
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Horizon bounds, singleton splices and grouped periodicity

Formalizes `shields-2026-skew-ribbon-period.tex`, section "Periodic cores and actual boundary
comparisons" (`sec:geometry`; `eq:horizon-bounds`, `lem:propagation`, `eq:open-middle`,
`fig:splices`).

The arithmetic of the horizon bounds, the flag formulas of the singleton splice with the span they
leave, the range of the private comparison, and the grouping clause of `lem:propagation`
(the property `𝒯(D, v)` on a pair of boundary words implies `𝒯(hD, N mod hD)`).  The coding of a
composed chart that drives the first clause of `lem:propagation`, and the actual diagrams of
`prop:whole-structure`, `lem:phase-confinement`, are not formalized here.

Sorry-free.

**Differs from the paper's route.**  The two boundary words and the singleton diagonals are
abstract data (`ℕ → α` and a predicate on `ℕ`); grouping uses only the periodicity and the
singleton families, as the paper's proof does.
-/

namespace SkewRibbonPeriod

/-! ### Horizon bounds -/

/-- `eq:horizon-bounds`: with `p = A g`, `q = B g`, `B ≥ 2`, `0 < c < g`, outer spans at least two
and widths at least `c`, one has `N ≥ 2 max (p, q) + c` and `a = N - q - c ≥ q ≥ 2 g > c`. -/
theorem horizon_bounds {A B g c M J w u N : ℕ} (hB : 2 ≤ B) (hAB : B < A) (hc : c < g)
    (hM : 2 ≤ M) (hJ : 2 ≤ J) (hw : c ≤ w) (hu : c ≤ u) (hNp : N = A * g * M + w)
    (hNq : N = B * g * J + u) :
    2 * max (A * g) (B * g) + c ≤ N ∧ B * g ≤ N - B * g - c ∧ 2 * g ≤ B * g ∧
      c < 2 * g := by
  have hp : 2 * (A * g) ≤ A * g * M := by nlinarith [Nat.zero_le (A * g)]
  have hq : 2 * (B * g) ≤ B * g * J := by nlinarith [Nat.zero_le (B * g)]
  have hmax : max (A * g) (B * g) = A * g :=
    max_eq_left (Nat.mul_le_mul_right _ hAB.le)
  have hBg : 2 * g ≤ B * g := by nlinarith [Nat.zero_le g]
  refine ⟨?_, ?_, hBg, by omega⟩
  · rw [hmax]; omega
  · omega

/-- The shortened span `m = N - q` equals `a + c` for `a = N - q - c`. -/
theorem shortened_span {N q c : ℕ} (h : q + c ≤ N) : N - q = (N - q - c) + c := by omega

/-- The private comparison range of `fig:splices`: both `k` and `k + q` lie in
`𝓘 = {c+1, …, N-c-1}` exactly when `c < k < N - q - c`. -/
theorem private_comparison_range {N q c k : ℕ} :
    ((c + 1 ≤ k ∧ k ≤ N - c - 1) ∧ (c + 1 ≤ k + q ∧ k + q ≤ N - c - 1)) ↔
      (c < k ∧ k + q + c < N) := by
  omega

/-! ### Singleton splices -/

/-- The full upper flag of the splice at singleton contents `u < v`
(`X' = (X ∩ [1,u]) ∪ ((X ∩ (v,N]) - d)`, `d = v - u`). -/
def spliceUpper (X : Finset ℕ) (N u v : ℕ) : Finset ℕ :=
  (X.filter fun i => 1 ≤ i ∧ i ≤ u) ∪ ((X.filter fun i => v < i ∧ i ≤ N).image (· - (v - u)))

/-- The full lower flag of the splice at singleton contents `u < v`
(`Y' = (Y ∩ [0,u]) ∪ ((Y ∩ (v,N)) - d)`, `d = v - u`). -/
def spliceLower (Y : Finset ℕ) (N u v : ℕ) : Finset ℕ :=
  (Y.filter fun i => i ≤ u) ∪ ((Y.filter fun i => v < i ∧ i < N).image (· - (v - u)))

/-- Span of the splice: `N - (v - u)`. -/
def spliceSpan (N u v : ℕ) : ℕ := N - (v - u)

theorem spliceUpper_subset_range {X : Finset ℕ} {N u v : ℕ} (huv : u < v) (hvN : v ≤ N) :
    ∀ i ∈ spliceUpper X N u v, 1 ≤ i ∧ i ≤ spliceSpan N u v := by
  intro i hi
  simp only [spliceUpper, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hi
  unfold spliceSpan
  rcases hi with ⟨_, h1, h2⟩ | ⟨j, ⟨_, h1, h2⟩, rfl⟩
  · omega
  · omega

theorem spliceLower_subset_range {Y : Finset ℕ} {N u v : ℕ} (huv : u < v) (hvN : v ≤ N) :
    ∀ i ∈ spliceLower Y N u v, i ≤ spliceSpan N u v := by
  intro i hi
  simp only [spliceLower, Finset.mem_union, Finset.mem_filter, Finset.mem_image] at hi
  unfold spliceSpan
  rcases hi with ⟨_, h1⟩ | ⟨j, ⟨_, h1, h2⟩, rfl⟩
  · omega
  · omega

/-- The flag at `u` is retained (`1 ≤ u`). -/
theorem mem_spliceUpper_u {X : Finset ℕ} {N u v : ℕ} (hu : 1 ≤ u) (huv : u < v) :
    u ∈ spliceUpper X N u v ↔ u ∈ X := by
  simp only [spliceUpper, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨h, _⟩ | ⟨j, ⟨hj, h1, h2⟩, hju⟩)
    · exact h
    · omega
  · intro h; exact Or.inl ⟨h, hu, le_rfl⟩

theorem mem_spliceLower_u {Y : Finset ℕ} {N u v : ℕ} (huv : u < v) :
    u ∈ spliceLower Y N u v ↔ u ∈ Y := by
  simp only [spliceLower, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨h, _⟩ | ⟨j, ⟨hj, h1, h2⟩, hju⟩)
    · exact h
    · omega
  · intro h; exact Or.inl ⟨h, le_rfl⟩

/-- Entries of the kept part and of the translated part are separated by `u`, so cardinalities
add: the splice keeps exactly the flags in `[1,u]` and in `(v,N]`. -/
theorem card_spliceUpper (X : Finset ℕ) (N u v : ℕ) (huv : u < v) :
    (spliceUpper X N u v).card =
      (X.filter fun i => 1 ≤ i ∧ i ≤ u).card + (X.filter fun i => v < i ∧ i ≤ N).card := by
  unfold spliceUpper
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro i hi j hj h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
    simp only at h
    omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_image] at hi hi'
    obtain ⟨j, ⟨_, h1, h2⟩, rfl⟩ := hi'
    omega

theorem card_spliceLower (Y : Finset ℕ) (N u v : ℕ) (huv : u < v) :
    (spliceLower Y N u v).card =
      (Y.filter fun i => i ≤ u).card + (Y.filter fun i => v < i ∧ i < N).card := by
  unfold spliceLower
  rw [Finset.card_union_of_disjoint, Finset.card_image_of_injOn]
  · intro i hi j hj h
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hi hj
    simp only at h
    omega
  · rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [Finset.mem_filter, Finset.mem_image] at hi hi'
    obtain ⟨j, ⟨_, h1, h2⟩, rfl⟩ := hi'
    omega

/-- Both splices of `sec:geometry` remove span exactly `q`:
`sminus = Splice(S; a-1, N-c-1)` and `splus = Splice(S; c, q+c)` have span `m = N - q`
for `a = N - q - c`. -/
theorem splice_span_sminus {N q c : ℕ} (hq : 0 < q) (h : q + c + 1 ≤ N) :
    (N - q - c - 1 < N - c - 1) ∧ N - c - 1 - (N - q - c - 1) = q ∧
      spliceSpan N (N - q - c - 1) (N - c - 1) = N - q := by
  unfold spliceSpan; omega

theorem splice_span_splus {N q c : ℕ} (hq : 0 < q) :
    c < q + c ∧ q + c - c = q ∧ spliceSpan N c (q + c) = N - q := by
  unfold spliceSpan; omega

/-! ### Grouped periodicity -/

/-- The property `𝒯(D, v)` on two boundary words of a chart of span `N = L D + v`: both words are
`D`-periodic on the open middle `v < k < L D`, and the diagonals `v + j D` and `(j + 1) D - 1`
are singletons for `0 ≤ j < L`. -/
def Periodic {α : Type*} (D v N : ℕ) (A B : ℕ → α) (single : ℕ → Prop) : Prop :=
  (∀ k, v < k → k + D < (N / D) * D →
      A (k + D) = A k ∧ B (k + D) = B k) ∧
  ∀ j, j < N / D → single (v + j * D) ∧ single ((j + 1) * D - 1)

/-- Periodicity on an open interval with a period `D` iterates to the multiple `h D`. -/
theorem periodic_iterate {α : Type*} {D lo hi : ℕ} {A : ℕ → α}
    (hper : ∀ k, lo < k → k + D < hi → A (k + D) = A k) (h k : ℕ) (hk : lo < k)
    (hkh : k + h * D < hi) : A (k + h * D) = A k := by
  induction h with
  | zero => simp
  | succ n ih =>
    have e : k + (n + 1) * D = (k + n * D) + D := by ring
    rw [e, hper _ (by omega) (by rw [← e]; exact hkh)]
    exact ih (by rw [Nat.succ_mul] at hkh; omega)

/-- Grouping clause of `lem:propagation`: `𝒯(D, v)` implies `𝒯(h D, N mod h D)` for `v < D`,
`N = L D + v`.  The new open interval lies inside the old one and its singleton samples are old
samples. -/
theorem Periodic.group {α : Type*} {D v N h : ℕ} {A B : ℕ → α} {single : ℕ → Prop}
    (hD : 0 < D) (hh : 0 < h) (hv : v = N % D) (hT : Periodic D v N A B single) :
    Periodic (h * D) (N % (h * D)) N A B single := by
  have hL : N = (N / D) * D + v := by rw [hv]; rw [mul_comm]; exact (Nat.div_add_mod N D).symm
  set L := N / D with hLdef
  have hvD : v < D := by rw [hv]; exact Nat.mod_lt _ hD
  have hdiv : N / (h * D) = L / h := by
    rw [Nat.mul_comm h D, ← Nat.div_div_eq_div_mul]
  have hmod : N % (h * D) = (L % h) * D + v := by
    have e : N = (L / h) * (h * D) + ((L % h) * D + v) := by
      have := Nat.div_add_mod L h
      calc N = L * D + v := hL
        _ = (h * (L / h) + L % h) * D + v := by rw [this]
        _ = _ := by ring
    have hlt : (L % h) * D + v < h * D := by
      have : L % h + 1 ≤ h := Nat.mod_lt _ hh
      nlinarith
    rw [e, Nat.mul_comm (L / h), Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  unfold Periodic
  rw [hdiv, hmod]
  constructor
  · intro k hk hk2
    have hk2' : k + h * D < (L / h) * (h * D) := hk2
    have hLh : (L / h) * (h * D) ≤ L * D := by
      have : (L / h) * h ≤ L := Nat.div_mul_le_self L h
      calc (L / h) * (h * D) = ((L / h) * h) * D := by ring
        _ ≤ L * D := Nat.mul_le_mul_right _ this
    have hk0 : v < k := by omega
    constructor
    · exact periodic_iterate (fun k hk h2 => (hT.1 k hk h2).1) h k hk0 (lt_of_lt_of_le hk2' hLh)
    · exact periodic_iterate (fun k hk h2 => (hT.1 k hk h2).2) h k hk0 (lt_of_lt_of_le hk2' hLh)
  · intro j hj
    have hj : j < L / h := hj
    have hj' : (j + 1) * h ≤ L := by
      have := Nat.div_mul_le_self L h
      have h1 : j + 1 ≤ L / h := hj
      calc (j + 1) * h ≤ (L / h) * h := Nat.mul_le_mul_right _ h1
        _ ≤ L := this
    have hmh : L % h < h := Nat.mod_lt _ hh
    constructor
    · have e : L % h * D + v + j * (h * D) = v + (L % h + j * h) * D := by ring
      rw [e]
      exact (hT.2 _ (by nlinarith)).1
    · have e : (j + 1) * (h * D) - 1 = (((j + 1) * h - 1) + 1) * D - 1 := by
        have : ((j + 1) * h - 1) + 1 = (j + 1) * h := by
          have : 0 < (j + 1) * h := Nat.mul_pos (by omega) hh
          omega
        rw [this]; ring_nf
      rw [e]
      exact (hT.2 _ (by have : 0 < (j + 1) * h := Nat.mul_pos (by omega) hh; omega)).2

end SkewRibbonPeriod
