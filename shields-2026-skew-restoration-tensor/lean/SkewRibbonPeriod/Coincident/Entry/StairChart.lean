-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Entry/StairChart.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Entry/StairChart.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Entry/StairChart.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.ChartBorder
import SkewRibbonPeriod.Coincident.Entry.BandInverse

/-!
# The top-degree marked matrix with a different block in each band

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, `lem:coincident-reader`): the marked matrix of the coincident source whose band
`a` carries its own component `B_a`, with row residues `J_a` and column residues `K_a`.

`chartMatV` is the top-degree marked matrix of rows `{L g + τ} ∪ ⋃_a (a g + J_a)` and columns
`{τ} ∪ ⋃_a (a g + K_a)`, every `J_a, K_a ⊆ [0, u]` carrying the port residues `u ∈ J_a`, `0 ∈ K_a`
at the common indices `j₀`, `k₀`.  `chartMatV_eq` identifies it with `stairBorder`: the diagonal
blocks `M(B_a) = (topE (J_a j) (K_a k))`, the couplings `x_{a-b}` at the ports, the end column of
the phase `τ` at band `0` and the end row at band `L`.  At constant labels it is `chartMat`
(`chartMatV_const`).  Only the uniqueness of the port labels is assumed, not injectivity.

Bands of different sizes are handled by padding to a common index type: `chartMatP` takes
`Option`-valued labels, a dummy row and dummy column of one band meeting in `1`, and
`chartMatP_eq` identifies it with `stairBorder` on the padded blocks `padBlock`, `diag(M(B_a), 1)`
up to the order of the indices.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K] {n : Type*} [DecidableEq n]

/-- The row beta of a marked row, with the row residues `Jv a` of band `a`. -/
def rowBetaV (g L τ : ℕ) (Jv : ℕ → n → ℕ) : (Fin (L + 1) × n) ⊕ Unit → ℕ
  | Sum.inl p => p.1 * g + Jv p.1 p.2
  | Sum.inr _ => L * g + τ

/-- The column beta of a marked column, with the column residues `Kv b` of band `b`. -/
def colBetaV (g τ : ℕ) (Kv : ℕ → n → ℕ) (L : ℕ) : (Fin (L + 1) × n) ⊕ Unit → ℕ
  | Sum.inl p => p.1 * g + Kv p.1 p.2
  | Sum.inr _ => τ

/-- The top-degree marked matrix of the coincident source with a block in each band. -/
def chartMatV (g u L τ : ℕ) (Jv Kv : ℕ → n → ℕ) (lo x : ℕ → K) :
    Matrix ((Fin (L + 1) × n) ⊕ Unit) ((Fin (L + 1) × n) ⊕ Unit) K :=
  Matrix.of fun p q => topE g u lo x (rowBetaV g L τ Jv p) (colBetaV g τ Kv L q)

omit [DecidableEq n] in
theorem chartMatV_const (g u L τ : ℕ) (Jv Kv : n → ℕ) (lo x : ℕ → K) :
    chartMatV g u L τ (fun _ => Jv) (fun _ => Kv) lo x = chartMat g u L τ Jv Kv lo x := by
  ext p q
  rcases p with ⟨a, j⟩ | ⟨⟩ <;> rcases q with ⟨b, k⟩ | ⟨⟩ <;> rfl

variable {g u L τ : ℕ} {Jv Kv : ℕ → n → ℕ} {lo x : ℕ → K}

/-- **The chart matrix with a different block in each band is the bordered band-staircase
matrix.** -/
theorem chartMatV_eq [Fintype n] (hu : u < g) (hτ0 : 0 < τ) (hτu : τ < u) (hL : 0 < L)
    (hJ : ∀ a j, Jv a j ≤ u) (hK : ∀ a k, Kv a k ≤ u) {j0 k0 : n}
    (hJu : ∀ a j, Jv a j = u → j = j0) (hK0 : ∀ a k, Kv a k = 0 → k = k0)
    (hj0 : ∀ a, Jv a j0 = u) (hk0 : ∀ a, Kv a k0 = 0) :
    chartMatV g u L τ Jv Kv lo x =
      stairBorder L (fun a => Matrix.of fun j k => topE g u lo x (Jv a j) (Kv a k)) x j0 k0
        (fun j => topE g u lo x (Jv 0 j) τ) (fun k => topE g u lo x τ (Kv L k)) := by
  have hg : τ < g := by omega
  have hup : ∀ (b m j k : ℕ), j ≤ u → k ≤ u →
      topE g u lo x ((b + m + 1) * g + j) (b * g + k) = if j = u ∧ k = 0 then x (m + 1) else 0 :=
    fun b m j k hj hk => topE_upper_band g u lo x hj hk hu b m
  ext p q
  rcases p with ⟨a, j⟩ | ⟨⟩ <;> rcases q with ⟨b, k⟩ | ⟨⟩
  · simp only [chartMatV, stairBorder, stairMat, rowBetaV, colBetaV, fromBlocks_apply₁₁, of_apply]
    rcases lt_trichotomy (a : ℕ) b with hab | hab | hab
    · rw [topE_lower_band g u lo x (by have := hJ a j; omega) a b hab]
      simp [show (a : ℕ) ≠ b by omega, show ¬ (b : ℕ) < a by omega]
    · rw [hab, topE_same_band g u lo x (by have := hJ b j; omega) (by have := hK b k; omega)]
      simp
    · obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = b + m + 1 := ⟨a - b - 1, by omega⟩
      have e := hup b m _ _ (hJ a j) (hK b k)
      rw [← hm] at e
      have h1 : (a : ℕ) ≠ b := by omega
      have h3 : (a : ℕ) - b = m + 1 := by omega
      rw [e]
      simp only [h1, hab, if_false, if_true, rankOne, of_apply, h3]
      by_cases hc : j = j0 ∧ k = k0
      · obtain ⟨rfl, rfl⟩ := hc
        simp [hj0, hk0]
      · have : ¬ (Jv a j = u ∧ Kv b k = 0) := fun ⟨e1, e2⟩ =>
          hc ⟨hJu a j e1, hK0 b k e2⟩
        simp only [this, hc, if_false]
  · simp only [chartMatV, stairBorder, rowBetaV, colBetaV, fromBlocks_apply₁₂, stairEndCol,
      of_apply]
    by_cases ha : (a : ℕ) = 0
    · rw [ha]; simp
    · obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = 0 + m + 1 := ⟨a - 1, by omega⟩
      have := hup 0 m (Jv a j) τ (hJ a j) (by omega)
      rw [← hm] at this
      simp only [zero_mul, zero_add] at this ⊢
      rw [this]
      have h2 : ¬ (Jv a j = u ∧ τ = 0) := fun ⟨_, h⟩ => by omega
      simp [ha, h2]
  · simp only [chartMatV, stairBorder, rowBetaV, colBetaV, fromBlocks_apply₂₁, stairEndRow,
      of_apply]
    by_cases hb : (b : ℕ) = L
    · rw [hb, topE_same_band g u lo x hg (by have := hK L k; omega)]
      simp
    · obtain ⟨m, hm⟩ : ∃ m, L = b + m + 1 := ⟨L - b - 1, by have := b.2; omega⟩
      have := hup b m τ (Kv b k) (by omega) (hK b k)
      rw [← hm] at this
      rw [this]
      have h2 : ¬ (τ = u ∧ Kv b k = 0) := fun ⟨h, _⟩ => by omega
      simp [h2, hb]
  · simp only [chartMatV, stairBorder, rowBetaV, colBetaV, fromBlocks_apply₂₂, of_apply]
    change topE g u lo x (L * g + τ) τ = 0
    obtain ⟨m, hm⟩ : ∃ m, L = 0 + m + 1 := ⟨L - 1, by omega⟩
    have := hup 0 m τ τ (by omega) (by omega)
    rw [← hm] at this
    simp only [zero_mul, zero_add] at this
    rw [this]
    have h2 : ¬ (τ = u ∧ τ = 0) := fun ⟨h, _⟩ => by omega
    simp [h2]

/-! ### Bands of different sizes -/

/-- The padded chart matrix: band `a` carries the actual rows `j` with `Jv a j = some β` and the
actual columns `k` with `Kv a k = some γ`; a dummy row `(a, j)` and a dummy column `(a, j)` meet in
`1`, and every other entry on a dummy row or column is `0`. -/
def chartMatP (g u L τ : ℕ) (Jv Kv : ℕ → n → Option ℕ) (lo x : ℕ → K) :
    Matrix ((Fin (L + 1) × n) ⊕ Unit) ((Fin (L + 1) × n) ⊕ Unit) K :=
  Matrix.of fun p q =>
    match p, q with
    | Sum.inl (a, j), Sum.inl (b, k) =>
      match Jv a j, Kv b k with
      | some β, some γ => topE g u lo x (a * g + β) (b * g + γ)
      | none, none => if a = b ∧ j = k then 1 else 0
      | _, _ => 0
    | Sum.inl (a, j), Sum.inr _ =>
      match Jv a j with
      | some β => topE g u lo x (a * g + β) τ
      | none => 0
    | Sum.inr _, Sum.inl (b, k) =>
      match Kv b k with
      | some γ => topE g u lo x (L * g + τ) (b * g + γ)
      | none => 0
    | Sum.inr _, Sum.inr _ => topE g u lo x (L * g + τ) τ

/-- The padded block of band `a`: `topE` on actual pairs, `1` on a dummy diagonal pair. -/
def padBlock (g u : ℕ) (lo x : ℕ → K) (Jv Kv : ℕ → n → Option ℕ) (a : ℕ) : Matrix n n K :=
  Matrix.of fun j k =>
    match Jv a j, Kv a k with
    | some β, some γ => topE g u lo x β γ
    | none, none => if j = k then 1 else 0
    | _, _ => 0

/-- **The padded chart matrix is the bordered band-staircase matrix of the padded blocks.**  Every
`Jv a`, `Kv a` takes values in `[0, u]`, the port `j₀`, `k₀` is actual in every band with labels
`u` and `0`, and no other row has label `u` nor any other column label `0`. -/
theorem chartMatP_eq [Fintype n] {g u L τ : ℕ} {Jv Kv : ℕ → n → Option ℕ} {lo x : ℕ → K}
    (hu : u < g) (hτ0 : 0 < τ) (hτu : τ < u) (hL : 0 < L)
    (hJ : ∀ a j β, Jv a j = some β → β ≤ u) (hK : ∀ a k γ, Kv a k = some γ → γ ≤ u) {j0 k0 : n}
    (hJu : ∀ a j, Jv a j = some u → j = j0) (hK0 : ∀ a k, Kv a k = some 0 → k = k0)
    (hj0 : ∀ a, Jv a j0 = some u) (hk0 : ∀ a, Kv a k0 = some 0) :
    chartMatP g u L τ Jv Kv lo x =
      stairBorder L (padBlock g u lo x Jv Kv) x j0 k0
        (fun j => match Jv 0 j with | some β => topE g u lo x β τ | none => 0)
        (fun k => match Kv L k with | some γ => topE g u lo x τ γ | none => 0) := by
  -- the actual entries, from `chartMatV_eq` with the dummy labels sent to `0` (rows), `u` (columns)
  set Jd : ℕ → n → ℕ := fun a j => (Jv a j).getD 0
  set Kd : ℕ → n → ℕ := fun a k => (Kv a k).getD u
  have hu0 : 0 < u := by omega
  have hV := chartMatV_eq (K := K) (lo := lo) (x := x) (Jv := Jd) (Kv := Kd) (τ := τ) hu hτ0 hτu hL
    (fun a j => by
      simp only [Jd]; cases h : Jv a j with
      | none => simp
      | some β => simpa using hJ a j β h)
    (fun a k => by
      simp only [Kd]; cases h : Kv a k with
      | none => simp
      | some γ => simpa using hK a k γ h)
    (j0 := j0) (k0 := k0)
    (fun a j e => by
      simp only [Jd] at e; cases h : Jv a j with
      | none => rw [h, Option.getD_none] at e; omega
      | some β => rw [h, Option.getD_some] at e; exact hJu a j (by rw [h, e]))
    (fun a k e => by
      simp only [Kd] at e; cases h : Kv a k with
      | none => rw [h, Option.getD_none] at e; omega
      | some γ => rw [h, Option.getD_some] at e; exact hK0 a k (by rw [h, e]))
    (fun a => by simp [Jd, hj0]) (fun a => by simp [Kd, hk0])
  ext p q
  have e := congrFun (congrFun hV p) q
  have hj0' : ∀ a j, Jv a j = none → j ≠ j0 := fun a j h h' => by rw [h', hj0] at h; simp at h
  have hk0' : ∀ a k, Kv a k = none → k ≠ k0 := fun a k h h' => by rw [h', hk0] at h; simp at h
  rcases p with ⟨a, j⟩ | ⟨⟩ <;> rcases q with ⟨b, k⟩ | ⟨⟩
  · simp only [chartMatV, chartMatP, rowBetaV, colBetaV, of_apply, stairBorder, stairMat,
      fromBlocks_apply₁₁] at e ⊢
    by_cases hab : (a : ℕ) = b
    · have hab' : a = b := Fin.ext hab
      subst hab'
      cases hj : Jv a j <;> cases hk : Kv a k <;>
        simp_all [padBlock, Jd, Kd]
    · have h2 : ¬ (a = b ∧ j = k) := fun h => hab (by rw [h.1])
      cases hj : Jv a j <;> cases hk : Kv b k
      · simp [hab, h2, rankOne, hj0' a j hj]
      · simp [hab, rankOne, hj0' a j hj]
      · simp [hab, rankOne, hk0' b k hk]
      · simp_all [Jd, Kd]
  · simp only [chartMatV, chartMatP, rowBetaV, colBetaV, of_apply, stairBorder,
      fromBlocks_apply₁₂, stairEndCol] at e ⊢
    by_cases h1 : (a : ℕ) = 0
    · have : a = 0 := Fin.ext h1
      subst this
      cases hj : Jv 0 j <;> simp_all [Jd]
    · cases hj : Jv a j <;> simp_all [Jd]
  · simp only [chartMatV, chartMatP, rowBetaV, colBetaV, of_apply, stairBorder,
      fromBlocks_apply₂₁, stairEndRow] at e ⊢
    by_cases h1 : (b : ℕ) = L
    · cases hk : Kv L k <;> simp_all [Kd]
    · cases hk : Kv b k <;> simp_all [Kd]
  · simpa [chartMatV, chartMatP, rowBetaV, colBetaV, stairBorder] using e

end SkewRibbonPeriod
