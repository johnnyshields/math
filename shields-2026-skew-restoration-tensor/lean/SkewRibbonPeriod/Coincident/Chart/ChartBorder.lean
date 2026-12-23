-- TODO-COPIED: skew-area-induction/lean/SkewRibbonPeriod/Coincident/Chart/ChartBorder.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-period/lean/SkewRibbonPeriod/Coincident/Chart/ChartBorder.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonPeriod/Coincident/Chart/ChartBorder.lean (dependency closure of the cell admission)
import SkewRibbonPeriod.Coincident.Chart.BandBorder

/-!
# The top-degree marked matrix of a periodic chart

Formalizes `shields-2026-skew-ribbon-period.tex`, appendix "Positive coincident attachment phases"
(`app:coincident`, subsection "The whole marked-band determinant"; `eq:marked-floor`,
`eq:weighted-seam-ribbon`).

The coincident source of `L` cells has marked rows `{L g + τ} ∪ ⋃_{i ≤ L} (i g + J)` and marked
columns `{τ} ∪ ⋃_{i ≤ L} (i g + K)`, with `J, K ⊆ [0, u]`, `u < g` and `0 < τ < u`.  Its entry at a
row `β` and a column `γ` is `h_{β - γ}`, zero when `β < γ`, and zeroed when the residue of `β`
is below the residue of `γ` (the degree-`L` top component of the weighted determinant).  Of the
variables `h_m` with `m ≥ g` only the ports `h_{m g + u}` are kept, and `h_m` for `m < g` is an
arbitrary low value `lo m`.

`chartMat_eq` identifies this matrix with `borderMat`: equal blocks `M = (topE j k)` on the diagonal
bands, the single port `x_{a-b}` at row residue `u` and column residue `0`, and the end row and
column of the phase `τ`.  `det_chartMat` is then the determinant formula of `det_borderMat`.

Sorry-free.
-/

namespace SkewRibbonPeriod

open Matrix

variable {K : Type*} [Field K]

/-- The kept values of `h_m`: `1` at `0`, the low value `lo m` below `g`, the port `x_{m/g}` at
residue `u`, and `0` otherwise. -/
def hn (g u : ℕ) (lo x : ℕ → K) (m : ℕ) : K :=
  if m = 0 then 1 else if m < g then lo m else if m % g = u then x (m / g) else 0

/-- The top-degree entry at row beta `β` and column beta `γ`. -/
def topE (g u : ℕ) (lo x : ℕ → K) (β γ : ℕ) : K :=
  if β < γ ∨ β % g < γ % g then 0 else hn g u lo x (β - γ)

theorem band_mod {g d q : ℕ} (hd : d < g) : (q * g + d) % g = d := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]

theorem band_div {g d q : ℕ} (hd : d < g) : (q * g + d) / g = q := by
  have hg : 0 < g := by omega
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hg, Nat.div_eq_of_lt hd]; simp

theorem topE_same_band (g u : ℕ) (lo x : ℕ → K) {j k : ℕ} (hj : j < g) (hk : k < g) (a : ℕ) :
    topE g u lo x (a * g + j) (a * g + k) = topE g u lo x j k := by
  unfold topE
  rw [band_mod hj, band_mod hk, Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hk]
  have : a * g + j - (a * g + k) = j - k := by omega
  rw [this]
  by_cases h : j < k
  · simp [h, show a * g + j < a * g + k by omega]
  · simp [h, show ¬ a * g + j < a * g + k by omega]

theorem topE_lower_band (g u : ℕ) (lo x : ℕ → K) {j k : ℕ} (hj : j < g) (a b : ℕ) (hab : a < b) :
    topE g u lo x (a * g + j) (b * g + k) = 0 := by
  unfold topE
  have : (a + 1) * g ≤ b * g := Nat.mul_le_mul_right g hab
  have h2 : (a + 1) * g = a * g + g := by ring
  have : a * g + j < b * g + k := by omega
  simp [this]

theorem topE_upper_band (g u : ℕ) (lo x : ℕ → K) {j k : ℕ} (hj : j ≤ u) (hk : k ≤ u) (hu : u < g)
    (b m : ℕ) :
    topE g u lo x ((b + m + 1) * g + j) (b * g + k) = if j = u ∧ k = 0 then x (m + 1) else 0 := by
  have hjg : j < g := by omega
  have hkg : k < g := by omega
  have hr : ((b + m + 1) * g + j) % g = j := band_mod hjg
  have hc : (b * g + k) % g = k := band_mod hkg
  by_cases hjk : j < k
  · have hne : ¬ (j = u ∧ k = 0) := by omega
    simp [topE, hr, hc, hjk, hne]
  · have hge : b * g + k ≤ (b + m + 1) * g + j := by
      have : b * g ≤ (b + m + 1) * g := Nat.mul_le_mul_right g (by omega)
      have h2 : (b + m + 1) * g = b * g + (m + 1) * g := by ring
      have h3 : g ≤ (m + 1) * g := by nlinarith
      omega
    have hN : (b + m + 1) * g + j - (b * g + k) = (m + 1) * g + (j - k) := by
      have h2 : (b + m + 1) * g = b * g + (m + 1) * g := by ring
      omega
    have hg1 : g ≤ (m + 1) * g := by nlinarith
    have hmod : ((m + 1) * g + (j - k)) % g = j - k := band_mod (by omega)
    have hdiv : ((m + 1) * g + (j - k)) / g = m + 1 := band_div (by omega)
    have h0 : (m + 1) * g + (j - k) ≠ 0 := by omega
    have h1 : ¬ ((m + 1) * g + (j - k) < g) := by omega
    have hiff : (j - k = u) ↔ (j = u ∧ k = 0) := by omega
    simp only [topE, hr, hc, hN, hn, hmod, hdiv, h0, h1, hjk, or_self, not_lt.mpr hge, hiff]
    simp

section Chart

variable {n : Type*} [DecidableEq n]

/-- The row beta of a marked row of the coincident source of `L` cells. -/
def rowBeta (g L τ : ℕ) (Jv : n → ℕ) : (Fin (L + 1) × n) ⊕ Unit → ℕ
  | Sum.inl p => p.1 * g + Jv p.2
  | Sum.inr _ => L * g + τ

/-- The column beta of a marked column of the coincident source of `L` cells. -/
def colBeta (g τ : ℕ) (Kv : n → ℕ) (L : ℕ) : (Fin (L + 1) × n) ⊕ Unit → ℕ
  | Sum.inl p => p.1 * g + Kv p.2
  | Sum.inr _ => τ

/-- The top-degree marked matrix of the coincident source. -/
def chartMat (g u L τ : ℕ) (Jv Kv : n → ℕ) (lo x : ℕ → K) :
    Matrix ((Fin (L + 1) × n) ⊕ Unit) ((Fin (L + 1) × n) ⊕ Unit) K :=
  Matrix.of fun p q => topE g u lo x (rowBeta g L τ Jv p) (colBeta g τ Kv L q)

variable {g u L τ : ℕ} {Jv Kv : n → ℕ} {lo x : ℕ → K}

/-- The entries of the chart matrix are those of the bordered band matrix. -/
theorem chartMat_eq (hu : u < g) (hτ0 : 0 < τ) (hτu : τ < u) (hL : 0 < L)
    (hJ : ∀ j, Jv j ≤ u) (hK : ∀ k, Kv k ≤ u) (hJi : Function.Injective Jv)
    (hKi : Function.Injective Kv) {j0 k0 : n} (hj0 : Jv j0 = u) (hk0 : Kv k0 = 0) :
    chartMat g u L τ Jv Kv lo x =
      borderMat L (Matrix.of fun j k => topE g u lo x (Jv j) (Kv k)) j0 k0 x
        (fun j => topE g u lo x (Jv j) τ) (fun k => topE g u lo x τ (Kv k)) := by
  have hg : τ < g := by omega
  have hup : ∀ (b m j k : ℕ), j ≤ u → k ≤ u →
      topE g u lo x ((b + m + 1) * g + j) (b * g + k) = if j = u ∧ k = 0 then x (m + 1) else 0 :=
    fun b m j k hj hk => topE_upper_band g u lo x hj hk hu b m
  ext p q
  rcases p with ⟨a, j⟩ | ⟨⟩ <;> rcases q with ⟨b, k⟩ | ⟨⟩
  · simp only [chartMat, borderMat, rowBeta, colBeta, bandMat, fromBlocks_apply₁₁, of_apply]
    rcases lt_trichotomy (a : ℕ) b with hab | hab | hab
    · have h1 : ¬ (a = b) := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      have h2 : ¬ (b < a) := fun h => by have := Fin.lt_def.mp h; omega
      rw [topE_lower_band g u lo x (by have := hJ j; omega) a b hab]
      simp [h1, h2]
    · have h1 : a = b := Fin.ext hab
      subst h1
      rw [topE_same_band g u lo x (by have := hJ j; omega) (by have := hK k; omega)]
      simp
    · obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = b + m + 1 := ⟨a - b - 1, by omega⟩
      have h1 : ¬ (a = b) := fun h => by rw [h] at hab; exact lt_irrefl _ hab
      have h2 : b < a := Fin.lt_def.mpr hab
      have e := hup b m _ _ (hJ j) (hK k)
      rw [← hm] at e
      rw [e]
      have h3 : (a : ℕ) - b = m + 1 := by omega
      rw [h3]
      by_cases hc : j = j0 ∧ k = k0
      · obtain ⟨rfl, rfl⟩ := hc
        simp [h1, h2, hj0, hk0]
      · have : ¬ (Jv j = u ∧ Kv k = 0) := fun ⟨e1, e2⟩ =>
          hc ⟨hJi (e1.trans hj0.symm), hKi (e2.trans hk0.symm)⟩
        simp [h1, hc, this]
  · simp only [chartMat, borderMat, rowBeta, colBeta, fromBlocks_apply₁₂, endCol, of_apply]
    by_cases ha : a = 0
    · subst ha
      simp only [Fin.val_zero, zero_mul, zero_add, ite_true]
    · obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = 0 + m + 1 := ⟨a - 1, by
        have := Fin.val_eq_zero_iff.not.mpr ha; omega⟩
      have := hup 0 m (Jv j) τ (hJ j) (by omega)
      rw [← hm] at this
      simp only [zero_mul, zero_add] at this ⊢
      rw [this]
      have h2 : ¬ (Jv j = u ∧ τ = 0) := fun ⟨_, h⟩ => by omega
      simp [ha, h2]
  · simp only [chartMat, borderMat, rowBeta, colBeta, fromBlocks_apply₂₁, endRow, of_apply]
    by_cases hb : b = Fin.last L
    · subst hb
      rw [Fin.val_last, topE_same_band g u lo x hg (by have := hK k; omega)]
      simp
    · obtain ⟨m, hm⟩ : ∃ m, L = b + m + 1 := ⟨L - b - 1, by
        have := b.2; have h2 : (b : ℕ) ≠ L := fun h => hb (Fin.ext (by simpa using h)); omega⟩
      have := hup b m τ (Kv k) (by omega) (hK k)
      rw [← hm] at this
      rw [this]
      have h2 : ¬ (τ = u ∧ Kv k = 0) := fun ⟨h, _⟩ => by omega
      simp [h2, hb]
  · simp only [chartMat, borderMat, rowBeta, colBeta, fromBlocks_apply₂₂, of_apply]
    change topE g u lo x (L * g + τ) τ = 0
    obtain ⟨m, hm⟩ : ∃ m, L = 0 + m + 1 := ⟨L - 1, by omega⟩
    have := hup 0 m τ τ (by omega) (by omega)
    rw [← hm] at this
    simp only [zero_mul, zero_add] at this
    rw [this]
    have h2 : ¬ (τ = u ∧ τ = 0) := fun ⟨h, _⟩ => by omega
    simp [h2]

/-- The determinant of the top-degree marked matrix of the coincident source of `L` cells is the
band determinant to the power `L + 1`, the two end factors, and the entire weighted seam
polynomial `W_L(x; q)` at the constant port ratio `q = (M⁻¹)_{k0,j0}` (`eq:weighted-seam-ribbon`). -/
theorem det_chartMat [Fintype n] (hu : u < g) (hτ0 : 0 < τ) (hτu : τ < u) (hL : 0 < L)
    (hJ : ∀ j, Jv j ≤ u) (hK : ∀ k, Kv k ≤ u) (hJi : Function.Injective Jv)
    (hKi : Function.Injective Kv) {j0 k0 : n} (hj0 : Jv j0 = u) (hk0 : Kv k0 = 0)
    (hM : (Matrix.of fun j k => topE g u lo x (Jv j) (Kv k)).det ≠ 0) :
    (chartMat g u L τ Jv Kv lo x).det =
      (Matrix.of fun j k => topE g u lo x (Jv j) (Kv k)).det ^ (L + 1) *
        (((Matrix.of fun j k => topE g u lo x (Jv j) (Kv k))⁻¹ *ᵥ
            fun j => topE g u lo x (Jv j) τ) k0) *
        ((fun k => topE g u lo x τ (Kv k)) ⬝ᵥ
          ((Matrix.of fun j k => topE g u lo x (Jv j) (Kv k))⁻¹ *ᵥ Pi.single j0 1)) *
        seamSum x (fun _ => (Matrix.of fun j k => topE g u lo x (Jv j) (Kv k))⁻¹ k0 j0) 0 L := by
  rw [chartMat_eq hu hτ0 hτu hL hJ hK hJi hKi hj0 hk0]
  exact det_borderMat L _ j0 k0 x _ _ hM hL

end Chart

end SkewRibbonPeriod
