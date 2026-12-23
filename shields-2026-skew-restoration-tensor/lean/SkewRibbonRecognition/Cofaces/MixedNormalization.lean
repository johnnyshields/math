-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/MixedNormalization.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/MixedNormalization.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/MixedNormalization.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.PrivateProducts
import SkewRibbonRecognition.Cofaces.TwoCopyActual
import SkewRibbonRecognition.Comparison.MixedBlocks

/-!
# The mixed normalization at the list level

Formalizes `shields-2026-skew-ribbon-recognition.tex`, appendix "Cofaces, two-copy identities, and
native residues" (`app:cofaces`, `ph:coface-data`, the mixed normalization): "Alternating maximal
minors of the low rectangular mark matrix and the inverse `s`-row of the replaced mark give
`g_t = χ Â / D_W`, `η = ψ N_W / Â`, `η g_t = ξ N_W / D_W`, `ξ = χ ψ`."

The proper matrix of `J` has rows `ξ_i = X_{i+1}` and columns `ζ_j = Y_j`.  At a cut after the
first `c` indices its last block is the low mark block: rows `X_W` (`lowRows`) and columns
`(Y_W ∪ {s}) \ {0}` (`lowCols`), with determinant `D_W`.  The replaced mark has columns
`Ŷ = (Y_W \ {t}) ∪ {s}`: the low columns with `t` deleted and `0` appended at `t > 0`
(`dropAppendZero`), the low columns themselves at `t = 0`.

* `cofaceG_low`: at a low column `k`, `G_k = -(-1)^{m-k} Â / D_W` (the two alternating maximal
  minors of the low rectangular mark matrix).
* `jtF_inv_entry_top`: the entry of `JT(ρ, κ)⁻¹` at the column `p` and the top row is
  `(-1)^p` times the minor without that row and column, over the determinant.
* `minor_skew`: when the minor's lists are the high block of the proper matrix shifted down by `r`,
  that minor is the Schur function of a skew diagram whose components have span below the top
  low row `v`; `lowBlock_skew` is the same for `D_W`.
* `mixed_normalization_lists`: `η g_t = ξ s_{N_W} / s_{D_W}` with `ξ = ±1`, at `t > 0` and at
  `t = 0` (where `g_t = 1`), `N_W` and `D_W` skew with every component of span at most `v`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing

variable {c m : ℕ}

/-- The rows `X_W` of the low block: the proper rows after the cut `c`. -/
def lowRows (P : Profile (c + m)) : Fin m → ℤ := fun i => properRows P (Fin.natAdd c i)

/-- The columns of the low block: the proper columns after the cut `c`. -/
def lowCols (P : Profile (c + m)) : Fin m → ℤ := fun j => properCols P (Fin.natAdd c j)

theorem lowRows_strictAnti (P : Profile (c + m)) : StrictAnti (lowRows P) := fun i j hij =>
  properRows_strictAnti P (Fin.lt_def.mpr (by
    have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega))

theorem lowCols_strictAnti (P : Profile (c + m)) : StrictAnti (lowCols P) := fun i j hij =>
  properCols_strictAnti P (Fin.lt_def.mpr (by
    have := Fin.lt_def.mp hij; rw [Fin.val_natAdd, Fin.val_natAdd]; omega))

/-- **`G_k` at a low column: the two alternating maximal minors.**  At a cut `c` and a column `k`
of the low block, `G_k = -(-1)^{m-k} det JT(X_W, Ŷ) / D_W`. -/
theorem cofaceG_low (P : Profile (c + (m + 1)))
    (hcut : ∀ (i : Fin (m + 1)) (j : Fin c),
      properRows P (Fin.natAdd c i) < properCols P (Fin.castAdd (m + 1) j)) (k : Fin (m + 1)) :
    cofaceG P (Fin.natAdd c k) = -(-1) ^ (m - k.val) *
      (jtF (lowRows P) (dropAppendZero (lowCols P) k)).det / (jtF (lowRows P) (lowCols P)).det := by
  unfold cofaceG
  rw [coframe_coordinate (properRows_strictAnti P) (properCols_strictAnti P) (properCols_le_rows P)
    hcut k]
  have e1 : lowerBlock (properRows P) (properCols P) = jtF (lowRows P) (lowCols P) := rfl
  have e2 : (fun i => zeroCol (properRows P) (Fin.natAdd c i)) = zeroCol (lowRows P) := rfl
  rw [e1, e2, det_updateCol_zeroCol]
  ring

/-- `JT` is unchanged by a common shift of its rows and columns. -/
theorem jtF_shift {n : ℕ} (ρ κ : Fin n → ℤ) (d : ℤ) :
    jtF (fun i => ρ i + d) (fun j => κ j + d) = jtF ρ κ := by
  ext i j
  simp only [jtF, jtMatrix, Matrix.map_apply, Matrix.of_apply, add_sub_add_right_eq_sub]

/-- **The inverse entry at the top row.** -/
theorem jtF_inv_entry_top (ρ κ : Fin (m + 1) → ℤ) (p : Fin (m + 1)) (h : (jtF ρ κ).det ≠ 0) :
    (jtF ρ κ)⁻¹ p 0 = (-1) ^ p.val *
      (jtF (fun i : Fin m => ρ i.succ) (fun j => κ (p.succAbove j))).det / (jtF ρ κ).det := by
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix,
    Ring.inverse_eq_inv']
  have e : (jtF ρ κ).submatrix (0 : Fin (m + 1)).succAbove p.succAbove =
      jtF (fun i : Fin m => ρ i.succ) (fun j => κ (p.succAbove j)) := by
    ext i j
    simp [jtF, jtMatrix, Fin.succAbove_zero]
  rw [e, smul_eq_mul, Fin.val_zero, zero_add]
  field_simp

/-- **A JT determinant of a skew board.**  Strictly decreasing lists with positive columns below
the rows, all rows below `v`: the beta cells form a skew diagram whose components have span below
`v`, and the determinant is its Schur function. -/
theorem jtF_skew {n : ℕ} {ρ κ : Fin n → ℤ} (hρ : StrictAnti ρ) (hκ : StrictAnti κ)
    (hpos : ∀ j, 0 < κ j) (hle : ∀ j, κ j ≤ ρ j) {v : ℤ} (hv : ∀ i, ρ i ≤ v) :
    IsSkew (betaCellsG ρ κ) ∧ (∀ C ∈ edgeComponents (betaCellsG ρ κ), (span C : ℤ) < v) ∧
      (jtF ρ κ).det = algebraMap Lambda (FractionRing Lambda) (cellSchur (betaCellsG ρ κ)) := by
  refine ⟨?_, ?_, ?_⟩
  · cases n with
    | zero =>
      have : betaCellsG ρ κ = ∅ := by simp [betaCellsG]
      rw [this]; intro x hx; simp at hx
    | succ n => exact isSkew_betaCells hρ hκ fun j => (hpos j).le
  · intro C hC
    cases n with
    | zero =>
      have : betaCellsG ρ κ = ∅ := by simp [betaCellsG]
      rw [this, edgeComponents_empty] at hC; simp at hC
    | succ n =>
      have := span_component_betaCellsG_lt hρ hpos hle hC (Nat.succ_pos n)
      have := hv ⟨0, Nat.succ_pos n⟩
      omega
  · rw [det_jtF, det_lowerBlock_eq_cellSchurG hρ hκ hpos hle]

/-- **`D_W` is a skew Schur function.**  The low block of the proper matrix is the board of a skew
diagram whose components have span below its top row. -/
theorem lowBlock_skew (P : Profile (c + (m + 1))) :
    IsSkew (betaCellsG (lowRows P) (lowCols P)) ∧
      (∀ C ∈ edgeComponents (betaCellsG (lowRows P) (lowCols P)), (span C : ℤ) < lowRows P 0) ∧
      (jtF (lowRows P) (lowCols P)).det =
        algebraMap Lambda (FractionRing Lambda) (cellSchur (betaCellsG (lowRows P) (lowCols P))) :=
  jtF_skew (lowRows_strictAnti P) (lowCols_strictAnti P) (fun _ => properCols_pos P _)
    (fun _ => properCols_le_rows P _) fun i => (lowRows_strictAnti P).antitone (Fin.zero_le i)

/-- **`N_W` is a skew Schur function.**  If the first `m` proper rows and columns are the minor's
lists shifted up by `r` (the high block `r + (X_W \ {v})`, `r + (Y_W \ {t})`), and the columns
`κ` are nonnegative, the minor of `JT(X_W, κ)` without its top row and the column `p` is the Schur
function of a skew diagram whose components have span below the top low row. -/
theorem minor_skew (P : Profile (c + (m + 1))) (κ : Fin (m + 1) → ℤ) (p : Fin (m + 1)) {r : ℤ}
    (hκ0 : ∀ j, 0 ≤ κ j)
    (hR : ∀ i : Fin m, properRows P ⟨i.val, by omega⟩ = r + lowRows P i.succ)
    (hC : ∀ j : Fin m, properCols P ⟨j.val, by omega⟩ = r + κ (p.succAbove j)) :
    let NW := betaCellsG (fun i : Fin m => lowRows P i.succ + 1)
      (fun j : Fin m => κ (p.succAbove j) + 1)
    IsSkew NW ∧ (∀ C ∈ edgeComponents NW, (span C : ℤ) < lowRows P 0) ∧
      (jtF (fun i : Fin m => lowRows P i.succ) (fun j => κ (p.succAbove j))).det =
        algebraMap Lambda (FractionRing Lambda) (cellSchur NW) := by
  intro NW
  have hlt : ∀ i j : Fin m, i < j →
      (⟨i.val, by omega⟩ : Fin (c + (m + 1))) < ⟨j.val, by omega⟩ := fun i j h =>
    Fin.lt_def.mpr (Fin.lt_def.mp h)
  have hρ : StrictAnti fun i : Fin m => lowRows P i.succ + 1 := fun i j hij => by
    have := properRows_strictAnti P (hlt i j hij)
    rw [hR, hR] at this
    simp only; omega
  have hκ : StrictAnti fun j : Fin m => κ (p.succAbove j) + 1 := fun i j hij => by
    have := properCols_strictAnti P (hlt i j hij)
    rw [hC, hC] at this
    simp only; omega
  have hle : ∀ j : Fin m, κ (p.succAbove j) + 1 ≤ lowRows P j.succ + 1 := fun j => by
    have := properCols_le_rows P ⟨j.val, by omega⟩
    rw [hR, hC] at this
    omega
  have hv : ∀ i : Fin m, lowRows P i.succ + 1 ≤ lowRows P 0 := fun i => by
    have := lowRows_strictAnti P (Fin.succ_pos i)
    omega
  obtain ⟨h1, h2, h3⟩ := jtF_skew hρ hκ (fun j => by have := hκ0 (p.succAbove j); omega) hle hv
  refine ⟨h1, h2, ?_⟩
  rw [← h3, jtF_shift]

/-! ### Strictly decreasing lists read by their ranks -/

section Rank

variable {N : ℕ} {f : Fin N → ℤ} (hf : StrictAnti f) {S : Finset ℤ}
  (hS : ∀ y, y ∈ S ↔ ∃ i, f i = y)
include hf hS

/-- The rank of a value of a strictly decreasing list: the number of values above it. -/
theorem rank_filter (j : Fin N) : (S.filter (f j < ·)).card = j.val := by
  have : S.filter (f j < ·) = (Finset.Iio j).image f := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_Iio]
    constructor
    · rintro ⟨hy, hlt⟩
      obtain ⟨i, rfl⟩ := (hS y).mp hy
      exact ⟨i, hf.lt_iff_gt.mp hlt, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(hS _).mpr ⟨i, rfl⟩, hf hi⟩
  rw [this, Finset.card_image_of_injective _ hf.injective, Fin.card_Iio]

/-- A value of rank `i` is the `i`-th entry. -/
theorem eq_of_rank (i : Fin N) {y : ℤ} (hy : y ∈ S) (hc : (S.filter (y < ·)).card = i.val) :
    f i = y := by
  obtain ⟨j, rfl⟩ := (hS y).mp hy
  rw [rank_filter hf hS j] at hc
  rw [Fin.ext hc]

/-- An entry lies at or below `θ` exactly when its index is at least the number of values
above `θ`. -/
theorem le_iff_rank (i : Fin N) (θ : ℤ) : f i ≤ θ ↔ (S.filter (θ < ·)).card ≤ i.val := by
  rw [← rank_filter hf hS i]
  constructor
  · intro h
    exact Finset.card_le_card fun y hy => by
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, by omega⟩
  · intro h
    by_contra hlt
    push Not at hlt
    have hsub : S.filter (f i < ·) ⊂ S.filter (θ < ·) := by
      refine (Finset.ssubset_iff_of_subset fun y hy => ?_).mpr ⟨f i, ?_, ?_⟩
      · simp only [Finset.mem_filter] at hy ⊢
        exact ⟨hy.1, by omega⟩
      · simp only [Finset.mem_filter]
        exact ⟨(hS _).mpr ⟨i, rfl⟩, hlt⟩
      · simp
    exact absurd (Finset.card_lt_card hsub) (not_lt.mpr h)

omit hf hS in
/-- Two strictly decreasing lists with the same values are equal. -/
theorem strictAnti_eq_of_range {g : Fin N → ℤ} (hf : StrictAnti f) (hg : StrictAnti g)
    (hS : ∀ y, y ∈ S ↔ ∃ i, f i = y) (hT : ∀ y, y ∈ S ↔ ∃ i, g i = y) : f = g :=
  funext fun i => eq_of_rank hf hS i ((hT _).mpr ⟨i, rfl⟩) (rank_filter hg hT i)

end Rank

/-- The values of `dropAppendZero`: the list with the entry `k` removed, and `0`. -/
theorem dropAppendZero_range (ζ : Fin (m + 1) → ℤ) (k : Fin (m + 1)) (y : ℤ) :
    (∃ j, dropAppendZero ζ k j = y) ↔ y = 0 ∨ ∃ x, x ≠ k ∧ ζ x = y := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨x, rfl⟩ := (moveLast k).surjective j
    rw [dropAppendZero_moveLast]
    by_cases hx : x = k
    · simp [hx]
    · exact Or.inr ⟨x, hx, by simp [hx]⟩
  · rintro (rfl | ⟨x, hx, rfl⟩)
    · exact ⟨moveLast k k, by simp [dropAppendZero_moveLast]⟩
    · exact ⟨moveLast k x, by simp [dropAppendZero_moveLast, hx]⟩

theorem dropAppendZero_strictAnti {ζ : Fin (m + 1) → ℤ} (hζ : StrictAnti ζ) (hpos : ∀ j, 0 < ζ j)
    (k : Fin (m + 1)) : StrictAnti (dropAppendZero ζ k) := by
  intro i j hij
  have hij' := Fin.lt_def.mp hij
  unfold dropAppendZero
  have hi : i.val < m := by have := j.isLt; omega
  rw [dite_eq_left hi]
  by_cases hj : j.val < m
  · rw [dite_eq_left hj]
    exact hζ (Fin.strictMono_succAbove k (Fin.lt_def.mpr (by simpa using hij')))
  · rw [dite_eq_right hj]
    exact hpos _

/-- The values of a list with one entry removed. -/
theorem succAbove_range {f : Fin (m + 1) → ℤ} (p : Fin (m + 1)) (y : ℤ) :
    (∃ j, f (p.succAbove j) = y) ↔ ∃ x, x ≠ p ∧ f x = y := by
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨_, Fin.succAbove_ne p j, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hx
    exact ⟨j, rfl⟩

/-- **Every coface `G_k` at a proper column is nonzero.** -/
theorem cofaceG_ne_zero {n : ℕ} (P : Profile n) (jk : Fin n) : cofaceG P jk ≠ 0 := by
  obtain ⟨c, -, -, -, m, S, -, hS, -, -, -, hsk, hG⟩ := coface_G_block P jk
  have hinj := IsFractionRing.injective Lambda (FractionRing Lambda)
  rw [hG]
  refine div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_) ?_
  · exact (map_ne_zero_iff _ hinj).mpr (Plan.cellSchur_ne_zero_of_connected hS)
  · exact (map_ne_zero_iff _ hinj).mpr (Plan.MarkFacts.cellSchur_ne_zero hsk)

end SkewRibbonRecognition
