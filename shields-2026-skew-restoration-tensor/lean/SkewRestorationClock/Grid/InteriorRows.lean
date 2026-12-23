/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Grid/InteriorRows.lean (closure of the clock's thm_pitch)
import SkewRestorationClock.Grid.CompStartGen
import SkewRestorationClock.Grid.TwistRows

/-!
# Positive rows at an interior head of a large component

Formalizes `shields-2026-skew-restoration-clock.tex`, «Compensated inputs and the last column»
(`lem:free-action`, second sentence) and `lem:strip`: the positive rows of the principal block at a
head of a large component, when the ratio of the board's unit to the component's own unit is gridded.

For a component `[g, y]` of a board `L` let `childProj L g y = projOpOf (compInv L g y) H U_A` with
`U_A = compU`, the projection of the component in its own gauge.

* `head_rows_eq_properP`: at the head `g + k p` the principal block of the board and that of the proper
  part differ on the first row only, when the coefficients of `U_A / U` at `k p + 1, …, k p + w` vanish.
* `properP_eq_twist`: the proper part is `M_{1/r} childProj M_r` with `r = U / U_A`.
* `interior_rows_of_inputs`: the rows `1, …, w` of the head block of `projOp L` at `g + k p` are the
  initial ones when `U_A / U` is gridded below `k p + w + 1`, the component's own projection has no later
  input on its positive rows (`hNL`) and the same rows at the heads `g + k p` and `g` (`hY`, the strip
  statement for the component).  The three hypotheses on the component's own projection are not proved
  here; the gridding of `U_A / U` below `k p + w + 1` is the extension of the ratio through the interval.

Sorry-free.
-/

namespace SkewRestorationClock.Grid

open SkewGluing SkewRestorationClock.Operators SkewRestorationClock.Domino
  SkewRestorationClock.Windows SkewRestorationClock.Cell Matrix PowerSeries Finset

section Interior

variable {m : ℕ} {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField}
  {C I : Finset (Fin (m + 1))} {g y : Fin (m + 1)}

/-- The projection of the component `[g, y]` in its own gauge `U_A`. -/
noncomputable def childProj (L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField)
    (g y : Fin (m + 1)) : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField :=
  projOpOf (compInv L g y) jtSeries (compU jtSeries L g y)

theorem head_rows_eq_properP {p w k : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hkw : (g : ℕ) + k * p + w ≤ y)
    (hQ : ∀ i, 1 ≤ i → i ≤ w →
      coeff (k * p + i) (compU jtSeries L g y * (uSer jtSeries L)⁻¹) = 0)
    (hs : (g : ℕ) + k * p + w < m + 1) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Cell.blk (w := w) (bigP jtSeries L) (g + k * p) hs i j =
        Cell.blk (w := w) (properP jtSeries L g y) (g + k * p) hs i j := by
  intro i hi0 j
  have hi := i.2
  have hj := j.2
  have U1 : constantCoeff (uSer jtSeries L) = 1 := constantCoeff_uSer comp.inv h0C
  have hAd : ∀ x : Fin (m + 1), toep (m + 1) (uSer jtSeries L)⁻¹ x x ≠ 0 := fun x => by
    rw [toep_self, PowerSeries.constantCoeff_inv, U1]; simp
  have hBd : ∀ x : Fin (m + 1), toep (m + 1) (jtSeries * uSer jtSeries L) x x ≠ 0 := fun x => by
    rw [toep_self, map_mul, U1, mul_one, constantCoeff_jtSeries]; exact one_ne_zero
  have hi1 : 1 ≤ (i : ℕ) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact absurd (Fin.ext h) hi0
    · exact h
  have hx : (⟨(g : ℕ) + k * p + i, by omega⟩ : Fin (m + 1)) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  have hz : (⟨(g : ℕ) + k * p + j, by omega⟩ : Fin (m + 1)) ∈ Icc g y :=
    Finset.mem_Icc.mpr ⟨Fin.mk_le_mk.mpr (by omega), Fin.mk_le_mk.mpr (by omega)⟩
  have hbr := block_rank_one comp (isLower_toep' (uSer jtSeries L)⁻¹)
    (isLower_toep' (jtSeries * uSer jtSeries L)) hAd hBd hx hz
  simp only [Cell.blk, Matrix.of_apply]
  unfold bigP properP
  rw [hbr, first_factor comp _ hx]
  have e : (g : ℕ) + k * p + i - g = k * p + i := by omega
  simp only [e]
  rw [mul_comm (uSer jtSeries L)⁻¹, hQ i hi1 (by omega), zero_mul, add_zero]

theorem properP_eq_twist
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (h0C : (0 : Fin (m + 1)) ∉ C) :
    properP jtSeries L g y =
      mulMat m (uSer jtSeries L * (compU jtSeries L g y)⁻¹)⁻¹ * childProj L g y *
        mulMat m (uSer jtSeries L * (compU jtSeries L g y)⁻¹) := by
  have U1 : constantCoeff (uSer jtSeries L) = 1 := constantCoeff_uSer comp.inv h0C
  have hc1 : constantCoeff (compU jtSeries L g y) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_compU_zero comp
  have hc0 : constantCoeff (compU jtSeries L g y) ≠ 0 := by rw [hc1]; exact one_ne_zero
  set U := uSer jtSeries L with hU
  set A := compU jtSeries L g y with hA
  set r := U * A⁻¹ with hr
  have hUA : U = A * r := by
    rw [hr, ← mul_assoc, mul_comm A U, mul_assoc, PowerSeries.mul_inv_cancel A hc0, mul_one]
  rw [properP_eq_projOpOf, childProj]
  unfold projOpOf
  have e1 : U⁻¹ = r⁻¹ * A⁻¹ := by
    conv_lhs => rw [hUA]
    exact PowerSeries.mul_inv_rev A r
  have e2 : jtSeries * U = (jtSeries * A) * r := by
    conv_lhs => rw [hUA]
    ring
  rw [← hU, e1, e2, mulMat_mul, mulMat_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- **Initial positive rows at the head `g + k p` of a component, from the three inputs.** -/
theorem interior_rows_of_inputs {p w k : ℕ}
    (comp : CompData (toep (m + 1) (jtSeries : LambdaField⟦X⟧)) L C I g y)
    (h0C : (0 : Fin (m + 1)) ∉ C) (hp : 0 < p) (hwp : w < p) (hgy : (g : ℕ) + p ≤ y)
    (hkw : (g : ℕ) + k * p + w ≤ y) (hs : (g : ℕ) + k * p + w < m + 1)
    (hG : GriddedBelow p (k * p + w + 1) (compU jtSeries L g y * (uSer jtSeries L)⁻¹))
    (hlow : ∀ a b : ℕ, a < g → g ≤ b → Operators.ext (childProj L g y) a b = 0)
    (hNL : ∀ k' ≤ k, ∀ i : ℕ, 1 ≤ i → i ≤ w → ∀ l : ℕ, (g : ℕ) + k' * p + w + 1 ≤ l →
      Operators.ext (childProj L g y) ((g : ℕ) + k' * p + i) l = 0)
    (hY : ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (childProj L g y) (g + k * p) (g + k * p) (w + 1) i j =
        Operators.blk (childProj L g y) g g (w + 1) i j)
    (hcA : IsCut (compInv L g y) (g + (w + 1))) (hcut : IsCut L (w + 1))
    (hC : ∀ c, 1 ≤ c → c < p → (c ∈ posSet C ↔ (g : ℕ) + c ∈ posSet C))
    (hI : ∀ c, c < p → (c ∈ posSet I ↔ (g : ℕ) + c ∈ posSet I)) :
    ∀ i : Fin (w + 1), i ≠ 0 → ∀ j : Fin (w + 1),
      Operators.blk (projOp m L jtSeries) (g + k * p) (g + k * p) (w + 1) i j =
        Operators.blk (projOp m L jtSeries) 0 0 (w + 1) i j := by
  intro i hi j
  have hi1 : 1 ≤ (i : ℕ) := by
    rcases Nat.eq_zero_or_pos (i : ℕ) with h | h
    · exact absurd (Fin.ext h) hi
    · exact h
  have hiw := i.2
  have U1 : constantCoeff (uSer jtSeries L) = 1 := constantCoeff_uSer comp.inv h0C
  have hc1 : constantCoeff (compU jtSeries L g y) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]; exact coeff_compU_zero comp
  have hc0 : constantCoeff (compU jtSeries L g y) ≠ 0 := by rw [hc1]; exact one_ne_zero
  have hU0 : constantCoeff (uSer jtSeries L) ≠ 0 := by rw [U1]; exact one_ne_zero
  set Q := compU jtSeries L g y * (uSer jtSeries L)⁻¹ with hQdef
  set r := uSer jtSeries L * (compU jtSeries L g y)⁻¹ with hrdef
  have hQ0 : constantCoeff Q ≠ 0 := by
    rw [hQdef, map_mul, hc1, PowerSeries.constantCoeff_inv, U1]; simp
  have hrQ : r = Q⁻¹ := by
    rw [PowerSeries.eq_inv_iff_mul_eq_one hQ0, hrdef, hQdef]
    calc uSer jtSeries L * (compU jtSeries L g y)⁻¹ * (compU jtSeries L g y * (uSer jtSeries L)⁻¹)
        = (uSer jtSeries L * (uSer jtSeries L)⁻¹) * ((compU jtSeries L g y)⁻¹ * compU jtSeries L g y) := by
          ring
      _ = 1 := by
          rw [PowerSeries.mul_inv_cancel _ hU0, PowerSeries.inv_mul_cancel _ hc0, mul_one]
  have hr0 : constantCoeff r = 1 := by
    rw [hrdef, map_mul, U1, PowerSeries.constantCoeff_inv, hc1]; simp
  have hgrid : ∀ k₁ ≤ k, GriddedBelow p (k₁ * p + w + 1) r := by
    intro k₁ hk₁ n hn hnd
    rw [hrQ]
    refine (hG.inv hp.ne' hQ0) n ?_ hnd
    have := Nat.mul_le_mul_right p hk₁
    omega
  have twist : ∀ k₁ ≤ k, (g : ℕ) + k₁ * p + w < m + 1 →
      ∀ i : Fin (w + 1), i ≠ 0 → ∀ i' : Fin (w + 1),
      Operators.blk (properP jtSeries L g y) (g + k₁ * p) (g + k₁ * p) (w + 1) i i' =
        Operators.blk (childProj L g y) (g + k₁ * p) (g + k₁ * p) (w + 1) i i' := by
    intro k₁ hk₁ hs₁ i hi i'
    rw [properP_eq_twist comp h0C]
    exact twist_rows hp hwp hr0 (hgrid k₁ hk₁) hlow
      (fun k' hk' i0 h1 h2 l hl => hNL k' (le_trans hk' hk₁) i0 h1 h2 l hl) hs₁ i hi i'
  -- rows of the board at the head `g + k p`
  have hrowsk : ∀ k₁ ≤ k, (g : ℕ) + k₁ * p + w < m + 1 →
      GriddedBelow p (k₁ * p + w + 1) Q →
      ∀ i : Fin (w + 1), i ≠ 0 → ∀ i' : Fin (w + 1),
      Operators.blk (projOp m L jtSeries) (g + k₁ * p) (g + k₁ * p) (w + 1) i i' =
        Operators.blk (childProj L g y) (g + k₁ * p) (g + k₁ * p) (w + 1) i i' := by
    intro k₁ hk₁ hs₁ hG₁ i hi i'
    have h1 := head_rows_eq_properP comp h0C (p := p) (w := w) (k := k₁)
      (by have := Nat.mul_le_mul_right p hk₁; omega)
      (fun i0 h1 h2 => hG₁ (k₁ * p + i0) (by omega) (by
        intro hd
        have : p ∣ i0 := by
          have := (Nat.dvd_add_right (Dvd.intro_left k₁ rfl)).1 hd
          exact this
        have := Nat.le_of_dvd (by omega) this
        omega)) hs₁ i hi i'
    rw [cellBlk_eq_blk_gen, bigP_eq_projOp, cellBlk_eq_blk_gen] at h1
    rw [h1]
    exact twist k₁ hk₁ hs₁ i hi i'
  have hk0 : (g : ℕ) + 0 * p + w < m + 1 := by omega
  have hG0 : GriddedBelow p (0 * p + w + 1) Q := fun n hn hnd => hG n (by omega) hnd
  have hs0 : (g : ℕ) + w < m + 1 := by omega
  have e0 := hrowsk 0 (Nat.zero_le k) hk0 hG0 i hi j
  simp only [Nat.zero_mul, Nat.add_zero] at e0
  have hinit := properP_block_eq_initial_gen comp h0C hwp hgy hcA hcut hC hI hs0
  have tw0 := twist 0 (Nat.zero_le k) hk0 i hi j
  simp only [Nat.zero_mul, Nat.add_zero] at tw0
  have e2 : Operators.blk (projOp m L jtSeries) g g (w + 1) i j =
      Operators.blk (projOp m L jtSeries) 0 0 (w + 1) i j := by
    have := congrFun (congrFun hinit i) j
    rw [cellBlk_eq_blk_gen] at this
    rw [e0, ← tw0, this]
  rw [hrowsk k le_rfl hs hG i hi j, hY i hi j, ← e0, e2]

end Interior

end SkewRestorationClock.Grid
