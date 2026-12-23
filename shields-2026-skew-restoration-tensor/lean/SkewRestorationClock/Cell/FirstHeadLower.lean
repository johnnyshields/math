/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FirstHeadLower.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.Pivot
import SkewRestorationClock.Cell.FreeEdgeBoard
import SkewRestorationClock.Operators.HeadsLowerEntry
import SkewRestorationClock.Operators.RibbonJoin
import SkewRestorationClock.Operators.UniqueEndZero

/-!
# The first internal head is strictly lower: `lem:lower-entry` with `lem:free-stop`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `prop:admission`): "For `d > 0` the first-head difference has last column of exact
order `c` by `eq:pivot` and `lem:free-stop`.  `lem:lower-entry`, `lem:include` give the required
inclusion."

For the heads `B^± = B_1^±` of the two readings at the first internal window, the initial heads
`A^±` and the deviation `X = X_1` with `B^+ - A^+ = e f_+ + X`, `B^- - A^- = e f_- - X` (the
conclusion of `lem:enter` at the window `p`, `Operators.lem_enter_mate`), put `D' = B^+ - B^-`,
`r = f_+ - f_-`.  Then `D' = (A^+ - A^-) + e r + 2 X`, so `D' e_w = (A^+ - A^-) e_w + 2 X e_w` for
`r_w = 0`.

* `first_head_lower`: with `D e_w` of order `c = w - d` and `[z^c] D e_w = -r_d` (`eq:pivot`),
  `[z^c] X e_w = 0` (`lem:free-stop`), `X e_w` of order at least `c`, `r` supported on `[0, d]`
  with `r_d ≠ 0`, no upper entries of `X` at displacements `≥ d` and `eq:comm`, `eq:polar` for
  `(D', X)` (the output of `lem:enter`), the deviation `X` is strictly lower triangular.
* `incl_first_head`: with the board data of `incl_of_lower`, the selection of the initial window is
  included in that of the first internal window.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {w : ℕ}

section Lower

variable {K : Type*} [Field K] [CharZero K] [IsFormallyReal K]

/-- **The first internal head is strictly lower.** -/
theorem first_head_lower (Bp Bm Ap Am X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {d c : ℕ}
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hAp : ∀ j, Ap 0 j = 0) (hAm : ∀ j, Am 0 j = 0) (hX0 : ∀ j, X 0 j = 0)
    (hp : Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X)
    (hm : Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X)
    (hrz : ∀ j : Fin (w + 1), d < (j : ℕ) → Bp 0 j - Bm 0 j = 0)
    (hrd : Bp 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((Ap - Am) *ᵥ mono w w) c)
    (hpivc : ((Ap - Am) *ᵥ mono w w) ⟨c, by omega⟩ = -(Bp 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩))
    (hXw : Vz (X *ᵥ mono w w) c) (hy1 : (X *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hXup : ∀ i j : Fin (w + 1), (i : ℕ) + d ≤ (j : ℕ) → X i j = 0)
    (hcomm : ∀ u x : K⟦X⟧,
      ((Bp - Bm) * mulMat w (act X x) - mulMat w (act X x) * (Bp - Bm)) *ᵥ coeffVec w u =
        ((Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm)) *ᵥ coeffVec w x)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act (Bp - Bm) u) +
          mulMat w u * mulMat w (act (Bp - Bm) x)) * X) -
        fapp (Bp 0 - Bm 0) (x * act X u)) :
    ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → X i j = 0 := by
  have hcw : c = w - d := by omega
  subst hcw
  have hdw : d ≤ w := by omega
  have hrw : Bp 0 (Fin.last w) - Bm 0 (Fin.last w) = 0 := hrz _ (by simp; omega)
  have e1 : ∀ i : Fin (w + 1), coeffVec w (1 : K⟦X⟧) i = if i = 0 then 1 else 0 := by
    intro i
    rw [coeffVec_one_eq_single]
    simp [Pi.single_apply]
  have hBp : ∀ i j, Bp i j = Ap i j + coeffVec w (1 : K⟦X⟧) i * Bp 0 j + X i j := by
    intro i j
    have := congrFun (congrFun hp i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, one_mul] at this
    linear_combination this
  have hBm : ∀ i j, Bm i j = Am i j + coeffVec w (1 : K⟦X⟧) i * Bm 0 j - X i j := by
    intro i j
    have := congrFun (congrFun hm i) j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, neg_mul, one_mul] at this
    linear_combination this
  have hD : Bp - Bm = (Ap - Am) +
      Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0 - Bm 0) + (2 : K) • X := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.sub_apply]
    linear_combination hBp i j - hBm i j
  refine lem_lower_entry (Bp - Bm) X (Bp 0 - Bm 0) d hd hdw ?_ hrd ?_ ?_ ?_ hX0 hXup hcomm hpolar
  · intro j
    rw [hD]
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
      smul_eq_mul, hAp, hAm, hX0, e1, Pi.sub_apply]
    simp
  · intro k hk; exact hrz k hk
  · intro i hi
    have h1 : ((Bp - Bm) *ᵥ mono w w) i = ((Ap - Am) *ᵥ mono w w) i + 2 * (X *ᵥ mono w w) i := by
      rw [hD, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0 - Bm 0) *ᵥ mono w w) i = 0 := by
        rw [vecMulVec_mulVec']
        have : (Bp 0 - Bm 0) ⬝ᵥ mono w w = 0 := by
          rw [dot_mono _ le_rfl]; exact hrw
        rw [this, zero_smul]; rfl
      rw [this, add_zero]
    have h2 := hpiv0 i (by omega)
    have h3 := hXw i (by omega)
    have : (Bp - Bm) i (Fin.last w) = ((Bp - Bm) *ᵥ mono w w) i :=
      (mulVec_mono _ le_rfl i).symm
    rw [this, h1, h2, h3]; ring
  · have h1 : ((Bp - Bm) *ᵥ mono w w) ⟨w - d, by omega⟩ =
        ((Ap - Am) *ᵥ mono w w) ⟨w - d, by omega⟩ + 2 * (X *ᵥ mono w w) ⟨w - d, by omega⟩ := by
      rw [hD, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have : (Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0 - Bm 0) *ᵥ mono w w)
          ⟨w - d, by omega⟩ = 0 := by
        rw [vecMulVec_mulVec']
        have : (Bp 0 - Bm 0) ⬝ᵥ mono w w = 0 := by
          rw [dot_mono _ le_rfl]; exact hrw
        rw [this, zero_smul]; rfl
      rw [this, add_zero]
    have h4 : (Bp - Bm) ⟨w - d, by omega⟩ (Fin.last w) =
        ((Bp - Bm) *ᵥ mono w w) ⟨w - d, by omega⟩ := (mulVec_mono _ le_rfl _).symm
    rw [h4, h1, hpivc, hy1]
    intro h
    apply hrd
    have h' : Bp 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩ = 0 := by
      have := h
      rw [mul_zero, add_zero, neg_eq_zero] at this
      exact this
    exact h'

/-- **`first_head_lower` with the displacement bound from `eq:polar`.**  The entries of `X` above
the displacement `d` vanish by `upper_zero_above` (the sum of squares of `lem:unique-end`: "no `X`
has a nonnegative upper displacement `v > d`"); only the `d`-diagonal remains an input (`hdiag`,
the conclusion of `lem:unique-end` for a singly occurring largest signature). -/
theorem first_head_lower_of_diag (Bp Bm Ap Am X : Matrix (Fin (w + 1)) (Fin (w + 1)) K) {d c : ℕ}
    (hcd : c + d = w) (hc : 1 ≤ c) (hd : 0 < d)
    (hAp : ∀ j, Ap 0 j = 0) (hAm : ∀ j, Am 0 j = 0) (hX0 : ∀ j, X 0 j = 0)
    (hp : Bp - Ap = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bp 0) + (1 : K) • X)
    (hm : Bm - Am = Matrix.vecMulVec (coeffVec w (1 : K⟦X⟧)) (Bm 0) + (-1 : K) • X)
    (hrz : ∀ j : Fin (w + 1), d < (j : ℕ) → Bp 0 j - Bm 0 j = 0)
    (hrd : Bp 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩ ≠ 0)
    (hpiv0 : Vz ((Ap - Am) *ᵥ mono w w) c)
    (hpivc : ((Ap - Am) *ᵥ mono w w) ⟨c, by omega⟩ = -(Bp 0 ⟨d, by omega⟩ - Bm 0 ⟨d, by omega⟩))
    (hy1 : (X *ᵥ mono w w) ⟨c, by omega⟩ = 0)
    (hdiag : ∀ i j : Fin (w + 1), (i : ℕ) + d = (j : ℕ) → X i j = 0)
    (hcomm : ∀ u x : K⟦X⟧,
      ((Bp - Bm) * mulMat w (act X x) - mulMat w (act X x) * (Bp - Bm)) *ᵥ coeffVec w u =
        ((Bp - Bm) * mulMat w (act X u) - mulMat w (act X u) * (Bp - Bm)) *ᵥ coeffVec w x)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act (Bp - Bm) u) +
          mulMat w u * mulMat w (act (Bp - Bm) x)) * X) -
        fapp (Bp 0 - Bm 0) (x * act X u)) :
    ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → X i j = 0 := by
  have hup : ∀ a b : Fin (w + 1), (a : ℕ) + d < (b : ℕ) → X a b = 0 :=
    upper_zero_above (Bp - Bm) X (by omega)
      (fun k hk => by rw [Matrix.sub_apply]; exact hrz k hk) hX0 hpolar
  have hXup : ∀ i j : Fin (w + 1), (i : ℕ) + d ≤ (j : ℕ) → X i j = 0 := by
    intro i j h
    rcases Nat.lt_or_ge ((i : ℕ) + d) j with h' | h'
    · exact hup i j h'
    · exact hdiag i j (by omega)
  have hXw : Vz (X *ᵥ mono w w) c := by
    intro i hi
    rw [mulVec_mono _ le_rfl]
    exact hup i _ (by change (i : ℕ) + d < w; omega)
  exact first_head_lower Bp Bm Ap Am X hcd hc hd hAp hAm hX0 hp hm hrz hrd hpiv0 hpivc hXw hy1
    hXup hcomm hpolar

/-- **The zero first row: absence and two unit signatures.**  If `r = f_+ - f_-` vanishes
(absence, `d = -1`, or two unit signatures), `eq:polar` alone kills every upper entry of `X`:
above the diagonal by `upper_zero_above`, on the diagonal by `top_square_zero` (a sum of squares).
-/
theorem first_head_lower_of_zero_row (Bp Bm X : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (hX0 : ∀ j, X 0 j = 0) (hr0 : ∀ j, Bp 0 j - Bm 0 j = 0)
    (hpolar : ∀ u x : K⟦X⟧, 2 * Matrix.trace (mulMat w u * X * mulMat w x * X) =
      Matrix.trace ((mulMat w x * mulMat w (act (Bp - Bm) u) +
          mulMat w u * mulMat w (act (Bp - Bm) x)) * X) -
        fapp (Bp 0 - Bm 0) (x * act X u)) :
    ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → X i j = 0 := by
  have hrz : ∀ k : Fin (w + 1), 0 < (k : ℕ) → (Bp - Bm) 0 k = 0 := fun k _ => by
    rw [Matrix.sub_apply]; exact hr0 k
  have hup : ∀ a c : Fin (w + 1), (a : ℕ) + 0 < (c : ℕ) → X a c = 0 :=
    upper_zero_above (Bp - Bm) X (Nat.zero_le _) hrz hX0 hpolar
  have hlow : ∀ a c : Fin (w + 1), a < c → X a c = 0 := fun a c h => hup a c (by
    have : (a : ℕ) < c := h
    omega)
  have hsq := top_square_zero (Bp - Bm) X hrz hX0 hlow hpolar
  have hD00 : (Bp - Bm) 0 0 = 0 := by rw [Matrix.sub_apply]; exact hr0 0
  rw [hD00, zero_mul] at hsq
  have hz := eq_zero_of_sum_mul_self_eq_zero (Finset.range (w + 1)) (fun x => dDiag X 0 x)
    (by simpa [sq] using hsq)
  intro i j hij
  rcases lt_or_eq_of_le hij with h | h
  · exact hlow i j h
  · have := hz i (Finset.mem_range.mpr i.2)
    unfold dDiag at this
    rw [dif_pos (by have := i.2; omega)] at this
    have hj : j = i := Fin.ext h.symm
    subst hj
    simpa using this

end Lower

/-- **The initial inclusion at the first internal head** (`prop:admission`, "`lem:lower-entry`,
`lem:include` give the required inclusion"): the plus reading of a board `L` over `Frac Λ` with an
order-paired selection, the heads at the windows `0` and `a`, and `Y` the deviation of `lem:enter`
for the pair of readings.  If `Y` is strictly lower triangular (`first_head_lower`), the selection
of the window `0` is included in that of the window `a`. -/
theorem incl_first_head {m a : ℕ} {C I : Finset (Fin (m + 1))}
    {L : Matrix (Fin (m + 1)) (Fin (m + 1)) LambdaField} {e : C ≃ I}
    (he : ∀ c d : C, ((c : Fin (m + 1)) : ℕ) < (d : Fin (m + 1)) →
      ((e c : Fin (m + 1)) : ℕ) < ((e d : Fin (m + 1)) : ℕ))
    (hweak : ∀ c : C, ((c : Fin (m + 1)) : ℕ) ≤ ((e c : Fin (m + 1)) : ℕ))
    (hL : IsPaddedInverse (mulMat m jtSeries) L C I) (h0 : (0 : Fin (m + 1)) ∉ C)
    (hw0 : 0 + (w + 1) ≤ m + 1) (hws : a + (w + 1) ≤ m + 1)
    (c0 : IsCut L 0) (cH0 : IsCut L (0 + (w + 1))) (ca : IsCut L a)
    (caw : IsCut L (a + (w + 1)))
    (Y : Matrix (Fin (w + 1)) (Fin (w + 1)) LambdaField)
    (hp : blk (projOp m L jtSeries) a a (w + 1) - blk (projOp m L jtSeries) 0 0 (w + 1) =
      Matrix.vecMulVec (coeffVec w (1 : LambdaField⟦X⟧)) (blk (projOp m L jtSeries) a a (w + 1) 0) +
        (1 : LambdaField) • Y)
    (hY : ∀ i j : Fin (w + 1), (i : ℕ) ≤ j → Y i j = 0) :
    Incl w a hw0 hws C I :=
  Ribbon.incl_of_lower he hweak hL h0 hw0 hws c0 cH0 ca caw Y hp fun x y h => hY x y h

end SkewRestorationClock.Cell
