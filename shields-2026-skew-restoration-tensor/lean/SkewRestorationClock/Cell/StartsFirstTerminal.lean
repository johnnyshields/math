/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/StartsFirstTerminal.lean (dependency closure of the cell admission)
import SkewRestorationClock.Cell.StartsTurn
import SkewRestorationClock.Cell.FirstHeadF1
import SkewRestorationClock.Operators.UniqueEndFinal

/-!
# The start indicators of the first head and the terminal head agree before `c`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`prop:admission`): "Before `c` on the `d`-diagonal it agrees with the terminal cap" and, for the
residues, `lem:unique-end`: "At the selected monic the residue of this bare diagonal is the change
of indicators".

`start_first_eq_terminal`: let `HP`, `HT` be the first head and the terminal head of one reading
with the common gauges `u`, `v` (constant coefficient `1`).  If the gauged difference
`M_u (L_P - L_T) M_v` vanishes above the displacement `d` and its `d`-diagonal vanishes at the
position `x`, then the start indicators of the color of a pole `E` of span `d` agree at `x`: the
residue at the pole of the bare `d`-diagonal of `L_P - L_T` is the difference of the indicators
(`simplePole_dDiag`), and the bare and gauged diagonals agree (`gauge_peel`).

`starts_first_terminal_of_free`: with `eq:free-first` in the matrix form `B - T = col ρ` for the
gauged blocks `B = M_u L_P M_v`, `T = M_u L_T M_v`, and a vanishing last column of `B - T` above the
displacement `d`, the indicators of `HP` and `HT` agree at every `x + d < w`.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open SkewGluing SkewRestorationClock.Ribbon SkewRestorationClock.Operators PowerSeries Matrix

/-- **Equal `d`-diagonals of the gauged heads give equal start indicators.** -/
theorem start_first_eq_terminal {w : ℕ} (HP HT : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (E : PoleExp) (d : ℕ)
    (hb : (E.b : ℕ) = d)
    (hvan : ∀ a c : Fin (w + 1), (a : ℕ) + d < (c : ℕ) →
      (mulMat w u * (HP.L - HT.L) * mulMat w v) a c = 0)
    (x : ℕ)
    (hdiag : dDiag (mulMat w u * (HP.L - HT.L) * mulMat w v) d x = 0) :
    HP.start E.s x = HT.start E.s x := by
  have pP := gauge_peel u v hu hv d (HP.L - HT.L) _ rfl hvan
  have h0 : dDiag (HP.L - HT.L) d x = 0 := by rw [pP.2 x]; exact hdiag
  have hpole := (simplePole_dDiag HP E.hs E.hirr E.ι E.hι x).sub
    (simplePole_dDiag HT E.hs E.hirr E.ι E.hι x)
  subst hb
  rw [dDiag_sub, sub_eq_zero] at h0
  rw [← map_sub, h0, sub_self, map_zero] at hpole
  have hc := hpole.coeff_neg_one
  simp only [HahnSeries.coeff_zero] at hc
  have : (((HP.start E.s x - HT.start E.s x : ℤ)) : KK) = 0 := by
    rw [Int.cast_sub]; exact hc.symm
  have := Int.cast_eq_zero.mp this
  omega

/-- **The first head and the terminal head have the same starts before `c`**, from `eq:free-first`
in the matrix form `B - T = col ρ` and the vanishing of the last column of `B - T` above `d`. -/
theorem starts_first_terminal_of_free {w : ℕ} (HP HT : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) (E : PoleExp) (d : ℕ)
    (hb : (E.b : ℕ) = d) {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0)
    (col : Fin (w + 1) → LambdaField)
    (hBT : mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v =
      Matrix.vecMulVec col (rhoRow w W))
    (hlast : ∀ x : Fin (w + 1), (x : ℕ) + d < w →
      (mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v) x (Fin.last w) = 0)
    (x : ℕ) (hx : x + d < w) : HP.start E.s x = HT.start E.s x := by
  have e : mulMat w u * (HP.L - HT.L) * mulMat w v =
      mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  have hcol : ∀ a : Fin (w + 1), (a : ℕ) + d < w → col a = 0 := fun a ha =>
    col_order_of_upper hW _ 0 col (by simpa using hBT) (d := d) (fun x hx => by
      simpa using hlast x hx) (fun _ _ => rfl) a ha
  refine start_first_eq_terminal HP HT u v hu hv E d hb ?_ x ?_
  · intro a c hac
    rw [e, hBT, Matrix.vecMulVec_apply, hcol a (by have := c.2; omega), zero_mul]
  · unfold dDiag
    split_ifs with h
    · rw [e, hBT, Matrix.vecMulVec_apply, hcol ⟨x, by omega⟩ (by simpa using hx), zero_mul]
    · rfl

theorem headBoard_start_cases {w : ℕ} (h : HeadBoard w) (s : Lambda) (x : ℕ) :
    h.start s x = 0 ∨ h.start s x = 1 := by
  classical
  unfold HeadBoard.start
  split_ifs <;> simp

/-- **`hst` from the owner count.**  For the colors `E` of span `d` (`c + d = w`) the start
indicators of the first head `HP` and the initial head `H0P` of the plus reading agree at every
position, given:
* `hBT`, `hlast`: `eq:free-first` in the matrix form `B - T = col ρ` for the gauged first and
  terminal heads `HP`, `HT` and a vanishing last column of `B - T` above `d` (agreement at `x < c`
  with the terminal head, `starts_first_terminal_of_free`);
* `hturn`: the starts of `HT` at `x ≤ c` are the starts of the initial head `H0M` of the minus
  reading at `c - x` (`start_terminal_turn`);
* `hshape`: the source shape of the caps: the starts of `H0P` at `x < c` are the reflected starts
  `c - x` of `H0M` (the initial lists `x_1 < ... < x_m < c` and `c - x_m, ..., c - x_1`);
* `hvanA`, `hdiagA`: at `x = c` the gauged difference `B - A` of the first and initial heads
  vanishes above `d` and has zero `d`-diagonal at `c` (`[z^c] X_1 e_w = 0` of `lem:free-stop`). -/
theorem hst_of_shape {w : ℕ} (HP HT H0P H0M : HeadBoard w) (u v : LambdaField⟦X⟧)
    (hu : constantCoeff u = 1) (hv : constantCoeff v = 1) {d c : ℕ} (hcd : c + d = w)
    {W : LambdaField⟦X⟧} (hW : constantCoeff W ≠ 0) (col : Fin (w + 1) → LambdaField)
    (hBT : mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v =
      Matrix.vecMulVec col (rhoRow w W))
    (hlast : ∀ x : Fin (w + 1), (x : ℕ) + d < w →
      (mulMat w u * HP.L * mulMat w v - mulMat w u * HT.L * mulMat w v) x (Fin.last w) = 0)
    (hturn : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ x, x ≤ c →
      (HT.start E.s x = 1 ↔ H0M.start E.s (c - x) = 1))
    (hshape : ∀ E : PoleExp, (E.b : ℕ) = d → ∀ x, x < c →
      H0P.start E.s x = H0M.start E.s (c - x))
    (hvanA : ∀ a c' : Fin (w + 1), (a : ℕ) + d < (c' : ℕ) →
      (mulMat w u * (HP.L - H0P.L) * mulMat w v) a c' = 0)
    (hdiagA : dDiag (mulMat w u * (HP.L - H0P.L) * mulMat w v) d c = 0) :
    ∀ E : PoleExp, (E.b : ℕ) = d → ∀ l, HP.start E.s l = H0P.start E.s l := by
  intro E hb l
  rcases lt_trichotomy l c with hl | hl | hl
  · have h1 := starts_first_terminal_of_free HP HT u v hu hv E d hb hW col hBT hlast l (by omega)
    have h2 := hturn E hb l hl.le
    have h3 := hshape E hb l hl
    rcases headBoard_start_cases HT E.s l with h4 | h4 <;>
      rcases headBoard_start_cases H0M E.s (c - l) with h5 | h5
    · rw [h1, h4, h3, h5]
    · exact absurd (h2.mpr h5) (by omega)
    · exact absurd (h2.mp h4) (by omega)
    · rw [h1, h4, h3, h5]
  · subst hl
    exact start_first_eq_terminal HP H0P u v hu hv E d hb hvanA l hdiagA
  · have z : ∀ H : HeadBoard w, H.start E.s l = 0 := by
      intro H
      classical
      unfold HeadBoard.start
      rw [if_neg]
      intro hcs
      have := colorStart_lt H E.hs hcs
      omega
    rw [z HP, z H0P]

end SkewRestorationClock.Cell
