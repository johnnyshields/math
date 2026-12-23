/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRestorationClock/Cell/FreeStop.lean (nonspanning ribbon head inclusions (ribbonSelInclNonspanning))
import SkewRestorationClock.Cell.Form
import SkewRestorationClock.Operators.HeadsLowerEntry

/-!
# The algebra of `lem:free-stop`

Formalizes `shields-2026-skew-restoration-clock.tex`, «Admitting a mark on a single copy»
(`sec:cell`, `lem:free-stop`): "Suppose a greatest signature before the stop occurs exactly once.
Put `c = w - d`.  Then `[z^c] X_1 e_w = 0`."

Elements of `R = 𝕂[z]/z^(w+1)` are vectors `Fin (w+1) → 𝕂`; `rm a b` is the product in `R`,
`mono w d = e_d = z^d`.  The identity `eq:free-edge` is `freeEdge`: the class modulo `𝕂 e` of

`X_{j+1}(u D x + x D u + r_1(u) x + r_j(x) u + 2 u X_j x + 2 x X_1 u) + [D, M_{X_j x}] u
  + [D, M_{X_1 u}] x - r_1(u) X_j x - r_j(x) X_1 u - 2 (X_j x)(X_1 u)`.

* `free_edge_row`: for the driver `u = e_d` and the input `x = e_w`, with `D e_w` of order `c` and
  `[z^c] D e_w = -r` (`eq:pivot`), `D u` and `X_1 u` with zero constant, `X_j e_w` of order at
  least `c`, `r_1(u) = r` and `r_j(x) = 0`, the row `c` of `freeEdge` is
  `2 y_j (y_{j+1} - r)` for `y_j = [z^c] X_j e_w`; so the identity gives `y_j (y_{j+1} - r) = 0`.
* `free_stop_core`: if `r ≠ 0`, `y_k = 0`, and `y_j (y_{j+1} - r) = 0` for `1 ≤ j < k`, then
  `y_1 = 0`.

The identity `eq:free-edge` itself (the expansion of the derivative of the head blocks along the
driver `z^p u` on a free interval) is an input.

Sorry-free.
-/

namespace SkewRestorationClock.Cell

open PowerSeries Matrix SkewRestorationClock.Operators

variable {K : Type*} [Field K] {w : ℕ}

/-- The monomial `e_d = z^d` of `R`. -/
def mono (w d : ℕ) : Fin (w + 1) → K := fun i => if (i : ℕ) = d then 1 else 0

/-- The product of two elements of `R`. -/
noncomputable def rm (a b : Fin (w + 1) → K) : Fin (w + 1) → K := mulMat w (ofVec w a) *ᵥ b

theorem rm_eq_coeffVec (a b : Fin (w + 1) → K) :
    rm a b = coeffVec w (ofVec w a * ofVec w b) := by
  calc rm a b = mulMat w (ofVec w a) *ᵥ coeffVec w (ofVec w b) := by
        rw [coeffVec_ofVec]; rfl
    _ = _ := mulMat_mulVec _ _

theorem rm_comm (a b : Fin (w + 1) → K) : rm a b = rm b a := by
  rw [rm_eq_coeffVec, rm_eq_coeffVec, mul_comm]

theorem rm_Vz {a b : Fin (w + 1) → K} {p q : ℕ} (ha : Vz a p) (hb : Vz b q) :
    Vz (rm a b) (p + q) := by
  have ha' : Vz (coeffVec w (ofVec w a)) p := by rwa [coeffVec_ofVec]
  exact Vz_mulMat ha' hb

theorem rm_mono_right (v : Fin (w + 1) → K) {d : ℕ} (hd : d ≤ w) (i : Fin (w + 1)) :
    rm v (mono w d) i = if d ≤ (i : ℕ) then v ⟨(i : ℕ) - d, by omega⟩ else 0 := by
  unfold rm
  simp only [Matrix.mulVec, dotProduct, mono, mulMat_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (⟨d, by omega⟩ : Fin (w + 1))]
  · by_cases h : d ≤ (i : ℕ)
    · simp [h, coeff_ofVec_of_lt v (show (i : ℕ) - d < w + 1 by omega)]
    · simp [h]
  · intro j _ hj
    have : (j : ℕ) ≠ d := fun h => hj (Fin.ext h)
    simp [this]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Multiplying an element of order at least `c = w - d` by `z^d` leaves only the top term. -/
theorem rm_mono_shift {d c : ℕ} (hcd : c + d = w) {v : Fin (w + 1) → K} (hv : Vz v c) :
    rm v (mono w d) = v ⟨c, by omega⟩ • mono w w := by
  funext i
  rw [rm_mono_right v (by omega)]
  simp only [Pi.smul_apply, mono, smul_eq_mul]
  by_cases hi : (i : ℕ) = w
  · have h2 : d ≤ w := by omega
    have e : w - d = c := by omega
    simp only [hi, h2, e, ↓reduceIte, mul_one]
  · simp only [hi, ↓reduceIte, mul_zero]
    have hil := i.isLt
    split_ifs with h1
    · exact hv _ (by change (i : ℕ) - d < c; omega)
    · rfl

theorem rm_mono_top (v : Fin (w + 1) → K) : rm v (mono w w) = v 0 • mono w w := by
  have := rm_mono_shift (K := K) (w := w) (d := w) (c := 0) (by omega) (v := v) (Vz_zero v)
  rw [this]
  rfl

theorem vz_one_iff (v : Fin (w + 1) → K) : Vz v 1 ↔ v 0 = 0 := by
  constructor
  · intro h; exact h 0 (by simp)
  · intro h i hi
    have : i = 0 := Fin.ext (by rw [Fin.val_zero]; omega)
    rw [this]; exact h

/-- The class modulo `𝕂 e` of the left side of `eq:free-edge`, for the driver `u` and the input
`x`. -/
noncomputable def freeEdge (D X1 Xj Xj1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (u x : Fin (w + 1) → K) (r1u rjx : K) : Fin (w + 1) → K :=
  Xj1 *ᵥ (rm u (D *ᵥ x) + rm x (D *ᵥ u) + r1u • x + rjx • u + (2 : K) • rm u (Xj *ᵥ x) +
      (2 : K) • rm x (X1 *ᵥ u))
    + (D *ᵥ rm (Xj *ᵥ x) u - rm (Xj *ᵥ x) (D *ᵥ u))
    + (D *ᵥ rm (X1 *ᵥ u) x - rm (X1 *ᵥ u) (D *ᵥ x))
    - r1u • (Xj *ᵥ x) - rjx • (X1 *ᵥ u) - (2 : K) • rm (Xj *ᵥ x) (X1 *ᵥ u)

/-- **Row `c` of `eq:free-edge`.**  With `u = e_d`, `x = e_w`, `c = w - d ≥ 1`, `D e_w` of order
`c` with `[z^c] D e_w = -r` (`eq:pivot`), `D u` and `X_1 u` with zero constant, `X_j e_w` of order
at least `c`, `r_1(u) = r`, `r_j(x) = 0`: the identity gives `y_j (y_{j+1} - r) = 0`. -/
theorem free_edge_row [CharZero K] {d c : ℕ} (hcd : c + d = w) (hc : 1 ≤ c)
    (D X1 Xj Xj1 : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (r r1u rjx : K)
    (hDw0 : Vz (D *ᵥ mono w w) c) (hDwc : (D *ᵥ mono w w) ⟨c, by omega⟩ = -r)
    (hDu0 : (D *ᵥ mono w d) 0 = 0) (hX1u0 : (X1 *ᵥ mono w d) 0 = 0)
    (hXj : Vz (Xj *ᵥ mono w w) c) (hr1u : r1u = r) (hrjx : rjx = 0)
    (hedge : InKe w (freeEdge D X1 Xj Xj1 (mono w d) (mono w w) r1u rjx)) :
    (Xj *ᵥ mono w w) ⟨c, by omega⟩ * ((Xj1 *ᵥ mono w w) ⟨c, by omega⟩ - r) = 0 := by
  set u : Fin (w + 1) → K := mono w d with hu
  set x : Fin (w + 1) → K := mono w w with hx
  set yj : K := (Xj *ᵥ x) ⟨c, by omega⟩ with hyj
  have hDu1 : Vz (D *ᵥ u) 1 := (vz_one_iff _).mpr hDu0
  have hX1u1 : Vz (X1 *ᵥ u) 1 := (vz_one_iff _).mpr hX1u0
  -- the products with `x` and `u`
  have a1 : rm u (D *ᵥ x) = (-r) • x := by
    rw [rm_comm, hu, rm_mono_shift hcd hDw0, hDwc]
  have a2 : rm x (D *ᵥ u) = 0 := by
    rw [rm_comm, hx, rm_mono_top, hDu0, zero_smul]
  have a4 : rm u (Xj *ᵥ x) = yj • x := by
    rw [rm_comm, hu, rm_mono_shift hcd hXj]
  have a5 : rm x (X1 *ᵥ u) = 0 := by
    rw [rm_comm, hx, rm_mono_top, hX1u0, zero_smul]
  have harg : rm u (D *ᵥ x) + rm x (D *ᵥ u) + r1u • x + rjx • u + (2 : K) • rm u (Xj *ᵥ x) +
      (2 : K) • rm x (X1 *ᵥ u) = (2 * yj) • x := by
    rw [a1, a2, a4, a5, hr1u, hrjx]
    module
  have hb : rm (Xj *ᵥ x) u = yj • x := by rw [rm_comm]; exact a4
  have hc3 : rm (X1 *ᵥ u) x = 0 := by rw [rm_comm]; exact a5
  have hE : freeEdge D X1 Xj Xj1 u x r1u rjx =
      (2 * yj) • (Xj1 *ᵥ x) + (yj • (D *ᵥ x) - rm (Xj *ᵥ x) (D *ᵥ u))
        + (0 - rm (X1 *ᵥ u) (D *ᵥ x)) - r1u • (Xj *ᵥ x) - rjx • (X1 *ᵥ u)
        - (2 : K) • rm (Xj *ᵥ x) (X1 *ᵥ u) := by
    unfold freeEdge
    rw [harg, hb, hc3, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_zero]
  have z1 : Vz (rm (Xj *ᵥ x) (D *ᵥ u)) (c + 1) := rm_Vz hXj hDu1
  have z2 : Vz (rm (X1 *ᵥ u) (D *ᵥ x)) (1 + c) := rm_Vz hX1u1 hDw0
  have z3 : Vz (rm (Xj *ᵥ x) (X1 *ᵥ u)) (c + 1) := rm_Vz hXj hX1u1
  obtain ⟨c', hc'⟩ := hedge
  have hrow := congrFun hc' ⟨c, by omega⟩
  rw [hE] at hrow
  have e0c : (e0 w : Fin (w + 1) → K) ⟨c, by omega⟩ = 0 := by
    simp [e0, Pi.single_apply, Fin.ext_iff]
    omega
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e0c,
    mul_zero] at hrow
  rw [z1 ⟨c, by omega⟩ (by simp), z2 ⟨c, by omega⟩ (by simp),
    z3 ⟨c, by omega⟩ (by simp)] at hrow
  have hDxc : (D *ᵥ x) ⟨c, by omega⟩ = -r := hDwc
  rw [hDxc, hrjx, hr1u] at hrow
  have hmul : (Xj1 *ᵥ x) ⟨c, by omega⟩ = (Xj1 *ᵥ mono w w) ⟨c, by omega⟩ := rfl
  have h2 : (2 : K) * (yj * ((Xj1 *ᵥ x) ⟨c, by omega⟩ - r)) = 0 := by
    rw [hmul]
    linear_combination hrow
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **`lem:free-stop`, the telescoping step.**  If `r ≠ 0`, `y_k = 0` and
`y_j (y_{j+1} - r) = 0` for `1 ≤ j < k`, then `y_1 = 0`. -/
theorem free_stop_core {y : ℕ → K} {r : K} {k : ℕ} (hr : r ≠ 0) (hk : 1 ≤ k) (hyk : y k = 0)
    (hstep : ∀ j, 1 ≤ j → j < k → y j * (y (j + 1) - r) = 0) : y 1 = 0 := by
  have key : ∀ n, n + 1 ≤ k → y (k - n) = 0 := by
    intro n
    induction n with
    | zero => intro _; simpa using hyk
    | succ n ih =>
      intro hn
      have h0 := ih (by omega)
      have hs := hstep (k - (n + 1)) (by omega) (by omega)
      have e : k - (n + 1) + 1 = k - n := by omega
      rw [e, h0] at hs
      have : y (k - (n + 1)) * (-r) = 0 := by simpa using hs
      rcases mul_eq_zero.mp this with h | h
      · exact h
      · exact absurd (neg_eq_zero.mp h) hr
  have := key (k - 1) (by omega)
  simpa [show k - (k - 1) = 1 by omega] using this

/-- **`lem:free-stop`, the algebra.**  `X_1, …, X_k` with the identities `eq:free-edge` at
`j = 1, …, k - 1` for the driver `e_d` and the input `e_w`, `r ≠ 0`, and the stop `y_k = 0`, give
`[z^c] X_1 e_w = 0`. -/
theorem free_stop_of_edges [CharZero K] {d c k : ℕ} (hcd : c + d = w) (hc : 1 ≤ c) (hk : 1 ≤ k)
    (D : Matrix (Fin (w + 1)) (Fin (w + 1)) K) (X : ℕ → Matrix (Fin (w + 1)) (Fin (w + 1)) K)
    (r : K) (hr : r ≠ 0) (rj : ℕ → K)
    (hDw0 : Vz (D *ᵥ mono w w) c) (hDwc : (D *ᵥ mono w w) ⟨c, by omega⟩ = -r)
    (hDu0 : (D *ᵥ mono w d) 0 = 0) (hX1u0 : (X 1 *ᵥ mono w d) 0 = 0)
    (hXj : ∀ j, 1 ≤ j → j ≤ k → Vz (X j *ᵥ mono w w) c) (hrjx : ∀ j, rj j = 0)
    (hedge : ∀ j, 1 ≤ j → j < k →
      InKe w (freeEdge D (X 1) (X j) (X (j + 1)) (mono w d) (mono w w) r (rj j)))
    (hyk : (X k *ᵥ mono w w) ⟨c, by omega⟩ = 0) :
    (X 1 *ᵥ mono w w) ⟨c, by omega⟩ = 0 := by
  refine free_stop_core (y := fun j => (X j *ᵥ mono w w) ⟨c, by omega⟩) hr hk hyk ?_
  intro j hj1 hjk
  exact free_edge_row hcd hc D (X 1) (X j) (X (j + 1)) r r (rj j) hDw0 hDwc hDu0 hX1u0
    (hXj j hj1 (by omega)) rfl (hrjx j) (hedge j hj1 hjk)

end SkewRestorationClock.Cell
