/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
import SkewRestorationBash.Exit.TerminalModularCongruence
import SkewRestorationBash.Exit.TerminalBlockSolveUnique
import SkewRestorationBash.Exit.TerminalLocalInput

/-!
# The terminal spectrum from the block solves (`a12terminal:spectrum`)

The coefficients of the local board's coframe `G_L` and of the anchor's coframe `R_Y` at the
physical positions `q + x` solve their retained row equations with the effective input `V`.
Mapped into the polynomial ring in the selected raws, the square-solve uniqueness identifies both
with `P V`; the anchor's terminal residual is `V_w + e_w^t H P_T V`.  Together with the modular
congruence these give the rank-one relation `P_L = P_T + a r`.
-/

namespace SkewRestorationBash

open MvPolynomial Matrix

variable {K ι IL IT CL CT : Type*} [Field K] [Fintype ι] [DecidableEq ι] [LinearOrder ι]
  [Fintype IL] [Fintype IT] [Fintype CL] [Fintype CT] [DecidableEq CL] [DecidableEq CT]

/-- **The terminal spectrum relation from the block solves.**
`VA` is the effective input and `HA` the local matrix, in the ring of raws, with images
`C θ X + q` and `C H` in the polynomial ring in the selected raws.  The coefficients of `G_L` and
`RAnc` at the positions `pos x` solve the retained row equations of the boards `(rowsL, colsL)` and
`(rowsT, colsT)` and vanish off their output columns.  The congruence holds below `N`, and `f`
is a scalar multiple of the anchor's terminal residual. -/
theorem terminal_rank_one_of_block_solves {A : Type*} [CommRing A]
    (ψ : A →+* MvPolynomial ι K) (GLoc RAnc : PowerSeries A) (f : A) (N : ℕ) (pos : ι → ℕ)
    (hpos : ∀ x, pos x < N) (θ : ι → K) (hθ : ∀ n, θ n ≠ 0) (q : ι → MvPolynomial ι K)
    (hq : ∀ n, ∀ m ∈ (q n).vars, n < m) (H : Matrix ι ι K) (w : ι) (c : K)
    (VA : ι → A) (HA : Matrix ι ι A)
    (hV : ∀ j, ψ (VA j) = C (θ j) * X j + q j) (hH : ∀ x y, ψ (HA x y) = C (H x y))
    (rowsL : IL ↪ ι) (colsL : CL ↪ ι) (BL : Matrix CL IL K)
    (hBL : BL * H.submatrix rowsL colsL = 1)
    (rowsT : IT ↪ ι) (colsT : CT ↪ ι) (BT : Matrix CT IT K)
    (hBT : BT * H.submatrix rowsT colsT = 1)
    (hLsupp : ∀ x, x ∉ Set.range colsL → PowerSeries.coeff (pos x) GLoc = 0)
    (hLrow : ∀ i, VA (rowsL i) + ∑ x, HA (rowsL i) x * PowerSeries.coeff (pos x) GLoc = 0)
    (hTsupp : ∀ x, x ∉ Set.range colsT → PowerSeries.coeff (pos x) RAnc = 0)
    (hTrow : ∀ i, VA (rowsT i) + ∑ x, HA (rowsT i) x * PowerSeries.coeff (pos x) RAnc = 0)
    (hfχ : ψ f = C c * ψ (VA w + ∑ x, HA w x * PowerSeries.coeff (pos x) RAnc))
    (hcong : ∀ n < N, PowerSeries.coeff n GLoc - PowerSeries.coeff n RAnc ∈ Ideal.span {f})
    (hrw : (if w = w then (1 : K) else 0) +
      ∑ x, H w x * embeddedNegativeInverse rowsT colsT BT x w ≠ 0) :
    ∃ a : ι → K, ∀ x y, embeddedNegativeInverse rowsL colsL BL x y =
      embeddedNegativeInverse rowsT colsT BT x y +
        a x * ((if w = y then 1 else 0) + ∑ x', H w x' * embeddedNegativeInverse rowsT colsT BT x' y) := by
  set PL := embeddedNegativeInverse rowsL colsL BL
  set PT := embeddedNegativeInverse rowsT colsT BT
  have hGL : ∀ x, ψ (PowerSeries.coeff (pos x) GLoc) = ∑ j, C (PL x j) * (C (θ j) * X j + q j) := by
    intro x
    refine block_solve_unique (C : K →+* MvPolynomial ι K) rowsL colsL H BL hBL
      (fun x => ψ (PowerSeries.coeff (pos x) GLoc)) (fun j => C (θ j) * X j + q j) ?_ ?_ x
    · intro x hx
      simp [hLsupp x hx]
    · intro i
      have := congrArg ψ (hLrow i)
      simpa only [map_add, map_sum, map_mul, map_zero, hV, hH] using this
  have hRYe : ∀ x, ψ (PowerSeries.coeff (pos x) RAnc) = ∑ j, C (PT x j) * (C (θ j) * X j + q j) := by
    intro x
    refine block_solve_unique (C : K →+* MvPolynomial ι K) rowsT colsT H BT hBT
      (fun x => ψ (PowerSeries.coeff (pos x) RAnc)) (fun j => C (θ j) * X j + q j) ?_ ?_ x
    · intro x hx
      simp [hTsupp x hx]
    · intro i
      have := congrArg ψ (hTrow i)
      simpa only [map_add, map_sum, map_mul, map_zero, hV, hH] using this
  have hRY : ∀ x, ∃ e, ψ (PowerSeries.coeff (pos x) RAnc) =
      ∑ j, C (PT x j) * (C (θ j) * X j + q j) + ψ f * e := fun x => ⟨0, by rw [hRYe x]; simp⟩
  have hf : ψ f = C c * ((C (θ w) * X w + q w) +
      ∑ x, C (H w x) * ∑ j, C (PT x j) * (C (θ j) * X j + q j)) := by
    rw [hfχ]
    simp only [map_add, map_sum, map_mul, hV, hH, hRYe]
  exact terminal_rank_one_of_congruence ψ GLoc RAnc f N pos hpos θ hθ q hq PL PT H w c hcong hGL hRY hf hrw

section Concrete

variable {w q : ℕ} (hq : w < q)

/-- The local matrix `H = (h_{x-y})`, with `h_n = 0` for `n < 0`. -/
noncomputable def localMatrix (x y : (Fin (w + 1))ᵒᵈ) : MvPolynomial ℕ+ ℚ :=
  if (OrderDual.ofDual y).val ≤ (OrderDual.ofDual x).val then
    rawH ((OrderDual.ofDual x).val - (OrderDual.ofDual y).val) else 0

/-- **The terminal spectrum relation, with the raw map and the local input constructed.**
The ring of raws is `ℚ[h_n]`, the selected raws `h_{q+j}` go to the coordinates, every other raw
to a scalar of `K`, the effective input is `V_i = [z^{q+i}] H γ` and the local matrix is
`(h_{i-c})`.  Positions are indexed by the order dual so that the input is lower triangular. -/
theorem terminal_rank_one_concrete [Algebra ℚ K] (κ : ℕ+ → K)
    (γ : ℕ → MvPolynomial ℕ+ ℚ) (hγ0 : γ 0 = 1)
    (hγ : ∀ m ≤ q + w, ∃ k : K, terminalRawMap (selectedDual w q hq) κ (γ m) = C k)
    (GLoc RAnc : PowerSeries (MvPolynomial ℕ+ ℚ)) (f : MvPolynomial ℕ+ ℚ)
    (wt : (Fin (w + 1))ᵒᵈ) (c : K)
    {IL IT CL CT : Type*} [Fintype IL] [Fintype IT] [Fintype CL] [Fintype CT]
    [DecidableEq CL] [DecidableEq CT]
    (rowsL : IL ↪ (Fin (w + 1))ᵒᵈ) (colsL : CL ↪ (Fin (w + 1))ᵒᵈ)
    (BL : Matrix CL IL K)
    (rowsT : IT ↪ (Fin (w + 1))ᵒᵈ) (colsT : CT ↪ (Fin (w + 1))ᵒᵈ)
    (BT : Matrix CT IT K)
    (hLsupp : ∀ x, x ∉ Set.range colsL → PowerSeries.coeff (q + (OrderDual.ofDual x).val) GLoc = 0)
    (hLrow : ∀ i, localInput γ q (OrderDual.ofDual (rowsL i)).val +
      ∑ x, localMatrix (w := w) (rowsL i) x *
        PowerSeries.coeff (q + (OrderDual.ofDual x).val) GLoc = 0)
    (hTsupp : ∀ x, x ∉ Set.range colsT → PowerSeries.coeff (q + (OrderDual.ofDual x).val) RAnc = 0)
    (hTrow : ∀ i, localInput γ q (OrderDual.ofDual (rowsT i)).val +
      ∑ x, localMatrix (w := w) (rowsT i) x *
        PowerSeries.coeff (q + (OrderDual.ofDual x).val) RAnc = 0)
    (hcong : ∀ n < q + w + 1, PowerSeries.coeff n GLoc - PowerSeries.coeff n RAnc ∈
      Ideal.span {f})
    (H : Matrix (Fin (w + 1))ᵒᵈ (Fin (w + 1))ᵒᵈ K)
    (hH : ∀ x y, terminalRawMap (selectedDual w q hq) κ (localMatrix (w := w) x y) = C (H x y))
    (hBL : BL * H.submatrix rowsL colsL = 1) (hBT : BT * H.submatrix rowsT colsT = 1)
    (hfχ : terminalRawMap (selectedDual w q hq) κ f = C c *
      terminalRawMap (selectedDual w q hq) κ (localInput γ q (OrderDual.ofDual wt).val +
        ∑ x, localMatrix (w := w) wt x * PowerSeries.coeff (q + (OrderDual.ofDual x).val) RAnc))
    (hrw : (if wt = wt then (1 : K) else 0) +
      ∑ x, H wt x * embeddedNegativeInverse rowsT colsT BT x wt ≠ 0) :
    ∃ a : (Fin (w + 1))ᵒᵈ → K, ∀ x y, embeddedNegativeInverse rowsL colsL BL x y =
      embeddedNegativeInverse rowsT colsT BT x y + a x *
        ((if wt = y then 1 else 0) +
          ∑ x', H wt x' * embeddedNegativeInverse rowsT colsT BT x' y) := by
  classical
  set ψ := terminalRawMap (selectedDual w q hq) κ
  choose qq hqq hVq using fun i : Fin (w + 1) => localInput_triangular hq κ γ hγ0 hγ i
  refine terminal_rank_one_of_block_solves ψ GLoc RAnc f (q + w + 1)
    (fun x => q + (OrderDual.ofDual x).val)
    (fun x => by have := (OrderDual.ofDual x).isLt; omega)
    (fun _ => (1 : K)) (fun _ => one_ne_zero) (fun x => qq (OrderDual.ofDual x))
    (fun n m hm => hqq (OrderDual.ofDual n) m hm) H wt c
    (fun x => localInput γ q (OrderDual.ofDual x).val) (localMatrix (w := w))
    (fun j => by simpa using hVq (OrderDual.ofDual j)) hH rowsL colsL BL hBL rowsT colsT BT hBT
    hLsupp hLrow hTsupp hTrow hfχ hcong hrw

end Concrete

end SkewRestorationBash
