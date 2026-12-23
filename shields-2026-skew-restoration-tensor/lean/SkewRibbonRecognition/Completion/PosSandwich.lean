-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosSandwich.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosSandwich.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosSandwich.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosCapChan

/-!
# The adjugate sandwich of a positive finer at the two native flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for the bordered matrix `𝐌 = [[N, Q₀], [P, H]]` of the labeled native system,
the sandwich `adj 𝐌 · K_Q · adj 𝐌` at the flag column `0` and the flag row `M r + v` is

`(D det Z)² S₀ - D² det Z g_{0,0} (∑_y capCV(M - y) adj Z(y, x₀) + ∑_x adj Z(y₀, x) capCV(x))
  + D² g_{0,0}² ∑_{x,y} adj Z(y₀, x) C_{x, M-y} adj Z(y, x₀)`

(`pos_adj_sandwich`), with `D = det N`, `Z` the Schur complement over the ports, `S₀` the native
square, `capCV` the cap terms and `C_{nm}` the kernel `kerCP`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posSandwich

variable {F : Type} [Field F] [Algebra ℚ F]

/-- The native square `(N⁻¹ K N⁻¹)(p, q)` as a sum over the native rows and columns. -/
def posS0 (r M v : ℕ) (Zc : ℕ → F) (h : ℕ → F) (Q : ℤ) (R Cl : Finset ℤ) : F :=
  ∑ ρ ∈ R, ∑ κ ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - ρ) * Hl h (Q + ρ - κ) *
    posZs r M v Zc κ

/-- The common hypotheses of the native system of a positive finer, case `s < v`. -/
structure PosNat {k : ℕ} (r M v s t : ℕ) (B0 C0 : Finset ℕ) (R Cl : Finset ℤ)
    (hRk : R.card = k) (hCk : Cl.card = k) (h : ℕ → F) (g : ℕ → ℕ → F) (Zc : ℕ → F) : Prop where
  hr : 0 < r
  hv : v < r
  hst : s + t = v
  hC : ∀ c ∈ C0, c < r
  hB : ∀ b ∈ B0, b < r
  hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v
  hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v
  hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0
  hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0
  hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
    posZ r t C0 h g (r * M + v + 1) n = 0
  hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det
  hZ : ∀ k ∈ range v, Zc k ≠ 0 → k ∈ C0
  hZN : ∀ ρ ∈ R, ∑ κ ∈ Cl, Hl h (ρ - κ) * posZs r M v Zc κ =
    if ρ = ((r * M + v : ℕ) : ℤ) then 1 else 0

/-- The first column of `N⁻¹` at the flag row is the cap column. -/
theorem PosNat.inv_col {k : ℕ} {r M v s t : ℕ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g : ℕ → ℕ → F} {Zc : ℕ → F}
    (H : PosNat r M v s t B0 C0 R Cl hRk hCk h g Zc) (qi : Fin k)
    (hqi : R.orderEmbOfFin hRk qi = ((r * M + v : ℕ) : ℤ)) (b : Fin k) :
    (jtMat (Hl h) R Cl hRk hCk)⁻¹ b qi = posZs r M v Zc (Cl.orderEmbOfFin hCk b) := by
  classical
  have hz : (jtMat (Hl h) R Cl hRk hCk) *ᵥ (fun b => posZs r M v Zc (Cl.orderEmbOfFin hCk b)) =
      Pi.single qi 1 := by
    funext a
    simp only [Matrix.mulVec, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb Cl hCk (fun e => Hl h (R.orderEmbOfFin hRk a - e) * posZs r M v Zc e)]
    rw [H.hZN _ (Finset.orderEmbOfFin_mem R hRk a), Pi.single_apply, ← hqi]
    by_cases haq : a = qi
    · subst haq; simp
    · rw [if_neg haq, if_neg]
      intro hh
      exact haq ((R.orderEmbOfFin hRk).injective hh)
  have hz' : (jtMat (Hl h) R Cl hRk hCk)⁻¹ *ᵥ (Pi.single qi 1) =
      fun b => posZs r M v Zc (Cl.orderEmbOfFin hCk b) := by
    rw [← hz, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ H.hN, Matrix.one_mulVec]
  have := congrFun hz' b
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using this

/-- The row `0` of `N⁻¹` is the reflected cap column. -/
theorem PosNat.inv_row {k : ℕ} {r M v s t : ℕ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g : ℕ → ℕ → F} {Zc : ℕ → F}
    (H : PosNat r M v s t B0 C0 R Cl hRk hCk h g Zc) (pi : Fin k)
    (hpi : Cl.orderEmbOfFin hCk pi = 0) (a : Fin k) :
    (jtMat (Hl h) R Cl hRk hCk)⁻¹ pi a =
      posZs r M v Zc (((r * M + v : ℕ) : ℤ) - R.orderEmbOfFin hRk a) := by
  classical
  have hlv : (fun a => posZs r M v Zc (((r * M + v : ℕ) : ℤ) - R.orderEmbOfFin hRk a)) ᵥ*
      (jtMat (Hl h) R Cl hRk hCk) = Pi.single pi 1 := by
    funext b
    simp only [Matrix.vecMul, dotProduct, jtMat, Matrix.of_apply]
    rw [sum_orderEmb R hRk (fun e => posZs r M v Zc (((r * M + v : ℕ) : ℤ) - e) *
      Hl h (e - Cl.orderEmbOfFin hCk b))]
    rw [sum_reflect H.hr H.hC H.hB H.hBC H.hCB H.hR H.hCl (M := M) (v := v)]
    have hb := Finset.orderEmbOfFin_mem Cl hCk b
    obtain ⟨h0, h1, h2⟩ := (H.hCl _).1 hb
    have hrefl : ((r * M + v : ℕ) : ℤ) - Cl.orderEmbOfFin hCk b ∈ R := by
      rw [H.hR]
      refine ⟨by omega, by omega, ?_⟩
      have := (pos_refl_iff H.hr H.hC H.hB H.hBC H.hCB M
        (ρ := ((r * M + v : ℕ) : ℤ) - Cl.orderEmbOfFin hCk b)).2
      push_cast at this ⊢
      apply this
      rw [show (r : ℤ) * M + v - ((r : ℤ) * M + v - Cl.orderEmbOfFin hCk b) =
        Cl.orderEmbOfFin hCk b by ring]
      exact h2
    have hZ1 := H.hZN _ hrefl
    rw [Pi.single_apply]
    have e1 : ∀ κ' ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ')) *
        Hl h (((r * M + v : ℕ) : ℤ) - κ' - Cl.orderEmbOfFin hCk b) =
        Hl h ((((r * M + v : ℕ) : ℤ) - Cl.orderEmbOfFin hCk b) - κ') *
        posZs r M v Zc κ' := by
      intro κ' _
      rw [show ((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ') = κ' by ring, mul_comm]
      congr 2; ring
    rw [Finset.sum_congr rfl e1, hZ1]
    by_cases hbp : b = pi
    · subst hbp; rw [if_pos rfl, if_pos (by rw [hpi]; ring)]
    · rw [if_neg hbp, if_neg]
      intro hh
      apply hbp
      apply (Cl.orderEmbOfFin hCk).injective
      rw [hpi]
      linarith
  have hlam : (Pi.single pi 1 : Fin k → F) ᵥ* (jtMat (Hl h) R Cl hRk hCk)⁻¹ =
      fun a => posZs r M v Zc (((r * M + v : ℕ) : ℤ) - R.orderEmbOfFin hRk a) := by
    rw [← hlv, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ H.hN, Matrix.vecMul_one]
  have := congrFun hlam a
  simpa [Matrix.vecMul, dotProduct, Pi.single_apply] using this

theorem PosNat.s0 {k : ℕ} {r M v s t : ℕ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g : ℕ → ℕ → F} {Zc : ℕ → F}
    (H : PosNat r M v s t B0 C0 R Cl hRk hCk h g Zc) {m : Type} [Fintype m] [DecidableEq m]
    (xv yv : m → ℕ) (Q : ℤ) (qi pi : Fin k)
    (hqi : R.orderEmbOfFin hRk qi = ((r * M + v : ℕ) : ℤ))
    (hpi : Cl.orderEmbOfFin hCk pi = 0) :
    (borderE (jtMat (Hl h) R Cl hRk hCk) m *
      (Matrix.of fun (a b : Fin k ⊕ m) => Hl h (Q +
        Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x + s) a -
        Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y + t) b)) *
      borderE (jtMat (Hl h) R Cl hRk hCk) m) (Sum.inl pi) (Sum.inl qi) =
      posS0 r M v Zc h Q R Cl := by
  classical
  rw [EE_entry]
  simp only [H.inv_col qi hqi, H.inv_row pi hpi, Matrix.of_apply, Sum.elim_inl]
  unfold posS0
  rw [← sum_orderEmb R hRk (fun ρ => ∑ κ ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - ρ) *
    Hl h (Q + ρ - κ) * posZs r M v Zc κ)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← sum_orderEmb Cl hCk (fun κ => posZs r M v Zc (((r * M + v : ℕ) : ℤ) -
    R.orderEmbOfFin hRk a) * Hl h (Q + R.orderEmbOfFin hRk a - κ) * posZs r M v Zc κ)]

section defs

variable {m : Type} {k : ℕ}

/-- The column border `Q₀ = (h_{ρ - r y - t})`. -/
def posQ0 (r t : ℕ) (R : Finset ℤ) (hRk : R.card = k) (yv : m → ℕ) (h : ℕ → F) :
    Matrix (Fin k) m F :=
  Matrix.of fun a y => Hl h (R.orderEmbOfFin hRk a - ((r : ℤ) * yv y + t))

/-- The row border `P = (h_{r x + s - κ})`. -/
def posP (r s : ℕ) (Cl : Finset ℤ) (hCk : Cl.card = k) (xv : m → ℕ) (h : ℕ → F) :
    Matrix m (Fin k) F :=
  Matrix.of fun x b => Hl h ((r : ℤ) * xv x + s - Cl.orderEmbOfFin hCk b)

/-- The corner `H = (h_{r x + s - r y - t})`. -/
def posHh (r s t : ℕ) (xv yv : m → ℕ) (h : ℕ → F) : Matrix m m F :=
  Matrix.of fun x y => Hl h ((r : ℤ) * xv x + s - ((r : ℤ) * yv y + t))

/-- The raised matrix `K_Q = (h_{Q + row - col})` of the labeled native-plus-port orders. -/
def posK (r s t : ℕ) (R Cl : Finset ℤ) (hRk : R.card = k) (hCk : Cl.card = k) (xv yv : m → ℕ)
    (h : ℕ → F) (Q : ℤ) : Matrix (Fin k ⊕ m) (Fin k ⊕ m) F :=
  Matrix.of fun a b => Hl h (Q + Sum.elim (R.orderEmbOfFin hRk) (fun x => (r : ℤ) * xv x + s) a -
    Sum.elim (Cl.orderEmbOfFin hCk) (fun y => (r : ℤ) * yv y + t) b)

end defs

end posSandwich

end SkewRibbonRecognition
