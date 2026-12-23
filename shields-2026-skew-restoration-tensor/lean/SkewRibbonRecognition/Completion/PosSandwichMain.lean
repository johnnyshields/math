-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosSandwichMain.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosSandwichMain.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosSandwichMain.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosSandwich
import SkewRibbonRecognition.Completion.PosRecords

/-!
# The adjugate sandwich of a positive finer at the two native flags

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": for the bordered matrix `𝐌 = [[N, Q₀], [P, H]]` of the labeled native system with
the cap `Z`, the sandwich of the adjugate of `𝐌` around `K_Q` between the flag column `0` and the
flag row `M r + v` is the sum of the native square, two native/port channels carried by the cap terms,
and the port channel carried by the kernel `C_{nm}` (`pos_adj_sandwich`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posSandwichMain

variable {F : Type} [Field F] [Algebra ℚ F]

theorem PosNat.mu {k : ℕ} {r M v s t : ℕ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g : ℕ → ℕ → F} {Zc : ℕ → F}
    (H : PosNat r M v s t B0 C0 R Cl hRk hCk h g Zc) {m : Type} [Fintype m] [DecidableEq m]
    (yv : m → ℕ) (hst : s < v) (pi : Fin k) (hpi : Cl.orderEmbOfFin hCk pi = 0) (y : m) :
    ((jtMat (Hl h) R Cl hRk hCk)⁻¹ * posQ0 r t R hRk yv h) pi y =
      if yv y = 0 then ∑ j ∈ range v, Zc j * Hl h ((s : ℤ) - j) else 0 := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast H.hr
  unfold posQ0
  rw [Matrix.mul_apply]
  simp only [H.inv_row pi hpi, Matrix.of_apply]
  rw [sum_orderEmb R hRk (fun e => posZs r M v Zc (((r * M + v : ℕ) : ℤ) - e) *
    Hl h (e - ((r : ℤ) * yv y + t))),
    sum_reflect H.hr H.hC H.hB H.hBC H.hCB H.hR H.hCl (M := M) (v := v)]
  have e1 : ∀ κ' ∈ Cl, posZs r M v Zc (((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ')) *
      Hl h ((((r * M + v : ℕ) : ℤ) - κ') - ((r : ℤ) * yv y + t)) =
      Hl h ((((r * M + v : ℕ) : ℤ) - κ') - ((r : ℤ) * yv y + t)) * posZs r M v Zc κ' := by
    intro κ' _
    rw [show ((r * M + v : ℕ) : ℤ) - (((r * M + v : ℕ) : ℤ) - κ') = κ' by ring, mul_comm]
  rw [Finset.sum_congr rfl e1,
    sum_posZs H.hCl H.hr H.hv H.hZ (fun κ => Hl h ((((r * M + v : ℕ) : ℤ) - κ) -
      ((r : ℤ) * yv y + t)))]
  by_cases hy : yv y = 0
  · rw [if_pos hy]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [hy]; have : (s : ℤ) = v - t := by have := H.hst; omega
    rw [this]; push_cast; ring
  · rw [if_neg hy]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjv := Finset.mem_range.1 hj
    have hy1 : 1 ≤ yv y := Nat.one_le_iff_ne_zero.2 hy
    have : (r : ℤ) ≤ (r : ℤ) * yv y := by nlinarith [(by exact_mod_cast hy1 : (1 : ℤ) ≤ yv y)]
    have hcomm : (M : ℤ) * r = r * M := mul_comm _ _
    rw [Hl_neg h (by push_cast; have := H.hst; have := H.hv; omega), mul_zero]

theorem PosNat.nu {k : ℕ} {r M v s t : ℕ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g : ℕ → ℕ → F} {Zc : ℕ → F}
    (H : PosNat r M v s t B0 C0 R Cl hRk hCk h g Zc) {m : Type} [Fintype m] [DecidableEq m]
    (xv : m → ℕ) (hxM : ∀ x, xv x ≤ M) (qi : Fin k)
    (hqi : R.orderEmbOfFin hRk qi = ((r * M + v : ℕ) : ℤ)) (x : m) :
    (posP r s Cl hCk xv h * (jtMat (Hl h) R Cl hRk hCk)⁻¹) x qi =
      if xv x = M then ∑ j ∈ range v, Zc j * Hl h ((s : ℤ) - j) else 0 := by
  classical
  have hr' : (0 : ℤ) < r := by exact_mod_cast H.hr
  unfold posP
  rw [Matrix.mul_apply]
  simp only [H.inv_col qi hqi, Matrix.of_apply]
  rw [sum_orderEmb Cl hCk (fun e => Hl h ((r : ℤ) * xv x + s - e) * posZs r M v Zc e),
    sum_posZs H.hCl H.hr H.hv H.hZ (fun κ => Hl h ((r : ℤ) * xv x + s - κ))]
  by_cases hx : xv x = M
  · rw [if_pos hx]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    rw [hx]; ring
  · rw [if_neg hx]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjv := Finset.mem_range.1 hj
    have hx1 : xv x + 1 ≤ M := by have := hxM x; omega
    have : (r : ℤ) * ((xv x : ℤ) + 1) ≤ (r : ℤ) * M := by
      apply mul_le_mul_of_nonneg_left (by exact_mod_cast hx1) hr'.le
    rw [Hl_neg h (by have := H.hst; have := H.hv; nlinarith), mul_zero]

/-- **The adjugate sandwich of a positive finer at its two native flags.** -/
theorem pos_adj_sandwich {k : ℕ} {r M v s t : ℕ} {τ : ℤ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g q : ℕ → ℕ → F} {Zc : ℕ → F}
    (H : PosNat r M v s t B0 C0 R Cl hRk hCk h g Zc) (hsv : s < v) (hτ : τ < v)
    (hB1 : ∀ b ∈ B0, 0 < b) {m : Type} [Fintype m] [DecidableEq m] (xv yv : m → ℕ)
    (hxM : ∀ x, xv x ≤ M) (hyM : ∀ y, yv y ≤ M) {Ln : ℕ} (hK1 : r * M + v + 1 ≤ Ln)
    (hK2 : 2 * M + 2 ≤ Ln) {Ntop : ℕ} (hN1 : r * M + v ≤ Ntop) (hN2 : 2 * (M : ℤ) * r + τ ≤ Ntop)
    (hchart : ∀ N : ℕ, N ≤ Ntop → posZ r t C0 h g Ln (N : ℤ) = qSz r B0 q (N : ℤ))
    (Q : ℤ) (hQ : Q = (M : ℤ) * r + τ - v) (qi pi : Fin k) (hqi : R.orderEmbOfFin hRk qi = ((r * M + v : ℕ) : ℤ))
    (hpi : Cl.orderEmbOfFin hCk pi = 0) (x0 y0 : m) (hx0 : xv x0 = M) (hy0 : yv y0 = 0)
    (hx0u : ∀ x, xv x = M → x = x0) (hy0u : ∀ y, yv y = 0 → y = y0) :
    ∑ a, ∑ b, adjugate (fromBlocks (jtMat (Hl h) R Cl hRk hCk) (posQ0 r t R hRk yv h)
        (posP r s Cl hCk xv h) (posHh r s t xv yv h)) (Sum.inl pi) a *
      posK r s t R Cl hRk hCk xv yv h Q a b *
      adjugate (fromBlocks (jtMat (Hl h) R Cl hRk hCk) (posQ0 r t R hRk yv h)
        (posP r s Cl hCk xv h) (posHh r s t xv yv h)) b (Sum.inl qi) =
      ((jtMat (Hl h) R Cl hRk hCk).det * (schurZ (jtMat (Hl h) R Cl hRk hCk) (posQ0 r t R hRk yv h)
        (posP r s Cl hCk xv h) (posHh r s t xv yv h)).det) ^ 2 * posS0 r M v Zc h Q R Cl -
      (jtMat (Hl h) R Cl hRk hCk).det ^ 2 * (schurZ (jtMat (Hl h) R Cl hRk hCk)
        (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h) (posHh r s t xv yv h)).det *
        (∑ j ∈ range v, Zc j * Hl h ((s : ℤ) - j)) *
        (∑ y, capCV r v t C0 h g Ln Zc τ (M - yv y) * adjugate (schurZ (jtMat (Hl h) R Cl hRk hCk)
            (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h) (posHh r s t xv yv h)) y x0 +
          ∑ x, adjugate (schurZ (jtMat (Hl h) R Cl hRk hCk) (posQ0 r t R hRk yv h)
            (posP r s Cl hCk xv h) (posHh r s t xv yv h)) y0 x * capCV r v t C0 h g Ln Zc τ (xv x)) +
      (jtMat (Hl h) R Cl hRk hCk).det ^ 2 * (∑ j ∈ range v, Zc j * Hl h ((s : ℤ) - j)) ^ 2 *
        ∑ x, ∑ y, adjugate (schurZ (jtMat (Hl h) R Cl hRk hCk) (posQ0 r t R hRk yv h)
          (posP r s Cl hCk xv h) (posHh r s t xv yv h)) y0 x *
          kerCP r v t τ B0 C0 q g (xv x) (M - yv y) *
          adjugate (schurZ (jtMat (Hl h) R Cl hRk hCk) (posQ0 r t R hRk yv h)
            (posP r s Cl hCk xv h) (posHh r s t xv yv h)) y x0 := by
  classical
  set N := jtMat (Hl h) R Cl hRk hCk with hNdef
  set w := ∑ j ∈ range v, Zc j * Hl h ((s : ℤ) - j) with hw
  have hfb : fromBlocks N (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h) (posHh r s t xv yv h) =
      fromBlocks N (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h) (posHh r s t xv yv h) := rfl
  have := adj_sandwich_flags N (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h)
    (posHh r s t xv yv h) H.hN (posK r s t R Cl hRk hCk xv yv h Q) pi qi
    (fun y => if yv y = 0 then w else 0) (fun x => if xv x = M then w else 0)
    (fun y => H.mu yv hsv pi hpi y) (fun x => H.nu xv hxM qi hqi x)
  rw [this]
  have hqi' := hqi
  have eS0 : (borderE N m * posK r s t R Cl hRk hCk xv yv h Q * borderE N m) (Sum.inl pi)
      (Sum.inl qi) = posS0 r M v Zc h Q R Cl := H.s0 xv yv Q qi pi hqi hpi
  have eCR : ∀ y, (borderE N m * posK r s t R Cl hRk hCk xv yv h Q * borderU N
      (posQ0 r t R hRk yv h)) (Sum.inl pi) y = capCV r v t C0 h g Ln Zc τ (M - yv y) := fun y =>
    pos_crossR H.hr H.hv H.hst H.hC H.hB H.hBC H.hCB H.hR H.hCl hRk hCk xv yv H.hrow H.hN Q hQ y
      (hyM y) (by omega) H.hZ H.hZN pi hpi
  have eCL : ∀ x, (borderV N (posP r s Cl hCk xv h) * posK r s t R Cl hRk hCk xv yv h Q *
      borderE N m) x (Sum.inl qi) = capCV r v t C0 h g Ln Zc τ (xv x) := fun x =>
    pos_crossL H.hr H.hv H.hst H.hC H.hB H.hBC H.hCB H.hR H.hCl hRk hCk xv yv H.hrow H.hN Q hQ x
      (hxM x) (by omega) H.hZ H.hZN qi hqi
  have eRK : ∀ x y, restoreKernel N (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h)
      (posK r s t R Cl hRk hCk xv yv h Q) x y = kerCP r v t τ B0 C0 q g (xv x) (M - yv y) :=
    fun x y => pos_restore_kerCP H.hr H.hv H.hst hτ H.hC (fun b hb => ⟨hB1 b hb, H.hB b hb⟩)
      H.hBC H.hCB H.hR H.hCl hRk hCk xv yv hK1 hK2 hN1 hN2 hchart H.hN Q hQ x y (hxM x) (hyM y)
  simp only [eS0, eCR, eCL, eRK]
  set A := adjugate (schurZ N (posQ0 r t R hRk yv h) (posP r s Cl hCk xv h)
    (posHh r s t xv yv h)) with hA
  have dx : ∀ f : m → F, ∑ x, f x * (if xv x = M then w else 0) = f x0 * w := by
    intro f
    rw [Finset.sum_eq_single x0]
    · rw [if_pos hx0]
    · intro x _ hx
      rw [if_neg (fun hh => hx (hx0u x hh)), mul_zero]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have dy : ∀ f : m → F, ∑ y, (if yv y = 0 then w else 0) * f y = w * f y0 := by
    intro f
    rw [Finset.sum_eq_single y0]
    · rw [if_pos hy0]
    · intro y _ hy
      rw [if_neg (fun hh => hy (hy0u y hh)), zero_mul]
    · intro hn; exact absurd (Finset.mem_univ _) hn
  have T1 : ∑ y, capCV r v t C0 h g Ln Zc τ (M - yv y) * ∑ x, A y x * (if xv x = M then w else 0) =
      w * ∑ y, capCV r v t C0 h g Ln Zc τ (M - yv y) * A y x0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [dx (fun x => A y x)]; ring
  have T2 : ∑ x, (∑ y, (if yv y = 0 then w else 0) * A y x) * capCV r v t C0 h g Ln Zc τ (xv x) =
      w * ∑ x, A y0 x * capCV r v t C0 h g Ln Zc τ (xv x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [dy (fun y => A y x)]; ring
  have T3 : ∑ y, ∑ x, ∑ y', ∑ x', (if yv y = 0 then w else 0) * A y x *
        kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x' * (if xv x' = M then w else 0) =
      w ^ 2 * ∑ x, ∑ y', A y0 x * kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x0 := by
    have e1 : ∀ y x y', ∑ x', (if yv y = 0 then w else 0) * A y x *
        kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x' * (if xv x' = M then w else 0) =
        (if yv y = 0 then w else 0) * A y x *
          kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x0 * w := by
      intro y x y'
      have := dx (fun x' => (if yv y = 0 then w else 0) * A y x *
        kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x')
      simpa using this
    simp only [e1]
    have e2 : ∀ y x y', (if yv y = 0 then w else 0) * A y x *
          kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x0 * w =
        (if yv y = 0 then w else 0) * (A y x *
          kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x0 * w) := by
      intro y x y'; ring
    simp only [e2]
    simp only [← Finset.mul_sum]
    rw [dy (fun y => ∑ x, ∑ y', A y x * kerCP r v t τ B0 C0 q g (xv x) (M - yv y') * A y' x0 * w)]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y' _ => ?_
    ring
  rw [T1, T2, T3]
  ring

end posSandwichMain

end SkewRibbonRecognition
