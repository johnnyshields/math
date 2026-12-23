-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/PosScale.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/PosScale.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/PosScale.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.PosSandwichMain

/-!
# Normalizing the cap column

Formalizes `shields-2026-skew-ribbon-recognition.tex`, `rt:self-inner`, "The positive finer,
intermediate width": a cap column `Z` supported on `C₀` with `[H Z]_s = 1` that solves the native
system `N z = θ e_q` has `θ ≠ 0` (the native block is invertible), and `Z / θ` solves `N z = e_q`
(`posNat_scaled`), which is the form `PosNat` consumes.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Finset Matrix

section posScale

variable {F : Type} [Field F] [Algebra ℚ F]

theorem posZs_div {r M v : ℕ} (Zp : ℕ → F) (θ : F) (κ : ℤ) :
    posZs r M v (fun k => Zp k / θ) κ = posZs r M v Zp κ / θ := by
  unfold posZs
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem posNat_scaled {k : ℕ} {r M v s t : ℕ} {B0 C0 : Finset ℕ} {R Cl : Finset ℤ}
    {hRk : R.card = k} {hCk : Cl.card = k} {h : ℕ → F} {g : ℕ → ℕ → F}
    (hr : 0 < r) (hv : v < r) (hst : s + t = v) (hC : ∀ c ∈ C0, c < r) (hB : ∀ b ∈ B0, b < r)
    (hBC : ∀ b ∈ B0, ∃ c ∈ C0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hCB : ∀ c ∈ C0, ∃ b ∈ B0, (r : ℤ) ∣ (b : ℤ) + c - v)
    (hR : ∀ e, e ∈ R ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ B0)
    (hCl : ∀ e, e ∈ Cl ↔ 0 ≤ e ∧ e ≤ ((r * M + v : ℕ) : ℤ) ∧ (e % r).toNat ∈ C0)
    (hrow : ∀ n : ℤ, 0 ≤ n → n ≤ ((r * M + v : ℕ) : ℤ) → (n % r).toNat ∈ B0 →
      posZ r t C0 h g (r * M + v + 1) n = 0)
    (hN : IsUnit (jtMat (Hl h) R Cl hRk hCk).det) (Zp : ℕ → F) (θ : F)
    (hZ : ∀ j ∈ range v, Zp j ≠ 0 → j ∈ C0)
    (hZN : ∀ ρ ∈ R, ∑ κ ∈ Cl, Hl h (ρ - κ) * posZs r M v Zp κ =
      θ * (if ρ = ((r * M + v : ℕ) : ℤ) then 1 else 0))
    (hZs : ∑ j ∈ range v, Zp j * Hl h ((s : ℤ) - j) = 1) (qi : Fin k)
    (hqi : R.orderEmbOfFin hRk qi = ((r * M + v : ℕ) : ℤ)) :
    θ ≠ 0 ∧ PosNat r M v s t B0 C0 R Cl hRk hCk h g (fun j => Zp j / θ) := by
  classical
  have hθ : θ ≠ 0 := by
    intro hθ0
    have hz : (jtMat (Hl h) R Cl hRk hCk) *ᵥ (fun b => posZs r M v Zp (Cl.orderEmbOfFin hCk b)) =
        0 := by
      funext a
      simp only [Matrix.mulVec, dotProduct, jtMat, Matrix.of_apply, Pi.zero_apply]
      rw [sum_orderEmb Cl hCk (fun e => Hl h (R.orderEmbOfFin hRk a - e) * posZs r M v Zp e)]
      rw [hZN _ (Finset.orderEmbOfFin_mem R hRk a), hθ0, zero_mul]
    have hz0 : (fun b => posZs r M v Zp (Cl.orderEmbOfFin hCk b)) = 0 := by
      have := congrArg (fun u => (jtMat (Hl h) R Cl hRk hCk)⁻¹ *ᵥ u) hz
      simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hN] using this
    have hall : ∀ j ∈ range v, Zp j = 0 := by
      intro j hj
      by_contra hne
      have hjC := hZ j hj hne
      have hjv := Finset.mem_range.1 hj
      have hr' : (0 : ℤ) < r := by exact_mod_cast hr
      have hmem : (M : ℤ) * r + j ∈ Cl := by
        rw [hCl]
        refine ⟨by positivity, by push_cast; nlinarith, ?_⟩
        have := toNat_emod_eq (r := r) (a := (M : ℤ) * r + j) (c := j) (hC j hjC) (M : ℤ)
          (by ring)
        rw [this]; exact hjC
      obtain ⟨b, hb⟩ : ∃ b : Fin k, Cl.orderEmbOfFin hCk b = (M : ℤ) * r + j := by
        have : (M : ℤ) * r + j ∈ Set.range (Cl.orderEmbOfFin hCk) := by
          rw [Finset.range_orderEmbOfFin]; exact hmem
        exact this
      have := congrFun hz0 b
      simp only [Pi.zero_apply] at this
      rw [hb] at this
      unfold posZs at this
      rw [Finset.sum_eq_single j] at this
      · rw [if_pos rfl] at this; exact hne this
      · intro j' hj' hne'
        rw [if_neg]
        intro hh
        apply hne'
        have := Finset.mem_range.1 hj'
        exact_mod_cast (by linarith : (j' : ℤ) = j)
      · intro hn; exact absurd hj hn
    have : ∑ j ∈ range v, Zp j * Hl h ((s : ℤ) - j) = 0 :=
      Finset.sum_eq_zero fun j hj => by rw [hall j hj, zero_mul]
    rw [this] at hZs
    exact zero_ne_one hZs
  refine ⟨hθ, ?_⟩
  exact
    { hr := hr
      hv := hv
      hst := hst
      hC := hC
      hB := hB
      hBC := hBC
      hCB := hCB
      hR := hR
      hCl := hCl
      hrow := hrow
      hN := hN
      hZ := fun j hj hne => hZ j hj (fun h0 => hne (by rw [h0, zero_div]))
      hZN := fun ρ hρ => by
        have := hZN ρ hρ
        have e : ∀ κ, Hl h (ρ - κ) * posZs r M v (fun j => Zp j / θ) κ =
            Hl h (ρ - κ) * posZs r M v Zp κ / θ := fun κ => by rw [posZs_div]; ring
        simp only [e, ← Finset.sum_div]
        rw [this]
        field_simp }

end posScale

end SkewRibbonRecognition
