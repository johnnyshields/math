-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPortInvQ.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPortInvQ.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPortInvQ.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPortInv

/-!
# `e_pᵀ U₀` through an interior block

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source blocks
and endpoint records"): for a port `y` of coarse position `Y` and a sorted position `p` in the
marked block `2Y` of the native list, the entry `(N⁻¹ Q₀)(p, y)` is `-u_W` at the index of `p`
(`nat_inv_Q0_block`).  The border column `Q₀(·, y)` vanishes on every block below `2Y` and `N⁻¹(p, ·)`
vanishes on every block above, so only the diagonal block of `natN_inv_block` survives.  For
`Y = 0` this is `nat_inv_Q0_row`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

theorem pot_base {r v : ℤ} (hv0 : 0 ≤ v) (hv : v < r) (X : ℕ) : pot r v (r * X) = 2 * X := by
  have hr : 0 < r := by omega
  have e1 : (r * X) / r = X := Int.mul_ediv_cancel_left _ hr.ne'
  have e2 : (r * X) % r = 0 := Int.mul_emod_right _ _
  simp [pot, e1, e2, hv0]

section native

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
include d

/-- **`e_pᵀ U₀` through the marked block `2Y`.**  For a port `y` with `ys y = Y` and the position
`p = a_Y + a` of the native list, `(N⁻¹ Q₀)(p, y) = -u_W(a)`. -/
theorem nat_inv_Q0_block (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {Y M : ℕ} (hYM : Y ≤ M)
    {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (ys : n → ℕ) (t : ℤ) (ht0 : 0 ≤ t)
    (a : Fin Bp.card) (p : Fin k)
    (hp : (p : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * Y)).card + a) (y : n)
    (hyY : ys y = Y) :
    ((natN h r Bp Bm Cp Cm M hI hC)⁻¹ * natQ0 h r Bp Bm M hI ys t) p y = -onePortU h d.hcp t a := by
  have hle : (chainUnion (nativeBlock r Bp Bm) (2 * Y)).card + Bp.card ≤ k := by
    rw [← card_chain_succ d Y, ← hI]; exact card_chain_mono (by omega)
  have hpb : natBlock r v Bp Bm M hI p = 2 * Y :=
    (natBlock_eq_iff d hYM hI p).2 ⟨by omega, by have := a.2; omega⟩
  let e : Fin Bp.card → Fin k := fun a' =>
    ⟨(chainUnion (nativeBlock r Bp Bm) (2 * Y)).card + a', by have := a'.2; omega⟩
  have he : Function.Injective e := fun a1 a2 h12 => Fin.ext (by
    have := congrArg Fin.val h12; simp only [e] at this; omega)
  rw [Matrix.mul_apply]
  rw [← Fintype.sum_of_injective e he
    (fun a' : Fin Bp.card => (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ a a' *
      h (Bp.orderEmbOfFin rfl a' - t))
    (fun c => (natN h r Bp Bm Cp Cm M hI hC)⁻¹ p c * natQ0 h r Bp Bm M hI ys t c y)]
  · unfold onePortU
    rw [neg_neg]
  · intro c hc
    have hcb : natBlock r v Bp Bm M hI c ≠ 2 * Y := fun hb => by
      obtain ⟨h1, h2⟩ := (natBlock_eq_iff d hYM hI c).1 hb
      exact hc ⟨⟨(c : ℕ) - (chainUnion (nativeBlock r Bp Bm) (2 * Y)).card, by omega⟩,
        Fin.ext (by simp only [e]; omega)⟩
    rcases lt_or_gt_of_ne hcb with hlt | hgt
    · have hp' := natBlock_cast d M hI c
      have hlt' : ((natBlock r v Bp Bm M hI c : ℕ) : ℤ) < 2 * Y := by exact_mod_cast hlt
      have hl : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).orderEmbOfFin hI c <
          r * (Y : ℤ) + t := by
        by_contra hnot
        push Not at hnot
        have := pot_mono (r_pos d) (v := v) (show r * (Y : ℤ) ≤ _ by linarith)
        rw [pot_base d.hv0 d.hv] at this
        omega
      simp only [natQ0, Matrix.of_apply]
      rw [hyY, hneg _ (by linarith), mul_zero]
    · rw [natN_inv_zero d h hneg M hI hC hB hC' p c (by omega), zero_mul]
  · intro a'
    have hN := natN_inv_block d h hneg hYM hI hC hB hC' p (e a') a a' hp rfl
    have hE := native_emb_block d hYM hI (e a') a' rfl
    simp only [natQ0, Matrix.of_apply]
    rw [hN, hE, hyY]
    congr 2
    ring

end native

end SkewRibbonRecognition
