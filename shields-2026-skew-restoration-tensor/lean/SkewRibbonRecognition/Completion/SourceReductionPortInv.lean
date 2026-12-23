-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPortInv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPortInv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPortInv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionPortBlock

/-!
# `V₀ e_q` through an interior block

`shields-2026-skew-ribbon-recognition.tex` (proof of `rt:principal-star`, "The actual source blocks
and endpoint records"): for a port `x` of coarse position `X` and a sorted position `q` in the
marked block `2X` of the native list, the entry `(P N⁻¹)(x, q)` is `-ℓ_W` at the index of `q`
(`nat_P_inv_block`).  The border row `P(x, ·)` vanishes on every block above `2X`, and `N⁻¹(·, q)`
vanishes on every block below `2X`, so only the diagonal block `JT(B₊, C₊)⁻¹` of
`natN_inv_block` survives.  For `X = M` this is `nat_P_inv_col`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset

variable {K : Type*} [Field K]

theorem pot_top_port {r v : ℤ} (hv0 : 0 ≤ v) (hv : v < r) (X : ℕ) : pot r v (r * X + v) = 2 * X := by
  have hr : 0 < r := by omega
  have e1 : (r * X + v) / r = X := by
    rw [add_comm, Int.add_mul_ediv_left _ _ hr.ne', Int.ediv_eq_zero_of_lt hv0 hv]; simp
  have e2 : (r * X + v) % r = v := by
    rw [add_comm, Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt hv0 hv
  simp [pot, e1, e2]

section native

variable {n : Type*} [Fintype n] [DecidableEq n]
variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
include d

/-- **`V₀ e_q` through the marked block `2X`.**  For a port `x` with `xs x = X` and the position
`q = a_X + a` of the native list, `(P N⁻¹)(x, q) = -ℓ_W(a)`. -/
theorem nat_P_inv_block (h : ℤ → K) (hneg : ∀ n : ℤ, n < 0 → h n = 0) {X M : ℕ} (hXM : X ≤ M)
    {k : ℕ} (hI : (chainUnion (nativeBlock r Bp Bm) (2 * M + 1)).card = k)
    (hC : (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).card = k)
    (hB : jtDet h Bp Cp ≠ 0) (hC' : jtDet h Bm Cm ≠ 0) (xs : n → ℕ) (s : ℤ) (hs : s ≤ v)
    (a : Fin Bp.card) (q : Fin k)
    (hq : (q : ℕ) = (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a) (x : n)
    (hxX : xs x = X) :
    (natP h r Cp Cm M hC xs s * (natN h r Bp Bm Cp Cm M hI hC)⁻¹) x q =
      -onePortL h d.hcp s a := by
  have hle : (chainUnion (nativeBlock r Bp Bm) (2 * X)).card + Bp.card ≤ k := by
    rw [← card_chain_succ d X, ← hI]; exact card_chain_mono (by omega)
  have hqb : natBlock r v Bp Bm M hI q = 2 * X :=
    (natBlock_eq_iff d hXM hI q).2 ⟨by omega, by have := a.2; omega⟩
  let e : Fin Bp.card → Fin k := fun a' =>
    ⟨(chainUnion (nativeBlock r Bp Bm) (2 * X)).card + a', by have := a'.2; omega⟩
  have he : Function.Injective e := fun a1 a2 h12 => Fin.ext (by
    have := congrArg Fin.val h12; simp only [e] at this; omega)
  rw [Matrix.mul_apply]
  rw [← Fintype.sum_of_injective e he
    (fun a' : Fin Bp.card => h (s - Cp.orderEmbOfFin d.hcp.symm a') *
      (jtMat h Bp Cp rfl d.hcp.symm)⁻¹ a' a)
    (fun c => natP h r Cp Cm M hC xs s x c * (natN h r Bp Bm Cp Cm M hI hC)⁻¹ c q)]
  · unfold onePortL
    rw [neg_neg]
  · intro c hc
    have hcb : natBlock r v Bp Bm M hI c ≠ 2 * X := fun hb => by
      obtain ⟨h1, h2⟩ := (natBlock_eq_iff d hXM hI c).1 hb
      exact hc ⟨⟨(c : ℕ) - (chainUnion (nativeBlock r Bp Bm) (2 * X)).card, by omega⟩,
        Fin.ext (by simp only [e]; omega)⟩
    rcases lt_or_gt_of_ne hcb with hlt | hgt
    · rw [natN_inv_zero d h hneg M hI hC hB hC' c q (by omega), mul_zero]
    · have hp := natBlock_cast d M hI c
      have h3 := pot_orderEmb_eq d (r_pos d) (2 * M + 1) hI hC c
      have hgt' : ((2 * X + 1 : ℕ) : ℤ) ≤ natBlock r v Bp Bm M hI c := by exact_mod_cast hgt
      have hlt' : r * X + v <
          (chainUnion (nativeBlock r Cp Cm) (2 * M + 1)).orderEmbOfFin hC c := by
        by_contra hnot
        push Not at hnot
        have := pot_mono (r_pos d) (v := v) hnot
        rw [pot_top_port d.hv0 d.hv] at this
        push_cast at hgt'
        omega
      simp only [natP, Matrix.of_apply]
      rw [hneg _ (by rw [hxX]; linarith), zero_mul]
  · intro a'
    have hN := natN_inv_block d h hneg hXM hI hC hB hC' (e a') q a' a rfl hq
    have hE := native_emb_block_col d hXM hC (e a') (Fin.cast d.hcp a') rfl
    simp only [natP, Matrix.of_apply]
    rw [hN, hE, orderEmb_cast Cp d.hcp.symm a', hxX]
    congr 2
    ring

end native

end SkewRibbonRecognition
