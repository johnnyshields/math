-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffCore.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffCore.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Completion/SourceReductionPivotCoeffCore.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Completion.SourceReductionStarMark
import SkewRibbonRecognition.Completion.SourceReductionEndRecords

/-!
# The row-`k` source: derivative of the bordered determinant

Formalizes the first half of the coefficient computation of `shields-2026-skew-ribbon-recognition.tex`
(proof of `rt:principal-star`, "Moving pivots and their weighted budget"): the row-`k` source is the
native matrix `N_k = JT(I_k, C_k)` bordered by the row `r k + s` and the column `t`
(`rowMat`).  Its determinant is the sorted determinant `G_k` of the inserted lists up to the
insertion sign `(-1)^{α_s + k n₀ + α_t}` (`rowk_det`), and the letter `h_n` of largest index
occupies exactly one entry of a matrix of labels (`labelMat_map_dh`).

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix Finset SkewGluing SkewRibbonRecognition.Comparison

/-! ### A matrix of labels with one maximal entry -/

section labels

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- If the row labels are at most `n`, the column labels are nonnegative, and exactly one entry has
label `n`, the derivation `∂_{h_n}` moves exactly that entry at unit speed. -/
theorem labelMat_map_dh (lr : ι → ℤ) (lc : κ → ℤ) (hr : Function.Injective lr)
    (hc : Function.Injective lc) (n : ℕ+) (hrow : ∀ a, lr a ≤ n) (hcol : ∀ b, 0 ≤ lc b)
    (p : ι) (q : κ) (hp : lr p = n) (hq : lc q = 0) :
    (Matrix.of fun a b => hh (lr a - lc b)).map (dh n) = Matrix.single p q 1 := by
  ext a b
  rw [Matrix.map_apply, Matrix.of_apply, dh_hh, Matrix.single_apply]
  by_cases h : lr a - lc b = n
  · have h1 := hrow a
    have h2 := hcol b
    have ha : lr a = n := by omega
    have hb : lc b = 0 := by omega
    rw [if_pos h, if_pos ⟨hr (hp.trans ha.symm), hc (hq.trans hb.symm)⟩]
  · rw [if_neg h, if_neg]
    rintro ⟨rfl, rfl⟩
    exact h (by rw [hp, hq]; ring)

end labels

/-- The bordered matrix as a matrix of labels, port last. -/
theorem jtBorder_eq_of {R : Type*} [CommRing R] (h : ℤ → R) {k : ℕ} (I C : Finset ℤ)
    (hI : I.card = k) (hC : C.card = k) (ρ γ : ℤ) :
    jtBorder h I C hI hC ρ γ =
      Matrix.of fun a b => h (Sum.elim (I.orderEmbOfFin hI) (fun _ => ρ) a -
        Sum.elim (C.orderEmbOfFin hC) (fun _ => γ) b) := by
  ext a b
  rcases a with a | a <;> rcases b with b | b <;> simp [jtBorder]

/-! ### The row-`k` source -/

section rowk

variable {r v : ℤ} {Bp Bm Cp Cm : Finset ℤ} (d : NativeData r v Bp Bm Cp Cm)
  {s t : ℤ} (hs0 : 0 ≤ s) (hs : s ≤ v) (hsp : s ∉ Bp) (ht0 : 0 ≤ t) (ht : t ≤ v) (htp : t ∉ Cp)

/-- The native row list at coarse span `M`. -/
abbrev rowI (r : ℤ) (Bp Bm : Finset ℤ) (M : ℕ) : Finset ℤ :=
  chainUnion (nativeBlock r Bp Bm) (2 * M + 1)

/-- The bordered matrix of the row-`k` source over `Λ`: the native lists at span `k`, the inserted
row `r k + s` and the inserted column `t`, port last. -/
noncomputable def rowMat (d : NativeData r v Bp Bm Cp Cm) (s t : ℤ) (k : ℕ) :
    Matrix (Fin (rowI r Bp Bm k).card ⊕ Unit) (Fin (rowI r Bp Bm k).card ⊕ Unit) Lambda :=
  jtBorder hh (rowI r Bp Bm k) (rowI r Cp Cm k) rfl (chain_card_eq d _).symm (r * k + s) t

include d hs0 hs hsp ht0 ht htp

theorem rowk_notmem (k : ℕ) :
    r * (k : ℤ) + s ∉ rowI r Bp Bm k ∧ t ∉ rowI r Cp Cm k := by
  constructor
  · intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    exact rho_notmem_block d.hv d.hv0 d.hp d.hm hs0 hs hsp k a ha
  · intro hmem
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hmem
    have := rho_notmem_block d.hv d.hv0 d.hp' d.hm' ht0 ht htp 0 a
    simp only [Nat.cast_zero, mul_zero, zero_add] at this
    exact this ha

theorem rowk_card (k : ℕ) :
    (insert (r * (k : ℤ) + s) (rowI r Bp Bm k)).card = (rowI r Bp Bm k).card + 1 ∧
      (insert t (rowI r Cp Cm k)).card = (rowI r Bp Bm k).card + 1 := by
  obtain ⟨h1, h2⟩ := rowk_notmem d hs0 hs hsp ht0 ht htp k
  refine ⟨Finset.card_insert_of_notMem h1, ?_⟩
  rw [Finset.card_insert_of_notMem h2, chain_card_eq d]

/-- The sorted determinant of the row-`k` source is `G_k`, up to the insertion sign. -/
theorem rowk_det (k : ℕ) :
    (rowMat d s t k).det =
      (-1) ^ ((Bp.filter (· < s)).card + k * (Bp.card + Bm.card) + (Cp.filter (· < t)).card) *
        insG hh r Bp Bm Cp Cm s t k := by
  obtain ⟨hcs, hct⟩ := rowk_card d hs0 hs hsp ht0 ht htp k
  obtain ⟨p, q, hp1, hq1, -, -, hdet⟩ := det_jtBorder hh (I := rowI r Bp Bm k)
    (C := rowI r Cp Cm k) rfl (chain_card_eq d _).symm hcs hct
  have hp := pos_eq_card_lt rfl hcs p hp1
  have hq := pos_eq_card_lt (chain_card_eq d _).symm hct q hq1
  have e1 := card_filter_lt_native d.hv d.hv0 d.hp d.hm hs0 hs (x := k) (M := k) le_rfl
  have e2 := card_filter_lt_native d.hv d.hv0 d.hp' d.hm' ht0 ht (x := 0) (M := k) (Nat.zero_le _)
  simp only [Nat.cast_zero, mul_zero, zero_add, zero_mul, add_zero] at e2
  unfold rowMat
  rw [hdet, hp, hq, e1]
  have e3 : ((rowI r Cp Cm k).filter (· < t)).card = (Cp.filter (· < t)).card := e2
  rw [e3, pow_add, ← jtDet_eq hh (k := (rowI r Bp Bm k).card + 1) hcs hct]
  unfold insG insDet
  simp only [Nat.cast_zero, mul_zero, zero_add]

end rowk

end SkewRibbonRecognition
