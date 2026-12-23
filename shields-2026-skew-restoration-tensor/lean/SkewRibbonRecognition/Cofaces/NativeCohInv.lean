-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NativeCohInv.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NativeCohInv.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NativeCohInv.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Cofaces.CoherentTop
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# The coherent inverse entries of the native block

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:mixed-native`, `ph:zero-matrix`), over the coherent
letters `cohH`: an inverse entry of an interlaced Jacobi-Trudi matrix is nonzero, and the entry
`(JT(ρ, κ)^{-1})_{σ, β}` of the native block at the contact column `κ σ = s` is nonzero at every
native row `ρ β ≤ v`, the top mark row included.

* `jtG_cohH_inv_ne_zero_of_counts`, `native_minor_counts_top`, `native_coh_zero_order_ne_zero`.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

/-- **An inverse entry is nonzero when the deleted lists interlace.** -/
theorem jtG_cohH_inv_ne_zero_of_counts {m : ℕ} {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i) {R C : Finset ℤ}
    (hR : ∀ y, y ∈ R ↔ ∃ i, ξ i = y) (hC : ∀ y, y ∈ C ↔ ∃ j, ζ j = y) (p q : Fin (m + 1))
    (hcount : ∀ θ, ((C.erase (ζ p)).filter (fun x => θ ≤ x)).card ≤
      ((R.erase (ξ q)).filter (fun x => θ ≤ x)).card) :
    (jtG cohH ξ ζ)⁻¹ p q ≠ 0 := by
  have hdet := det_jtG_cohH_ne_zero hξ hζ hle
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero hdet) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
  have e : (jtG cohH ξ ζ).submatrix q.succAbove p.succAbove =
      jtG cohH (fun i => ξ (q.succAbove i)) (fun j => ζ (p.succAbove j)) := by
    ext i j; simp [jtG]
  rw [e]
  have hξ' : StrictAnti fun i => ξ (q.succAbove i) :=
    hξ.comp_strictMono (Fin.strictMono_succAbove q)
  have hζ' : StrictAnti fun j => ζ (p.succAbove j) :=
    hζ.comp_strictMono (Fin.strictMono_succAbove p)
  have hR' : ∀ y, y ∈ R.erase (ξ q) ↔ ∃ i, ξ (q.succAbove i) = y := by
    intro y
    rw [succAbove_range, Finset.mem_erase, hR]
    constructor
    · rintro ⟨hy, i, rfl⟩; exact ⟨i, fun h => hy (by rw [h]), rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨fun h => hi (hξ.injective h), i, rfl⟩
  have hC' : ∀ y, y ∈ C.erase (ζ p) ↔ ∃ j, ζ (p.succAbove j) = y := by
    intro y
    rw [succAbove_range, Finset.mem_erase, hC]
    constructor
    · rintro ⟨hy, j, rfl⟩; exact ⟨j, fun h => hy (by rw [h]), rfl⟩
    · rintro ⟨j, hj, rfl⟩; exact ⟨fun h => hj (hζ.injective h), j, rfl⟩
  have hRc := card_of_range hξ'.injective hR'
  have hCc := card_of_range hζ'.injective hC'
  have eR : decEnum _ hRc = fun i => ξ (q.succAbove i) :=
    strictAnti_eq_of_range (decEnum_strictAnti _ hRc) hξ'
      (fun y => ⟨fun hy => exists_decEnum _ hRc hy, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ hRc i⟩) hR'
  have eC : decEnum _ hCc = fun j => ζ (p.succAbove j) :=
    strictAnti_eq_of_range (decEnum_strictAnti _ hCc) hζ'
      (fun y => ⟨fun hy => exists_decEnum _ hCc hy, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ hCc i⟩) hC'
  refine det_jtG_cohH_ne_zero hξ' hζ' fun i => ?_
  have := decEnum_le_of_count hRc hCc hcount i
  rw [eR, eC] at this
  exact this

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- The counts of the native lists with a row `b ≤ v` and the column `s` deleted. -/
theorem native_minor_counts_top {b : ℤ} (hb : b ∈ nativeRows μ) (hbv : b ≤ μ.width) (θ : ℤ) :
    (((nativeCols μ t).erase s).filter (fun x => θ ≤ x)).card ≤
      (((nativeRows μ).erase b).filter (fun x => θ ≤ x)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, hpos2⟩ := native_heights hl hc hph
  obtain ⟨hYs, hYt, -, -⟩ := mixed_slots hl hc hph
  obtain ⟨-, hcount⟩ := native_counts hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hsC : s ∈ nativeCols μ t := by
    unfold nativeCols
    rw [Finset.mem_erase, Finset.mem_filter, mem_betaY_iff_Yw hJ]
    exact ⟨by omega, ⟨by omega, by omega, hYs⟩, by omega⟩
  have htY : t ∈ (betaY μ.E).filter (· < μ.period) := by
    rw [Finset.mem_filter, mem_betaY_iff_Yw hJ]; exact ⟨⟨ht0, by omega, hYt⟩, by omega⟩
  have hb1 : 1 ≤ b := by
    unfold nativeRows at hb; rw [Finset.mem_filter, mem_betaX_iff_Xw hJ] at hb; exact hb.1.1
  have er : ∀ (S : Finset ℤ) (y : ℤ), y ∈ S →
      (((S.erase y).filter (fun x => θ ≤ x)).card : ℤ) =
        (S.filter (fun x => θ ≤ x)).card - if θ ≤ y then 1 else 0 :=
    fun S y hy => card_filter_erase S hy θ
  have e1 := er _ s hsC
  have e2 := er _ b hb
  have h0 := hcount θ
  by_cases hθb : b < θ
  · rw [ite_eq_right (by omega)] at e2
    split_ifs at e1 <;> omega
  by_cases hθ0 : θ ≤ 0
  · have hc := (native_counts hl hc hph).1
    have f1 : (nativeCols μ t).filter (fun x => θ ≤ x) = nativeCols μ t :=
      Finset.filter_true_of_mem fun x hx => by
        unfold nativeCols at hx
        have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).1
        rw [mem_betaY_iff_Yw hJ] at this; omega
    have f2 : (nativeRows μ).filter (fun x => θ ≤ x) = nativeRows μ :=
      Finset.filter_true_of_mem fun x hx => by
        unfold nativeRows at hx
        have := (Finset.mem_filter.mp hx).1
        rw [mem_betaX_iff_Xw hJ] at this; omega
    rw [f1] at e1; rw [f2] at e2
    rw [ite_eq_left (by omega)] at e1 e2
    omega
  -- `1 ≤ θ ≤ b < v`
  have hk := tail_count hJ (r := μ.period) (θ := θ) (by omega) (by omega) (by omega)
  rw [hr] at hk
  have hcY : (((nativeCols μ t).filter (fun x => θ ≤ x)).card : ℤ) =
      (((betaY μ.E).filter (· < μ.period)).filter (fun x => θ ≤ x)).card -
        if θ ≤ t then 1 else 0 := by
    unfold nativeCols
    exact er _ t htY
  change (((nativeRows μ).filter (fun x => θ ≤ x)).card : ℤ) - _ = _ at hk
  rw [ite_eq_left (by omega)] at e2
  by_cases hθs : θ ≤ s
  · rw [ite_eq_left hθs] at e1
    have := hpos (θ - 1) (by omega) (by omega)
    split_ifs at hcY <;> omega
  · rw [ite_eq_right hθs] at e1
    have := hpos2 (θ - 1) (by omega) (by omega)
    rw [ite_eq_right (by omega)] at hcY
    omega

/-- **`[u^0] ℓ` is nonzero at every native row at most `v`.**  For any listings `ρ`, `κ` of the
native rows and columns, with `κ σ = s` and `ρ β < v`, `(JT(ρ, κ)^{-1})_{σ, β} ≠ 0`. -/
theorem native_coh_zero_order_ne_zero {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y) {σ β : Fin k} (hσ : κ σ = s)
    (hβ : ρ β ≤ μ.width) : (jtG cohH ρ κ)⁻¹ σ β ≠ 0 := by
  obtain ⟨k', ξ, ζ, hξ, hζ, hle, hR, hC, -, -⟩ := native_lists hl hc hph
  have hk : k' = k := (card_of_range hξ.injective hR).symm.trans (card_of_range hρi hρ)
  subst hk
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by rw [← hρ, hR]
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by rw [← hκ, hC]
  have h0 : jtG cohH ρ κ = (jtG cohH ξ ζ).submatrix e f := by
    ext i j; simp [jtG, he, hf]
  rw [h0, inv_submatrix_equiv, submatrix_apply]
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by have := σ.isLt; omega⟩
  refine jtG_cohH_inv_ne_zero_of_counts hξ hζ hle hR hC _ _ fun θ => ?_
  rw [hf, he, hσ]
  exact native_minor_counts_top hl hc hph ((hρ _).mpr ⟨β, rfl⟩) hβ θ

end Actual

end SkewRibbonRecognition
