-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/ToepLamRow.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/ToepLamRow.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/ToepLamRow.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.BaseSupport
import SkewRibbonRecognition.Cofaces.CoherentTop
import SkewRibbonRecognition.Cofaces.LandingLeftRow5
import SkewRibbonRecognition.Cofaces.LeftRowAlg
import SkewRibbonRecognition.Cofaces.MixedF1Eval
import SkewRibbonRecognition.Cofaces.NativeCohInv
import SkewRibbonRecognition.Cofaces.NativeResponse
import SkewRibbonRecognition.Cofaces.NativeStructure
import SkewRibbonRecognition.Cofaces.ToepAlphabet
import SkewRibbonRecognition.Cofaces.TwoCopyMatrix

/-!
# The mixed response value as the row read at the column, over `Frac Λ`

The port of `NativeCohInv`, `LandingLeftRow1`-`3` and `MixedValueRow` from the coherent letters
`hΛ` to the generic letters `hΛ` of `Frac Λ`: for any alphabet `h` that agrees with `hΛ` up to
`N_J`, the value of the mixed first response at a denominator coordinate is minus the row `λ` read
at the column.

Sorry-free.
-/

namespace SkewRibbonRecognition.LamPort

open Matrix SkewGluing Comparison

/-- The Jacobi-Trudi determinant of the generic letters of `Frac Λ` is nonzero. -/
theorem det_jtG_hΛ_ne_zero {k : ℕ} {ξ ζ : Fin k → ℤ} (hξ : StrictAnti ξ) (hζ : StrictAnti ζ)
    (hle : ∀ i, ζ i ≤ ξ i) : (jtG hΛ ξ ζ).det ≠ 0 := by
  have : jtG hΛ ξ ζ = jtF ξ ζ := jtK_hΛ_eq_jtF ξ ζ
  rw [this]; exact det_jtF_ne_zero hξ hζ hle

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

/-- **An inverse entry is nonzero when the deleted lists interlace.** -/
theorem jtG_hΛ_inv_ne_zero_of_counts {m : ℕ} {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i) {R C : Finset ℤ}
    (hR : ∀ y, y ∈ R ↔ ∃ i, ξ i = y) (hC : ∀ y, y ∈ C ↔ ∃ j, ζ j = y) (p q : Fin (m + 1))
    (hcount : ∀ θ, ((C.erase (ζ p)).filter (fun x => θ ≤ x)).card ≤
      ((R.erase (ξ q)).filter (fun x => θ ≤ x)).card) :
    (jtG hΛ ξ ζ)⁻¹ p q ≠ 0 := by
  have hdet := det_jtG_hΛ_ne_zero hξ hζ hle
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero hdet) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
  have e : (jtG hΛ ξ ζ).submatrix q.succAbove p.succAbove =
      jtG hΛ (fun i => ξ (q.succAbove i)) (fun j => ζ (p.succAbove j)) := by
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
  refine det_jtG_hΛ_ne_zero hξ' hζ' fun i => ?_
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
    (hβ : ρ β ≤ μ.width) : (jtG hΛ ρ κ)⁻¹ σ β ≠ 0 := by
  obtain ⟨k', ξ, ζ, hξ, hζ, hle, hR, hC, -, -⟩ := native_lists hl hc hph
  have hk : k' = k := (card_of_range hξ.injective hR).symm.trans (card_of_range hρi hρ)
  subst hk
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by rw [← hρ, hR]
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by rw [← hκ, hC]
  have h0 : jtG hΛ ρ κ = (jtG hΛ ξ ζ).submatrix e f := by
    ext i j; simp [jtG, he, hf]
  rw [h0, inv_submatrix_equiv, submatrix_apply]
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by have := σ.isLt; omega⟩
  refine jtG_hΛ_inv_ne_zero_of_counts hξ hζ hle hR hC _ _ fun θ => ?_
  rw [hf, he, hσ]
  exact native_minor_counts_top hl hc hph ((hρ _).mpr ⟨β, rfl⟩) hβ θ

end Actual

end SkewRibbonRecognition.LamPort

namespace SkewRibbonRecognition.LamPort

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y)
include hl hc hph hρi hκi hρ hκ

/-- **The native constant block is invertible over the coherent letters.** -/
theorem native_det_coh_ne_zero : (jtG hΛ ρ κ).det ≠ 0 := by
  obtain ⟨k', ξ, ζ, hξ, hζ, hle, hR, hC, -, -⟩ := native_lists hl hc hph
  have hk : k' = k := (card_of_range hξ.injective hR).symm.trans (card_of_range hρi hρ)
  subst hk
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by rw [← hρ, hR]
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by rw [← hκ, hC]
  set g : Equiv.Perm (Fin k') := f.trans e.symm with hg
  have h0 : jtG hΛ ρ κ = ((jtG hΛ ξ ζ).submatrix e e).submatrix id g := by
    ext i j; simp [jtG, he, hf, hg]
  have hdet := det_jtG_hΛ_ne_zero hξ hζ hle
  rw [h0, Matrix.det_permute', Matrix.det_submatrix_equiv_self e]
  refine mul_ne_zero ?_ hdet
  simp

/-- **The top mark row `v` is a native row.** -/
theorem native_top_row : ∃ β, ρ β = μ.width ∧ (μ.width : ℤ) ∈ nativeRows μ := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have hN : (span μ.E : ℤ) ∈ betaX μ.E :=
    (mem_betaX_iff_Xw hJ _).mpr ⟨by omega, le_rfl, Xw_span (by omega)⟩
  have := betaX_high hl hc hph hN (by omega)
  have hv : (μ.width : ℤ) ∈ nativeRows μ := by
    refine Finset.mem_filter.mpr ⟨?_, by omega⟩
    have := this.1
    rwa [show (span μ.E : ℤ) - μ.period = μ.width by omega] at this
  obtain ⟨β, hβ⟩ := (hρ _).mp hv
  exact ⟨β, hβ, hv⟩

/-- **The top entry of the contact row of `JT(ρ, κ)⁻¹` is nonzero.** -/
theorem native_eta_ne_zero {σ : Fin k} (hσ : κ σ = s) {β : Fin k} (hβ : ρ β = μ.width) :
    (jtG hΛ ρ κ)⁻¹ σ β ≠ 0 :=
  native_coh_zero_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ hσ (by omega)

end Actual

end SkewRibbonRecognition.LamPort

namespace SkewRibbonRecognition.LamPort

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

section Landing

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y)
  (h : ℤ → FractionRing Lambda) (hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = hΛ n) {σ : Fin k}
  (hσ : κ σ = s)
include hc hph hρi hκi hρ hκ hh hσ

theorem listing_bounds : (∀ i, 1 ≤ ρ i ∧ ρ i < L.μ.period) ∧ (∀ j, 0 ≤ κ j ∧ κ j < L.μ.period) := by
  have hl : L.μ.IsLegal := L.legal
  have hJ : IsConnectedSkew L.μ.E := hl.1.1
  refine ⟨fun i => ?_, fun j => ?_⟩
  · have := Finset.mem_filter.mp ((hρ (ρ i)).mpr ⟨i, rfl⟩)
    exact ⟨((mem_betaX_iff_Xw hJ _).mp this.1).1, this.2⟩
  · have := Finset.mem_filter.mp (Finset.mem_of_mem_erase ((hκ (κ j)).mpr ⟨j, rfl⟩))
    exact ⟨((mem_betaY_iff_Yw hJ _).mp this.1).1, this.2⟩

theorem jtG_h_eq : jtG h ρ κ = jtG hΛ ρ κ := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  ext i j
  simp only [jtG, of_apply]
  exact hh _ (by have := (hb1 i).2; have := (hb2 j).1; omega)

theorem jtG_h_det_ne_zero : (jtG h ρ κ).det ≠ 0 := by
  rw [jtG_h_eq hc hph ρ κ hρi hκi hρ hκ h hh hσ]
  exact native_det_coh_ne_zero L.legal hc hph ρ κ hρi hκi hρ hκ

/-- The contact row of the inverse constant block vanishes at every private row. -/
theorem jtG_h_inv_private_zero {β : Fin k} (hβ : (L.μ.width : ℤ) < ρ β) :
    (jtG h ρ κ)⁻¹ σ β = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hcard : Fintype.card {β // (L.μ.width : ℤ) < ρ β} =
      Fintype.card {j // (L.μ.width : ℤ) < κ j} := by
    rw [card_subtype_of_list hρi hρ, card_subtype_of_list hκi hκ]
    have e1 : (nativeRows L.μ).filter (fun y => (L.μ.width : ℤ) < y) = privX L.μ := by
      ext y
      simp only [nativeRows, privX, Finset.mem_filter]
      tauto
    have e2 : (nativeCols L.μ t).filter (fun y => (L.μ.width : ℤ) < y) = privY L.μ := by
      ext y
      simp only [nativeCols, privY, Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨-, h1, h2⟩, h3⟩; exact ⟨h1, h3, h2⟩
      · rintro ⟨h1, h3, h2⟩; exact ⟨⟨by omega, h1, h2⟩, h3⟩
    rw [e1, e2]
    exact priv_card_eq hc hph
  refine inv_entry_eq_zero_of_block _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)
    (fun β => (L.μ.width : ℤ) < ρ β) (fun j => (L.μ.width : ℤ) < κ j) hcard
    (fun β j hβ hj => ?_) (by rw [hσ]; omega) hβ
  have hneg : ∀ n : ℤ, n < 0 → h n = 0 := fun n hn => by
    obtain ⟨hr1, hspan⟩ := period_span hl
    rw [hh n (by omega)]; exact hΛ_of_neg hn
  simp only [jtG, of_apply]
  exact hneg _ (by omega)

end Landing

end SkewRibbonRecognition.LamPort

namespace SkewRibbonRecognition.LamPort

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

section Landing

variable {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ} (hph : L.μ.HasPhases s t)
  {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ) (hκi : Function.Injective κ)
  (hρ : ∀ y, y ∈ nativeRows L.μ ↔ ∃ i, ρ i = y) (hκ : ∀ y, y ∈ nativeCols L.μ t ↔ ∃ j, κ j = y)
  (h : ℤ → FractionRing Lambda) (hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = hΛ n) {σ : Fin k}
  (hσ : κ σ = s)
include hc hph hρi hκi hρ hκ hh hσ

/-- The high coefficient `[u⁰]ℓ_b` is the entry of the inverse constant block. -/
theorem leftRow_high (b : Fin k) :
    ellResp h L.μ.period.toNat ρ κ σ ((L.μ.period : ℤ) + ρ b) = (jtG h ρ κ)⁻¹ σ b := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have := ellResp_row_high h L.μ.period.toNat ρ κ σ hρi (fun i => by have := (hb1 i).1; omega)
    (fun i => by rw [hrz]; exact (hb1 i).2) b
  rw [hrz] at this
  rw [this, mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)]

/-- **The row `λ` is supported on `X_J`.** -/
theorem leftRow_eq_zero_of_not_mem {x : ℤ} (hx : x ∉ betaX L.μ.E) :
    ellResp h L.μ.period.toNat ρ κ σ x = 0 := by
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  by_cases h1 : ∃ i, ρ i = x
  · obtain ⟨i, rfl⟩ := h1
    exact absurd (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).1 hx
  by_cases h2 : ∃ i, ρ i = x - L.μ.period
  · obtain ⟨i, hi⟩ := h2
    have hx' : x = L.μ.period + ρ i := by omega
    subst hx'
    have := leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ i
    rw [this]
    by_cases hv : ρ i ≤ L.μ.width
    · exfalso
      refine hx ((betaX_high_iff L.legal hc hph (a := ρ i) (hb1 i).1 hv).mpr ?_)
      exact (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).1
    · exact jtG_h_inv_private_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ (by omega)
  · push Not at h1 h2
    exact ellResp_eq_zero h L.μ.period.toNat ρ κ σ (fun i => h1 i) (fun i => by
      rw [hrz]; exact h2 i)

/-- **The sum of `λ f` over `X_J`.** -/
theorem sum_betaX_leftRow (f : ℤ → FractionRing Lambda) :
    ∑ x ∈ betaX L.μ.E, ellResp h L.μ.period.toNat ρ κ σ x * f x =
      ∑ b, (PowerSeries.coeff 1 (mixedEll h L.μ.period.toNat ρ κ σ b) * f (ρ b) +
        PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat ρ κ σ b) * f (L.μ.period + ρ b)) := by
  classical
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph ρ κ hρi hκi hρ hκ h hh hσ
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  set T : Finset ℤ := Finset.univ.image ρ ∪ Finset.univ.image (fun b => L.μ.period + ρ b)
    with hT
  have hsub : betaX L.μ.E ⊆ T := by
    intro x hx
    rw [hT, Finset.mem_union]
    by_cases hxr : x < L.μ.period
    · left
      obtain ⟨i, hi⟩ := (hρ x).mp (Finset.mem_filter.mpr ⟨hx, hxr⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩
    · right
      obtain ⟨hx1, hx2⟩ := betaX_high L.legal hc hph hx (by omega)
      obtain ⟨i, hi⟩ := (hρ (x - L.μ.period)).mp
        (Finset.mem_filter.mpr ⟨hx1, by
          have := (mem_betaX_iff_Xw hl.1.1 _).mp hx; omega⟩)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, by omega⟩
  rw [Finset.sum_subset hsub (fun x _ hx => by
    rw [leftRow_eq_zero_of_not_mem hc hph ρ κ hρi hκi hρ hκ h hh hσ hx, zero_mul])]
  rw [hT, Finset.sum_union, Finset.sum_image (fun a _ b _ hab => hρi hab),
    Finset.sum_image (fun a _ b _ hab => hρi (by simpa using hab)), ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [ellResp_row h L.μ.period.toNat ρ κ σ hρi b, leftRow_high hc hph ρ κ hρi hκi hρ hκ h hh hσ b,
      mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph ρ κ hρi hκi hρ hκ h hh hσ)]
  · rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hx'
    have := (hb1 i).2; have := (hb1 j).1; omega

end Landing

end SkewRibbonRecognition.LamPort

namespace SkewRibbonRecognition.LamPort

open Matrix SkewGluing Comparison SkewCoframeRigidity SkewCoframeRigidity.Coframe
open SkewCoframeRigidity.FixedCap

theorem mixedTheta_coeff_one {K : Type*} [Field K] (h : ℤ → K) (r : ℕ) {k : ℕ}
    (ρ κ : Fin k → ℤ) (σ : Fin k) (d : ℤ) :
    PowerSeries.coeff 1 (mixedTheta h r ρ κ σ d) =
      ∑ b, (PowerSeries.coeff 1 (mixedEll h r ρ κ σ b) * h (ρ b - d) +
        PowerSeries.coeff 0 (mixedEll h r ρ κ σ b) * h ((r : ℤ) + ρ b - d)) := by
  unfold mixedTheta
  rw [map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ]
  simp [respSeries]
  ring_nf

/-- **The point alphabet is the coherent alphabet up to `N_J`.** -/
theorem pointAlphabet_eq_hΛ {L : LandingData} {s t : ℤ} (c : LandingCoords L → FractionRing Lambda)
    (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries (FractionRing Lambda)) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries (FractionRing Lambda))⁻¹) = hΛ n)
    (n : ℤ) (hn : n ≤ (span L.μ.E : ℤ)) : pointAlphabet c s.toNat t.toNat n = hΛ n := by
  unfold pointAlphabet
  by_cases h0 : n < 0
  · rw [if_pos h0, hΛ_of_neg h0]
  · rw [if_neg h0]
    have := hal n.toNat (by omega)
    rw [this, Int.toNat_of_nonneg (by omega)]

/-- **The canonical listings of a mixed landing.** -/
theorem landing_listing_facts {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) :
    Function.Injective (listOf (landingRows L) (landingRows L).card) ∧
      Function.Injective (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) ∧
      (∀ y, y ∈ nativeRows L.μ ↔
        ∃ i, listOf (landingRows L) (landingRows L).card i = y) ∧
      (∀ y, y ∈ nativeCols L.μ t ↔
        ∃ j, listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card j = y) := by
  have hcard : (landingColsMix L s.toNat t.toNat).card = (landingRows L).card := by
    rw [landingColsMix_eq hc hph, landingRows_eq L]
    exact (native_counts L.legal hc hph).1
  have lρ : listOf (landingRows L) (landingRows L).card =
      fun i => (landingRows L).orderEmbOfFin rfl i := by
    unfold listOf; rw [dite_eq_left rfl]
  have lκ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card =
      fun i => (landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard i := by
    unfold listOf; rw [dite_eq_left hcard]
  rw [lρ, lκ]
  refine ⟨(Finset.orderEmbOfFin _ _).injective, (Finset.orderEmbOfFin _ _).injective,
    fun y => ?_, fun y => ?_⟩
  · rw [← landingRows_eq L]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingRows L).orderEmbOfFin rfl) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i
  · rw [← landingColsMix_eq hc hph]
    constructor
    · intro hy
      have : y ∈ Set.range ((landingColsMix L s.toNat t.toNat).orderEmbOfFin hcard) := by
        rw [Finset.range_orderEmbOfFin]; exact hy
      exact this
    · rintro ⟨i, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ i

/-- **The value of the mixed response is minus the row read at the column.** -/
theorem mixedPointValue_eq_row {L : LandingData} (hc : L.μ.case = .d) {s t : ℤ}
    (hph : L.μ.HasPhases s t) (c : LandingCoords L → FractionRing Lambda)
    (hal : ∀ n : ℕ, (n : ℤ) ≤ span L.μ.E →
      PowerSeries.coeff n ((chartBaseP L c s.toNat : PowerSeries (FractionRing Lambda)) *
        (chartBaseG L c s.toNat t.toNat : PowerSeries (FractionRing Lambda))⁻¹) = hΛ n)
    {σ : Fin (landingRows L).card}
    (hσ : listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card σ = s)
    (g : OutsideG L.μ.E L.μ.width) (hd : 0 < (g.val : ℤ) - L.δ) :
    mixedPointValue c s.toNat t.toNat σ g =
      -∑ x ∈ betaX L.μ.E, ellResp (pointAlphabet c s.toNat t.toNat) L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ x *
          hΛ (x - ((g.val : ℤ) - L.δ)) := by
  obtain ⟨hρi, hκi, hρ, hκ⟩ := landing_listing_facts hc hph
  set h := pointAlphabet c s.toNat t.toNat with hhdef
  have hh : ∀ n : ℤ, n ≤ (span L.μ.E : ℤ) → h n = hΛ n := fun n hn =>
    pointAlphabet_eq_hΛ c hal n hn
  have hl : L.μ.IsLegal := L.legal
  obtain ⟨hr1, hspan⟩ := period_span hl
  have hrz : ((L.μ.period.toNat : ℕ) : ℤ) = L.μ.period := Int.toNat_of_nonneg (by omega)
  unfold mixedPointValue mixedFG
  rw [← hhdef, map_neg, mixedTheta_coeff_one]
  rw [sum_betaX_leftRow hc hph _ _ hρi hκi hρ hκ h hh hσ (fun x => hΛ (x - ((g.val : ℤ) - L.δ)))]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨hb1, hb2⟩ := listing_bounds hc hph _ _ hρi hκi hρ hκ h hh hσ
  set ρ' := listOf (landingRows L) (landingRows L).card with hρ'
  simp only [outsidePosG]
  rw [hh _ (by have := (hb1 b).2; omega), hrz]
  by_cases hv : ρ' b ≤ (L.μ.width : ℤ)
  · rw [hh _ (by omega)]
  · have hz : PowerSeries.coeff 0 (mixedEll h L.μ.period.toNat
        (listOf (landingRows L) (landingRows L).card)
        (listOf (landingColsMix L s.toNat t.toNat) (landingRows L).card) σ b) = 0 := by
      rw [mixedEll_coeff_zero _ _ _ _ _ _ (jtG_h_det_ne_zero hc hph _ _ hρi hκi hρ hκ h hh hσ)]
      exact jtG_h_inv_private_zero hc hph _ _ hρi hκi hρ hκ h hh hσ (by omega)
    rw [hz, zero_mul, zero_mul]

end SkewRibbonRecognition.LamPort
