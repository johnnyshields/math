-- TODO-COPIED: skew-area-induction/lean/SkewRibbonRecognition/Cofaces/NativeResponse.lean (closure of the rooted-key invariance theorem the paper consumes)
-- TODO-COPIED: skew-ribbon-recognition/lean/SkewRibbonRecognition/Cofaces/NativeResponse.lean
/-
Copyright (c) 2026 Johnny Shields. All rights reserved.
Released under the MIT license as described in the file LICENSE.txt.
Authors: Johnny Shields
-/
-- TODO-COPIED: skew-restoration-clock/lean/SkewRibbonRecognition/Cofaces/NativeResponse.lean (dependency closure of the cell admission)
import SkewRibbonRecognition.Cofaces.LowRowCofactor
import SkewGluing.FoldSupplied.MixedWords

/-!
# The one-period mixed response is nonzero at every actual row

Formalizes `shields-2026-skew-ribbon-recognition.tex`, section "Finite comparisons on actual
composition charts" (`sec:comparison`, `ph:mixed-native`, the row reader): the one-period
coefficient of the mixed row record `ℓ = e_s^T D(u)^{-1}` is nonzero at every actual row of
`J = μ.E` below `N_J`.  That is the hypothesis `hsupp` of `native_closures_of_row_reader`.

The native one-period block of a legal case-(d) mark is `D_0 = JT(B, C)` with rows
`B = X_J ∩ (0, r)` (`nativeRows`) and columns `C = (Y_J ∩ [0, r)) \ {t}` (`nativeCols`; the
contact `s` is already a column of `J`), and `D_1 = JT(r + B, C)`.  An actual row `x < N_J` is
either a native row, where the response is `[u^1] ℓ_x`, an entry of `-D_0^{-1} D_1 D_0^{-1}`, or
`x = r + b` with `b ∈ X_J`, `b < v`, where it is `[u^0] ℓ_b = (D_0^{-1})_{s, b}`.

* `tail_count`: `#(B ∩ [θ, r)) - #(Y_J ∩ [θ, r)) = h_J(θ - 1) - h_J(r - 1)` for `0 ≤ θ ≤ r`.
* `native_counts`, `native_minor_counts`: the threshold counts that make `(B, C)`, and
  `(B \ {b}, C \ {s})` for `b < v`, interlaced.  The first uses only `h_J ≥ 1` and the singleton
  diagonal `h_J(r - 1) = 1`; the second uses `h_J ≥ 2` on `[s, v)` as well.
* `jtF_inv_ne_zero_of_counts`: an inverse entry of an interlaced Jacobi–Trudi matrix is nonzero
  when the lists with that row and column deleted are interlaced, read by threshold counts.
* `native_first_order_ne_zero`, `native_zero_order_ne_zero`: the two kinds of entry are nonzero,
  for any listings of `B` and `C` (in particular the increasing ones of the chart).
* `native_response_ne_zero`: the combined response `nativeResp` satisfies `hsupp`.

All statements are over the fraction field of `Λ`.

**Differs from the paper's route.**  The paper reads the response as `η C_{N_J - x}`, a coframe
coordinate of `J`; at a low mark row with `t > 0` that identity fails.  Here the response is read as
a cofactor of the native block, and its nonvanishing comes from the interlacing of the deleted
lists.

Sorry-free.
-/

namespace SkewRibbonRecognition

open Matrix SkewGluing Comparison

/-! ### Inverse entries from threshold counts -/

/-- The finset of values of an injective list, with its cardinality. -/
theorem card_of_range {k : ℕ} {f : Fin k → ℤ} (hf : Function.Injective f) {S : Finset ℤ}
    (hS : ∀ y, y ∈ S ↔ ∃ i, f i = y) : S.card = k := by
  have : S = Finset.univ.image f := by ext y; rw [hS]; simp
  rw [this, Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]

/-- **An inverse entry is nonzero when the deleted lists interlace.** -/
theorem jtF_inv_ne_zero_of_counts {m : ℕ} {ξ ζ : Fin (m + 1) → ℤ} (hξ : StrictAnti ξ)
    (hζ : StrictAnti ζ) (hle : ∀ i, ζ i ≤ ξ i) {R C : Finset ℤ}
    (hR : ∀ y, y ∈ R ↔ ∃ i, ξ i = y) (hC : ∀ y, y ∈ C ↔ ∃ j, ζ j = y) (p q : Fin (m + 1))
    (hcount : ∀ θ, ((C.erase (ζ p)).filter (fun x => θ ≤ x)).card ≤
      ((R.erase (ξ q)).filter (fun x => θ ≤ x)).card) :
    (jtF ξ ζ)⁻¹ p q ≠ 0 := by
  have hdet := det_jtF_ne_zero hξ hζ hle
  rw [Matrix.inv_def, Matrix.smul_apply, adjugate_fin_succ_eq_det_submatrix, Ring.inverse_eq_inv',
    smul_eq_mul]
  refine mul_ne_zero (inv_ne_zero hdet) (mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_)
  have e : (jtF ξ ζ).submatrix q.succAbove p.succAbove =
      jtF (fun i => ξ (q.succAbove i)) (fun j => ζ (p.succAbove j)) := by
    ext i j; simp [jtF, SkewGluing.jtMatrix]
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
  refine det_jtF_ne_zero hξ' hζ' fun i => ?_
  have := decEnum_le_of_count hRc hCc hcount i
  rw [eR, eC] at this
  exact this

/-- Interlacing of two finsets listed decreasingly, from their threshold counts. -/
theorem decEnum_interlaced {k : ℕ} {R C : Finset ℤ} (hR : R.card = k) (hC : C.card = k)
    (hcount : ∀ θ, (C.filter (fun x => θ ≤ x)).card ≤ (R.filter (fun x => θ ≤ x)).card)
    (i : Fin k) :
    decEnum C hC i ≤ decEnum R hR i :=
  decEnum_le_of_count hR hC hcount i

/-- Deleting a member lowers each threshold count by at most one. -/
theorem card_filter_erase (S : Finset ℤ) {y : ℤ} (hy : y ∈ S) (θ : ℤ) :
    (((S.erase y).filter (fun x => θ ≤ x)).card : ℤ) =
      ((S.filter (fun x => θ ≤ x)).card : ℤ) - if θ ≤ y then 1 else 0 := by
  have e : (S.erase y).filter (fun x => θ ≤ x) = (S.filter (fun x => θ ≤ x)).erase y :=
    Finset.filter_erase _ _ _
  rw [e]
  by_cases h : θ ≤ y
  · have hm : y ∈ S.filter (fun x => θ ≤ x) := Finset.mem_filter.mpr ⟨hy, h⟩
    rw [Finset.card_erase_of_mem hm, ite_eq_left h]
    have := Finset.card_pos.mpr ⟨y, hm⟩
    omega
  · rw [Finset.erase_eq_of_notMem (fun hm => h (Finset.mem_filter.mp hm).2), ite_eq_right h]
    ring

/-! ### The native lists of a mixed mark -/

/-- The native rows `B = X_J ∩ (0, r)`. -/
noncomputable def nativeRows (μ : MarkedInner) : Finset ℤ :=
  (betaX μ.E).filter (· < μ.period)

/-- The native columns `C = (Y_J ∩ [0, r)) \ {t}`. -/
noncomputable def nativeCols (μ : MarkedInner) (t : ℤ) : Finset ℤ :=
  ((betaY μ.E).filter (· < μ.period)).erase t

/-- **Tail counts are heights.**  On a connected `J`, for `0 ≤ θ ≤ r ≤ N_J`,
`#(X_J ∩ [θ, r)) - #(Y_J ∩ [θ, r)) = h_J(θ - 1) - h_J(r - 1)`. -/
theorem tail_count {J : Diagram} (hJ : IsConnectedSkew J) {r θ : ℤ} (hθ0 : 0 ≤ θ) (hθr : θ ≤ r)
    (hrN : r ≤ span J) :
    ((((betaX J).filter (· < r)).filter (fun x => θ ≤ x)).card : ℤ) -
        (((betaY J).filter (· < r)).filter (fun x => θ ≤ x)).card =
      hwd J (θ - 1) - hwd J (r - 1) := by
  have hsplit : hwd J (r - 1) - hwd J (θ - 1) = ∑ i ∈ Finset.Icc θ (r - 1), (Yw J i - Xw J i) := by
    unfold hwd
    have e : Finset.Icc (0 : ℤ) (r - 1) = Finset.Icc 0 (θ - 1) ∪ Finset.Icc θ (r - 1) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    rw [e, Finset.sum_union (Finset.disjoint_left.mpr fun x h1 h2 => by
      simp only [Finset.mem_Icc] at h1 h2; omega)]
    ring
  rw [sum_word_card hJ hθ0 (by omega)] at hsplit
  have eX : ((betaX J).filter (· < r)).filter (fun x => θ ≤ x) =
      (Finset.Icc θ (r - 1)).filter (fun i => Xw J i = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_betaX_iff_Xw hJ]
    constructor
    · rintro ⟨⟨⟨-, -, h⟩, h1⟩, h2⟩; exact ⟨⟨h2, by omega⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩
      have hx1 : 1 ≤ x := by
        by_contra hx
        have : x = 0 := by omega
        rw [this, Xw_zero] at h; omega
      exact ⟨⟨⟨hx1, by omega, h⟩, by omega⟩, h1⟩
  have eY : ((betaY J).filter (· < r)).filter (fun x => θ ≤ x) =
      (Finset.Icc θ (r - 1)).filter (fun i => Yw J i = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, mem_betaY_iff_Yw hJ]
    constructor
    · rintro ⟨⟨⟨-, -, h⟩, h1⟩, h2⟩; exact ⟨⟨h2, by omega⟩, h⟩
    · rintro ⟨⟨h1, h2⟩, h⟩; exact ⟨⟨⟨by omega, by omega, h⟩, by omega⟩, h1⟩
  rw [eX, eY]
  linarith

/-! ### Reindexing -/

/-- Any listing of the native lists is a reindexing of the decreasing one. -/
theorem jtF_reindex {k : ℕ} (ξ ζ ρ κ : Fin k → ℤ) (e f : Fin k ≃ Fin k) (he : ∀ i, ξ (e i) = ρ i)
    (hf : ∀ j, ζ (f j) = κ j) (d : ℤ) :
    jtF (fun i => d + ρ i) κ = (jtF (fun i => d + ξ i) ζ).submatrix e f := by
  ext i j; simp [jtF, SkewGluing.jtMatrix, he, hf]

section Actual

variable {μ : MarkedInner} (hl : μ.IsLegal) (hc : μ.case = .d) {s t : ℤ} (hph : μ.HasPhases s t)
include hl hc hph

/-- The heights of `J` used by the counts: `h_J ≥ 1` below `N_J`, `h_J(r - 1) = 1`, and
`h_J ≥ 2` on `[s, v)`. -/
theorem native_heights :
    (∀ z : ℤ, 0 ≤ z → z < span μ.E → 1 ≤ hwd μ.E z) ∧ hwd μ.E (μ.period - 1) = 1 ∧
      ∀ z : ℤ, s ≤ z → z < μ.width → 2 ≤ hwd μ.E z := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  have hp : μ.IsPhases s t := by
    rcases hph with ⟨-, rfl, rfl⟩ | ⟨-, hp⟩
    · omega
    · exact hp
  have hW : μ.W.Nonempty := by
    rcases hph with ⟨-, rfl, rfl⟩ | ⟨hW, -⟩
    · omega
    · exact hW
  have h : μ.IsLegalNonempty := ⟨hl, hW⟩
  have MW := SkewGluing.FoldSupplied.IsLegalNonempty.mixWords h hc hp
  refine ⟨fun z h0 h1 => hwd_pos hJ h0 h1, (mixed_heights hl).2.1, fun z hz1 hz2 => ?_⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z by omega)
  have hm := MW.mpos n (by omega)
  rw [ite_eq_left (by omega)] at hm
  have hsp := period_span hl
  rw [SkewGluing.FoldSupplied.mixFold_ht_wordE h, MarkedInner.hi, MarkedInner.lo] at hm
  rw [hwd_eq_height hJ (by omega) (by omega), height]
  omega

/-- The counts of the native lists: equal sizes, and the interlacing of `(B, C)`. -/
theorem native_counts :
    (nativeCols μ t).card = (nativeRows μ).card ∧
      ∀ θ, ((nativeCols μ t).filter (fun x => θ ≤ x)).card ≤
        ((nativeRows μ).filter (fun x => θ ≤ x)).card := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  obtain ⟨hpos, hr, -⟩ := native_heights hl hc hph
  obtain ⟨-, hYt, -, -⟩ := mixed_slots hl hc hph
  have hnar := hl.2.2.1
  unfold MarkedInner.IsNarrow at hnar
  have htY : t ∈ (betaY μ.E).filter (· < μ.period) := by
    rw [Finset.mem_filter, mem_betaY_iff_Yw hJ]; exact ⟨⟨ht0, by omega, hYt⟩, by omega⟩
  have hcnt : ∀ θ, (((nativeCols μ t).filter (fun x => θ ≤ x)).card : ℤ) =
      (((betaY μ.E).filter (· < μ.period)).filter (fun x => θ ≤ x)).card -
        if θ ≤ t then 1 else 0 := by
    intro θ
    exact card_filter_erase _ htY θ
  -- the counts at `θ = 0`
  have h0 := tail_count hJ (r := μ.period) (θ := 0) le_rfl (by omega) (by omega)
  have hw0 : hwd μ.E (0 - 1) = 0 := by unfold hwd; simp
  rw [hw0, hr] at h0
  have hf0 : ∀ S : Finset ℤ, (∀ x ∈ S, 0 ≤ x) → S.filter (0 ≤ ·) = S := fun S hS =>
    Finset.filter_true_of_mem hS
  have hRpos : ∀ x ∈ (betaX μ.E).filter (· < μ.period), 0 ≤ x := fun x hx => by
    rw [Finset.mem_filter, mem_betaX_iff_Xw hJ] at hx; omega
  have hYpos : ∀ x ∈ (betaY μ.E).filter (· < μ.period), 0 ≤ x := fun x hx => by
    rw [Finset.mem_filter, mem_betaY_iff_Yw hJ] at hx; omega
  rw [hf0 _ hRpos, hf0 _ hYpos] at h0
  have hcard : (nativeCols μ t).card = (nativeRows μ).card := by
    unfold nativeCols nativeRows
    rw [Finset.card_erase_of_mem htY]
    omega
  refine ⟨hcard, fun θ => ?_⟩
  have := hcnt θ
  by_cases hθ0 : θ ≤ 0
  · have e1 : (nativeCols μ t).filter (fun x => θ ≤ x) = nativeCols μ t :=
      Finset.filter_true_of_mem fun x hx => by
        unfold nativeCols at hx; have := hYpos x (Finset.mem_of_mem_erase hx); omega
    have e2 : (nativeRows μ).filter (fun x => θ ≤ x) = nativeRows μ :=
      Finset.filter_true_of_mem fun x hx => by have := hRpos x hx; omega
    rw [e1, e2, hcard]
  by_cases hθr : μ.period < θ
  · have : (nativeCols μ t).filter (fun x => θ ≤ x) = ∅ := Finset.filter_false_of_mem fun x hx => by
      unfold nativeCols at hx
      have := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hx)).2; omega
    rw [this]; exact Nat.zero_le _
  have hk := tail_count hJ (r := μ.period) (θ := θ) (by omega) (by omega) (by omega)
  have hp := hpos (θ - 1) (by omega) (by omega)
  rw [hr] at hk
  change (((nativeRows μ).filter (fun x => θ ≤ x)).card : ℤ) - _ = _ at hk
  split_ifs at this <;> omega

/-- The counts of the native lists with a row `b < v` and the column `s` deleted. -/
theorem native_minor_counts {b : ℤ} (hb : b ∈ nativeRows μ) (hbv : b < μ.width) (θ : ℤ) :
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

/-- The two native lists, decreasing, as Jacobi–Trudi data. -/
theorem native_lists :
    ∃ (k : ℕ) (ξ ζ : Fin k → ℤ), StrictAnti ξ ∧ StrictAnti ζ ∧ (∀ i, ζ i ≤ ξ i) ∧
      (∀ y, y ∈ nativeRows μ ↔ ∃ i, ξ i = y) ∧ (∀ y, y ∈ nativeCols μ t ↔ ∃ j, ζ j = y) ∧
      (∀ i, ξ i < μ.period) ∧ (∀ j, 0 ≤ ζ j) := by
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨hcard, hcount⟩ := native_counts hl hc hph
  refine ⟨_, decEnum _ rfl, decEnum _ hcard, decEnum_strictAnti _ _, decEnum_strictAnti _ _,
    decEnum_interlaced rfl hcard hcount,
    fun y => ⟨fun hy => exists_decEnum _ rfl hy, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ rfl i⟩,
    fun y => ⟨fun hy => exists_decEnum _ hcard hy, fun ⟨i, hi⟩ => hi ▸ decEnum_mem _ hcard i⟩,
    fun i => (Finset.mem_filter.mp (decEnum_mem _ rfl i)).2, fun j => ?_⟩
  have := Finset.mem_of_mem_erase (decEnum_mem _ hcard j)
  rw [Finset.mem_filter, mem_betaY_iff_Yw hJ] at this
  exact this.1.1

/-- **`[u^1] ℓ` is nonzero at every native row.**  For any listings `ρ`, `κ` of the native rows and
columns, every entry of `D_0^{-1} D_1 D_0^{-1}`, `D_0 = JT(ρ, κ)`, `D_1 = JT(r + ρ, κ)`, is
nonzero. -/
theorem native_first_order_ne_zero {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y) (σ β : Fin k) :
    ((jtF ρ κ)⁻¹ * jtF (fun i => μ.period + ρ i) κ * (jtF ρ κ)⁻¹) σ β ≠ 0 := by
  obtain ⟨k', ξ, ζ, hξ, hζ, hle, hR, hC, hξr, hζ0⟩ := native_lists hl hc hph
  have hk : k' = k := (card_of_range hξ.injective hR).symm.trans (card_of_range hρi hρ)
  subst hk
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by rw [← hρ, hR]
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by rw [← hκ, hC]
  have h0 : jtF ρ κ = (jtF ξ ζ).submatrix e f := by
    have := jtF_reindex ξ ζ ρ κ e f he hf 0
    simpa using this
  rw [h0, jtF_reindex ξ ζ ρ κ e f he hf, inv_submatrix_equiv, submatrix_mul_equiv,
    submatrix_mul_equiv, submatrix_apply]
  exact first_order_inverse_ne_zero hξ hζ hle hξr hζ0 _ _

/-- **`[u^0] ℓ` is nonzero at every native row below `v`.**  For any listings `ρ`, `κ` of the
native rows and columns, with `κ σ = s` and `ρ β < v`, `(JT(ρ, κ)^{-1})_{σ, β} ≠ 0`. -/
theorem native_zero_order_ne_zero {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y) {σ β : Fin k} (hσ : κ σ = s)
    (hβ : ρ β < μ.width) : (jtF ρ κ)⁻¹ σ β ≠ 0 := by
  obtain ⟨k', ξ, ζ, hξ, hζ, hle, hR, hC, -, -⟩ := native_lists hl hc hph
  have hk : k' = k := (card_of_range hξ.injective hR).symm.trans (card_of_range hρi hρ)
  subst hk
  obtain ⟨e, he⟩ := exists_equiv_of_values ρ ξ hρi hξ.injective fun y => by rw [← hρ, hR]
  obtain ⟨f, hf⟩ := exists_equiv_of_values κ ζ hκi hζ.injective fun y => by rw [← hκ, hC]
  have h0 : jtF ρ κ = (jtF ξ ζ).submatrix e f := by
    have := jtF_reindex ξ ζ ρ κ e f he hf 0
    simpa using this
  rw [h0, inv_submatrix_equiv, submatrix_apply]
  obtain ⟨m, rfl⟩ : ∃ m, k' = m + 1 := ⟨k' - 1, by have := σ.isLt; omega⟩
  refine jtF_inv_ne_zero_of_counts hξ hζ hle hR hC _ _ fun θ => ?_
  rw [hf, he, hσ]
  exact native_minor_counts hl hc hph ((hρ _).mpr ⟨β, rfl⟩) hβ θ

/-- The one-period response of a listing: `[u^1] ℓ_x = -(D_0^{-1} D_1 D_0^{-1})_{σ, x}` at a native
row `x`, `[u^0] ℓ_{x - r} = (D_0^{-1})_{σ, x - r}` at `x = r + b`, and `0` elsewhere. -/
noncomputable def nativeResp (μ : MarkedInner) {k : ℕ} (ρ κ : Fin k → ℤ) (σ : Fin k) (x : ℤ) :
    FractionRing Lambda := by
  classical
  exact if hx : ∃ i, ρ i = x then
      -((jtF ρ κ)⁻¹ * jtF (fun i => μ.period + ρ i) κ * (jtF ρ κ)⁻¹) σ hx.choose
    else if hb : ∃ i, ρ i = x - μ.period then (jtF ρ κ)⁻¹ σ hb.choose else 0

/-- **`hsupp` of `native_closures_of_row_reader`.**  The one-period response is nonzero at every
actual row `x < N_J` of `J`. -/
theorem native_response_ne_zero {k : ℕ} (ρ κ : Fin k → ℤ) (hρi : Function.Injective ρ)
    (hκi : Function.Injective κ) (hρ : ∀ y, y ∈ nativeRows μ ↔ ∃ i, ρ i = y)
    (hκ : ∀ y, y ∈ nativeCols μ t ↔ ∃ j, κ j = y) {σ : Fin k} (hσ : κ σ = s) :
    ∀ x ∈ betaX μ.E, x < (span μ.E : ℤ) → nativeResp μ ρ κ σ x ≠ 0 := by
  classical
  intro x hx hxN
  have hJ : IsConnectedSkew μ.E := hl.1.1
  obtain ⟨ht0, hts, hsv, hv1⟩ := mixed_phases hl hc hph
  obtain ⟨hr1, hspan⟩ := period_span hl
  unfold nativeResp
  by_cases hxr : x < μ.period
  · have hex : ∃ i, ρ i = x := (hρ x).mp (Finset.mem_filter.mpr ⟨hx, hxr⟩)
    rw [dite_eq_left hex]
    exact neg_ne_zero.mpr (native_first_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ σ _)
  · have hnx : ¬ ∃ i, ρ i = x := fun ⟨i, hi⟩ => by
      have := (Finset.mem_filter.mp ((hρ _).mpr ⟨i, rfl⟩)).2; omega
    have hnar := hl.2.2.1
    unfold MarkedInner.IsNarrow at hnar
    rw [dite_eq_right hnx]
    -- `x = r + b` with `b` a row of `J`, `0 ≤ b < v`
    rw [mem_betaX_iff_Xw hJ] at hx
    have hb0 : 0 ≤ x - μ.period := by omega
    have hbv : x - μ.period < μ.width := by omega
    have hXb := mixed_Xw_high hl hc hph hb0 hbv.le
    rw [show μ.period + (x - μ.period) = x by ring, hx.2.2] at hXb
    have hb1 : 1 ≤ x - μ.period := by
      by_contra h
      have : x - μ.period = 0 := by omega
      rw [this, Xw_zero] at hXb; omega
    have hbmem : x - μ.period ∈ nativeRows μ :=
      Finset.mem_filter.mpr ⟨(mem_betaX_iff_Xw hJ _).mpr ⟨hb1, by omega, hXb.symm⟩, by omega⟩
    have hex : ∃ i, ρ i = x - μ.period := (hρ _).mp hbmem
    rw [dite_eq_left hex]
    exact native_zero_order_ne_zero hl hc hph ρ κ hρi hκi hρ hκ hσ
      (by rw [hex.choose_spec]; exact hbv)

end Actual

end SkewRibbonRecognition
